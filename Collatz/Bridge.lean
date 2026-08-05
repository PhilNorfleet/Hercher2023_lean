import Collatz.Hercher

namespace CollatzHercher

open Function

/-- Positivity of Collatz iterates (public restatement). -/
theorem C_iterate_pos_pub {n : ℕ} (hn : 0 < n) : ∀ k, 0 < C^[k] n := by
  have hstep : ∀ x : ℕ, 0 < x → 0 < C x := by
    intro x hx; unfold C; split_ifs with h <;> omega
  intro k
  induction k with
  | zero => simpa using hn
  | succ i ih => rw [Function.iterate_succ_apply']; exact hstep _ ih

/-- For odd `m`, one Collatz step strictly increases: `m < C m`. -/
theorem C_lt_of_odd {m : ℕ} (hm : Odd m) : m < C m := by
  have hC : C m = (3 * m + 1) / 2 := C_odd m hm
  have h2 : m % 2 = 1 := Nat.odd_iff.mp hm
  rw [hC]; omega

/-- Within an o-run, one Collatz step strictly increases. -/
theorem orun_iterate_step_lt (n : ℕ) {t : ℕ} (ht : t < orun n) : C^[t] n < C^[t + 1] n := by
  rw [Function.iterate_succ_apply']
  exact C_lt_of_odd (odd_of_lt_orun n ht)

/-- Strict monotonicity of the iterate on the o-run range. -/
theorem orun_iterate_strictMono (n : ℕ) :
    ∀ b, b ≤ orun n → ∀ a, a < b → C^[a] n < C^[b] n := by
  intro b
  induction b with
  | zero => intro _ a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ j ih =>
    intro hb a ha
    have hstep : C^[j] n < C^[j + 1] n := orun_iterate_step_lt n (by omega)
    rcases Nat.lt_or_ge a j with haj | haj
    · have hih := ih (by omega) a haj
      omega
    · have : a = j := by omega
      subst this; exact hstep

/-- The map `t ↦ C^[t] n` is injective on `range (orun n)`. -/
theorem orun_iterate_injOn (n : ℕ) :
    Set.InjOn (fun t => C^[t] n) (Finset.range (orun n)) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  simp only at hab
  by_contra hne
  rcases Nat.lt_or_ge a b with h | h
  · exact absurd hab (ne_of_lt (orun_iterate_strictMono n b (le_of_lt hb) a h))
  · have h' : b < a := by omega
    exact absurd hab.symm (ne_of_lt (orun_iterate_strictMono n a (le_of_lt ha) b h'))

/-- The o-run set of a minimum `n`: the odd elements `{C^[t] n : t < orun n}`. -/
noncomputable def orunSet (n : ℕ) : Finset ℕ := (Finset.range (orun n)).image (fun t => C^[t] n)

theorem mem_orunSet {n x : ℕ} : x ∈ orunSet n ↔ ∃ s, s < orun n ∧ C^[s] n = x := by
  unfold orunSet; rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, Finset.mem_range.mp hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, Finset.mem_range.mpr hs, rfl⟩

/-- **G5a (per-o-run reindex, general).** -/
theorem sum_orunSet_eq_T_gen (n : ℕ) :
    (∑ x ∈ orunSet n, (1 : ℝ) / x) = T n := by
  have hinj : ∀ x ∈ Finset.range (orun n), ∀ y ∈ Finset.range (orun n),
      (fun t => C^[t] n) x = (fun t => C^[t] n) y → x = y :=
    fun x hx y hy hxy => orun_iterate_injOn n (by simpa using hx) (by simpa using hy) hxy
  unfold orunSet T
  rw [Finset.sum_image hinj]

/-- **G4b (per-o-run injectivity).** -/
theorem orun_injOn {n1 m : ℕ}
    (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (hmin : Function.minimalPeriod nextMin n1 = m) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    Set.InjOn (fun t => C^[t] (nextMin^[i] n1)) (Finset.range (orun (nextMin^[i] n1))) :=
  orun_iterate_injOn (nextMin^[i] n1)

/-- **G5a (per-o-run reindex).** -/
theorem sum_orunSet_eq_T {n1 m : ℕ}
    (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (hmin : Function.minimalPeriod nextMin n1 = m) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    (∑ x ∈ orunSet (nextMin^[i] n1), (1 : ℝ) / x) = T (nextMin^[i] n1) :=
  sum_orunSet_eq_T_gen (nextMin^[i] n1)

/-- Block-start offset is monotone. -/
theorem blockStart_mono (n1 : ℕ) : Monotone (blockStart n1) :=
  monotone_nat_of_le_succ (fun i => by
    have h : blockStart n1 (i + 1) = blockStart n1 i + blockLen (nextMin^[i] n1) := rfl
    omega)

/-- Every offset below `blockStart n₁ m` lies in a unique block. -/
theorem find_block (n1 : ℕ) : ∀ m j, j < blockStart n1 m →
    ∃ i, i < m ∧ blockStart n1 i ≤ j ∧ j < blockStart n1 (i + 1) := by
  intro m
  induction m with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro j hj
    have heq : blockStart n1 (k + 1) = blockStart n1 k + blockLen (nextMin^[k] n1) := rfl
    rcases Nat.lt_or_ge j (blockStart n1 k) with hlt | hge
    · obtain ⟨i, hi, h1, h2⟩ := ih j hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨k, Nat.lt_succ_self k, hge, by omega⟩

/-- **G3 (coverage / tiling).** -/
theorem oddPart_eq_biUnion_orunSet {n1 m : ℕ}
    (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (hper : nextMin^[m] n1 = n1) (hmin : Function.minimalPeriod nextMin n1 = m) (hm : 0 < m) :
    (cycleOrbit n1 (blockStart n1 m)).filter (fun n => Odd n)
      = (Finset.range m).biUnion (fun i => orunSet (nextMin^[i] n1)) := by
  ext x
  rw [Finset.mem_filter, mem_cycleOrbit, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hodd⟩
    obtain ⟨i, hi, h1, h2⟩ := find_block n1 m j hj
    refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
    rw [mem_orunSet]
    set s := j - blockStart n1 i with hs_def
    have hjeq : j = blockStart n1 i + s := by omega
    have hblk : blockStart n1 (i + 1) = blockStart n1 i + blockLen (nextMin^[i] n1) := rfl
    have hs_lt_bl : s < blockLen (nextMin^[i] n1) := by omega
    have hCj : C^[j] n1 = C^[s] (nextMin^[i] n1) := by
      rw [show j = s + blockStart n1 i from by omega, Function.iterate_add_apply,
        C_blockStart_eq_nextMin_iterate hn1pos i]
    refine ⟨s, ?_, hCj.symm⟩
    by_contra hsge
    rw [Nat.not_lt] at hsge
    have hsub : s - orun (nextMin^[i] n1)
        < (C^[orun (nextMin^[i] n1)] (nextMin^[i] n1)).factorization 2 := by
      unfold blockLen at hs_lt_bl; omega
    have heven := erun_even (nextMin_iterate_pos hn1pos i) hsub
    have hidx : orun (nextMin^[i] n1) + (s - orun (nextMin^[i] n1)) = s := by omega
    rw [hidx, ← hCj] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  · rintro ⟨i, hi, hx⟩
    rw [Finset.mem_range] at hi
    rw [mem_orunSet] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have hoddx : Odd (C^[s] (nextMin^[i] n1)) := odd_of_lt_orun (nextMin^[i] n1) hs
    refine ⟨⟨blockStart n1 i + s, ?_, ?_⟩, hoddx⟩
    · have hbl : orun (nextMin^[i] n1) ≤ blockLen (nextMin^[i] n1) := by unfold blockLen; omega
      have hblk : blockStart n1 (i + 1) = blockStart n1 i + blockLen (nextMin^[i] n1) := rfl
      have h2 : blockStart n1 (i + 1) ≤ blockStart n1 m := blockStart_mono n1 (Nat.succ_le_of_lt hi)
      omega
    · rw [show blockStart n1 i + s = s + blockStart n1 i from by omega,
        Function.iterate_add_apply, C_blockStart_eq_nextMin_iterate hn1pos i]

/-- Positivity of the total block length. -/
theorem blockStart_period_pos {n1 m : ℕ} (hn1 : Odd n1) (hm : 0 < m) :
    0 < blockStart n1 m := by
  have hb1 : blockStart n1 1 = blockLen n1 := by
    show blockStart n1 0 + blockLen (nextMin^[0] n1) = blockLen n1
    simp [blockStart]
  have hmono : blockStart n1 1 ≤ blockStart n1 m := blockStart_mono n1 hm
  have hpos : 0 < blockLen n1 := blockLen_pos hn1
  omega

/-- **Key:** the total block length over a minimal minima-period is at most (hence equals)
the minimal Collatz period. -/
theorem blockStart_le_minimalPeriod {n1 m : ℕ}
    (hn1 : Odd n1) (hn1pos : 0 < n1)
    (hper : nextMin^[m] n1 = n1) (hmin : Function.minimalPeriod nextMin n1 = m) (hm : 0 < m) :
    blockStart n1 m ≤ Function.minimalPeriod C n1 := by
  by_contra hlt
  rw [Nat.not_le] at hlt
  set p0 := Function.minimalPeriod C n1 with hp0
  have hcycfull : C^[blockStart n1 m] n1 = n1 := C_blockStart_period hn1pos hper
  have hbs_pos : 0 < blockStart n1 m := blockStart_period_pos hn1 hm
  have hn1per : Function.IsPeriodicPt C (blockStart n1 m) n1 := hcycfull
  have hp0_pos : 0 < p0 := by
    rw [hp0]; exact hn1per.minimalPeriod_pos hbs_pos
  have hp0per : C^[p0] n1 = n1 := Function.isPeriodicPt_minimalPeriod C n1
  obtain ⟨i, hi, h1, h2⟩ := find_block n1 m p0 hlt
  have hblk : blockStart n1 (i + 1) = blockStart n1 i + blockLen (nextMin^[i] n1) := rfl
  set s := p0 - blockStart n1 i with hs_def
  have hp0eq : p0 = blockStart n1 i + s := by omega
  have hs_lt_bl : s < blockLen (nextMin^[i] n1) := by omega
  have hCp0 : C^[s] (nextMin^[i] n1) = n1 := by
    have he : C^[s] (nextMin^[i] n1) = C^[p0] n1 := by
      rw [hp0eq, show blockStart n1 i + s = s + blockStart n1 i from by omega,
        Function.iterate_add_apply, C_blockStart_eq_nextMin_iterate hn1pos i]
    rw [he, hp0per]
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · -- s = 0: nextMin^[i] n1 = n1, 0 < i < m contradicts minimality
    rw [hs0, Function.iterate_zero_apply] at hCp0
    have hi_pos : 0 < i := by
      rcases Nat.eq_zero_or_pos i with hi0 | hip
      · exfalso
        have hb0 : blockStart n1 i = 0 := by rw [hi0]; rfl
        omega
      · exact hip
    have hip : Function.IsPeriodicPt nextMin i n1 := hCp0
    have hle := hip.minimalPeriod_le hi_pos
    rw [hmin] at hle
    omega
  · rcases Nat.lt_or_ge s (orun (nextMin^[i] n1)) with hslt | hsge
    · -- s < orun, s > 0: predecessor parity contradiction
      have hp0m1 : p0 - 1 < blockStart n1 m := by omega
      have hbsm1 : blockStart n1 m - 1 < blockStart n1 m := by omega
      have hCpred1 : C (C^[p0 - 1] n1) = n1 := by
        calc C (C^[p0 - 1] n1) = C^[(p0 - 1) + 1] n1 :=
              (Function.iterate_succ_apply' C (p0 - 1) n1).symm
          _ = C^[p0] n1 := by rw [show (p0 - 1) + 1 = p0 from by omega]
          _ = n1 := hp0per
      have hCpred2 : C (C^[blockStart n1 m - 1] n1) = n1 := by
        calc C (C^[blockStart n1 m - 1] n1) = C^[(blockStart n1 m - 1) + 1] n1 :=
              (Function.iterate_succ_apply' C (blockStart n1 m - 1) n1).symm
          _ = C^[blockStart n1 m] n1 := by rw [show (blockStart n1 m - 1) + 1 = blockStart n1 m from by omega]
          _ = n1 := hcycfull
      have hinjC : Set.InjOn C (cycleOrbit n1 (blockStart n1 m)) :=
        cycleOrbit_injOn hbs_pos hcycfull
      have hmem1 : C^[p0 - 1] n1 ∈ cycleOrbit n1 (blockStart n1 m) := by
        rw [mem_cycleOrbit]; exact ⟨p0 - 1, hp0m1, rfl⟩
      have hmem2 : C^[blockStart n1 m - 1] n1 ∈ cycleOrbit n1 (blockStart n1 m) := by
        rw [mem_cycleOrbit]; exact ⟨blockStart n1 m - 1, hbsm1, rfl⟩
      have hpred_eq : C^[p0 - 1] n1 = C^[blockStart n1 m - 1] n1 :=
        hinjC hmem1 hmem2 (by rw [hCpred1, hCpred2])
      have hpred1_odd : Odd (C^[p0 - 1] n1) := by
        have hidx : blockStart n1 i + (s - 1) = p0 - 1 := by omega
        have he : C^[p0 - 1] n1 = C^[s - 1] (nextMin^[i] n1) := by
          rw [← hidx, show blockStart n1 i + (s - 1) = (s - 1) + blockStart n1 i from by omega,
            Function.iterate_add_apply, C_blockStart_eq_nextMin_iterate hn1pos i]
        rw [he]; exact odd_of_lt_orun (nextMin^[i] n1) (by omega)
      have hpred2_even : Even (C^[blockStart n1 m - 1] n1) := by
        have hm1 : (m - 1) + 1 = m := by omega
        have hbsm : blockStart n1 m
            = blockStart n1 (m - 1) + blockLen (nextMin^[m - 1] n1) := by
          conv_lhs => rw [← hm1]
          rfl
        set nm := nextMin^[m - 1] n1 with hnm
        have hnu : 0 < (C^[orun nm] nm).factorization 2 := by
          have heven := even_C_orun nm
          have hposc := C_iterate_pos_pub (nextMin_iterate_pos hn1pos (m - 1)) (orun nm)
          exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hposc.ne'
            (even_iff_two_dvd.mp heven)
        have hidx2 : (orun nm + ((C^[orun nm] nm).factorization 2 - 1))
            + blockStart n1 (m - 1) = blockStart n1 m - 1 := by
          rw [hbsm]; unfold blockLen; omega
        have he : C^[blockStart n1 m - 1] n1
            = C^[orun nm + ((C^[orun nm] nm).factorization 2 - 1)] nm := by
          rw [← hidx2, Function.iterate_add_apply, C_blockStart_eq_nextMin_iterate hn1pos (m - 1)]
        rw [he]
        exact erun_even (nextMin_iterate_pos hn1pos (m - 1)) (Nat.sub_lt hnu Nat.one_pos)
      rw [hpred_eq] at hpred1_odd
      exact (Nat.not_even_iff_odd.mpr hpred1_odd) hpred2_even
    · -- orun ≤ s < blockLen: e-run parity contradiction (n1 would be even)
      have hsub : s - orun (nextMin^[i] n1)
          < (C^[orun (nextMin^[i] n1)] (nextMin^[i] n1)).factorization 2 := by
        unfold blockLen at hs_lt_bl; omega
      have heven := erun_even (nextMin_iterate_pos hn1pos i) hsub
      have hidx : orun (nextMin^[i] n1) + (s - orun (nextMin^[i] n1)) = s := by omega
      rw [hidx, hCp0] at heven
      exact (Nat.not_even_iff_odd.mpr hn1) heven

/-- **G4 (pairwise disjointness of the o-run tiling).** -/
theorem orunSet_pairwiseDisjoint {n1 m : ℕ}
    (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (hper : nextMin^[m] n1 = n1) (hmin : Function.minimalPeriod nextMin n1 = m) (hm : 0 < m) :
    (↑(Finset.range m) : Set ℕ).PairwiseDisjoint (fun i => orunSet (nextMin^[i] n1)) := by
  have hcycfull : C^[blockStart n1 m] n1 = n1 := C_blockStart_period hn1pos hper
  have hbs_le : blockStart n1 m ≤ Function.minimalPeriod C n1 :=
    blockStart_le_minimalPeriod hn1 hn1pos hper hmin hm
  have hinj_iter : Set.InjOn (fun t => C^[t] n1) (Set.Iio (blockStart n1 m)) :=
    (Function.iterate_injOn_Iio_minimalPeriod).mono (Set.Iio_subset_Iio hbs_le)
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only [Function.onFun, Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_orunSet] at hxi hxj
  obtain ⟨a, ha, hax⟩ := hxi
  obtain ⟨b, hb, hbx⟩ := hxj
  -- offsets
  have hoi_lt : blockStart n1 i + a < blockStart n1 m := by
    have hbl : orun (nextMin^[i] n1) ≤ blockLen (nextMin^[i] n1) := by unfold blockLen; omega
    have hblk : blockStart n1 (i + 1) = blockStart n1 i + blockLen (nextMin^[i] n1) := rfl
    have h2 : blockStart n1 (i + 1) ≤ blockStart n1 m := blockStart_mono n1 (Nat.succ_le_of_lt hi)
    omega
  have hoj_lt : blockStart n1 j + b < blockStart n1 m := by
    have hbl : orun (nextMin^[j] n1) ≤ blockLen (nextMin^[j] n1) := by unfold blockLen; omega
    have hblk : blockStart n1 (j + 1) = blockStart n1 j + blockLen (nextMin^[j] n1) := rfl
    have h2 : blockStart n1 (j + 1) ≤ blockStart n1 m := blockStart_mono n1 (Nat.succ_le_of_lt hj)
    omega
  have hCi : C^[blockStart n1 i + a] n1 = x := by
    rw [show blockStart n1 i + a = a + blockStart n1 i from by omega,
      Function.iterate_add_apply, C_blockStart_eq_nextMin_iterate hn1pos i, hax]
  have hCj : C^[blockStart n1 j + b] n1 = x := by
    rw [show blockStart n1 j + b = b + blockStart n1 j from by omega,
      Function.iterate_add_apply, C_blockStart_eq_nextMin_iterate hn1pos j, hbx]
  have hoff_eq : blockStart n1 i + a = blockStart n1 j + b :=
    hinj_iter (by simpa using hoi_lt) (by simpa using hoj_lt) (by simp only [hCi, hCj])
  -- distinct blocks give disjoint offset intervals
  have hai : a < blockLen (nextMin^[i] n1) := by
    have : orun (nextMin^[i] n1) ≤ blockLen (nextMin^[i] n1) := by unfold blockLen; omega
    omega
  have hbj : b < blockLen (nextMin^[j] n1) := by
    have : orun (nextMin^[j] n1) ≤ blockLen (nextMin^[j] n1) := by unfold blockLen; omega
    omega
  have hblki : blockStart n1 (i + 1) = blockStart n1 i + blockLen (nextMin^[i] n1) := rfl
  have hblkj : blockStart n1 (j + 1) = blockStart n1 j + blockLen (nextMin^[j] n1) := rfl
  rcases Nat.lt_or_ge i j with hlt | hge
  · have hmono : blockStart n1 (i + 1) ≤ blockStart n1 j := blockStart_mono n1 hlt
    omega
  · have hji : j < i := by omega
    have hmono : blockStart n1 (j + 1) ≤ blockStart n1 i := blockStart_mono n1 hji
    omega

/-- **Bridge (reciprocal sum).** The reciprocal sum over the odd part of the orbit
equals the sum of per-minimum reciprocal totals `T`. -/
theorem bridge_reciprocal_sum {n1 m : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1)
    (hncyc : ¬ ReachesOne n1) (hper : nextMin^[m] n1 = n1)
    (hmin : Function.minimalPeriod nextMin n1 = m) (hm : 0 < m) :
    (∑ x ∈ (cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x), (1:ℝ)/x)
      = ∑ i ∈ Finset.range m, T (nextMin^[i] n1) := by
  rw [oddPart_eq_biUnion_orunSet hn1 hn1pos hncyc hper hmin hm,
    Finset.sum_biUnion (orunSet_pairwiseDisjoint hn1 hn1pos hncyc hper hmin hm)]
  exact Finset.sum_congr rfl (fun i hi =>
    sum_orunSet_eq_T hn1 hn1pos hncyc hmin hm (Finset.mem_range.mp hi))

/-- **Bridge (odd cardinality).** The number of odd elements of the orbit equals the
sum of the per-minimum o-run lengths. -/
theorem bridge_odd_card {n1 m : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1)
    (hncyc : ¬ ReachesOne n1) (hper : nextMin^[m] n1 = n1)
    (hmin : Function.minimalPeriod nextMin n1 = m) (hm : 0 < m) :
    ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card
      = ∑ i ∈ Finset.range m, orun (nextMin^[i] n1) := by
  rw [oddPart_eq_biUnion_orunSet hn1 hn1pos hncyc hper hmin hm]
  have hpd := orunSet_pairwiseDisjoint hn1 hn1pos hncyc hper hmin hm
  rw [Finset.card_biUnion (fun i hi j hj hij => hpd (by simpa using hi) (by simpa using hj) hij)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold orunSet
  rw [Finset.card_image_of_injOn (orun_iterate_injOn (nextMin^[i] n1)), Finset.card_range]

/-- **Corollary 17.** Global holonomy sandwich for the full orbit of a putative counterexample
minimum `n₁`, with the reciprocal-sum tail bounded via the global lower bound `X0`. -/
theorem cor17 {X0 : ℝ} (hX0 : 0 < X0)
    (hbound : ∀ k : ℕ, 0 < k → ¬ ReachesOne k → X0 < k)
    {n1 : ℕ} (hn1 : Odd n1) (hn1pos : 0 < n1) (hncyc : ¬ ReachesOne n1)
    (m : ℕ) (hm : 0 < m) (hmin : Function.minimalPeriod nextMin n1 = m) :
    δ < ((((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card : ℝ)
          + ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => ¬ Odd x)).card)
        / ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card
    ∧ ((((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card : ℝ)
          + ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => ¬ Odd x)).card)
        / ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card
       < δ + (97 * m / 54 * (1 / X0)) / (3 * ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card * Real.log 2) := by
  have hper : nextMin^[m] n1 = n1 := by
    have := Function.iterate_minimalPeriod (f := nextMin) (x := n1)
    rwa [hmin] at this
  have hcyc : C^[blockStart n1 m] n1 = n1 := C_blockStart_period hn1pos hper
  have hp : 0 < blockStart n1 m := blockStart_period_pos hn1 hm
  obtain ⟨hlow, hupp⟩ := thm16_of_cycle hn1 hn1pos hp hcyc
  refine ⟨hlow, ?_⟩
  -- rewrite the reciprocal-sum numerator into `∑ T`
  rw [bridge_reciprocal_sum hn1 hn1pos hncyc hper hmin hm] at hupp
  -- positivity of the denominator
  have hKpos : 0 < ((cycleOrbit n1 (blockStart n1 m)).filter (fun n => Odd n)).card := by
    apply Finset.card_pos.mpr
    refine ⟨n1, Finset.mem_filter.mpr ⟨?_, hn1⟩⟩
    rw [mem_cycleOrbit]; exact ⟨0, hp, rfl⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (0:ℝ) < 3 * ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card * Real.log 2 := by
    have : (0:ℝ) < ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card := by
      exact_mod_cast hKpos
    positivity
  have hTbound : (∑ i ∈ Finset.range m, T (nextMin^[i] n1)) ≤ 97 * m / 54 * (1 / X0) :=
    sum_T_period_bound hX0 hbound hn1 hn1pos hncyc m hm hper
  have hmono : (∑ i ∈ Finset.range m, T (nextMin^[i] n1))
        / (3 * ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card * Real.log 2)
      ≤ (97 * m / 54 * (1 / X0))
        / (3 * ((cycleOrbit n1 (blockStart n1 m)).filter (fun x => Odd x)).card * Real.log 2) :=
    div_le_div_of_nonneg_right hTbound hden.le
  linarith [hupp, hmono]

end CollatzHercher
