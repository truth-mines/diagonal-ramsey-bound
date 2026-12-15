module

public import DiagonalRamseyImpl.ChallengeDefs
public import DiagonalRamseyImpl.Certificate

/-!
# Public Theorem Exports for `DiagonalRamsey`

Proves all compared declarations of `Challenge.lean` from `DiagonalRamseyImpl.diagonal_ramsey`.
-/

@[expose] public section

namespace DiagonalRamsey

/-- `ForcesMono k n` is equivalent to the `SimpleGraph` clique/independent-set formulation for all
`k` and `n`. -/
theorem forcesMono_iff_simpleGraph (k n : ℕ) :
    ForcesMono k n ↔
      ∀ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n), G.IsNClique k S ∨ Gᶜ.IsNClique k S := by
  constructor
  · intro h G
    classical
    obtain ⟨s, hs, b, hb⟩ := h (fun x y => decide (G.Adj x y))
    refine ⟨s, ?_⟩
    cases b
    · right
      refine ⟨?_, hs⟩
      intro x hx y hy hxy
      rw [SimpleGraph.compl_adj]
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hc := hb x hx y hy hlt
        exact ⟨hxy, by simpa using hc⟩
      · have hc := hb y hy x hx hgt
        have hna : ¬ G.Adj y x := by simpa using hc
        exact ⟨hxy, fun hadj => hna (G.symm.symm _ _ hadj)⟩
    · left
      refine ⟨?_, hs⟩
      intro x hx y hy hxy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hc := hb x hx y hy hlt
        simpa using hc
      · have hc := hb y hy x hx hgt
        exact G.symm.symm _ _ (by simpa using hc)
  · intro h colour
    let G : SimpleGraph (Fin n) := {
      Adj x y := (x < y ∧ colour x y = true) ∨ (y < x ∧ colour y x = true)
      symm := ⟨fun _ _ hxy => by
        rcases hxy with hxy | hxy
        · exact Or.inr hxy
        · exact Or.inl hxy⟩
      loopless := ⟨fun _ hx => by
        rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩
    }
    obtain ⟨S, hS | hS⟩ := h G
    · refine ⟨S, hS.2, true, ?_⟩
      intro x hx y hy hlt
      have hadj : G.Adj x y := hS.1 hx hy (ne_of_lt hlt)
      rcases hadj with ⟨_, hc⟩ | ⟨hgt, _⟩
      · exact hc
      · exact absurd (lt_trans hlt hgt) (lt_irrefl _)
    · refine ⟨S, hS.2, false, ?_⟩
      intro x hx y hy hlt
      have hadj : Gᶜ.Adj x y := hS.1 hx hy (ne_of_lt hlt)
      rw [SimpleGraph.compl_adj] at hadj
      have hna : ¬ G.Adj x y := hadj.2
      cases hc : colour x y
      · rfl
      · exfalso
        exact hna (Or.inl ⟨hlt, hc⟩)

/-- Eventual `SimpleGraph` Ramsey upper bound with base `623 / 200 = 3.115`. -/
theorem diagonal_ramsey : EventualUpper (623 / 200) :=
  DiagonalRamseyImpl.diagonal_ramsey

/-- Two-edge-colouring form: for all sufficiently large `k`, `⌊(623 / 200) ^ k⌋` vertices force a
monochromatic `k`-subset. -/
theorem ramsey_two_edge_colours :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ForcesMono k ⌊(623 / 200 : ℝ) ^ k⌋₊ := by
  obtain ⟨K, hK⟩ := diagonal_ramsey
  refine ⟨K, fun k hk => ?_⟩
  rw [forcesMono_iff_simpleGraph]
  exact hK k ⌊(623 / 200 : ℝ) ^ k⌋₊ hk (Nat.lt_floor_add_one _)

private theorem forcesMono_mono_left {k m n : ℕ} (hkm : k ≤ m) (hm : ForcesMono m n) :
    ForcesMono k n := by
  intro colour
  obtain ⟨s, hs, b, hb⟩ := hm colour
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (hs.symm ▸ hkm)
  exact ⟨t, ht, b, fun x hx y hy hxy => hb x (hts hx) y (hts hy) hxy⟩

private theorem forcesMono_mono_right {k n m : ℕ} (hnm : n ≤ m) (hn : ForcesMono k n) :
    ForcesMono k m := by
  intro colour
  let emb : Fin n ↪ Fin m := ⟨Fin.castLE hnm, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  obtain ⟨s, hs, b, hb⟩ := hn (fun x y => colour (emb x) (emb y))
  refine ⟨s.map emb, by simp [hs], b, ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
  rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
  exact hb x' hx' y' hy' hxy

/-- For every `k : ℕ`, `diagonalRamseyNumber k` is the least natural number `n` satisfying
`ForcesMono k n` (in particular, `{n : ℕ | ForcesMono k n}` is nonempty). -/
theorem diagonalRamseyNumber_isLeast (k : ℕ) :
    IsLeast {n : ℕ | ForcesMono k n} (diagonalRamseyNumber k) := by
  obtain ⟨K, hK⟩ := ramsey_two_edge_colours
  have hne : {n : ℕ | ForcesMono k n}.Nonempty :=
    ⟨⌊(623 / 200 : ℝ) ^ max k K⌋₊,
      forcesMono_mono_left (le_max_left k K) (hK (max k K) (le_max_right k K))⟩
  exact ⟨Nat.sInf_mem hne, fun _ hn => Nat.sInf_le hn⟩

/-- Exact small Ramsey anchor `R(1, 1) = 1`. -/
theorem diagonalRamseyNumber_one : diagonalRamseyNumber 1 = 1 := by
  have h1 : ForcesMono 1 1 := fun colour =>
    ⟨{0}, by simp, true, fun x hx y hy hlt => by
      simp only [Finset.mem_singleton] at hx hy
      subst hx
      subst hy
      exact absurd hlt (lt_irrefl _)⟩
  have hnot0 : ¬ ForcesMono 1 0 := fun h => by
    obtain ⟨s, hs, _⟩ := h (fun _ _ => true)
    have hcard : s.card ≤ 0 := by simpa using s.card_le_univ
    omega
  apply le_antisymm
  · exact (diagonalRamseyNumber_isLeast 1).2 h1
  · by_contra hlt
    have h0 : diagonalRamseyNumber 1 = 0 := by omega
    exact hnot0 (h0 ▸ (diagonalRamseyNumber_isLeast 1).1)

/-- Exact small Ramsey anchor `R(2, 2) = 2`. -/
theorem diagonalRamseyNumber_two : diagonalRamseyNumber 2 = 2 := by
  have h2 : ForcesMono 2 2 := fun colour =>
    ⟨Finset.univ, by simp, colour 0 1, fun x _ y _ hlt => by
      fin_cases x <;> fin_cases y <;> simp_all⟩
  have hnot : ∀ n < 2, ¬ ForcesMono 2 n := fun n hn h => by
    obtain ⟨s, hs, _⟩ := h (fun _ _ => true)
    have hcard : s.card ≤ n := by simpa using s.card_le_univ
    omega
  apply le_antisymm
  · exact (diagonalRamseyNumber_isLeast 2).2 h2
  · by_contra hlt
    exact hnot (diagonalRamseyNumber 2) (by omega) (diagonalRamseyNumber_isLeast 2).1

private def c5Colour (x y : Fin 5) : Bool :=
  decide ((x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)

private theorem c5Colour_no_mono_triple :
    ∀ a b d : Fin 5, a < b → b < d →
      ¬ (c5Colour a b = c5Colour a d ∧ c5Colour a b = c5Colour b d) := by
  decide

/-- Exact small Ramsey anchor `R(3, 3) = 6`. -/
theorem diagonalRamseyNumber_three : diagonalRamseyNumber 3 = 6 := by
  have h6 : ForcesMono 3 6 := by
    intro colour
    let rest : Finset (Fin 6) := Finset.univ.erase 0
    let red := rest.filter (fun u => colour 0 u = true)
    let blue := rest.filter (fun u => colour 0 u = false)
    have hrest : rest.card = 5 := by decide
    have hdisj : Disjoint red blue :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2
    have hunion : red ∪ blue = rest := by
      ext u
      simp only [red, blue, Finset.mem_union, Finset.mem_filter]
      cases colour 0 u <;> simp
    have hpart : red.card + blue.card = 5 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hrest]
    have hbranch : ∃ c : Bool, ∃ T ⊆ rest, 3 ≤ T.card ∧ ∀ u ∈ T, colour 0 u = c := by
      by_cases hr : 3 ≤ red.card
      · exact ⟨true, red, Finset.filter_subset _ _, hr, fun u hu => (Finset.mem_filter.mp hu).2⟩
      · exact ⟨false, blue, Finset.filter_subset _ _, by omega,
          fun u hu => (Finset.mem_filter.mp hu).2⟩
    obtain ⟨c, T, hTsub, hTcard, hTc⟩ := hbranch
    by_cases hex : ∃ u ∈ T, ∃ v ∈ T, u < v ∧ colour u v = c
    · obtain ⟨u, hu, v, hv, huv, hcol⟩ := hex
      have hu0 : (0 : Fin 6) < u :=
        Fin.pos_of_ne_zero (Finset.ne_of_mem_erase (hTsub hu))
      have hv0 : (0 : Fin 6) < v := lt_trans hu0 huv
      refine ⟨{0, u, v}, ?_, c, ?_⟩
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt huv]
        · simp [ne_of_lt hu0, ne_of_lt hv0]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx0 | hxu | hxv <;> rcases hy with hy0 | hyu | hyv
        · rw [hx0, hy0] at hxy; exact absurd hxy (lt_irrefl _)
        · rw [hx0, hyu]; exact hTc u hu
        · rw [hx0, hyv]; exact hTc v hv
        · rw [hxu, hy0] at hxy; exact absurd (lt_trans hu0 hxy) (lt_irrefl _)
        · rw [hxu, hyu] at hxy; exact absurd hxy (lt_irrefl _)
        · rw [hxu, hyv]; exact hcol
        · rw [hxv, hy0] at hxy; exact absurd (lt_trans hv0 hxy) (lt_irrefl _)
        · rw [hxv, hyu] at hxy; exact absurd (lt_trans huv hxy) (lt_irrefl _)
        · rw [hxv, hyv] at hxy; exact absurd hxy (lt_irrefl _)
    · obtain ⟨s, hsT, hscard⟩ := Finset.exists_subset_card_eq hTcard
      refine ⟨s, hscard, !c, ?_⟩
      intro x hx y hy hxy
      have hne : colour x y ≠ c := fun hcol => hex ⟨x, hsT hx, y, hsT hy, hxy, hcol⟩
      cases hc : colour x y <;> cases c <;> simp_all
  have hnot5 : ¬ ForcesMono 3 5 := by
    intro h
    obtain ⟨s, hs, b, hb⟩ := h c5Colour
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs
    have htriple : ∀ p q r : Fin 5, p < q → q < r →
        p ∈ ({x, y, z} : Finset (Fin 5)) →
        q ∈ ({x, y, z} : Finset (Fin 5)) →
        r ∈ ({x, y, z} : Finset (Fin 5)) → False := fun p q r hpq hqr hp hq hr =>
      c5Colour_no_mono_triple p q r hpq hqr
        ⟨(hb p hp q hq hpq).trans (hb p hp r hr (lt_trans hpq hqr)).symm,
         (hb p hp q hq hpq).trans (hb q hq r hr hqr).symm⟩
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
      rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
      rcases lt_or_gt_of_ne hyz with h3 | h3
    · exact htriple x y z h1 h3 (by simp) (by simp) (by simp)
    · exact htriple x z y h2 h3 (by simp) (by simp) (by simp)
    · exact absurd (lt_trans h1 h3) (not_lt.mpr (le_of_lt h2))
    · exact htriple z x y h2 h1 (by simp) (by simp) (by simp)
    · exact htriple y x z h1 h2 (by simp) (by simp) (by simp)
    · exact absurd (lt_trans h3 h1) (not_lt.mpr (le_of_lt h2))
    · exact htriple y z x h3 h2 (by simp) (by simp) (by simp)
    · exact htriple z y x h3 h1 (by simp) (by simp) (by simp)
  apply le_antisymm
  · exact (diagonalRamseyNumber_isLeast 3).2 h6
  · by_contra hlt
    exact hnot5 (forcesMono_mono_right (by omega) (diagonalRamseyNumber_isLeast 3).1)

/-- For all sufficiently large `k`, `R(k, k) ≤ ⌊(623 / 200) ^ k⌋`. -/
theorem diagonalRamseyNumber_le_floor :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → diagonalRamseyNumber k ≤ ⌊(623 / 200 : ℝ) ^ k⌋₊ := by
  obtain ⟨K, hK⟩ := ramsey_two_edge_colours
  exact ⟨K, fun k hk => (diagonalRamseyNumber_isLeast k).2 (hK k hk)⟩

/-- Asymptotic growth-rate bound: `limsup_{k → ∞} R(k, k) ^ (1 / k) ≤ 623 / 200`. -/
theorem diagonalRamseyNumber_growth_rate :
    Filter.limsup (fun k : ℕ => (diagonalRamseyNumber k : ℝ) ^ ((k : ℝ)⁻¹)) Filter.atTop ≤
      623 / 200 := by
  obtain ⟨K, hK⟩ := diagonalRamseyNumber_le_floor
  have hbase_nn : (0 : ℝ) ≤ 623 / 200 := by positivity
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      (diagonalRamseyNumber k : ℝ) ^ ((k : ℝ)⁻¹) ≤ 623 / 200 := by
    rw [Filter.eventually_atTop]
    refine ⟨max K 1, fun k hk => ?_⟩
    have hkK : K ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : (diagonalRamseyNumber k : ℝ) ≤ (623 / 200 : ℝ) ^ k :=
      le_trans (Nat.cast_le.mpr (hK k hkK)) (Nat.floor_le (pow_nonneg hbase_nn k))
    calc
      (diagonalRamseyNumber k : ℝ) ^ ((k : ℝ)⁻¹)
          ≤ ((623 / 200 : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ = ((623 / 200 : ℝ) ^ (k : ℝ)) ^ ((k : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ = (623 / 200 : ℝ) ^ ((k : ℝ) * (k : ℝ)⁻¹) := by rw [← Real.rpow_mul hbase_nn]
      _ = 623 / 200 := by rw [mul_inv_cancel₀ hk_ne, Real.rpow_one]
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ => (diagonalRamseyNumber k : ℝ) ^ ((k : ℝ)⁻¹)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop
      fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact Filter.limsup_le_of_le hcb hev

end DiagonalRamsey
