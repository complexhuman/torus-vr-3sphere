/-
  TorusVR/OddCase.lean

  Complete Lean 4 formalization of Section 4 (Odd torus grids n = 2m + 1, k = m + 1, m ≥ 3):
  - Lemma 4.2 (`odd_cn_span_lemma`): Common-neighborhood span bound for winding 3-cliques.
  - Lemma 4.3 (`odd_long_arc_lemma`): Span bound when one coordinate has exact span m + 1.
  - Lemma 4.4 (`odd_antipodal_pair_lemma`): Span bound when an outside clique has an antipodal pair.
  - Corollary 4.5 (`odd_no_superspan`): Every outside clique has exact span_x = span_y = m + 1.
  - Theorem 4.6 (`odd_four_tips_equation`, `odd_ball_classification`,
    `twisted_diamond_classification`, `odd_complete_classification`):
    Exact closed-form classification of all outside maximal cliques into l1-balls B(p, r+1)
    and chiral twisted diamonds D_{p, ±1}, with unique 4 tips and non-tip canonical centers.
-/
import TorusVR.Basic

namespace TorusVR

/-! ### Helper Predicates and Symmetry Utilities -/

/-- Common neighborhood of three points `u1, u2, u3` in `VR(T_{n,n}; k)`. -/
def CN3 (n k : Int) (u1 u2 u3 : Int × Int) (w : Int × Int) : Prop :=
  dist n w u1 ≤ k ∧ dist n w u2 ≤ k ∧ dist n w u3 ≤ k

/-- Translating a set `A ⊆ C_n` preserves `spanLe n L`. -/
theorem spanLe_shift {n L c : Int} {A : Int → Prop}
    (h : spanLe n L (fun x => A (x + c))) : spanLe n L A := by
  rcases h with ⟨start, hA⟩
  refine ⟨start + c, ?_⟩
  intro x hAx
  have h1 := hA (x - c) (by
    dsimp only
    have heq : x - c + c = x := by omega
    rw [heq]; exact hAx)
  unfold inArc at h1 ⊢
  have hsp : x - (start + c) = (x - c) - start := by omega
  rw [hsp]; exact h1

/-- Reflecting a set `A ⊆ C_n` via `x ↦ -x` preserves `spanLe n L`. -/
theorem spanLe_neg {n L : Int} (hn : n > 0) (hL : 0 ≤ L) (hLn : L < n) {A : Int → Prop}
    (h : spanLe n L (fun x => A (-x))) : spanLe n L A := by
  rcases h with ⟨start, hA⟩
  refine ⟨-(start + L), ?_⟩
  intro x hAx
  have h1 := hA (-x) (by
    dsimp only
    have heq : -(-x) = x := by omega
    rw [heq]; exact hAx)
  unfold inArc at h1 ⊢
  have hsp : x - -(start + L) = L - (-x - start) := by omega
  rw [hsp]
  have hsub := emod_sub_cases hn L (-x - start)
  have hLmod : L % n = L := Int.emod_eq_of_lt hL hLn
  rw [hLmod] at hsub
  have ⟨_, _⟩ := emod_bounds hn (L - (-x - start))
  omega

/-- If `spanLe n L1 A` and `L1 ≤ L2`, then `spanLe n L2 A`. -/
theorem spanLe_mono {n L1 L2 : Int} {A : Int → Prop} (hL : L1 ≤ L2)
    (h : spanLe n L1 A) : spanLe n L2 A := by
  rcases h with ⟨start, hA⟩
  exact ⟨start, fun x hAx => ⟨(hA x hAx).1, by have := (hA x hAx).2; omega⟩⟩

/-- If `A ⊆ B` and `spanLe n L B`, then `spanLe n L A`. -/
theorem spanLe_subset {n L : Int} {A B : Int → Prop}
    (hsub : ∀ x, A x → B x) (hB : spanLe n L B) : spanLe n L A := by
  rcases hB with ⟨start, hs⟩
  exact ⟨start, fun x hAx => hs x (hsub x hAx)⟩

/-- Swapping coordinates `(x, y) ↦ (y, x)` preserves cliques. -/
theorem isClique_swap {n k : Int} {S : Int × Int → Prop} (hcl : isClique n k S) :
    isClique n k (fun p => S (p.2, p.1)) := by
  intro p q hp hq
  have hd := hcl (p.2, p.1) (q.2, q.1) hp hq
  simp only [dist] at hd ⊢
  omega

/-! ### Lemma 4.2: Odd Common-Neighborhood Span Lemma -/

/--
  Normalized core of Lemma 4.2:
  For `m ≥ 3`, `n = 2m + 1`, `k = m + 1`, let `u1 = (x1, 0), u2 = (x2, a), u3 = (x3, s)` be
  a 3-clique with `0 ≤ a ≤ s`, `2 * s ≤ m + 2`, and strictly winding `x`-gaps
  `1 ≤ g12, g23, g31 ≤ m - 1` summing to `2m + 1`.
  Then `projY (CN3 n k u1 u2 u3)` has cyclic span `≤ m + 1`.
-/
theorem odd_cn_span_ordered {n m x1 x2 x3 a s : Int} (hm : m ≥ 3) (hn : n = 2 * m + 1)
    (ha0 : 0 ≤ a) (has : a ≤ s) (_hs2 : 2 * s ≤ m + 2)
    (hg12_lo : 1 ≤ dcn n x1 x2) (hg12_hi : dcn n x1 x2 ≤ m - 1)
    (hg23_lo : 1 ≤ dcn n x2 x3) (hg23_hi : dcn n x2 x3 ≤ m - 1)
    (hg31_lo : 1 ≤ dcn n x3 x1) (hg31_hi : dcn n x3 x1 ≤ m - 1)
    (hgsum : dcn n x1 x2 + dcn n x2 x3 + dcn n x3 x1 = n)
    (hc12 : dcn n x1 x2 + a ≤ m + 1)
    (hc23 : dcn n x2 x3 + (s - a) ≤ m + 1)
    (hc31 : dcn n x3 x1 + s ≤ m + 1) :
    spanLe n (m + 1) (projY (CN3 n (m + 1) (x1, 0) (x2, a) (x3, s))) := by
  have hn0 : n > 0 := by omega
  have h2sa : 2 * s - a ≤ m := by omega
  have hsa : s + a ≤ m := by omega
  -- Helper: canonical representative of any `wy` in `[-(m - s), m]` for `w ∈ CN3`
  have hnowrap : ∀ w, CN3 n (m + 1) (x1, 0) (x2, a) (x3, s) w →
      w.2 % n ≤ m ∨ m + s + 1 ≤ w.2 % n := by
    intro w ⟨hw1, hw2, hw3⟩
    have ⟨hu0, hu1⟩ := emod_bounds hn0 w.2
    simp only [dist] at hw1 hw2 hw3
    rw [← dcn_mod_left (a := w.2) (b := 0)] at hw1
    rw [← dcn_mod_left (a := w.2) (b := a)] at hw2
    rw [← dcn_mod_left (a := w.2) (b := s)] at hw3
    by_cases hbad : m + 1 ≤ w.2 % n ∧ w.2 % n ≤ m + s
    · exfalso
      have hdy1 : dcn n (w.2 % n) 0 = n - w.2 % n := by
        have := dcn_large hn0 (w.2 % n) 0 (by omega) (by omega); omega
      have hdy3 : dcn n (w.2 % n) s = w.2 % n - s :=
        dcn_small hn0 (w.2 % n) s (by omega) (by omega)
      have hdy2 : dcn n (w.2 % n) a = min (w.2 % n - a) (n - (w.2 % n - a)) := by
        unfold dcn
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
      have htri := three_x_tri_ineq (n := n) (by omega)
        hg12_lo (by omega) hg23_lo (by omega) hg31_lo (by omega) hgsum w.1
      dsimp only at htri
      rcases htri with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · omega
  -- Helper: any two points in CN3 have canonical y-representatives differing by at most m + 1
  have hrep_val : ∀ y : Int, (y % n ≤ m ∨ m + s + 1 ≤ y % n) →
      let r := if y % n ≤ m then y % n else y % n - n;
      -(m - s) ≤ r ∧ r ≤ m ∧ r % n = y % n := by
    intro y hy
    have ⟨h0, h1⟩ := emod_bounds hn0 y
    dsimp only
    by_cases hle : y % n ≤ m
    · simp only [hle, ↓reduceIte]
      exact ⟨by omega, trivial, Int.emod_emod y n⟩
    · simp only [hle, ↓reduceIte]
      refine ⟨by omega, by omega, ?_⟩
      rw [Int.sub_emod_right, Int.emod_emod]
  have hpair : ∀ w1 w2,
      CN3 n (m + 1) (x1, 0) (x2, a) (x3, s) w1 →
      CN3 n (m + 1) (x1, 0) (x2, a) (x3, s) w2 →
      (if w2.2 % n ≤ m then w2.2 % n else w2.2 % n - n) -
      (if w1.2 % n ≤ m then w1.2 % n else w1.2 % n - n) ≤ m + 1 := by
    intro w1 w2 hw1 hw2
    have hnw1 := hnowrap w1 hw1
    have hnw2 := hnowrap w2 hw2
    have ⟨hr1_lo, hr1_hi, hr1_mod⟩ := hrep_val w1.2 hnw1
    have ⟨hr2_lo, hr2_hi, hr2_mod⟩ := hrep_val w2.2 hnw2
    let r1 := if w1.2 % n ≤ m then w1.2 % n else w1.2 % n - n
    let r2 := if w2.2 % n ≤ m then w2.2 % n else w2.2 % n - n
    change r2 - r1 ≤ m + 1
    by_cases htriv : r1 > 0 ∨ r2 < s
    · omega
    · -- Main case: r1 = -b ≤ 0 and r2 = s + c ≥ s
      let b := -r1
      let c := r2 - s
      have hb0 : 0 ≤ b := by omega
      have hbm : s + b ≤ m := by omega
      have hc0 : 0 ≤ c := by omega
      have hcm : s + c ≤ m := by omega
      rcases hw1 with ⟨h11, h12, h13⟩
      rcases hw2 with ⟨h21, h22, h23⟩
      simp only [dist] at h11 h12 h13 h21 h22 h23
      rw [← dcn_mod_left (a := w1.2), ← hr1_mod, dcn_mod_left] at h11 h12 h13
      rw [← dcn_mod_left (a := w2.2), ← hr2_mod, dcn_mod_left] at h21 h22 h23
      have hy11 : dcn n r1 0 = b := by
        rw [dcn_symm hn0]; have := dcn_small hn0 0 r1 (by omega) (by omega); omega
      have hy12 : dcn n r1 a = a + b := by
        rw [dcn_symm hn0]; have := dcn_small hn0 a r1 (by omega) (by omega); omega
      have hy13 : dcn n r1 s = s + b := by
        rw [dcn_symm hn0]; have := dcn_small hn0 s r1 (by omega) (by omega); omega
      have hy21 : dcn n r2 0 = s + c := by
        have := dcn_small hn0 r2 0 (by omega) (by omega); omega
      have hy22 : dcn n r2 a = s - a + c := by
        have := dcn_small hn0 r2 a (by omega) (by omega); omega
      have hy23 : dcn n r2 s = c := by
        have := dcn_small hn0 r2 s (by omega) (by omega); omega
      have h11' : dcn n w1.1 x1 + b ≤ m + 1 := by rw [← hy11]; exact h11
      have h12' : dcn n w1.1 x2 + (a + b) ≤ m + 1 := by rw [← hy12]; exact h12
      have h13' : dcn n w1.1 x3 + (s + b) ≤ m + 1 := by rw [← hy13]; exact h13
      have h21' : dcn n w2.1 x1 + (s + c) ≤ m + 1 := by rw [← hy21]; exact h21
      have h22' : dcn n w2.1 x2 + (s - a + c) ≤ m + 1 := by rw [← hy22]; exact h22
      have h23' : dcn n w2.1 x3 + c ≤ m + 1 := by rw [← hy23]; exact h23
      have htri1 := three_x_tri_ineq (n := n) (by omega)
        hg12_lo (by omega) hg23_lo (by omega) hg31_lo (by omega) hgsum w1.1
      have htri2 := three_x_tri_ineq (n := n) (by omega)
        hg12_lo (by omega) hg23_lo (by omega) hg31_lo (by omega) hgsum w2.1
      have := dcn_nonneg hn0 w1.1 x1
      have := dcn_nonneg hn0 w1.1 x2
      have := dcn_nonneg hn0 w1.1 x3
      have := dcn_nonneg hn0 w2.1 x1
      have := dcn_nonneg hn0 w2.1 x2
      have := dcn_nonneg hn0 w2.1 x3
      dsimp only at htri1 htri2
      rcases htri1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases htri2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        omega
  -- Convert pairwise difference bound on `[-(m - s), m]` into `spanLe n (m + 1)`
  by_cases hne : ∃ w, CN3 n (m + 1) (x1, 0) (x2, a) (x3, s) w
  · have hex_r : ∃ r, -(m - s) ≤ r ∧ r ≤ m ∧
        ∃ w, CN3 n (m + 1) (x1, 0) (x2, a) (x3, s) w ∧
             (if w.2 % n ≤ m then w.2 % n else w.2 % n - n) = r := by
      rcases hne with ⟨w0, hw0⟩
      have ⟨hlo, hhi, _⟩ := hrep_val w0.2 (hnowrap w0 hw0)
      exact ⟨_, hlo, hhi, w0, hw0, rfl⟩
    rcases exists_min_in_range hex_r with ⟨rmin, hrm_lo, hrm_hi, ⟨wmin, hwmin, hrmin_eq⟩, hmin⟩
    refine ⟨rmin, ?_⟩
    intro y ⟨x, hw⟩
    unfold inArc
    have ⟨hr_lo, hr_hi, hr_mod⟩ := hrep_val y (hnowrap (x, y) hw)
    let r := if y % n ≤ m then y % n else y % n - n
    have hr_ge : rmin ≤ r := by
      by_cases hlt : r < rmin
      · exfalso; exact hmin r hr_lo hlt ⟨(x, y), hw, rfl⟩
      · omega
    have hr_le : r - rmin ≤ m + 1 := by
      have hp := hpair wmin (x, y) hwmin hw
      simp only at hp
      omega
    have hmod_eq : (y - rmin) % n = (r - rmin) % n := by
      rw [Int.sub_emod, ← hr_mod, ← Int.sub_emod]
    rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · refine ⟨0, ?_⟩
    intro y ⟨x, hw⟩
    exfalso; exact hne ⟨(x, y), hw⟩

/--
  Lemma 4.2 (Full Unnormalized Odd Common-Neighborhood Span Lemma):
  For all `m ≥ 3`, `n = 2m + 1`, `k = m + 1`, and ANY 3-clique `{u1, u2, u3}` in
  `VR(T_{n,n}; k)` whose `x`-coordinates wind around `C_n` with all three gaps `≤ m - 1`,
  `projY (CN3 n k u1 u2 u3)` has cyclic span `≤ m + 1`.
-/
theorem odd_cn_span_lemma {n m : Int} (hm : m ≥ 3) (hn : n = 2 * m + 1) (u1 u2 u3 : Int × Int)
    (hc12 : dist n u1 u2 ≤ m + 1)
    (hc23 : dist n u2 u3 ≤ m + 1)
    (hc31 : dist n u3 u1 ≤ m + 1)
    (hg12_lo : 1 ≤ dcn n u1.1 u2.1) (hg12_hi : dcn n u1.1 u2.1 ≤ m - 1)
    (hg23_lo : 1 ≤ dcn n u2.1 u3.1) (hg23_hi : dcn n u2.1 u3.1 ≤ m - 1)
    (hg31_lo : 1 ≤ dcn n u3.1 u1.1) (hg31_hi : dcn n u3.1 u1.1 ≤ m - 1)
    (hgsum : dcn n u1.1 u2.1 + dcn n u2.1 u3.1 + dcn n u3.1 u1.1 = n) :
    spanLe n (m + 1) (projY (CN3 n (m + 1) u1 u2 u3)) := by
  have hn0 : n > 0 := by omega
  have hysum : dcn n u1.2 u2.2 + dcn n u2.2 u3.2 + dcn n u3.2 u1.2 ≤ m + 2 := by
    simp only [dist] at hc12 hc23 hc31; omega
  -- Helper reducing any ordered permutation `(v1, v2, v3)` to `odd_cn_span_ordered`
  have hperm : ∀ v1 v2 v3 : Int × Int,
      (∀ w, CN3 n (m + 1) u1 u2 u3 w → CN3 n (m + 1) v1 v2 v3 w) →
      dist n v1 v2 ≤ m + 1 → dist n v2 v3 ≤ m + 1 → dist n v3 v1 ≤ m + 1 →
      1 ≤ dcn n v1.1 v2.1 → dcn n v1.1 v2.1 ≤ m - 1 →
      1 ≤ dcn n v2.1 v3.1 → dcn n v2.1 v3.1 ≤ m - 1 →
      1 ≤ dcn n v3.1 v1.1 → dcn n v3.1 v1.1 ≤ m - 1 →
      dcn n v1.1 v2.1 + dcn n v2.1 v3.1 + dcn n v3.1 v1.1 = n →
      0 ≤ (v2.2 - v1.2) % n →
      (v2.2 - v1.2) % n ≤ (v3.2 - v1.2) % n →
      2 * ((v3.2 - v1.2) % n) ≤ m + 2 →
      spanLe n (m + 1) (projY (CN3 n (m + 1) u1 u2 u3)) := by
    intro v1 v2 v3 hsub hv12 hv23 hv31 h12l h12h h23l h23h h31l h31h hgs ha0 has hs2
    let a := (v2.2 - v1.2) % n
    let s := (v3.2 - v1.2) % n
    have hd12 : dcn n v1.2 v2.2 = a := by
      rw [dcn_symm hn0]; unfold dcn; omega
    have hd31 : dcn n v3.2 v1.2 = s := by
      unfold dcn; omega
    have hd23 : dcn n v2.2 v3.2 = s - a := by
      rw [dcn_symm hn0]; unfold dcn
      have hsp : v3.2 - v2.2 = (v3.2 - v1.2) - (v2.2 - v1.2) := by omega
      have hsu := emod_sub_cases hn0 (v3.2 - v1.2) (v2.2 - v1.2)
      rw [← hsp] at hsu
      have ⟨_, _⟩ := emod_bounds hn0 (v3.2 - v2.2)
      omega
    have hord := odd_cn_span_ordered hm hn ha0 has hs2 h12l h12h h23l h23h h31l h31h hgs
      (by simp only [dist] at hv12; omega)
      (by simp only [dist] at hv23; omega)
      (by simp only [dist] at hv31; omega)
    apply spanLe_shift (c := v1.2)
    apply spanLe_subset _ hord
    intro y ⟨x, hw⟩
    refine ⟨x, ?_⟩
    have ⟨hw1, hw2, hw3⟩ := hsub (x, y + v1.2) hw
    refine ⟨?_, ?_, ?_⟩
    · simp only [dist] at hw1 ⊢
      have hy : dcn n y 0 = dcn n (y + v1.2) v1.2 := by
        rw [← dcn_add_right y 0 v1.2]; simp
      rw [hy]; exact hw1
    · simp only [dist] at hw2 ⊢
      have hy : dcn n y a = dcn n (y + v1.2) v2.2 := by
        change dcn n y ((v2.2 - v1.2) % n) = dcn n (y + v1.2) v2.2
        rw [dcn_mod_right hn0 y (v2.2 - v1.2)]
        rw [← dcn_add_right y (v2.2 - v1.2) v1.2]
        have : v2.2 - v1.2 + v1.2 = v2.2 := by omega
        rw [this]
      rw [hy]; exact hw2
    · simp only [dist] at hw3 ⊢
      have hy : dcn n y s = dcn n (y + v1.2) v3.2 := by
        change dcn n y ((v3.2 - v1.2) % n) = dcn n (y + v1.2) v3.2
        rw [dcn_mod_right hn0 y (v3.2 - v1.2)]
        rw [← dcn_add_right y (v3.2 - v1.2) v1.2]
        have : v3.2 - v1.2 + v1.2 = v3.2 := by omega
        rw [this]
      rw [hy]; exact hw3
  have harc := three_pts_arc_of_sum_lt (n := n) (by omega) u1.2 u2.2 u3.2 (by omega)
  dsimp only at harc
  rcases harc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                   ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hperm u1 u2 u3 (fun _ h => h) hc12 hc23 hc31
      hg12_lo hg12_hi hg23_lo hg23_hi hg31_lo hg31_hi hgsum h1 h2 (by omega)
  · exact hperm u2 u3 u1 (fun _ ⟨a, b, c⟩ => ⟨b, c, a⟩) hc23 hc31 hc12
      hg23_lo hg23_hi hg31_lo hg31_hi hg12_lo hg12_hi (by omega) h1 h2 (by omega)
  · exact hperm u3 u1 u2 (fun _ ⟨a, b, c⟩ => ⟨c, a, b⟩) hc31 hc12 hc23
      hg31_lo hg31_hi hg12_lo hg12_hi hg23_lo hg23_hi (by omega) h1 h2 (by omega)
  · exact hperm u1 u3 u2 (fun _ ⟨a, b, c⟩ => ⟨a, c, b⟩)
      (by rwa [dist_symm hn0]) (by rwa [dist_symm hn0]) (by rwa [dist_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rw [dcn_symm hn0 u1.1 u3.1, dcn_symm hn0 u3.1 u2.1, dcn_symm hn0 u2.1 u1.1]; omega)
      h1 h2 (by omega)
  · exact hperm u2 u1 u3 (fun _ ⟨a, b, c⟩ => ⟨b, a, c⟩)
      (by rwa [dist_symm hn0]) (by rwa [dist_symm hn0]) (by rwa [dist_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rw [dcn_symm hn0 u2.1 u1.1, dcn_symm hn0 u1.1 u3.1, dcn_symm hn0 u3.1 u2.1]; omega)
      h1 h2 (by omega)
  · exact hperm u3 u2 u1 (fun _ ⟨a, b, c⟩ => ⟨c, b, a⟩)
      (by rwa [dist_symm hn0]) (by rwa [dist_symm hn0]) (by rwa [dist_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rw [dcn_symm hn0 u3.1 u2.1, dcn_symm hn0 u2.1 u1.1, dcn_symm hn0 u1.1 u3.1]; omega)
      h1 h2 (by omega)

/-! ### Lemma 4.3: Odd Long-Arc Lemma -/

/--
  Lemma 4.3 (Odd Long-Arc Lemma):
  For all `m ≥ 3`, `n = 2m + 1`, `k = m + 1`, if a clique `S` satisfies `span_y(S) = m + 1`
  (i.e. `spanLe n (m + 1) (projY S)` and `¬ spanLe n m (projY S)`), then `span_x(S) ≤ m + 1`.
-/
theorem odd_long_arc_lemma {n m : Int} (hm : m ≥ 3) (hn : n = 2 * m + 1) (S : Int × Int → Prop)
    (hcl : isClique n (m + 1) S)
    (hy_le : spanLe n (m + 1) (projY S))
    (hy_gt : ¬ spanLe n m (projY S)) :
    spanLe n (m + 1) (projX S) := by
  have hn0 : n > 0 := by omega
  rcases hy_le with ⟨y0, hycov⟩
  -- Both endpoints `y0` and `y0 + m + 1` must be hit by `projY S`
  have hhit0 : ∃ x0 y1, S (x0, y1) ∧ (y1 - y0) % n = 0 := by
    by_cases h : ∃ x0 y1, S (x0, y1) ∧ (y1 - y0) % n = 0
    · exact h
    · exfalso; apply hy_gt; refine ⟨y0 + 1, ?_⟩
      intro y ⟨x, hxy⟩; unfold inArc
      have hyc := hycov y ⟨x, hxy⟩; unfold inArc at hyc
      have hsub := emod_sub_cases hn0 (y - y0) 1
      have hsp : (y - y0) - 1 = y - (y0 + 1) := by omega
      have h1m : (1 : Int) % n = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hsp, h1m] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (y - (y0 + 1))
      by_cases hz : (y - y0) % n = 0
      · exfalso; exact h ⟨x, y, hxy, hz⟩
      · omega
  have hhit1 : ∃ xN yN, S (xN, yN) ∧ (yN - y0) % n = m + 1 := by
    by_cases h : ∃ xN yN, S (xN, yN) ∧ (yN - y0) % n = m + 1
    · exact h
    · exfalso; apply hy_gt; refine ⟨y0, ?_⟩
      intro y ⟨x, hxy⟩; unfold inArc
      have hyc := hycov y ⟨x, hxy⟩; unfold inArc at hyc
      by_cases hm1 : (y - y0) % n = m + 1
      · exfalso; exact h ⟨x, y, hxy, hm1⟩
      · omega
  rcases hhit0 with ⟨x0, y1, hS0, hy1⟩
  rcases hhit1 with ⟨xN, yN, hSN, hyN⟩
  have hdy0N : dcn n y1 yN = m := by
    rw [dcn_symm hn0]; unfold dcn
    have hsp : yN - y1 = (yN - y0) - (y1 - y0) := by omega
    have hsub := emod_sub_cases hn0 (yN - y0) (y1 - y0)
    rw [← hsp, hyN, hy1] at hsub
    have ⟨_, _⟩ := emod_bounds hn0 (yN - y1)
    omega
  have hdx0N : dcn n x0 xN ≤ 1 := by
    have hd := hcl (x0, y1) (xN, yN) hS0 hSN
    simp only [dist] at hd; omega
  have hdx_sum : ∀ wx, projX S wx → dcn n wx x0 + dcn n wx xN ≤ m + 1 := by
    intro wx ⟨wy, hSw⟩
    have hyc := hycov wy ⟨wx, hSw⟩; unfold inArc at hyc
    have hd0 := hcl (wx, wy) (x0, y1) hSw hS0
    have hdN := hcl (wx, wy) (xN, yN) hSw hSN
    simp only [dist] at hd0 hdN
    have hmod_w1 : (wy - y1) % n = (wy - y0) % n := by
      have hsp : wy - y1 = (wy - y0) - (y1 - y0) := by omega
      have hsub := emod_sub_cases hn0 (wy - y0) (y1 - y0)
      rw [← hsp, hy1] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (wy - y1)
      omega
    have hmod_wN : (yN - wy) % n = m + 1 - (wy - y0) % n := by
      have hsp : yN - wy = (yN - y0) - (wy - y0) := by omega
      have hsub := emod_sub_cases hn0 (yN - y0) (wy - y0)
      rw [← hsp, hyN] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (yN - wy)
      omega
    by_cases hw0 : (wy - y0) % n = 0
    · have hdyN : dcn n wy yN = m := by
        rw [dcn_symm hn0]; unfold dcn; rw [hmod_wN, hw0]; omega
      have htri := dcn_triangle hn0 wx xN x0
      rw [dcn_symm hn0 xN x0] at htri
      omega
    · by_cases hwm1 : (wy - y0) % n = m + 1
      · have hdy0 : dcn n wy y1 = m := by
          unfold dcn; rw [hmod_w1, hwm1]; omega
        have htri := dcn_triangle hn0 wx x0 xN
        omega
      · have hdy0 : dcn n wy y1 = (wy - y0) % n := by
          unfold dcn; rw [hmod_w1]; omega
        have hdyN : dcn n wy yN = m + 1 - (wy - y0) % n := by
          rw [dcn_symm hn0]; unfold dcn; rw [hmod_wN]; omega
        omega
  -- Now dcn n wx x0 + dcn n wx xN ≤ m + 1 with dcn n x0 xN ≤ 1 gives spanLe n (m + 1) (projX S)
  have hmod0N : (xN - x0) % n = 0 ∨ (xN - x0) % n = 1 ∨ (xN - x0) % n = n - 1 := by
    rw [dcn_symm hn0] at hdx0N; unfold dcn at hdx0N
    have ⟨_, _⟩ := emod_bounds hn0 (xN - x0)
    omega
  rcases hmod0N with hc0 | hc1 | hcm1
  · refine ⟨x0 - (m + 1) / 2, ?_⟩
    intro wx hwx; unfold inArc
    have hsum := hdx_sum wx hwx
    have hdx_eq : dcn n wx xN = dcn n wx x0 := by
      unfold dcn
      have hsp : wx - xN = (wx - x0) - (xN - x0) := by omega
      have hsub := emod_sub_cases hn0 (wx - x0) (xN - x0)
      rw [← hsp, hc0] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 (wx - x0)
      have ⟨_, _⟩ := emod_bounds hn0 (wx - xN)
      omega
    rw [hdx_eq] at hsum; unfold dcn at hsum
    have hadd := emod_add_cases hn0 (wx - x0) ((m + 1) / 2)
    have hsp : (wx - x0) + (m + 1) / 2 = wx - (x0 - (m + 1) / 2) := by omega
    have hhm : ((m + 1) / 2) % n = (m + 1) / 2 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsp, hhm] at hadd
    have ⟨_, _⟩ := emod_bounds hn0 (wx - x0)
    have ⟨_, _⟩ := emod_bounds hn0 (wx - (x0 - (m + 1) / 2))
    omega
  · refine ⟨x0 - m / 2, ?_⟩
    intro wx hwx; unfold inArc
    have hsum := hdx_sum wx hwx
    unfold dcn at hsum
    have hsub := emod_sub_cases hn0 (wx - x0) (xN - x0)
    have hsp1 : (wx - x0) - (xN - x0) = wx - xN := by omega
    rw [hsp1, hc1] at hsub
    have hadd := emod_add_cases hn0 (wx - x0) (m / 2)
    have hsp2 : (wx - x0) + m / 2 = wx - (x0 - m / 2) := by omega
    have hhm : (m / 2) % n = m / 2 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsp2, hhm] at hadd
    have ⟨_, _⟩ := emod_bounds hn0 (wx - x0)
    have ⟨_, _⟩ := emod_bounds hn0 (wx - xN)
    have ⟨_, _⟩ := emod_bounds hn0 (wx - (x0 - m / 2))
    omega
  · refine ⟨x0 - (m / 2 + 1), ?_⟩
    intro wx hwx; unfold inArc
    have hsum := hdx_sum wx hwx
    unfold dcn at hsum
    have hsub := emod_sub_cases hn0 (wx - x0) (xN - x0)
    have hsp1 : (wx - x0) - (xN - x0) = wx - xN := by omega
    rw [hsp1, hcm1] at hsub
    have hadd := emod_add_cases hn0 (wx - x0) (m / 2 + 1)
    have hsp2 : (wx - x0) + (m / 2 + 1) = wx - (x0 - (m / 2 + 1)) := by omega
    have hhm : (m / 2 + 1) % n = m / 2 + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsp2, hhm] at hadd
    have ⟨_, _⟩ := emod_bounds hn0 (wx - x0)
    have ⟨_, _⟩ := emod_bounds hn0 (wx - xN)
    have ⟨_, _⟩ := emod_bounds hn0 (wx - (x0 - (m / 2 + 1)))
    omega

/-! ### Lemma 4.4: Odd Antipodal-Pair Lemma -/

/--
  Normalized core of Lemma 4.4:
  In `T_{2m+1, 2m+1}` (`m ≥ 3, k = m + 1`), if an outside clique `S` contains `(0, 0)` and
  `(m, yq)` with `yq ∈ {0, 1}`, then `span_y(S) ≤ m + 1`.
-/
theorem odd_antipodal_pair_norm {n m yq : Int} (hm : m ≥ 3) (hn : n = 2 * m + 1)
    (hyq : yq = 0 ∨ yq = 1)
    (S : Int × Int → Prop) (hcl : isClique n (m + 1) S)
    (hx_gt : ¬ spanLe n m (projX S))
    (hp : S (0, 0)) (hq : S (m, yq)) :
    spanLe n (m + 1) (projY S) := by
  have hn0 : n > 0 := by omega
  -- Every point of S has d_y(wy, 0) + d_y(wy, yq) ≤ m + 2, and ≤ m + 1 if wx % n ∈ [m+1, 2m]
  have hdy_bound : ∀ wx wy, S (wx, wy) →
      dcn n wy 0 + dcn n wy yq ≤ (if wx % n ≤ m then m + 2 else m + 1) := by
    intro wx wy hS
    have h1 := hcl (wx, wy) (0, 0) hS hp
    have h2 := hcl (wx, wy) (m, yq) hS hq
    simp only [dist] at h1 h2
    rw [← dcn_mod_left (a := wx) (b := 0)] at h1
    rw [← dcn_mod_left (a := wx) (b := m)] at h2
    have ⟨h0, h1'⟩ := emod_bounds hn0 wx
    have hdx1 : dcn n (wx % n) 0 = min (wx % n) (n - wx % n) := by
      unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt h0 h1']
    have hdx2 : dcn n (wx % n) m = min ((wx % n - m) % n) (n - (wx % n - m) % n) := rfl
    have hmod2 : (wx % n - m) % n = wx % n - m ∨ (wx % n - m) % n = wx % n - m + n := by
      by_cases h : m ≤ wx % n
      · left; exact Int.emod_eq_of_lt (by omega) (by omega)
      · right; exact emod_eq_shift (by omega) (by omega)
    have ⟨_, _⟩ := emod_bounds hn0 (wx % n - m)
    by_cases hle : wx % n ≤ m
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; omega
  -- Since ¬ spanLe n m (projX S), S must contain a point w_long with wx % n ∈ [m+1, 2m]
  have hlong : ∃ wl : Int × Int, S wl ∧ m + 1 ≤ wl.1 % n := by
    by_cases h : ∃ wl : Int × Int, S wl ∧ m + 1 ≤ wl.1 % n
    · exact h
    · exfalso; apply hx_gt; refine ⟨0, ?_⟩
      intro x ⟨y, hxy⟩; unfold inArc
      rw [Int.sub_zero]
      have ⟨_, _⟩ := emod_bounds hn0 x
      by_cases hgt : m + 1 ≤ x % n
      · exfalso; exact h ⟨(x, y), hxy, hgt⟩
      · omega
  rcases hlong with ⟨⟨wlx, wly⟩, hSl, hwlx_ge⟩
  simp only at hwlx_ge
  have ⟨_, hwlx_lt⟩ := emod_bounds hn0 wlx
  -- Split by parity of m and value of yq ∈ {0, 1}
  rcases hyq with rfl | rfl
  · -- yq = 0: split m = 2r + 1 (Case I) vs m = 2r (Case IV)
    by_cases hodd : m % 2 = 1
    · -- Case I: m = 2r + 1, 2 * dcn n wy 0 ≤ m + 2 ⇒ dcn n wy 0 ≤ (m + 1) / 2
      let r := m / 2
      refine ⟨-(r + 1), ?_⟩
      intro wy ⟨wx, hS⟩; unfold inArc
      have hb := hdy_bound wx wy hS
      have hd : dcn n wy 0 ≤ r + 1 := by
        split at hb <;> omega
      unfold dcn at hd; rw [Int.sub_zero] at hd
      have hadd := emod_add_cases hn0 wy (r + 1)
      have hsp : wy + (r + 1) = wy - -(r + 1) := by omega
      have hrm : (r + 1) % n = r + 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hsp, hrm] at hadd
      have ⟨_, _⟩ := emod_bounds hn0 wy
      have ⟨_, _⟩ := emod_bounds hn0 (wy - -(r + 1))
      omega
    · -- Case IV: m = 2r (r ≥ 2), dcn n wy 0 ≤ r + 1; cannot hit both +(r+1) and -(r+1)
      let r := m / 2
      have hm_eq : m = 2 * r := by omega
      have hnot_both : ¬ ((∃ x1 y1, S (x1, y1) ∧ y1 % n = r + 1) ∧
                          (∃ x2 y2, S (x2, y2) ∧ y2 % n = n - (r + 1))) := by
        rintro ⟨⟨x1, y1, hS1, hy1⟩, ⟨x2, y2, hS2, hy2⟩⟩
        -- Unique x-coordinate of any point with y ≡ ±(r+1) is x ≡ r (mod n)
        have hx_unique : ∀ x y, S (x, y) → dcn n y 0 = r + 1 → x % n = r := by
          intro x y hS hdy
          have h1 := hcl (x, y) (0, 0) hS hp
          have h2 := hcl (x, y) (m, 0) hS hq
          simp only [dist] at h1 h2
          rw [← dcn_mod_left (a := x) (b := 0)] at h1
          rw [← dcn_mod_left (a := x) (b := m)] at h2
          have ⟨h0, h1'⟩ := emod_bounds hn0 x
          have hdx1 : dcn n (x % n) 0 = min (x % n) (n - x % n) := by
            unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt h0 h1']
          have hdx2 : dcn n (x % n) m = min ((x % n - m) % n) (n - (x % n - m) % n) := rfl
          have hmod2 : (x % n - m) % n = x % n - m ∨ (x % n - m) % n = x % n - m + n := by
            by_cases h : m ≤ x % n
            · left; exact Int.emod_eq_of_lt (by omega) (by omega)
            · right; exact emod_eq_shift (by omega) (by omega)
          have ⟨_, _⟩ := emod_bounds hn0 (x % n - m)
          omega
        have hx1 : x1 % n = r := hx_unique x1 y1 hS1 (by
          unfold dcn; rw [Int.sub_zero, hy1]; omega)
        have hx2 : x2 % n = r := hx_unique x2 y2 hS2 (by
          unfold dcn; rw [Int.sub_zero, hy2]; omega)
        -- Long-arc point (wlx, wly) contradicts d(wl, v+) + d(wl, v-) ≤ 2(m+1)
        have hbl := hdy_bound wlx wly hSl
        have hnotle : ¬ wlx % n ≤ m := by omega
        simp only [hnotle, ↓reduceIte] at hbl
        have hdy_wl : dcn n wly 0 ≤ r := by omega
        have ⟨hwly0, hwly1⟩ := emod_bounds hn0 wly
        have hwly_range : wly % n ≤ r ∨ n - r ≤ wly % n := by
          unfold dcn at hdy_wl; rw [Int.sub_zero] at hdy_wl; omega
        have hd1 := hcl (wlx, wly) (x1, y1) hSl hS1
        have hd2 := hcl (wlx, wly) (x2, y2) hSl hS2
        simp only [dist] at hd1 hd2
        rw [← dcn_mod_left (a := wlx), ← dcn_mod_right hn0 (b := x1), hx1] at hd1
        rw [← dcn_mod_left (a := wlx), ← dcn_mod_right hn0 (b := x2), hx2] at hd2
        rw [← dcn_mod_left (a := wly), ← dcn_mod_right hn0 (b := y1), hy1] at hd1
        rw [← dcn_mod_left (a := wly), ← dcn_mod_right hn0 (b := y2), hy2] at hd2
        have hdx_wl : dcn n (wlx % n) r ≥ r + 1 := by
          unfold dcn
          rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        have hdy_sum : dcn n (wly % n) (r + 1) + dcn n (wly % n) (n - (r + 1)) ≥ 2 * r + 1 := by
          rcases hwly_range with hlo | hhi
          · have ha : dcn n (wly % n) (r + 1) = r + 1 - wly % n := by
              rw [dcn_symm hn0]; have := dcn_small hn0 (r + 1) (wly % n) (by omega) (by omega); omega
            have hb : dcn n (wly % n) (n - (r + 1)) =
                min (n - (r + 1) - wly % n) (r + 1 + wly % n) := by
              rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
            omega
          · have ha : dcn n (wly % n) (n - (r + 1)) = wly % n - (n - (r + 1)) := by
              have := dcn_small hn0 (wly % n) (n - (r + 1)) (by omega) (by omega); omega
            have hb : dcn n (wly % n) (r + 1) =
                min (wly % n - (r + 1)) (n - (wly % n - (r + 1))) := by
              unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
            omega
        omega
      by_cases hpos : ∃ x1 y1, S (x1, y1) ∧ y1 % n = r + 1
      · -- No y ≡ n - (r + 1), so projY S ⊆ [-r, r + 1]
        refine ⟨-r, ?_⟩
        intro wy ⟨wx, hS⟩; unfold inArc
        have hb := hdy_bound wx wy hS
        have hd : dcn n wy 0 ≤ r + 1 := by split at hb <;> omega
        unfold dcn at hd; rw [Int.sub_zero] at hd
        have hadd := emod_add_cases hn0 wy r
        have hsp : wy + r = wy - -r := by omega
        have hrm : r % n = r := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hsp, hrm] at hadd
        have ⟨_, _⟩ := emod_bounds hn0 wy
        have ⟨_, _⟩ := emod_bounds hn0 (wy - -r)
        by_cases hbad : wy % n = n - (r + 1)
        · exfalso; exact hnot_both ⟨hpos, ⟨wx, wy, hS, hbad⟩⟩
        · omega
      · -- No y ≡ r + 1, so projY S ⊆ [-(r + 1), r]
        refine ⟨-(r + 1), ?_⟩
        intro wy ⟨wx, hS⟩; unfold inArc
        have hb := hdy_bound wx wy hS
        have hd : dcn n wy 0 ≤ r + 1 := by split at hb <;> omega
        unfold dcn at hd; rw [Int.sub_zero] at hd
        have hadd := emod_add_cases hn0 wy (r + 1)
        have hsp : wy + (r + 1) = wy - -(r + 1) := by omega
        have hrm : (r + 1) % n = r + 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hsp, hrm] at hadd
        have ⟨_, _⟩ := emod_bounds hn0 wy
        have ⟨_, _⟩ := emod_bounds hn0 (wy - -(r + 1))
        by_cases hbad : wy % n = r + 1
        · exfalso; exact hpos ⟨wx, wy, hS, hbad⟩
        · omega
  · -- yq = 1: split m = 2r (Case II) vs m = 2r + 1 (Case III)
    by_cases heven : m % 2 = 0
    · -- Case II: m = 2r, d_y(wy, 0) + d_y(wy, 1) ≤ 2r + 2 ⇒ wy ∈ [-r, r + 1]
      let r := m / 2
      refine ⟨-r, ?_⟩
      intro wy ⟨wx, hS⟩; unfold inArc
      have hb := hdy_bound wx wy hS
      have hsum : dcn n wy 0 + dcn n wy 1 ≤ m + 2 := by split at hb <;> omega
      rw [← dcn_mod_left (a := wy) (b := 0), ← dcn_mod_left (a := wy) (b := 1)] at hsum
      have ⟨h0, h1⟩ := emod_bounds hn0 wy
      have hd0 : dcn n (wy % n) 0 = min (wy % n) (n - wy % n) := by
        unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt h0 h1]
      have hd1 : dcn n (wy % n) 1 = min ((wy % n - 1) % n) (n - (wy % n - 1) % n) := rfl
      have hmod1 : (wy % n - 1) % n = wy % n - 1 ∨ (wy % n - 1) % n = wy % n - 1 + n := by
        by_cases h : 1 ≤ wy % n
        · left; exact Int.emod_eq_of_lt (by omega) (by omega)
        · right; exact emod_eq_shift (by omega) (by omega)
      have ⟨_, _⟩ := emod_bounds hn0 (wy % n - 1)
      have hadd := emod_add_cases hn0 wy r
      have hsp : wy + r = wy - -r := by omega
      have hrm : r % n = r := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hsp, hrm] at hadd
      have ⟨_, _⟩ := emod_bounds hn0 (wy - -r)
      omega
    · -- Case III: m = 2r + 1 (r ≥ 1), wy ∈ [-(r + 1), r + 2]; cannot hit both -(r + 1) and r + 2
      let r := m / 2
      have hm_eq : m = 2 * r + 1 := by omega
      have hrange : ∀ wx wy, S (wx, wy) →
          wy % n ≤ r + 2 ∨ n - (r + 1) ≤ wy % n := by
        intro wx wy hS
        have hb := hdy_bound wx wy hS
        have hsum : dcn n wy 0 + dcn n wy 1 ≤ m + 2 := by split at hb <;> omega
        rw [← dcn_mod_left (a := wy) (b := 0), ← dcn_mod_left (a := wy) (b := 1)] at hsum
        have ⟨h0, h1⟩ := emod_bounds hn0 wy
        have hd0 : dcn n (wy % n) 0 = min (wy % n) (n - wy % n) := by
          unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt h0 h1]
        have hd1 : dcn n (wy % n) 1 = min ((wy % n - 1) % n) (n - (wy % n - 1) % n) := rfl
        have hmod1 : (wy % n - 1) % n = wy % n - 1 ∨ (wy % n - 1) % n = wy % n - 1 + n := by
          by_cases h : 1 ≤ wy % n
          · left; exact Int.emod_eq_of_lt (by omega) (by omega)
          · right; exact emod_eq_shift (by omega) (by omega)
        have ⟨_, _⟩ := emod_bounds hn0 (wy % n - 1)
        omega
      have hnot_both : ¬ ((∃ x1 y1, S (x1, y1) ∧ y1 % n = r + 2) ∧
                          (∃ x2 y2, S (x2, y2) ∧ y2 % n = n - (r + 1))) := by
        rintro ⟨⟨x1, y1, hS1, hy1⟩, ⟨x2, y2, hS2, hy2⟩⟩
        have hx1 : x1 % n = r := by
          have h1 := hcl (x1, y1) (0, 0) hS1 hp
          have h2 := hcl (x1, y1) (m, 1) hS1 hq
          simp only [dist] at h1 h2
          rw [← dcn_mod_left (a := x1) (b := 0), ← dcn_mod_left (a := y1) (b := 0), hy1] at h1
          rw [← dcn_mod_left (a := x1) (b := m), ← dcn_mod_left (a := y1) (b := 1), hy1] at h2
          have hdy1 : dcn n (r + 2) 0 = r + 2 := by
            have := dcn_small hn0 (r + 2) 0 (by omega) (by omega); omega
          have hdy2 : dcn n (r + 2) 1 = r + 1 := by
            have := dcn_small hn0 (r + 2) 1 (by omega) (by omega); omega
          have ⟨h0, h1'⟩ := emod_bounds hn0 x1
          have hdx1 : dcn n (x1 % n) 0 = min (x1 % n) (n - x1 % n) := by
            unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt h0 h1']
          have hdx2 : dcn n (x1 % n) m = min ((x1 % n - m) % n) (n - (x1 % n - m) % n) := rfl
          have hmod2 : (x1 % n - m) % n = x1 % n - m ∨ (x1 % n - m) % n = x1 % n - m + n := by
            by_cases h : m ≤ x1 % n
            · left; exact Int.emod_eq_of_lt (by omega) (by omega)
            · right; exact emod_eq_shift (by omega) (by omega)
          have ⟨_, _⟩ := emod_bounds hn0 (x1 % n - m)
          omega
        have hx2 : x2 % n = r + 1 := by
          have h1 := hcl (x2, y2) (0, 0) hS2 hp
          have h2 := hcl (x2, y2) (m, 1) hS2 hq
          simp only [dist] at h1 h2
          rw [← dcn_mod_left (a := x2) (b := 0), ← dcn_mod_left (a := y2) (b := 0), hy2] at h1
          rw [← dcn_mod_left (a := x2) (b := m), ← dcn_mod_left (a := y2) (b := 1), hy2] at h2
          have hdy1 : dcn n (n - (r + 1)) 0 = r + 1 := by
            have := dcn_large hn0 (n - (r + 1)) 0 (by omega) (by omega); omega
          have hdy2 : dcn n (n - (r + 1)) 1 = r + 2 := by
            have := dcn_large hn0 (n - (r + 1)) 1 (by omega) (by omega); omega
          have ⟨h0, h1'⟩ := emod_bounds hn0 x2
          have hdx1 : dcn n (x2 % n) 0 = min (x2 % n) (n - x2 % n) := by
            unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt h0 h1']
          have hdx2 : dcn n (x2 % n) m = min ((x2 % n - m) % n) (n - (x2 % n - m) % n) := rfl
          have hmod2 : (x2 % n - m) % n = x2 % n - m ∨ (x2 % n - m) % n = x2 % n - m + n := by
            by_cases h : m ≤ x2 % n
            · left; exact Int.emod_eq_of_lt (by omega) (by omega)
            · right; exact emod_eq_shift (by omega) (by omega)
          have ⟨_, _⟩ := emod_bounds hn0 (x2 % n - m)
          omega
        have hbl := hdy_bound wlx wly hSl
        have hnotle : ¬ wlx % n ≤ m := by omega
        simp only [hnotle, ↓reduceIte] at hbl
        have ⟨hwly0, hwly1⟩ := emod_bounds hn0 wly
        have hwly_range : wly % n ≤ r + 1 ∨ n - r ≤ wly % n := by
          rw [← dcn_mod_left (a := wly) (b := 0), ← dcn_mod_left (a := wly) (b := 1)] at hbl
          have hd0 : dcn n (wly % n) 0 = min (wly % n) (n - wly % n) := by
            unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt hwly0 hwly1]
          have hd1 : dcn n (wly % n) 1 = min ((wly % n - 1) % n) (n - (wly % n - 1) % n) := rfl
          have hmod1 : (wly % n - 1) % n = wly % n - 1 ∨ (wly % n - 1) % n = wly % n - 1 + n := by
            by_cases h : 1 ≤ wly % n
            · left; exact Int.emod_eq_of_lt (by omega) (by omega)
            · right; exact emod_eq_shift (by omega) (by omega)
          have ⟨_, _⟩ := emod_bounds hn0 (wly % n - 1)
          omega
        have hd1 := hcl (wlx, wly) (x1, y1) hSl hS1
        have hd2 := hcl (wlx, wly) (x2, y2) hSl hS2
        simp only [dist] at hd1 hd2
        rw [← dcn_mod_left (a := wlx), ← dcn_mod_right hn0 (b := x1), hx1] at hd1
        rw [← dcn_mod_left (a := wlx), ← dcn_mod_right hn0 (b := x2), hx2] at hd2
        rw [← dcn_mod_left (a := wly), ← dcn_mod_right hn0 (b := y1), hy1] at hd1
        rw [← dcn_mod_left (a := wly), ← dcn_mod_right hn0 (b := y2), hy2] at hd2
        have hdx_sum : dcn n (wlx % n) r + dcn n (wlx % n) (r + 1) ≥ 2 * r + 3 := by
          have hd_a : dcn n (wlx % n) r = min (wlx % n - r) (n - (wlx % n - r)) := by
            unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
          have hd_b : dcn n (wlx % n) (r + 1) = min (wlx % n - (r + 1)) (n - (wlx % n - (r + 1))) := by
            unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        have hdy_sum : dcn n (wly % n) (r + 2) + dcn n (wly % n) (n - (r + 1)) ≥ 2 * r + 2 := by
          rcases hwly_range with hlo | hhi
          · have ha : dcn n (wly % n) (r + 2) = r + 2 - wly % n := by
              rw [dcn_symm hn0]; have := dcn_small hn0 (r + 2) (wly % n) (by omega) (by omega); omega
            have hb : dcn n (wly % n) (n - (r + 1)) =
                min (n - (r + 1) - wly % n) (r + 1 + wly % n) := by
              rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
            omega
          · have ha : dcn n (wly % n) (n - (r + 1)) = wly % n - (n - (r + 1)) := by
              have := dcn_small hn0 (wly % n) (n - (r + 1)) (by omega) (by omega); omega
            have hb : dcn n (wly % n) (r + 2) =
                min (wly % n - (r + 2)) (n - (wly % n - (r + 2))) := by
              unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
            omega
        omega
      by_cases hpos : ∃ x1 y1, S (x1, y1) ∧ y1 % n = r + 2
      · refine ⟨-r, ?_⟩
        intro wy ⟨wx, hS⟩; unfold inArc
        have hr := hrange wx wy hS
        have hadd := emod_add_cases hn0 wy r
        have hsp : wy + r = wy - -r := by omega
        have hrm : r % n = r := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hsp, hrm] at hadd
        have ⟨_, _⟩ := emod_bounds hn0 wy
        have ⟨_, _⟩ := emod_bounds hn0 (wy - -r)
        by_cases hbad : wy % n = n - (r + 1)
        · exfalso; exact hnot_both ⟨hpos, ⟨wx, wy, hS, hbad⟩⟩
        · omega
      · refine ⟨-(r + 1), ?_⟩
        intro wy ⟨wx, hS⟩; unfold inArc
        have hr := hrange wx wy hS
        have hadd := emod_add_cases hn0 wy (r + 1)
        have hsp : wy + (r + 1) = wy - -(r + 1) := by omega
        have hrm : (r + 1) % n = r + 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hsp, hrm] at hadd
        have ⟨_, _⟩ := emod_bounds hn0 wy
        have ⟨_, _⟩ := emod_bounds hn0 (wy - -(r + 1))
        by_cases hbad : wy % n = r + 2
        · exfalso; exact hpos ⟨wx, wy, hS, hbad⟩
        · omega

/--
  Lemma 4.4 (Full Unnormalized Odd Antipodal-Pair Lemma):
  For all `m ≥ 3`, `n = 2m + 1`, `k = m + 1`, if an outside clique `S` contains two points
  `p, q` with `dcn n p.1 q.1 = m`, then `span_y(S) ≤ m + 1` and `span_x(S) ≤ m + 1`.
-/
theorem odd_antipodal_pair_lemma {n m : Int} (hm : m ≥ 3) (hn : n = 2 * m + 1)
    (S : Int × Int → Prop)
    (hcl : isClique n (m + 1) S)
    (hx_gt : ¬ spanLe n m (projX S))
    (hy_gt : ¬ spanLe n m (projY S))
    (p q : Int × Int) (hp : S p) (hq : S q) (hanti : dcn n p.1 q.1 = m) :
    spanLe n (m + 1) (projY S) ∧ spanLe n (m + 1) (projX S) := by
  have hn0 : n > 0 := by omega
  have hdy_pq : dcn n p.2 q.2 ≤ 1 := by
    have hd := hcl p q hp hq; simp only [dist] at hd; omega
  -- Helper: apply `odd_antipodal_pair_norm` after sign flips `ex, ey ∈ {1, -1}` and shift `-p`
  have hreduct : ∀ (ex ey : Int), (ex = 1 ∨ ex = -1) → (ey = 1 ∨ ey = -1) →
      (ex * (q.1 - p.1)) % n = m →
      ((ey * (q.2 - p.2)) % n = 0 ∨ (ey * (q.2 - p.2)) % n = 1) →
      spanLe n (m + 1) (projY S) := by
    intro ex ey hex hey hqm hyqm
    let S' : Int × Int → Prop := fun z =>
      ∃ u : Int × Int, S u ∧ (ex * (u.1 - p.1)) % n = z.1 % n ∧ (ey * (u.2 - p.2)) % n = z.2 % n
    have hmul_dcn : ∀ (e a b : Int), (e = 1 ∨ e = -1) → dcn n (e * a) (e * b) = dcn n a b := by
      intro e a b he
      rcases he with rfl | rfl
      · simp
      · have h1 : -1 * a = -a := by omega
        have h2 : -1 * b = -b := by omega
        rw [h1, h2, dcn_neg hn0]
    have hcl' : isClique n (m + 1) S' := by
      intro z1 z2 ⟨u1, hu1, h1x, h1y⟩ ⟨u2, hu2, h2x, h2y⟩
      have hd := hcl u1 u2 hu1 hu2
      simp only [dist] at hd ⊢
      have hx : dcn n z1.1 z2.1 = dcn n u1.1 u2.1 := by
        rw [← dcn_mod_left, ← dcn_mod_right hn0, ← h1x, ← h2x, dcn_mod_left, dcn_mod_right hn0]
        rw [hmul_dcn ex _ _ hex, dcn_sub_right]
      have hy : dcn n z1.2 z2.2 = dcn n u1.2 u2.2 := by
        rw [← dcn_mod_left, ← dcn_mod_right hn0, ← h1y, ← h2y, dcn_mod_left, dcn_mod_right hn0]
        rw [hmul_dcn ey _ _ hey, dcn_sub_right]
      omega
    have hx_gt' : ¬ spanLe n m (projX S') := by
      intro hsp
      apply hx_gt
      have h1 : spanLe n m (fun x => projX S (ex * x + p.1)) := by
        apply spanLe_subset _ hsp
        intro x ⟨y, hSy⟩
        refine ⟨ey * (y - p.2), (ex * x + p.1, y), hSy, ?_, rfl⟩
        have : ex * (ex * x + p.1 - p.1) = x := by
          rcases hex with rfl | rfl <;> omega
        rw [this]
      rcases hex with rfl | rfl
      · apply spanLe_shift (c := p.1)
        simpa using h1
      · apply spanLe_shift (c := p.1)
        apply spanLe_neg hn0 (by omega) (by omega)
        have heq : (fun x => projX S (-x + p.1)) = (fun x => projX S (-1 * x + p.1)) := by
          funext x; congr 1; omega
        rwa [heq]
    have hp' : S' (0, 0) := ⟨p, hp, by simp, by simp⟩
    have hq' : S' (m, (ey * (q.2 - p.2)) % n) := by
      refine ⟨q, hq, ?_, ?_⟩
      · rw [hqm, Int.emod_eq_of_lt (by omega) (by omega)]
      · rw [Int.emod_emod]
    have hsp' := odd_antipodal_pair_norm hm hn hyqm S' hcl' hx_gt' hp' hq'
    have h1 : spanLe n (m + 1) (fun y => projY S (ey * y + p.2)) := by
      apply spanLe_subset _ hsp'
      intro y ⟨x, hSx⟩
      refine ⟨ex * (x - p.1), (x, ey * y + p.2), hSx, rfl, ?_⟩
      have : ey * (ey * y + p.2 - p.2) = y := by
        rcases hey with rfl | rfl <;> omega
      rw [this]
    rcases hey with rfl | rfl
    · apply spanLe_shift (c := p.2); simpa using h1
    · apply spanLe_shift (c := p.2)
      apply spanLe_neg hn0 (by omega) (by omega)
      have heq : (fun y => projY S (-y + p.2)) = (fun y => projY S (-1 * y + p.2)) := by
        funext y; congr 1; omega
      rwa [heq]
  have hy_le : spanLe n (m + 1) (projY S) := by
    have hxq : (q.1 - p.1) % n = m ∨ (-(q.1 - p.1)) % n = m := by
      rw [dcn_symm hn0] at hanti; unfold dcn at hanti
      have ⟨_, _⟩ := emod_bounds hn0 (q.1 - p.1)
      have hneg := emod_neg_cases hn0 (q.1 - p.1)
      omega
    have hyq : ((q.2 - p.2) % n = 0 ∨ (q.2 - p.2) % n = 1) ∨
               ((-(q.2 - p.2)) % n = 0 ∨ (-(q.2 - p.2)) % n = 1) := by
      rw [dcn_symm hn0] at hdy_pq; unfold dcn at hdy_pq
      have ⟨_, _⟩ := emod_bounds hn0 (q.2 - p.2)
      have hneg := emod_neg_cases hn0 (q.2 - p.2)
      omega
    rcases hxq with hx1 | hxm1 <;> rcases hyq with hy1 | hym1
    · exact hreduct 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using hx1) (by simpa using hy1)
    · exact hreduct 1 (-1) (Or.inl rfl) (Or.inr rfl) (by simpa using hx1)
        (by simp only [Int.neg_mul, Int.one_mul]; exact hym1)
    · exact hreduct (-1) 1 (Or.inr rfl) (Or.inl rfl)
        (by simp only [Int.neg_mul, Int.one_mul]; exact hxm1)
        (by simpa using hy1)
    · exact hreduct (-1) (-1) (Or.inr rfl) (Or.inr rfl)
        (by simp only [Int.neg_mul, Int.one_mul]; exact hxm1)
        (by simp only [Int.neg_mul, Int.one_mul]; exact hym1)
  exact ⟨hy_le, odd_long_arc_lemma hm hn S hcl hy_le hy_gt⟩

/-! ### Corollary 4.5: Odd No-Superspan Theorem -/

/--
  Corollary 4.5 (Odd No-Superspan Theorem):
  For ALL `m ≥ 3` and ANY outside clique `S ∈ VR(T_{2m+1, 2m+1}; m+1) \ U`,
  both projections have exact cyclic span `m + 1`:
  `spanLe n (m + 1) (projX S)` and `spanLe n (m + 1) (projY S)`.
-/
theorem odd_no_superspan {n m : Int} (hm : m ≥ 3) (hn : n = 2 * m + 1) (S : Int × Int → Prop)
    (hcl : isClique n (m + 1) S)
    (hx_gt : ¬ spanLe n m (projX S))
    (hy_gt : ¬ spanLe n m (projY S)) :
    spanLe n (m + 1) (projX S) ∧ spanLe n (m + 1) (projY S) := by
  have hn0 : n > 0 := by omega
  -- Helper proving `spanLe n (m + 1) (projX S)` for any outside clique `S`
  have hmain : ∀ T : Int × Int → Prop,
      isClique n (m + 1) T →
      ¬ spanLe n m (projX T) →
      ¬ spanLe n m (projY T) →
      spanLe n (m + 1) (projX T) := by
    intro T hT hxT hyT
    by_cases hsp : spanLe n (m + 1) (projX T)
    · exact hsp
    · exfalso
      by_cases hanti : ∃ p q, T p ∧ T q ∧ dcn n p.1 q.1 = m
      · rcases hanti with ⟨p, q, hp, hq, ha⟩
        exact hsp (odd_antipodal_pair_lemma hm hn T hT hxT hyT p q hp hq ha).2
      · -- Pick any point u1 ∈ T (T is nonempty since ¬ spanLe n m (projX T))
        have hne : ∃ u1, T u1 := by
          by_cases h : ∃ u1, T u1
          · exact h
          · exfalso; apply hxT; refine ⟨0, ?_⟩
            intro x ⟨y, hxy⟩; exfalso; exact h ⟨(x, y), hxy⟩
        rcases hne with ⟨u1, hu1⟩
        have hno_a : ∀ x, projX T x → ¬ (m - 1 < (x - u1.1) % n ∧ (x - u1.1) % n < n - (m - 1)) := by
          intro x ⟨y, hxy⟩ ⟨h1, h2⟩
          apply hanti
          refine ⟨u1, (x, y), hu1, hxy, ?_⟩
          simp only; rw [dcn_symm hn0]; unfold dcn; omega
        have hwit := cyclic_three_witness (n := n) (L := m + 1) (g := m - 1) (a1 := u1.1)
          (A := projX T) (by omega) (by omega) (by omega) (by omega) (by omega)
          hsp ⟨u1.2, hu1⟩ hno_a
        rcases hwit with ⟨x2, x3, ⟨y2, hu2⟩, ⟨y3, hu3⟩,
          h12l, h12h, h23l, h23h, h31l, h31h, hgs⟩
        have hcn_sp := odd_cn_span_lemma hm hn u1 (x2, y2) (x3, y3)
          (hT u1 (x2, y2) hu1 hu2) (hT (x2, y2) (x3, y3) hu2 hu3) (hT (x3, y3) u1 hu3 hu1)
          h12l h12h h23l (by simp only; omega) h31l h31h hgs
        have hy_le : spanLe n (m + 1) (projY T) := by
          apply spanLe_subset _ hcn_sp
          intro y ⟨x, hxy⟩
          exact ⟨x, hT (x, y) u1 hxy hu1, hT (x, y) (x2, y2) hxy hu2, hT (x, y) (x3, y3) hxy hu3⟩
        exact hsp (odd_long_arc_lemma hm hn T hT hy_le hyT)
  refine ⟨hmain S hcl hx_gt hy_gt, ?_⟩
  exact hmain (fun p => S (p.2, p.1)) (isClique_swap hcl) hy_gt hx_gt

/-! ### Theorem 4.6: Four-Tip Equation & Exact Closed-Form Classification -/

/--
  Theorem 4.6 (Four-Tip Cross-Distance Equation):
  For all `m ≥ 3`, `n = 2m + 1`, `k = m + 1`, if a clique `S` in `[0, m+1]^2` hits all four
  boundary sides at `W = (0, yW)`, `E = (m+1, yE)`, `Sbot = (xS, 0)`, `N = (xN, m+1)`, then:
  `1 ≤ xS ≤ m`, `yE = xS`, `xN = m + 1 - xS`, `yW = m + 1 - xS`, and `|m + 1 - 2 * xS| ≤ 1`.
-/
theorem odd_four_tips_equation {n m yW yE xS xN : Int} (hm : m ≥ 3) (hn : n = 2 * m + 1)
    (hyW : 0 ≤ yW ∧ yW ≤ m + 1) (hyE : 0 ≤ yE ∧ yE ≤ m + 1)
    (hxS : 0 ≤ xS ∧ xS ≤ m + 1) (hxN : 0 ≤ xN ∧ xN ≤ m + 1)
    (hWE : dist n (0, yW) (m + 1, yE) ≤ m + 1)
    (hSN : dist n (xS, 0) (xN, m + 1) ≤ m + 1)
    (hWS : dist n (0, yW) (xS, 0) ≤ m + 1)
    (hES : dist n (m + 1, yE) (xS, 0) ≤ m + 1)
    (hWN : dist n (0, yW) (xN, m + 1) ≤ m + 1)
    (hEN : dist n (m + 1, yE) (xN, m + 1) ≤ m + 1) :
    1 ≤ xS ∧ xS ≤ m ∧ yE = xS ∧ xN = m + 1 - xS ∧ yW = m + 1 - xS ∧
    -(1 : Int) ≤ m + 1 - 2 * xS ∧ m + 1 - 2 * xS ≤ 1 := by
  have hn0 : n > 0 := by omega
  have hd0m1 : dcn n 0 (m + 1) = m := by
    rw [dcn_symm hn0]
    have := dcn_large hn0 (m + 1) 0 (by omega) (by omega); omega
  have hdx0 : ∀ t : Int, 0 ≤ t → t ≤ m + 1 → dcn n 0 t = if t ≤ m then t else m := by
    intro t ht0 ht1
    rw [dcn_symm hn0]
    by_cases h : t ≤ m
    · simp only [h, ↓reduceIte]; have := dcn_small hn0 t 0 (by omega) (by omega); omega
    · simp only [h, ↓reduceIte]; have := dcn_large hn0 t 0 (by omega) (by omega); omega
  have hdxm : ∀ t : Int, 0 ≤ t → t ≤ m + 1 → dcn n (m + 1) t = if t = 0 then m else m + 1 - t := by
    intro t ht0 ht1
    by_cases h : t = 0
    · simp only [h, ↓reduceIte]; have := dcn_large hn0 (m + 1) 0 (by omega) (by omega); omega
    · simp only [h, ↓reduceIte]; have := dcn_small hn0 (m + 1) t (by omega) (by omega); omega
  simp only [dist] at hWE hSN hWS hES hWN hEN
  rw [hd0m1] at hWE hSN
  have hdyWE : dcn n yW yE ≤ 1 := by omega
  have hdxSN : dcn n xS xN ≤ 1 := by omega
  have hdiff_le1 : ∀ a b : Int, 0 ≤ a → a ≤ m + 1 → 0 ≤ b → b ≤ m + 1 →
      dcn n a b ≤ 1 → -1 ≤ a - b ∧ a - b ≤ 1 := by
    intro a b ha0 ha1 hb0 hb1 hd
    by_cases h : b ≤ a
    · unfold dcn at hd; rw [Int.emod_eq_of_lt (by omega) (by omega)] at hd; omega
    · rw [dcn_symm hn0] at hd; unfold dcn at hd; rw [Int.emod_eq_of_lt (by omega) (by omega)] at hd; omega
  have hWE1 := hdiff_le1 yW yE hyW.1 hyW.2 hyE.1 hyE.2 hdyWE
  have hSN1 := hdiff_le1 xS xN hxS.1 hxS.2 hxN.1 hxN.2 hdxSN
  have hWS_x := hdx0 xS hxS.1 hxS.2
  have hWS_y : dcn n yW 0 = if yW ≤ m then yW else m := by rw [dcn_symm hn0]; exact hdx0 yW hyW.1 hyW.2
  have hES_x := hdxm xS hxS.1 hxS.2
  have hES_y : dcn n yE 0 = if yE ≤ m then yE else m := by rw [dcn_symm hn0]; exact hdx0 yE hyE.1 hyE.2
  have hWN_x := hdx0 xN hxN.1 hxN.2
  have hWN_y : dcn n yW (m + 1) = if yW = 0 then m else m + 1 - yW := by
    rw [dcn_symm hn0]; exact hdxm yW hyW.1 hyW.2
  have hEN_x := hdxm xN hxN.1 hxN.2
  have hEN_y : dcn n yE (m + 1) = if yE = 0 then m else m + 1 - yE := by
    rw [dcn_symm hn0]; exact hdxm yE hyE.1 hyE.2
  omega

/-- Closed l1-ball `B(0, r + 1) = { (x, y) : |x| + |y| ≤ r + 1 }`. -/
def L1Ball (r : Int) (p : Int × Int) : Prop :=
  max p.1 (-p.1) + max p.2 (-p.2) ≤ r + 1

/--
  Theorem 4.6(1) (l1-Ball Classification for `n = 4r + 3, k = 2r + 2, r ≥ 1`, and also
  used for `n = 4r + 2, k = 2r + 2, r ≥ 3`):
  1. `L1Ball r` is a clique in `VR(T_{n,n}; 2r + 2)` whenever `n ≥ 4r + 2`.
  2. Any clique `S ⊆ [-(r+1), r+1]^2` containing the 4 tips `(±(r+1), 0), (0, ±(r+1))`
     is contained in `L1Ball r` (when `n = 4r + 3` or `n = 4r + 2` with `r ≥ 1`).
  3. On the boundary of `[-(r+1), r+1]^2`, `L1Ball r` contains ONLY the 4 unique tips,
     and the center `(0, 0)` belongs to `L1Ball r` strictly inside `[-r, r]^2`.
-/
theorem l1_ball_is_clique {n r : Int} (hr : r ≥ 1) (hn : n ≥ 4 * r + 2) :
    isClique n (2 * r + 2) (L1Ball r) := by
  have hn0 : n > 0 := by omega
  intro p q hp hq
  unfold L1Ball at hp hq
  simp only [dist]
  have hx : dcn n p.1 q.1 ≤ max (p.1 - q.1) (q.1 - p.1) := by
    by_cases h : q.1 ≤ p.1
    · unfold dcn
      by_cases hlt : p.1 - q.1 < n
      · rw [Int.emod_eq_of_lt (by omega) hlt]; omega
      · have := emod_bounds hn0 (p.1 - q.1); omega
    · rw [dcn_symm hn0]; unfold dcn
      by_cases hlt : q.1 - p.1 < n
      · rw [Int.emod_eq_of_lt (by omega) hlt]; omega
      · have := emod_bounds hn0 (q.1 - p.1); omega
  have hy : dcn n p.2 q.2 ≤ max (p.2 - q.2) (q.2 - p.2) := by
    by_cases h : q.2 ≤ p.2
    · unfold dcn
      by_cases hlt : p.2 - q.2 < n
      · rw [Int.emod_eq_of_lt (by omega) hlt]; omega
      · have := emod_bounds hn0 (p.2 - q.2); omega
    · rw [dcn_symm hn0]; unfold dcn
      by_cases hlt : q.2 - p.2 < n
      · rw [Int.emod_eq_of_lt (by omega) hlt]; omega
      · have := emod_bounds hn0 (q.2 - p.2); omega
  omega

theorem l1_ball_subset_of_tips {n r : Int} (hr : r ≥ 1)
    (hn : n = 4 * r + 3 ∨ (r ≥ 2 ∧ n = 4 * r + 2))
    (p : Int × Int)
    (hbx : -(r + 1) ≤ p.1 ∧ p.1 ≤ r + 1) (hby : -(r + 1) ≤ p.2 ∧ p.2 ≤ r + 1)
    (hW : dist n p (-(r + 1), 0) ≤ 2 * r + 2)
    (hE : dist n p (r + 1, 0) ≤ 2 * r + 2)
    (hS : dist n p (0, -(r + 1)) ≤ 2 * r + 2)
    (hN : dist n p (0, r + 1) ≤ 2 * r + 2) :
    L1Ball r p := by
  have hn0 : n > 0 := by omega
  rcases p with ⟨x, y⟩
  simp only [dist] at hW hE hS hN
  simp only at hbx hby
  have hd_abs : ∀ a b : Int, -(n / 2) ≤ a - b → a - b ≤ n / 2 →
      dcn n a b = max (a - b) (b - a) := fun a b h1 h2 => dcn_eq_abs h1 h2 hn0
  have hWrap : dcn n (-(r + 1)) (r + 1) = n - (2 * r + 2) := by
    rw [dcn_symm hn0]
    have := dcn_large hn0 (r + 1) (-(r + 1)) (by omega) (by omega); omega
  unfold L1Ball; simp only
  by_cases hxW : x = -(r + 1)
  · subst hxW
    rw [hWrap] at hE
    have hy0 := hd_abs y 0 (by omega) (by omega)
    have h1 := hd_abs (-(r + 1)) 0 (by omega) (by omega)
    have h2 : dcn n y (-(r + 1)) = if y = r + 1 then n - (2 * r + 2) else y + (r + 1) := by
      by_cases hy : y = r + 1
      · subst hy; simp only [↓reduceIte]; rw [dcn_symm hn0]; exact hWrap
      · simp only [hy, ↓reduceIte]; have := dcn_small hn0 y (-(r + 1)) (by omega) (by omega); omega
    have h3 : dcn n y (r + 1) = if y = -(r + 1) then n - (2 * r + 2) else (r + 1) - y := by
      by_cases hy : y = -(r + 1)
      · subst hy; simp only [↓reduceIte]; exact hWrap
      · simp only [hy, ↓reduceIte]; rw [dcn_symm hn0]; have := dcn_small hn0 (r + 1) y (by omega) (by omega); omega
    omega
  · by_cases hxE : x = r + 1
    · subst hxE
      have hWrap' : dcn n (r + 1) (-(r + 1)) = n - (2 * r + 2) := by rw [dcn_symm hn0]; exact hWrap
      rw [hWrap'] at hW
      have hy0 := hd_abs y 0 (by omega) (by omega)
      have h1 := hd_abs (r + 1) 0 (by omega) (by omega)
      have h2 : dcn n y (-(r + 1)) = if y = r + 1 then n - (2 * r + 2) else y + (r + 1) := by
        by_cases hy : y = r + 1
        · subst hy; simp only [↓reduceIte]; rw [dcn_symm hn0]; exact hWrap
        · simp only [hy, ↓reduceIte]; have := dcn_small hn0 y (-(r + 1)) (by omega) (by omega); omega
      have h3 : dcn n y (r + 1) = if y = -(r + 1) then n - (2 * r + 2) else (r + 1) - y := by
        by_cases hy : y = -(r + 1)
        · subst hy; simp only [↓reduceIte]; exact hWrap
        · simp only [hy, ↓reduceIte]; rw [dcn_symm hn0]; have := dcn_small hn0 (r + 1) y (by omega) (by omega); omega
      omega
    · by_cases hyS : y = -(r + 1)
      · subst hyS
        rw [hWrap] at hN
        have hx0 := hd_abs x 0 (by omega) (by omega)
        have h1 := hd_abs (-(r + 1)) 0 (by omega) (by omega)
        have h2 := hd_abs x (-(r + 1)) (by omega) (by omega)
        have h3 := hd_abs x (r + 1) (by omega) (by omega)
        omega
      · by_cases hyN : y = r + 1
        · subst hyN
          have hWrap' : dcn n (r + 1) (-(r + 1)) = n - (2 * r + 2) := by rw [dcn_symm hn0]; exact hWrap
          rw [hWrap'] at hS
          have hx0 := hd_abs x 0 (by omega) (by omega)
          have h1 := hd_abs (r + 1) 0 (by omega) (by omega)
          have h2 := hd_abs x (-(r + 1)) (by omega) (by omega)
          have h3 := hd_abs x (r + 1) (by omega) (by omega)
          omega
        · -- Interior point: -r ≤ x ≤ r and -r ≤ y ≤ r, no wraparound anywhere
          have h1 := hd_abs x (-(r + 1)) (by omega) (by omega)
          have h2 := hd_abs y 0 (by omega) (by omega)
          have h3 := hd_abs x (r + 1) (by omega) (by omega)
          have h4 := hd_abs x 0 (by omega) (by omega)
          have h5 := hd_abs y (-(r + 1)) (by omega) (by omega)
          have h6 := hd_abs y (r + 1) (by omega) (by omega)
          omega

theorem l1_ball_center_and_tips {r : Int} (hr : r ≥ 1) :
    L1Ball r (0, 0) ∧
    (∀ p, L1Ball r p → p.1 = -(r + 1) → p = (-(r + 1), 0)) ∧
    (∀ p, L1Ball r p → p.1 = r + 1 → p = (r + 1, 0)) ∧
    (∀ p, L1Ball r p → p.2 = -(r + 1) → p = (0, -(r + 1))) ∧
    (∀ p, L1Ball r p → p.2 = r + 1 → p = (0, r + 1)) := by
  unfold L1Ball
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;>
  · intro ⟨x, y⟩ hp hcoord; simp only at hcoord hp ⊢; ext <;> omega

/--
  Chiral twisted diamond `D_{0, +1}(r)` (used for BOTH `n = 4r + 1` in Theorem 4.6(2)
  AND `n = 4r` in Theorem 5.4(1), for all `r ≥ 2`, `k = 2r + 1`).
-/
def TwistedDiamond (r : Int) (p : Int × Int) : Prop :=
  (max (2 * p.1 - 1) (1 - 2 * p.1) + max (2 * p.2 - 1) (1 - 2 * p.2) ≤ 2 * r) ∨
  p = (-r, 0) ∨ p = (r + 1, 1) ∨ p = (1, -r) ∨ p = (0, r + 1)

theorem twisted_diamond_is_clique {n r : Int} (hr : r ≥ 2) (hn : n = 4 * r ∨ n = 4 * r + 1) :
    isClique n (2 * r + 1) (TwistedDiamond r) := by
  have hn0 : n > 0 := by omega
  have hd_le : ∀ a b : Int, -r ≤ a → a ≤ r + 1 → -r ≤ b → b ≤ r + 1 →
      dcn n a b = min (max (a - b) (b - a)) (n - max (a - b) (b - a)) := by
    intro a b ha0 ha1 hb0 hb1
    by_cases h : b ≤ a
    · unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  intro p q hp hq
  simp only [dist]
  have hp_box : -r ≤ p.1 ∧ p.1 ≤ r + 1 ∧ -r ≤ p.2 ∧ p.2 ≤ r + 1 := by
    rcases hp with h | rfl | rfl | rfl | rfl <;> (try simp only at *) <;> omega
  have hq_box : -r ≤ q.1 ∧ q.1 ≤ r + 1 ∧ -r ≤ q.2 ∧ q.2 ≤ r + 1 := by
    rcases hq with h | rfl | rfl | rfl | rfl <;> (try simp only at *) <;> omega
  have hx := hd_le p.1 q.1 hp_box.1 hp_box.2.1 hq_box.1 hq_box.2.1
  have hy := hd_le p.2 q.2 hp_box.2.2.1 hp_box.2.2.2 hq_box.2.2.1 hq_box.2.2.2
  rcases hp with hpi | rfl | rfl | rfl | rfl <;>
    rcases hq with hqi | rfl | rfl | rfl | rfl <;>
    (try simp only at hx hy ⊢) <;> omega

theorem twisted_diamond_subset_of_tips {n r : Int} (hr : r ≥ 2)
    (hn : n = 4 * r ∨ n = 4 * r + 1)
    (p : Int × Int)
    (hbx : -r ≤ p.1 ∧ p.1 ≤ r + 1) (hby : -r ≤ p.2 ∧ p.2 ≤ r + 1)
    (hW : dist n p (-r, 0) ≤ 2 * r + 1)
    (hE : dist n p (r + 1, 1) ≤ 2 * r + 1)
    (hS : dist n p (1, -r) ≤ 2 * r + 1)
    (hN : dist n p (0, r + 1) ≤ 2 * r + 1) :
    TwistedDiamond r p := by
  have hn0 : n > 0 := by omega
  rcases p with ⟨x, y⟩
  simp only [dist] at hW hE hS hN
  simp only at hbx hby
  have hd_abs : ∀ a b : Int, -(n / 2) ≤ a - b → a - b ≤ n / 2 →
      dcn n a b = max (a - b) (b - a) := fun a b h1 h2 => dcn_eq_abs h1 h2 hn0
  have hWrap : dcn n (-r) (r + 1) = n - (2 * r + 1) := by
    rw [dcn_symm hn0]
    have := dcn_large hn0 (r + 1) (-r) (by omega) (by omega); omega
  have hWrap' : dcn n (r + 1) (-r) = n - (2 * r + 1) := by rw [dcn_symm hn0]; exact hWrap
  unfold TwistedDiamond
  by_cases h1' : x = -r
  · subst h1'
    right; left
    rw [hWrap] at hE
    have hy1 := hd_abs y 1 (by omega) (by omega)
    have hx1 := hd_abs (-r) 1 (by omega) (by omega)
    have hx0 := hd_abs (-r) 0 (by omega) (by omega)
    have hyS : dcn n y (-r) = if y = r + 1 then n - (2 * r + 1) else y + r := by
      by_cases hy : y = r + 1
      · subst hy; simp only [↓reduceIte]; exact hWrap'
      · simp only [hy, ↓reduceIte]; have := dcn_small hn0 y (-r) (by omega) (by omega); omega
    have hyN : dcn n y (r + 1) = if y = -r then n - (2 * r + 1) else r + 1 - y := by
      by_cases hy : y = -r
      · subst hy; simp only [↓reduceIte]; exact hWrap
      · simp only [hy, ↓reduceIte]; rw [dcn_symm hn0]; have := dcn_small hn0 (r + 1) y (by omega) (by omega); omega
    ext <;> omega
  · by_cases h2' : x = r + 1
    · subst h2'
      right; right; left
      rw [hWrap'] at hW
      have hy0 := hd_abs y 0 (by omega) (by omega)
      have hx1 := hd_abs (r + 1) 1 (by omega) (by omega)
      have hx0 := hd_abs (r + 1) 0 (by omega) (by omega)
      have hyS : dcn n y (-r) = if y = r + 1 then n - (2 * r + 1) else y + r := by
        by_cases hy : y = r + 1
        · subst hy; simp only [↓reduceIte]; exact hWrap'
        · simp only [hy, ↓reduceIte]; have := dcn_small hn0 y (-r) (by omega) (by omega); omega
      have hyN : dcn n y (r + 1) = if y = -r then n - (2 * r + 1) else r + 1 - y := by
        by_cases hy : y = -r
        · subst hy; simp only [↓reduceIte]; exact hWrap
        · simp only [hy, ↓reduceIte]; rw [dcn_symm hn0]; have := dcn_small hn0 (r + 1) y (by omega) (by omega); omega
      ext <;> omega
    · by_cases h3' : y = -r
      · subst h3'
        right; right; right; left
        rw [hWrap] at hN
        have hx0 := hd_abs x 0 (by omega) (by omega)
        have hxW := hd_abs x (-r) (by omega) (by omega)
        have hxE := hd_abs x (r + 1) (by omega) (by omega)
        have hy0 := hd_abs (-r) 0 (by omega) (by omega)
        have hy1 := hd_abs (-r) 1 (by omega) (by omega)
        ext <;> omega
      · by_cases h4' : y = r + 1
        · subst h4'
          right; right; right; right
          rw [hWrap'] at hS
          have hx1 := hd_abs x 1 (by omega) (by omega)
          have hxW := hd_abs x (-r) (by omega) (by omega)
          have hxE := hd_abs x (r + 1) (by omega) (by omega)
          have hy0 := hd_abs (r + 1) 0 (by omega) (by omega)
          have hy1 := hd_abs (r + 1) 1 (by omega) (by omega)
          ext <;> omega
        · left
          simp only
          have h1 := hd_abs x (-r) (by omega) (by omega)
          have h2 := hd_abs y 0 (by omega) (by omega)
          have h3 := hd_abs x (r + 1) (by omega) (by omega)
          have h4 := hd_abs y 1 (by omega) (by omega)
          have h5 := hd_abs x 1 (by omega) (by omega)
          have h6 := hd_abs y (-r) (by omega) (by omega)
          have h7 := hd_abs x 0 (by omega) (by omega)
          have h8 := hd_abs y (r + 1) (by omega) (by omega)
          omega

theorem twisted_diamond_center_and_tips {r : Int} (hr : r ≥ 2) :
    TwistedDiamond r (0, 0) ∧
    (∀ p, TwistedDiamond r p → p.1 = -r → p = (-r, 0)) ∧
    (∀ p, TwistedDiamond r p → p.1 = r + 1 → p = (r + 1, 1)) ∧
    (∀ p, TwistedDiamond r p → p.2 = -r → p = (1, -r)) ∧
    (∀ p, TwistedDiamond r p → p.2 = r + 1 → p = (0, r + 1)) := by
  refine ⟨Or.inl (by omega), ?_, ?_, ?_, ?_⟩ <;>
  · intro ⟨x, y⟩ hp hcoord
    rcases hp with h | h | h | h | h
    · simp only at hcoord h; omega
    · cases h; simp only at hcoord ⊢; try (ext <;> omega)
    · cases h; simp only at hcoord ⊢; try (ext <;> omega)
    · cases h; simp only at hcoord ⊢; try (ext <;> omega)
    · cases h; simp only at hcoord ⊢; try (ext <;> omega)

end TorusVR
