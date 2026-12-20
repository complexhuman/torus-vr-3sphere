/-
  TorusVR/EvenCase.lean

  Complete Lean 4 formalization of Section 5 (Even torus grids n = 2m, k = m + 1,
  for m = 4 and all m ≥ 6):
  - Lemma 5.1 (`even_five_clique_span_lemma`): 5-clique span bound for winding 3-cliques.
  - Lemma 5.2(1) (`even_long_arc_lemma`): Span bound when one coordinate has exact span m + 1
    (including the m = 4, x_N = 2 special case).
  - Lemma 5.2(2) (`even_antipodal_pair_lemma`): Span bound when a deep outside clique
    contains an antipodal pair at distance m.
  - Corollary 5.3 (`even_no_superspan`): Every deep outside clique has exact span_x = span_y = m + 1.
  - Theorem 5.4 (`even_four_tips_equation`, `double_twisted_diamond_is_clique`,
    `double_twisted_diamond_subset_of_tips`, `double_twisted_diamond_center_and_tips`):
    Exact closed-form classification of all deep outside maximal cliques into twisted diamonds
    D_{p, ±1} (n = 4r, r ≥ 2), l1-balls B(p, r+1) (n = 4r+2, r ≥ 3), and double-twisted
    diamonds D^{(2)}_{p, ±1} (n = 4r+2, r ≥ 3).
-/
import TorusVR.Basic
import TorusVR.OddCase

namespace TorusVR

/-! ### Helper Lemmas for Lemma 5.1 -/

/-- Coordinate-normalized core of `even_boundary_antipodal_x`. -/
private theorem even_boundary_antipodal_coord {n m a s t1 t2 : Int}
    (hm : m ≥ 4) (hn : n = 2 * m)
    (ha2 : 2 ≤ a) (has : a ≤ s) (hasm : a + s = m + 1)
    (ht10 : dcn n t1 0 = s - a) (ht12 : dcn n t1 s = a)
    (ht22 : dcn n t2 s = s - 1) (ht23 : dcn n t2 (s + (m - 1)) = a - 1) :
    dcn n t1 t2 = m := by
  have hn0 : n > 0 := by omega
  rw [← dcn_mod_left (a := t1), ← dcn_mod_right hn0 (b := t2)]
  rw [← dcn_mod_left (a := t1)] at ht10 ht12
  rw [← dcn_mod_left (a := t2)] at ht22 ht23
  have ⟨h10, h11'⟩ := emod_bounds hn0 t1
  have ⟨h20, h21'⟩ := emod_bounds hn0 t2
  have ht1_val : t1 % n = s - a := by
    unfold dcn at ht10 ht12
    rw [Int.sub_zero, Int.emod_eq_of_lt h10 h11'] at ht10
    by_cases hle : s ≤ t1 % n
    · have hm1 : (t1 % n - s) % n = t1 % n - s := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm1] at ht12; omega
    · have hm1 : (t1 % n - s) % n = t1 % n - s + n := emod_eq_shift (by omega) (by omega)
      rw [hm1] at ht12; omega
  have ht2_val : t2 % n = 2 * s - 1 := by
    unfold dcn at ht22 ht23
    by_cases hle1 : s ≤ t2 % n
    · have hm1 : (t2 % n - s) % n = t2 % n - s := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm1] at ht22
      by_cases hle2 : s + (m - 1) ≤ t2 % n
      · have hm2 : (t2 % n - (s + (m - 1))) % n = t2 % n - (s + (m - 1)) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hm2] at ht23; omega
      · have hm2 : (t2 % n - (s + (m - 1))) % n = t2 % n - (s + (m - 1)) + n :=
          emod_eq_shift (by omega) (by omega)
        rw [hm2] at ht23; omega
    · have hm1 : (t2 % n - s) % n = t2 % n - s + n := emod_eq_shift (by omega) (by omega)
      have hm2 : (t2 % n - (s + (m - 1))) % n = t2 % n - (s + (m - 1)) + n :=
        emod_eq_shift (by omega) (by omega)
      rw [hm1] at ht22; rw [hm2] at ht23; omega
  rw [ht1_val, ht2_val, dcn_symm hn0]
  have := dcn_small hn0 (2 * s - 1) (s - a) (by omega) (by omega)
  omega

theorem even_boundary_antipodal_x {n m x1 x2 x3 a s w1 w2 : Int}
    (hm : m ≥ 4) (hn : n = 2 * m)
    (ha2 : 2 ≤ a) (has : a ≤ s) (hasm : a + s = m + 1)
    (hg12 : dcn n x1 x2 = s) (hg23 : dcn n x2 x3 = m - 1) (hg31 : dcn n x3 x1 = a)
    (h11 : dcn n w1 x1 = s - a) (h12 : dcn n w1 x2 = a)
    (h22 : dcn n w2 x2 = s - 1) (h23 : dcn n w2 x3 = a - 1) :
    dcn n w1 w2 = m := by
  have hn0 : n > 0 := by omega
  have hnorm := normalize_three_x (n := n) (x1 := x1) (x2 := x2) (x3 := x3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases hnorm with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [hg12] at h2; rw [hg12, hg23] at h3
    rw [← dcn_sub_right w1 w2 x1]
    apply even_boundary_antipodal_coord hm hn ha2 has hasm
    · have hz : (0 : Int) = x1 - x1 := by omega
      rw [hz, dcn_sub_right]; exact h11
    · have heq : dcn n (w1 - x1) s = dcn n w1 x2 := by
        rw [← h2, dcn_mod_right hn0, dcn_sub_right]
      rw [heq]; exact h12
    · have heq : dcn n (w2 - x1) s = dcn n w2 x2 := by
        rw [← h2, dcn_mod_right hn0, dcn_sub_right]
      rw [heq]; exact h22
    · have heq : dcn n (w2 - x1) (s + (m - 1)) = dcn n w2 x3 := by
        rw [← h3, dcn_mod_right hn0, dcn_sub_right]
      rw [heq]; exact h23
  · rw [hg12] at h2; rw [hg12, hg23] at h3
    have hflip : ∀ u v : Int, dcn n (x1 - u) (x1 - v) = dcn n u v := by
      intro u v
      have ha : x1 - u = -u + x1 := by omega
      have hb : x1 - v = -v + x1 := by omega
      rw [ha, hb, dcn_add_right, dcn_neg hn0]
    rw [← hflip w1 w2]
    apply even_boundary_antipodal_coord hm hn ha2 has hasm
    · have hz : (0 : Int) = x1 - x1 := by omega
      rw [hz, hflip]; exact h11
    · have heq : dcn n (x1 - w1) s = dcn n w1 x2 := by
        rw [← h2, dcn_mod_right hn0, hflip]
      rw [heq]; exact h12
    · have heq : dcn n (x1 - w2) s = dcn n w2 x2 := by
        rw [← h2, dcn_mod_right hn0, hflip]
      rw [heq]; exact h22
    · have heq : dcn n (x1 - w2) (s + (m - 1)) = dcn n w2 x3 := by
        rw [← h3, dcn_mod_right hn0, hflip]
      rw [heq]; exact h23

/--
  Step 1 helper for Lemma 5.1: classifies any point `w` in the common neighborhood of
  `(x1, 0), (x2, a), (x3, s)` on `T_{2m, 2m}` (`m = 4 ∨ m ≥ 6`).
-/
theorem even_step1_boundary {n m x1 x2 x3 a s : Int}
    (hm : m ≥ 4) (hn : n = 2 * m)
    (ha0 : 0 ≤ a) (has : a ≤ s)
    (hg12_lo : 1 ≤ dcn n x1 x2) (hg12_hi : dcn n x1 x2 ≤ m - 1)
    (hg23_lo : 1 ≤ dcn n x2 x3) (hg23_hi : dcn n x2 x3 ≤ m - 1)
    (hg31_lo : 1 ≤ dcn n x3 x1) (hg31_hi : dcn n x3 x1 ≤ m - 1)
    (hgsum : dcn n x1 x2 + dcn n x2 x3 + dcn n x3 x1 = n)
    (hc12 : dcn n x1 x2 + a ≤ m + 1)
    (hc23 : dcn n x2 x3 + (s - a) ≤ m + 1)
    (hc31 : dcn n x3 x1 + s ≤ m + 1)
    (w : Int × Int)
    (hw1 : dist n w (x1, 0) ≤ m + 1)
    (hw2 : dist n w (x2, a) ≤ m + 1)
    (hw3 : dist n w (x3, s) ≤ m + 1) :
    (w.2 % n ≤ m ∨ m + s ≤ w.2 % n) ∨
    (w.2 % n = m + s - 1 ∧ 2 * s - a = m + 1 ∧
      dcn n x1 x2 = m - 1 ∧ dcn n x2 x3 = s ∧ dcn n x3 x1 = s - a ∧
      dcn n w.1 x1 = s ∧ dcn n w.1 x2 = s - a ∧ dcn n w.1 x3 = a) ∨
    (w.2 % n = m + 1 ∧ s + a = m + 1 ∧
      dcn n x2 x3 = m - 1 ∧ dcn n x1 x2 = s ∧ dcn n x3 x1 = a ∧
      dcn n w.1 x1 = s - a ∧ dcn n w.1 x2 = a ∧ dcn n w.1 x3 = s) := by
  have hn0 : n > 0 := by omega
  have ⟨hu0, hu1'⟩ := emod_bounds hn0 w.2
  by_cases hok : w.2 % n ≤ m ∨ m + s ≤ w.2 % n
  · left; exact hok
  · right
    simp only [dist] at hw1 hw2 hw3
    rw [← dcn_mod_left (a := w.2) (b := 0)] at hw1
    rw [← dcn_mod_left (a := w.2) (b := a)] at hw2
    rw [← dcn_mod_left (a := w.2) (b := s)] at hw3
    have hdy1 : dcn n (w.2 % n) 0 = n - w.2 % n := by
      have := dcn_large hn0 (w.2 % n) 0 (by omega) (by omega); omega
    have hdy3 : dcn n (w.2 % n) s = w.2 % n - s :=
      dcn_small hn0 (w.2 % n) s (by omega) (by omega)
    have htri := three_x_tri_ineq (n := n) (by omega)
      hg12_lo (by omega) hg23_lo (by omega) hg31_lo (by omega) hgsum w.1
    have := dcn_nonneg hn0 w.1 x1
    have := dcn_nonneg hn0 w.1 x2
    have := dcn_nonneg hn0 w.1 x3
    dsimp only at htri
    by_cases hle_a : w.2 % n - a ≤ m
    · have hdy2 : dcn n (w.2 % n) a = w.2 % n - a :=
        dcn_small hn0 (w.2 % n) a (by omega) (by omega)
      right
      rcases htri with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hdy2 : dcn n (w.2 % n) a = n - (w.2 % n - a) :=
        dcn_large hn0 (w.2 % n) a (by omega) (by omega)
      left
      rcases htri with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/--
  Step 2 core arithmetic lemma for Lemma 5.1 (using exact normalized circle coordinates
  `t1, t2 ∈ [0, 2m - 1]` so `d_x(wx1, wx2)` is exact on `C_{2m}`):
  Given two points `w1 = (wx1, -b)` and `w2 = (wx2, s + c)` in a clique `S` containing
  `(x1, 0), (x2, a), (x3, s)` with `s + b ≤ m` and `s + c ≤ m`, proves `s + b + c ≤ m + 1`.
-/
theorem even_step2_pair_bound_norm {n m g12 g23 g31 a s b c t1 t2 : Int}
    (_hm : m ≥ 4) (hn : n = 2 * m)
    (ha0 : 0 ≤ a) (has : a ≤ s) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hbm : s + b ≤ m) (hcm : s + c ≤ m)
    (hg12_lo : 1 ≤ g12) (hg12_hi : g12 ≤ m - 1)
    (hg23_lo : 1 ≤ g23) (hg23_hi : g23 ≤ m - 1)
    (_hg31_lo : 1 ≤ g31) (hg31_hi : g31 ≤ m - 1)
    (hgsum : g12 + g23 + g31 = n)
    (hc12 : g12 + a ≤ m + 1)
    (hc23 : g23 + (s - a) ≤ m + 1)
    (hc31 : g31 + s ≤ m + 1)
    (ht1_lo : 0 ≤ t1) (ht1_hi : t1 < n) (ht2_lo : 0 ≤ t2) (ht2_hi : t2 < n)
    (h11 : dcn n t1 0 + b ≤ m + 1)
    (h12 : dcn n t1 g12 + (a + b) ≤ m + 1)
    (h13 : dcn n t1 (g12 + g23) + (s + b) ≤ m + 1)
    (h21 : dcn n t2 0 + (s + c) ≤ m + 1)
    (h22 : dcn n t2 g12 + (s - a + c) ≤ m + 1)
    (h23 : dcn n t2 (g12 + g23) + c ≤ m + 1)
    (h12w : dist n (t1, -b) (t2, s + c) ≤ m + 1) :
    s + b + c ≤ m + 1 := by
  have hn0 : n > 0 := by omega
  by_cases hok : s + b + c ≤ m + 1
  · exact hok
  · exfalso
    have hy12w : dcn n (-b) (s + c) = n - (s + b + c) := by
      rw [dcn_symm hn0]
      have := dcn_large hn0 (s + c) (-b) (by omega) (by omega); omega
    have hdxw : dcn n t1 t2 ≤ (s + b + c) - m + 1 := by
      simp only [dist] at h12w; omega
    -- Compute exact dcn n t1 t2
    have hdw_eq : dcn n t1 t2 = min (max (t1 - t2) (t2 - t1)) (n - max (t1 - t2) (t2 - t1)) := by
      by_cases h : t2 ≤ t1
      · unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    -- Exact piecewise expressions for dcn n t 0, dcn n t g12, dcn n t (g12 + g23)
    have hd_eval : ∀ t : Int, 0 ≤ t → t < n →
        (t ≤ g12 ∧ dcn n t 0 = t ∧ dcn n t g12 = g12 - t ∧
          (dcn n t (g12 + g23) = g31 + t ∨ dcn n t (g12 + g23) = g23 + g12 - t)) ∨
        (g12 < t ∧ t ≤ g12 + g23 ∧ dcn n t g12 = t - g12 ∧ dcn n t (g12 + g23) = g12 + g23 - t ∧
          (dcn n t 0 = t ∨ dcn n t 0 = n - t)) ∨
        (g12 + g23 < t ∧ dcn n t (g12 + g23) = t - (g12 + g23) ∧ dcn n t 0 = n - t ∧
          (dcn n t g12 = t - g12 ∨ dcn n t g12 = n - (t - g12))) := by
      intro t ht0 ht1
      by_cases h1 : t ≤ g12
      · left
        refine ⟨h1, ?_, ?_, ?_⟩
        · have := dcn_small hn0 t 0 (by omega) (by omega); omega
        · rw [dcn_symm hn0]; exact dcn_small hn0 g12 t (by omega) (by omega)
        · rw [dcn_symm hn0]
          by_cases hm' : 2 * (g12 + g23 - t) ≤ n
          · right; have := dcn_small hn0 (g12 + g23) t (by omega) hm'; omega
          · left; have := dcn_large hn0 (g12 + g23) t (by omega) (by omega); omega
      · by_cases h2 : t ≤ g12 + g23
        · right; left
          refine ⟨by omega, h2, ?_, ?_, ?_⟩
          · exact dcn_small hn0 t g12 (by omega) (by omega)
          · rw [dcn_symm hn0]; exact dcn_small hn0 (g12 + g23) t (by omega) (by omega)
          · by_cases hm' : 2 * t ≤ n
            · left; have := dcn_small hn0 t 0 (by omega) (by omega); omega
            · right; have := dcn_large hn0 t 0 (by omega) (by omega); omega
        · right; right
          refine ⟨by omega, ?_, ?_, ?_⟩
          · exact dcn_small hn0 t (g12 + g23) (by omega) (by omega)
          · have := dcn_large hn0 t 0 (by omega) (by omega); omega
          · by_cases hm' : 2 * (t - g12) ≤ n
            · left; exact dcn_small hn0 t g12 (by omega) hm'
            · right; exact dcn_large hn0 t g12 (by omega) (by omega)
    have he1 := hd_eval t1 ht1_lo ht1_hi
    have he2 := hd_eval t2 ht2_lo ht2_hi
    rcases he1 with ⟨_, h1a, h1b, h1c | h1c⟩ | ⟨_, _, h1b, h1c, h1a | h1a⟩ | ⟨_, h1c, h1a, h1b | h1b⟩ <;>
      rcases he2 with ⟨_, h2a, h2b, h2c | h2c⟩ | ⟨_, _, h2b, h2c, h2a | h2a⟩ | ⟨_, h2c, h2a, h2b | h2b⟩ <;>
      omega

theorem even_step2_pair_bound {n m x1 x2 x3 a s b c wx1 wx2 : Int}
    (hm : m ≥ 4) (hn : n = 2 * m)
    (ha0 : 0 ≤ a) (has : a ≤ s) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (hbm : s + b ≤ m) (hcm : s + c ≤ m)
    (hg12_lo : 1 ≤ dcn n x1 x2) (hg12_hi : dcn n x1 x2 ≤ m - 1)
    (hg23_lo : 1 ≤ dcn n x2 x3) (hg23_hi : dcn n x2 x3 ≤ m - 1)
    (hg31_lo : 1 ≤ dcn n x3 x1) (hg31_hi : dcn n x3 x1 ≤ m - 1)
    (hgsum : dcn n x1 x2 + dcn n x2 x3 + dcn n x3 x1 = n)
    (hc12 : dcn n x1 x2 + a ≤ m + 1)
    (hc23 : dcn n x2 x3 + (s - a) ≤ m + 1)
    (hc31 : dcn n x3 x1 + s ≤ m + 1)
    (h11 : dcn n wx1 x1 + b ≤ m + 1)
    (h12 : dcn n wx1 x2 + (a + b) ≤ m + 1)
    (h13 : dcn n wx1 x3 + (s + b) ≤ m + 1)
    (h21 : dcn n wx2 x1 + (s + c) ≤ m + 1)
    (h22 : dcn n wx2 x2 + (s - a + c) ≤ m + 1)
    (h23 : dcn n wx2 x3 + c ≤ m + 1)
    (h12w : dist n (wx1, -b) (wx2, s + c) ≤ m + 1) :
    s + b + c ≤ m + 1 := by
  have hn0 : n > 0 := by omega
  let g12 := dcn n x1 x2
  let g23 := dcn n x2 x3
  let g31 := dcn n x3 x1
  have hnorm := normalize_three_x (n := n) (x1 := x1) (x2 := x2) (x3 := x3)
    (by omega) hg12_lo (by omega) hg23_lo (by omega) hg31_lo (by omega) hgsum
  have hrun : ∀ (t1 t2 x2' x3' : Int),
      x2' % n = g12 → x3' % n = g12 + g23 →
      dcn n wx1 x1 = dcn n t1 0 → dcn n wx1 x2 = dcn n t1 x2' → dcn n wx1 x3 = dcn n t1 x3' →
      dcn n wx2 x1 = dcn n t2 0 → dcn n wx2 x2 = dcn n t2 x2' → dcn n wx2 x3 = dcn n t2 x3' →
      dcn n wx1 wx2 = dcn n t1 t2 →
      s + b + c ≤ m + 1 := by
    intro t1 t2 x2' x3' hx2' hx3' ha1 ha2 ha3 hb1 hb2 hb3 hdw
    have ⟨h10, h11'⟩ := emod_bounds hn0 t1
    have ⟨h20, h21'⟩ := emod_bounds hn0 t2
    apply even_step2_pair_bound_norm (n := n) (m := m) (g12 := g12) (g23 := g23) (g31 := g31)
      (a := a) (s := s) (b := b) (c := c) (t1 := t1 % n) (t2 := t2 % n)
      hm hn ha0 has hb0 hc0 hbm hcm hg12_lo hg12_hi hg23_lo hg23_hi hg31_lo hg31_hi hgsum
      hc12 hc23 hc31 h10 h11' h20 h21'
    · rw [dcn_mod_left, ← ha1]; exact h11
    · rw [dcn_mod_left, ← hx2', dcn_mod_right hn0, ← ha2]; exact h12
    · rw [dcn_mod_left, ← hx3', dcn_mod_right hn0, ← ha3]; exact h13
    · rw [dcn_mod_left, ← hb1]; exact h21
    · rw [dcn_mod_left, ← hx2', dcn_mod_right hn0, ← hb2]; exact h22
    · rw [dcn_mod_left, ← hx3', dcn_mod_right hn0, ← hb3]; exact h23
    · simp only [dist] at h12w ⊢
      rw [dcn_mod_left, dcn_mod_right hn0, ← hdw]; exact h12w
  rcases hnorm with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · apply hrun (wx1 - x1) (wx2 - x1) (x2 - x1) (x3 - x1) h2 h3
    · rw [← dcn_sub_right wx1 x1 x1]; simp [Int.sub_self]
    · rw [dcn_sub_right]
    · rw [dcn_sub_right]
    · rw [← dcn_sub_right wx2 x1 x1]; simp [Int.sub_self]
    · rw [dcn_sub_right]
    · rw [dcn_sub_right]
    · rw [dcn_sub_right]
  · have hflip : ∀ u v : Int, dcn n (x1 - u) (x1 - v) = dcn n u v := by
      intro u v
      have ha : x1 - u = -u + x1 := by omega
      have hb : x1 - v = -v + x1 := by omega
      rw [ha, hb, dcn_add_right, dcn_neg hn0]
    apply hrun (x1 - wx1) (x1 - wx2) (x1 - x2) (x1 - x3) h2 h3
    · have : (0 : Int) = x1 - x1 := by omega
      rw [this, hflip]
    · rw [hflip]
    · rw [hflip]
    · have : (0 : Int) = x1 - x1 := by omega
      rw [this, hflip]
    · rw [hflip]
    · rw [hflip]
    · rw [hflip]

/-! ### Lemma 5.1: Even 5-Clique Span Lemma -/

/-- Helper for Case A of Lemma 5.1: rules out `s + 1 ≤ y % n ≤ m` when `wA` hits `m + s - 1`. -/
theorem even_caseA_contra {n m x1 x2 x3 a s x y : Int} {wA : Int × Int}
    (hm : m ≥ 4) (hn : n = 2 * m) (ha0 : 0 ≤ a) (_has : a ≤ s)
    (h2sa : 2 * s - a = m + 1)
    (hg12eq : dcn n x1 x2 = m - 1) (hg23eq : dcn n x2 x3 = s) (hg31eq : dcn n x3 x1 = s - a)
    (hg31_lo : 2 ≤ s - a)
    (huA : wA.2 % n = m + s - 1)
    (hwx2 : dcn n wA.1 x2 = s - a) (hwx3 : dcn n wA.1 x3 = a)
    (hbad1 : s + 1 ≤ y % n) (hbad2 : y % n ≤ m)
    (hw1 : dist n (x, y) (x1, 0) ≤ m + 1)
    (hw2 : dist n (x, y) (x2, a) ≤ m + 1)
    (hwwA : dist n (x, y) wA ≤ m + 1) : False := by
  have hn0 : n > 0 := by omega
  simp only [dist] at hw1 hw2 hwwA
  rw [← dcn_mod_left (a := y) (b := 0)] at hw1
  rw [← dcn_mod_left (a := y) (b := a)] at hw2
  rw [← dcn_mod_left (a := y) (b := wA.2), ← dcn_mod_right hn0 (b := wA.2), huA] at hwwA
  have hdy1 : dcn n (y % n) 0 = y % n := by
    have := dcn_small hn0 (y % n) 0 (by omega) (by omega); omega
  have hdy2 : dcn n (y % n) a = y % n - a :=
    dcn_small hn0 (y % n) a (by omega) (by omega)
  have htri12 := dcn_triangle hn0 x1 x x2
  rw [dcn_symm hn0 x1 x] at htri12
  have hy_eq : y % n = s + 1 := by omega
  have hdx1_eq : dcn n x x1 = s - a - 1 := by omega
  have hdx2_eq : dcn n x x2 = s - 1 := by omega
  have hdyA : dcn n (y % n) (m + s - 1) = m - 2 := by
    rw [hy_eq, dcn_symm hn0]
    have := dcn_small hn0 (m + s - 1) (s + 1) (by omega) (by omega); omega
  have hdxA : dcn n wA.1 x = m := by
    apply even_boundary_antipodal_x (n := n) (m := m) (x1 := x3) (x2 := x2) (x3 := x1)
      (a := s - a) (s := s) (w1 := wA.1) (w2 := x)
      hm hn hg31_lo (by omega) (by omega)
    · rw [dcn_symm hn0]; exact hg23eq
    · rw [dcn_symm hn0]; exact hg12eq
    · rw [dcn_symm hn0]; exact hg31eq
    · omega
    · exact hwx2
    · exact hdx2_eq
    · exact hdx1_eq
  rw [dcn_symm hn0] at hdxA
  omega

/-- Helper for Case B of Lemma 5.1: rules out `m + s ≤ y % n < n` when `wB` hits `m + 1`. -/
theorem even_caseB_contra {n m x1 x2 x3 a s x y : Int} {wB : Int × Int}
    (hm : m ≥ 4) (hn : n = 2 * m) (ha2 : 2 ≤ a) (has : a ≤ s)
    (hsam : s + a = m + 1)
    (hg23eq : dcn n x2 x3 = m - 1) (hg12eq : dcn n x1 x2 = s) (hg31eq : dcn n x3 x1 = a)
    (huB : wB.2 % n = m + 1)
    (hwx1 : dcn n wB.1 x1 = s - a) (hwx2 : dcn n wB.1 x2 = a)
    (hbad : m + s ≤ y % n)
    (hw2 : dist n (x, y) (x2, a) ≤ m + 1)
    (hw3 : dist n (x, y) (x3, s) ≤ m + 1)
    (hwwB : dist n (x, y) wB ≤ m + 1) : False := by
  have hn0 : n > 0 := by omega
  have ⟨hy0, hy1⟩ := emod_bounds hn0 y
  simp only [dist] at hw2 hw3 hwwB
  rw [← dcn_mod_left (a := y) (b := a)] at hw2
  rw [← dcn_mod_left (a := y) (b := s)] at hw3
  rw [← dcn_mod_left (a := y) (b := wB.2), ← dcn_mod_right hn0 (b := wB.2), huB] at hwwB
  have hdy2 : dcn n (y % n) a = n - (y % n - a) := by
    have := dcn_large hn0 (y % n) a (by omega) (by omega); omega
  have hdy3 : dcn n (y % n) s = n - (y % n - s) := by
    have := dcn_large hn0 (y % n) s (by omega) (by omega); omega
  have htri23 := dcn_triangle hn0 x2 x x3
  rw [dcn_symm hn0 x2 x] at htri23
  have hy_eq : y % n = n - 1 := by omega
  have hdx2_eq : dcn n x x2 = s - 1 := by omega
  have hdx3_eq : dcn n x x3 = a - 1 := by omega
  have hdyB : dcn n (y % n) (m + 1) = m - 2 := by
    rw [hy_eq]
    have := dcn_small hn0 (n - 1) (m + 1) (by omega) (by omega); omega
  have hdxB : dcn n wB.1 x = m :=
    even_boundary_antipodal_x (n := n) (m := m) (x1 := x1) (x2 := x2) (x3 := x3)
      (a := a) (s := s) (w1 := wB.1) (w2 := x)
      hm hn ha2 has (by omega) hg12eq hg23eq hg31eq
      hwx1 hwx2 hdx2_eq hdx3_eq
  rw [dcn_symm hn0] at hdxB
  omega

/--
  Normalized core of Lemma 5.1:
  For `m = 4 ∨ m ≥ 6`, `n = 2m`, `k = m + 1`, let `S` be a clique containing the 3-clique
  `u1 = (x1, 0), u2 = (x2, a), u3 = (x3, s)` with `0 ≤ a ≤ s`, `1 ≤ g12, g23, g31 ≤ m - 1`,
  and `g12 + g23 + g31 = 2m`. Then `spanLe n (m + 1) (projY S)`.
-/
theorem even_five_clique_span_ordered {n m x1 x2 x3 a s : Int}
    (hm : m = 4 ∨ m ≥ 6) (hn : n = 2 * m)
    (ha0 : 0 ≤ a) (has : a ≤ s)
    (hg12_lo : 1 ≤ dcn n x1 x2) (hg12_hi : dcn n x1 x2 ≤ m - 1)
    (hg23_lo : 1 ≤ dcn n x2 x3) (hg23_hi : dcn n x2 x3 ≤ m - 1)
    (hg31_lo : 1 ≤ dcn n x3 x1) (hg31_hi : dcn n x3 x1 ≤ m - 1)
    (hgsum : dcn n x1 x2 + dcn n x2 x3 + dcn n x3 x1 = n)
    (hc12 : dcn n x1 x2 + a ≤ m + 1)
    (hc23 : dcn n x2 x3 + (s - a) ≤ m + 1)
    (hc31 : dcn n x3 x1 + s ≤ m + 1)
    (S : Int × Int → Prop) (hcl : isClique n (m + 1) S)
    (hu1 : S (x1, 0)) (hu2 : S (x2, a)) (hu3 : S (x3, s)) :
    spanLe n (m + 1) (projY S) := by
  have hn0 : n > 0 := by omega
  have hstep1 : ∀ w, S w →
      (w.2 % n ≤ m ∨ m + s ≤ w.2 % n) ∨
      (w.2 % n = m + s - 1 ∧ 2 * s - a = m + 1 ∧
        dcn n x1 x2 = m - 1 ∧ dcn n x2 x3 = s ∧ dcn n x3 x1 = s - a ∧
        dcn n w.1 x1 = s ∧ dcn n w.1 x2 = s - a ∧ dcn n w.1 x3 = a) ∨
      (w.2 % n = m + 1 ∧ s + a = m + 1 ∧
        dcn n x2 x3 = m - 1 ∧ dcn n x1 x2 = s ∧ dcn n x3 x1 = a ∧
        dcn n w.1 x1 = s - a ∧ dcn n w.1 x2 = a ∧ dcn n w.1 x3 = s) := fun w hw =>
    even_step1_boundary (by omega) hn ha0 has hg12_lo hg12_hi hg23_lo hg23_hi hg31_lo hg31_hi
      hgsum hc12 hc23 hc31 w (hcl w (x1, 0) hw hu1) (hcl w (x2, a) hw hu2) (hcl w (x3, s) hw hu3)
  -- Case A: some wA ∈ S hits the lower boundary u = m + s - 1
  by_cases hCaseA : ∃ wA, S wA ∧ wA.2 % n = m + s - 1 ∧ 2 * s - a = m + 1 ∧
      dcn n x1 x2 = m - 1 ∧ dcn n x2 x3 = s ∧ dcn n x3 x1 = s - a ∧
      dcn n wA.1 x1 = s ∧ dcn n wA.1 x2 = s - a ∧ dcn n wA.1 x3 = a
  · rcases hCaseA with ⟨wA, hwA, huA, h2sa, hg12eq, hg23eq, hg31eq, _hwx1, hwx2, hwx3⟩
    refine ⟨m + s - 1, ?_⟩
    intro y ⟨x, hxy⟩; unfold inArc
    have ⟨hy0, hy1⟩ := emod_bounds hn0 y
    have hsub := emod_sub_cases hn0 y (m + s - 1)
    have hm_mod : (m + s - 1) % n = m + s - 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm_mod] at hsub
    have ⟨_, _⟩ := emod_bounds hn0 (y - (m + s - 1))
    have hs1 := hstep1 (x, y) hxy
    simp only at hs1
    by_cases hbad : s + 1 ≤ y % n ∧ y % n ≤ m
    · exfalso
      exact even_caseA_contra (by omega) hn ha0 has h2sa hg12eq hg23eq hg31eq (by omega)
        huA hwx2 hwx3 hbad.1 hbad.2
        (hcl (x, y) (x1, 0) hxy hu1) (hcl (x, y) (x2, a) hxy hu2) (hcl (x, y) wA hxy hwA)
    · rcases hs1 with hok | hA' | hB' <;> omega
  -- Case B: some wB ∈ S hits the upper boundary u = m + 1
  · by_cases hCaseB : ∃ wB, S wB ∧ wB.2 % n = m + 1 ∧ s + a = m + 1 ∧
        dcn n x2 x3 = m - 1 ∧ dcn n x1 x2 = s ∧ dcn n x3 x1 = a ∧
        dcn n wB.1 x1 = s - a ∧ dcn n wB.1 x2 = a ∧ dcn n wB.1 x3 = s
    · rcases hCaseB with ⟨wB, hwB, huB, hsam, hg23eq, hg12eq, hg31eq, hwx1, hwx2, _hwx3⟩
      refine ⟨0, ?_⟩
      intro y ⟨x, hxy⟩; unfold inArc
      rw [Int.sub_zero]
      have ⟨hy0, hy1⟩ := emod_bounds hn0 y
      have hs1 := hstep1 (x, y) hxy
      simp only at hs1
      by_cases hbad : m + s ≤ y % n
      · exfalso
        exact even_caseB_contra (by omega) hn (by omega) has hsam hg23eq hg12eq hg31eq
          huB hwx1 hwx2 hbad
          (hcl (x, y) (x2, a) hxy hu2) (hcl (x, y) (x3, s) hxy hu3) (hcl (x, y) wB hxy hwB)
      · rcases hs1 with hok | hA' | hB' <;> omega
    -- Case C (Main Case): Every w ∈ S has canonical y-representative r ∈ [-(m - s), m]
    · have hnowrap : ∀ w, S w → w.2 % n ≤ m ∨ m + s ≤ w.2 % n := by
        intro w hw
        rcases hstep1 w hw with hok | hA' | hB'
        · exact hok
        · exfalso; exact hCaseA ⟨w, hw, hA'⟩
        · exfalso; exact hCaseB ⟨w, hw, hB'⟩
      have hrep_val : ∀ y : Int, (y % n ≤ m ∨ m + s ≤ y % n) →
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
      have hpair : ∀ w1 w2, S w1 → S w2 →
          (if w2.2 % n ≤ m then w2.2 % n else w2.2 % n - n) -
          (if w1.2 % n ≤ m then w1.2 % n else w1.2 % n - n) ≤ m + 1 := by
        intro w1 w2 hw1 hw2
        have ⟨hr1_lo, hr1_hi, hr1_mod⟩ := hrep_val w1.2 (hnowrap w1 hw1)
        have ⟨hr2_lo, hr2_hi, hr2_mod⟩ := hrep_val w2.2 (hnowrap w2 hw2)
        let r1 := if w1.2 % n ≤ m then w1.2 % n else w1.2 % n - n
        let r2 := if w2.2 % n ≤ m then w2.2 % n else w2.2 % n - n
        change r2 - r1 ≤ m + 1
        by_cases htriv : r1 > 0 ∨ r2 < s
        · omega
        · let b := -r1
          let c := r2 - s
          have h11 := hcl w1 (x1, 0) hw1 hu1
          have h12 := hcl w1 (x2, a) hw1 hu2
          have h13 := hcl w1 (x3, s) hw1 hu3
          have h21 := hcl w2 (x1, 0) hw2 hu1
          have h22 := hcl w2 (x2, a) hw2 hu2
          have h23 := hcl w2 (x3, s) hw2 hu3
          have h12w := hcl w1 w2 hw1 hw2
          simp only [dist] at h11 h12 h13 h21 h22 h23 h12w
          rw [← dcn_mod_left (a := w1.2), ← hr1_mod, dcn_mod_left] at h11 h12 h13 h12w
          rw [← dcn_mod_left (a := w2.2), ← hr2_mod, dcn_mod_left] at h21 h22 h23
          rw [← dcn_mod_right hn0 (b := w2.2), ← hr2_mod, dcn_mod_right hn0] at h12w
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
          have hbound := even_step2_pair_bound (b := b) (c := c) (wx1 := w1.1) (wx2 := w2.1)
            (by omega) hn ha0 has (by omega) (by omega) (by omega) (by omega)
            hg12_lo hg12_hi hg23_lo hg23_hi hg31_lo hg31_hi hgsum hc12 hc23 hc31
            (by rw [← hy11]; exact h11)
            (by rw [← hy12]; exact h12)
            (by rw [← hy13]; exact h13)
            (by rw [← hy21]; exact h21)
            (by rw [← hy22]; exact h22)
            (by rw [← hy23]; exact h23)
            (by
              simp only [dist]
              have hr1eq : -b = r1 := by omega
              have hr2eq : s + c = r2 := by omega
              rw [hr1eq, hr2eq]; exact h12w)
          omega
      have hex_r : ∃ r, -(m - s) ≤ r ∧ r ≤ m ∧
          ∃ w, S w ∧ (if w.2 % n ≤ m then w.2 % n else w.2 % n - n) = r := by
        have ⟨hlo, hhi, _⟩ := hrep_val 0 (hnowrap (x1, 0) hu1)
        exact ⟨_, hlo, hhi, (x1, 0), hu1, rfl⟩
      rcases exists_min_in_range hex_r with ⟨rmin, hrm_lo, hrm_hi, ⟨wmin, hwmin, hrmin_eq⟩, hmin⟩
      refine ⟨rmin, ?_⟩
      intro y ⟨x, hw⟩; unfold inArc
      have ⟨hr_lo, hr_hi, hr_mod⟩ := hrep_val y (hnowrap (x, y) hw)
      let r := if y % n ≤ m then y % n else y % n - n
      have hr_ge : rmin ≤ r := by
        by_cases hlt : r < rmin
        · exfalso; exact hmin r hr_lo hlt ⟨(x, y), hw, rfl⟩
        · omega
      have hr_le : r - rmin ≤ m + 1 := by
        have hp := hpair wmin (x, y) hwmin hw
        simp only at hp; omega
      have hmod_eq : (y - rmin) % n = (r - rmin) % n := by
        rw [Int.sub_emod, ← hr_mod, ← Int.sub_emod]
      rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
      omega

/--
  Lemma 5.1 (Full Unnormalized Even 5-Clique Span Lemma):
  For `m = 4` and all `m ≥ 6`, `n = 2m`, `k = m + 1`, if a clique `S` contains a 3-clique
  `{u1, u2, u3}` whose `x`-coordinates wind around `C_{2m}` with all three gaps `≤ m - 1`,
  then `span_y(S) ≤ m + 1`.
-/
theorem even_five_clique_span_lemma {n m : Int} (hm : m = 4 ∨ m ≥ 6) (hn : n = 2 * m)
    (S : Int × Int → Prop) (hcl : isClique n (m + 1) S)
    (u1 u2 u3 : Int × Int) (hu1 : S u1) (hu2 : S u2) (hu3 : S u3)
    (hg12_lo : 1 ≤ dcn n u1.1 u2.1) (hg12_hi : dcn n u1.1 u2.1 ≤ m - 1)
    (hg23_lo : 1 ≤ dcn n u2.1 u3.1) (hg23_hi : dcn n u2.1 u3.1 ≤ m - 1)
    (hg31_lo : 1 ≤ dcn n u3.1 u1.1) (hg31_hi : dcn n u3.1 u1.1 ≤ m - 1)
    (hgsum : dcn n u1.1 u2.1 + dcn n u2.1 u3.1 + dcn n u3.1 u1.1 = n) :
    spanLe n (m + 1) (projY S) := by
  have hn0 : n > 0 := by omega
  have hc12 := hcl u1 u2 hu1 hu2
  have hc23 := hcl u2 u3 hu2 hu3
  have hc31 := hcl u3 u1 hu3 hu1
  have hysum : dcn n u1.2 u2.2 + dcn n u2.2 u3.2 + dcn n u3.2 u1.2 ≤ m + 3 := by
    simp only [dist] at hc12 hc23 hc31; omega
  have hperm : ∀ v1 v2 v3 : Int × Int,
      S v1 → S v2 → S v3 →
      1 ≤ dcn n v1.1 v2.1 → dcn n v1.1 v2.1 ≤ m - 1 →
      1 ≤ dcn n v2.1 v3.1 → dcn n v2.1 v3.1 ≤ m - 1 →
      1 ≤ dcn n v3.1 v1.1 → dcn n v3.1 v1.1 ≤ m - 1 →
      dcn n v1.1 v2.1 + dcn n v2.1 v3.1 + dcn n v3.1 v1.1 = n →
      0 ≤ (v2.2 - v1.2) % n →
      (v2.2 - v1.2) % n ≤ (v3.2 - v1.2) % n →
      2 * ((v3.2 - v1.2) % n) ≤ m + 3 →
      spanLe n (m + 1) (projY S) := by
    intro v1 v2 v3 hv1 hv2 hv3 h12l h12h h23l h23h h31l h31h hgs ha0 has hs2
    let a := (v2.2 - v1.2) % n
    let s := (v3.2 - v1.2) % n
    have hd12 : dcn n v1.2 v2.2 = a := by rw [dcn_symm hn0]; unfold dcn; omega
    have hd31 : dcn n v3.2 v1.2 = s := by unfold dcn; omega
    have hd23 : dcn n v2.2 v3.2 = s - a := by
      rw [dcn_symm hn0]; unfold dcn
      have hsp : v3.2 - v2.2 = (v3.2 - v1.2) - (v2.2 - v1.2) := by omega
      have hsu := emod_sub_cases hn0 (v3.2 - v1.2) (v2.2 - v1.2)
      rw [← hsp] at hsu
      have ⟨_, _⟩ := emod_bounds hn0 (v3.2 - v2.2)
      omega
    have hcv12 := hcl v1 v2 hv1 hv2
    have hcv23 := hcl v2 v3 hv2 hv3
    have hcv31 := hcl v3 v1 hv3 hv1
    let S' : Int × Int → Prop := fun p => ∃ y0, S (p.1, y0) ∧ (y0 - v1.2) % n = p.2 % n
    have hcl' : isClique n (m + 1) S' := by
      intro p q ⟨yp, hSp, hyp⟩ ⟨yq, hSq, hyq⟩
      have hd := hcl (p.1, yp) (q.1, yq) hSp hSq
      simp only [dist] at hd ⊢
      have hy : dcn n p.2 q.2 = dcn n yp yq := by
        rw [← dcn_mod_left, ← dcn_mod_right hn0, ← hyp, ← hyq, dcn_mod_left, dcn_mod_right hn0, dcn_sub_right]
      omega
    have hv1' : S' (v1.1, 0) := ⟨v1.2, hv1, by simp⟩
    have hv2' : S' (v2.1, a) := ⟨v2.2, hv2, by simp only [a, Int.emod_emod]⟩
    have hv3' : S' (v3.1, s) := ⟨v3.2, hv3, by simp only [s, Int.emod_emod]⟩
    have hord := even_five_clique_span_ordered hm hn ha0 has h12l h12h h23l h23h h31l h31h hgs
      (by simp only [dist] at hcv12; omega)
      (by simp only [dist] at hcv23; omega)
      (by simp only [dist] at hcv31; omega)
      S' hcl' hv1' hv2' hv3'
    apply spanLe_shift (c := v1.2)
    apply spanLe_subset _ hord
    intro y ⟨x, hxy⟩
    refine ⟨x, y + v1.2, hxy, ?_⟩
    simp only
    have hsub : y + v1.2 - v1.2 = y := by omega
    rw [hsub]
  have harc := three_pts_arc_of_sum_lt (n := n) (by omega) u1.2 u2.2 u3.2 (by omega)
  dsimp only at harc
  rcases harc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                   ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact hperm u1 u2 u3 hu1 hu2 hu3 hg12_lo hg12_hi hg23_lo hg23_hi hg31_lo hg31_hi hgsum h1 h2 (by omega)
  · exact hperm u2 u3 u1 hu2 hu3 hu1 hg23_lo hg23_hi hg31_lo hg31_hi hg12_lo hg12_hi (by omega) h1 h2 (by omega)
  · exact hperm u3 u1 u2 hu3 hu1 hu2 hg31_lo hg31_hi hg12_lo hg12_hi hg23_lo hg23_hi (by omega) h1 h2 (by omega)
  · exact hperm u1 u3 u2 hu1 hu3 hu2
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rw [dcn_symm hn0 u1.1 u3.1, dcn_symm hn0 u3.1 u2.1, dcn_symm hn0 u2.1 u1.1]; omega)
      h1 h2 (by omega)
  · exact hperm u2 u1 u3 hu2 hu1 hu3
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rw [dcn_symm hn0 u2.1 u1.1, dcn_symm hn0 u1.1 u3.1, dcn_symm hn0 u3.1 u2.1]; omega)
      h1 h2 (by omega)
  · exact hperm u3 u2 u1 hu3 hu2 hu1
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rwa [dcn_symm hn0]) (by rwa [dcn_symm hn0])
      (by rw [dcn_symm hn0 u3.1 u2.1, dcn_symm hn0 u2.1 u1.1, dcn_symm hn0 u1.1 u3.1]; omega)
      h1 h2 (by omega)

/-! ### Lemma 5.2(1): Even Long-Arc Lemma -/

/-- Kernel-decided finite check for the `m = 4, x_N = 2` special case of Lemma 5.2(1). -/
private theorem m4_special_impossible :
    ∀ a b : Fin 8, 1 ≤ b.val → b.val ≤ 4 →
      ¬ (dist 8 (a.val, b.val) (0, 0) ≤ 5 ∧
         dist 8 (a.val, b.val) (2, 5) ≤ 5 ∧
         dist 8 (a.val, b.val) (4, 0) ≤ 5 ∧
         dist 8 (a.val, b.val) (6, 5) ≤ 5) := by
  decide

/--
  Normalized core of Lemma 5.2(1):
  For `m = 4 ∨ m ≥ 6`, `n = 2m`, `k = m + 1`, if a clique `S` has `projY S ⊆ [0, m + 1]`,
  `¬ spanLe n m (projY S)`, `(0, 0) ∈ S`, and `(xN, m + 1) ∈ S` with `xN ∈ {0, 1, 2}`,
  then `spanLe n (m + 1) (projX S)`.
-/
theorem even_long_arc_norm {n m xN : Int} (hm : m ≥ 4) (hn : n = 2 * m)
    (hxN : xN = 0 ∨ xN = 1 ∨ xN = 2)
    (S : Int × Int → Prop) (hcl : isClique n (m + 1) S)
    (hy_cov : ∀ y, projY S y → inArc n 0 (m + 1) y)
    (hy_gt : ¬ spanLe n m (projY S))
    (hS0 : S (0, 0)) (hSN : S (xN, m + 1)) :
    spanLe n (m + 1) (projX S) := by
  have hn0 : n > 0 := by omega
  have hmid_dx : ∀ wx wy, S (wx, wy) → 1 ≤ wy % n → wy % n ≤ m →
      dcn n wx 0 + dcn n wx xN ≤ m + 1 := by
    intro wx wy hS h1 hm'
    have hd0 := hcl (wx, wy) (0, 0) hS hS0
    have hdN := hcl (wx, wy) (xN, m + 1) hS hSN
    simp only [dist] at hd0 hdN
    rw [← dcn_mod_left (a := wy) (b := 0)] at hd0
    rw [← dcn_mod_left (a := wy) (b := m + 1)] at hdN
    have hy0 : dcn n (wy % n) 0 = wy % n := by
      have := dcn_small hn0 (wy % n) 0 (by omega) (by omega); omega
    have hyN : dcn n (wy % n) (m + 1) = m + 1 - wy % n := by
      rw [dcn_symm hn0]; have := dcn_small hn0 (m + 1) (wy % n) (by omega) (by omega); omega
    omega
  have hbot_dx : ∀ wx wy, S (wx, wy) → wy % n = 0 → dcn n wx xN ≤ 2 := by
    intro wx wy hS h0
    have hdN := hcl (wx, wy) (xN, m + 1) hS hSN
    simp only [dist] at hdN
    rw [← dcn_mod_left (a := wy) (b := m + 1), h0] at hdN
    have hyN : dcn n 0 (m + 1) = m - 1 := by
      rw [dcn_symm hn0]; have := dcn_large hn0 (m + 1) 0 (by omega) (by omega); omega
    omega
  have htop_dx : ∀ wx wy, S (wx, wy) → wy % n = m + 1 → dcn n wx 0 ≤ 2 := by
    intro wx wy hS hm1
    have hd0 := hcl (wx, wy) (0, 0) hS hS0
    simp only [dist] at hd0
    rw [← dcn_mod_left (a := wy) (b := 0), hm1] at hd0
    have hy0 : dcn n (m + 1) 0 = m - 1 := by
      have := dcn_large hn0 (m + 1) 0 (by omega) (by omega); omega
    omega
  have hmid_arc : ∀ wx, dcn n wx 0 + dcn n wx xN ≤ m + 1 →
      inArc n (-((m + 1 - xN) / 2)) (m + 1) wx := by
    intro wx hsum
    unfold inArc
    rw [← dcn_mod_left (a := wx) (b := 0), ← dcn_mod_left (a := wx) (b := xN)] at hsum
    have ⟨h0, h1⟩ := emod_bounds hn0 wx
    have hd0 : dcn n (wx % n) 0 = min (wx % n) (n - wx % n) := by
      unfold dcn; rw [Int.sub_zero, Int.emod_eq_of_lt h0 h1]
    have hdN : dcn n (wx % n) xN = min ((wx % n - xN) % n) (n - (wx % n - xN) % n) := rfl
    have hmodN : (wx % n - xN) % n = wx % n - xN ∨ (wx % n - xN) % n = wx % n - xN + n := by
      by_cases h : xN ≤ wx % n
      · left; exact Int.emod_eq_of_lt (by omega) (by omega)
      · right; exact emod_eq_shift (by omega) (by omega)
    have ⟨_, _⟩ := emod_bounds hn0 (wx % n - xN)
    have hadd := emod_add_cases hn0 wx ((m + 1 - xN) / 2)
    have hsp : wx + (m + 1 - xN) / 2 = wx - -((m + 1 - xN) / 2) := by omega
    have hLm : ((m + 1 - xN) / 2) % n = (m + 1 - xN) / 2 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hsp, hLm] at hadd
    have ⟨_, _⟩ := emod_bounds hn0 (wx - -((m + 1 - xN) / 2))
    omega
  by_cases hgen : m ≥ 5 ∨ xN ≤ 1
  · refine ⟨-((m + 1 - xN) / 2), ?_⟩
    intro wx ⟨wy, hS⟩
    have hyc := hy_cov wy ⟨wx, hS⟩; unfold inArc at hyc; rw [Int.sub_zero] at hyc
    by_cases h0 : wy % n = 0
    · have hdx := hbot_dx wx wy hS h0
      have htri := dcn_triangle hn0 wx xN 0
      have hdx0N : dcn n xN 0 = xN := by
        have := dcn_small hn0 xN 0 (by omega) (by omega); omega
      exact hmid_arc wx (by omega)
    · by_cases hm1 : wy % n = m + 1
      · have hdx := htop_dx wx wy hS hm1
        have htri := dcn_triangle hn0 wx 0 xN
        have hdx0N : dcn n 0 xN = xN := by
          rw [dcn_symm hn0]; have := dcn_small hn0 xN 0 (by omega) (by omega); omega
        exact hmid_arc wx (by omega)
      · exact hmid_arc wx (hmid_dx wx wy hS (by omega) (by omega))
  · -- Special case: m = 4, n = 8, k = 5, xN = 2
    have hm4 : m = 4 := by omega
    have hxN2 : xN = 2 := by omega
    have hn8 : n = 8 := by omega
    subst hm4; subst hxN2; subst hn8
    have hmid_ex : ∃ ux uy, S (ux, uy) ∧ 1 ≤ uy % 8 ∧ uy % 8 ≤ 4 := by
      by_cases h : ∃ ux uy, S (ux, uy) ∧ 1 ≤ uy % 8 ∧ uy % 8 ≤ 4
      · exact h
      · exfalso; apply hy_gt; refine ⟨5, ?_⟩
        intro y ⟨x, hxy⟩; unfold inArc
        have hyc := hy_cov y ⟨x, hxy⟩; unfold inArc at hyc; rw [Int.sub_zero] at hyc
        have hsub := emod_sub_cases (by omega : (8 : Int) > 0) y 5
        have h5m : (5 : Int) % 8 = 5 := by decide
        rw [h5m] at hsub
        have ⟨_, _⟩ := emod_bounds (by omega : (8 : Int) > 0) (y - 5)
        by_cases h14 : 1 ≤ y % 8 ∧ y % 8 ≤ 4
        · exfalso; exact h ⟨x, y, hxy, h14.1, h14.2⟩
        · omega
    rcases hmid_ex with ⟨ux, uy, hSu, huy1, huy4⟩
    have hnot_both : ¬ ((∃ x1 y1, S (x1, y1) ∧ x1 % 8 = 4 ∧ y1 % 8 = 0) ∧
                        (∃ x2 y2, S (x2, y2) ∧ x2 % 8 = 6 ∧ y2 % 8 = 5)) := by
      rintro ⟨⟨x1, y1, hS1, hx1, hy1⟩, ⟨x2, y2, hS2, hx2, hy2⟩⟩
      have hd0 := hcl (ux, uy) (0, 0) hSu hS0
      have hdN := hcl (ux, uy) (2, 5) hSu hSN
      have hd1 := hcl (ux, uy) (x1, y1) hSu hS1
      have hd2 := hcl (ux, uy) (x2, y2) hSu hS2
      simp only [dist] at hd0 hdN hd1 hd2
      rw [← dcn_mod_left (a := ux), ← dcn_mod_left (a := uy)] at hd0 hdN hd1 hd2
      rw [← dcn_mod_right (by omega) (b := x1), hx1, ← dcn_mod_right (by omega) (b := y1), hy1] at hd1
      rw [← dcn_mod_right (by omega) (b := x2), hx2, ← dcn_mod_right (by omega) (b := y2), hy2] at hd2
      have ⟨hux0, hux1⟩ := emod_bounds (by omega : (8 : Int) > 0) ux
      let fa : Fin 8 := ⟨(ux % 8).toNat, by omega⟩
      let fb : Fin 8 := ⟨(uy % 8).toNat, by omega⟩
      have hfa : (fa.val : Int) = ux % 8 := by simp [fa]; omega
      have hfb : (fb.val : Int) = uy % 8 := by simp [fb]; omega
      exact m4_special_impossible fa fb (by simp [fb]; omega) (by simp [fb]; omega)
        ⟨by simp only [dist, hfa, hfb]; exact hd0,
         by simp only [dist, hfa, hfb]; exact hdN,
         by simp only [dist, hfa, hfb]; exact hd1,
         by simp only [dist, hfa, hfb]; exact hd2⟩
    have hpt_cases : ∀ wx wy, S (wx, wy) →
        (wx % 8 ≤ 3 ∨ wx % 8 = 7) ∨
        (wx % 8 = 4 ∧ wy % 8 = 0) ∨
        (wx % 8 = 6 ∧ wy % 8 = 5) := by
      intro wx wy hS
      have hyc := hy_cov wy ⟨wx, hS⟩; unfold inArc at hyc; rw [Int.sub_zero] at hyc
      have ⟨hwx0, hwx1⟩ := emod_bounds (by omega : (8 : Int) > 0) wx
      by_cases h0 : wy % 8 = 0
      · have hdx := hbot_dx wx wy hS h0
        rw [← dcn_mod_left (a := wx)] at hdx; unfold dcn at hdx
        have hmod : (wx % 8 - 2) % 8 = if 2 ≤ wx % 8 then wx % 8 - 2 else wx % 8 - 2 + 8 := by
          by_cases h : 2 ≤ wx % 8
          · simp only [h, ↓reduceIte]; exact Int.emod_eq_of_lt (by omega) (by omega)
          · simp only [h, ↓reduceIte]; exact emod_eq_shift (by omega) (by omega)
        omega
      · by_cases hm1 : wy % 8 = 5
        · have hdx := htop_dx wx wy hS hm1
          rw [← dcn_mod_left (a := wx)] at hdx; unfold dcn at hdx
          rw [Int.sub_zero, Int.emod_eq_of_lt hwx0 hwx1] at hdx
          omega
        · have hsum := hmid_dx wx wy hS (by omega) (by omega)
          rw [← dcn_mod_left (a := wx) (b := 0), ← dcn_mod_left (a := wx) (b := 2)] at hsum
          unfold dcn at hsum
          rw [Int.sub_zero, Int.emod_eq_of_lt hwx0 hwx1] at hsum
          by_cases h2 : 2 ≤ wx % 8
          · have hm2 : (wx % 8 - 2) % 8 = wx % 8 - 2 := Int.emod_eq_of_lt (by omega) (by omega)
            rw [hm2] at hsum; omega
          · have hm2 : (wx % 8 - 2) % 8 = wx % 8 - 2 + 8 := emod_eq_shift (by omega) (by omega)
            rw [hm2] at hsum; omega
    by_cases h4 : ∃ x1 y1, S (x1, y1) ∧ x1 % 8 = 4 ∧ y1 % 8 = 0
    · refine ⟨7, ?_⟩
      intro wx ⟨wy, hS⟩; unfold inArc
      have hc := hpt_cases wx wy hS
      have hsub := emod_sub_cases (by omega : (8 : Int) > 0) wx 7
      have h7m : (7 : Int) % 8 = 7 := by decide
      rw [h7m] at hsub
      have ⟨_, _⟩ := emod_bounds (by omega : (8 : Int) > 0) wx
      have ⟨_, _⟩ := emod_bounds (by omega : (8 : Int) > 0) (wx - 7)
      rcases hc with hok | ⟨hx4, hy0⟩ | ⟨hx6, hy5⟩
      · omega
      · omega
      · exfalso; exact hnot_both ⟨h4, ⟨wx, wy, hS, hx6, hy5⟩⟩
    · refine ⟨6, ?_⟩
      intro wx ⟨wy, hS⟩; unfold inArc
      have hc := hpt_cases wx wy hS
      have hsub := emod_sub_cases (by omega : (8 : Int) > 0) wx 6
      have h6m : (6 : Int) % 8 = 6 := by decide
      rw [h6m] at hsub
      have ⟨_, _⟩ := emod_bounds (by omega : (8 : Int) > 0) wx
      have ⟨_, _⟩ := emod_bounds (by omega : (8 : Int) > 0) (wx - 6)
      rcases hc with hok | ⟨hx4, hy0⟩ | ⟨hx6, hy5⟩
      · omega
      · exfalso; exact h4 ⟨wx, wy, hS, hx4, hy0⟩
      · omega

/--
  Lemma 5.2(1) (Full Unnormalized Even Long-Arc Lemma):
  For `m = 4` and all `m ≥ 6`, `n = 2m`, `k = m + 1`, if a clique `S` satisfies
  `span_y(S) = m + 1`, then `span_x(S) ≤ m + 1`.
-/
theorem even_long_arc_lemma {n m : Int} (hm : m ≥ 4) (hn : n = 2 * m)
    (S : Int × Int → Prop) (hcl : isClique n (m + 1) S)
    (hy_le : spanLe n (m + 1) (projY S))
    (hy_gt : ¬ spanLe n m (projY S)) :
    spanLe n (m + 1) (projX S) := by
  have hn0 : n > 0 := by omega
  rcases hy_le with ⟨y0, hycov⟩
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
  have hdy0N : dcn n y1 yN = m - 1 := by
    rw [dcn_symm hn0]; unfold dcn
    have hsp : yN - y1 = (yN - y0) - (y1 - y0) := by omega
    have hsub := emod_sub_cases hn0 (yN - y0) (y1 - y0)
    rw [← hsp, hyN, hy1] at hsub
    have ⟨_, _⟩ := emod_bounds hn0 (yN - y1)
    omega
  have hdx0N : dcn n x0 xN ≤ 2 := by
    have hd := hcl (x0, y1) (xN, yN) hS0 hSN; simp only [dist] at hd; omega
  have hreduct : ∀ (ex : Int), (ex = 1 ∨ ex = -1) →
      ((ex * (xN - x0)) % n = 0 ∨ (ex * (xN - x0)) % n = 1 ∨ (ex * (xN - x0)) % n = 2) →
      spanLe n (m + 1) (projX S) := by
    intro ex hex hxNm
    let S' : Int × Int → Prop := fun z =>
      ∃ u : Int × Int, S u ∧ (ex * (u.1 - x0)) % n = z.1 % n ∧ (u.2 - y0) % n = z.2 % n
    have hmul_dcn : ∀ a b : Int, dcn n (ex * a) (ex * b) = dcn n a b := by
      intro a b
      rcases hex with rfl | rfl
      · simp
      · have h1 : -1 * a = -a := by omega
        have h2 : -1 * b = -b := by omega
        rw [h1, h2, dcn_neg hn0]
    have hcl' : isClique n (m + 1) S' := by
      intro z1 z2 ⟨u1, hu1, h1x, h1y⟩ ⟨u2, hu2, h2x, h2y⟩
      have hd := hcl u1 u2 hu1 hu2; simp only [dist] at hd ⊢
      have hx : dcn n z1.1 z2.1 = dcn n u1.1 u2.1 := by
        rw [← dcn_mod_left, ← dcn_mod_right hn0, ← h1x, ← h2x, dcn_mod_left, dcn_mod_right hn0,
            hmul_dcn, dcn_sub_right]
      have hy : dcn n z1.2 z2.2 = dcn n u1.2 u2.2 := by
        rw [← dcn_mod_left, ← dcn_mod_right hn0, ← h1y, ← h2y, dcn_mod_left, dcn_mod_right hn0,
            dcn_sub_right]
      omega
    have hy_cov' : ∀ y, projY S' y → inArc n 0 (m + 1) y := by
      intro y ⟨x, u, hu, _, huy⟩; unfold inArc; rw [Int.sub_zero, ← huy]
      exact hycov u.2 ⟨u.1, hu⟩
    have hy_gt' : ¬ spanLe n m (projY S') := by
      intro hsp; apply hy_gt; apply spanLe_shift (c := y0)
      apply spanLe_subset _ hsp
      intro y ⟨x, hxy⟩
      refine ⟨ex * (x - x0), (x, y + y0), hxy, rfl, ?_⟩
      simp only
      have hsub : y + y0 - y0 = y := by omega
      rw [hsub]
    have hS0' : S' (0, 0) := ⟨(x0, y1), hS0, by simp, by simp [hy1]⟩
    have hSN' : S' ((ex * (xN - x0)) % n, m + 1) := by
      refine ⟨(xN, yN), hSN, by rw [Int.emod_emod], ?_⟩
      rw [hyN, Int.emod_eq_of_lt (by omega) (by omega)]
    have hsp' := even_long_arc_norm hm hn hxNm S' hcl' hy_cov' hy_gt' hS0' hSN'
    have h1 : spanLe n (m + 1) (fun x => projX S (ex * x + x0)) := by
      apply spanLe_subset _ hsp'
      intro x ⟨y, hSy⟩
      refine ⟨y - y0, (ex * x + x0, y), hSy, ?_, rfl⟩
      simp only
      have hsub : ex * (ex * x + x0 - x0) = x := by rcases hex with rfl | rfl <;> omega
      rw [hsub]
    rcases hex with rfl | rfl
    · apply spanLe_shift (c := x0); simpa using h1
    · apply spanLe_shift (c := x0)
      apply spanLe_neg hn0 (by omega) (by omega)
      have heq : (fun x => projX S (-x + x0)) = (fun x => projX S (-1 * x + x0)) := by
        funext x; congr 1; omega
      rwa [heq]
  have hxN_cases : ((xN - x0) % n = 0 ∨ (xN - x0) % n = 1 ∨ (xN - x0) % n = 2) ∨
                   ((-(xN - x0)) % n = 0 ∨ (-(xN - x0)) % n = 1 ∨ (-(xN - x0)) % n = 2) := by
    rw [dcn_symm hn0] at hdx0N; unfold dcn at hdx0N
    have ⟨_, _⟩ := emod_bounds hn0 (xN - x0)
    have hneg := emod_neg_cases hn0 (xN - x0)
    omega
  rcases hxN_cases with hpos | hneg
  · exact hreduct 1 (Or.inl rfl) (by simpa using hpos)
  · exact hreduct (-1) (Or.inr rfl) (by simp only [Int.neg_mul, Int.one_mul]; exact hneg)

/-! ### Lemma 5.2(2): Even Antipodal-Pair Lemma -/

/--
  Normalized core of Lemma 5.2(2):
  In `T_{2m, 2m}` (`m = 4 ∨ m ≥ 6`, `k = m + 1`), if a deep outside clique `S` contains
  `(0, 0)` and `(m, yq)` with `yq ∈ {0, 1}`, then `span_y(S) ≤ m + 1`.
-/
theorem even_antipodal_pair_norm {n m yq : Int} (hm : m ≥ 4) (hn : n = 2 * m)
    (hyq : yq = 0 ∨ yq = 1)
    (S : Int × Int → Prop) (hcl : isClique n (m + 1) S)
    (hx_gt : ¬ spanLe n m (projX S))
    (hp : S (0, 0)) (hq : S (m, yq)) :
    spanLe n (m + 1) (projY S) := by
  have hn0 : n > 0 := by omega
  have hdy_bound : ∀ wx wy, S (wx, wy) → dcn n wy 0 + dcn n wy yq ≤ m + 2 := by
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
    omega
  have hhit_hi : ∃ w, S w ∧ m + 1 ≤ w.1 % n := by
    by_cases h : ∃ w, S w ∧ m + 1 ≤ w.1 % n
    · exact h
    · exfalso; apply hx_gt; refine ⟨0, ?_⟩
      intro x ⟨y, hxy⟩; unfold inArc; rw [Int.sub_zero]
      have ⟨_, _⟩ := emod_bounds hn0 x
      by_cases hgt : m + 1 ≤ x % n
      · exfalso; exact h ⟨(x, y), hxy, hgt⟩
      · omega
  have hhit_lo : ∃ w, S w ∧ 1 ≤ w.1 % n ∧ w.1 % n ≤ m - 1 := by
    by_cases h : ∃ w, S w ∧ 1 ≤ w.1 % n ∧ w.1 % n ≤ m - 1
    · exact h
    · exfalso; apply hx_gt; refine ⟨m, ?_⟩
      intro x ⟨y, hxy⟩; unfold inArc
      have hsub := emod_sub_cases hn0 x m
      have hmm : m % n = m := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmm] at hsub
      have ⟨_, _⟩ := emod_bounds hn0 x
      have ⟨_, _⟩ := emod_bounds hn0 (x - m)
      by_cases hmid : 1 ≤ x % n ∧ x % n ≤ m - 1
      · exfalso; exact h ⟨(x, y), hxy, hmid.1, hmid.2⟩
      · omega
  rcases hhit_hi with ⟨⟨whx, why⟩, hSh, hwhx⟩; simp only at hwhx
  rcases hhit_lo with ⟨⟨wlx, wly⟩, hSl, hwlx1, hwlx2⟩; simp only at hwlx1 hwlx2
  have ⟨_, hwhx_lt⟩ := emod_bounds hn0 whx
  have ⟨_, hwlx_lt⟩ := emod_bounds hn0 wlx
  rcases hyq with rfl | rfl
  · by_cases hodd : m % 2 = 1
    · let r := m / 2
      refine ⟨-(r + 1), ?_⟩
      intro wy ⟨wx, hS⟩; unfold inArc
      have hb := hdy_bound wx wy hS
      have hd : dcn n wy 0 ≤ r + 1 := by omega
      unfold dcn at hd; rw [Int.sub_zero] at hd
      have hadd := emod_add_cases hn0 wy (r + 1)
      have hsp : wy + (r + 1) = wy - -(r + 1) := by omega
      have hrm : (r + 1) % n = r + 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hsp, hrm] at hadd
      have ⟨_, _⟩ := emod_bounds hn0 wy
      have ⟨_, _⟩ := emod_bounds hn0 (wy - -(r + 1))
      omega
    · let r := m / 2
      have hm_eq : m = 2 * r := by omega
      have hnot_both : ¬ ((∃ x1 y1, S (x1, y1) ∧ y1 % n = r + 1) ∧
                          (∃ x2 y2, S (x2, y2) ∧ y2 % n = n - (r + 1))) := by
        rintro ⟨⟨x1, y1, hS1, hy1⟩, ⟨x2, y2, hS2, hy2⟩⟩
        have hx_opts : ∀ x y, S (x, y) → dcn n y 0 = r + 1 → x % n = r ∨ x % n = 3 * r := by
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
        have hx1 := hx_opts x1 y1 hS1 (by unfold dcn; rw [Int.sub_zero, hy1]; omega)
        have hx2 := hx_opts x2 y2 hS2 (by unfold dcn; rw [Int.sub_zero, hy2]; omega)
        have hsame : (x1 % n = r ∧ x2 % n = r) ∨ (x1 % n = 3 * r ∧ x2 % n = 3 * r) := by
          have hd12 := hcl (x1, y1) (x2, y2) hS1 hS2
          simp only [dist] at hd12
          rw [← dcn_mod_left (a := x1), ← dcn_mod_right hn0 (b := x2)] at hd12
          rw [← dcn_mod_left (a := y1), hy1, ← dcn_mod_right hn0 (b := y2), hy2] at hd12
          have hdy12 : dcn n (r + 1) (n - (r + 1)) = 2 * r - 2 := by
            rw [dcn_symm hn0]; have := dcn_small hn0 (n - (r + 1)) (r + 1) (by omega) (by omega); omega
          have hdx_opp : dcn n r (3 * r) = 2 * r := by
            rw [dcn_symm hn0]; have := dcn_small hn0 (3 * r) r (by omega) (by omega); omega
          have hdx_opp' : dcn n (3 * r) r = 2 * r := by rw [dcn_symm hn0]; exact hdx_opp
          rcases hx1 with h1r | h13 <;> rcases hx2 with h2r | h23
          · left; exact ⟨h1r, h2r⟩
          · rw [h1r, h23, hdx_opp, hdy12] at hd12; omega
          · rw [h13, h2r, hdx_opp', hdy12] at hd12; omega
          · right; exact ⟨h13, h23⟩
        have hopp_contra : ∀ (wx wy c : Int), S (wx, wy) → (c = r ∨ c = 3 * r) →
            x1 % n = c → x2 % n = c → dcn n (wx % n) c ≥ r + 1 → False := by
          intro wx wy c hSw hc h1c h2c hdx_ge
          have hbw := hdy_bound wx wy hSw
          have hdy_w : dcn n wy 0 ≤ r + 1 := by omega
          have ⟨hwy0, hwy1⟩ := emod_bounds hn0 wy
          have hwy_r : wy % n ≤ r + 1 ∨ n - (r + 1) ≤ wy % n := by
            unfold dcn at hdy_w; rw [Int.sub_zero] at hdy_w; omega
          have hd1 := hcl (wx, wy) (x1, y1) hSw hS1
          have hd2 := hcl (wx, wy) (x2, y2) hSw hS2
          simp only [dist] at hd1 hd2
          rw [← dcn_mod_left (a := wx), ← dcn_mod_right hn0 (b := x1), h1c] at hd1
          rw [← dcn_mod_left (a := wx), ← dcn_mod_right hn0 (b := x2), h2c] at hd2
          rw [← dcn_mod_left (a := wy), ← dcn_mod_right hn0 (b := y1), hy1] at hd1
          rw [← dcn_mod_left (a := wy), ← dcn_mod_right hn0 (b := y2), hy2] at hd2
          by_cases hyext : dcn n wy 0 = r + 1
          · -- Extremal y = ±(r + 1): wx % n ∈ {r, 3r}, and since dcn(wx, c) ≥ r + 1, wx is opposite c!
            have hwxo := hx_opts wx wy hSw hyext
            have hdx_opp : dcn n r (3 * r) = 2 * r := by
              rw [dcn_symm hn0]; have := dcn_small hn0 (3 * r) r (by omega) (by omega); omega
            have hdx_opp' : dcn n (3 * r) r = 2 * r := by rw [dcn_symm hn0]; exact hdx_opp
            have hdx2r : dcn n (wx % n) c = 2 * r := by
              rcases hc with rfl | rfl <;> rcases hwxo with hw1 | hw2
              · rw [hw1, dcn_self hn0] at hdx_ge; omega
              · rw [hw2]; exact hdx_opp'
              · rw [hw1]; exact hdx_opp
              · rw [hw2, dcn_self hn0] at hdx_ge; omega
            have hdy12 : dcn n (r + 1) (n - (r + 1)) = 2 * r - 2 := by
              rw [dcn_symm hn0]; have := dcn_small hn0 (n - (r + 1)) (r + 1) (by omega) (by omega); omega
            have hdy21 : dcn n (n - (r + 1)) (r + 1) = 2 * r - 2 := by rw [dcn_symm hn0]; exact hdy12
            have hy_cases : wy % n = r + 1 ∨ wy % n = n - (r + 1) := by
              unfold dcn at hyext; rw [Int.sub_zero] at hyext; omega
            rcases hy_cases with hy_p | hy_m
            · rw [hy_p, hdx2r, hdy12] at hd2; omega
            · rw [hy_m, hdx2r, hdy21] at hd1; omega
          · -- Non-extremal y: wy % n ≤ r ∨ n - r ≤ wy % n
            have hwy_r' : wy % n ≤ r ∨ n - r ≤ wy % n := by
              unfold dcn at hdy_w hyext; rw [Int.sub_zero] at hdy_w hyext; omega
            rcases hwy_r' with hlo | hhi
            · have ha : dcn n (wy % n) (r + 1) = r + 1 - wy % n := by
                rw [dcn_symm hn0]; have := dcn_small hn0 (r + 1) (wy % n) (by omega) (by omega); omega
              have hb : dcn n (wy % n) (n - (r + 1)) =
                  min (n - (r + 1) - wy % n) (r + 1 + wy % n) := by
                rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
              omega
            · have ha : dcn n (wy % n) (n - (r + 1)) = wy % n - (n - (r + 1)) := by
                have := dcn_small hn0 (wy % n) (n - (r + 1)) (by omega) (by omega); omega
              have hb : dcn n (wy % n) (r + 1) =
                  min (wy % n - (r + 1)) (n - (wy % n - (r + 1))) := by
                unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
              omega
        rcases hsame with ⟨h1r, h2r⟩ | ⟨h13, h23⟩
        · exact hopp_contra whx why r hSh (Or.inl rfl) h1r h2r (by
            unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
        · exact hopp_contra wlx wly (3 * r) hSl (Or.inr rfl) h13 h23 (by
            rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega)
      by_cases hpos : ∃ x1 y1, S (x1, y1) ∧ y1 % n = r + 1
      · refine ⟨-r, ?_⟩
        intro wy ⟨wx, hS⟩; unfold inArc
        have hb := hdy_bound wx wy hS
        have hd : dcn n wy 0 ≤ r + 1 := by omega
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
      · refine ⟨-(r + 1), ?_⟩
        intro wy ⟨wx, hS⟩; unfold inArc
        have hb := hdy_bound wx wy hS
        have hd : dcn n wy 0 ≤ r + 1 := by omega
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
  · by_cases heven : m % 2 = 0
    · let r := m / 2
      refine ⟨-r, ?_⟩
      intro wy ⟨wx, hS⟩; unfold inArc
      have hsum := hdy_bound wx wy hS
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
    · let r := m / 2
      have hm_eq : m = 2 * r + 1 := by omega
      have hr2 : r ≥ 2 := by omega
      have hrange : ∀ wx wy, S (wx, wy) → wy % n ≤ r + 2 ∨ n - (r + 1) ≤ wy % n := by
        intro wx wy hS
        have hsum := hdy_bound wx wy hS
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
        have hx_top_opts : ∀ x y, S (x, y) → y % n = r + 2 → x % n = r ∨ x % n = 3 * r + 2 := by
          intro x y hS hy
          have h1 := hcl (x, y) (0, 0) hS hp
          have h2 := hcl (x, y) (m, 1) hS hq
          simp only [dist] at h1 h2
          rw [← dcn_mod_left (a := x) (b := 0), ← dcn_mod_left (a := y) (b := 0), hy] at h1
          rw [← dcn_mod_left (a := x) (b := m), ← dcn_mod_left (a := y) (b := 1), hy] at h2
          have hdy1 : dcn n (r + 2) 0 = r + 2 := by
            have := dcn_small hn0 (r + 2) 0 (by omega) (by omega); omega
          have hdy2 : dcn n (r + 2) 1 = r + 1 := by
            have := dcn_small hn0 (r + 2) 1 (by omega) (by omega); omega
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
        have hx_bot_opts : ∀ x y, S (x, y) → y % n = n - (r + 1) → x % n = r + 1 ∨ x % n = 3 * r + 1 := by
          intro x y hS hy
          have h1 := hcl (x, y) (0, 0) hS hp
          have h2 := hcl (x, y) (m, 1) hS hq
          simp only [dist] at h1 h2
          rw [← dcn_mod_left (a := x) (b := 0), ← dcn_mod_left (a := y) (b := 0), hy] at h1
          rw [← dcn_mod_left (a := x) (b := m), ← dcn_mod_left (a := y) (b := 1), hy] at h2
          have hdy1 : dcn n (n - (r + 1)) 0 = r + 1 := by
            have := dcn_large hn0 (n - (r + 1)) 0 (by omega) (by omega); omega
          have hdy2 : dcn n (n - (r + 1)) 1 = r + 2 := by
            have := dcn_large hn0 (n - (r + 1)) 1 (by omega) (by omega); omega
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
        have hx1_opts := hx_top_opts x1 y1 hS1 hy1
        have hx2_opts := hx_bot_opts x2 y2 hS2 hy2
        have hdy12 : dcn n (r + 2) (n - (r + 1)) = 2 * r - 1 := by
          rw [dcn_symm hn0]; have := dcn_small hn0 (n - (r + 1)) (r + 2) (by omega) (by omega); omega
        have hdy21 : dcn n (n - (r + 1)) (r + 2) = 2 * r - 1 := by rw [dcn_symm hn0]; exact hdy12
        have hdx_a : dcn n r (3 * r + 1) = 2 * r + 1 := by
          rw [dcn_symm hn0]; have := dcn_small hn0 (3 * r + 1) r (by omega) (by omega); omega
        have hdx_a' : dcn n (3 * r + 1) r = 2 * r + 1 := by rw [dcn_symm hn0]; exact hdx_a
        have hdx_b : dcn n (3 * r + 2) (r + 1) = 2 * r + 1 := by
          have := dcn_small hn0 (3 * r + 2) (r + 1) (by omega) (by omega); omega
        have hdx_b' : dcn n (r + 1) (3 * r + 2) = 2 * r + 1 := by rw [dcn_symm hn0]; exact hdx_b
        have hsame : (x1 % n = r ∧ x2 % n = r + 1) ∨ (x1 % n = 3 * r + 2 ∧ x2 % n = 3 * r + 1) := by
          have hd12 := hcl (x1, y1) (x2, y2) hS1 hS2
          simp only [dist] at hd12
          rw [← dcn_mod_left (a := x1), ← dcn_mod_right hn0 (b := x2)] at hd12
          rw [← dcn_mod_left (a := y1), hy1, ← dcn_mod_right hn0 (b := y2), hy2] at hd12
          rcases hx1_opts with h1a | h1b <;> rcases hx2_opts with h2a | h2b
          · left; exact ⟨h1a, h2a⟩
          · rw [h1a, h2b, hdx_a, hdy12] at hd12; omega
          · rw [h1b, h2a, hdx_b, hdy12] at hd12; omega
          · right; exact ⟨h1b, h2b⟩
        have hopp_contra : ∀ (wx wy c1 c2 : Int), S (wx, wy) →
            ((c1 = r ∧ c2 = r + 1) ∨ (c1 = 3 * r + 2 ∧ c2 = 3 * r + 1)) →
            x1 % n = c1 → x2 % n = c2 →
            dcn n (wx % n) c1 ≥ r + 1 → dcn n (wx % n) c2 ≥ r + 1 →
            dcn n (wx % n) c1 + dcn n (wx % n) c2 ≥ 2 * r + 3 → False := by
          intro wx wy c1 c2 hSw hc h1c h2c hge1 hge2 hsumx
          have hwy_r := hrange wx wy hSw
          have ⟨hwy0, hwy1⟩ := emod_bounds hn0 wy
          have hd1 := hcl (wx, wy) (x1, y1) hSw hS1
          have hd2 := hcl (wx, wy) (x2, y2) hSw hS2
          simp only [dist] at hd1 hd2
          rw [← dcn_mod_left (a := wx), ← dcn_mod_right hn0 (b := x1), h1c] at hd1
          rw [← dcn_mod_left (a := wx), ← dcn_mod_right hn0 (b := x2), h2c] at hd2
          rw [← dcn_mod_left (a := wy), ← dcn_mod_right hn0 (b := y1), hy1] at hd1
          rw [← dcn_mod_left (a := wy), ← dcn_mod_right hn0 (b := y2), hy2] at hd2
          by_cases hy_top : wy % n = r + 2
          · have hwxo := hx_top_opts wx wy hSw hy_top
            rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hwxo with hwa | hwb
            · rw [hwa, dcn_self hn0] at hge1; omega
            · rw [hwb, hy_top, hdx_b, hdy12] at hd2; omega
            · rw [hwa, hy_top, hdx_a, hdy12] at hd2; omega
            · rw [hwb, dcn_self hn0] at hge1; omega
          · by_cases hy_bot : wy % n = n - (r + 1)
            · have hwxo := hx_bot_opts wx wy hSw hy_bot
              rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hwxo with hwa | hwb
              · rw [hwa, dcn_self hn0] at hge2; omega
              · rw [hwb, hy_bot, hdx_a', hdy21] at hd1; omega
              · rw [hwa, hy_bot, hdx_b', hdy21] at hd1; omega
              · rw [hwb, dcn_self hn0] at hge2; omega
            · rcases hwy_r with hlo | hhi
              · have ha : dcn n (wy % n) (r + 2) = r + 2 - wy % n := by
                  rw [dcn_symm hn0]; have := dcn_small hn0 (r + 2) (wy % n) (by omega) (by omega); omega
                have hb : dcn n (wy % n) (n - (r + 1)) =
                    min (n - (r + 1) - wy % n) (r + 1 + wy % n) := by
                  rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
                omega
              · have ha : dcn n (wy % n) (n - (r + 1)) = wy % n - (n - (r + 1)) := by
                  have := dcn_small hn0 (wy % n) (n - (r + 1)) (by omega) (by omega); omega
                have hb : dcn n (wy % n) (r + 2) =
                    min (wy % n - (r + 2)) (n - (wy % n - (r + 2))) := by
                  unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
                omega
        rcases hsame with ⟨h1r, h2r⟩ | ⟨h13, h23⟩
        · have ha : dcn n (whx % n) r = min (whx % n - r) (n - (whx % n - r)) := by
            unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
          have hb : dcn n (whx % n) (r + 1) = min (whx % n - (r + 1)) (n - (whx % n - (r + 1))) := by
            unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
          exact hopp_contra whx why r (r + 1) hSh (Or.inl ⟨rfl, rfl⟩) h1r h2r (by omega) (by omega) (by omega)
        · have ha : dcn n (wlx % n) (3 * r + 2) =
              min (3 * r + 2 - wlx % n) (n - (3 * r + 2 - wlx % n)) := by
            rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
          have hb : dcn n (wlx % n) (3 * r + 1) =
              min (3 * r + 1 - wlx % n) (n - (3 * r + 1 - wlx % n)) := by
            rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]
          exact hopp_contra wlx wly (3 * r + 2) (3 * r + 1) hSl (Or.inr ⟨rfl, rfl⟩) h13 h23 (by omega) (by omega) (by omega)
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
  Lemma 5.2(2) (Full Unnormalized Even Antipodal-Pair Lemma):
  For `m = 4` and all `m ≥ 6`, `n = 2m`, `k = m + 1`, if a deep outside clique `S` contains
  an antipodal pair `p, q` with `dcn n p.1 q.1 = m`, then `span_y(S) ≤ m + 1` and `span_x(S) ≤ m + 1`.
-/
theorem even_antipodal_pair_lemma {n m : Int} (hm : m ≥ 4) (hn : n = 2 * m)
    (S : Int × Int → Prop) (hcl : isClique n (m + 1) S)
    (hx_gt : ¬ spanLe n m (projX S))
    (hy_gt : ¬ spanLe n m (projY S))
    (p q : Int × Int) (hp : S p) (hq : S q) (hanti : dcn n p.1 q.1 = m) :
    spanLe n (m + 1) (projY S) ∧ spanLe n (m + 1) (projX S) := by
  have hn0 : n > 0 := by omega
  have hdy_pq : dcn n p.2 q.2 ≤ 1 := by
    have hd := hcl p q hp hq; simp only [dist] at hd; omega
  have hqm : (q.1 - p.1) % n = m := by
    rw [dcn_symm hn0] at hanti; unfold dcn at hanti
    have ⟨_, _⟩ := emod_bounds hn0 (q.1 - p.1); omega
  have hreduct : ∀ (ey : Int), (ey = 1 ∨ ey = -1) →
      ((ey * (q.2 - p.2)) % n = 0 ∨ (ey * (q.2 - p.2)) % n = 1) →
      spanLe n (m + 1) (projY S) := by
    intro ey hey hyqm
    let S' : Int × Int → Prop := fun z =>
      ∃ u : Int × Int, S u ∧ (u.1 - p.1) % n = z.1 % n ∧ (ey * (u.2 - p.2)) % n = z.2 % n
    have hmul_dcn : ∀ a b : Int, dcn n (ey * a) (ey * b) = dcn n a b := by
      intro a b
      rcases hey with rfl | rfl
      · simp
      · have h1 : -1 * a = -a := by omega
        have h2 : -1 * b = -b := by omega
        rw [h1, h2, dcn_neg hn0]
    have hcl' : isClique n (m + 1) S' := by
      intro z1 z2 ⟨u1, hu1, h1x, h1y⟩ ⟨u2, hu2, h2x, h2y⟩
      have hd := hcl u1 u2 hu1 hu2; simp only [dist] at hd ⊢
      have hx : dcn n z1.1 z2.1 = dcn n u1.1 u2.1 := by
        rw [← dcn_mod_left, ← dcn_mod_right hn0, ← h1x, ← h2x, dcn_mod_left, dcn_mod_right hn0,
            dcn_sub_right]
      have hy : dcn n z1.2 z2.2 = dcn n u1.2 u2.2 := by
        rw [← dcn_mod_left, ← dcn_mod_right hn0, ← h1y, ← h2y, dcn_mod_left, dcn_mod_right hn0,
            hmul_dcn, dcn_sub_right]
      omega
    have hx_gt' : ¬ spanLe n m (projX S') := by
      intro hsp; apply hx_gt; apply spanLe_shift (c := p.1)
      apply spanLe_subset _ hsp
      intro x ⟨y, hSy⟩
      refine ⟨ey * (y - p.2), (x + p.1, y), hSy, ?_, rfl⟩
      simp only
      have hsub : x + p.1 - p.1 = x := by omega
      rw [hsub]
    have hp' : S' (0, 0) := ⟨p, hp, by simp, by simp⟩
    have hq' : S' (m, (ey * (q.2 - p.2)) % n) := by
      refine ⟨q, hq, ?_, by rw [Int.emod_emod]⟩
      rw [hqm, Int.emod_eq_of_lt (by omega) (by omega)]
    have hsp' := even_antipodal_pair_norm hm hn hyqm S' hcl' hx_gt' hp' hq'
    have h1 : spanLe n (m + 1) (fun y => projY S (ey * y + p.2)) := by
      apply spanLe_subset _ hsp'
      intro y ⟨x, hSx⟩
      refine ⟨x - p.1, (x, ey * y + p.2), hSx, rfl, ?_⟩
      simp only
      have hsub : ey * (ey * y + p.2 - p.2) = y := by rcases hey with rfl | rfl <;> omega
      rw [hsub]
    rcases hey with rfl | rfl
    · apply spanLe_shift (c := p.2); simpa using h1
    · apply spanLe_shift (c := p.2)
      apply spanLe_neg hn0 (by omega) (by omega)
      have heq : (fun y => projY S (-y + p.2)) = (fun y => projY S (-1 * y + p.2)) := by
        funext y; congr 1; omega
      rwa [heq]
  have hy_le : spanLe n (m + 1) (projY S) := by
    have hyq : ((q.2 - p.2) % n = 0 ∨ (q.2 - p.2) % n = 1) ∨
               ((-(q.2 - p.2)) % n = 0 ∨ (-(q.2 - p.2)) % n = 1) := by
      rw [dcn_symm hn0] at hdy_pq; unfold dcn at hdy_pq
      have ⟨_, _⟩ := emod_bounds hn0 (q.2 - p.2)
      have hneg := emod_neg_cases hn0 (q.2 - p.2)
      omega
    rcases hyq with hpos | hneg
    · exact hreduct 1 (Or.inl rfl) (by simpa using hpos)
    · exact hreduct (-1) (Or.inr rfl) (by simp only [Int.neg_mul, Int.one_mul]; exact hneg)
  exact ⟨hy_le, even_long_arc_lemma hm hn S hcl hy_le hy_gt⟩

/-! ### Corollary 5.3: Even No-Superspan Theorem -/

/--
  Corollary 5.3 (Even No-Superspan Theorem):
  For `m = 4` and ALL `m ≥ 6`, `n = 2m`, `k = m + 1`, every deep outside clique
  `S ∈ VR(T_{2m, 2m}; m + 1) \ U_even(m)` satisfies exact span `m + 1` in both coordinates:
  `spanLe n (m + 1) (projX S)` and `spanLe n (m + 1) (projY S)`.
-/
theorem even_no_superspan {n m : Int} (hm : m = 4 ∨ m ≥ 6) (hn : n = 2 * m)
    (S : Int × Int → Prop) (hcl : isClique n (m + 1) S)
    (hx_gt : ¬ spanLe n m (projX S))
    (hy_gt : ¬ spanLe n m (projY S)) :
    spanLe n (m + 1) (projX S) ∧ spanLe n (m + 1) (projY S) := by
  have hn0 : n > 0 := by omega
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
        exact hsp (even_antipodal_pair_lemma (by omega) hn T hT hxT hyT p q hp hq ha).2
      · have hne : ∃ u1, T u1 := by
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
        have hwit := cyclic_three_witness (n := n) (L := m) (g := m - 1) (a1 := u1.1)
          (A := projX T) (by omega) (by omega) (by omega) (by omega) (by omega)
          hxT ⟨u1.2, hu1⟩ hno_a
        rcases hwit with ⟨x2, x3, ⟨y2, hu2⟩, ⟨y3, hu3⟩,
          h12l, h12h, h23l, h23h, h31l, h31h, hgs⟩
        have hy_le := even_five_clique_span_lemma hm hn T hT u1 (x2, y2) (x3, y3) hu1 hu2 hu3
          h12l h12h h23l (by simp only; omega) h31l h31h hgs
        exact hsp (even_long_arc_lemma (by omega) hn T hT hy_le hyT)
  refine ⟨hmain S hcl hx_gt hy_gt, ?_⟩
  exact hmain (fun p => S (p.2, p.1)) (isClique_swap hcl) hy_gt hx_gt

/-! ### Theorem 5.4: Four-Tip Equation & Double-Twisted Diamond Classification -/

/--
  Theorem 5.4 (Even Four-Tip Cross-Distance Equation):
  For all `m ≥ 4`, `n = 2m`, `k = m + 1`, if a clique `S ⊆ [0, m+1]^2` hits all four
  boundary sides at `W = (0, yW)`, `E = (m+1, yE)`, `Sbot = (xS, 0)`, `N = (xN, m+1)`, then:
  `1 ≤ xS ≤ m`, `yE = xS`, `xN = m + 1 - xS`, `yW = m + 1 - xS`, and `|m + 1 - 2 * xS| ≤ 2`.
-/
theorem even_four_tips_equation {n m yW yE xS xN : Int} (hm : m ≥ 4) (hn : n = 2 * m)
    (hyW : 0 ≤ yW ∧ yW ≤ m + 1) (hyE : 0 ≤ yE ∧ yE ≤ m + 1)
    (hxS : 0 ≤ xS ∧ xS ≤ m + 1) (hxN : 0 ≤ xN ∧ xN ≤ m + 1)
    (hWE : dist n (0, yW) (m + 1, yE) ≤ m + 1)
    (hSN : dist n (xS, 0) (xN, m + 1) ≤ m + 1)
    (hWS : dist n (0, yW) (xS, 0) ≤ m + 1)
    (hES : dist n (m + 1, yE) (xS, 0) ≤ m + 1)
    (hWN : dist n (0, yW) (xN, m + 1) ≤ m + 1)
    (hEN : dist n (m + 1, yE) (xN, m + 1) ≤ m + 1) :
    1 ≤ xS ∧ xS ≤ m ∧ yE = xS ∧ xN = m + 1 - xS ∧ yW = m + 1 - xS ∧
    -(2 : Int) ≤ m + 1 - 2 * xS ∧ m + 1 - 2 * xS ≤ 2 := by
  have hn0 : n > 0 := by omega
  have hd0m1 : dcn n 0 (m + 1) = m - 1 := by
    rw [dcn_symm hn0]; have := dcn_large hn0 (m + 1) 0 (by omega) (by omega); omega
  have hdx0 : ∀ t : Int, 0 ≤ t → t ≤ m + 1 → dcn n 0 t = if t ≤ m then t else m - 1 := by
    intro t ht0 ht1
    rw [dcn_symm hn0]
    by_cases h : t ≤ m
    · simp only [h, ↓reduceIte]; have := dcn_small hn0 t 0 (by omega) (by omega); omega
    · simp only [h, ↓reduceIte]; have := dcn_large hn0 t 0 (by omega) (by omega); omega
  have hdxm : ∀ t : Int, 0 ≤ t → t ≤ m + 1 → dcn n (m + 1) t = if t = 0 then m - 1 else m + 1 - t := by
    intro t ht0 ht1
    by_cases h : t = 0
    · simp only [h, ↓reduceIte]; have := dcn_large hn0 (m + 1) 0 (by omega) (by omega); omega
    · simp only [h, ↓reduceIte]; have := dcn_small hn0 (m + 1) t (by omega) (by omega); omega
  simp only [dist] at hWE hSN hWS hES hWN hEN
  rw [hd0m1] at hWE hSN
  have hdiff_le2 : ∀ a b : Int, 0 ≤ a → a ≤ m + 1 → 0 ≤ b → b ≤ m + 1 →
      dcn n a b ≤ 2 → -2 ≤ a - b ∧ a - b ≤ 2 := by
    intro a b ha0 ha1 hb0 hb1 hd
    by_cases h : b ≤ a
    · unfold dcn at hd; rw [Int.emod_eq_of_lt (by omega) (by omega)] at hd; omega
    · rw [dcn_symm hn0] at hd; unfold dcn at hd; rw [Int.emod_eq_of_lt (by omega) (by omega)] at hd; omega
  have hWE2 := hdiff_le2 yW yE hyW.1 hyW.2 hyE.1 hyE.2 (by omega)
  have hSN2 := hdiff_le2 xS xN hxS.1 hxS.2 hxN.1 hxN.2 (by omega)
  have hWS_x := hdx0 xS hxS.1 hxS.2
  have hWS_y : dcn n yW 0 = if yW ≤ m then yW else m - 1 := by rw [dcn_symm hn0]; exact hdx0 yW hyW.1 hyW.2
  have hES_x := hdxm xS hxS.1 hxS.2
  have hES_y : dcn n yE 0 = if yE ≤ m then yE else m - 1 := by rw [dcn_symm hn0]; exact hdx0 yE hyE.1 hyE.2
  have hWN_x := hdx0 xN hxN.1 hxN.2
  have hWN_y : dcn n yW (m + 1) = if yW = 0 then m - 1 else m + 1 - yW := by
    rw [dcn_symm hn0]; exact hdxm yW hyW.1 hyW.2
  have hEN_x := hdxm xN hxN.1 hxN.2
  have hEN_y : dcn n yE (m + 1) = if yE = 0 then m - 1 else m + 1 - yE := by
    rw [dcn_symm hn0]; exact hdxm yE hyE.1 hyE.2
  omega

/--
  Chiral double-twisted diamond `D^{(2)}_{0, +1}(r)` (Theorem 5.4(2), for `n = 4r + 2`,
  `k = 2r + 2`, `r ≥ 3`): `B((0, 0), r)` together with the 4 unique boundary tips
  `(-(r+1), -1), (r+1, 1), (1, -(r+1)), (-1, r+1)`.
-/
def DoubleTwistedDiamond (r : Int) (p : Int × Int) : Prop :=
  (max p.1 (-p.1) + max p.2 (-p.2) ≤ r) ∨
  p = (-(r + 1), -1) ∨ p = (r + 1, 1) ∨ p = (1, -(r + 1)) ∨ p = (-1, r + 1)

theorem double_twisted_diamond_is_clique {n r : Int} (hr : r ≥ 2) (hn : n = 4 * r + 2) :
    isClique n (2 * r + 2) (DoubleTwistedDiamond r) := by
  have hn0 : n > 0 := by omega
  have hd_le : ∀ a b : Int, -(r + 1) ≤ a → a ≤ r + 1 → -(r + 1) ≤ b → b ≤ r + 1 →
      dcn n a b = min (max (a - b) (b - a)) (n - max (a - b) (b - a)) := by
    intro a b ha0 ha1 hb0 hb1
    by_cases h : b ≤ a
    · unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · rw [dcn_symm hn0]; unfold dcn; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  intro p q hp hq
  simp only [dist]
  have hp_box : -(r + 1) ≤ p.1 ∧ p.1 ≤ r + 1 ∧ -(r + 1) ≤ p.2 ∧ p.2 ≤ r + 1 := by
    rcases hp with h | rfl | rfl | rfl | rfl <;> (try simp only at *) <;> omega
  have hq_box : -(r + 1) ≤ q.1 ∧ q.1 ≤ r + 1 ∧ -(r + 1) ≤ q.2 ∧ q.2 ≤ r + 1 := by
    rcases hq with h | rfl | rfl | rfl | rfl <;> (try simp only at *) <;> omega
  have hx := hd_le p.1 q.1 hp_box.1 hp_box.2.1 hq_box.1 hq_box.2.1
  have hy := hd_le p.2 q.2 hp_box.2.2.1 hp_box.2.2.2 hq_box.2.2.1 hq_box.2.2.2
  rcases hp with hpi | rfl | rfl | rfl | rfl <;>
    rcases hq with hqi | rfl | rfl | rfl | rfl <;>
    (try simp only at hx hy ⊢) <;> omega

theorem double_twisted_diamond_subset_of_tips {n r : Int} (hr : r ≥ 2) (hn : n = 4 * r + 2)
    (p : Int × Int)
    (hbx : -(r + 1) ≤ p.1 ∧ p.1 ≤ r + 1) (hby : -(r + 1) ≤ p.2 ∧ p.2 ≤ r + 1)
    (hW : dist n p (-(r + 1), -1) ≤ 2 * r + 2)
    (hE : dist n p (r + 1, 1) ≤ 2 * r + 2)
    (hS : dist n p (1, -(r + 1)) ≤ 2 * r + 2)
    (hN : dist n p (-1, r + 1) ≤ 2 * r + 2) :
    DoubleTwistedDiamond r p := by
  have hn0 : n > 0 := by omega
  rcases p with ⟨x, y⟩
  simp only [dist] at hW hE hS hN
  simp only at hbx hby
  have hd_abs : ∀ a b : Int, -(n / 2) ≤ a - b → a - b ≤ n / 2 →
      dcn n a b = max (a - b) (b - a) := fun a b h1 h2 => dcn_eq_abs h1 h2 hn0
  have hWrap : dcn n (-(r + 1)) (r + 1) = 2 * r := by
    rw [dcn_symm hn0]; have := dcn_large hn0 (r + 1) (-(r + 1)) (by omega) (by omega); omega
  have hWrap' : dcn n (r + 1) (-(r + 1)) = 2 * r := by rw [dcn_symm hn0]; exact hWrap
  unfold DoubleTwistedDiamond
  by_cases hxW : x = -(r + 1)
  · subst hxW; right; left
    rw [hWrap] at hE
    have hy1 := hd_abs y 1 (by omega) (by omega)
    have hx1 := hd_abs (-(r + 1)) 1 (by omega) (by omega)
    have hxm1 := hd_abs (-(r + 1)) (-1) (by omega) (by omega)
    have hyS : dcn n y (-(r + 1)) = if y = r + 1 then 2 * r else y + (r + 1) := by
      by_cases hy : y = r + 1
      · subst hy; simp only [↓reduceIte]; exact hWrap'
      · simp only [hy, ↓reduceIte]; have := dcn_small hn0 y (-(r + 1)) (by omega) (by omega); omega
    have hyN : dcn n y (r + 1) = if y = -(r + 1) then 2 * r else (r + 1) - y := by
      by_cases hy : y = -(r + 1)
      · subst hy; simp only [↓reduceIte]; exact hWrap
      · simp only [hy, ↓reduceIte]; rw [dcn_symm hn0]; have := dcn_small hn0 (r + 1) y (by omega) (by omega); omega
    ext <;> omega
  · by_cases hxE : x = r + 1
    · subst hxE; right; right; left
      rw [hWrap'] at hW
      have hym1 := hd_abs y (-1) (by omega) (by omega)
      have hx1 := hd_abs (r + 1) 1 (by omega) (by omega)
      have hxm1 := hd_abs (r + 1) (-1) (by omega) (by omega)
      have hyS : dcn n y (-(r + 1)) = if y = r + 1 then 2 * r else y + (r + 1) := by
        by_cases hy : y = r + 1
        · subst hy; simp only [↓reduceIte]; exact hWrap'
        · simp only [hy, ↓reduceIte]; have := dcn_small hn0 y (-(r + 1)) (by omega) (by omega); omega
      have hyN : dcn n y (r + 1) = if y = -(r + 1) then 2 * r else (r + 1) - y := by
        by_cases hy : y = -(r + 1)
        · subst hy; simp only [↓reduceIte]; exact hWrap
        · simp only [hy, ↓reduceIte]; rw [dcn_symm hn0]; have := dcn_small hn0 (r + 1) y (by omega) (by omega); omega
      ext <;> omega
    · by_cases hyS : y = -(r + 1)
      · subst hyS; right; right; right; left
        rw [hWrap] at hN
        have hxm1 := hd_abs x (-1) (by omega) (by omega)
        have hxW' := hd_abs x (-(r + 1)) (by omega) (by omega)
        have hxE' := hd_abs x (r + 1) (by omega) (by omega)
        have hym1 := hd_abs (-(r + 1)) (-1) (by omega) (by omega)
        have hy1 := hd_abs (-(r + 1)) 1 (by omega) (by omega)
        ext <;> omega
      · by_cases hyN : y = r + 1
        · subst hyN; right; right; right; right
          rw [hWrap'] at hS
          have hx1 := hd_abs x 1 (by omega) (by omega)
          have hxW' := hd_abs x (-(r + 1)) (by omega) (by omega)
          have hxE' := hd_abs x (r + 1) (by omega) (by omega)
          have hym1 := hd_abs (r + 1) (-1) (by omega) (by omega)
          have hy1 := hd_abs (r + 1) 1 (by omega) (by omega)
          ext <;> omega
        · left; simp only
          have h1 := hd_abs x (-(r + 1)) (by omega) (by omega)
          have h2 := hd_abs y (-1) (by omega) (by omega)
          have h3 := hd_abs x (r + 1) (by omega) (by omega)
          have h4 := hd_abs y 1 (by omega) (by omega)
          have h5 := hd_abs x 1 (by omega) (by omega)
          have h6 := hd_abs y (-(r + 1)) (by omega) (by omega)
          have h7 := hd_abs x (-1) (by omega) (by omega)
          have h8 := hd_abs y (r + 1) (by omega) (by omega)
          omega

theorem double_twisted_diamond_center_and_tips {r : Int} (hr : r ≥ 2) :
    DoubleTwistedDiamond r (0, 0) ∧
    (∀ p, DoubleTwistedDiamond r p → p.1 = -(r + 1) → p = (-(r + 1), -1)) ∧
    (∀ p, DoubleTwistedDiamond r p → p.1 = r + 1 → p = (r + 1, 1)) ∧
    (∀ p, DoubleTwistedDiamond r p → p.2 = -(r + 1) → p = (1, -(r + 1))) ∧
    (∀ p, DoubleTwistedDiamond r p → p.2 = r + 1 → p = (-1, r + 1)) := by
  refine ⟨Or.inl (by omega), ?_, ?_, ?_, ?_⟩ <;>
  · intro ⟨x, y⟩ hp hcoord
    rcases hp with h | h | h | h | h
    · simp only at hcoord h; omega
    · cases h; simp only at hcoord ⊢; try (ext <;> omega)
    · cases h; simp only at hcoord ⊢; try (ext <;> omega)
    · cases h; simp only at hcoord ⊢; try (ext <;> omega)
    · cases h; simp only at hcoord ⊢; try (ext <;> omega)

end TorusVR
