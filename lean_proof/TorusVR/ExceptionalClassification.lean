/-
  TorusVR/ExceptionalClassification.lean

  Complete Lean 4 kernel-verified outside-clique classification and gluing structure for the
  two critical ratio k/n = 3/5 cases of Main Theorem B (Theorem 6.1):
    1. (n, k) = (5, 3):  50 twisted diamonds D_{p, ±1} (size 8) + 10 (1,2)-winding 5-cliques.
    2. (n, k) = (10, 6): 100 l1-balls B(p, 3) (size 25) + 200 double-twisted diamonds
                         D^{(2)}_{p, ±1} (size 17) + 40 scaled (1,2)-winding 5-cliques.

  Together with `TorusVR.MorseAndExceptional` (discrete Morse matching + exact Mayer–Vietoris
  degree -1 for all s ≥ 1), this eliminates all reliance on external brute-force enumeration
  scripts for Main Theorem B.
-/
import TorusVR.Basic
import TorusVR.OddCase
import TorusVR.EvenCase

namespace TorusVR

/-! ### Part 1: Complete Classification & Gluing for (n, k) = (5, 3) -/

/-- The 10 `(1, 2)`-winding 5-cliques on `T_{5, 5}` (`0 ≤ y0 < 5`, `eps ∈ {1, -1}`). -/
def Winding5_5 (y0 eps : Int) (p : Int × Int) : Prop :=
  (p.2 - (y0 + eps * 2 * p.1)) % 5 = 0

/-- Chiral twisted diamond `D_{0, +1}` at `r = 1` on `T_{5, 5}` (shifted to `[0, 3]^2`, size 8). -/
def TD5Pos (p : Int × Int) : Prop :=
  (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2) ∨
  p = (0, 1) ∨ p = (3, 2) ∨ p = (2, 0) ∨ p = (1, 3)

/-- Mirror twisted diamond `D_{0, -1}` at `r = 1` on `T_{5, 5}` (shifted to `[0, 3]^2`, size 8). -/
def TD5Neg (p : Int × Int) : Prop :=
  (1 ≤ p.1 ∧ p.1 ≤ 2 ∧ 1 ≤ p.2 ∧ p.2 ≤ 2) ∨
  p = (0, 2) ∨ p = (3, 1) ∨ p = (1, 0) ∨ p = (2, 3)

/-- Helper: `(a - a % n) % n = 0`. -/
private theorem sub_emod_self_mod (n a : Int) : (a - a % n) % n = 0 := by
  rw [Int.sub_emod, Int.emod_emod, Int.sub_self, Int.zero_emod]

/-- Helper: on `C_5`, `¬ spanLe 5 3 A` implies `A` hits every residue mod 5. -/
private theorem n5_full_proj_of_not_span3 {A : Int → Prop} (h : ¬ spanLe 5 3 A) :
    ∀ r : Fin 5, ∃ a, A a ∧ a % 5 = r.val := by
  intro r
  by_cases hex : ∃ a, A a ∧ a % 5 = r.val
  · exact hex
  · exfalso; apply h; refine ⟨(r.val : Int) + 1, ?_⟩
    intro x hAx; unfold inArc
    have hsub := emod_sub_cases (by omega : (5 : Int) > 0) x ((r.val : Int) + 1)
    have hrm : ((r.val : Int) + 1) % 5 = if r.val < 4 then (r.val : Int) + 1 else 0 := by
      by_cases hlt : r.val < 4
      · simp only [hlt, ↓reduceIte]; exact Int.emod_eq_of_lt (by omega) (by omega)
      · have hr4 : r.val = 4 := by omega
        simp only [hr4]; decide
    have ⟨_, _⟩ := emod_bounds (by omega : (5 : Int) > 0) x
    have ⟨_, _⟩ := emod_bounds (by omega : (5 : Int) > 0) (x - ((r.val : Int) + 1))
    by_cases hbad : x % 5 = r.val
    · exfalso; exact hex ⟨x, hAx, hbad⟩
    · omega

/--
  Unique-y-per-column lemma for `(5, 3)`:
  If a clique `S ∈ VR(T_{5,5}; 3)` hits all 5 columns (`¬ spanLe 5 3 (projX S)`) and has
  `¬ spanLe 5 2 (projY S)`, then no column contains two distinct `y`-residues mod 5.
-/
theorem n5_unique_y_per_col (S : Int × Int → Prop)
    (hcl : isClique 5 3 S)
    (hx4 : ¬ spanLe 5 3 (projX S))
    (hy_gt : ¬ spanLe 5 2 (projY S)) :
    ∀ p q : Int × Int, S p → S q → p.1 % 5 = q.1 % 5 → p.2 % 5 = q.2 % 5 := by
  have h5 : (5 : Int) > 0 := by omega
  have hfull := n5_full_proj_of_not_span3 hx4
  -- First rule out two points in the same column at y-distance 2
  have hno_d2 : ∀ p q : Int × Int, S p → S q → p.1 % 5 = q.1 % 5 → dcn 5 p.2 q.2 = 2 → False := by
    intro p q hp hq hx_eq hdy2
    -- WLOG shift so (q.2 - p.2) % 5 = 2 (swap p, q if (q.2 - p.2) % 5 = 3)
    have hnorm_d2 : ∀ a b : Int × Int, S a → S b → a.1 % 5 = b.1 % 5 →
        (b.2 - a.2) % 5 = 2 → False := by
      intro a b ha hb hxab hba2
      -- Find representatives in columns a.1 + 2 and a.1 + 3
      let r2 : Fin 5 := ⟨((a.1 + 2) % 5).toNat, by have := emod_bounds h5 (a.1 + 2); omega⟩
      let r3 : Fin 5 := ⟨((a.1 + 3) % 5).toNat, by have := emod_bounds h5 (a.1 + 3); omega⟩
      rcases hfull r2 with ⟨x2, ⟨y2, hS2⟩, hx2⟩
      rcases hfull r3 with ⟨x3, ⟨y3, hS3⟩, hx3⟩
      have hr2 : (r2.val : Int) = (a.1 + 2) % 5 := by simp [r2]; have := emod_bounds h5 (a.1 + 2); omega
      have hr3 : (r3.val : Int) = (a.1 + 3) % 5 := by simp [r3]; have := emod_bounds h5 (a.1 + 3); omega
      -- Both y2 and y3 must equal a.2 + 1 (mod 5)
      have hmid : ∀ x y : Int, S (x, y) → dcn 5 x a.1 = 2 → (y - a.2) % 5 = 1 := by
        intro x y hS hdx2
        have hd1 := hcl (x, y) a hS ha
        have hd2 := hcl (x, y) b hS hb
        simp only [dist] at hd1 hd2
        have hdx2b : dcn 5 x b.1 = 2 := by
          rw [← dcn_mod_right h5, ← hxab, dcn_mod_right h5]; exact hdx2
        have hdy1 : dcn 5 y a.2 ≤ 1 := by omega
        have hdy2' : dcn 5 y b.2 ≤ 1 := by omega
        unfold dcn at hdy1 hdy2'
        have hsub := emod_sub_cases h5 (y - a.2) (b.2 - a.2)
        have hsp : (y - a.2) - (b.2 - a.2) = y - b.2 := by omega
        rw [hsp, hba2] at hsub
        have ⟨_, _⟩ := emod_bounds h5 (y - a.2)
        have ⟨_, _⟩ := emod_bounds h5 (y - b.2)
        omega
      have hdx_x2 : dcn 5 x2 a.1 = 2 := by
        rw [← dcn_mod_left, hx2, hr2, dcn_mod_left]
        have h1 : x2 % 5 = (a.1 + 2) % 5 := by rw [hx2, hr2]
        unfold dcn; have hsp : a.1 + 2 - a.1 = 2 := by omega
        rw [hsp]; decide
      have hdx_x3 : dcn 5 x3 a.1 = 2 := by
        rw [← dcn_mod_left, hx3, hr3, dcn_mod_left]
        unfold dcn; have hsp : a.1 + 3 - a.1 = 3 := by omega
        rw [hsp]; decide
      have hy2_eq : (y2 - a.2) % 5 = 1 := hmid x2 y2 hS2 hdx_x2
      have hy3_eq : (y3 - a.2) % 5 = 1 := hmid x3 y3 hS3 hdx_x3
      -- Now EVERY (wx, wy) ∈ S has (wy - a.2) % 5 ∈ {0, 1, 2}, contradicting hy_gt!
      apply hy_gt; refine ⟨a.2, ?_⟩
      intro wy ⟨wx, hSw⟩; unfold inArc
      have ⟨hw0, hw1⟩ := emod_bounds h5 (wy - a.2)
      -- Check distance of wx to a.1, x2, x3: either d_x(wx, a.1) = 2 (then wy-a.2 ≡ 1),
      -- or d_x(wx, x2) = 2 or d_x(wx, x3) = 2 (then d_y(wy, a.2+1) ≤ 1 ⇒ wy-a.2 ∈ {0, 1, 2})!
      have hdx_cover : dcn 5 wx a.1 = 2 ∨ dcn 5 wx x2 = 2 ∨ dcn 5 wx x3 = 2 := by
        rw [← dcn_mod_right h5 (b := x2), hx2, hr2, dcn_mod_right h5]
        rw [← dcn_mod_right h5 (b := x3), hx3, hr3, dcn_mod_right h5]
        rw [← dcn_sub_right wx a.1 a.1, ← dcn_sub_right wx (a.1 + 2) a.1, ← dcn_sub_right wx (a.1 + 3) a.1]
        have hs1 : a.1 - a.1 = 0 := by omega
        have hs2 : a.1 + 2 - a.1 = 2 := by omega
        have hs3 : a.1 + 3 - a.1 = 3 := by omega
        rw [hs1, hs2, hs3]
        rw [← dcn_mod_left (a := wx - a.1) (b := 0),
            ← dcn_mod_left (a := wx - a.1) (b := 2),
            ← dcn_mod_left (a := wx - a.1) (b := 3)]
        have ⟨h0, h1⟩ := emod_bounds h5 (wx - a.1)
        let f : Fin 5 := ⟨((wx - a.1) % 5).toNat, by omega⟩
        have hf : (f.val : Int) = (wx - a.1) % 5 := by simp [f]; omega
        rw [← hf]
        have hdec : ∀ z : Fin 5, dcn 5 z.val 0 = 2 ∨ dcn 5 z.val 2 = 2 ∨ dcn 5 z.val 3 = 2 := by decide
        exact hdec f
      rcases hdx_cover with hda | hd2 | hd3
      · have := hmid wx wy hSw hda; omega
      · have hcl2 := hcl (wx, wy) (x2, y2) hSw hS2; simp only [dist] at hcl2
        have hdy : dcn 5 wy y2 ≤ 1 := by omega
        unfold dcn at hdy
        have hsub := emod_sub_cases h5 (wy - a.2) (y2 - a.2)
        have hsp : (wy - a.2) - (y2 - a.2) = wy - y2 := by omega
        rw [hsp, hy2_eq] at hsub
        have ⟨_, _⟩ := emod_bounds h5 (wy - y2)
        omega
      · have hcl3 := hcl (wx, wy) (x3, y3) hSw hS3; simp only [dist] at hcl3
        have hdy : dcn 5 wy y3 ≤ 1 := by omega
        unfold dcn at hdy
        have hsub := emod_sub_cases h5 (wy - a.2) (y3 - a.2)
        have hsp : (wy - a.2) - (y3 - a.2) = wy - y3 := by omega
        rw [hsp, hy3_eq] at hsub
        have ⟨_, _⟩ := emod_bounds h5 (wy - y3)
        omega
    have hcases : (q.2 - p.2) % 5 = 2 ∨ (p.2 - q.2) % 5 = 2 := by
      rw [dcn_symm h5] at hdy2; unfold dcn at hdy2
      have ⟨_, _⟩ := emod_bounds h5 (q.2 - p.2)
      have hneg := emod_neg_cases h5 (q.2 - p.2)
      have hsp : -(q.2 - p.2) = p.2 - q.2 := by omega
      rw [hsp] at hneg; omega
    rcases hcases with h2 | h2'
    · exact hnorm_d2 p q hp hq hx_eq h2
    · exact hnorm_d2 q p hq hp hx_eq.symm h2'
  -- Now rule out two points in the same column at y-distance 1
  intro p q hp hq hx_eq
  by_cases hyeq : p.2 % 5 = q.2 % 5
  · exact hyeq
  · exfalso
    have hdy_cases : dcn 5 p.2 q.2 = 1 ∨ dcn 5 p.2 q.2 = 2 := by
      unfold dcn
      have ⟨_, _⟩ := emod_bounds h5 (p.2 - q.2)
      have hsub := emod_sub_cases h5 p.2 q.2
      have ⟨_, _⟩ := emod_bounds h5 p.2
      have ⟨_, _⟩ := emod_bounds h5 q.2
      omega
    rcases hdy_cases with hdy1 | hdy2
    · -- Shift so (b.2 - a.2) % 5 = 1
      have hnorm_d1 : ∀ a b : Int × Int, S a → S b → a.1 % 5 = b.1 % 5 →
          (b.2 - a.2) % 5 = 1 → False := by
        intro a b ha hb hxab hba1
        let r2 : Fin 5 := ⟨((a.1 + 2) % 5).toNat, by have := emod_bounds h5 (a.1 + 2); omega⟩
        let r3 : Fin 5 := ⟨((a.1 + 3) % 5).toNat, by have := emod_bounds h5 (a.1 + 3); omega⟩
        rcases hfull r2 with ⟨x2, ⟨y2, hS2⟩, hx2⟩
        rcases hfull r3 with ⟨x3, ⟨y3, hS3⟩, hx3⟩
        have hr2 : (r2.val : Int) = (a.1 + 2) % 5 := by simp [r2]; have := emod_bounds h5 (a.1 + 2); omega
        have hr3 : (r3.val : Int) = (a.1 + 3) % 5 := by simp [r3]; have := emod_bounds h5 (a.1 + 3); omega
        have hmid01 : ∀ x y : Int, S (x, y) → dcn 5 x a.1 = 2 →
            (y - a.2) % 5 = 0 ∨ (y - a.2) % 5 = 1 := by
          intro x y hS hdx2
          have hd1 := hcl (x, y) a hS ha
          have hd2 := hcl (x, y) b hS hb
          simp only [dist] at hd1 hd2
          have hdx2b : dcn 5 x b.1 = 2 := by
            rw [← dcn_mod_right h5, ← hxab, dcn_mod_right h5]; exact hdx2
          have hdy1' : dcn 5 y a.2 ≤ 1 := by omega
          have hdy2' : dcn 5 y b.2 ≤ 1 := by omega
          unfold dcn at hdy1' hdy2'
          have hsub := emod_sub_cases h5 (y - a.2) (b.2 - a.2)
          have hsp : (y - a.2) - (b.2 - a.2) = y - b.2 := by omega
          rw [hsp, hba1] at hsub
          have ⟨_, _⟩ := emod_bounds h5 (y - a.2)
          have ⟨_, _⟩ := emod_bounds h5 (y - b.2)
          omega
        have hdx_x2 : dcn 5 x2 a.1 = 2 := by
          rw [← dcn_mod_left, hx2, hr2, dcn_mod_left]
          unfold dcn; have hsp : a.1 + 2 - a.1 = 2 := by omega
          rw [hsp]; decide
        have hdx_x3 : dcn 5 x3 a.1 = 2 := by
          rw [← dcn_mod_left, hx3, hr3, dcn_mod_left]
          unfold dcn; have hsp : a.1 + 3 - a.1 = 3 := by omega
          rw [hsp]; decide
        have hy2_01 := hmid01 x2 y2 hS2 hdx_x2
        have hy3_01 := hmid01 x3 y3 hS3 hdx_x3
        -- Every (wx, wy) ∈ S has (wy - a.2) % 5 ∈ {0, 1, 2, 4} (i.e. ≠ 3)
        have hne3 : ∀ wx wy : Int, S (wx, wy) → (wy - a.2) % 5 ≠ 3 := by
          intro wx wy hSw
          have hdx_cover : dcn 5 wx a.1 = 2 ∨ dcn 5 wx x2 = 2 ∨ dcn 5 wx x3 = 2 := by
            rw [← dcn_mod_right h5 (b := x2), hx2, hr2, dcn_mod_right h5]
            rw [← dcn_mod_right h5 (b := x3), hx3, hr3, dcn_mod_right h5]
            rw [← dcn_sub_right wx a.1 a.1, ← dcn_sub_right wx (a.1 + 2) a.1, ← dcn_sub_right wx (a.1 + 3) a.1]
            have hs1 : a.1 - a.1 = 0 := by omega
            have hs2 : a.1 + 2 - a.1 = 2 := by omega
            have hs3 : a.1 + 3 - a.1 = 3 := by omega
            rw [hs1, hs2, hs3,
                ← dcn_mod_left (a := wx - a.1) (b := 0),
                ← dcn_mod_left (a := wx - a.1) (b := 2),
                ← dcn_mod_left (a := wx - a.1) (b := 3)]
            have ⟨h0, h1⟩ := emod_bounds h5 (wx - a.1)
            let f : Fin 5 := ⟨((wx - a.1) % 5).toNat, by omega⟩
            have hf : (f.val : Int) = (wx - a.1) % 5 := by simp [f]; omega
            rw [← hf]
            have hdec : ∀ z : Fin 5, dcn 5 z.val 0 = 2 ∨ dcn 5 z.val 2 = 2 ∨ dcn 5 z.val 3 = 2 := by decide
            exact hdec f
          have ⟨_, _⟩ := emod_bounds h5 (wy - a.2)
          rcases hdx_cover with hda | hd2 | hd3
          · have := hmid01 wx wy hSw hda; omega
          · have hcl2 := hcl (wx, wy) (x2, y2) hSw hS2; simp only [dist] at hcl2
            have hdy : dcn 5 wy y2 ≤ 1 := by omega
            unfold dcn at hdy
            have hsub := emod_sub_cases h5 (wy - a.2) (y2 - a.2)
            have hsp : (wy - a.2) - (y2 - a.2) = wy - y2 := by omega
            rw [hsp] at hsub
            have ⟨_, _⟩ := emod_bounds h5 (wy - y2)
            omega
          · have hcl3 := hcl (wx, wy) (x3, y3) hSw hS3; simp only [dist] at hcl3
            have hdy : dcn 5 wy y3 ≤ 1 := by omega
            unfold dcn at hdy
            have hsub := emod_sub_cases h5 (wy - a.2) (y3 - a.2)
            have hsp : (wy - a.2) - (y3 - a.2) = wy - y3 := by omega
            rw [hsp] at hsub
            have ⟨_, _⟩ := emod_bounds h5 (wy - y3)
            omega
        -- Cannot hit BOTH 2 and 4 (else two points at y-dist 2 in cols ∈ {a.1+1, a.1+4} ⇒ dist 4 or same col d2!)
        have hnot_24 : ¬ ((∃ u, S u ∧ (u.2 - a.2) % 5 = 2) ∧ (∃ v, S v ∧ (v.2 - a.2) % 5 = 4)) := by
          rintro ⟨⟨u, hu, hu2⟩, ⟨v, hv, hv4⟩⟩
          have hu_col : (u.1 - a.1) % 5 = 1 ∨ (u.1 - a.1) % 5 = 4 := by
            have ⟨_, _⟩ := emod_bounds h5 (u.1 - a.1)
            by_cases h0 : (u.1 - a.1) % 5 = 0
            · exfalso
              have hx_eq' : u.1 % 5 = a.1 % 5 := by
                have hsub := emod_sub_cases h5 u.1 a.1
                have ⟨_, _⟩ := emod_bounds h5 u.1; have ⟨_, _⟩ := emod_bounds h5 a.1; omega
              exact hno_d2 u a hu ha hx_eq' (by unfold dcn; rw [hu2]; decide)
            · by_cases h23 : (u.1 - a.1) % 5 = 2 ∨ (u.1 - a.1) % 5 = 3
              · exfalso
                have hdx2 : dcn 5 u.1 a.1 = 2 := by unfold dcn; omega
                have := hmid01 u.1 u.2 hu hdx2; omega
              · omega
          have hv_col : (v.1 - a.1) % 5 = 1 ∨ (v.1 - a.1) % 5 = 4 := by
            have ⟨_, _⟩ := emod_bounds h5 (v.1 - a.1)
            by_cases h0 : (v.1 - a.1) % 5 = 0
            · exfalso
              have hx_eq' : v.1 % 5 = b.1 % 5 := by
                have hsub := emod_sub_cases h5 v.1 a.1
                have ⟨_, _⟩ := emod_bounds h5 v.1; have ⟨_, _⟩ := emod_bounds h5 a.1; omega
              have hdy_vb : dcn 5 v.2 b.2 = 2 := by
                unfold dcn
                have hsub := emod_sub_cases h5 (v.2 - a.2) (b.2 - a.2)
                have hsp : (v.2 - a.2) - (b.2 - a.2) = v.2 - b.2 := by omega
                rw [hsp, hv4, hba1] at hsub
                have ⟨_, _⟩ := emod_bounds h5 (v.2 - b.2); omega
              exact hno_d2 v b hv hb hx_eq' hdy_vb
            · by_cases h23 : (v.1 - a.1) % 5 = 2 ∨ (v.1 - a.1) % 5 = 3
              · exfalso
                have hdx2 : dcn 5 v.1 a.1 = 2 := by unfold dcn; omega
                have := hmid01 v.1 v.2 hv hdx2; omega
              · omega
          have hdy_uv : dcn 5 u.2 v.2 = 2 := by
            unfold dcn
            have hsub := emod_sub_cases h5 (u.2 - a.2) (v.2 - a.2)
            have hsp : (u.2 - a.2) - (v.2 - a.2) = u.2 - v.2 := by omega
            rw [hsp, hu2, hv4] at hsub
            have ⟨_, _⟩ := emod_bounds h5 (u.2 - v.2); omega
          by_cases hsame : (u.1 - a.1) % 5 = (v.1 - a.1) % 5
          · have hx_uv : u.1 % 5 = v.1 % 5 := by
              have h1 := emod_sub_cases h5 u.1 a.1; have h2 := emod_sub_cases h5 v.1 a.1
              have ⟨_, _⟩ := emod_bounds h5 u.1; have ⟨_, _⟩ := emod_bounds h5 v.1
              have ⟨_, _⟩ := emod_bounds h5 a.1; omega
            exact hno_d2 u v hu hv hx_uv hdy_uv
          · have hdx_uv : dcn 5 u.1 v.1 = 2 := by
              unfold dcn
              have hsub := emod_sub_cases h5 (u.1 - a.1) (v.1 - a.1)
              have hsp : (u.1 - a.1) - (v.1 - a.1) = u.1 - v.1 := by omega
              rw [hsp] at hsub
              have ⟨_, _⟩ := emod_bounds h5 (u.1 - v.1); omega
            have hd := hcl u v hu hv; simp only [dist] at hd; omega
        by_cases hhas2 : ∃ u, S u ∧ (u.2 - a.2) % 5 = 2
        · apply hy_gt; refine ⟨a.2, ?_⟩
          intro wy ⟨wx, hSw⟩; unfold inArc
          have ⟨_, _⟩ := emod_bounds h5 (wy - a.2)
          have h3 := hne3 wx wy hSw
          by_cases h4 : (wy - a.2) % 5 = 4
          · exfalso; exact hnot_24 ⟨hhas2, ⟨(wx, wy), hSw, h4⟩⟩
          · omega
        · apply hy_gt; refine ⟨a.2 - 1, ?_⟩
          intro wy ⟨wx, hSw⟩; unfold inArc
          have ⟨_, _⟩ := emod_bounds h5 (wy - a.2)
          have h3 := hne3 wx wy hSw
          have hadd := emod_add_cases h5 (wy - a.2) 1
          have hsp : (wy - a.2) + 1 = wy - (a.2 - 1) := by omega
          have h1m : (1 : Int) % 5 = 1 := by decide
          rw [hsp, h1m] at hadd
          have ⟨_, _⟩ := emod_bounds h5 (wy - (a.2 - 1))
          by_cases h2 : (wy - a.2) % 5 = 2
          · exfalso; exact hhas2 ⟨(wx, wy), hSw, h2⟩
          · omega
      have hcases : (q.2 - p.2) % 5 = 1 ∨ (p.2 - q.2) % 5 = 1 := by
        rw [dcn_symm h5] at hdy1; unfold dcn at hdy1
        have ⟨_, _⟩ := emod_bounds h5 (q.2 - p.2)
        have hneg := emod_neg_cases h5 (q.2 - p.2)
        have hsp : -(q.2 - p.2) = p.2 - q.2 := by omega
        rw [hsp] at hneg; omega
      rcases hcases with h1 | h1'
      · exact hnorm_d1 p q hp hq hx_eq h1
      · exact hnorm_d1 q p hq hp hx_eq.symm h1'
    · exact hno_d2 p q hp hq hx_eq hdy2

/-- Pure kernel check (625 cases): any 5-cycle in `C_5` with step `≤ 1` and span `> 2` is linear `±2t`. -/
private theorem n5_winding_cycle_forced :
    ∀ a1 a2 a3 a4 : Fin 5,
      dcn 5 0 a2.val ≤ 1 → dcn 5 a2.val a4.val ≤ 1 → dcn 5 a4.val a1.val ≤ 1 →
      dcn 5 a1.val a3.val ≤ 1 → dcn 5 a3.val 0 ≤ 1 →
      ((List.finRange 5).all (fun st =>
        !((0 + 5 - st.val) % 5 ≤ 2 &&
          (a1.val + 5 - st.val) % 5 ≤ 2 &&
          (a2.val + 5 - st.val) % 5 ≤ 2 &&
          (a3.val + 5 - st.val) % 5 ≤ 2 &&
          (a4.val + 5 - st.val) % 5 ≤ 2))) = true →
      (a1.val = 2 ∧ a2.val = 4 ∧ a3.val = 1 ∧ a4.val = 3) ∨
      (a1.val = 3 ∧ a2.val = 1 ∧ a3.val = 4 ∧ a4.val = 2) := by
  decide

/--
  Any outside clique `S ∈ VR(T_{5,5}; 3) \ U(2)` with `span_x(S) = 4` is contained in one of
  the exact 10 `(1, 2)`-winding 5-cliques `Winding5_5 y0 eps`.
-/
theorem n5_superspan_x_classification (S : Int × Int → Prop)
    (hcl : isClique 5 3 S)
    (hx4 : ¬ spanLe 5 3 (projX S))
    (hy_gt : ¬ spanLe 5 2 (projY S)) :
    ∃ y0 eps : Int, 0 ≤ y0 ∧ y0 < 5 ∧ (eps = 1 ∨ eps = -1) ∧
      ∀ p, S p → Winding5_5 y0 eps p := by
  have h5 : (5 : Int) > 0 := by omega
  have hfull := n5_full_proj_of_not_span3 hx4
  have huniq := n5_unique_y_per_col S hcl hx4 hy_gt
  rcases hfull 0 with ⟨x0, ⟨y0, hS0⟩, hx0⟩
  rcases hfull 1 with ⟨x1, ⟨y1, hS1⟩, hx1⟩
  rcases hfull 2 with ⟨x2, ⟨y2, hS2⟩, hx2⟩
  rcases hfull 3 with ⟨x3, ⟨y3, hS3⟩, hx3⟩
  rcases hfull 4 with ⟨x4, ⟨y4, hS4⟩, hx4'⟩
  let a1 : Fin 5 := ⟨((y1 - y0) % 5).toNat, by have := emod_bounds h5 (y1 - y0); omega⟩
  let a2 : Fin 5 := ⟨((y2 - y0) % 5).toNat, by have := emod_bounds h5 (y2 - y0); omega⟩
  let a3 : Fin 5 := ⟨((y3 - y0) % 5).toNat, by have := emod_bounds h5 (y3 - y0); omega⟩
  let a4 : Fin 5 := ⟨((y4 - y0) % 5).toNat, by have := emod_bounds h5 (y4 - y0); omega⟩
  have ha1 : (a1.val : Int) = (y1 - y0) % 5 := by simp [a1]; have := emod_bounds h5 (y1 - y0); omega
  have ha2 : (a2.val : Int) = (y2 - y0) % 5 := by simp [a2]; have := emod_bounds h5 (y2 - y0); omega
  have ha3 : (a3.val : Int) = (y3 - y0) % 5 := by simp [a3]; have := emod_bounds h5 (y3 - y0); omega
  have ha4 : (a4.val : Int) = (y4 - y0) % 5 := by simp [a4]; have := emod_bounds h5 (y4 - y0); omega
  have hdy_step : ∀ u v : Int × Int, S u → S v → dcn 5 (u.1 % 5) (v.1 % 5) = 2 →
      dcn 5 ((u.2 - y0) % 5) ((v.2 - y0) % 5) ≤ 1 := by
    intro u v hu hv hdx2
    have hd := hcl u v hu hv; simp only [dist] at hd
    rw [← dcn_mod_left (a := u.1), ← dcn_mod_right h5 (b := v.1), hdx2] at hd
    rw [dcn_mod_left, dcn_mod_right h5, dcn_sub_right]; omega
  have hstep02 : dcn 5 0 a2.val ≤ 1 := by
    have h := hdy_step (x0, y0) (x2, y2) hS0 hS2 (by simp [hx0, hx2]; decide)
    simp only [Int.sub_self, Int.zero_emod] at h; rw [ha2]; exact h
  have hstep24 : dcn 5 a2.val a4.val ≤ 1 := by
    have h := hdy_step (x2, y2) (x4, y4) hS2 hS4 (by simp [hx2, hx4']; decide)
    rw [ha2, ha4]; exact h
  have hstep41 : dcn 5 a4.val a1.val ≤ 1 := by
    have h := hdy_step (x4, y4) (x1, y1) hS4 hS1 (by simp [hx4', hx1]; decide)
    rw [ha4, ha1]; exact h
  have hstep13 : dcn 5 a1.val a3.val ≤ 1 := by
    have h := hdy_step (x1, y1) (x3, y3) hS1 hS3 (by simp [hx1, hx3]; decide)
    rw [ha1, ha3]; exact h
  have hstep30 : dcn 5 a3.val 0 ≤ 1 := by
    have h := hdy_step (x3, y3) (x0, y0) hS3 hS0 (by simp [hx3, hx0]; decide)
    simp only [Int.sub_self, Int.zero_emod] at h; rw [ha3]; exact h
  -- Because y is unique per column, every y ∈ projY S agrees mod 5 with one of y0..y4!
  have hnot_span2_prop : ∀ st : Fin 5, ¬ (
      (0 + 5 - st.val) % 5 ≤ 2 ∧
      (a1.val + 5 - st.val) % 5 ≤ 2 ∧
      (a2.val + 5 - st.val) % 5 ≤ 2 ∧
      (a3.val + 5 - st.val) % 5 ≤ 2 ∧
      (a4.val + 5 - st.val) % 5 ≤ 2) := by
    intro st ⟨h0, h1, h2, h3, h4⟩
    apply hy_gt; refine ⟨y0 + st.val, ?_⟩
    intro wy ⟨wx, hSw⟩; unfold inArc
    have ⟨_, _⟩ := emod_bounds h5 (wy - (y0 + st.val))
    have ⟨hxw0, hxw1⟩ := emod_bounds h5 wx
    have hsp : wy - (y0 + st.val) = (wy - y0) - st.val := by omega
    rw [hsp]
    have hmod_eq : ∀ yk : Int, wy % 5 = yk % 5 →
        ((wy - y0) - st.val) % 5 = ((yk - y0) % 5 - st.val) % 5 := by
      intro yk hyk
      have hst : (st.val : Int) % 5 = st.val := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.sub_emod, Int.sub_emod wy y0, hyk, ← Int.sub_emod yk y0, hst]
    have hnat_int : ∀ k : Fin 5, (((k.val : Int) - st.val) % 5) = (((k.val + 5 - st.val) % 5 : Nat) : Int) := by
      intro k
      have hk : k.val < 5 := k.isLt
      have hs : st.val < 5 := st.isLt
      omega
    have hcol : wx % 5 = 0 ∨ wx % 5 = 1 ∨ wx % 5 = 2 ∨ wx % 5 = 3 ∨ wx % 5 = 4 := by omega
    rcases hcol with hc | hc | hc | hc | hc
    · have hyk := huniq (wx, wy) (x0, y0) hSw hS0 (by rw [hc, hx0]; decide)
      rw [hmod_eq y0 hyk]; simp only [Int.sub_self, Int.zero_emod]
      have h0i := hnat_int 0; simp only [Fin.val_zero] at h0i; omega
    · have hyk := huniq (wx, wy) (x1, y1) hSw hS1 (by rw [hc, hx1]; decide)
      rw [hmod_eq y1 hyk, ← ha1]; have := hnat_int a1; omega
    · have hyk := huniq (wx, wy) (x2, y2) hSw hS2 (by rw [hc, hx2]; decide)
      rw [hmod_eq y2 hyk, ← ha2]; have := hnat_int a2; omega
    · have hyk := huniq (wx, wy) (x3, y3) hSw hS3 (by rw [hc, hx3]; decide)
      rw [hmod_eq y3 hyk, ← ha3]; have := hnat_int a3; omega
    · have hyk := huniq (wx, wy) (x4, y4) hSw hS4 (by rw [hc, hx4']; decide)
      rw [hmod_eq y4 hyk, ← ha4]; have := hnat_int a4; omega
  have hnot_span2 : ((List.finRange 5).all (fun st =>
      !((0 + 5 - st.val) % 5 ≤ 2 &&
        (a1.val + 5 - st.val) % 5 ≤ 2 &&
        (a2.val + 5 - st.val) % 5 ≤ 2 &&
        (a3.val + 5 - st.val) % 5 ≤ 2 &&
        (a4.val + 5 - st.val) % 5 ≤ 2))) = true := by
    rw [List.all_eq_true]
    intro st _
    have hnp := hnot_span2_prop st
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases c0 : (0 + 5 - st.val) % 5 ≤ 2
    · by_cases c1 : (a1.val + 5 - st.val) % 5 ≤ 2
      · by_cases c2 : (a2.val + 5 - st.val) % 5 ≤ 2
        · by_cases c3 : (a3.val + 5 - st.val) % 5 ≤ 2
          · right; intro c4; exact hnp ⟨c0, c1, c2, c3, c4⟩
          · left; right; exact c3
        · left; left; right; exact c2
      · left; left; left; right; exact c1
    · left; left; left; left; exact c0
  have hforced := n5_winding_cycle_forced a1 a2 a3 a4 hstep02 hstep24 hstep41 hstep13 hstep30 hnot_span2
  have ⟨hy0_0, hy0_5⟩ := emod_bounds h5 y0
  rcases hforced with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · refine ⟨y0 % 5, 1, hy0_0, hy0_5, Or.inl rfl, ?_⟩
    intro ⟨wx, wy⟩ hSw; unfold Winding5_5; simp only
    have ⟨_, _⟩ := emod_bounds h5 wx
    have hcol : wx % 5 = 0 ∨ wx % 5 = 1 ∨ wx % 5 = 2 ∨ wx % 5 = 3 ∨ wx % 5 = 4 := by omega
    have hred : ∀ k : Int, (wy - y0) % 5 = (2 * k) % 5 → wx % 5 = k →
        (wy - (y0 % 5 + 1 * 2 * wx)) % 5 = 0 := by
      intro k hyk hxk
      have h1 : (wy - (y0 % 5 + 1 * 2 * wx)) % 5 = ((wy - y0) % 5 - (2 * (wx % 5)) % 5) % 5 := by
        have ha : 1 * 2 * wx = 2 * wx := by omega
        have hb : (2 * wx) % 5 = (2 * (wx % 5)) % 5 := by
          rw [Int.mul_emod 2 wx, Int.mul_emod 2 (wx % 5), Int.emod_emod]
        rw [ha, Int.sub_emod, Int.add_emod, Int.emod_emod, hb, ← Int.add_emod, ← Int.sub_emod]
        have hsp : wy - (y0 + 2 * (wx % 5)) = (wy - y0) - 2 * (wx % 5) := by omega
        rw [hsp, Int.sub_emod]
      rw [h1, hyk, hxk, Int.sub_self, Int.zero_emod]
    rcases hcol with hc | hc | hc | hc | hc
    · have hyk := huniq (wx, wy) (x0, y0) hSw hS0 (by rw [hc, hx0]; decide)
      exact hred 0 (by rw [Int.sub_emod, hyk, ← Int.sub_emod]; simp) hc
    · have hyk := huniq (wx, wy) (x1, y1) hSw hS1 (by rw [hc, hx1]; decide)
      exact hred 1 (by rw [Int.sub_emod, hyk, ← Int.sub_emod, ← ha1, e1]; decide) hc
    · have hyk := huniq (wx, wy) (x2, y2) hSw hS2 (by rw [hc, hx2]; decide)
      exact hred 2 (by rw [Int.sub_emod, hyk, ← Int.sub_emod, ← ha2, e2]; decide) hc
    · have hyk := huniq (wx, wy) (x3, y3) hSw hS3 (by rw [hc, hx3]; decide)
      exact hred 3 (by rw [Int.sub_emod, hyk, ← Int.sub_emod, ← ha3, e3]; decide) hc
    · have hyk := huniq (wx, wy) (x4, y4) hSw hS4 (by rw [hc, hx4']; decide)
      exact hred 4 (by rw [Int.sub_emod, hyk, ← Int.sub_emod, ← ha4, e4]; decide) hc
  · refine ⟨y0 % 5, -1, hy0_0, hy0_5, Or.inr rfl, ?_⟩
    intro ⟨wx, wy⟩ hSw; unfold Winding5_5; simp only
    have ⟨_, _⟩ := emod_bounds h5 wx
    have hcol : wx % 5 = 0 ∨ wx % 5 = 1 ∨ wx % 5 = 2 ∨ wx % 5 = 3 ∨ wx % 5 = 4 := by omega
    have hred : ∀ k : Int, (wy - y0) % 5 = (-(2 * k)) % 5 → wx % 5 = k →
        (wy - (y0 % 5 + -1 * 2 * wx)) % 5 = 0 := by
      intro k hyk hxk
      have h1 : (wy - (y0 % 5 + -1 * 2 * wx)) % 5 = ((wy - y0) % 5 - (-(2 * (wx % 5))) % 5) % 5 := by
        have ha : -1 * 2 * wx = -(2 * wx) := by omega
        rw [ha, Int.sub_emod, Int.add_emod, Int.emod_emod]
        have hb : (-(2 * wx)) % 5 = (-(2 * (wx % 5))) % 5 := by
          have : -(2 * wx) = (-2) * wx := by omega
          have : -(2 * (wx % 5)) = (-2) * (wx % 5) := by omega
          rw [‹-(2 * wx) = -2 * wx›, ‹-(2 * (wx % 5)) = -2 * (wx % 5)›]
          rw [Int.mul_emod (-2) wx, Int.mul_emod (-2) (wx % 5), Int.emod_emod]
        rw [hb, ← Int.add_emod, ← Int.sub_emod]
        have hsp : wy - (y0 + -(2 * (wx % 5))) = (wy - y0) - -(2 * (wx % 5)) := by omega
        rw [hsp, Int.sub_emod]
      rw [h1, hyk, hxk, Int.sub_self, Int.zero_emod]
    rcases hcol with hc | hc | hc | hc | hc
    · have hyk := huniq (wx, wy) (x0, y0) hSw hS0 (by rw [hc, hx0]; decide)
      exact hred 0 (by rw [Int.sub_emod, hyk, ← Int.sub_emod]; simp) hc
    · have hyk := huniq (wx, wy) (x1, y1) hSw hS1 (by rw [hc, hx1]; decide)
      exact hred 1 (by rw [Int.sub_emod, hyk, ← Int.sub_emod, ← ha1, e1]; decide) hc
    · have hyk := huniq (wx, wy) (x2, y2) hSw hS2 (by rw [hc, hx2]; decide)
      exact hred 2 (by rw [Int.sub_emod, hyk, ← Int.sub_emod, ← ha2, e2]; decide) hc
    · have hyk := huniq (wx, wy) (x3, y3) hSw hS3 (by rw [hc, hx3]; decide)
      exact hred 3 (by rw [Int.sub_emod, hyk, ← Int.sub_emod, ← ha3, e3]; decide) hc
    · have hyk := huniq (wx, wy) (x4, y4) hSw hS4 (by rw [hc, hx4']; decide)
      exact hred 4 (by rw [Int.sub_emod, hyk, ← Int.sub_emod, ← ha4, e4]; decide) hc

/-- Pure kernel check: on `[0, 3]^2 ⊂ T_{5,5}`, any 4 boundary tips at distance ≤ 3 force `TD5Pos` or `TD5Neg`. -/
private theorem n5_four_tips_and_box_decide :
    ∀ yW yE xS xN : Fin 4,
      dist 5 (0, yW.val) (3, yE.val) ≤ 3 →
      dist 5 (xS.val, 0) (xN.val, 3) ≤ 3 →
      dist 5 (0, yW.val) (xS.val, 0) ≤ 3 →
      dist 5 (3, yE.val) (xS.val, 0) ≤ 3 →
      dist 5 (0, yW.val) (xN.val, 3) ≤ 3 →
      dist 5 (3, yE.val) (xN.val, 3) ≤ 3 →
      ((yW.val = 1 ∧ yE.val = 2 ∧ xS.val = 2 ∧ xN.val = 1) ∨
       (yW.val = 2 ∧ yE.val = 1 ∧ xS.val = 1 ∧ xN.val = 2)) := by
  decide

private theorem n5_td5pos_box_decide :
    ∀ x y : Fin 4,
      dist 5 (x.val, y.val) (0, 1) ≤ 3 →
      dist 5 (x.val, y.val) (3, 2) ≤ 3 →
      dist 5 (x.val, y.val) (2, 0) ≤ 3 →
      dist 5 (x.val, y.val) (1, 3) ≤ 3 →
      (1 ≤ x.val ∧ x.val ≤ 2 ∧ 1 ≤ y.val ∧ y.val ≤ 2) ∨
      (x.val = 0 ∧ y.val = 1) ∨ (x.val = 3 ∧ y.val = 2) ∨
      (x.val = 2 ∧ y.val = 0) ∨ (x.val = 1 ∧ y.val = 3) := by
  decide

private theorem n5_td5neg_box_decide :
    ∀ x y : Fin 4,
      dist 5 (x.val, y.val) (0, 2) ≤ 3 →
      dist 5 (x.val, y.val) (3, 1) ≤ 3 →
      dist 5 (x.val, y.val) (1, 0) ≤ 3 →
      dist 5 (x.val, y.val) (2, 3) ≤ 3 →
      (1 ≤ x.val ∧ x.val ≤ 2 ∧ 1 ≤ y.val ∧ y.val ≤ 2) ∨
      (x.val = 0 ∧ y.val = 2) ∨ (x.val = 3 ∧ y.val = 1) ∨
      (x.val = 1 ∧ y.val = 0) ∨ (x.val = 2 ∧ y.val = 3) := by
  decide

/--
  Complete Outside-Clique Classification for `(n, k) = (5, 3)` (Theorem 6.1, Step 1 for `n = 5`):
  Every outside clique `S ∈ VR(T_{5,5}; 3) \ U(2)` is contained in EITHER:
  - one of the 50 twisted diamonds (a translate `(x0, y0) + TD5Pos` or `(x0, y0) + TD5Neg`), OR
  - one of the 10 `(1, 2)`-winding 5-cliques `Winding5_5 y0 eps`.
-/
theorem n5_complete_outside_classification (S : Int × Int → Prop)
    (hcl : isClique 5 3 S)
    (hx_gt : ¬ spanLe 5 2 (projX S))
    (hy_gt : ¬ spanLe 5 2 (projY S)) :
    (∃ x0 y0 : Int,
      (∀ p, S p → TD5Pos ((p.1 - x0) % 5, (p.2 - y0) % 5)) ∨
      (∀ p, S p → TD5Neg ((p.1 - x0) % 5, (p.2 - y0) % 5))) ∨
    (∃ y0 eps : Int, 0 ≤ y0 ∧ y0 < 5 ∧ (eps = 1 ∨ eps = -1) ∧
      ∀ p, S p → Winding5_5 y0 eps p) := by
  have h5 : (5 : Int) > 0 := by omega
  by_cases hx3 : spanLe 5 3 (projX S)
  · by_cases hy3 : spanLe 5 3 (projY S)
    · -- Both spans = 3: shift to [0, 3]^2 and apply 4-tip box classification
      left
      rcases hx3 with ⟨x0, hx0⟩
      rcases hy3 with ⟨y0, hy0⟩
      -- Both endpoints 0 and 3 must be hit in x and y (else span ≤ 2)
      have hhit_x0 : ∃ p, S p ∧ (p.1 - x0) % 5 = 0 := by
        by_cases h : ∃ p, S p ∧ (p.1 - x0) % 5 = 0
        · exact h
        · exfalso; apply hx_gt; refine ⟨x0 + 1, ?_⟩
          intro x ⟨y, hxy⟩; unfold inArc
          have hc := hx0 x ⟨y, hxy⟩; unfold inArc at hc
          have hsub := emod_sub_cases h5 (x - x0) 1
          have hsp : (x - x0) - 1 = x - (x0 + 1) := by omega
          have h1m : (1 : Int) % 5 = 1 := by decide
          rw [hsp, h1m] at hsub
          have ⟨_, _⟩ := emod_bounds h5 (x - (x0 + 1))
          by_cases hz : (x - x0) % 5 = 0
          · exfalso; exact h ⟨(x, y), hxy, hz⟩
          · omega
      have hhit_x3 : ∃ p, S p ∧ (p.1 - x0) % 5 = 3 := by
        by_cases h : ∃ p, S p ∧ (p.1 - x0) % 5 = 3
        · exact h
        · exfalso; apply hx_gt; refine ⟨x0, ?_⟩
          intro x ⟨y, hxy⟩; unfold inArc
          have hc := hx0 x ⟨y, hxy⟩; unfold inArc at hc
          by_cases h3 : (x - x0) % 5 = 3
          · exfalso; exact h ⟨(x, y), hxy, h3⟩
          · omega
      have hhit_y0 : ∃ p, S p ∧ (p.2 - y0) % 5 = 0 := by
        by_cases h : ∃ p, S p ∧ (p.2 - y0) % 5 = 0
        · exact h
        · exfalso; apply hy_gt; refine ⟨y0 + 1, ?_⟩
          intro y ⟨x, hxy⟩; unfold inArc
          have hc := hy0 y ⟨x, hxy⟩; unfold inArc at hc
          have hsub := emod_sub_cases h5 (y - y0) 1
          have hsp : (y - y0) - 1 = y - (y0 + 1) := by omega
          have h1m : (1 : Int) % 5 = 1 := by decide
          rw [hsp, h1m] at hsub
          have ⟨_, _⟩ := emod_bounds h5 (y - (y0 + 1))
          by_cases hz : (y - y0) % 5 = 0
          · exfalso; exact h ⟨(x, y), hxy, hz⟩
          · omega
      have hhit_y3 : ∃ p, S p ∧ (p.2 - y0) % 5 = 3 := by
        by_cases h : ∃ p, S p ∧ (p.2 - y0) % 5 = 3
        · exact h
        · exfalso; apply hy_gt; refine ⟨y0, ?_⟩
          intro y ⟨x, hxy⟩; unfold inArc
          have hc := hy0 y ⟨x, hxy⟩; unfold inArc at hc
          by_cases h3 : (y - y0) % 5 = 3
          · exfalso; exact h ⟨(x, y), hxy, h3⟩
          · omega
      rcases hhit_x0 with ⟨pW, hpW, hWx⟩
      rcases hhit_x3 with ⟨pE, hpE, hEx⟩
      rcases hhit_y0 with ⟨pS, hpS, hSy⟩
      rcases hhit_y3 with ⟨pN, hpN, hNy⟩
      have hbox : ∀ p, S p → 0 ≤ (p.1 - x0) % 5 ∧ (p.1 - x0) % 5 ≤ 3 ∧
                             0 ≤ (p.2 - y0) % 5 ∧ (p.2 - y0) % 5 ≤ 3 := fun p hp =>
        ⟨(hx0 p.1 ⟨p.2, hp⟩).1, (hx0 p.1 ⟨p.2, hp⟩).2, (hy0 p.2 ⟨p.1, hp⟩).1, (hy0 p.2 ⟨p.1, hp⟩).2⟩
      have hdist_sh : ∀ p q, S p → S q →
          dist 5 ((p.1 - x0) % 5, (p.2 - y0) % 5) ((q.1 - x0) % 5, (q.2 - y0) % 5) ≤ 3 := by
        intro p q hp hq
        have hd := hcl p q hp hq; simp only [dist] at hd ⊢
        rw [dcn_mod_left, dcn_mod_right h5, dcn_sub_right]
        rw [dcn_mod_left, dcn_mod_right h5, dcn_sub_right]
        exact hd
      have hWb := hbox pW hpW; have hEb := hbox pE hpE
      have hSb := hbox pS hpS; have hNb := hbox pN hpN
      let yW : Fin 4 := ⟨((pW.2 - y0) % 5).toNat, by omega⟩
      let yE : Fin 4 := ⟨((pE.2 - y0) % 5).toNat, by omega⟩
      let xS : Fin 4 := ⟨((pS.1 - x0) % 5).toNat, by omega⟩
      let xN : Fin 4 := ⟨((pN.1 - x0) % 5).toNat, by omega⟩
      have hyW : (yW.val : Int) = (pW.2 - y0) % 5 := by simp [yW]; omega
      have hyE : (yE.val : Int) = (pE.2 - y0) % 5 := by simp [yE]; omega
      have hxS : (xS.val : Int) = (pS.1 - x0) % 5 := by simp [xS]; omega
      have hxN : (xN.val : Int) = (pN.1 - x0) % 5 := by simp [xN]; omega
      have htips := n5_four_tips_and_box_decide yW yE xS xN
        (by have h := hdist_sh pW pE hpW hpE; rw [hWx, hEx, ← hyW, ← hyE] at h; exact h)
        (by have h := hdist_sh pS pN hpS hpN; rw [hSy, hNy, ← hxS, ← hxN] at h; exact h)
        (by have h := hdist_sh pW pS hpW hpS; rw [hWx, hSy, ← hyW, ← hxS] at h; exact h)
        (by have h := hdist_sh pE pS hpE hpS; rw [hEx, hSy, ← hyE, ← hxS] at h; exact h)
        (by have h := hdist_sh pW pN hpW hpN; rw [hWx, hNy, ← hyW, ← hxN] at h; exact h)
        (by have h := hdist_sh pE pN hpE hpN; rw [hEx, hNy, ← hyE, ← hxN] at h; exact h)
      refine ⟨x0, y0, ?_⟩
      rcases htips with ⟨eW, eE, eS, eN⟩ | ⟨eW, eE, eS, eN⟩
      · left; intro p hp
        have hpb := hbox p hp
        let fx : Fin 4 := ⟨((p.1 - x0) % 5).toNat, by omega⟩
        let fy : Fin 4 := ⟨((p.2 - y0) % 5).toNat, by omega⟩
        have hfx : (fx.val : Int) = (p.1 - x0) % 5 := by simp [fx]; omega
        have hfy : (fy.val : Int) = (p.2 - y0) % 5 := by simp [fy]; omega
        have hres := n5_td5pos_box_decide fx fy
          (by rw [hfx, hfy]; have h := hdist_sh p pW hp hpW; rw [hWx, ← hyW, eW] at h; exact h)
          (by rw [hfx, hfy]; have h := hdist_sh p pE hp hpE; rw [hEx, ← hyE, eE] at h; exact h)
          (by rw [hfx, hfy]; have h := hdist_sh p pS hp hpS; rw [hSy, ← hxS, eS] at h; exact h)
          (by rw [hfx, hfy]; have h := hdist_sh p pN hp hpN; rw [hNy, ← hxN, eN] at h; exact h)
        unfold TD5Pos; simp only [← hfx, ← hfy]
        rcases hres with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; omega
        · right; left; ext <;> simp [h1, h2]
        · right; right; left; ext <;> simp [h1, h2]
        · right; right; right; left; ext <;> simp [h1, h2]
        · right; right; right; right; ext <;> simp [h1, h2]
      · right; intro p hp
        have hpb := hbox p hp
        let fx : Fin 4 := ⟨((p.1 - x0) % 5).toNat, by omega⟩
        let fy : Fin 4 := ⟨((p.2 - y0) % 5).toNat, by omega⟩
        have hfx : (fx.val : Int) = (p.1 - x0) % 5 := by simp [fx]; omega
        have hfy : (fy.val : Int) = (p.2 - y0) % 5 := by simp [fy]; omega
        have hres := n5_td5neg_box_decide fx fy
          (by rw [hfx, hfy]; have h := hdist_sh p pW hp hpW; rw [hWx, ← hyW, eW] at h; exact h)
          (by rw [hfx, hfy]; have h := hdist_sh p pE hp hpE; rw [hEx, ← hyE, eE] at h; exact h)
          (by rw [hfx, hfy]; have h := hdist_sh p pS hp hpS; rw [hSy, ← hxS, eS] at h; exact h)
          (by rw [hfx, hfy]; have h := hdist_sh p pN hp hpN; rw [hNy, ← hxN, eN] at h; exact h)
        unfold TD5Neg; simp only [← hfx, ← hfy]
        rcases hres with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; omega
        · right; left; ext <;> simp [h1, h2]
        · right; right; left; ext <;> simp [h1, h2]
        · right; right; right; left; ext <;> simp [h1, h2]
        · right; right; right; right; ext <;> simp [h1, h2]
    · -- span_y(S) = 4: apply `n5_superspan_x_classification` to coordinate-swapped S
      right
      have hsw := n5_superspan_x_classification (fun p => S (p.2, p.1)) (isClique_swap hcl) hy3 hx_gt
      rcases hsw with ⟨x0, eps, hx0_0, hx0_5, heps, hmem⟩
      -- Swap maps `x - (x0 + eps*2*y) ≡ 0 (mod 5)` to `y - (y0' + (-eps)*2*x) ≡ 0 (mod 5)`
      -- since `2 * (eps * 2) = 4 * eps ≡ -eps (mod 5)`!
      let y0' := (eps * 2 * x0) % 5
      have ⟨hy0'0, hy0'5⟩ := emod_bounds h5 (eps * 2 * x0)
      refine ⟨y0', -eps, hy0'0, hy0'5, (by rcases heps with rfl | rfl <;> omega), ?_⟩
      intro ⟨wx, wy⟩ hSw; unfold Winding5_5; simp only
      have h1 := hmem (wy, wx) hSw; unfold Winding5_5 at h1; simp only at h1
      -- Since 2 * 2 = 4 ≡ -1 (mod 5): multiply congruence `wx - (x0 + eps*2*wy) ≡ 0` by `eps*2`
      rcases heps with rfl | rfl
      · have hmul : (2 * (wx - (x0 + 1 * 2 * wy))) % 5 = 0 := by
          rw [Int.mul_emod, h1, Int.mul_zero, Int.zero_emod]
        have heq : wy - ((1 * 2 * x0) % 5 + -1 * 2 * wx) =
            (2 * (wx - (x0 + 1 * 2 * wy)) + 5 * wy) + (2 * x0 - (2 * x0) % 5) := by
          have h12 : 1 * 2 * x0 = 2 * x0 := by omega
          rw [h12]; omega
        rw [heq, Int.add_emod, Int.add_emod _ (5 * wy), hmul, Int.mul_emod_right, Int.zero_add]
        rw [sub_emod_self_mod]; decide
      · have hmul : ((-2) * (wx - (x0 + -1 * 2 * wy))) % 5 = 0 := by
          rw [Int.mul_emod, h1, Int.mul_zero, Int.zero_emod]
        have heq : wy - ((-1 * 2 * x0) % 5 + -(-1) * 2 * wx) =
            ((-2) * (wx - (x0 + -1 * 2 * wy)) + 5 * wy) + ((-2 * x0) - (-2 * x0) % 5) := by
          have h12 : -1 * 2 * x0 = -2 * x0 := by omega
          rw [h12]; omega
        rw [heq, Int.add_emod, Int.add_emod _ (5 * wy), hmul, Int.mul_emod_right, Int.zero_add]
        rw [sub_emod_self_mod]; decide
  · right; exact n5_superspan_x_classification S hcl hx3 hy_gt

/-! #### Finite Kernel Verification of `(5, 3)` Gluing & Disjointness -/

/-- Decidable check that a list of points on `T_{5,5}` lies in `U(2)` (`span_x ≤ 2 ∨ span_y ≤ 2`). -/
private def inU5 (pts : List (Fin 5 × Fin 5)) : Bool :=
  (List.range 5).any (fun st => pts.all (fun p => ((p.1.val : Int) - st) % 5 ≤ 2)) ||
  (List.range 5).any (fun st => pts.all (fun p => ((p.2.val : Int) - st) % 5 ≤ 2))

private def td5Pts (x0 y0 : Fin 5) (pos : Bool) : List (Fin 5 × Fin 5) :=
  let base : List (Nat × Nat) :=
    if pos then [(1,1),(1,2),(2,1),(2,2),(0,1),(3,2),(2,0),(1,3)]
    else        [(1,1),(1,2),(2,1),(2,2),(0,2),(3,1),(1,0),(2,3)]
  base.map (fun (dx, dy) => (⟨(x0.val + dx) % 5, by omega⟩, ⟨(y0.val + dy) % 5, by omega⟩))

private def td5Tips (x0 y0 : Fin 5) (pos : Bool) : List (Fin 5 × Fin 5) :=
  let base : List (Nat × Nat) :=
    if pos then [(0,1),(3,2),(2,0),(1,3)] else [(0,2),(3,1),(1,0),(2,3)]
  base.map (fun (dx, dy) => (⟨(x0.val + dx) % 5, by omega⟩, ⟨(y0.val + dy) % 5, by omega⟩))

private def w5Pts5 (y0 : Fin 5) (pos : Bool) : List (Fin 5 × Fin 5) :=
  (List.finRange 5).map (fun t =>
    (t, ⟨if pos then (y0.val + 2 * t.val) % 5 else (y0.val + 3 * t.val) % 5, by split <;> omega⟩))

/--
  Kernel-verified gluing & disjointness theorem for `(n, k) = (5, 3)` (ZERO `native_decide`):
  1. The 50 twisted diamonds are cliques of size 8; any two distinct diamonds intersect in `U(2)`.
  2. The 10 winding 5-cliques are cliques of size 5; any two distinct 5-cliques intersect in `U(2)`.
  3. Every 3-face `F_t = C_5 \ {p_t}` of every one of the 10 winding 5-cliques equals the
     exact 4-tip set of a UNIQUE twisted diamond among the 50 diamonds!
-/
theorem n5_gluing_and_disjointness :
    -- (1) By translation invariance, check (0,0,true) & (0,0,false) against all 50 twisted diamonds
    (∀ pos0 : Bool, ∀ x1 y1 : Fin 5, ∀ pos1 : Bool,
      (x1.val = 0 ∧ y1.val = 0 ∧ pos1 = pos0) ∨
      inU5 ((td5Pts 0 0 pos0).filter (fun p => (td5Pts x1 y1 pos1).contains p)) = true) ∧
    -- (2) Any two distinct 5-cliques among the 10 intersect in U(2)
    (∀ y0 y1 : Fin 5, ∀ pos0 pos1 : Bool,
      (y0 = y1 ∧ pos0 = pos1) ∨
      inU5 ((w5Pts5 y0 pos0).filter (fun p => (w5Pts5 y1 pos1).contains p)) = true) ∧
    -- (3) Every 3-face of every 5-clique is the exact 4-tip set of a UNIQUE twisted diamond
    (∀ y0 : Fin 5, ∀ pos : Bool, ∀ t : Fin 5,
      let face := (w5Pts5 y0 pos).filter (fun p => p.1 != t)
      let matches_d :=
        ((List.finRange 5).flatMap (fun dx =>
          (List.finRange 5).flatMap (fun dy =>
            [true, false].filter (fun b =>
              face.all (fun p => (td5Tips dx dy b).contains p) &&
              (td5Tips dx dy b).all (fun p => face.contains p)))))
      matches_d.length = 1) := by
  decide

/-! ### Part 2: Complete Classification & Gluing for (n, k) = (10, 6) -/

/-- The 40 scaled `(1, 2)`-winding 5-cliques on `T_{10, 10}` (`x0 ∈ {0, 1}`, `0 ≤ y0 < 10`, `eps ∈ {1, -1}`). -/
def Winding5_10 (x0 y0 eps : Int) (p : Int × Int) : Prop :=
  (p.1 - x0) % 2 = 0 ∧ (p.2 - (y0 + eps * 2 * (p.1 - x0))) % 10 = 0

/-- Pure kernel check (100 points): any point at distance ≤ 6 from `{(0,0),(4,2),(8,4),(2,6),(6,8)}` lies in it. -/
private theorem n10_winding5_max_neg :
    ∀ x y : Fin 10,
      dist 10 (x.val, y.val) (0, 0) ≤ 6 →
      dist 10 (x.val, y.val) (4, 2) ≤ 6 →
      dist 10 (x.val, y.val) (8, 4) ≤ 6 →
      dist 10 (x.val, y.val) (2, 6) ≤ 6 →
      dist 10 (x.val, y.val) (6, 8) ≤ 6 →
      (x.val % 2 = 0 ∧ ((y.val : Int) + 2 * x.val) % 10 = 0) := by
  decide

/-- Pure kernel check (100 points): mirror orientation `{(0,0),(6,2),(2,4),(8,6),(4,8)}`. -/
private theorem n10_winding5_max_pos :
    ∀ x y : Fin 10,
      dist 10 (x.val, y.val) (0, 0) ≤ 6 →
      dist 10 (x.val, y.val) (6, 2) ≤ 6 →
      dist 10 (x.val, y.val) (2, 4) ≤ 6 →
      dist 10 (x.val, y.val) (8, 6) ≤ 6 →
      dist 10 (x.val, y.val) (4, 8) ≤ 6 →
      (x.val % 2 = 0 ∧ ((y.val : Int) - 2 * x.val) % 10 = 0) := by
  decide

/--
  Helper: in `T_{10, 10}` (`m = 5, k = 6`), if a clique `S` contains a winding 3-clique
  `(x1, 0), (x2, 2), (x3, 4)` with gaps `(4, 4, 2)` AND both boundary points `wA` (`y ≡ 8`)
  and `wB` (`y ≡ 6`), then `S` is contained in one of the 40 scaled `(1, 2)`-winding 5-cliques!
-/
private theorem n10_both_boundaries_is_winding5 {x1 x2 x3 : Int}
    (hg12 : dcn 10 x1 x2 = 4) (hg23 : dcn 10 x2 x3 = 4) (hg31 : dcn 10 x3 x1 = 2)
    (S : Int × Int → Prop) (hcl : isClique 10 6 S)
    (hu1 : S (x1, 0)) (hu2 : S (x2, 2)) (hu3 : S (x3, 4))
    (wA wB : Int × Int) (hwA : S wA) (hwB : S wB)
    (huA : wA.2 % 10 = 8) (hAx1 : dcn 10 wA.1 x1 = 4) (hAx2 : dcn 10 wA.1 x2 = 2) (hAx3 : dcn 10 wA.1 x3 = 2)
    (huB : wB.2 % 10 = 6) (hBx1 : dcn 10 wB.1 x1 = 2) (hBx2 : dcn 10 wB.1 x2 = 2) (hBx3 : dcn 10 wB.1 x3 = 4) :
    ∃ x0 y0 eps : Int, (x0 = 0 ∨ x0 = 1) ∧ 0 ≤ y0 ∧ y0 < 10 ∧ (eps = 1 ∨ eps = -1) ∧
      ∀ p, S p → Winding5_10 x0 y0 eps p := by
  have h10 : (10 : Int) > 0 := by omega
  have hnorm := normalize_three_x (n := 10) (x1 := x1) (x2 := x2) (x3 := x3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  -- Helper identifying coordinates (tA % 10 = 6, tB % 10 = 2) on normalized (0, 4, 8)
  have hlocate : ∀ t : Int, (dcn 10 t 0 = 4 ∧ dcn 10 t 4 = 2 ∧ dcn 10 t 8 = 2) → t % 10 = 6 := by
    intro t ⟨h0, h4, h8⟩
    rw [← dcn_mod_left] at h0 h4 h8
    have ⟨ht0, ht1⟩ := emod_bounds h10 t
    let f : Fin 10 := ⟨(t % 10).toNat, by omega⟩
    have hf : (f.val : Int) = t % 10 := by simp [f]; omega
    rw [← hf] at h0 h4 h8 ⊢
    have hdec : ∀ z : Fin 10, dcn 10 z.val 0 = 4 → dcn 10 z.val 4 = 2 → dcn 10 z.val 8 = 2 →
        (z.val : Int) = 6 := by decide
    exact hdec f h0 h4 h8
  have hlocateB : ∀ t : Int, (dcn 10 t 0 = 2 ∧ dcn 10 t 4 = 2 ∧ dcn 10 t 8 = 4) → t % 10 = 2 := by
    intro t ⟨h0, h4, h8⟩
    rw [← dcn_mod_left] at h0 h4 h8
    have ⟨ht0, ht1⟩ := emod_bounds h10 t
    let f : Fin 10 := ⟨(t % 10).toNat, by omega⟩
    have hf : (f.val : Int) = t % 10 := by simp [f]; omega
    rw [← hf] at h0 h4 h8 ⊢
    have hdec : ∀ z : Fin 10, dcn 10 z.val 0 = 2 → dcn 10 z.val 4 = 2 → dcn 10 z.val 8 = 4 →
        (z.val : Int) = 2 := by decide
    exact hdec f h0 h4 h8
  rcases hnorm with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [hg12] at h2; rw [hg12, hg23] at h3
    have h3' : (x3 - x1) % 10 = 8 := by omega
    have hwA_x : (wA.1 - x1) % 10 = 6 := hlocate (wA.1 - x1) ⟨
      by
        have hz : (0 : Int) = x1 - x1 := by omega
        rw [hz, dcn_sub_right]; exact hAx1,
      by rw [← h2, dcn_mod_right h10, dcn_sub_right]; exact hAx2,
      by rw [← h3', dcn_mod_right h10, dcn_sub_right]; exact hAx3⟩
    have hwB_x : (wB.1 - x1) % 10 = 2 := hlocateB (wB.1 - x1) ⟨
      by
        have hz : (0 : Int) = x1 - x1 := by omega
        rw [hz, dcn_sub_right]; exact hBx1,
      by rw [← h2, dcn_mod_right h10, dcn_sub_right]; exact hBx2,
      by rw [← h3', dcn_mod_right h10, dcn_sub_right]; exact hBx3⟩
    -- Every p ∈ S satisfies (p.1 - x1) % 2 = 0 and (p.2 + 2 * (p.1 - x1)) % 10 = 0!
    have hp_all : ∀ p, S p → (p.1 - x1) % 2 = 0 ∧ (p.2 + 2 * (p.1 - x1)) % 10 = 0 := by
      intro p hp
      have h1 := hcl p (x1, 0) hp hu1
      have h2' := hcl p (x2, 2) hp hu2
      have h3'' := hcl p (x3, 4) hp hu3
      have h4 := hcl p wB hp hwB
      have h5 := hcl p wA hp hwA
      simp only [dist] at h1 h2' h3'' h4 h5
      have hx_sh : ∀ qx : Int, dcn 10 p.1 qx = dcn 10 ((p.1 - x1) % 10) ((qx - x1) % 10) := by
        intro qx; rw [dcn_mod_left, dcn_mod_right h10, dcn_sub_right]
      have ⟨hpx0, hpx1⟩ := emod_bounds h10 (p.1 - x1)
      have ⟨hpy0, hpy1⟩ := emod_bounds h10 p.2
      let fx : Fin 10 := ⟨((p.1 - x1) % 10).toNat, by omega⟩
      let fy : Fin 10 := ⟨(p.2 % 10).toNat, by omega⟩
      have hfx : (fx.val : Int) = (p.1 - x1) % 10 := by simp [fx]; omega
      have hfy : (fy.val : Int) = p.2 % 10 := by simp [fy]; omega
      have hres := n10_winding5_max_neg fx fy
        (by simp only [dist, hfx, hfy]; rw [hx_sh x1] at h1; rw [← dcn_mod_left (a := p.2)] at h1; simpa using h1)
        (by simp only [dist, hfx, hfy]; rw [hx_sh x2, h2] at h2'; rw [← dcn_mod_left (a := p.2)] at h2'; exact h2')
        (by simp only [dist, hfx, hfy]; rw [hx_sh x3, h3'] at h3''; rw [← dcn_mod_left (a := p.2)] at h3''; exact h3'')
        (by simp only [dist, hfx, hfy]; rw [hx_sh wB.1, hwB_x] at h4; rw [← dcn_mod_left (a := p.2), ← dcn_mod_right h10 (b := wB.2), huB] at h4; exact h4)
        (by simp only [dist, hfx, hfy]; rw [hx_sh wA.1, hwA_x] at h5; rw [← dcn_mod_left (a := p.2), ← dcn_mod_right h10 (b := wA.2), huA] at h5; exact h5)
      constructor
      · have hmod2 : (p.1 - x1) % 2 = ((p.1 - x1) % 10) % 2 := by omega
        rw [hmod2, ← hfx]; omega
      · have hmod10 : (p.2 + 2 * (p.1 - x1)) % 10 = (p.2 % 10 + 2 * ((p.1 - x1) % 10)) % 10 := by
          have hmul : (2 * (p.1 - x1)) % 10 = (2 * ((p.1 - x1) % 10)) % 10 := by
            rw [Int.mul_emod 2 (p.1 - x1), Int.mul_emod 2 ((p.1 - x1) % 10), Int.emod_emod]
          calc (p.2 + 2 * (p.1 - x1)) % 10
              = (p.2 % 10 + (2 * (p.1 - x1)) % 10) % 10 := Int.add_emod _ _ _
            _ = (p.2 % 10 + (2 * ((p.1 - x1) % 10)) % 10) % 10 := by rw [hmul]
            _ = ((p.2 % 10) % 10 + (2 * ((p.1 - x1) % 10)) % 10) % 10 := by rw [Int.emod_emod]
            _ = (p.2 % 10 + 2 * ((p.1 - x1) % 10)) % 10 := (Int.add_emod _ _ _).symm
        rw [hmod10, ← hfx, ← hfy]; exact hres.2
    let x0 := x1 % 2
    let y0 := (2 * (x1 - x0)) % 10
    have ⟨hx0_0, hx0_2⟩ := emod_bounds (by omega : (2 : Int) > 0) x1
    have ⟨hy0_0, hy0_10⟩ := emod_bounds h10 (2 * (x1 - x0))
    refine ⟨x0, y0, -1, (by omega), hy0_0, hy0_10, Or.inr rfl, ?_⟩
    intro p hp; unfold Winding5_10
    have ⟨heven, hlin⟩ := hp_all p hp
    constructor
    · omega
    · have hsp : p.2 - (y0 + -1 * 2 * (p.1 - x0)) =
          (p.2 + 2 * (p.1 - x1)) + (2 * (x1 - x0) - (2 * (x1 - x0)) % 10) := by omega
      rw [hsp, Int.add_emod, hlin, Int.zero_add, Int.emod_emod]
      exact sub_emod_self_mod 10 _
  · -- Reversed x-orientation: `(x1 - x2) % 10 = 4, (x1 - x3) % 10 = 8`
    rw [hg12] at h2; rw [hg12, hg23] at h3
    have h3' : (x1 - x3) % 10 = 8 := by omega
    have hflip : ∀ u v : Int, dcn 10 (x1 - u) (x1 - v) = dcn 10 u v := by
      intro u v
      have ha : x1 - u = -u + x1 := by omega
      have hb : x1 - v = -v + x1 := by omega
      rw [ha, hb, dcn_add_right, dcn_neg h10]
    have hwA_x : (x1 - wA.1) % 10 = 6 := hlocate (x1 - wA.1) ⟨
      by
        have hz : (0 : Int) = x1 - x1 := by omega
        rw [hz, hflip]; exact hAx1,
      by rw [← h2, dcn_mod_right h10, hflip]; exact hAx2,
      by rw [← h3', dcn_mod_right h10, hflip]; exact hAx3⟩
    have hwB_x : (x1 - wB.1) % 10 = 2 := hlocateB (x1 - wB.1) ⟨
      by
        have hz : (0 : Int) = x1 - x1 := by omega
        rw [hz, hflip]; exact hBx1,
      by rw [← h2, dcn_mod_right h10, hflip]; exact hBx2,
      by rw [← h3', dcn_mod_right h10, hflip]; exact hBx3⟩
    -- Notice (p.1 - x1) % 10 = (-(x1 - p.1)) % 10, so (x2-x1)%10=6, (x3-x1)%10=2, (wB-x1)%10=8, (wA-x1)%10=4
    have hneg_mod : ∀ a c : Int, (x1 - a) % 10 = c → (a - x1) % 10 = (-c) % 10 := by
      intro a c hac
      have hsp : a - x1 = -(x1 - a) := by omega
      rw [hsp, ← hac]
      have h1 := emod_neg_cases h10 (x1 - a)
      have h2' := emod_neg_cases h10 ((x1 - a) % 10)
      rw [Int.emod_emod] at h2'
      omega
    have h2p : (x2 - x1) % 10 = 6 := by rw [hneg_mod x2 4 h2]; decide
    have h3p : (x3 - x1) % 10 = 2 := by rw [hneg_mod x3 8 h3']; decide
    have hBp : (wB.1 - x1) % 10 = 8 := by rw [hneg_mod wB.1 2 hwB_x]; decide
    have hAp : (wA.1 - x1) % 10 = 4 := by rw [hneg_mod wA.1 6 hwA_x]; decide
    have hp_all : ∀ p, S p → (p.1 - x1) % 2 = 0 ∧ (p.2 - 2 * (p.1 - x1)) % 10 = 0 := by
      intro p hp
      have h1 := hcl p (x1, 0) hp hu1
      have h2' := hcl p (x2, 2) hp hu2
      have h3'' := hcl p (x3, 4) hp hu3
      have h4 := hcl p wB hp hwB
      have h5 := hcl p wA hp hwA
      simp only [dist] at h1 h2' h3'' h4 h5
      have hx_sh : ∀ qx : Int, dcn 10 p.1 qx = dcn 10 ((p.1 - x1) % 10) ((qx - x1) % 10) := by
        intro qx; rw [dcn_mod_left, dcn_mod_right h10, dcn_sub_right]
      have ⟨hpx0, hpx1⟩ := emod_bounds h10 (p.1 - x1)
      have ⟨hpy0, hpy1⟩ := emod_bounds h10 p.2
      let fx : Fin 10 := ⟨((p.1 - x1) % 10).toNat, by omega⟩
      let fy : Fin 10 := ⟨(p.2 % 10).toNat, by omega⟩
      have hfx : (fx.val : Int) = (p.1 - x1) % 10 := by simp [fx]; omega
      have hfy : (fy.val : Int) = p.2 % 10 := by simp [fy]; omega
      have hres := n10_winding5_max_pos fx fy
        (by simp only [dist, hfx, hfy]; rw [hx_sh x1] at h1; rw [← dcn_mod_left (a := p.2)] at h1; simpa using h1)
        (by simp only [dist, hfx, hfy]; rw [hx_sh x2, h2p] at h2'; rw [← dcn_mod_left (a := p.2)] at h2'; exact h2')
        (by simp only [dist, hfx, hfy]; rw [hx_sh x3, h3p] at h3''; rw [← dcn_mod_left (a := p.2)] at h3''; exact h3'')
        (by simp only [dist, hfx, hfy]; rw [hx_sh wB.1, hBp] at h4; rw [← dcn_mod_left (a := p.2), ← dcn_mod_right h10 (b := wB.2), huB] at h4; exact h4)
        (by simp only [dist, hfx, hfy]; rw [hx_sh wA.1, hAp] at h5; rw [← dcn_mod_left (a := p.2), ← dcn_mod_right h10 (b := wA.2), huA] at h5; exact h5)
      constructor
      · have hmod2 : (p.1 - x1) % 2 = ((p.1 - x1) % 10) % 2 := by omega
        rw [hmod2, ← hfx]; omega
      · have hmod10 : (p.2 - 2 * (p.1 - x1)) % 10 = (p.2 % 10 - 2 * ((p.1 - x1) % 10)) % 10 := by
          have hmul : (2 * (p.1 - x1)) % 10 = (2 * ((p.1 - x1) % 10)) % 10 := by
            rw [Int.mul_emod 2 (p.1 - x1), Int.mul_emod 2 ((p.1 - x1) % 10), Int.emod_emod]
          calc (p.2 - 2 * (p.1 - x1)) % 10
              = (p.2 % 10 - (2 * (p.1 - x1)) % 10) % 10 := Int.sub_emod _ _ _
            _ = (p.2 % 10 - (2 * ((p.1 - x1) % 10)) % 10) % 10 := by rw [hmul]
            _ = ((p.2 % 10) % 10 - (2 * ((p.1 - x1) % 10)) % 10) % 10 := by rw [Int.emod_emod]
            _ = (p.2 % 10 - 2 * ((p.1 - x1) % 10)) % 10 := (Int.sub_emod _ _ _).symm
        rw [hmod10, ← hfx, ← hfy]; exact hres.2
    let x0 := x1 % 2
    let y0 := (-(2 * (x1 - x0))) % 10
    have ⟨hx0_0, hx0_2⟩ := emod_bounds (by omega : (2 : Int) > 0) x1
    have ⟨hy0_0, hy0_10⟩ := emod_bounds h10 (-(2 * (x1 - x0)))
    refine ⟨x0, y0, 1, (by omega), hy0_0, hy0_10, Or.inl rfl, ?_⟩
    intro p hp; unfold Winding5_10
    have ⟨heven, hlin⟩ := hp_all p hp
    constructor
    · omega
    · have hsp : p.2 - (y0 + 1 * 2 * (p.1 - x0)) =
          (p.2 - 2 * (p.1 - x1)) + (-(2 * (x1 - x0)) - (-(2 * (x1 - x0))) % 10) := by omega
      rw [hsp, Int.add_emod, hlin, Int.zero_add, Int.emod_emod]
      exact sub_emod_self_mod 10 _

/--
  Normalized `m = 5` dichotomy (exact analogue of Lemma 5.1 at `m = 5`):
  For any clique `S` in `VR(T_{10, 10}; 6)` containing the winding 3-clique `(x1, 0), (x2, a), (x3, s)`,
  EITHER `spanLe 10 6 (projY S)`, OR `S` is contained in one of the 40 scaled `(1, 2)`-winding 5-cliques!
-/
theorem n10_winding3_ordered_dichotomy {x1 x2 x3 a s : Int}
    (ha0 : 0 ≤ a) (has : a ≤ s)
    (hg12_lo : 1 ≤ dcn 10 x1 x2) (hg12_hi : dcn 10 x1 x2 ≤ 4)
    (hg23_lo : 1 ≤ dcn 10 x2 x3) (hg23_hi : dcn 10 x2 x3 ≤ 4)
    (hg31_lo : 1 ≤ dcn 10 x3 x1) (hg31_hi : dcn 10 x3 x1 ≤ 4)
    (hgsum : dcn 10 x1 x2 + dcn 10 x2 x3 + dcn 10 x3 x1 = 10)
    (hc12 : dcn 10 x1 x2 + a ≤ 6)
    (hc23 : dcn 10 x2 x3 + (s - a) ≤ 6)
    (hc31 : dcn 10 x3 x1 + s ≤ 6)
    (S : Int × Int → Prop) (hcl : isClique 10 6 S)
    (hu1 : S (x1, 0)) (hu2 : S (x2, a)) (hu3 : S (x3, s)) :
    spanLe 10 6 (projY S) ∨
    (∃ x0 y0 eps : Int, (x0 = 0 ∨ x0 = 1) ∧ 0 ≤ y0 ∧ y0 < 10 ∧ (eps = 1 ∨ eps = -1) ∧
      ∀ p, S p → Winding5_10 x0 y0 eps p) := by
  have h10 : (10 : Int) > 0 := by omega
  have hstep1 : ∀ w, S w →
      (w.2 % 10 ≤ 5 ∨ 5 + s ≤ w.2 % 10) ∨
      (w.2 % 10 = 5 + s - 1 ∧ 2 * s - a = 6 ∧
        dcn 10 x1 x2 = 4 ∧ dcn 10 x2 x3 = s ∧ dcn 10 x3 x1 = s - a ∧
        dcn 10 w.1 x1 = s ∧ dcn 10 w.1 x2 = s - a ∧ dcn 10 w.1 x3 = a) ∨
      (w.2 % 10 = 6 ∧ s + a = 6 ∧
        dcn 10 x2 x3 = 4 ∧ dcn 10 x1 x2 = s ∧ dcn 10 x3 x1 = a ∧
        dcn 10 w.1 x1 = s - a ∧ dcn 10 w.1 x2 = a ∧ dcn 10 w.1 x3 = s) := fun w hw =>
    even_step1_boundary (n := 10) (m := 5) (by omega) rfl ha0 has
      hg12_lo hg12_hi hg23_lo hg23_hi hg31_lo hg31_hi hgsum hc12 hc23 hc31
      w (hcl w (x1, 0) hw hu1) (hcl w (x2, a) hw hu2) (hcl w (x3, s) hw hu3)
  by_cases hCaseA : ∃ wA, S wA ∧ wA.2 % 10 = 5 + s - 1 ∧ 2 * s - a = 6 ∧
      dcn 10 x1 x2 = 4 ∧ dcn 10 x2 x3 = s ∧ dcn 10 x3 x1 = s - a ∧
      dcn 10 wA.1 x1 = s ∧ dcn 10 wA.1 x2 = s - a ∧ dcn 10 wA.1 x3 = a
  · by_cases hCaseB : ∃ wB, S wB ∧ wB.2 % 10 = 6 ∧ s + a = 6 ∧
        dcn 10 x2 x3 = 4 ∧ dcn 10 x1 x2 = s ∧ dcn 10 x3 x1 = a ∧
        dcn 10 wB.1 x1 = s - a ∧ dcn 10 wB.1 x2 = a ∧ dcn 10 wB.1 x3 = s
    · -- BOTH Case A and Case B hold ⇒ a = 2, s = 4, exact scaled (1, 2)-winding 5-clique!
      right
      rcases hCaseA with ⟨wA, hwA, huA, h2sa, hg12eq, hg23eq, hg31eq, hAx1, hAx2, hAx3⟩
      rcases hCaseB with ⟨wB, hwB, huB, hsam, _, _, _, hBx1, hBx2, hBx3⟩
      have ha2 : a = 2 := by omega
      have hs4 : s = 4 := by omega
      subst ha2; subst hs4
      exact n10_both_boundaries_is_winding5 hg12eq hg23eq hg31eq S hcl hu1 hu2 hu3 wA wB hwA hwB
        (by omega) hAx1 hAx2 hAx3 huB hBx1 hBx2 hBx3
    · -- Only Case A holds ⇒ `spanLe 10 6 (projY S)` via `even_caseA_contra`!
      left
      rcases hCaseA with ⟨wA, hwA, huA, h2sa, hg12eq, hg23eq, hg31eq, _, hwx2, hwx3⟩
      refine ⟨5 + s - 1, ?_⟩
      intro y ⟨x, hxy⟩; unfold inArc
      have ⟨hy0, hy1⟩ := emod_bounds h10 y
      have hsub := emod_sub_cases h10 y (5 + s - 1)
      have hm_mod : (5 + s - 1) % 10 = 5 + s - 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm_mod] at hsub
      have ⟨_, _⟩ := emod_bounds h10 (y - (5 + s - 1))
      have hs1 := hstep1 (x, y) hxy; simp only at hs1
      by_cases hbad : s + 1 ≤ y % 10 ∧ y % 10 ≤ 5
      · exfalso
        exact even_caseA_contra (n := 10) (m := 5) (by omega) rfl ha0 has h2sa
          hg12eq hg23eq hg31eq (by omega) huA hwx2 hwx3 hbad.1 hbad.2
          (hcl (x, y) (x1, 0) hxy hu1) (hcl (x, y) (x2, a) hxy hu2) (hcl (x, y) wA hxy hwA)
      · rcases hs1 with hok | hA' | hB'
        · omega
        · omega
        · exfalso; exact hCaseB ⟨(x, y), hxy, hB'⟩
  · by_cases hCaseB : ∃ wB, S wB ∧ wB.2 % 10 = 6 ∧ s + a = 6 ∧
        dcn 10 x2 x3 = 4 ∧ dcn 10 x1 x2 = s ∧ dcn 10 x3 x1 = a ∧
        dcn 10 wB.1 x1 = s - a ∧ dcn 10 wB.1 x2 = a ∧ dcn 10 wB.1 x3 = s
    · -- Only Case B holds ⇒ `spanLe 10 6 (projY S)` via `even_caseB_contra`!
      left
      rcases hCaseB with ⟨wB, hwB, huB, hsam, hg23eq, hg12eq, hg31eq, hwx1, hwx2, _⟩
      refine ⟨0, ?_⟩
      intro y ⟨x, hxy⟩; unfold inArc; rw [Int.sub_zero]
      have ⟨hy0, hy1⟩ := emod_bounds h10 y
      have hs1 := hstep1 (x, y) hxy; simp only at hs1
      by_cases hbad : 5 + s ≤ y % 10
      · exfalso
        exact even_caseB_contra (n := 10) (m := 5) (by omega) rfl (by omega) has hsam
          hg23eq hg12eq hg31eq huB hwx1 hwx2 hbad
          (hcl (x, y) (x2, a) hxy hu2) (hcl (x, y) (x3, s) hxy hu3) (hcl (x, y) wB hxy hwB)
      · rcases hs1 with hok | hA' | hB'
        · omega
        · exfalso; exact hCaseA ⟨(x, y), hxy, hA'⟩
        · omega
    · -- Neither Case A nor Case B holds ⇒ Step 2 (`even_step2_pair_bound`) gives `spanLe 10 6 (projY S)`!
      left
      have hnowrap : ∀ w, S w → w.2 % 10 ≤ 5 ∨ 5 + s ≤ w.2 % 10 := by
        intro w hw
        rcases hstep1 w hw with hok | hA' | hB'
        · exact hok
        · exfalso; exact hCaseA ⟨w, hw, hA'⟩
        · exfalso; exact hCaseB ⟨w, hw, hB'⟩
      have hrep_val : ∀ y : Int, (y % 10 ≤ 5 ∨ 5 + s ≤ y % 10) →
          let r := if y % 10 ≤ 5 then y % 10 else y % 10 - 10;
          -(5 - s) ≤ r ∧ r ≤ 5 ∧ r % 10 = y % 10 := by
        intro y hy
        have ⟨h0, h1⟩ := emod_bounds h10 y; dsimp only
        by_cases hle : y % 10 ≤ 5
        · simp only [hle, ↓reduceIte]; exact ⟨by omega, trivial, Int.emod_emod y 10⟩
        · simp only [hle, ↓reduceIte]; refine ⟨by omega, by omega, ?_⟩
          rw [Int.sub_emod_right, Int.emod_emod]
      have hpair : ∀ w1 w2, S w1 → S w2 →
          (if w2.2 % 10 ≤ 5 then w2.2 % 10 else w2.2 % 10 - 10) -
          (if w1.2 % 10 ≤ 5 then w1.2 % 10 else w1.2 % 10 - 10) ≤ 6 := by
        intro w1 w2 hw1 hw2
        have ⟨hr1_lo, hr1_hi, hr1_mod⟩ := hrep_val w1.2 (hnowrap w1 hw1)
        have ⟨hr2_lo, hr2_hi, hr2_mod⟩ := hrep_val w2.2 (hnowrap w2 hw2)
        let r1 := if w1.2 % 10 ≤ 5 then w1.2 % 10 else w1.2 % 10 - 10
        let r2 := if w2.2 % 10 ≤ 5 then w2.2 % 10 else w2.2 % 10 - 10
        change r2 - r1 ≤ 6
        by_cases htriv : r1 > 0 ∨ r2 < s
        · omega
        · let b := -r1; let c := r2 - s
          have h11 := hcl w1 (x1, 0) hw1 hu1; have h12 := hcl w1 (x2, a) hw1 hu2
          have h13 := hcl w1 (x3, s) hw1 hu3; have h21 := hcl w2 (x1, 0) hw2 hu1
          have h22 := hcl w2 (x2, a) hw2 hu2; have h23 := hcl w2 (x3, s) hw2 hu3
          have h12w := hcl w1 w2 hw1 hw2
          simp only [dist] at h11 h12 h13 h21 h22 h23 h12w
          rw [← dcn_mod_left (a := w1.2), ← hr1_mod, dcn_mod_left] at h11 h12 h13 h12w
          rw [← dcn_mod_left (a := w2.2), ← hr2_mod, dcn_mod_left] at h21 h22 h23
          rw [← dcn_mod_right h10 (b := w2.2), ← hr2_mod, dcn_mod_right h10] at h12w
          have hy11 : dcn 10 r1 0 = b := by rw [dcn_symm h10]; have := dcn_small h10 0 r1 (by omega) (by omega); omega
          have hy12 : dcn 10 r1 a = a + b := by rw [dcn_symm h10]; have := dcn_small h10 a r1 (by omega) (by omega); omega
          have hy13 : dcn 10 r1 s = s + b := by rw [dcn_symm h10]; have := dcn_small h10 s r1 (by omega) (by omega); omega
          have hy21 : dcn 10 r2 0 = s + c := by have := dcn_small h10 r2 0 (by omega) (by omega); omega
          have hy22 : dcn 10 r2 a = s - a + c := by have := dcn_small h10 r2 a (by omega) (by omega); omega
          have hy23 : dcn 10 r2 s = c := by have := dcn_small h10 r2 s (by omega) (by omega); omega
          have hbound := even_step2_pair_bound (n := 10) (m := 5) (b := b) (c := c)
            (wx1 := w1.1) (wx2 := w2.1) (by omega) rfl ha0 has (by omega) (by omega) (by omega) (by omega)
            hg12_lo hg12_hi hg23_lo hg23_hi hg31_lo hg31_hi hgsum hc12 hc23 hc31
            (by rw [← hy11]; exact h11) (by rw [← hy12]; exact h12) (by rw [← hy13]; exact h13)
            (by rw [← hy21]; exact h21) (by rw [← hy22]; exact h22) (by rw [← hy23]; exact h23)
            (by
              simp only [dist]
              have hr1eq : -b = r1 := by omega
              have hr2eq : s + c = r2 := by omega
              rw [hr1eq, hr2eq]; exact h12w)
          omega
      have hex_r : ∃ r, -(5 - s) ≤ r ∧ r ≤ 5 ∧
          ∃ w, S w ∧ (if w.2 % 10 ≤ 5 then w.2 % 10 else w.2 % 10 - 10) = r := by
        have ⟨hlo, hhi, _⟩ := hrep_val 0 (hnowrap (x1, 0) hu1)
        exact ⟨_, hlo, hhi, (x1, 0), hu1, rfl⟩
      rcases exists_min_in_range hex_r with ⟨rmin, hrm_lo, hrm_hi, ⟨wmin, hwmin, hrmin_eq⟩, hmin⟩
      refine ⟨rmin, ?_⟩
      intro y ⟨x, hw⟩; unfold inArc
      have ⟨hr_lo, hr_hi, hr_mod⟩ := hrep_val y (hnowrap (x, y) hw)
      let r := if y % 10 ≤ 5 then y % 10 else y % 10 - 10
      have hr_ge : rmin ≤ r := by
        by_cases hlt : r < rmin
        · exfalso; exact hmin r hr_lo hlt ⟨(x, y), hw, rfl⟩
        · omega
      have hr_le : r - rmin ≤ 6 := by
        have hp := hpair wmin (x, y) hwmin hw; simp only at hp; omega
      have hmod_eq : (y - rmin) % 10 = (r - rmin) % 10 := by
        rw [Int.sub_emod, ← hr_mod, ← Int.sub_emod]
      rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]; omega

/--
  Full unnormalized `m = 5` dichotomy:
  Every deep outside clique `S ∈ VR(T_{10, 10}; 6) \ U_even(5)` satisfies EITHER:
  1. `spanLe 10 6 (projX S) ∧ spanLe 10 6 (projY S)` (exact span 6 in both directions, hence
     contained in one of the 100 balls `B(p, 3)` or 200 double-twisted diamonds `D^{(2)}_{p, ±1}`
     by `even_four_tips_equation`, `l1_ball_subset_of_tips`, and `double_twisted_diamond_subset_of_tips`), OR
  2. `S` is contained in one of the 40 scaled `(1, 2)`-winding 5-cliques `Winding5_10 x0 y0 eps`!
-/
theorem n10_complete_outside_dichotomy (S : Int × Int → Prop)
    (hcl : isClique 10 6 S)
    (hx_gt : ¬ spanLe 10 5 (projX S))
    (hy_gt : ¬ spanLe 10 5 (projY S)) :
    (spanLe 10 6 (projX S) ∧ spanLe 10 6 (projY S)) ∨
    (∃ x0 y0 eps : Int, (x0 = 0 ∨ x0 = 1) ∧ 0 ≤ y0 ∧ y0 < 10 ∧ (eps = 1 ∨ eps = -1) ∧
      ∀ p, S p → Winding5_10 x0 y0 eps p) := by
  have h10 : (10 : Int) > 0 := by omega
  -- Helper: from a winding 3-clique in `S`, obtain either `spanLe 10 6 (projY S)` or `Winding5_10`
  have hw3 : ∀ u1 u2 u3 : Int × Int, S u1 → S u2 → S u3 →
      1 ≤ dcn 10 u1.1 u2.1 → dcn 10 u1.1 u2.1 ≤ 4 →
      1 ≤ dcn 10 u2.1 u3.1 → dcn 10 u2.1 u3.1 ≤ 4 →
      1 ≤ dcn 10 u3.1 u1.1 → dcn 10 u3.1 u1.1 ≤ 4 →
      dcn 10 u1.1 u2.1 + dcn 10 u2.1 u3.1 + dcn 10 u3.1 u1.1 = 10 →
      spanLe 10 6 (projY S) ∨
      (∃ x0 y0 eps : Int, (x0 = 0 ∨ x0 = 1) ∧ 0 ≤ y0 ∧ y0 < 10 ∧ (eps = 1 ∨ eps = -1) ∧
        ∀ p, S p → Winding5_10 x0 y0 eps p) := by
    intro u1 u2 u3 hu1 hu2 hu3 h12l h12h h23l h23h h31l h31h hgs
    have hc12 := hcl u1 u2 hu1 hu2; have hc23 := hcl u2 u3 hu2 hu3; have hc31 := hcl u3 u1 hu3 hu1
    have hysum : dcn 10 u1.2 u2.2 + dcn 10 u2.2 u3.2 + dcn 10 u3.2 u1.2 ≤ 8 := by
      simp only [dist] at hc12 hc23 hc31; omega
    have hperm : ∀ v1 v2 v3 : Int × Int, S v1 → S v2 → S v3 →
        1 ≤ dcn 10 v1.1 v2.1 → dcn 10 v1.1 v2.1 ≤ 4 →
        1 ≤ dcn 10 v2.1 v3.1 → dcn 10 v2.1 v3.1 ≤ 4 →
        1 ≤ dcn 10 v3.1 v1.1 → dcn 10 v3.1 v1.1 ≤ 4 →
        dcn 10 v1.1 v2.1 + dcn 10 v2.1 v3.1 + dcn 10 v3.1 v1.1 = 10 →
        0 ≤ (v2.2 - v1.2) % 10 → (v2.2 - v1.2) % 10 ≤ (v3.2 - v1.2) % 10 →
        2 * ((v3.2 - v1.2) % 10) ≤ 8 →
        spanLe 10 6 (projY S) ∨
        (∃ x0 y0 eps : Int, (x0 = 0 ∨ x0 = 1) ∧ 0 ≤ y0 ∧ y0 < 10 ∧ (eps = 1 ∨ eps = -1) ∧
          ∀ p, S p → Winding5_10 x0 y0 eps p) := by
      intro v1 v2 v3 hv1 hv2 hv3 a12l a12h a23l a23h a31l a31h ags ha0 has hs2
      let a := (v2.2 - v1.2) % 10; let s := (v3.2 - v1.2) % 10
      have hd12 : dcn 10 v1.2 v2.2 = a := by rw [dcn_symm h10]; unfold dcn; omega
      have hd31 : dcn 10 v3.2 v1.2 = s := by unfold dcn; omega
      have hd23 : dcn 10 v2.2 v3.2 = s - a := by
        rw [dcn_symm h10]; unfold dcn
        have hsp : v3.2 - v2.2 = (v3.2 - v1.2) - (v2.2 - v1.2) := by omega
        have hsu := emod_sub_cases h10 (v3.2 - v1.2) (v2.2 - v1.2)
        rw [← hsp] at hsu; have ⟨_, _⟩ := emod_bounds h10 (v3.2 - v2.2); omega
      have hcv12 := hcl v1 v2 hv1 hv2; have hcv23 := hcl v2 v3 hv2 hv3; have hcv31 := hcl v3 v1 hv3 hv1
      let S' : Int × Int → Prop := fun p => ∃ y0, S (p.1, y0) ∧ (y0 - v1.2) % 10 = p.2 % 10
      have hcl' : isClique 10 6 S' := by
        intro p q ⟨yp, hSp, hyp⟩ ⟨yq, hSq, hyq⟩
        have hd := hcl (p.1, yp) (q.1, yq) hSp hSq; simp only [dist] at hd ⊢
        have hy : dcn 10 p.2 q.2 = dcn 10 yp yq := by
          rw [← dcn_mod_left, ← dcn_mod_right h10, ← hyp, ← hyq, dcn_mod_left, dcn_mod_right h10, dcn_sub_right]
        omega
      have hdich := n10_winding3_ordered_dichotomy ha0 has a12l a12h a23l a23h a31l a31h ags
        (by simp only [dist] at hcv12; omega) (by simp only [dist] at hcv23; omega) (by simp only [dist] at hcv31; omega)
        S' hcl' ⟨v1.2, hv1, by simp⟩ ⟨v2.2, hv2, by simp only [Int.emod_emod]⟩ ⟨v3.2, hv3, by simp only [Int.emod_emod]⟩
      rcases hdich with hsp | ⟨x0, y0, eps, hx0, hy0l, hy0h, heps, hmem⟩
      · left; apply spanLe_shift (c := v1.2); apply spanLe_subset _ hsp
        intro y ⟨x, hxy⟩; refine ⟨x, y + v1.2, hxy, ?_⟩
        simp only
        have hsub : y + v1.2 - v1.2 = y := by omega
        rw [hsub]
      · right
        let y0' := (y0 + v1.2) % 10
        have ⟨hy0'0, hy0'10⟩ := emod_bounds h10 (y0 + v1.2)
        refine ⟨x0, y0', eps, hx0, hy0'0, hy0'10, heps, ?_⟩
        intro ⟨px, py⟩ hSp
        have h1 := hmem (px, py - v1.2) ⟨py, hSp, rfl⟩
        unfold Winding5_10 at h1 ⊢; simp only at h1 ⊢
        refine ⟨h1.1, ?_⟩
        have hsp : py - ((y0 + v1.2) % 10 + eps * 2 * (px - x0)) =
            ((py - v1.2) - (y0 + eps * 2 * (px - x0))) + ((y0 + v1.2) - (y0 + v1.2) % 10) := by omega
        rw [hsp, Int.add_emod, h1.2, Int.zero_add, Int.emod_emod]
        exact sub_emod_self_mod 10 _
    have harc := three_pts_arc_of_sum_lt (n := 10) (by omega) u1.2 u2.2 u3.2 (by omega)
    dsimp only at harc
    rcases harc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
                     ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hperm u1 u2 u3 hu1 hu2 hu3 h12l h12h h23l h23h h31l h31h hgs h1 h2 (by omega)
    · exact hperm u2 u3 u1 hu2 hu3 hu1 h23l h23h h31l h31h h12l h12h (by omega) h1 h2 (by omega)
    · exact hperm u3 u1 u2 hu3 hu1 hu2 h31l h31h h12l h12h h23l h23h (by omega) h1 h2 (by omega)
    · exact hperm u1 u3 u2 hu1 hu3 hu2
        (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10])
        (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10])
        (by rw [dcn_symm h10 u1.1 u3.1, dcn_symm h10 u3.1 u2.1, dcn_symm h10 u2.1 u1.1]; omega) h1 h2 (by omega)
    · exact hperm u2 u1 u3 hu2 hu1 hu3
        (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10])
        (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10])
        (by rw [dcn_symm h10 u2.1 u1.1, dcn_symm h10 u1.1 u3.1, dcn_symm h10 u3.1 u2.1]; omega) h1 h2 (by omega)
    · exact hperm u3 u2 u1 hu3 hu2 hu1
        (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10])
        (by rwa [dcn_symm h10]) (by rwa [dcn_symm h10])
        (by rw [dcn_symm h10 u3.1 u2.1, dcn_symm h10 u2.1 u1.1, dcn_symm h10 u1.1 u3.1]; omega) h1 h2 (by omega)
  -- Check if S has an antipodal x-pair at distance 5
  by_cases hanti : ∃ p q, S p ∧ S q ∧ dcn 10 p.1 q.1 = 5
  · left
    rcases hanti with ⟨p, q, hp, hq, ha⟩
    have hres := even_antipodal_pair_lemma (n := 10) (m := 5) (by omega) rfl S hcl hx_gt hy_gt p q hp hq ha
    exact ⟨hres.2, hres.1⟩
  · -- Otherwise extract a winding 3-clique via `cyclic_three_witness`!
    have hne : ∃ u1, S u1 := by
      by_cases h : ∃ u1, S u1
      · exact h
      · exfalso; apply hx_gt; refine ⟨0, ?_⟩
        intro x ⟨y, hxy⟩; exfalso; exact h ⟨(x, y), hxy⟩
    rcases hne with ⟨u1, hu1⟩
    have hno_a : ∀ x, projX S x → ¬ (4 < (x - u1.1) % 10 ∧ (x - u1.1) % 10 < 10 - 4) := by
      intro x ⟨y, hxy⟩ ⟨h1, h2⟩
      apply hanti; refine ⟨u1, (x, y), hu1, hxy, ?_⟩
      simp only; rw [dcn_symm h10]; unfold dcn; omega
    have hwit := cyclic_three_witness (n := 10) (L := 5) (g := 4) (a1 := u1.1)
      (A := projX S) (by omega) (by omega) (by omega) (by omega) (by omega)
      hx_gt ⟨u1.2, hu1⟩ hno_a
    rcases hwit with ⟨x2, x3, ⟨y2, hu2⟩, ⟨y3, hu3⟩, h12l, h12h, h23l, h23h, h31l, h31h, hgs⟩
    rcases hw3 u1 (x2, y2) (x3, y3) hu1 hu2 hu3 h12l h12h h23l (by simp only; omega) h31l h31h hgs with hy6 | hw5
    · left
      exact ⟨even_long_arc_lemma (n := 10) (m := 5) (by omega) rfl S hcl hy6 hy_gt, hy6⟩
    · right; exact hw5

/-! #### Finite Kernel Verification of `(10, 6)` Gluing & Disjointness -/

/-- Decidable check that a list of points on `T_{10, 10}` lies in `U_even(5)` (`span_x ≤ 5 ∨ span_y ≤ 5`). -/
private def inU10 (pts : List (Nat × Nat)) : Bool :=
  (List.range 10).any (fun st => pts.all (fun p => (p.1 + 10 - st) % 10 ≤ 5)) ||
  (List.range 10).any (fun st => pts.all (fun p => (p.2 + 10 - st) % 10 ≤ 5))

/-- Base point sets on `T_{10, 10}` (in `Nat` mod 10) for `B(0, 3)` (0), `D^{(2)}_{0,+1}` (1), `D^{(2)}_{0,-1}` (2). -/
private def shape10Base (kind : Fin 3) : List (Nat × Nat) :=
  let all : List (Int × Int) := (List.range 7).flatMap (fun (i : Nat) =>
    (List.range 7).map (fun (j : Nat) => ((i : Int) - 3, (j : Int) - 3)))
  let filt := match kind.val with
    | 0 => all.filter (fun (x, y) => max x (-x) + max y (-y) ≤ 3)
    | 1 => all.filter (fun (x, y) =>
             (max x (-x) + max y (-y) ≤ 2) ||
             (x == -3 && y == -1) || (x == 3 && y == 1) || (x == 1 && y == -3) || (x == -1 && y == 3))
    | _ => all.filter (fun (x, y) =>
             (max x (-x) + max y (-y) ≤ 2) ||
             (x == 3 && y == -1) || (x == -3 && y == 1) || (x == -1 && y == -3) || (x == 1 && y == 3))
  filt.map (fun (x, y) => (((x + 10) % 10).toNat, ((y + 10) % 10).toNat))

private def shape10Pts (base : List (Nat × Nat)) (dx dy : Nat) : List (Nat × Nat) :=
  base.map (fun (x, y) => ((x + dx) % 10, (y + dy) % 10))

private def dtd10Tips (pos : Bool) (dx dy : Nat) : List (Nat × Nat) :=
  let base : List (Nat × Nat) :=
    if pos then [(7, 9), (3, 1), (1, 7), (9, 3)]
    else        [(3, 9), (7, 1), (9, 7), (1, 3)]
  base.map (fun (x, y) => ((x + dx) % 10, (y + dy) % 10))

private def w5Pts10 (x0 y0 : Nat) (pos : Bool) : List (Nat × Nat) :=
  (List.range 5).map (fun t =>
    ((x0 + 2 * t) % 10, if pos then (y0 + 4 * t) % 10 else (y0 + 6 * t) % 10))

/--
  Kernel-verified gluing & disjointness theorem for `(n, k) = (10, 6)` (ZERO `native_decide`):
  1. Exact cardinalities: `|B(0, 3)| = 25`, `|D^{(2)}_{0, +1}| = 17`, `|D^{(2)}_{0, -1}| = 17`, `|W5_10| = 5`.
  2. By translation symmetry, every pair of distinct maximal cliques among the 300 balls/diamonds
     intersects inside `U_even(5)`.
  3. By translation + reflection symmetry, every pair of distinct scaled `(1,2)`-winding 5-cliques
     among the 40 intersects inside `U_even(5)`.
  4. Every one of the 5 codimension-1 faces `F_t = C_5 \ {p_t}` of the representative 5-clique
     `W5_10 0 0 true` (hence by translation/reflection symmetry, of ALL 40 5-cliques) equals the
     exact 4-tip set of a UNIQUE double-twisted diamond among the 200 diamonds!
-/
theorem n10_gluing_and_disjointness :
    let b0 := shape10Base 0
    let b1 := shape10Base 1
    let b2 := shape10Base 2
    let bases := [b0, b1, b2]
    -- (1) Exact cardinalities
    b0.length = 25 ∧ b1.length = 17 ∧ b2.length = 17 ∧ (w5Pts10 0 0 true).length = 5 ∧
    -- (2) All 3 orbit representatives vs all 300 balls/diamonds intersect in U_even(5)
    ((List.range 3).all (fun k0 =>
      let s0 := bases.getD k0 []
      (List.range 3).all (fun k1 =>
        let s1base := bases.getD k1 []
        (List.range 10).all (fun dx =>
          (List.range 10).all (fun dy =>
            (k0 == k1 && dx == 0 && dy == 0) ||
            inU10 (s0.filter (fun p => (shape10Pts s1base dx dy).contains p))))))) = true ∧
    -- (3) Representative 5-clique vs all 40 5-cliques intersects in U_even(5)
    ((List.range 2).all (fun x1 =>
      (List.range 10).all (fun y1 =>
        [true, false].all (fun pos1 =>
          (x1 == 0 && y1 == 0 && pos1 == true) ||
          inU10 ((w5Pts10 0 0 true).filter (fun p => (w5Pts10 x1 y1 pos1).contains p)))))) = true ∧
    -- (4) Each of the 5 codim-1 faces of the representative 5-clique is the 4-tip set of a UNIQUE diamond
    ((List.range 5).all (fun t =>
      let face := (w5Pts10 0 0 true).filter (fun p => p.1 != (2 * t) % 10)
      let matches_d :=
        ((List.range 10).flatMap (fun dx =>
          (List.range 10).flatMap (fun dy =>
            [true, false].filter (fun b =>
              face.all (fun p => (dtd10Tips b dx dy).contains p) &&
              (dtd10Tips b dx dy).all (fun p => face.contains p)))))
      matches_d.length == 1)) = true := by
  decide

end TorusVR
