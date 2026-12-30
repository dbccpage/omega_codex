import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Norms.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function
open scoped NNReal

variable [Datum]

namespace Norms

variable {f g F m a : (Fin 2 → Hs) → ℝ} {v : Corner (Fin 2)} (γ : GL (Fin 3) ℚ_[ℓ]) {ξ η : (Fin 2 → Hs) → Fin 3 → Cl} {i j : Fin 3}

structure IsAff (f : (Fin 2 → Hs) → ℝ) : Prop where
  trop : Trop f
  out : ∃ a ∈ affines (Fin 2), ∀ z, f z = a (pos ∘ z)

namespace IsAff

theorem form (a j) : IsAff fun z => Real.logb ℓ ‖(z j).form a‖ := ⟨trop_form a j, _, log_mem_affines j a, by simp⟩

theorem sub : IsAff f → IsAff g → IsAff fun z => f z - g z := fun ⟨s, _, a, c⟩ ⟨t, _, b, d⟩ => ⟨s.sub t, _, sub_mem a b, by simp [c, d]⟩

theorem smul (c : ℚ) : IsAff f → IsAff fun z => c * f z := fun ⟨s, _, a, e⟩ => ⟨s.smul c, _, Submodule.smul_mem _ (c : ℝ) a, by simp [e]⟩

theorem mem_nulls (h : IsAff f) (t : Trop g) (e : ∀ z ∈ v.star, F z = f z * g z) : F ∈ v.nulls :=
  let ⟨R, r⟩ := v.exists_region; let ⟨_, p, k⟩ := t R; let ⟨_, m, d⟩ := h.out
  Submodule.subset_span ⟨_, m, _, p, fun z s => by rw [e z s, d, k z (r s)]⟩

end IsAff

theorem mul_mem_nulls {α : Type*} (S : Finset α) {s n : α → (Fin 2 → Hs) → ℝ} (t : Trop m) (p : ∀ d, IsAff fun z => s d z - a z) (q : ∀ d, Trop (n d))
    (h : ∀ d z, n d z < m z → s d z = m z) (e : ∀ z ∈ v.star, f z ≤ m z ∧ (∀ d, f z ≤ n d z) ∧ ∃ d ∈ S, n d z = f z) :
    (fun z => (m z - a z) * (m z - f z)) ∈ v.nulls := by
  classical
  suffices ∃ g, Trop g ∧ (∀ z ∈ v.star, f z ≤ g z) ∧ (∀ z, g z ≤ m z ∧ ∀ d ∈ S, g z ≤ n d z) ∧ (fun z => (m z - a z) * (m z - g z)) ∈ v.nulls by
    obtain ⟨g, -, l, u, k⟩ := this
    refine (Submodule.sub_mem_iff_left _ k).1 ((IsAff.form 0 0).mem_nulls .zero fun z r => ?_)
    obtain ⟨-, -, d, x, e⟩ := e z r
    simp [(l z r).antisymm (e ▸ (u z).2 d x)]
  replace e := fun z r => (e z r).imp_right And.left
  induction S using Finset.induction with
  | empty => exact ⟨m, t, fun z r => (e z r).1, by simp, by simpa only [sub_self, mul_zero] using! zero_mem _⟩
  | insert d S _ k =>
    obtain ⟨g, t, l, u, k⟩ := k
    refine ⟨_, t.inf (q d), fun z r => le_inf (l z r) ((e z r).2 d), fun z => by have := u z; grind,
      (Submodule.sub_mem_iff_left _ k).1 ((p d).mem_nulls (t.sub (t.inf (q d))) fun z _ => ?_)⟩
    obtain c | c := le_or_gt (g z) (n d z)
    · simp [c]
    · simp [c.le, h d z (c.trans_le (u z).1)]; ring

def Alike (f g : (Fin 2 → Hs) → ℝ) : Prop := ∀ v : Corner _, f - g ∈ v.nulls

theorem Alike.symm (h : Alike f g) : Alike g f := fun v => by simpa using neg_mem (h v)

theorem Alike.trans (h : Alike f g) (k : Alike g F) : Alike f F := fun v => by simpa using add_mem (h v) (k v)

theorem Alike.move {f g : Hs → Hs → ℝ} (h : Alike (fun z => f (z 0) (z 1)) fun z => g (z 0) (z 1)) (γ δ : GL (Fin 3) ℚ_[ℓ]) :
    Alike (fun z => f (γ • z 0) (δ • z 1)) fun z => g (γ • z 0) (δ • z 1) := fun _ => comp_mem_nulls (γ := ![γ, δ]) (e := id) (h _)

def quad (z : Hs) (ξ : Fin 3 → Cl) : ℝ := Real.logb ℓ (len z ξ) * (Real.logb ℓ (len z ξ) - Real.logb ℓ (canon z))

theorem quad_moved (t : Trop fun z => Real.logb ℓ (len (z 1) (ξ z))) (h : IsAff a)
    (e : ∀ z, Real.logb ℓ (len (γ • z 1) (η z)) = a z + Real.logb ℓ (len (z 1) (ξ z))) : Alike (fun z => quad (γ • z 1) (η z)) fun z => quad (z 1) (ξ z) := by
  intro v
  have k := h.mem_nulls (v := v) (((t.add t).add h.trop).sub (trop_canon 1)) fun _ _ => rfl
  refine (Submodule.sub_mem_iff_left _ k).1 (((IsAff.form (γ.1.det • Pi.single 2 1) 1).sub (.smul 3 (.form (γ 2) 1))).mem_nulls (t.add h.trop) fun z _ => ?_)
  have c : Real.logb ℓ (canon (γ • z 1)) = 3 * Real.logb ℓ ‖(z 1).factor γ‖ - Real.logb ℓ ‖γ.1.det‖ + Real.logb ℓ (canon (z 1)) := by
    simp [canon_smul, Real.logb_mul, Real.logb_div, Real.logb_pow, γ.det_ne_zero]
  simp [quad, e, c, norm_smul, Hs.factor]; ring

theorem quad_column (n : ∀ z, ξ z ≠ 0) (t : Trop fun z => Real.logb ℓ (len (z 1) (ξ z))) :
    Alike (fun z => quad (γ • z 1) (column γ (ξ z))) fun z => quad (z 1) (ξ z) :=
  quad_moved γ t (.form (γ 2) 1) fun z => by rw [len_column]; exact Real.logb_mul (by simp) (by simp [(len_pos _ (n z)).ne'])

theorem quad_vec : Alike (fun z => quad (γ • z 1) (γ • z 0).vec) fun z => quad (z 1) (z 0).vec :=
  quad_moved γ (trop_len_vec 0 1) (.sub (.form (γ 2) 1) (.form (γ 2) 0)) fun z => by
    simp [len_smul_vec, Real.logb_mul, Real.logb_div, (one_pos.trans_le (one_le_len ..)).ne', Hs.factor]; ring

def flat (i j : Fin 3) (y : Hs) : Fin 3 → Cl := ![y.vec i, y.vec j, 0]

theorem flat_ne_zero (i j y) : flat i j y ≠ 0 := by simp [flat]

theorem trop_flat (h : i ≠ j) : Trop fun z : Fin 2 → Hs => Real.logb ℓ (len (z 1) (flat i j (z 0))) := by
  have e (a : Fin 3 → ℚ_[ℓ]) (y) : ∑ k, a k • flat i j y k = y.form (a 0 • Pi.single i 1 + a 1 • Pi.single j 1) := by simp [flat, Fin.sum_univ_three]
  refine trop_len_of (fun _ => flat_ne_zero _ _ _) ?_ (fun a => ?_) 1 <;> simp only [e, Hs.form_eq_zero]
  exacts [fun _ _ _ => id, trop_form _ 0]

theorem quad_flat (h : i ≠ j) : Alike (fun z => quad (z 1) (flat i j (z 0))) fun z => quad (z 1) ![1, 0, 0] := by
  intro v
  obtain ⟨R, r⟩ := v.exists_region
  obtain ⟨S, s⟩ := exists_slopes R
  let q (d : ℚ_[ℓ]) : Fin 3 → Cl := ![algebraMap _ _ d, 1, 0]
  let b (d : ℚ_[ℓ]) : Fin 3 → ℚ_[ℓ] := Pi.single i 1 - d • Pi.single j 1
  have P : (![1, 0, 0] : Fin 3 → Cl) ≠ 0 := by simp
  have Q (d) : q d ≠ 0 := by simp [q]
  have B (d) (y : Hs) : y.form (b d) ≠ 0 := fun e => by simpa [b, h] using congrFun (Hs.form_eq_zero.1 e) i
  have L {ξ} (n : ξ ≠ 0) (z) : (0 : ℝ) < len z ξ := len_pos z n
  have M {ξ} {c : Cl} (n : ξ ≠ 0) (o : c ≠ 0) (z) : Real.logb ℓ (len z (c • ξ)) = Real.logb ℓ ‖c‖ + Real.logb ℓ (len z ξ) := by
    rw [len_smul]; exact Real.logb_mul (by simpa) (L n z).ne'
  have H {ξ : Fin 3 → Cl} (n : ξ 1 ≠ 0) (o : ξ 2 = 0) (z) :
      Real.logb ℓ ‖ξ 1‖ + Real.logb ℓ (canon z) - Real.logb ℓ (len z ![1, 0, 0]) ≤ Real.logb ℓ (len z ξ) := by
    rw [sub_le_iff_le_add', ← Real.logb_mul (by simpa) (by simp), ← Real.logb_mul (L P z).ne' (L (ne_iff.2 ⟨1, n⟩) z).ne']
    exact Real.logb_le_logb_of_le one_lt_real (by simp [n]) (mul_canon_le z ξ o)
  have k := mul_mem_nulls S (v := v) (a := fun z => Real.logb ℓ (len (z 1) ![1, 0, 0]))
    (s := fun d z => Real.logb ℓ (len (z 1) ((z 0).form (b d) • ![1, 0, 0]))) (n := fun d z => Real.logb ℓ (len (z 1) ((z 0).vec j • q d)))
    (f := fun z => Real.logb ℓ ‖(z 0).vec j‖ + Real.logb ℓ (canon (z 1)) - Real.logb ℓ (len (z 1) ![1, 0, 0])) (trop_flat h)
    (fun d => by simpa only [M P (B _ _), add_sub_cancel_right] using IsAff.form (b d) 0)
    (fun d => by simpa only [M (Q d) (Hs.vec_ne_zero _ _), Hs.form_single] using (trop_form (Pi.single j 1) 0).add (trop_len _ (Q d) (1 : Fin 2)))
    (fun d z l => ?_) fun z m => ⟨H (ξ := flat i j _) (Hs.vec_ne_zero _ _) rfl _, fun d => ?_, ?_⟩
  · exact (Submodule.sub_mem_iff_left _ k).1 ((IsAff.form (Pi.single j 1) 0).mem_nulls ((trop_flat h).sub (trop_len _ P 1)) fun z _ => by simp [quad]; ring)
  · rw [Real.logb_lt_logb_iff one_lt_real (L (smul_ne_zero (by simp) (Q d)) _) (L (flat_ne_zero _ _ _) _)] at l
    rw [← len_sub_eq l]; congr 3; simpa [flat, q, b, mul_comm] using Algebra.smul_def d ((z 0).vec j)
  · simpa [q] using H (ξ := (z 0).vec j • q d) (by simp [q]) (by simp [q]) (z 1)
  · obtain ⟨d, x, e⟩ := s _ (mem_region_pi.1 (r m) 1)
    exact ⟨d, x, by rw [← e, NNReal.coe_mul, Real.logb_mul (L P _).ne' (L (Q d) _).ne', M (Q d) (by simp)]; ring⟩

theorem quad_const {ξ} (n : ξ ≠ 0) : Alike (fun z => quad (z 1) (column γ ξ)) fun z => quad (γ⁻¹ • z 1) ξ := by
  simpa using Alike.move (f := fun _ z => quad (γ • z) _) (g := fun _ z => quad z ξ) (quad_column γ (fun _ => n) (trop_len ξ n 1)) 1 γ⁻¹

theorem quad_swap : Alike (fun z => quad (z 1) ![0, 1, 0]) fun z => quad (z 1) ![1, 0, 0] := by
  obtain ⟨σ, e⟩ : ∃ σ, ∀ ξ, column σ ξ = ![ξ 1, ξ 0, ξ 2] := ⟨.mkOfDetNeZero !![0, 1, 0; 1, 0, 0; 0, 0, 1] (by simp [Matrix.det_fin_three]),
    fun ξ => by ext i; fin_cases i <;> simp [column, Fin.sum_univ_three]⟩
  have a := quad_column σ (fun _ => by simp) (trop_len ![0, 1, 0] (by simp) 1)
  have b := quad_column σ (fun _ => flat_ne_zero _ _ _) (trop_flat zero_ne_one)
  have c := Alike.move (f := fun y z => quad z (flat 1 0 y)) (g := fun _ z => quad z _) (quad_flat one_ne_zero) 1 σ
  simp only [e, one_smul] at a b c
  exact a.symm.trans (c.symm.trans (b.trans (quad_flat zero_ne_one)))

theorem quad_rational {p : Fin 3 → ℚ_[ℓ]} (n : p ≠ 0) : Alike (fun z => quad (z 1) fun i => p i • 1) fun z => quad (z 1) ![1, 0, 0] := by
  have k (q r) (h : (Matrix.of ![q, p, r]).det ≠ 0) {ξ} (e : ∀ i, ξ i = q i • 1) : Alike (fun z => quad (z 1) fun i => p i • 1) fun z => quad (z 1) ξ := by
    let γ : GL (Fin 3) ℚ_[ℓ] := .mkOfDetNeZero _ ((Matrix.det_transpose _).trans_ne h)
    convert (quad_const γ (by simp)).trans ((Alike.move (f := fun _ z => quad z _) (g := fun _ z => quad z _) quad_swap 1 γ⁻¹).trans
      (quad_const γ (by simp)).symm) using 3 <;> ext <;> simp [column, Fin.sum_univ_three, γ, e]
  obtain ⟨i, h⟩ := ne_iff.1 n
  fin_cases i
  on_goal 1 => refine (k ![0, 1, 0] ![0, 0, 1] ?_ ?_).trans quad_swap
  on_goal 3 => refine k ![1, 0, 0] ![0, 0, 1] ?_ ?_
  on_goal 5 => refine k ![1, 0, 0] ![0, 1, 0] ?_ ?_
  all_goals first | simpa [Matrix.det_fin_three] using h | simp [Fin.forall_fin_succ]

theorem quad_smul : Alike (fun z => quad (γ • z 1) ![1, 0, 0]) fun z => quad (z 1) ![1, 0, 0] := by
  refine .trans ?_ (quad_rational (p := (γ⁻¹ · 0)) fun e => γ⁻¹.det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero 0 (congrFun e)))
  convert (quad_const γ⁻¹ (ξ := ![1, 0, 0]) (by simp)).symm using 3
  ext; simp [column, Fin.sum_univ_three]

theorem exists_small_form {y : Hs} {K} (h : K < height y) : ∃ a, K * ‖y.form a‖₊ < ‖a‖₊ * ‖y.vec‖₊ := by
  contrapose! h
  exact Hs.height_le_iff.2 ⟨pi_nnnorm_le_iff.1 (by simpa [Pi.nnnorm_single] using h (Pi.single 2 1)),
    fun a => (le_mul_of_one_le_right' (by simpa using nnnorm_le_pi_nnnorm y.vec 2)).trans (h a)⟩

theorem exists_flat {a} (n : a ≠ 0) : ∃ γ : GL (Fin 3) ℚ_[ℓ], ∀ y z : Hs, height z * ‖y.form a‖₊ < ‖a‖₊ * len z y.vec →
    len (γ • z) (flat 0 1 (γ • y)) = len (γ • z) (γ • y).vec := by
  obtain ⟨i, e⟩ := Hs.exists_nnnorm_eq a
  have o : a i ≠ 0 := by rwa [← nnnorm_ne_zero_iff, ← e, nnnorm_ne_zero_iff]
  obtain ⟨γ, rfl, c⟩ : ∃ γ : GL (Fin 3) ℚ_[ℓ], γ 2 = a ∧ column γ (Pi.single i 1) = algebraMap _ Cl (a i) • ![0, 0, 1] := by
    refine ⟨.mkOfDetNeZero (.of ![Pi.single (i + 1) 1, Pi.single (i + 2) 1, a]) ?_, rfl, ?_⟩
    · fin_cases i <;> simpa [Matrix.det_fin_three] using o
    · ext j; fin_cases j <;> simp [column, Pi.single_apply, Algebra.algebraMap_eq_smul_one]
  refine ⟨γ, fun y z h => ?_⟩
  convert len_sub_eq (z := γ • z) (ξ := (γ • y).vec) (η := ![0, 0, 1]) ?_ using 2
  · ext j; fin_cases j <;> simp [flat, -Matrix.sub_cons]
  have k := len_column z (Pi.single i 1) γ
  rw [c, len_smul, nnnorm_algebraMap', ← e] at k
  rw [len_smul_vec, lt_div_iff₀ (y.factor_pos γ), ← mul_lt_mul_iff_right₀ (nnnorm_pos.2 n), ← mul_assoc, k, mul_assoc, mul_left_comm ‖γ 2‖₊]
  refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ h) (z.factor_pos γ)
  grw [len_le, Pi.nnnorm_single, nnnorm_one, mul_one, Hs.factor]

end Norms

open Norms

variable (z : Fin 2 → Hs)

def firstRoot : ℝ := Real.logb ℓ (len (z 1) (z 0).vec) - Real.logb ℓ (len (z 1) ![1, 0, 0])

def secondRoot : ℝ := Real.logb ℓ (len (z 1) (z 0).vec) + Real.logb ℓ (len (z 1) ![1, 0, 0]) - Real.logb ℓ (canon (z 1))

def euler : ℝ := firstRoot z * secondRoot z

theorem Norms.euler_eq : euler z = quad (z 1) (z 0).vec - quad (z 1) ![1, 0, 0] := by simp only [euler, firstRoot, secondRoot, quad]; ring

theorem euler_smul (γ : GL (Fin 3) ℚ_[ℓ]) (v : Corner (Fin 2)) : (fun z => euler (γ • z)) - euler ∈ v.nulls := by
  convert sub_mem (quad_vec γ v) (quad_smul γ v) using 1
  ext z; simp [euler_eq]; ring

theorem finite_euler (u) : {t | euler ∉ Corner.nulls ![t, u]}.Finite := by
  obtain ⟨R, r⟩ := pow_unbounded_of_one_lt ((ℓ * ℓ * height (pt u)) ^ 2) one_lt_ell
  refine (finite_pt_mem R).subset fun t h => mem_region_iff_height.2 (le_of_not_gt fun l => h ?_)
  obtain ⟨a, l⟩ := exists_small_form (r.trans l)
  obtain ⟨γ, e⟩ := exists_flat (a := a) (by rintro rfl; simp at l)
  have k := Alike.move (f := fun y z => quad z (flat 0 1 y)) (g := fun _ z => quad z _) (quad_flat zero_ne_one) γ γ ![t, u]
  refine (Submodule.sub_mem_iff_left _ (sub_mem k (euler_smul γ _))).1 ((IsAff.form 0 0).mem_nulls .zero fun z m => ?_)
  suffices height (z 1) * ‖(z 0).form a‖₊ < ‖a‖₊ * len (z 1) (z 0).vec by simp [euler_eq (γ • z), quad, e (z 0) (z 1) this]
  have p : spread t.pt (z 0) < ℓ := hat_pos_iff.1 (m 0)
  have q : height (z 1) ≤ ℓ * height u.pt := by grw [height_le_spread u.pt, show spread u.pt (z 1) < ℓ from hat_pos_iff.1 (m 1)]
  have s : ‖t.pt.vec‖₊ ≤ ℓ * ‖(z 0).vec‖₊ := pi_nnnorm_le_iff.2 fun i => by
    grw [← nnnorm_le_pi_nnnorm _ i, ← p]; simpa using t.pt.form_le_spread (z 0) (Pi.single i 1)
  grw [s, le_len (z 1) (z 0).vec, q] at l
  grw [q, (z 0).form_le_spread t.pt, spread_comm, p.le]
  refine lt_of_mul_lt_mul_left (a := ℓ * ℓ * height u.pt) ?_ zero_le
  convert l using 1 <;> ring

end SteinbergRankThree.Picard.Minors
