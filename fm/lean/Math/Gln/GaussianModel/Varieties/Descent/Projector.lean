import Gln.GaussianModel.Varieties.Product.Main
import Gln.GaussianModel.Varieties.CycleClasses.Symmetries
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound Λ

theorem exists_idempotent {B : Type} [CommRing B] [Algebra ℝ B] [Module.Finite ℝ B] (τ : B →ₗ[ℝ] ℝ) (nil : ∀ x, IsNilpotent x → τ x = 0) {q : B} (ne : τ q ≠ 0)
    (pos : ∀ x, 0 ≤ τ ((q * (q * x)) ^ 2)) : ∃ x, IsIdempotentElem (q * (q * x)) ∧ τ (q * (q * x)) ≠ 0 := by
  have := IsArtinianRing.of_finite ℝ B
  obtain ⟨n, y, e⟩ := IsArtinian.exists_pow_succ_smul_dvd q (1 : B)
  have f k : q ^ n * (q * y) ^ k = q ^ n := by induction k <;> simp [pow_succ] at * <;> grind
  obtain ⟨ε, d⟩ : ∃ ε, ε = (q * y) ^ (n + 2) := ⟨_, rfl⟩
  replace f := d ▸ f (n + 2)
  have i : IsIdempotentElem ε := by rw [IsIdempotentElem]; linear_combination q ^ 2 * y ^ (n + 2) * f + (ε - 1) * d
  refine ⟨q ^ n * y ^ (n + 2), ?_⟩
  rw [show q * (q * (q ^ n * y ^ (n + 2))) = ε by rw [d]; ring]
  refine ⟨i, fun z => ?_⟩
  have a := nil (q * (1 - ε)) ⟨n + 1, by rw [mul_pow, i.one_sub.pow_succ_eq]; linear_combination -q * f⟩
  have b (t : ℝ) := (pos (q ^ n * y ^ (n + 2) * (algebraMap ℝ B t + q))).trans_eq (congrArg τ (show _ = t • t • ε + t • (q * ε) + t • (q * ε) + q * q * ε by
    simp only [Algebra.smul_def]; rw [← i.eq, d]; ring))
  rw [mul_one_sub, map_sub, sub_eq_zero] at a
  replace b := b ((-τ (q * q * ε) - 1) / 2 / τ q)
  simp only [map_add, map_smul, z, ← a, smul_eq_mul, div_mul_cancel₀ _ ne] at b
  linarith

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {S : Blocks} (X : Variety Qbar) [Embedded X S] (γ : Germs F R)

def Loops := Λ (X.prod X) γ
deriving AddCommGroup, Module ℝ, Module.Finite ℝ

variable {X γ}

def loop : Λ (X.prod X) γ ≃ₗ[ℝ] Loops X γ := .refl ..

instance : Ring (Loops X γ) where
  mul x y := comp (loop.symm y) (loop.symm x)
  one := Δ X γ
  mul_assoc _ _ _ := (comp_assoc ..).symm
  one_mul _ := comp_Δ _
  mul_one _ := Δ_comp _
  left_distrib x y z := (comp (X := X)).map_add₂ (loop.symm y) (loop.symm z) (loop.symm x)
  right_distrib x y _ := map_add _ (loop.symm x) (loop.symm y)
  zero_mul x := map_zero (comp (X := X) (loop.symm x))
  mul_zero x := (comp (X := X) (Z := X)).map_zero₂ (loop.symm x)

instance : Algebra ℝ (Loops X γ) := .ofModule (fun c x y => map_smul (comp (loop.symm y)) c (loop.symm x)) fun c x y =>
  (comp (X := X)).map_smul₂ c (loop.symm y) (loop.symm x)

def tr : Loops X γ →ₗ[ℝ] ℝ := (dot (Δ X γ)).toLinearMap ∘ₗ loop.symm.toLinearMap

variable {φ ψ P : Λ (X.prod X) γ}

theorem loop_comp : loop (comp ψ φ) = loop φ * loop ψ := rfl
theorem tr_loop : tr (loop φ) = trace φ := Δ_dot _
theorem tr_comm (x y : Loops X γ) : tr (x * y) = tr (y * x) := (Δ_dot _).trans ((trace_comm ..).trans (Δ_dot _).symm)
theorem dot_eq_tr : dot φ ψ = tr (loop (transpose φ) * loop ψ) := by rw [tr_comm, dot_eq_trace]; exact tr_loop.symm

theorem tr_nilpotent {x : Loops X γ} (h : IsNilpotent x) : tr x = 0 := by
  obtain ⟨n, z⟩ := h
  have e : (comp (loop.symm x))^[n] (Δ X γ) = 0 := (mul_right_iterate_apply_one x).trans z
  exact (Δ_dot _).trans (trace_eq_zero e)

theorem dot_mul {a b c : Λ X γ} : dot (a * b) c = dot b (a * c) := by simp only [dot_def, mul_assoc, mul_left_comm]

variable (X) in
theorem isNilpotent_line (t : ℤ) : IsNilpotent (Λ.line X γ (fun _ => t) - 1) := ⟨S.dim + 1, (((Product.lim_ray γ X t).sub .one).pow _).unique .zero fun i => by
  have e (g : X.G) n : (ClassSpace.twist g 1 - 1 : ClassSpace X R) ^ n = ((ClassSpace.twist g - 1 : ClassSpace X R →L[ℝ] _) ^ n) 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', ih, sub_mul, ClassSpace.twist_mul, one_mul]; rfl
  rw [e, ← neg_sub, neg_pow, ClassSpace.one_sub_twist_pow (X := X) (R := R) (n := S.dim + 1) _ (Nat.lt_succ_of_le (ciSup_le' ‹Embedded X S›.smooth.2.dim_le)), mul_zero]; rfl⟩

variable (X) in
theorem isUnit_line (t : ℕ) : IsUnit (Λ.line X γ fun _ => t) := by simpa using (isNilpotent_line (γ := γ) X t).isUnit_add_one

variable [IsHard (lin F)] [γ.HasSections]

variable (X γ) in
abbrev products := Submodule.span ℝ (Set.image2 (Λ.box · ·) (γ.rational X : Set (Λ X γ)) (γ.rational X : Set (Λ X γ)))

theorem exists_complement (h : ∀ x ∈ γ.rational X, (∀ y ∈ γ.rational X, dot x y = 0) → x = 0) : ∃ e ∈ γ.rational (X.prod X), transpose e = e ∧ comp e e = e ∧
    (∀ x ∈ γ.rational X, app e x = 0) ∧ ∀ x, (∀ y ∈ γ.rational X, dot x y = 0) → app e x = x := by
  let B : LinearMap.BilinForm ℝ (γ.rational X) := (dot (X := X) (γ := γ)).toLinearMap₁₂.compl₁₂ (Submodule.subtype _) (Submodule.subtype _)
  have nd : B.Nondegenerate := .ofSeparatingLeft fun x z => Subtype.ext (h x x.2 fun y m => z ⟨y, m⟩)
  let b := Module.finBasis ℝ (γ.rational X)
  obtain ⟨π, d⟩ : ∃ π, π = ∑ i, box (b i).1 (B.dualBasis nd b i).1 := ⟨_, rfl⟩
  have fix (x : γ.rational X) : app π x = x := by simpa [d, B, dot_comm x.1] using congr($((B.dualBasis nd b).sum_repr x).1)
  have a : comp π (transpose π) = transpose π := by nth_rw 2 3 [d]; simp [fix]
  have s : transpose π = π := a.symm.trans (by simpa using congr(transpose $a))
  rw [s] at a
  exact ⟨Δ X γ - π, sub_mem Germs.Δ_mem (d ▸ sum_mem fun i _ => Germs.box_mem (Subtype.prop _) (Subtype.prop _)), by simp [s], by simp [a],
    fun x m => by simp [fix ⟨x, m⟩], fun x z => by simp [d, dot_comm _ x, z]⟩

open scoped IsMulCommutative in
theorem exists_projector (h : ∀ x ∈ γ.rational X, (∀ y ∈ γ.rational X, dot x y = 0) → x = 0) (mem : P ∈ γ.rational _) (symm : transpose P = P) {w p : Λ X γ}
    (one : p ∈ γ.rational X ∧ ∀ y ∈ γ.rational X, dot p y = dot w y) (two : ∀ t ∈ γ.rational _, dot P t = dot (box w w) t) (ne : dot (w - p) (w - p) ≠ 0)
    (pos : ∀ G ∈ γ.rational _, transpose G = G → 0 ≤ tr ((loop P * loop G) ^ 2)) :
    ∃ G ∈ γ.rational _, transpose G = G ∧ (∀ x ∈ γ.rational X, ∀ y, dot (box x y) G = 0) ∧ ∃ t ≠ 0, ∀ n, tr ((loop P * loop G) ^ (n + 1)) = t := by
  obtain ⟨e, me, se, idem, kills, fix⟩ := exists_complement h
  change loop e * loop e = loop e at idem
  let Q := loop (comp e (comp P e))
  let B := Algebra.adjoin ℝ {Q}
  have : Module.Finite ℝ B := .of_injective (loop.symm.toLinearMap ∘ₗ B.val.toLinearMap) Subtype.val_injective
  let q : B := ⟨Q, Algebra.self_mem_adjoin_singleton ℝ Q⟩
  have good x (m : x ∈ B) : loop.symm x ∈ γ.rational _ ∧ transpose (loop.symm x) = loop.symm x := by
    induction m using Algebra.adjoin_induction with
    | mem x m => subst m; exact ⟨Germs.comp_mem me (Germs.comp_mem mem me), by simp [Q, se, symm, comp_assoc]⟩
    | algebraMap c => exact ⟨Submodule.smul_mem _ c Germs.Δ_mem, (map_smul ..).trans (congrArg (c • ·) transpose_Δ)⟩
    | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, by simp only [map_add, a.2, b.2]⟩
    | mul x y mx my a b => exact ⟨Germs.comp_mem b.1 a.1, (transpose_comp ..).trans (by rw [a.2, b.2]; exact congr($(mul_comm (⟨y, my⟩ : B) ⟨x, mx⟩).1))⟩
  have left (x : B) : loop e * (q * x).1 = (q * x).1 := by simp only [Subalgebra.coe_mul, q, Q, loop_comp, ← mul_assoc, idem]
  have right (x : B) : (q * x).1 * loop e = (q * x).1 := by simp only [mul_comm q, Subalgebra.coe_mul]; simp only [q, Q, loop_comp, mul_assoc, idem]
  have same (x : B) n : tr ((loop P * (q * x).1) ^ (n + 1)) = tr ((q * (q * x)) ^ (n + 1)).1 := by
    rw [SubmonoidClass.coe_pow, Subalgebra.coe_mul _ q (q * x), show q.1 = loop e * loop P * loop e from rfl, mul_assoc _ (loop e), left, mul_assoc]
    have r := (mul_assoc (loop P) ..).trans (congrArg _ (right x))
    generalize loop P * (q * x).1 = y at r
    rw [pow_succ _ n, pow_succ' (loop e * y), mul_assoc, tr_comm (loop e), ← mul_pow_mul, r, mul_assoc, r]
  obtain ⟨x, i, z⟩ := exists_idempotent (tr ∘ₗ B.val.toLinearMap) (fun _ n => tr_nilpotent (n.map B.val)) (q := q) (by
    have z y (m : y ∈ γ.rational X) : dot (w - p) y = 0 := by simp [one.2 y m]
    rwa [LinearMap.comp_apply, show B.val.toLinearMap q = loop e * loop P * loop e from rfl, tr_comm, ← mul_assoc, idem, ← se, ← dot_eq_tr, dot_comm, two e me, dot_comm, dot_box,
      show app e w = w - p by rw [← fix _ z, map_sub, kills p one.1, sub_zero], show dot (w - p) w = dot (w - p) (w - p) by rw [map_sub (dot (w - p)), z p one.1, sub_zero]])
    fun x => (pos _ (good _ (q * x).2).1 (good _ (q * x).2).2).trans_eq (same x 1)
  refine ⟨_, (good _ (q * x).2).1, (good _ (q * x).2).2, fun a m y => ?_, _, z, fun n => (same x n).trans (by rw [i.pow_succ_eq]; rfl)⟩
  rw [← left, show loop.symm (loop e * (q * x).1) = comp (loop.symm (q * x).1) e from rfl, dot_comm, dot_box, app_comp, kills a m]; simp
end GaussianVarieties.Descent
