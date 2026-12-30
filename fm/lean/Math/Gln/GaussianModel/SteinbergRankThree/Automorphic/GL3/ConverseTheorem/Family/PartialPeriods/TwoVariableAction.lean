import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.NewtonCompleteSymmetric
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.Coproduct

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MvPolynomial Finset
open scoped TensorProduct

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {S : Set (Place k)} {v : Place k} {B : Poly k}

abbrev inPrimes (S : Set (Place k)) : Subalgebra ℂ (Poly k) := supported ℂ {x | x.1 ∈ S}

omit [NumberField k] in
theorem mem_inPrimes : B ∈ inPrimes S ↔ ∀ x ∈ B.vars, x.1 ∈ S := mem_supported

omit [NumberField k] in
theorem powerSum_mem_inPrimes (hv : v ∈ S) (j : ℕ) : powerSum v j ∈ inPrimes S := by
  unfold powerSum
  split_ifs
  · exact X_mem_supported.2 hv
  · exact zero_mem _

theorem unram_of_mem {F : G k n → ℂ} (hB : B ∈ inPrimes S) (hF : ∀ v ∈ S, Fixed (congruence n {v} 0) F) : Unram B F :=
  fun x hx => hF _ (mem_inPrimes.1 hB x hx)

theorem act_powerSum (j : ℕ) (F : G k n → ℂ) : act (powerSum v j) F = heckeX v j F := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [heckeX]; simp
  · simp [powerSum, hj, act_X]

theorem act_complete {F : G k n → ℂ} (hF : Fixed (congruence n {v} 0) F) (j : ℕ) : act (complete v j) F = heckeT v j F := by
  induction j using Nat.strong_induction_on with | _ j ih =>
  rcases eq_or_ne j 0 with rfl | hj
  · simp [heckeT_zero hF]
  have hp := powerSum_mem_inPrimes (Set.mem_singleton v)
  have hF' : ∀ w ∈ ({v} : Set _), Fixed (congruence n {w} 0) F := by simpa
  refine smul_right_injective _ (Nat.cast_ne_zero.2 hj : (j : ℂ) ≠ 0) ?_
  beta_reduce
  rw [← act_smul, smul_complete, act_sum, sum_range_succ, Nat.sub_self, complete_zero, mul_one, act_powerSum, heckeX,
    sum_range, add_sub_left_comm, add_eq_left, sub_eq_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [act_mul (unram_of_mem (hp _) hF') (unram_of_mem (complete_mem hp _) hF'), ← act_powerSum]
  rcases eq_or_ne i.1 0 with h | h
  · simp [h]
  · rw [ih _ (by omega)]

open Classical in
def keep (S : Set (Place k)) : Poly k →ₐ[ℂ] Poly k := aeval fun x => if x.1 ∈ S then X x else 0

omit [NumberField k] in
theorem keep_mem (B : Poly k) : keep S B ∈ inPrimes S := by
  induction B using MvPolynomial.induction_on with
  | C c => rw [keep, aeval_C]; exact algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p x hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [keep, aeval_X]
    split_ifs with h
    · exact X_mem_supported.2 h
    · exact zero_mem _

omit [NumberField k] in
theorem keep_eq (hB : B ∈ inPrimes S) : keep S B = B :=
  hom_congr_vars (f₁ := (keep S).toRingHom) (f₂ := .id _) (by ext1; simp)
    (fun x hx _ => by simp [keep, mem_inPrimes.1 hB x hx]) rfl

variable (r s S) in
def Two : Submodule ℂ (G k r → G k s → ℂ) where
  carrier := {Φ | ∀ v ∈ S, (∀ g, Fixed (congruence r {v} 0) (Φ · g)) ∧ ∀ h, Fixed (congruence s {v} 0) (Φ h)}
  zero_mem' := by simp [Fixed]
  add_mem' {Φ Ψ} h h' v hv := ⟨fun g a ha x => congrArg₂ (· + ·) ((h v hv).1 g a ha x) ((h' v hv).1 g a ha x),
    fun g a ha x => congrArg₂ (· + ·) ((h v hv).2 g a ha x) ((h' v hv).2 g a ha x)⟩
  smul_mem' c Φ h v hv := ⟨fun g a ha x => congrArg (c * ·) ((h v hv).1 g a ha x),
    fun g a ha x => congrArg (c * ·) ((h v hv).2 g a ha x)⟩

def leftEnd (B : Poly k) : Module.End ℂ (Two r s S) where
  toFun Φ := ⟨fun h g => act B (Φ.1 · g) h, fun v hv => ⟨fun g => fixed_act ((Φ.2 v hv).1 g) B,
    fun h a ha g => congrArg (act B · h) (funext fun h => (Φ.2 v hv).2 h a ha g)⟩⟩
  map_add' Φ Ψ := Subtype.ext (funext₂ fun h g => congrFun (act_add_right B (Φ.1 · g) (Ψ.1 · g)) h)
  map_smul' c Φ := Subtype.ext (funext₂ fun h g => congrFun (act_smul_right B (Φ.1 · g) c) h)

def rightEnd (B : Poly k) : Module.End ℂ (Two r s S) where
  toFun Φ := ⟨fun h => act B (Φ.1 h), fun v hv =>
    ⟨fun g a ha h => congrArg (act B · g) (funext fun g => (Φ.2 v hv).1 g a ha h), fun h => fixed_act ((Φ.2 v hv).2 h) B⟩⟩
  map_add' Φ Ψ := Subtype.ext (funext fun h => act_add_right B (Φ.1 h) (Ψ.1 h))
  map_smul' c Φ := Subtype.ext (funext fun h => act_smul_right B (Φ.1 h) c)

@[simp] theorem leftEnd_apply (Φ : Two r s S) : (leftEnd B Φ).1 = fun h g => act B (Φ.1 · g) h := rfl

@[simp] theorem rightEnd_apply (Φ : Two r s S) : (rightEnd B Φ).1 = fun h => act B (Φ.1 h) := rfl

def leftHom : Poly k →ₐ[ℂ] Module.End ℂ (Two r s S) where
  toFun B := leftEnd (keep S B)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [act_add]
  commutes' _ := by ext; simp
  map_mul' B B' := by
    ext Φ h g
    have u (B) := unram_of_mem (keep_mem B) fun v hv => (Φ.2 v hv).1 g
    simp [act_mul (u B) (u B')]

def rightHom : Poly k →ₐ[ℂ] Module.End ℂ (Two r s S) where
  toFun B := rightEnd (keep S B)
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [act_add]
  commutes' _ := by ext; simp
  map_mul' B B' := by
    ext Φ h g
    have u (B) := unram_of_mem (keep_mem B) fun v hv => (Φ.2 v hv).2 h
    simp [act_mul (u B) (u B')]

theorem commute_leftEnd (B B' : Poly k) : Commute (leftEnd B : Module.End ℂ (Two r s S)) (rightEnd B') := by
  obtain ⟨R, c, h, -⟩ := act_eq_sum r B
  obtain ⟨R', c', h', -⟩ := act_eq_sum s B'
  ext Φ x g
  simp only [Module.End.mul_apply, leftEnd_apply, rightEnd_apply, h, h', mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

def twoHom : MvPolynomial (Power k ⊕ Power k) ℂ →ₐ[ℂ] Module.End ℂ (Two r s S) :=
  (Algebra.TensorProduct.lift (R := ℂ) leftHom rightHom fun _ _ => commute_leftEnd _ _).comp
    (aeval (Sum.elim (fun x => (X x : Poly k) ⊗ₜ[ℂ] (1 : Poly k)) fun x => 1 ⊗ₜ X x))

theorem twoHom_inl (hB : B ∈ inPrimes S) : (twoHom (rename .inl B) : Module.End ℂ (Two r s S)) = leftEnd B := by
  have : (twoHom (r := r) (s := s) (S := S)).comp (rename .inl) = leftHom := algHom_ext fun x => by
    simp only [twoHom, AlgHom.comp_apply, rename_X, aeval_X, Sum.elim_inl]
    exact (Algebra.TensorProduct.lift_tmul ..).trans (by rw [map_one, mul_one])
  exact (DFunLike.congr_fun this B).trans (congrArg leftEnd (keep_eq hB))

theorem twoHom_inr (hB : B ∈ inPrimes S) : (twoHom (rename .inr B) : Module.End ℂ (Two r s S)) = rightEnd B := by
  have : (twoHom (r := r) (s := s) (S := S)).comp (rename .inr) = rightHom := algHom_ext fun x => by
    simp only [twoHom, AlgHom.comp_apply, rename_X, aeval_X, Sum.elim_inr]
    exact (Algebra.TensorProduct.lift_tmul ..).trans (by rw [map_one, one_mul])
  exact (DFunLike.congr_fun this B).trans (congrArg rightEnd (keep_eq hB))

theorem twoSets_normal [IsImaginaryQuadratic k] (c : Place k → ℂ) (b : Poly k) :
    twoSets c (normal b) = ∑ a ∈ (coprod (fun x => c x.1 ^ (x.2 : ℕ)) b).support,
      rename .inr (normal (monomial a 1)) * rename .inl ((coprod (fun x => c x.1 ^ (x.2 : ℕ)) b).coeff a) := by
  refine MvPolynomial.funext fun t => ?_
  have (B : Poly k) : eval t (twoSets c B) =
      eval (t ∘ .inr) (Converse.translate ((fun x => c x.1 ^ (x.2 : ℕ)) * (t ∘ .inl)) B) := by
    induction B using MvPolynomial.induction_on with
    | C z => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p x hp => simp only [map_mul, hp]; simp [twoSets, add_comm]
  rw [this, translate_normal_eq]
  simp [eval_rename, mul_comm]

end AutomorphicGLn.Family.Orthogonal
