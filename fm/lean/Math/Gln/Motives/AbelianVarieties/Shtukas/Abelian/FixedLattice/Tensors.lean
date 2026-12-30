import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Vectors.Defs
import Gln.Motives.Shtukas.AbelianVarieties.Statement.WeilPairingRiemannForm
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.HilbertSchmidtNorm

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.Fixed
open Matrix TensorProduct _root_.ShtukaTheory.Abelian.Order Reference

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ}

open Lifts in
theorem lift_pairing {M : Moduli ℓ} (hM : M.Pairing) (hg : 0 < g) {h c₀} {w : Weil h c₀} {D : DeligneModule g w.p w.P w.j}
    {v e x f} (L : (M.family g).IsLift D v e x f) : ∃ c : ℤ_[ℓ],
      ((M.family g).betti x e * intMat ℤ_[ℓ] f)ᵀ * J (Fin g) ℤ_[ℓ] * ((M.family g).betti x e * intMat ℤ_[ℓ] f) =
        c • intMat ℤ_[ℓ] D.ψ := by
  obtain ⟨ψ, -, hψ⟩ := (M.basic hg).principal (L.on.map e)
  obtain ⟨c, hc⟩ := hM e hg L.on hψ
  have len (a) : ‖(M.family g).period (e ∘ x) (intMat ℝ f *ᵥ a)‖ ^ 2 = ((pol D).Q *ᵥ a) ⬝ᵥ (pol D).Q *ᵥ a :=
    (L.similar.length a).trans ((one_mul _).trans ((pol D).len_eq a))
  have re (a b) : (inner ℂ ((M.family g).period (e ∘ x) (intMat ℝ f *ᵥ a))
      ((M.family g).period (e ∘ x) (intMat ℝ f *ᵥ b))).re = ((pol D).J *ᵥ a) ⬝ᵥ intMat ℝ D.ψ *ᵥ b := by
    have := len (a + b)
    rw [mulVec_add, map_add, norm_add_sq (𝕜 := ℂ), len, len] at this
    simp only [mulVec_add, add_dotProduct, dotProduct_add, RCLike.re_to_complex,
      dotProduct_comm ((pol D).Q *ᵥ b) ((pol D).Q *ᵥ a)] at this
    rw [Pol.dot_eq, ← pol_ψ, ← Pol.gram, ← Pol.dot_eq]
    linarith
  have cx : ∀ a, (M.family g).period (e ∘ x) (intMat ℝ f *ᵥ (pol D).J *ᵥ a) = _ := L.similar.complex
  have sq (a) : (pol D).J *ᵥ (pol D).J *ᵥ a = -a :=
    mulVec_injective_of_isUnit (L.unit.map (Int.castRingHom ℝ).mapMatrix) <| ((M.family g).period (e ∘ x)).injective <|
      (cx _).trans (by rw [cx, smul_smul, Complex.I_mul_I, neg_one_smul, mulVec_neg, map_neg]; rfl)
  have key : fᵀ * (ψ * f) = -D.ψ := by
    ext j k
    have := re ((pol D).J *ᵥ Pi.single j 1) (Pi.single k 1)
    rw [cx, sq, inner_smul_left, Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, hψ, mulVec_mulVec,
      Pol.dot_eq, ← transpose_map, ← intMat_mul, ← intMat_mul] at this
    exact Int.cast_injective (α := ℝ) (by simpa using this)
  have := congrArg (intMat ℤ_[ℓ]) key
  rw [intMat_mul, intMat_mul, int_neg, int_transpose] at this
  refine ⟨-c, ?_⟩
  rw [neg_smul, ← smul_neg, ← this, ← mul_smul_comm, ← smul_mul_assoc, ← hc]
  simp only [transpose_mul, mul_assoc]

theorem J_mul_J (A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : J (Fin g) ℤ_[ℓ] * (J (Fin g) ℤ_[ℓ] * A) = -A := by
  rw [← mul_assoc, J_squared, neg_one_mul]

theorem adjoint_mul (A B : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : adjoint ℓ g (A * B) = adjoint ℓ g B * adjoint ℓ g A := by
  simp [adjoint, mul_assoc, J_mul_J]

theorem adjoint_one : adjoint ℓ g 1 = 1 := by simp [adjoint, J_squared]

theorem adjoint_adjoint (A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : adjoint ℓ g (adjoint ℓ g A) = A := by
  simp [adjoint, mul_assoc, J_mul_J, J_squared]

theorem adjoint_conj {Q : GL (HomologyBasisIndex g) ℤ_[ℓ]} {ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {c : ℤ_[ℓ]} (u : ψ.det = 1)
    (h : Q.valᵀ * J (Fin g) ℤ_[ℓ] * Q.val = c • intMat ℤ_[ℓ] ψ) (A) :
    adjoint ℓ g (Q.val * A * Q⁻¹.val) = Q.val * (intMat ℤ_[ℓ] ψ⁻¹ * Aᵀ * intMat ℤ_[ℓ] ψ) * Q⁻¹.val := by
  have i : intMat ℤ_[ℓ] ψ * intMat ℤ_[ℓ] ψ⁻¹ = 1 := by rw [← intMat_mul, mul_nonsing_inv _ (u ▸ isUnit_one), Lifts.int_one]
  have e : adjoint ℓ g Q.val * Q.val = c • (-J (Fin g) ℤ_[ℓ] * intMat ℤ_[ℓ] ψ) := by
    rw [← mul_smul_comm, ← h]; simp [adjoint, mul_assoc]
  have k : adjoint ℓ g A * (adjoint ℓ g Q.val * Q.val) =
      adjoint ℓ g Q.val * Q.val * (intMat ℤ_[ℓ] ψ⁻¹ * Aᵀ * intMat ℤ_[ℓ] ψ) := by
    have i' (B) : intMat ℤ_[ℓ] ψ * (intMat ℤ_[ℓ] ψ⁻¹ * B) = (B : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) := by rw [← mul_assoc, i, one_mul]
    rw [e]; simp [adjoint, mul_assoc, J_mul_J, i']
  rw [Units.eq_mul_inv_iff_mul_eq, adjoint_mul, adjoint_mul, mul_assoc, mul_assoc, k, mul_assoc (adjoint ℓ g Q.val),
    ← mul_assoc, ← adjoint_mul, Q.mul_inv, adjoint_one, one_mul]

theorem adjoint_gal {X : Family ℓ g} (B : X.Basic) {x} (hx : X.IsPointOfBase x) (σ : GalQ) :
    adjoint ℓ g (X.gal σ x) * X.gal σ x = cyc ℓ σ • 1 ∧ X.gal σ x * adjoint ℓ g (X.gal σ x) = cyc ℓ σ • 1 := by
  have : _ = cyc ℓ σ • J (Fin g) ℤ_[ℓ] := B.gal_pairing σ hx
  rw [mul_assoc] at this
  have e : adjoint ℓ g (X.gal σ x) * X.gal σ x = cyc ℓ σ • 1 := by simp [adjoint, mul_assoc, this, J_squared]
  exact ⟨e, (B.isUnit_gal hx σ).mul_right_cancel (by simp [mul_assoc, e])⟩

section Change
variable {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] (Q : GL (HomologyBasisIndex g) ℤ_[ℓ])

variable (O) in
def change : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) O ≃ₐ[ℤ_[ℓ]] O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ] :=
  (matrixEquivTensor _ ℤ_[ℓ] O).trans <|
    Algebra.TensorProduct.congr .refl (MulSemiringAction.toAlgEquiv ℤ_[ℓ] _ (ConjAct.toConjAct Q))

theorem change_apply (x) : change O Q x = 1 ⊗ₜ Q.val * matrixEquivTensor _ ℤ_[ℓ] O x * 1 ⊗ₜ Q⁻¹.val := by
  rw [change, AlgEquiv.trans_apply]
  induction matrixEquivTensor _ ℤ_[ℓ] O x with
  | tmul o A => simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]; rfl
  | add x y a b => simp only [map_add, a, b, mul_add, add_mul]

theorem change_map (o : O) (A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]) : change O Q (A.map (· • o)) = o ⊗ₜ (Q.val * A * Q⁻¹.val) := by
  rw [change_apply, show A.map (· • o) = (matrixEquivTensor _ ℤ_[ℓ] O).symm (o ⊗ₜ A) by
    ext; simp [Algebra.smul_def, Algebra.commutes], AlgEquiv.apply_symm_apply]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem change_scalar (o : O) : change O Q (scalar _ o) = o ⊗ₜ 1 := by
  rw [show scalar _ o = (1 : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]).map (· • o) by ext; simp [diagonal_apply, one_apply], change_map,
    mul_one, Q.mul_inv]

theorem intMat_eq (A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) : intMat O A = (intMat ℤ_[ℓ] A).map (· • (1 : O)) := by
  ext; simp [Int.cast_smul_eq_zsmul]

theorem change_intMat (A) : change O Q (intMat O A) = 1 ⊗ₜ (Q.val * intMat ℤ_[ℓ] A * Q⁻¹.val) := by
  rw [intMat_eq (ℓ := ℓ), change_map]

variable (ℓ) in
@[elab_as_elim] theorem tensor_induction {P : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) O → Prop}
    (pure : ∀ (o : O) (A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]), P (A.map (· • o))) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
  Matrix.induction_on' x (by convert pure 0 0; ext; simp) add fun j k o => by
    convert pure o (single j k 1); ext; simp [single_apply]

theorem change_dagger (T : Traced ℓ O) {ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ} {c : ℤ_[ℓ]} (u : ψ.det = 1)
    (h : Q.valᵀ * J (Fin g) ℤ_[ℓ] * Q.val = c • intMat ℤ_[ℓ] ψ) (x) :
    change O Q (T.dagger ψ x) = TensorProduct.map T.dag (adjoint ℓ g) (change O Q x) := by
  refine tensor_induction ℓ (fun o A => ?_) (fun x y a b => ?_) x
  · rw [Traced.dagger, show (A.map (· • o))ᵀ.map T.dag = Aᵀ.map (· • T.dag o) by ext; simp, map_mul, map_mul,
      change_intMat, change_intMat, change_map, change_map, map_tmul, adjoint_conj u h]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_assoc, Units.inv_mul_cancel_left]
  · rw [map_add, map_add, ← a, ← b, ← map_add]
    simp only [Traced.dagger, transpose_add, Matrix.map_add _ (map_add T.dag), mul_add, add_mul]

end Change

variable [Chebotarev] {V : WeightOne ℓ}

theorem trace_change (Q : GL (HomologyBasisIndex g) ℤ_[ℓ]) (x) : Reference.trace V g (change V.O Q x) = V.tr x.trace := by
  refine tensor_induction ℓ (fun o A => ?_) (fun x y a b => ?_) x
  · rw [change_map, trace_tmul, trace_units_conj]
    simp only [Matrix.trace, diag, map_apply, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_comm]
  · simp only [map_add, trace_add, a, b]

theorem dagger_dagger (z) : dagger V g (dagger V g z) = z := by
  induction z with
  | tmul => simp only [dagger_tmul, V.dagger_dagger₂, adjoint_adjoint]
  | add x y a b => simp only [map_add, a, b]

theorem dagger_mul (y z) : dagger V g (y * z) = dagger V g z * dagger V g y := by
  induction y with
  | add x y a b => simp only [map_add, add_mul, mul_add, a, b]
  | tmul =>
    induction z with
    | add x y a b => simp only [map_add, add_mul, mul_add, a, b]
    | tmul => simp only [Algebra.TensorProduct.tmul_mul_tmul, dagger_tmul, V.dagger_mul₂, adjoint_mul]

theorem tensor_dagger_one : V.dag 1 = 1 := by simpa [V.dagger_dagger₂] using (V.dagger_mul₂ (V.dag 1) 1).symm

theorem trace_dagger (z) : Reference.trace V g (dagger V g z) = Reference.trace V g z := by
  induction z with
  | tmul o A => simp [V.trace_involution₂, adjoint, trace_mul_cycle _ Aᵀ, J_squared]
  | add x y a b => simp only [map_add, a, b]

theorem rep_mul_dag_rep {σ : GalQ} (h : σ ∈ V.H) : V.rep σ * V.dag (V.rep σ) = cyc ℓ σ • 1 := by
  rw [V.involution_rep h, mul_smul_comm, ← V.rep_mul h (inv_mem h), mul_inv_cancel, V.rep_one]

variable {X : Family ℓ g} (A : Point V X) {σ : GalQ}

theorem mul_dagger (h : σ ∈ A.G) : A.rep.ρ σ * dagger V g (A.rep.ρ σ) = cyc ℓ σ ^ 2 • 1 := by
  change V.rep σ ⊗ₜ X.gal σ A.x * dagger V g (V.rep σ ⊗ₜ X.gal σ A.x) = _
  rw [dagger_tmul, Algebra.TensorProduct.tmul_mul_tmul, rep_mul_dag_rep h.1, (adjoint_gal A.basic A.on σ).2, smul_tmul_smul, sq]
  rfl

theorem dagger_conj (h : σ ∈ A.G) (z) : dagger V g (A.rep.conj σ z) = A.rep.conj σ (dagger V g z) := by
  have e {σ} (h : σ ∈ A.G) : dagger V g (A.rep.ρ σ) = cyc ℓ σ ^ 2 • A.rep.ρ σ⁻¹ := by
    simpa only [← mul_assoc, A.rep.inv_mul h, one_mul, mul_smul_comm, mul_one] using
      congrArg (A.rep.ρ σ⁻¹ * ·) (mul_dagger A h)
  rw [GalRep.conj_apply, GalRep.conj_apply, dagger_mul, dagger_mul, e h, e (inv_mem h), inv_inv, mul_smul_comm,
    smul_mul_smul_comm, ← mul_pow, ← map_mul, inv_mul_cancel, map_one, one_pow, one_smul, mul_assoc]

section Linear
variable {E : Type} [Ring E] [Algebra ℤ_[ℓ] E] {f b z : E}

variable (ℓ f b) in
def linear : Submodule ℤ_[ℓ] E :=
  (LinearMap.mulLeft ℤ_[ℓ] b).eqLocus (.mulRight _ f) ⊓ (LinearMap.mulLeft ℤ_[ℓ] f).eqLocus (.mulRight _ b)

theorem mem_linear : z ∈ linear ℓ f b ↔ b * z = z * f ∧ f * z = z * b := Iff.rfl

theorem commute_linear (c : Commute f b) (h : z ∈ linear ℓ f b) : Commute (f * b) z := by
  obtain ⟨h, k⟩ := mem_linear.1 h
  rw [commute_iff_eq, mul_assoc, h, ← mul_assoc, k, mul_assoc, c.eq]

theorem dagger_linear {d : E → E} (m : ∀ x y, d (x * y) = d y * d x) {c : ℤ_[ℓ]} (u : IsUnit c) (f₁ : f * d f = c • 1)
    (f₂ : d f * f = c • 1) (b₁ : b * d b = c • 1) (b₂ : d b * b = c • 1) (h : z ∈ linear ℓ f b) : d z ∈ linear ℓ f b := by
  have k {f b : E} (f₁ : f * d f = c • 1) (b₂ : d b * b = c • 1) (h : b * z = z * f) : f * d z = d z * b := by
    have := congrArg (fun y => f * d y * b) h
    simp only [m] at this
    rw [mul_assoc, mul_assoc, b₂, ← mul_assoc f (d f), f₁] at this
    exact u.smul_left_cancel.1 (by simpa using this)
  exact ⟨k b₁ f₂ h.2, k f₁ b₂ h.1⟩

end Linear

variable {M : Moduli ℓ} {e : Qbar →+* ℂ} (D : Data M V e) (a : D.primes)

theorem toTensor_eq (x) : D.toTensor a x = change V.O (D.toTateModule a) x := (change_apply _ x).symm

theorem change_dagger' (hM : M.Pairing) (x) :
    change V.O (D.toTateModule a) (V.traced.dagger (D.frames.D (D.w a)).ψ x) = dagger V _ (change V.O (D.toTateModule a) x) := by
  obtain ⟨c, h⟩ := lift_pairing hM D.dim_pos (D.lift a)
  refine change_dagger (c := c) _ V.traced (D.frames.D _).principal ?_ x
  have s := SymplecticGroup.mem_iff'.1 <| (D.A a).basic.red_pairing ((D.v a).isPrimeOver (D.isPrime a))
    ((D.A a).large (D.good a)).1 (D.lift a).on (D.A a).on ((D.near a).symm (AlgebraicPrime.isNonarchimedean (D.isPrime a)))
  rw [← h, D.toTateModule_val]
  conv_rhs => rw [← s]
  simp only [transpose_mul, mul_assoc]

theorem cyc_eq : cyc ℓ (D.v a).frob = (D.v a).p :=
  cyc_frob (AlgebraicPrime.isFrob_frob (D.isPrime a)) (V.lt_p₀.trans_le ((D.A a).large (D.good a)).2.2).ne'

theorem toTateModule_F : (D.toTateModule a).val * intMat ℤ_[ℓ] (D.frames.D (D.w a)).F * (D.toTateModule a)⁻¹.val =
    (M.family _).gal (D.v a).frob (D.A a).x := by
  have f := AlgebraicPrime.isFrob_frob (D.isPrime a)
  have p := (D.v a).isPrimeOver (D.isPrime a)
  have h := (D.A a).basic.red_gal p p f.abs_apply ((D.A a).large (D.good a)).1 (D.lift a).on (D.A a).on
    ((D.near a).symm p.ultra)
  have f' : IsFrob (D.v a).abs (D.w a).p (D.v a).frob := D.w_p a ▸ f.toAbs
  rw [(D.lift a).fixed f', ((D.A a).mem_G.1 (D.frob a)).2] at h
  have k := (D.lift a).frobenius f'
  rw [Units.mul_inv_eq_iff_eq_mul, D.toTateModule_val, ← mul_assoc (Family.gal _ _ _), ← h]
  simp only [mul_assoc, intMat_mul] at k ⊢
  rw [k]

theorem toTateModule_V : (D.toTateModule a).val * intMat ℤ_[ℓ] (D.frames.V (D.w a)) * (D.toTateModule a)⁻¹.val =
    adjoint ℓ _ ((M.family _).gal (D.v a).frob (D.A a).x) := by
  refine ((D.A a).basic.isUnit_gal (D.A a).on (D.v a).frob).mul_left_cancel ?_
  have : intMat ℤ_[ℓ] (D.frames.D (D.w a)).F * intMat ℤ_[ℓ] (D.frames.V (D.w a)) = ((D.v a).p : ℤ_[ℓ]) • 1 := by
    rw [← intMat_mul, D.frames.mul_V, D.w_p, Nat.cast_smul_eq_nsmul, nsmul_one]
    exact map_natCast (Int.castRingHom ℤ_[ℓ]).mapMatrix _
  rw [(adjoint_gal (D.A a).basic (D.A a).on _).2, cyc_eq, ← toTateModule_F]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (intMat _ _), this, smul_mul_assoc, one_mul, mul_smul_comm, Units.mul_inv]

def summand : Submodule ℤ_[ℓ] (V.O ⊗[ℤ_[ℓ]] Matrix (HomologyBasisIndex (8 * D.h)) (HomologyBasisIndex (8 * D.h)) ℤ_[ℓ]) :=
  linear ℓ (V.rep (D.v a).frob ⊗ₜ 1) (1 ⊗ₜ (M.family _).gal (D.v a).frob (D.A a).x)

theorem change_mem {x} : change V.O (D.toTateModule a) x ∈ summand D a ↔ Linear (D.frames.D (D.w a)).F (V.rep (D.v a).frob) x := by
  rw [summand, mem_linear, ← toTateModule_F, ← change_intMat, ← change_scalar (D.toTateModule a)]
  simp only [← map_mul, EmbeddingLike.apply_eq_iff_eq, Linear]

theorem commute_summand {z} (h : z ∈ summand D a) : Commute ((D.A a).rep.ρ (D.v a).frob) z := by
  have := commute_linear (by simp [commute_iff_eq]) h
  rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this

theorem dagger_summand {z} (h : z ∈ summand D a) : dagger V _ z ∈ summand D a := by
  have k := adjoint_gal (D.A a).basic (D.A a).on (D.v a).frob
  have c : ((D.w a).p : V.O) = cyc ℓ (D.v a).frob • 1 := by rw [cyc_eq, D.w_p, Nat.cast_smul_eq_nsmul, nsmul_one]
  refine dagger_linear dagger_mul ((Group.isUnit (D.v a).frob).map (cyc ℓ)) ?_ ?_ ?_ ?_ h <;>
    simp only [dagger_tmul, Algebra.TensorProduct.tmul_mul_tmul, adjoint_one, tensor_dagger_one, mul_one, k.1, k.2, (D.root a).mul,
      (D.root a).mul', c, tmul_smul, ← smul_tmul', Algebra.TensorProduct.one_def]

end ShtukaTheory.Abelian.Fixed
