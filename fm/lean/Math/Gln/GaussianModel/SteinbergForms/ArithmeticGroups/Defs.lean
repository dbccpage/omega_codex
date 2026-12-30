import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AlgebraGroups

noncomputable section

namespace SteinbergForms

open NumberField GaussianFoundations.Ideles
open scoped MatrixGroups

class Datum extends Base where
  D : Type
  [divisionRing : DivisionRing D]
  [algebra : Algebra SteinbergForms.F D]
  [cyclic : Cyclic D]
  norm_param_zero : ‖SteinbergForms.embL 0 (Cyclic.param D)‖ = ℓ
  norm_param_one : ‖SteinbergForms.embL 1 (Cyclic.param D)‖ = (ℓ : ℝ)⁻¹
  exists_third : ∃ e : SteinbergForms.F →+* ℚ_[ℓ], e ≠ SteinbergForms.embL 1 ∧ ‖e (Cyclic.param D)‖ = (ℓ : ℝ)⁻¹
  norm_param (v : Place SteinbergForms.F) : (ℓ : 𝓞 SteinbergForms.F) ∈ v.asIdeal →
    ‖algebraMap _ (v.adicCompletion SteinbergForms.F) (Cyclic.param D)‖ = ℓ ∨ ‖algebraMap _ (v.adicCompletion SteinbergForms.F) (Cyclic.param D)‖ = (ℓ : ℝ)⁻¹
  D' : Type
  [divisionRing' : DivisionRing D']
  [algebra' : Algebra SteinbergForms.F D']
  [cyclic' : Cyclic D']
  matL : Fin 2 → D' →+* Mat ℚ_[ℓ]
  matL_algebraMap (i) (a : SteinbergForms.F) : matL i (algebraMap _ D' a) = algebraMap ℚ_[ℓ] _ (SteinbergForms.embL i a)
  norm_matL_ofM (i) {x : SteinbergForms.M} : IsIntegral ℤ x → ∀ j k, ‖matL i (ofM x) j k‖ ≤ 1
  agree : Alg D (Away lams) ≃ₐ[Away lams] Alg D' (Away lams)
  agree_ofM (x : SteinbergForms.M) : agree (Alg.of _ (ofM x)) = Alg.of _ (ofM x)

export Datum (D norm_param_zero norm_param_one exists_third D' matL matL_algebraMap norm_matL_ofM agree agree_ofM)

attribute [instance_reducible, instance] Datum.divisionRing Datum.algebra Datum.cyclic Datum.divisionRing' Datum.algebra' Datum.cyclic'
attribute [simp] matL_algebraMap agree_ofM

namespace SplitPrime

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {p : ℕ} [Fact p.Prime] (P : SplitPrime B p)

protected abbrev Scal := Away {P.place}
protected abbrev Addr := Alg B P.Scal
protected abbrev addr : B →+* P.Addr := Alg.of _
protected abbrev unitAddr : Bˣ →* P.Addrˣ := Alg.unitOf _
protected abbrev G : Subgroup P.Addrˣ := NormOneGroup B P.Scal
protected abbrev toG : Gamma B →* P.G := NormOneGroup.of _

end SplitPrime

variable [Datum]

instance : CharZero D := charZero_of_injective_algebraMap (algebraMap F D).injective
instance : CharZero D' := charZero_of_injective_algebraMap (algebraMap F D').injective
instance : Countable D := Cyclic.countable D
instance : Countable D' := Cyclic.countable D'

abbrev Scal := Away lams

abbrev Addr := Alg D' Scal

abbrev addr : D' →+* Addr := Alg.of Scal
abbrev unitAddr : D'ˣ →* Addrˣ := Alg.unitOf Scal

def otherAlgebraAddr : D →+* Addr := (agree : _ →+* Addr).comp (Alg.of Scal)

theorem otherAlgebraAddr_apply (x) : otherAlgebraAddr x = agree (Alg.of Scal x) := rfl
@[simp] theorem otherAlgebraAddr_ofM (x : M) : otherAlgebraAddr (ofM x) = addr (ofM x) := agree_ofM x

@[simp] theorem otherAlgebraAddr_algebraMap (a : F) : otherAlgebraAddr (algebraMap F D a) = algebraMap Scal Addr (algebraMap F Scal a) := by simp [otherAlgebraAddr_apply]

abbrev G : Subgroup Addrˣ := NormOneGroup D' Scal
abbrev Γ : Subgroup D'ˣ := Gamma D'

abbrev ExtendedGroup : Subgroup Addrˣ := Tilde D' Scal

abbrev toGt : D'ˣ →* ExtendedGroup := Tilde.of Scal

def atL (i : Fin 2) : SplitPrime D' ℓ := ⟨lam i, embL i, norm_embL i, matL i, matL_algebraMap i⟩

@[simp] theorem atL_place (i) : (atL i).place = lam i := rfl
@[simp] theorem atL_emb (i) : (atL i).emb = embL i := rfl
@[simp] theorem atL_mat (i) : (atL i).mat = matL i := rfl
@[simp] theorem trace_matL (i x) : (matL i x).trace = embL i (baseReducedTrace x) := (atL i).trace_mat x
@[simp] theorem det_matL (i x) : (matL i x).det = embL i (baseReducedNorm x) := (atL i).det_mat x
theorem matL_smul (i) (a : F) (x) : matL i (a • x) = embL i a • matL i x := (atL i).mat_smul x a

abbrev LocalSL := Fin 2 → SL(n, ℚ_[ℓ])
abbrev LocalGL₂ := Fin 2 → GL (Fin n) ℚ_[ℓ]

def flipMat (i : Fin 2) : Mat ℚ_[ℓ] →* Mat ℚ_[ℓ] := if i = 0 then ⟨⟨fun a => a⁻¹.transpose, by simp⟩, by simp [Matrix.mul_inv_rev]⟩ else .id _

@[simp] theorem flipMat_zero (a) : flipMat 0 a = a⁻¹.transpose := rfl
@[simp] theorem flipMat_one (a) : flipMat 1 a = a := rfl

def flipGL : LocalGL₂ →* LocalGL₂ := MonoidHom.pi fun i => (Units.map (flipMat i)).comp (Pi.evalMonoidHom _ i)

def flipSL (i : Fin 2) : SL(n, ℚ_[ℓ]) →* SL(n, ℚ_[ℓ]) where
  toFun s := ⟨flipMat i s.1, by fin_cases i <;> simp⟩
  map_one' := Subtype.ext (map_one (flipMat i))
  map_mul' _ _ := Subtype.ext (map_mul (flipMat i) ..)

def unitMat : D'ˣ →* LocalGL₂ := flipGL.comp (MonoidHom.pi fun i => (atL i).unitMat)

abbrev Γ.toG : Γ →* G := NormOneGroup.of Scal
def Γ.toSL : Γ →* LocalSL := MonoidHom.pi fun i => (flipSL i).comp (atL i).toSL

@[simp] theorem val_unitMat (δ i) : (unitMat δ i).1 = flipMat i (matL i δ) := rfl
@[simp] theorem Γ.val_toSL (γ i) : (Γ.toSL γ i).1 = flipMat i (matL i γ.1.1) := rfl
theorem Γ.toGL_toSL (γ : Γ) (i) : (Γ.toSL γ i).toGL = unitMat γ i := Units.ext rfl

abbrev Addr.multiples (N : ℕ) : AddSubgroup Addr := Adelic.multiples D' lams N
abbrev Addr.small (N : ℕ) (r : ℝ) : Set Addr := Adelic.small D' lams N r
abbrev Addr.realUnit : Scal := Adelic.realUnit lams
abbrev Addr.finite : AddSubgroup Addr := Adelic.finite D' lams
abbrev Addr.lattice (N : ℕ) : AddSubgroup Addr := Adelic.lattice D' lams N
abbrev level (N : ℕ) : Subgroup Addrˣ := Adelic.level D' lams N
abbrev G.level (N : ℕ) : Subgroup G := NormOneGroup.level D' lams N

end SteinbergForms
