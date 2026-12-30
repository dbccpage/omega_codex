import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Conjugacy
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.WeilGroup

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ r : ℕ} [Fact ℓ.Prime] {x : WeilDeligneTheory.Pt} {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r}
  {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {A : Matrix (Fin r) (Fin r) (PeriodRing ℓ)}

namespace Change

theorem mem_of_along (along : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) : (ℓ : CharactersWithLocalConditions.Zb) ∈ x.P := by
  obtain ⟨I, -, mem, iff⟩ := exists_ideal e
  exact (along _).2 ((iff _).1 mem)

theorem exists_lift (along : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) (φ : x.W) : ∃ g : GalK ℚ_[ℓ],
    Periods.restrict e g = φ ∧ ∀ j, (∀ z : CharactersWithLocalConditions.Zb, φ.val⁻¹ • z - z ^ ℓ ^ j ∈ x.P) → IsWeil j g := by
  have := x.max
  let 𝔓 : FontaineMazurTheory.Local.Parameters.PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩ := ⟨x.P, x.max, mem_of_along along⟩
  let E : FontaineMazurTheory.Local.Parameters.AtEll.Embedding ℓ 𝔓 := ⟨e, rfl, along⟩
  have le : x.W ≤ 𝔓.group := fun _ m => (WeilDeligneTheory.weilGroup_le_loc m).1
  exact ⟨E.lift ⟨φ.val, le φ.2⟩, E.restrict_lift _, fun _ h => E.isWeil h⟩

variable {ρ : GalK ℚ_[ℓ] → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {g : GalK ℚ_[ℓ]} (X : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ))

theorem der_up (a b) : der ℓ (up X a b) = 0 := der_constant ((constants ℓ).algebraMap_mem (X a b))

theorem der_up_mul : (up X * A).map (der ℓ) = up X * A.map (der ℓ) := Matrix.ext fun a b => by
  change der ℓ (∑ c, up X a c * A c b) = ∑ c, up X a c * der ℓ (A c b)
  simp only [_root_.map_sum, der_mul, der_up, zero_mul, zero_add]

theorem der_mul_up : (A * up X).map (der ℓ) = A.map (der ℓ) * up X := Matrix.ext fun a b => by
  change der ℓ (∑ c, A a c * up X c b) = ∑ c, der ℓ (A a c) * up X c b
  simp only [_root_.map_sum, der_mul, der_up, mul_zero, add_zero]

theorem fixes_mul_up (k : Fixes ρ g A) : Fixes ρ g (A * up X) := by
  rw [Fixes, map_mul_alg, map_up, ← Matrix.mul_assoc, k]

theorem fixes_smul (k : Fixes ρ g A) {η : PeriodRing ℓ} (fix : act g η = η) : Fixes ρ g (η • A) := by
  rw [Fixes, map_smul_alg, fix, Matrix.mul_smul, k]

def conj {R : Type} [Ring R] (Q : Rˣ) : R →+* R where
  toFun a := (Q⁻¹).val * a * Q.val
  map_one' := by rw [mul_one, Units.inv_mul]
  map_mul' a b := by simp only [mul_assoc, Units.mul_inv_cancel_left]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' a b := by rw [mul_add, add_mul]

theorem conj_rel {k R : Type} [Field k] [Ring R] [Algebra k R] (Q : Rˣ) {a b : R} {c : k} (h : a * b = c • (b * a)) :
    conj Q a * conj Q b = c • (conj Q b * conj Q a) := by
  rw [← _root_.map_mul, ← _root_.map_mul, h]
  change (Q⁻¹).val * (c • (b * a)) * Q.val = c • ((Q⁻¹).val * (b * a) * Q.val)
  rw [mul_smul_comm, smul_mul_assoc]

variable (V) in
def conjWeilDeligne (Q : GL (Fin r) (PadicAlgCl ℓ)) : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r where
  ρ := (conj Q).toMonoidHom.comp V.ρ
  N := conj Q V.N
  smooth := V.smooth.imp fun _ h => ⟨h.1, fun φ a b => (congrArg (conj Q) (h.2 φ a b)).trans (conj Q).map_one⟩
  nil := V.nil.map (conj Q)
  rel φ := conj_rel Q (V.rel φ)

end Change

theorem isWeil_of_along (along : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) {φ : x.W} {g : GalK ℚ_[ℓ]} {j : ℕ} (lifts : Periods.restrict e g = φ)
    (degree : ∀ z : CharactersWithLocalConditions.Zb, φ.val⁻¹ • z - z ^ ℓ ^ j ∈ x.P) : IsWeil j g := by
  obtain ⟨g', eq, w⟩ := Change.exists_lift along φ
  rw [restrict_injective e (lifts.trans eq.symm)]
  exact w j degree

theorem exists_lift_or (along : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1) (φ : x.W) : ∃ (ψ : x.W) (g : GalK ℚ_[ℓ]) (j : ℕ),
    (ψ = φ ∨ ψ = φ⁻¹) ∧ Periods.restrict e g = ψ ∧ ∀ z : CharactersWithLocalConditions.Zb, ψ.val⁻¹ • z - z ^ ℓ ^ j ∈ x.P := by
  have := x.max
  obtain ⟨J, iff, -⟩ := WeilGroup.exists_degree x (Change.mem_of_along along)
  rcases le_total (WeilDeligneTheory.deg x.k x.P φ) 0 with le | le
  · obtain ⟨g, eq, -⟩ := Change.exists_lift along φ
    exact ⟨φ, g, J φ, .inl rfl, eq, (iff _ φ).2 ⟨le, rfl⟩⟩
  · obtain ⟨g, eq, -⟩ := Change.exists_lift along φ⁻¹
    have neg : WeilDeligneTheory.deg x.k x.P φ⁻¹.val = _ := WeilDeligneTheory.deg_inv φ.2
    exact ⟨φ⁻¹, g, J φ⁻¹, .inr rfl, eq, (iff _ φ⁻¹).2 ⟨by omega, rfl⟩⟩

theorem periods_left (h : IsPeriodsOf M V e A) (P : GL (Fin r) (PadicAlgCl ℓ)) :
    IsPeriodsOf (fun g => P.val * M g * (P⁻¹).val) V e (up P.val * A) := by
  have inv : (P⁻¹).val * P.val = 1 := P.inv_mul
  have cancel (X : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) : P.val * X * (P⁻¹).val * P.val = P.val * X := by
    rw [Matrix.mul_assoc, inv, Matrix.mul_one]
  refine ⟨h.mem_iff, h.smooth.mono fun g k => ⟨k.1, k.2.mul_left (cancel _).symm⟩, ?_, fun φ g j lifts degree => ?_,
    fun η const val y zero => h.free η const val y ?_⟩
  · rw [Change.der_up_mul, h.der_eq, Matrix.mul_assoc]
  · change up (P.val * M (Periods.restrict e g) * (P⁻¹).val) * _ = _
    rw [map_mul_alg, map_up, ← Matrix.mul_assoc, ← up_mul, cancel, up_mul, Matrix.mul_assoc, h.weil_eq φ g j lifts degree, Matrix.mul_assoc]
  · have := congrArg (fun Z : Matrix (Fin r) Unit (PeriodRing ℓ) => up (P⁻¹).val * Z) zero
    simpa only [Matrix.mul_smul, ← Matrix.mul_assoc, ← up_mul, inv, up_one, Matrix.one_mul, Matrix.mul_zero] using this

theorem periods_right (h : IsPeriodsOf M V e A) (Q : GL (Fin r) (PadicAlgCl ℓ)) : ∃ V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P (PadicAlgCl ℓ) r,
    (∀ φ, V'.ρ φ = (Q⁻¹).val * V.ρ φ * Q.val) ∧ V'.N = (Q⁻¹).val * V.N * Q.val ∧ IsPeriodsOf M V' e (A * up Q.val) := by
  have inv : (Q⁻¹).val * Q.val = 1 := Q.inv_mul
  have inv' : Q.val * (Q⁻¹).val = 1 := Q.mul_inv
  have key (X : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) : A * up X * up Q.val = A * up Q.val * up ((Q⁻¹).val * X * Q.val) := by
    rw [Matrix.mul_assoc A, Matrix.mul_assoc A, ← up_mul, ← up_mul, ← Matrix.mul_assoc Q.val, ← Matrix.mul_assoc Q.val, inv', Matrix.one_mul]
  refine ⟨Change.conjWeilDeligne V Q, fun _ => rfl, rfl, h.mem_iff, h.smooth.mono fun g k => ⟨k.1, Change.fixes_mul_up _ k.2⟩, ?_,
    fun φ g j lifts degree => ?_, fun η const val y zero => ?_⟩
  · rw [Change.der_mul_up, h.der_eq]
    exact key _
  · rw [map_mul_alg, map_up, ← Matrix.mul_assoc, h.weil_eq φ g j lifts degree]
    exact key _
  · have := h.free η const val (Q.val *ᵥ y) (by rw [replicateCol_mulVec, up_mul, ← Matrix.mul_assoc]; exact zero)
    rw [← one_mulVec y, ← inv, ← mulVec_mulVec, this, mulVec_zero]

theorem periods_smul (h : IsPeriodsOf M V e A) {η : PeriodRing ℓ} (const : η ∈ constants ℓ) (val : value ℓ η = 1) :
    IsPeriodsOf M V e (η • A) := by
  refine ⟨h.mem_iff, (h.smooth.and (mem_constants.1 const)).mono fun g k => ⟨k.1.1, Change.fixes_smul k.1.2 k.2⟩, ?_,
    fun φ g j lifts degree => ?_,
    fun η' const' val' y zero => h.free (η' * η) (mul_mem const' const) (by rw [value_mul const' const, val', val, one_mul]) y ?_⟩
  · rw [Matrix.smul_mul, ← h.der_eq]
    refine Matrix.ext fun a b => ?_
    change der ℓ (η * A a b) = η * der ℓ (A a b)
    rw [der_mul, der_constant const, zero_mul, zero_add]
  · rw [map_smul_alg, (isWeil_of_along h.mem_iff lifts degree).constant const, Matrix.mul_smul, h.weil_eq φ g j lifts degree, Matrix.smul_mul]
  · rwa [Matrix.smul_mul, smul_smul] at zero

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
