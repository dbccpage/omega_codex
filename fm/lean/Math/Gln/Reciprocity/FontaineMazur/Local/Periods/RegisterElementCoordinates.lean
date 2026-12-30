import Gln.Reciprocity.FontaineMazur.Local.Periods.LatticeCoordinates
import Gln.Reciprocity.FontaineMazur.Local.Periods.PoleCount
import Gln.Reciprocity.FontaineMazur.Local.Transport.RegisterMatricesModuloPower

noncomputable section

open Module FontaineMazurTheory.Character FontaineMazurTheory.Fine FontaineMazurTheory.Traces FontaineMazurTheory.Local.Transport
open scoped Matrix

namespace FontaineMazurTheory.Local.Periods

variable {ℓ : ℕ} [Fact ℓ.Prime] {B : AdicBase ℓ} {m r : ℕ} {n : Type} [Fintype n]

section

variable (step : HasStep B m) (b : Basis n ℤ_[ℓ] (Matrix (Fin r) (Fin r) B.Adic)) (k : ℕ)

variable (B r) in
def regEquiv : B.Level (Matrix (Fin r) (Fin r) B.Adic) k ≃ₗ[B.Adic] AdicReg B.toBase r k :=
  (Submodule.quotEquivOfEq _ _ (by
    ext X
    rw [← Submodule.Quotient.mk_eq_zero, B.mk_eq_zero, LinearMap.mem_ker, ← Matrix.ext_iff]
    refine Iff.trans ?_ (forall₂_congr fun i j => (Ideal.Quotient.eq_zero_iff_dvd _ (X i j)).symm)
    exact ⟨fun ⟨Y, h⟩ i j => ⟨Y i j, by rw [← h]; rfl⟩, fun h =>
      ⟨.of fun i j => (h i j).choose, Matrix.ext fun i j => (h i j).choose_spec.symm⟩⟩)).trans <|
    (Algebra.linearMap B.Adic (Res B.toBase k)).mapMatrix.quotKerEquivOfSurjective fun X =>
      ⟨X.map Quotient.out, Matrix.ext fun _ _ => Quotient.out_eq _⟩

theorem regEquiv_mk (X) : regEquiv B r k (Submodule.Quotient.mk X) = (Ideal.Quotient.mk _).mapMatrix X := rfl

def HasStep.regCoords : AdicReg B.toBase r k ≃+ (n → ZMod (ℓ ^ (m * k))) :=
  (regEquiv B r k).symm.toAddEquiv.trans (step.coords b k)

theorem HasStep.regCoords_apply (x) : step.regCoords b k x = step.coords b k ((regEquiv B r k).symm x) := rfl

theorem HasStep.regCoords_acts [DecidableEq n] {Ω : Type} [Field Ω] [CharZero Ω] (R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic) (γ x) :
    step.regCoords b k (acts k R γ x) = (leftRep R b γ).map (PadicInt.toZModPow (m * k)) *ᵥ step.regCoords b k x := by
  obtain ⟨x, rfl⟩ := (regEquiv B r k).surjective x
  have : acts k R γ (regEquiv B r k x) = regEquiv B r k (QuotSMulTop.map _ (.mulLeft _ (R γ)) x) := by
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [QuotSMulTop.map_apply_mk, regEquiv_mk, regEquiv_mk, acts_apply, ← map_mul]; rfl
  simp only [this, regCoords_apply, LinearEquiv.symm_apply_apply]
  exact funext (step.coords_map b k _ x)

end

variable {S : Scale ℕ} {P : ℕ → Points} {β : ∀ k, (P k).Pairing} (E : Elements S β) {A : ℕ → Type}
  [∀ k, AddCommGroup (A k)] {L : ℕ → ℕ} (e : ∀ k, A k ≃+ (n → ZMod (ℓ ^ L k)))

theorem map_congr {C : ℕ → Type} [∀ k, AddCommGroup (C k)] {f g : ∀ k, A k →+ C k} (h : ∀ k x, f k x = g k x) (x) :
    E.map f x = E.map g x := by rw [show f = g from funext fun k => AddMonoidHom.ext (h k)]

def coord (a : n) : E.El A →+ E.El fun k => ZMod (ℓ ^ L k) := (E.proj a).comp (E.map fun k => (e k).toAddMonoidHom)

theorem coord_eq (a x) : coord E e a x = E.map (fun k => (Pi.evalAddMonoidHom _ a).comp (e k).toAddMonoidHom) x :=
  (E.comp_map ..).symm

theorem coord_ext {x y : E.El A} (h : ∀ a, coord E e a x = coord E e a y) : x = y := by
  have inv (x : E.El A) : E.map (fun k => (e k).symm.toAddMonoidHom) (E.map (fun k => (e k).toAddMonoidHom) x) = x :=
    (E.comp_map ..).symm.trans ((map_congr E (by simp) x).trans (E.id_map x))
  rw [← inv x, E.tuple_ext h, inv]

variable {E} (O : Operators ℓ E L)

theorem coord_pow_smul {R : Type} [CommRing R] [∀ k, Module R (A k)] (j : ℕ → ℕ) (a) (x : E.El A) :
    coord E e a ((fun k => (ℓ : R) ^ j k) • x) = O.op (O.pow j) (coord E e a x) := by
  rw [O.op_pow, coord_eq, coord_eq, ← times_apply, times, ← E.comp_map, ← E.comp_map]
  refine map_congr E (fun k x => ?_) x
  change e k ((ℓ : R) ^ j k • x) a = _ * e k x a
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul]; simp

theorem coord_map (f : ∀ k, A k →+ A k) (X : ℕ → Matrix n n ℤ_[ℓ])
    (h : ∀ k x a, e k (f k x) a = ∑ c, (X k a c).toZModPow _ * e k x c) (a x) :
    coord E e a (E.map f x) = ∑ c, O.op (fun k => algebraMap _ _ (X k a c)) (coord E e c x) := by
  have each (c) := O.op_eq (fun k => algebraMap _ _ (X k a c)) (fun k => X k a c) (by simp)
  let F : (∀ k, A k →+ ZMod (ℓ ^ L k)) →+ E.El fun k => ZMod (ℓ ^ L k) := .mk' (E.map · x) (E.add_map · · x)
  simp only [each, coord_eq, ← E.comp_map]
  exact (map_congr E (by simp [h]) x).trans (map_sum F ..)

variable (E) {Γ : Type} [Group Γ] (R : Γ →* Matrix (Fin r) (Fin r) B.Adic) (γ γ' : ℕ → Γ) (x : E.El (AdicReg B.toBase r))

def move : E.El (AdicReg B.toBase r) →+ E.El (AdicReg B.toBase r) := E.map fun k => acts k R (γ k)

theorem move_move : move E R γ (move E R γ' x) = move E R (γ * γ') x :=
  (E.comp_map ..).symm.trans (map_congr E (fun _ _ => acts_acts ..) x)

@[simp] theorem move_one : move E R 1 x = x := (map_congr E (fun _ _ => acts_one ..) x).trans (E.id_map x)

theorem move_injective : Function.Injective (move E R γ) :=
  Function.LeftInverse.injective (g := move E R γ⁻¹) fun x => by simp [move_move]

theorem move_smul (a : ℕ → B.Adic) : move E R γ (a • x) = a • move E R γ x :=
  (E.comp_map ..).symm.trans ((map_congr E (fun _ _ => acts_smul ..) x).trans (E.comp_map ..))

end FontaineMazurTheory.Local.Periods
