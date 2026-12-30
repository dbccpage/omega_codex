import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.TwistedTraceFormula
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Traces.ConjugacyMatching
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Defs

noncomputable section
namespace SteinbergForms.Definite.Wang.Twisted
open Definite.Traces MeasureTheory Function
open IsLattice (Periodic)
open Unitary.Building (periods)
open scoped MatrixGroups
set_option linter.unusedSectionVars false
variable [Datum] {α : Type} {h k : (Full D)ˣ}

section
variable {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (GaussianFoundations.Ideles.Place F)} {δ ε : Bˣ} {b : (Alg B (Away S))ˣ} (e : unitReducedNorm (Alg.unitOf _ δ) = unitReducedNorm b)

def shift (x : NormOneGroup B (Away S)) : NormOneGroup B (Away S) := ⟨(Alg.unitOf (Away S) δ)⁻¹ * x.1 * b, show unitReducedNorm _ = 1 by simp [e]⟩

theorem val_shift (x) : (shift e x).1 = (Alg.unitOf (Away S) δ)⁻¹ * x.1 * b := rfl

theorem shift_mul (x y) : shift e (x * y) = shift e x * G.conj b⁻¹ y := Subtype.ext (by simp only [val_shift, Subgroup.coe_mul, G.val_conj]; group)

theorem shift_of (γ x) : shift e (NormOneGroup.of _ γ * x) = NormOneGroup.of _ (MulAut.conjNormal δ⁻¹ γ) * shift e x :=
  Subtype.ext (by simp only [val_shift, Subgroup.coe_mul, Γ.val_normOneGroup_of, MulAut.conjNormal_apply]; simp [mul_assoc])

theorem shift_eq : shift e = (shift e 1 * G.conj b⁻¹ ·) := funext fun x => by rw [← shift_mul, one_mul]

theorem shift_div (x y) : (shift e x)⁻¹ * shift e y = G.conj b⁻¹ (x⁻¹ * y) := by rw [inv_mul_eq_iff_eq_mul, ← shift_mul, mul_inv_cancel_left]

theorem continuous_shift : Continuous (shift e) := shift_eq e ▸ (G.continuous_conj continuous_const continuous_id).const_mul _

theorem keeps_shift : MeasurePreserving (shift e) := shift_eq e ▸ (measurePreserving_mul_left _ _).comp (G.measurePreserving_conj _)

theorem exists_ratio [Nontrivial (Away S)] {y z : NormOneGroup B (Away S)} (e : Alg.unitOf _ δ * y.1 = Alg.unitOf _ ε * z.1) : ∃ γ : Gamma B, ε * γ = δ ∧ NormOneGroup.of _ γ * y = z := by
  have k : Alg.unitOf _ (ε⁻¹ * δ) * y.1 = z.1 := by rw [map_mul, mul_assoc, e, map_inv, inv_mul_cancel_left]
  exact ⟨⟨_, unitAddr_mem_G.1 ((mul_mem_cancel_right y.2).1 (k ▸ z.2))⟩, mul_inv_cancel_left .., Subtype.ext k⟩

end

def Turned (h : (Full D)ˣ) (x y : NormOneGroup D FullAdeleRing) : Prop := ∃ δ, Alg.unitOf FullAdeleRing δ * y.1 = x.1 * h

def Turned' (h : (Full D)ˣ) (x y : AllPlacesGroup) : Prop :=
  ∃ d, unitAddr d * y.1.1 = x.1.1 * Full.toAddr h ∧ ∀ i, ∃ c : ℚ_[ℓ], (unitMat d i).1 * (y.2 i).1 = c • (x.2 i).1

theorem Turned.refl (x) : Turned 1 x x := ⟨1, by simp⟩
theorem Turned'.refl (x) : Turned' 1 x x := ⟨1, by simp, fun _ => ⟨1, by simp⟩⟩

theorem Turned.trans {x y z} : Turned h x y → Turned k y z → Turned (h * k) x z := fun ⟨δ, p⟩ ⟨ε, q⟩ => ⟨δ * ε, by rw [map_mul, mul_assoc, q, ← mul_assoc, p, mul_assoc]⟩

theorem Turned'.trans {x y z} : Turned' h x y → Turned' k y z → Turned' (h * k) x z := fun ⟨δ, p, a⟩ ⟨ε, q, b⟩ =>
  ⟨δ * ε, by rw [map_mul, mul_assoc, q, ← mul_assoc, p, mul_assoc, map_mul], fun i => (a i).elim fun c a => (b i).elim fun d b =>
    ⟨d * c, by rw [map_mul, Pi.mul_apply, Units.val_mul, mul_assoc, b, mul_smul_comm, a, mul_smul]⟩⟩

theorem Turned.eq {x y z} {φ : _ → α} (p : Turned h x y) (q : Turned h x z) (per : Periodic (NormOneGroup.of (B := D) FullAdeleRing) φ) : φ y = φ z := by
  obtain ⟨γ, -, rfl⟩ := exists_ratio (p.choose_spec.trans q.choose_spec.symm)
  exact (per ..).symm

theorem mem_stab {x : SL(n, ℚ_[ℓ])} {c : ℚ_[ℓ]} (e : x.1 = c • 1) (k) : x ∈ Hs.stab k := Unitary.Building.mem_stab_of fun i j z => by
  obtain rfl : i = j := by_contra fun ne => z (by simp [e, ne])
  have := congrArg Padic.valuation x.2
  rw [e, Matrix.det_smul, Matrix.det_one, mul_one, Padic.valuation_pow, Padic.valuation_one, mul_eq_zero_iff_left (by positivity)] at this
  simp [e, this]

theorem Turned'.eq {x y z} {φ : _ → α} (p : Turned' h x y) (q : Turned' h x z) (per : Periodic Γ.diag φ)
    (level : ∀ g, Minors.faceStabiliser .univ ≤ periods fun x : LocalSL => φ (g, x)) : φ y = φ z := by
  obtain ⟨⟨δ, p, a⟩, ε, q, b⟩ := And.intro p q
  obtain ⟨γ, rfl, e⟩ := exists_ratio (p.trans q.symm)
  refine (per γ y).symm.trans <| .trans (congrArg φ (a₂ := (z.1, z.2 * (z.2⁻¹ * (Γ.toSL γ * y.2)))) (Prod.ext e (mul_inv_cancel_left ..).symm)) <|
    level z.1 (x := z.2⁻¹ * (Γ.toSL γ * y.2)) (Minors.mem_faceStabiliser.2 fun i k _ => ?_) z.2
  obtain ⟨⟨c, a⟩, d, b⟩ := And.intro (a i) (b i)
  have ne : d ≠ 0 := fun o => (unitMat ε i * (z.2 i).toGL).ne_zero (b.trans (by rw [o, zero_smul]))
  have : (Γ.toSL γ i).1 * (y.2 i).1 = (c / d) • (z.2 i).1 := (unitMat ε i).isUnit.mul_left_cancel <| by
    rw [mul_smul_comm, b, smul_smul, div_mul_cancel₀ _ ne, ← a, map_mul, ← mul_assoc]; rfl
  exact mem_stab (c := c / d) ((congrArg ((z.2 i)⁻¹.1 * ·) this).trans ((mul_smul_comm ..).trans congr(_ • ($(inv_mul_cancel (z.2 i))).1))) k

variable (h) in
structure Lift where
  a : Fˣ
  eq : reducedNorm₂ h.1 = algebraMap F FullAdeleRing a
  R : Roots a

theorem _root_.SteinbergForms.Definite.Wang.IsTurn.lift (t : IsTurn h) : Nonempty (Lift h) := by
  obtain ⟨a, e, k⟩ := t.norm
  have z : a ≠ 0 := fun z => (unitReducedNorm h).ne_zero (by rw [val_unitNrd, e, z, map_zero])
  choose b k using fun i => k _ (Hasse.ell_mem_lam i)
  exact ⟨.mk0 a z, e, fun i => (SteinbergRankThree.completionEquiv (embL i) (norm_embL i) (b i))⁻¹, fun i => by
    rw [inv_pow, ← map_pow, k, SteinbergRankThree.completionEquiv_algebraMap]; simp [z]⟩

namespace Lift
variable (L : Lift h)

def pick (B : Type) [DivisionRing B] [Algebra F B] [Cyclic B] : Coset B L.a := ⟨_, (Orbits.norm_surjective L.a).choose_spec⟩

theorem norm_eq (δ : Coset D L.a) : unitReducedNorm (Alg.unitOf FullAdeleRing δ.1) = unitReducedNorm h := Units.ext (by simp [L.eq, show baseReducedNorm δ.1.1 = L.a from congrArg Units.val δ.2])

theorem norm_eq' (δ : Coset D' L.a) : unitReducedNorm (unitAddr δ.1) = unitReducedNorm (Full.toAddr h) :=
  Units.ext (.trans (by simp [L.eq, show baseReducedNorm δ.1.1 = L.a from congrArg Units.val δ.2]) (Full.reducedNorm_eq_away_reducedNorm h).symm)

theorem exists_scalar (δ : Coset D' L.a) (i) : ∃ c : ℚ_[ℓ], (unitMat δ.1 i).1 = c • (L.R.toSL δ i).1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨⟨L.R.b 0, congrArg Matrix.transpose (a₂ := L.R.b 0 • (L.R.mat δ 0).1⁻¹) (Matrix.inv_eq_right_inv ?_)⟩, _, (inv_smul_smul₀ (L.R.ne_zero 1) _).symm⟩
  rw [mul_smul_comm, ← smul_mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((L.R.mat δ 0).2.symm ▸ isUnit_one)

def twist : Twist (NormOneGroup.of (B := D) FullAdeleRing) := ⟨shift (L.norm_eq (L.pick D)), continuous_shift _, keeps_shift _, _, shift_of _⟩

def twist' : Twist Γ.diag where
  τ x := (shift (L.norm_eq' (L.pick D')) x.1, (L.R.toSL (L.pick D'))⁻¹ * x.2)
  continuous := (continuous_shift _).prodMap (continuous_const_mul _)
  keeps := (keeps_shift _).prod (measurePreserving_mul_left _ _)
  lattice := ⟨(MulAut.conjNormal (L.pick D').1⁻¹).toEquiv, fun γ x => Prod.ext (shift_of (L.norm_eq' _) γ x.1) <| by
    generalize L.pick D' = δ
    have := L.R.toSL_eq (γ := δ) (γ' := δ) (u := γ) (v := (MulAut.conjNormal δ.1⁻¹ γ)⁻¹) (by rw [Subgroup.coe_inv, MulAut.conjNormal_apply]; group)
    change _ * (Γ.toSL γ * x.2) = Γ.toSL (MulAut.conjNormal δ.1⁻¹ γ) * (_ * x.2)
    nth_rw 1 [this]; rw [map_inv]; group⟩

theorem turned (x) : Turned h x (L.twist.τ x) := ⟨(L.pick D).1, (congrArg _ (mul_assoc ..)).trans (mul_inv_cancel_left ..)⟩

theorem turned' (x) : Turned' h x (L.twist'.τ x) := ⟨(L.pick D').1, (congrArg _ (mul_assoc ..)).trans (mul_inv_cancel_left ..), fun i =>
  (L.exists_scalar (L.pick D') i).imp fun c e => by rw [e, smul_mul_assoc]; exact congr(c • ($(mul_inv_cancel_left (L.R.toSL (L.pick D') i) (x.2 i))).1)⟩

end Lift
end SteinbergForms.Definite.Wang.Twisted
