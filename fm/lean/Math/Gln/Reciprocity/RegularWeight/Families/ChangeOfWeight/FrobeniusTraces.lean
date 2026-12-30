import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight.WeightIndexLemmas

theorem frobenius_mul_inv_mem_inertia₂ {F : Fld} {P : Ideal Zb} {φ φ' : G} (hφ : IsFrob F P φ) (hφ' : IsFrob F P φ') :
    φ' * φ⁻¹ ∈ Ine P ⊓ Gal F :=
  ⟨mem_Ine.2 fun x => by
    have := P.sub_mem (hφ'.2 (φ⁻¹ • x)) (hφ.2 (φ⁻¹ • x))
    rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this, (Gal F).mul_mem hφ'.1 ((Gal F).inv_mem hφ.1)⟩

theorem r_inv {A : Type} [CommRing A] {m : ℕ} {H : Subgroup G} {r : Rep m A} (ho : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ := by
  have h1 : r 1 = 1 := by
    have e := ho 1 H.one_mem 1 H.one_mem
    rw [one_mul] at e
    have e2 : r 1 * r 1 = r 1 * 1 := by rw [mul_one]; exact e.symm
    exact mul_left_cancel e2
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← ho _ (inv_mem hg) _ hg, inv_mul_cancel, h1]

theorem r_frob {F : Fld} {P : Ideal Zb} {φ φ' : G} {A : Type} [CommRing A] {m : ℕ} {r : Rep m A}
    (ho : IsHom (Gal F) r) (hu : Unram F P r) (hφ : IsFrob F P φ) (hφ' : IsFrob F P φ') : r φ' = r φ := by
  have h1 := frobenius_mul_inv_mem_inertia₂ hφ hφ'
  have := ho _ h1.2 _ hφ.1
  rwa [inv_mul_cancel_right, hu _ h1, one_mul] at this

theorem tr_frob {F : Fld} [NumberField F] {A : Type} [CommRing A] {m : ℕ} {r : Rep m A} (ho : IsHom (Gal F) r)
    {w : TameTaylorWilesSystems.Pl F} {P P' : Ideal Zb} {φ φ' : G} (o : TameTaylorWilesSystems.Ov w P) (o' : TameTaylorWilesSystems.Ov w P') (hφ : IsFrob F P φ)
    (hφ' : IsFrob F P' φ') (hu : Unram F P' r) : (r φ⁻¹).val.trace = (r φ'⁻¹).val.trace := by
  obtain ⟨s, hs, rfl⟩ := TameTaylorWilesSystems.TaylorWilesLevels.same_of_over o o'
  have f := WeilDeligneTheory.IsFrob.conj hφ hs
  have e := r_frob ho hu f hφ'
  rw [r_inv ho hφ'.1, e, ho _ (mul_mem hs hφ.1) _ (inv_mem hs), ho _ hs _ hφ.1, r_inv ho hs, r_inv ho hφ.1]
  rw [show (r s * r φ * (r s)⁻¹)⁻¹ = r s * (r φ)⁻¹ * (r s)⁻¹ by group]
  exact (Matrix.trace_units_conj _ _).symm

end ChangeOfWeight.WeightIndexLemmas
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace ChangeOfWeight.T
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
def BcY : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K L : Fld) [NumberField K] [NumberField L] (e : ℤ)
  (μ : HodgeTateWeightFamily p) (r : Rep n (Ol p)) (π : Cusp K (Fin n)), 0 < n → Fd K → Fd L → K ≤ L →
  DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι e μ r π → Irr (Gal L) (gen r) →
  ∃ π' : Cusp L (Fin n), DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι e μ r π' ∧ (∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P) ∧
    (e = AutomorphyLifting.E.hf n → ∀ (P : Ideal Zb) (hP : P.IsMaximal), Sph π P → UnramifiedWithFrobeniusCharpoly ι K P r (AutomorphyLifting.E.hp π e P hP) →
      UnramifiedWithFrobeniusCharpoly ι L P r (AutomorphyLifting.E.hp π' e P hP))
end ChangeOfWeight.T
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace ChangeOfWeight.NonPolarizedBaseChange

theorem cpow_natPow (a f : ℕ) (s : ℂ) : (((a ^ f : ℕ) : ℕ) : ℂ) ^ s = ((a : ℂ) ^ s) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem hp_pol {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphyLifting.E.hp π e P hP = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)).map
      fun α => (GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2) * α) := by
  simp [AutomorphyLifting.E.hp, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]

theorem hom_gen {H : Subgroup G} {l n : ℕ} [Fact l.Prime] {r : Rep n (Ol l)} (h : IsHom H r) :
    IsHom H (gen r) := fun a ha b hb => by
  simp only [gen, h a ha b hb, map_mul]

theorem frob_up {l n : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {K L : Fld} [NumberField K] [NumberField L]
    (hKL : K ≤ L) {r : Rep n (Ol l)} (hr : IsRep (Gal K) r) {P : Ideal Zb} (hP : P.IsMaximal) {f : ℕ}
    (hq : GaloisComparison.qq L P = GaloisComparison.qq K P ^ f) (s : Multiset ℂ) (e : ℤ)
    (h : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (s.map fun α => (GaloisComparison.qq K P : ℂ) ^ ((e : ℂ) / 2) * α))) :
    PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι L P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol ((s.map (· ^ f)).map fun α => (GaloisComparison.qq L P : ℂ) ^ ((e : ℂ) / 2) * α)) := by
  have := hP
  refine ⟨fun g hg => h.1 g ⟨hg.1, Gal_anti hKL hg.2⟩, fun φ hφ => ?_⟩
  rw [PolarisedDeformation.b6b.charpoly_frobenius_extension_eq_pow hKL (hom_gen hr.1) h hq hφ, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp only [Function.comp_apply, hq, cpow_natPow, mul_pow]

end ChangeOfWeight.NonPolarizedBaseChange
end
end
