import Gln.Results.AllFields.LHomomorphisms.ExamplesCriterion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.Ex
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (Isob dualI twI)
open BaseChangeAndInduction (cjI)
open Transfer.Cosets

theorem toZ (c : SU2) : ∃ τ : ℂˣ, ∀ {K : Fld} [NumberField K] (A : Isob K) {Q : Ideal (𝓞 Qb)}, Q.IsMaximal → ∀ g, characterAt A Q g c = parameterInvariantAtPrime τ Q g A := by
  obtain ⟨b, d, t, hd, rfl⟩ := s_circle.2.1 c
  have n := (s_circle.1 t).2 ⟨d, hd⟩
  have tr (j : ℕ) : (TotallyRealAndCMFunctoriality.symPowerMatrix j (b * d * b⁻¹).val).trace = (TotallyRealAndCMFunctoriality.symPowerMatrix j d.val).trace := by
    let T : SU2 →* LocalLanglandsTheory.Mat (j + 1) := ⟨⟨fun c => TotallyRealAndCMFunctoriality.symPowerMatrix j c.val, TotallyRealAndCMFunctoriality.symPowerMatrix_one j⟩, fun a b => TotallyRealAndCMFunctoriality.symPowerMatrix_mul j a.val b.val⟩
    show (T _).trace = (T d).trace
    rw [map_mul T (b * d), trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  refine ⟨Units.mk0 t (norm_ne_zero_iff.1 (n.trans_ne one_ne_zero)), fun A Q hQ g => (dite_eq_left hQ).trans (.trans ?_
    ((character_eq _ _ (t := Units.mk0 t _) n hd g).trans (Transfer.Finite.Tg_recF_eq_Z A _ hQ g).symm))⟩
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => congrArg₂ (· * ·) rfl (tr a.1.2))

theorem st : PrimeCharacterConditions where
  pt k _ _ hQ := CM.exists_pt k hQ
  max b _ hQ := WeilDeligneTheory.max_smul b hQ
  deg {k} _ v a b := weil.mul (ptV k v) _ a.2 _ b.2
  conj {k} _ A Q g u c hQ hu := by
    obtain ⟨τ, e⟩ := toZ c
    rw [e _ hQ, e _ (WeilDeligneTheory.max_smul _ hQ)]
    exact CM.transportedLocalInvariant_conj (fun v => finiteParameter (ptV k v) A) τ hQ hu g
  off {k} _ A Q g c hQ hg := by
    obtain ⟨τ, e⟩ := toZ c
    rw [e _ hQ]
    exact CM.Tg_eq_zero_of_not_mem_gal (fun v => finiteParameter (ptV k v) A) τ hQ hg
  res {k K} _ _ h A X Q g c hQ b hg := by
    obtain ⟨τ, e⟩ := toZ c
    rw [e _ hQ, e _ hQ]
    exact Transfer.Cosets.res b hQ hg
  ind {k K} _ _ h A X Q g u c hQ b hu := by
    obtain ⟨τ, e⟩ := toZ c
    rw [e _ hQ]
    exact (Transfer.Cosets.ind b hQ ((reps_out (Gal k) (Gal K)).mul_left hu)).trans (Finset.sum_congr rfl fun y _ => (e _ (WeilDeligneTheory.max_smul _ hQ) _).symm)
  mul {k} _ A B Y Q g c hQ p := by
    obtain ⟨τ, e⟩ := toZ c
    obtain ⟨w, u, hu, q⟩ := CM.exists_pt k hQ
    have z (A : Isob k) := (e A hQ g).trans (CM.Tg_eq_Z_conj (fun v => finiteParameter (ptV k v) A) τ hu q g)
    rw [z, z, z]
    exact (congrArg (WeilDeligneTheory.Z _ · τ _) (p.fin w)).trans (z_tenP weil _ _ _ τ _)
  tw {k} _ χ N fd ker := by
    have ct : Continuous χ := cont_fin (N := N) fd ker
    refine ⟨exists_artin_heckeCharacter _root_.ClassFieldsTheory.classFieldTheory_of_reciprocity ct, fun η A v c g a hg => ?_⟩
    obtain ⟨τ, e⟩ := toZ c
    have z (A : Isob k) := (e A (ptV k v).max g).trans (CM.Z_eq_Tg_at_base_prime (fun v => finiteParameter (ptV k v) A) τ v g).symm
    have := Transfer.Z_tw (A := A) ct a 1 v τ g hg
    rw [Quadratic.pow_one', pow_one] at this
    rw [z, z]
    exact this.trans (mul_comm _ _)
  cj {k} _ A θ a v c g ha hg := by
    obtain ⟨τ, e⟩ := toZ c
    have := Transfer.Z_cjI (B := A) θ ha v τ hg
    rw [inv_inv] at this
    rw [e _ (WeilDeligneTheory.max_smul _ (ptV k v).max)]
    exact (e _ (ptV k v).max g).trans ((CM.Z_eq_Tg_at_base_prime (fun v => finiteParameter (ptV k v) (cjI θ A)) τ v g).symm.trans this)
  aut a N := ⟨(Transfer.tr_of N (inv_mem a.2)).e, fun _ => rfl⟩
  members A := by
    obtain ⟨s, π, rfl⟩ := IsobaricReciprocityDirectSums.exists_fam A
    choose π₀ x u e using fun i => ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary (π i).2 (π i).f
    refine ⟨s, fun i => {AutomorphicTensorProduct.cf (π₀ i) (π i).2}, x, fun i => ⟨Pairs.unit (u i), rfl⟩, (Multiset.sum_map_singleton _).symm.trans ((IsobaricReciprocityDirectSums.sum_fam π _).trans ?_)⟩
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrArg (AutomorphicTensorProduct.cf · (π i).2) (e i))

end MainClauses.ArithmeticGeometry.Rest.Ex
