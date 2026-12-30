import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.QuadraticOrderIsogeny
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.KernelOrderDegree
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.AbelianQuotient
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.AmbientScheme
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectsAtPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.Specialisation
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.IsogenyTransport
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.RelationCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.TorsionRigidity
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.EndomorphismDescent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.CoverContext
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.ClopenGenericFibres
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.ChartData
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.TowerProductStructure
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.AdelicLattices.OrdinaryCMPoints
open _root_.ModularityOverCMFields.OrdinaryCMPoints (card_decomp card_tor mem_tor pow_le_of_ker quadraticOrderLift qmap_root_eq qp finrank_adjoinRoot_qp monic_quadraticPoly₂ norm_root_quadraticPoly prime_qp_of_sq_lt_four_mul tor tor_le_of)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel
variable {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ}
theorem specMap_algebraMap_self₂ : spm (algebraMap κ κ) = 𝟙 (Sp κ) := by
  show Spec.map (CommRingCat.ofHom (RingHom.id κ)) = _
  simp
theorem exists_nsmul_eq_point (Y : AbS κ g) {n : ℕ} (hn : n ≠ 0) (x : Y.P κ) : ∃ y : Y.P κ, n • y = x := by
  suffices h : ∀ t : Sp κ ⟶ Sp κ, t = 𝟙 _ → ∀ x : Y.Pt t, ∃ y : Y.Pt t, n • y = x from h _ specMap_algebraMap_self₂ x
  rintro _ rfl x
  exact Crystallinity.AbelianQuotientTangent.exists_div Y hn x
theorem ord_of (Y : AbS κ g) (β ψ : End Y) {n : ℕ} (hn : 0 < n) (h : Hom.comp (End.h ψ) (End.h β) = n • Hom.id Y) :
    Ord Y (fun _ _ _ x => Hom.app (End.h β) _ x = 0) (Y.L.endDegree (End.h β).1) := by
  obtain ⟨a, b, _⟩ := (isogOf_holds κ g Y Y (End.h β) (End.h ψ) n hn h).1
  haveI := a; haveI := b
  exact FiniteSubgroupOrder.ord_ker_deg Y β
theorem tor_fin (K : LocalIsogenyCalculus) (Y : AbS κ g) {l : ℕ} (hl : 0 < l) : Nat.card (tor (Y.P κ) l) ≠ 0 := by
  let β : End Y := l • Hom.id Y
  have ho := ord_of Y β 1 hl (Hom.ext' (Category.comp_id _))
  obtain ⟨d⟩ := (_root_.UnitaryShimuraModels.lieEx_holds κ g Y).1
  have hf := (K.fs κ g Y d _ _ ho).2.1
  have e : {x : Y.P κ // Hom.app (End.h β) _ x = 0} ≃ tor (Y.P κ) l :=
    Equiv.subtypeEquivRight fun x => by rw [mem_tor]; show Hom.app (l • Hom.id Y) _ x = 0 ↔ _; rw [Hom.app_nsmul_id]
  haveI : Finite (tor (Y.P κ) l) := Finite.of_equiv _ e
  exact Nat.card_pos.ne'
theorem cl2 (K : LocalIsogenyCalculus) {X Y : AbS κ g} (f : Hom X Y) (f' : Hom Y X) {n l : ℕ} (hn : 0 < n) (hl : l.Prime)
    (h : Hom.comp f' f = n • Hom.id X) :
    Nat.card {x : X.P κ // l • x = 0} = Nat.card {x : Y.P κ // l • x = 0} := by
  have h2 := (isogOf_holds κ g X Y f f' n hn h).2
  rw [card_tor, card_tor]
  have ha := tor_fin K X hl.pos
  have hb := tor_fin K Y hl.pos
  refine le_antisymm (tor_le_of hl hn ha hb (exists_nsmul_eq_point X hl.ne_zero) (exists_nsmul_eq_point Y hl.ne_zero) (Hom.app f _) (Hom.app f' _) ?_)
    (tor_le_of hl hn hb ha (exists_nsmul_eq_point Y hl.ne_zero) (exists_nsmul_eq_point X hl.ne_zero) (Hom.app f' _) (Hom.app f _) ?_)
  · intro x; rw [← Hom.comp_app, h, Hom.app_nsmul_id]
  · intro x; rw [← Hom.comp_app, h2, Hom.app_nsmul_id]
section cl
variable {O W : Type} [CommRing O] [StarRing O] [Fintype W] (L : SplitPlaceIdempotents O W) (X : AbelianSchemeWithAction O κ g)
theorem card_torsion_eq_prod_card_kernelAt : Nat.card {x : X.X.P κ // L.l • x = 0} = ∏ w, Nat.card {x : X.X.P κ // L.KernelAtPlace w (L.mul X 1) κ x} := by
  rw [card_decomp ((GoodReductionCriterion₂.appHom X.X _).comp X.i) L.l L.e L.e_sum L.e_orth]
  refine Finset.prod_congr rfl fun w _ => Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  show _ ↔ Hom.app (L.l ^ 1 • Hom.id X.X) _ x = 0 ∧ L.IsPrimaryPoint X w x
  rw [Hom.app_nsmul_id, pow_one]
  rfl
theorem cl1 (hl : L.l.Prime) (e : W → ℕ) (he : ∀ w, e w ≤ Rank.r) (hc : ∀ w, Nat.card {x : X.X.P κ // L.KernelAtPlace w (L.mul X 1) κ x} = L.l ^ e w)
    (hg : Fintype.card W * Rank.r = g) : Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ (∑ w, e w) ∧ ∑ w, e w ≤ g ∧
      ((∀ w, L.IsOrdinaryAtPlace₂ w X) ↔ Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ g) := by
  have h1 : Nat.card {x : X.X.P κ // L.l • x = 0} = L.l ^ (∑ w, e w) := by
    rw [card_torsion_eq_prod_card_kernelAt, Finset.prod_congr rfl fun w _ => hc w, Finset.prod_pow_eq_pow_sum]
  have h2 : ∑ _w : W, Rank.r = g := by simp [← hg]
  have inj := Nat.pow_right_injective hl.two_le
  refine ⟨h1, h2 ▸ Finset.sum_le_sum fun w _ => he w, ?_⟩
  rw [h1]
  have key := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := e) (g := fun _ => Rank.r) fun w _ => he w
  rw [h2] at key
  constructor
  · intro ho
    refine congrArg _ (key.2 fun w _ => inj ?_)
    show L.l ^ e w = L.l ^ Rank.r
    rw [← hc w]; exact ho w
  · intro h w
    have := key.1 (inj h) w (Finset.mem_univ w)
    show Nat.card _ = _
    rw [hc w, this]
end cl
theorem tan_zero (X : AbS κ g) (β : End X) (d : X.Lie) (μ : κ) (hμ : μ ≠ 0)
    (hD : Lie.IsDifferentialOf d d (End.h β) (μ • LinearMap.id)) (v : d.V)
    (hv : IwahoriModel.TanIn d (fun _ _ _ x => Hom.app (End.h β) _ x = 0) v) : v = 0 := by
  have h : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps]; simp
  have h1 : Hom.app (End.h β) (spm (algebraMap κ (DualNumber κ))) (d.τ (DualNumber κ) _ h
      (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ v)) = 0 := hv h
  rw [hD] at h1
  let f : DualNumber κ →+ κ := (TrivSqZeroExt.sndHom κ κ).toAddMonoidHom
  have hinj := _root_.UnitaryShimuraModels.FiniteAlgebraDimension.tangentPointHom_injective d _ h ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ f
    (fun c t => by simp [f, Algebra.algebraMap_eq_smul_one]) (by simp [f])
  have h2 : μ • v = 0 := hinj (by
    show d.τ (DualNumber κ) _ h (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ (μ • v)) = _
    rw [map_zero]; exact h1)
  exact (smul_eq_zero.1 h2).resolve_left hμ
theorem alg_int_eq {S : Type} [CommRing S] (i j : Algebra ℤ S) : i = j := Algebra.algebra_ext i j fun r => by
  rw [eq_intCast (@algebraMap ℤ S _ _ i) r, eq_intCast (@algebraMap ℤ S _ _ j) r]
theorem norm_eq {S : Type} [CommRing S] (i j : Algebra ℤ S) (z : S) (N : ℤ) (h : @Algebra.norm ℤ S _ _ i z = N) :
    @Algebra.norm ℤ S _ _ j z = N := by
  obtain rfl := alg_int_eq i j; exact h
theorem zero_lt_of (a N : ℤ) (h : a ^ 2 < 4 * N) : 0 < N := by nlinarith [sq_nonneg a]
theorem cl3 (K : LocalIsogenyCalculus) (X : AbS κ g) (β : End X) (a N : ℤ) (d : X.Lie) (μ : κ) {l ρ : ℕ} (hl : l.Prime)
    (hq : β * β - a • β + N • 1 = 0) (ha : a ^ 2 < 4 * N) (hlN : (l : ℤ) ∣ N) (hμ : μ ≠ 0)
    (hD : Lie.IsDifferentialOf d d (End.h β) (μ • LinearMap.id)) (hρ : Nat.card {x : X.P κ // l • x = 0} = l ^ ρ) (hρg : ρ ≤ g) :
    Nat.card {x : X.P κ // l • x = 0} = l ^ g := by
  have hN := zero_lt_of a N ha
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN.le
  have hn : 0 < n := by exact_mod_cast hN
  let ψ : End X := a • 1 - β
  have hψ : ψ * β = (n : ℤ) • 1 := by
    have e : ψ * β = a • β - β * β := by simp [ψ, sub_mul]
    rw [e]
    calc a • β - β * β = -(β * β - a • β + (n : ℤ) • 1) + (n : ℤ) • 1 := by abel
      _ = (n : ℤ) • 1 := by rw [hq]; simp
  have hc : Hom.comp (End.h ψ) (End.h β) = n • Hom.id X := by
    have : (ψ * β : End X) = n • (1 : End X) := by rw [hψ]; simp
    exact this
  have ho := ord_of X β ψ hn hc
  haveI := AdjoinRoot.isDomain_of_prime (prime_qp_of_sq_lt_four_mul ha)
  haveI := (monic_quadraticPoly₂ a (n : ℤ)).free_adjoinRoot
  haveI := (monic_quadraticPoly₂ a (n : ℤ)).finite_adjoinRoot
  have hdeg := degCen_holds (AdjoinRoot (qp a (n : ℤ))) κ g X (quadraticOrderLift a n β hq) (AdjoinRoot.root _)
  rw [qmap_root_eq, finrank_adjoinRoot_qp, norm_eq _ _ _ _ (norm_root_quadraticPoly ha), Int.natAbs_natCast] at hdeg
  have hdeg' : X.L.endDegree (End.h β).1 = n ^ g := by
    refine Nat.pow_left_injective (n := 2) (by norm_num) ?_
    show _ ^ 2 = (n ^ g) ^ 2
    rw [hdeg, ← pow_mul, mul_comm]
  have hgrp : PointSubfunctor.IsGrp (X := X) (fun _ _ _ x => Hom.app (End.h β) _ x = 0) := fun T _ _ =>
    ⟨map_zero _, fun x y hx hy => (map_sub (Hom.app (End.h β) _) x y).trans (by
      rw [show Hom.app (End.h β) _ x = 0 from hx, show Hom.app (End.h β) _ y = 0 from hy, sub_zero])⟩
  have hcard := ((K.fs κ g X d _ _ ho).2.2.2.1 hgrp).2 (tan_zero X β d μ hμ hD)
  rw [hdeg'] at hcard
  let H : AddSubgroup (X.P κ) := (Hom.app (End.h β) (spm (algebraMap κ κ))).ker
  have hH : Nat.card H = n ^ g := by
    rw [← hcard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => AddMonoidHom.mem_ker)
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' l hl.ne_one
  have hv : 0 < v := by
    rcases Nat.eq_zero_or_pos v with rfl | h
    · exact absurd (by simpa using Int.natCast_dvd_natCast.1 hlN) hm
    · exact h
  have h1 := tor_fin K X hl.pos
  have hk : ∀ x ∈ H, (l ^ v * m) • x = 0 := fun x hx => by
    rw [← Hom.app_nsmul_id, ← hc, Hom.comp_app, AddMonoidHom.mem_ker.1 hx, map_zero]
  have hle := pow_le_of_ker hl hm h1 H hH (Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero l)) hk
  rw [← card_tor, hρ, ← pow_mul] at hle
  have h2 := (Nat.pow_le_pow_iff_right hl.one_lt).1 hle
  have h3 : g ≤ ρ := Nat.le_of_mul_le_mul_right h2 hv
  rw [hρ, le_antisymm hρg h3]
end IwahoriModel.AdelicLattices.OrdinaryCMPoints
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.AdelicLattices.OrdinaryCMPoints
theorem ordinaryCMPoints_of_localIsogenyCalculus (K : LocalIsogenyCalculus) (nc : NilCalc) : OrdinaryCMPoints₂ := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl X hRk hW
  choose e he hc using fun w => (nc O W L g κ hl w X hRk).2.2.1
  obtain ⟨c1, c2, c3⟩ := cl1 L X L.prime e he hc hW
  exact ⟨c3, fun Y f f' n hn h => cl2 K f f' hn L.prime h, fun β a N d μ hq ha hd hμ hD =>
    c3.2 (cl3 K X.X β a N d μ L.prime hq ha hd hμ hD c1 c2)⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.AdelicLattices.AlgebraicValuationSubring
open _root_.ModularityOverCMFields.AlgebraicValuationSubring (ValuationSubringInter isDiscreteValuationRing_Ar jr)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.IwahoriModel.SG

theorem isAlgebraic_subring_of_isAlgebraic_rat {Ω : Type} [Field Ω] [CharZero Ω] (A : Subring Ω) (h : Algebra.IsAlgebraic ℚ Ω) : Algebra.IsAlgebraic A Ω := by
  have h₀ : Algebra.IsAlgebraic ℤ Ω := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := Ω)).mpr h
  exact Algebra.IsAlgebraic.extendScalars (R := ℤ) (S := A) (A := Ω) (fun _ _ h => by simpa using h)

def liftToIntersectionRing {Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {F : IntermediateField ℚ Ω} {T : Type} [CommRing T]
    (ρ : T →+* 𝒪) (h : ∀ x, (ρ x : Ω) ∈ F) : T →+* ↥(ValuationSubringInter 𝒪 F) :=
  (𝒪.subtype.comp ρ).codRestrict (ValuationSubringInter 𝒪 F) fun x => Subring.mem_inf.mpr ⟨(ρ x).2, h x⟩

theorem inclusion_comp_liftToIntersectionRing {Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} {F : IntermediateField ℚ Ω} {T : Type} [CommRing T]
    (ρ : T →+* 𝒪) (h : ∀ x, (ρ x : Ω) ∈ F) : (jr 𝒪 F).comp (liftToIntersectionRing ρ h) = ρ :=
  RingHom.ext fun _ => Subtype.ext rfl

end IwahoriModel.AdelicLattices.AlgebraicValuationSubring

theorem IwahoriModel.SG.isogenyReductionAlgebraicModels_of_commonRing (hO : IwahoriModel.SG.IsogenyAttachedCharZero) (hT : IwahoriModel.SG.IsogenyReductionCommonRing) (_hS : IwahoriModel.SG.SpecializationMapOntoTorsion) (ob : IwahoriModel.SG.ObjectBaseChange₂) (_K : IwahoriModel.LocalIsogenyCalculus) : IwahoriModel.SG.IsogenyReductionAlgebraicModels := by
  intro k _ _ D L j E _ _ u lw Ω _ _ _ s 𝒪 T T' _ _ ρ ρ' t p p' M M' δ r halg hl hρ hρ' ht ht0 hrel hbnd
  obtain ⟨⟨φ, -, hφ⟩, -⟩ := hO k D L j E u lw Ω s p p' δ r hrel hbnd
  obtain ⟨K₁, f₁, m₁⟩ := hρ
  obtain ⟨K₂, f₂, m₂⟩ := hρ'
  have fF : FiniteDimensional ℚ ↥(K₁ ⊔ K₂) := IntermediateField.finiteDimensional_sup K₁ K₂
  obtain ⟨F, fF, n₁, n₂⟩ : ∃ F : IntermediateField ℚ Ω, FiniteDimensional ℚ F ∧ (∀ x, (ρ x : Ω) ∈ F) ∧ ∀ x, (ρ' x : Ω) ∈ F :=
    ⟨K₁ ⊔ K₂, fF, fun x => (le_sup_left : K₁ ≤ K₁ ⊔ K₂) (m₁ x), fun x => (le_sup_right : K₂ ≤ K₁ ⊔ K₂) (m₂ x)⟩
  have hd : IsDiscreteValuationRing ↥(ModularityOverCMFields.AlgebraicValuationSubring.ValuationSubringInter 𝒪 F) := ModularityOverCMFields.AlgebraicValuationSubring.isDiscreteValuationRing_Ar 𝒪 F L.l L.prime.ne_zero hl
  have hal := IwahoriModel.AdelicLattices.AlgebraicValuationSubring.isAlgebraic_subring_of_isAlgebraic_rat (ModularityOverCMFields.AlgebraicValuationSubring.ValuationSubringInter 𝒪 F) halg
  obtain ⟨u₀, g₀, b₀⟩ := (ob k D T _ (IwahoriModel.AdelicLattices.AlgebraicValuationSubring.liftToIntersectionRing ρ n₁)).2.1 t M.u
  obtain ⟨u₀', g₀', b₀'⟩ := (ob k D T' _ (IwahoriModel.AdelicLattices.AlgebraicValuationSubring.liftToIntersectionRing ρ' n₂)).2.1 t M'.u
  let N := IwahoriModel.AdelicLattices.AlgebraicValuationSubring.push M (ModularityOverCMFields.AlgebraicValuationSubring.jr 𝒪 F) _ (IwahoriModel.AdelicLattices.AlgebraicValuationSubring.inclusion_comp_liftToIntersectionRing ρ n₁) u₀ g₀ b₀
  let N' := IwahoriModel.AdelicLattices.AlgebraicValuationSubring.push M' (ModularityOverCMFields.AlgebraicValuationSubring.jr 𝒪 F) _ (IwahoriModel.AdelicLattices.AlgebraicValuationSubring.inclusion_comp_liftToIntersectionRing ρ' n₂) u₀' g₀' b₀'
  obtain ⟨O', hdv, ι', hle, hunit, hc, hext⟩ := _root_.UnitaryShimuraModels.homExt_of_bcEx _root_.UnitaryShimuraModels.bcEx_holds ↥(ModularityOverCMFields.AlgebraicValuationSubring.ValuationSubringInter 𝒪 F) Ω 𝒪 (ModularityOverCMFields.AlgebraicValuationSubring.jr 𝒪 F) rfl
    D.g D.g N.u.X N'.u.X p.X p'.X N.gA N'.gA N.bc N'.bc φ
  let j₁ : O' →+* 𝒪 := O'.subtype.codRestrict 𝒪.toSubring (fun x => hle x.2)
  have e₁ : j₁.comp ι' = ModularityOverCMFields.AlgebraicValuationSubring.jr 𝒪 F := RingHom.ext fun x => Subtype.ext (congrArg (fun f : _ →+* Ω => f x) hc)
  have hj₁ : Function.Injective j₁ := fun a b h => Subtype.ext (congrArg (fun y : 𝒪 => (y : Ω)) h)
  have : IsLocalHom j₁ := ⟨fun a ha => (hunit a).2 ((ValuationSubring.valuation_eq_one_iff 𝒪 (j₁ a)).mp ha)⟩
  obtain ⟨u₁, g₁, b₁⟩ := (ob k D _ _ ι').2.1 t N.u
  obtain ⟨u₁', g₁', b₁'⟩ := (ob k D _ _ ι').2.1 t N'.u
  let P := IwahoriModel.AdelicLattices.AlgebraicValuationSubring.push N j₁ ι' e₁ u₁ g₁ b₁
  let P' := IwahoriModel.AdelicLattices.AlgebraicValuationSubring.push N' j₁ ι' e₁ u₁' g₁' b₁'
  obtain ⟨φ₁, hm⟩ := hext P.u.X P'.u.X g₁ g₁' P.gA P'.gA b₁.1 b₁'.1 P.bc P'.bc
    (IwahoriModel.AdelicLattices.AlgebraicValuationSubring.push_genericMap_comp N j₁ ι' e₁ u₁ g₁ b₁) (IwahoriModel.AdelicLattices.AlgebraicValuationSubring.push_genericMap_comp N' j₁ ι' e₁ u₁' g₁' b₁')
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds O' _ ((residue 𝒪).comp j₁) D.g D.g P.u.X P.v.X P.gv P'.u.X P'.v.X P'.gv P.bcv.1 P'.bcv.1
  have IT := hT k D L j E u lw Ω s 𝒪 O' j₁ t p p' P P' δ r φ φ₁ (b φ₁) hj₁ ht ht0 hrel hbnd hφ hm (hb φ₁).1
  exact ⟨b φ₁, IT.1, IT.2.2⟩

end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel.LocDone
theorem ordinaryCMPoints_holds : OrdinaryCMPoints₂ := ordinaryCMPoints_of_localIsogenyCalculus localIsogenyCalculus_holds nilCalc
theorem isogenyAttachedCharZero_holds : SG.IsogenyAttachedCharZero := SG.integralIsogeny_of_localIsogenyCalculus localIsogenyCalculus_holds SG.Done.relCalc
theorem typeIsogenyFromLattice_holds : SG.TypeIsogenyFromLattice := SG.typeIsogenyFromLattice_of_localIsogenyCalculus localIsogenyCalculus_holds polOf SG.Done.relCalc SG.Done.act latticesOfHeckeType_holds
theorem specializationMapSurjective_holds₃ : SG.SpecializationMapOntoTorsion := SG.specializationMapSurjective_holds
theorem isogenyReductionCommonRing_holds : SG.IsogenyReductionCommonRing := SG.isogenyReductionCommonRing_of_charZero localIsogenyCalculus_holds polOf isogenyAttachedCharZero_holds
theorem isogenyReductionAlgebraicModels_holds : SG.IsogenyReductionAlgebraicModels := SG.isogenyReductionAlgebraicModels_of_commonRing isogenyAttachedCharZero_holds isogenyReductionCommonRing_holds specializationMapSurjective_holds₃ SG.Done.object_baseChange_holds localIsogenyCalculus_holds
end IwahoriModel.LocDone
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.AttachedIsogenyUniqueness
open _root_.IwahoriModel.AdelicLattices.LevelSubgroupIntegrality _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp orderActionOnPoints)
open _root_.IwahoriModel.SG.Lvc _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {L : SplitPlaceIdempotents D.O D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

theorem exists_mem_level_rel_of_mid {i : Lev D} {p p' : InfiniteLevelPoint D s} {α : Hom p.X p'.X} (h : IwahoriModel.SG.Lvc.Mid i p p' α) :
    ∃ a ∈ i.K, Rel a p p' ∧ ∀ y, Hom.app α _ (p.μ.η (a • y)) = p'.μ.η y := by
  obtain ⟨hα, l, q, a1, a2⟩ := h
  have q' : cl _ (invertible_tensorPower p.inv i.t) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) i.t) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, ← map_nsmul, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (_root_.UnitaryShimuraModels.Lvc.W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (_root_.UnitaryShimuraModels.Lvc.W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm (t_pos i) ε (t1 hy e) (t1 hy' e') (_root_.UnitaryShimuraModels.Lvc.W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have fix : ∀ y, Hom.app α _ (p.μ.η y) = p'.μ.η y → δ • y - y ∈ D.Λ := fun y e =>
    (Submodule.Quotient.eq _).1 ((d2 y).trans ((hA y y).2 e))
  refine ⟨δ, ⟨d1, fun j => fix _ (a1 j), fun j => fix _ (a2 j)⟩, ⟨1, i.t, i.t, α, one_pos, t_pos i, t_pos i, l, ?_,
    fun y => ?_⟩, fun y => (hA _ _).1 (d2 y).symm⟩
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
  · rw [one_smul]; exact (hA _ _).1 (d2 y).symm


omit [IsAlgClosed Ω] [CharZero Ω] in
theorem mid_of {i : Lev D} {p q : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω} {θ : Hom p.X u.X} {ϑ : Hom q.X u.X}
    {ϑi : Hom u.X q.X} (hθ : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i p u θ) (hϑ : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy i q u ϑ) (k1 : Hom.comp ϑi ϑ = Hom.id _)
    (k2 : Hom.comp ϑ ϑi = Hom.id _) : IwahoriModel.SG.Lvc.Mid i p q (Hom.comp ϑi θ) := by
  have idm : Hom.m (Hom.id u.X) = 𝟙 _ := rfl
  have idm' : Hom.m (Hom.id q.X) = 𝟙 _ := rfl
  haveI : IsIso (Hom.m θ) := hθ.1
  haveI : IsIso (Hom.m ϑi) := ⟨⟨Hom.m ϑ, by rw [← Hom.comp_m, k2, idm], by rw [← Hom.comp_m, k1, idm']⟩⟩
  have hp : pbc (Hom.m θ) (cl u.u.pol u.u.pol_isInvertible) = i.t • cl p.L p.inv :=
    ((lIso_pb_iff_pbc_cl_eq u.u.pol_isInvertible (invertible_tensorPower p.inv _)).1 hθ.2.2.1).trans (cl_tensorPower p.inv _ _)
  have hq : pbc (Hom.m ϑ) (cl u.u.pol u.u.pol_isInvertible) = i.t • cl q.L q.inv :=
    ((lIso_pb_iff_pbc_cl_eq u.u.pol_isInvertible (invertible_tensorPower q.inv _)).1 hϑ.2.2.1).trans (cl_tensorPower q.inv _ _)
  have lv : ∀ y0 (P : u.X.Pt (𝟙 _)), (p.μ.η y0).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1 →
      (q.μ.η y0).1 ≫ Hom.m ϑ = spm (algebraMap Ω Ω) ≫ P.1 → Hom.app (Hom.comp ϑi θ) _ (p.μ.η y0) = q.μ.η y0 :=
    fun y0 P h1 h2 => by
      have e : Hom.app θ _ (p.μ.η y0) = Hom.app ϑ _ (q.μ.η y0) :=
        Subtype.ext (by rw [Hom.app_val, Hom.app_val, h1, h2])
      rw [Hom.comp_app, e, ← Hom.comp_app, k1, app_id]
  refine ⟨by rw [Hom.comp_m]; infer_instance, orderLinear_comp (A := p.toPObj.ob) (B := toAbelianSchemeWithAction u) (C := q.toPObj.ob)
    hθ.2.1 (orderLinear_inverse₂ hϑ.2.1 k1 k2), ?_, fun j => lv _ _ (hθ.2.2.2.1 j) (hϑ.2.2.2.1 j),
    fun r => lv _ _ (hθ.2.2.2.2 r) (hϑ.2.2.2.2 r)⟩
  rw [← hq, Hom.comp_m, picPullback_comp, Category.assoc, ← Hom.comp_m, k2, idm, Category.comp_id, hp]

theorem app_sub' {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (f f' : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R)
    (x : X.Pt t) : Hom.app (f - f') t x = Hom.app f t x - Hom.app f' t x := by
  show Pt.res Y x.1 x.2 ((f - f' : Hom X Y) : Y.Pt X.f) = _
  rw [AddSubgroup.coe_sub, map_sub]; rfl
theorem smul_rat (γ : D.G) (c : ℚ) (z : D.V) : γ • c • z = c • γ • z :=
  map_rat_smul (DistribSMul.toAddMonoidHom D.V γ) c z

theorem attached_isogeny_eq_iff (hRC : RelCalc) (i : Lev D) (p p' q q' : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω) (φ φ' : Hom u.X u'.X)
    (δ δ' : D.G) (hr : Rel δ p p') (hr' : Rel δ' q q') (hA : IsAttachedIsogeny L.l δ p p' u u' φ)
    (hA' : IsAttachedIsogeny L.l δ' q q' u u' φ') : φ = φ' ↔ ∃ a ∈ i.K, Rel a p q ∧ δ⁻¹ * a * δ' ∈ i.K := by
  unfold RelCalc at hRC
  have R := hRC k D Ω s
  obtain ⟨θ, θ', hθ, hθ', hφ⟩ := hA
  obtain ⟨ϑ, ϑ', hϑ, hϑ', hφ'⟩ := hA'
  obtain ⟨θi, i1, i2⟩ := inv_ex θ hθ.1
  obtain ⟨ϑi, k1, k2⟩ := inv_ex ϑ hϑ.1
  obtain ⟨ϑi', l1, l2⟩ := inv_ex ϑ' hϑ'.1
  obtain ⟨a, haK, hra, ha⟩ := exists_mem_level_rel_of_mid (mid_of hθ hϑ k1 k2)
  obtain ⟨b, hbK, hrb, hb⟩ := exists_mem_level_rel_of_mid (mid_of hθ' hϑ' l1 l2)
  have X : ∀ z, Hom.app ϑi' _ (Hom.app φ _ (Hom.app θ _ (p.μ.η z))) = q'.μ.η (b⁻¹ • L.l • δ⁻¹ • z) := fun z => by
    have h1 := hφ (δ⁻¹ • z); rw [smul_inv_smul] at h1
    have h2 := hb (b⁻¹ • L.l • δ⁻¹ • z); rw [smul_inv_smul, Hom.comp_app] at h2
    rw [h1, h2]
  have Y : ∀ z, Hom.app ϑi' _ (Hom.app φ' _ (Hom.app θ _ (p.μ.η z))) = q'.μ.η (L.l • δ'⁻¹ • a⁻¹ • z) := fun z => by
    have h0 : Hom.app θ _ (p.μ.η z) = Hom.app ϑ _ (q.μ.η (a⁻¹ • z)) := by
      have := ha (a⁻¹ • z); rw [smul_inv_smul, Hom.comp_app] at this
      rw [← this, ← Hom.comp_app ϑ ϑi, k2, app_id]
    have h1 := hφ' (δ'⁻¹ • a⁻¹ • z); rw [smul_inv_smul] at h1
    rw [h0, h1, ← Hom.comp_app ϑi' ϑ', l1, app_id]
  have key : δ⁻¹ * a * δ' = b ↔ ∀ z, b⁻¹ • L.l • δ⁻¹ • z - L.l • δ'⁻¹ • a⁻¹ • z ∈ D.Λ := by
    constructor
    · intro h z
      have e : b⁻¹ * δ⁻¹ = δ'⁻¹ * a⁻¹ := by rw [← h]; group
      rw [sc', ← mul_smul, e, mul_smul, sub_self]; exact Submodule.zero_mem _
    · intro h
      have hl0 : L.l ≠ 0 := L.prime.ne_zero
      have h' : ∀ z, (b⁻¹ * δ⁻¹) • z - (δ'⁻¹ * a⁻¹) • z ∈ D.Λ := fun z => by
        have := h ((L.l : ℚ)⁻¹ • z)
        rwa [smul_rat δ⁻¹, nsmul_inv' _ hl0, smul_rat a⁻¹, smul_rat δ'⁻¹, nsmul_inv' _ hl0, ← mul_smul,
          ← mul_smul] at this
      have e := D.G_faith ((b⁻¹ * δ⁻¹) * (δ'⁻¹ * a⁻¹)⁻¹) fun w => by
        have := h' ((δ'⁻¹ * a⁻¹)⁻¹ • w)
        rwa [smul_inv_smul, ← mul_smul] at this
      have e' := congrArg (·⁻¹) (mul_inv_eq_one.1 e)
      simp only [_root_.mul_inv_rev, inv_inv] at e'
      calc δ⁻¹ * a * δ' = δ⁻¹ * (a * δ') := by group
        _ = δ⁻¹ * (δ * b) := by rw [← e']
        _ = b := by group
  constructor
  · rintro rfl
    refine ⟨a, haK, hra, ?_⟩
    rw [key.2 fun z => (q'.μ.ker _).1 (by rw [map_sub, ← X, ← Y, sub_self])]; exact hbK
  · rintro ⟨a₁, ha₁, hra₁, hk⟩
    have e1 : a⁻¹ * a₁ = 1 := R.2.2.2.2.2 i _ q (i.K.mul_mem (i.K.inv_mem haK) ha₁) (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ hra) hra₁)
    have ea : a = a₁ := inv_mul_eq_one.1 e1
    have hk' : δ⁻¹ * a * δ' ∈ i.K := by rw [ea]; exact hk
    have rk : Rel (δ⁻¹ * a * δ') p' q' := R.2.1 _ _ _ _ _ (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ hr) hra) hr'
    have e2 : b⁻¹ * (δ⁻¹ * a * δ') = 1 :=
      R.2.2.2.2.2 i _ q' (i.K.mul_mem (i.K.inv_mem hbK) hk') (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ hrb) rk)
    have hz := key.1 (inv_mul_eq_one.1 e2).symm
    have h0 : Hom.comp (Hom.comp ϑi' φ) θ - Hom.comp (Hom.comp ϑi' φ') θ = 0 := by
      refine _root_.UnitaryShimuraModels.AbelianSchemeRigidity.rigid_tor Ω _ _ _ _ _ 2 Nat.prime_two two_ne_zero fun n x hx => ?_
      obtain ⟨z, rfl⟩ := p.μ.surj x (2 ^ n) (pow_pos two_pos n) hx
      rw [app_sub', Hom.comp_app, Hom.comp_app, Hom.comp_app, Hom.comp_app, X, Y, ← map_sub]
      exact (q'.μ.ker _).2 (hz z)
    have h1 := congrArg (fun f => Hom.comp ϑ' (Hom.comp f θi)) (sub_eq_zero.1 h0)
    simp only [Hom.comp_assoc, i2, Hom.comp_id] at h1
    simpa only [← Hom.comp_assoc, l2, Hom.id_comp] using h1
end IwahoriModel.AttachedIsogenyUniqueness
namespace IwahoriModel.LocDone
open _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence

theorem isogenyDictionary_of_calculus (K : IwahoriModel.LocalIsogenyCalculus) (hL : IwahoriModel.LatticesOfHeckeType) (hO : IwahoriModel.SG.IsogenyAttachedCharZero) (hT : IwahoriModel.SG.TypeIsogenyFromLattice) (hRC : IwahoriModel.SG.RelCalc)
    (hLC : IwahoriModel.SG.LevelStructureCalculus) : IwahoriModel.IsogenyCorrespondence.IsogenyLatticeDictionary := by
  unfold IsogenyLatticeDictionary
  intro k _ _ D i L w E _ _ v lw Ω _ _ _ s j hn _ hm hdis _ hj4
  exact ⟨IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.inc_mem_level_iff lw i hn hm, fun a ha => IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.exists_local_component_commute lw i a ha,
    fun p p' u u' δ hδ hr hu hu' => IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.exists_attached_isogeny hL hO lw i hj4 p p' u u' δ hδ hr hu hu',
    fun p p' u u' φ δ hδ hr hA => IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.tyL_of_attached K hL hO lw i hj4 hn hm p p' u u' φ δ hδ hr hA,
    fun p u u' φ hu hadm hty => IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.exists_attached_of_tyL K hL hT hLC lw i hj4 hn hm hdis p u u' φ hu hadm hty,
    fun p p' q q' u u' φ φ' δ δ' hr hr' hA hA' =>
      IwahoriModel.AttachedIsogenyUniqueness.attached_isogeny_eq_iff hRC i p p' q q' u u' φ φ' δ δ' hr hr' hA hA'⟩
theorem dict : IwahoriModel.IsogenyCorrespondence.IsogenyLatticeDictionary := isogenyDictionary_of_calculus localIsogenyCalculus_holds latticesOfHeckeType_holds isogenyAttachedCharZero_holds typeIsogenyFromLattice_holds IwahoriModel.SG.Done.relCalc IwahoriModel.SG.Done.levelStructureCalculus_holds
end IwahoriModel.LocDone
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace IwahoriModel.ModuliPoints.EndomorphismCMEquation
open _root_.DerivedPatching.EndomorphismCMEquation (HasQuadraticEndScalarDifferential base quadraticEndScalarDifferential_descends ce_baseChange chart exists_section fac ftype noeth specMap_comp₂₅ specMap_injective₁₁)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R T : Type} [CommRing R] [CommRing T]
theorem cmEquation_comp_iff {T' : Type} [CommRing T'] (j : D.I) (m : ℕ) (σ : T →+* T') (s : 𝓞 k →+* T) (X : AbS T' D.g) :
    CMe D j m (σ.comp s) X ↔ HasQuadraticEndScalarDifferential ((m : ℤ) * D.t₀) ((m : ℤ) ^ 2 * D.m₀) (σ ((m : T) * s (D.τ j (D.a : D.O)))) X := by
  rw [map_mul, map_natCast]; rfl
theorem step [IsNoetherianRing T] {K : Type} [Field K] (S : Mod i R) (sT : R →+* T) (τ : T →+* K) (s₀ : 𝓞 k →+* R)
    (u : NaiveModuliObject i T) (o : NaiveModuliObject i K) (j : D.I) (m : ℕ) (hpt : S.pt (τ.comp sT) o = spm τ ≫ S.pt sT u)
    (hc : CMe D j m ((τ.comp sT).comp s₀) o.X) :
    ∃ (B₁ : Subring K) (t : T →+* B₁) (uB : NaiveModuliObject i B₁), t.FiniteType ∧ B₁.subtype.comp t = τ ∧
      S.pt (t.comp sT) uB = spm t ≫ S.pt sT u ∧ ∀ (κ : Type) [Field κ] (ρ : B₁ →+* κ) (v : NaiveModuliObject i κ),
        S.pt (ρ.comp (t.comp sT)) v = spm ρ ≫ S.pt (t.comp sT) uB → CMe D j m ((ρ.comp (t.comp sT)).comp s₀) v.X := by
  obtain ⟨a, ha⟩ := Hf.LevelBaseChange.of_pt Done.object_baseChange_holds S sT u o hpt
  obtain ⟨hs⟩ := _root_.UnitaryShimuraModels.Hf.exists_homScheme u.X u.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ u.u.pol_isInvertible
    u.u.pol_veryAmple
  rw [RingHom.comp_assoc, cmEquation_comp_iff] at hc
  obtain ⟨B₁, t, ft, hι, hH⟩ := quadraticEndScalarDifferential_descends hs τ ha.bc hc
  obtain ⟨uB, gB, hB⟩ := (Done.object_baseChange_holds k D T B₁ t).1 i u
  refine ⟨B₁, t, uB, ft, hι, S.pt_bc sT t u uB gB hB, fun κ _ ρ v hv => ?_⟩
  obtain ⟨b, hb⟩ := Hf.LevelBaseChange.of_pt Done.object_baseChange_holds S (t.comp sT) uB v hv
  have h3 := ce_baseChange hb.bc (hH uB.X gB hB.1)
  have h4 := (cmEquation_comp_iff j m (ρ.comp t) (sT.comp s₀) v.X).2 h3
  exact h4
end IwahoriModel.ModuliPoints.EndomorphismCMEquation
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.DerivedPatching.EndomorphismCMEquation (HasQuadraticEndScalarDifferential base quadraticEndScalarDifferential_descends ce_baseChange chart exists_section fac ftype noeth specMap_comp₂₅ specMap_injective₁₁)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.IwahoriModel.ModuliPoints.EndomorphismCMEquation
theorem cmSpread : CMSpread := by
  intro k _ _ D i R _ _ s₀ S K _ ψ x o j m hx hc
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  haveI : LocallyOfFiniteType S.π := (HeckeLevelMaps.locallyOfFiniteType_and_isSeparated_of_qProj S.qp).1
  haveI := S.cl
  obtain ⟨T, _, fs, _, hr, -⟩ := chart (x (closedPoint K)) Set.univ isOpen_univ trivial
  obtain ⟨tK, htK⟩ := fac fs x hr
  obtain ⟨sT, hsT⟩ := base (fs ≫ S.f)
  have ftT := ftype fs S.f sT hsT
  haveI := noeth sT ftT
  have hxf : x ≫ S.f = spm ψ := by
    show x ≫ S.c ≫ S.π = _
    rw [← Category.assoc, hx, S.pt_over]
  have hψ : tK.comp sT = ψ := specMap_injective₁₁ (by rw [specMap_comp₂₅, hsT, ← Category.assoc, htK, hxf])
  subst hψ
  obtain ⟨u, hu⟩ := S.pt_surj sT (fs ≫ S.c) (by rw [Category.assoc, hsT])
  have hpt : S.pt (tK.comp sT) o = spm tK ≫ S.pt sT u := by rw [hu, ← Category.assoc, htK, hx]
  obtain ⟨B₁, t, uB, ft, hι, hptB, hall⟩ := step S.toMod sT tK s₀ u o j m hpt hc
  refine ⟨B₁, inferInstance, ?_, B₁.subtype, t.comp sT, spm t ≫ fs, ?_, ?_, ?_, fun κ _ ρ v hv => ?_⟩
  · have h1 := (ft.comp ftT).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType ℤ R))
    rw [show (t.comp sT).comp (algebraMap ℤ R) = algebraMap ℤ B₁ from RingHom.ext_int _ _] at h1
    exact RingHom.finiteType_algebraMap.1 h1
  · rw [← RingHom.comp_assoc, hι]
  · rw [← Category.assoc, ← specMap_comp₂₅, hι, htK]
  · rw [Category.assoc, ← hsT, specMap_comp₂₅]
  · refine hall κ ρ v ?_
    rw [hptB, hu, ← hv]; simp only [Category.assoc]
theorem cmDown : CMDown := by
  intro k _ _ D i R _ _ s₀ S K K' _ _ _ ψ σ H Z h a hp U hU hne
  obtain ⟨x, hxU⟩ := hne
  haveI : LocallyOfFiniteType S.π := (HeckeLevelMaps.locallyOfFiniteType_and_isSeparated_of_qProj S.qp).1
  haveI := S.cl
  haveI : LocallyOfFiniteType h := MorphismProperty.of_isPullback hp inferInstance
  have hpb : IsPullback (pullback.fst h (spm σ) ≫ a) (pullback.snd h (spm σ)) S.f (spm (σ.comp ψ)) := by
    rw [specMap_comp₂₅]; exact (IsPullback.of_hasPullback h (spm σ)).paste_horiz hp
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := h) (g := spm σ) x (closedPoint K')
    (Subsingleton.elim _ _)
  obtain ⟨z', o', j, m, e1, e2, e3, e4, e5⟩ := H _ _ _ hpb (pullback.fst h (spm σ) ⁻¹' U)
    (hU.preimage (pullback.fst h (spm σ)).continuous) ⟨y, by simpa [hy] using hxU⟩
  have hwh : (z' ≫ pullback.fst h (spm σ)) ≫ h = spm σ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, e1, Category.id_comp]
  have hwU : (z' ≫ pullback.fst h (spm σ)) (closedPoint K') ∈ U := e2
  obtain ⟨T, _, fs, _, hr, hsub⟩ := chart _ U hU.isOpen hwU
  obtain ⟨τ, hτ⟩ := fac fs _ hr
  obtain ⟨sT, hsT⟩ := base (fs ≫ h)
  have ftT := ftype fs h sT hsT
  haveI := noeth sT ftT
  have hτs : τ.comp sT = σ := specMap_injective₁₁ (by rw [specMap_comp₂₅, hsT, ← Category.assoc, hτ, hwh])
  obtain ⟨u, hu⟩ := S.pt_surj (sT.comp ψ) (fs ≫ a ≫ S.c) (by
    have e : (fs ≫ a ≫ S.c) ≫ S.π = fs ≫ a ≫ S.f := by simp [Sh.f]
    rw [e, hp.w, ← Category.assoc, ← hsT, ← specMap_comp₂₅])
  have hpt : S.pt (τ.comp (sT.comp ψ)) o' = spm τ ≫ S.pt (sT.comp ψ) u := by
    rw [hu, ← RingHom.comp_assoc, hτs, ← e3, ← Category.assoc (spm τ), hτ]
    simp only [Category.assoc]
  have hc : CMe D j m ((τ.comp (sT.comp ψ)).comp s₀) o'.X := by rw [← RingHom.comp_assoc, hτs]; exact e5
  obtain ⟨B₁, t, uB, ft, hι, hptB, hall⟩ := step S.toMod (sT.comp ψ) τ s₀ u o' j m hpt hc
  obtain ⟨ρ, hρ⟩ := exists_section (t.comp sT) (ft.comp ftT)
  have hψ : ρ.comp (t.comp (sT.comp ψ)) = ψ := RingHom.ext fun x => RingHom.congr_fun hρ (ψ x)
  obtain ⟨o, g, ho⟩ := (Done.object_baseChange_holds k D B₁ K ρ).1 i uB
  have hpo := S.pt_bc (t.comp (sT.comp ψ)) ρ uB o g ho
  have hcm := hall K ρ o hpo
  rw [hψ] at hcm hpo
  refine ⟨spm (ρ.comp t) ≫ fs, o, j, m, ?_, hsub ⟨spm (ρ.comp t) (closedPoint K), rfl⟩, ?_, e4, hcm⟩
  · rw [Category.assoc, ← hsT, ← specMap_comp₂₅, show (ρ.comp t).comp sT = RingHom.id K from hρ]
    simp [spm]
  · rw [hpo, hptB, hu, specMap_comp₂₅]
    simp only [Category.assoc]
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel.ModuliPoints.CMPointLiftSpread
open _root_.DerivedPatching.CMPointLiftSpread (conn_pt gen_meet exists_isPullback_factor_of_comp specMap_comp_eq₇)
open _root_.IwahoriModel.SG (Dat Lev Sh NaiveModuliObject)
open _root_.IwahoriModel.IsogenyCorrespondence (CMe ComponentsContainCMPoint CMSpread)
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
  {s₀ : NumberField.RingOfIntegers k →+* R}
def LiftAt (S : Sh i s₀) (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) (ρ : R →+* 𝒪) : Prop :=
  ∀ ⦃UO Us : SmallScheme₂⦄ (a : UO ⟶ S.X) (fO : UO ⟶ Sp 𝒪), IsPullback a fO S.f (specMapOfRingHom₂ ρ) →
  ∀ (j : Us ⟶ UO) (fs : Us ⟶ Sp (ResidueField 𝒪)), IsPullback j fs fO (specMapOfRingHom₂ (residue 𝒪)) →
  ∀ C : Set Us, IsClopen C → ∃ C' : Set UO, IsClopen C' ∧ j ⁻¹' C' = C
def SpreadAt (S : Sh i s₀) {Z₀ : SmallScheme₂} (h₀ : Z₀ ⟶ Sp (AlgebraicClosure ℚ)) (a₀ : Z₀ ⟶ S.X) (U : Set Z₀) (l : ℕ)
    (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) (ρ : R →+* 𝒪) : Prop :=
  ∃ (j : D.I) (m : ℕ) (z₁ : Sp (AlgebraicClosure ℚ) ⟶ Z₀) (y : Sp 𝒪 ⟶ S.X), 0 < m ∧ ¬ l ∣ m ∧ z₁ ≫ h₀ = 𝟙 _ ∧
    z₁ (closedPoint (AlgebraicClosure ℚ)) ∈ U ∧ y ≫ S.f = specMapOfRingHom₂ ρ ∧ specMapOfRingHom₂ 𝒪.subtype ≫ y = z₁ ≫ a₀ ∧
    ∀ (κ : Type) [Field κ] (ρ₂ : 𝒪 →+* κ) (v : NaiveModuliObject i κ), specMapOfRingHom₂ ρ₂ ≫ y ≫ S.c = S.pt (ρ₂.comp ρ) v →
      CMe D j m ((ρ₂.comp ρ).comp s₀) v.X
theorem sub_eq {𝒪 : ValuationSubring (AlgebraicClosure ℚ)} {A : Type} [CommRing A] {f g : A →+* 𝒪}
    (h : 𝒪.subtype.comp f = 𝒪.subtype.comp g) : f = g :=
  RingHom.ext fun x => Subtype.ext (RingHom.congr_fun h x)
theorem spread_of [Algebra.FiniteType ℤ R] (hT : IwahoriModel.AlgebraicValuationRingsAbovePrime) (hS : CMSpread) (S : Sh i s₀)
    (ψ : R →+* AlgebraicClosure ℚ) (hC : ComponentsContainCMPoint S ψ) {Z₀ : SmallScheme₂} (h₀ : Z₀ ⟶ Sp (AlgebraicClosure ℚ)) (a₀ : Z₀ ⟶ S.X)
    (hp : IsPullback a₀ h₀ S.f (specMapOfRingHom₂ ψ)) (U : Set Z₀) (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) (ρ : R →+* 𝒪),
      𝒪.subtype.comp ρ = ψ → (l : 𝒪) ∈ maximalIdeal 𝒪 → SpreadAt S h₀ a₀ U l 𝒪 ρ := by
  obtain ⟨z, o, j, m, hz, hzU, hc, hm, hme⟩ := hC Z₀ h₀ a₀ hp U hU hne
  obtain ⟨B, _, _, χ, s, y, hχ, hy, hys, hB⟩ := hS k D i R s₀ S _ ψ (z ≫ a₀) o j m (by simpa using hc) hme
  obtain ⟨bad, hbad⟩ := hT.2 B χ 1 (by simp)
  refine ⟨bad ∪ m.primeFactors, fun l hl hn 𝒪 ρ hρ hl𝒪 => ?_⟩
  obtain ⟨ρB, hρB, -⟩ := hbad l hl (fun h => hn (Finset.mem_union_left _ h)) 𝒪 hl𝒪
  have hs : ρB.comp s = ρ := sub_eq (by rw [hρ, ← RingHom.comp_assoc, hρB, hχ])
  refine ⟨j, m, z, specMapOfRingHom₂ ρB ≫ y, hm, fun h => hn (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hl, h, hm.ne'⟩)),
    hz, hzU, ?_, ?_, fun κ _ ρ₂ v hv => ?_⟩
  · rw [Category.assoc, hys, specMap_comp_eq₇, hs]
  · rw [← Category.assoc, specMap_comp_eq₇, hρB, hy]
  · have e : (ρ₂.comp ρB).comp s = ρ₂.comp ρ := by rw [RingHom.comp_assoc, hs]
    rw [Category.assoc] at hv
    have := hB κ (ρ₂.comp ρB) v (by
      rw [e, show _root_.UnitaryShimuraModels.spm (ρ₂.comp ρB) = specMapOfRingHom₂ ρ₂ ≫ specMapOfRingHom₂ ρB from (specMap_comp_eq₇ _ _).symm, Category.assoc]; exact hv)
    rwa [e] at this
theorem point_of (S : Sh i s₀) (𝒪 : ValuationSubring (AlgebraicClosure ℚ)) [EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪)
    (ψ : R →+* AlgebraicClosure ℚ) (hρ : 𝒪.subtype.comp ρ = ψ) (l : ℕ) (hL : LiftAt S 𝒪 ρ) {Z₀ : SmallScheme₂}
    (h₀ : Z₀ ⟶ Sp (AlgebraicClosure ℚ)) (a₀ : Z₀ ⟶ S.X) (hp : IsPullback a₀ h₀ S.f (specMapOfRingHom₂ ψ))
    (hA : ∀ U : Set Z₀, IsClopen U → U.Nonempty → SpreadAt S h₀ a₀ U l 𝒪 ρ)
    (Z : SmallScheme₂) (h : Z ⟶ Sp (ResidueField 𝒪)) (a : Z ⟶ S.X) (hZ : IsPullback a h S.f (specMapOfRingHom₂ ((residue 𝒪).comp ρ)))
    (U : Set Z) (hU : IsClopen U) (hne : U.Nonempty) :
    ∃ (z : Sp (ResidueField 𝒪) ⟶ Z) (j : D.I) (m : ℕ), z ≫ h = 𝟙 _ ∧ z (closedPoint _) ∈ U ∧ 0 < m ∧ ¬ l ∣ m ∧
      ∀ v : NaiveModuliObject i (ResidueField 𝒪), z ≫ a ≫ S.c = S.pt ((residue 𝒪).comp ρ) v →
        CMe D j m (((residue 𝒪).comp ρ).comp s₀) v.X := by
  have : IsDomain 𝒪 := inferInstance
  have hO := IsPullback.of_hasPullback S.f (specMapOfRingHom₂ ρ)
  have : Flat S.f := S.flat
  have : Flat (pullback.snd S.f (specMapOfRingHom₂ ρ)) := MorphismProperty.of_isPullback hO ‹_›
  have hZ' : IsPullback a h S.f (specMapOfRingHom₂ (residue 𝒪) ≫ specMapOfRingHom₂ ρ) := by rwa [specMap_comp_eq₇]
  obtain ⟨j₁, hja, -, hi⟩ := exists_isPullback_factor_of_comp hZ' hO
  obtain ⟨C', hC', hCU⟩ := hL _ _ hO j₁ h hi U hU
  have hp' : IsPullback a₀ h₀ S.f (specMapOfRingHom₂ 𝒪.subtype ≫ specMapOfRingHom₂ ρ) := by rwa [specMap_comp_eq₇, hρ]
  obtain ⟨q, hqa, hqf, hq⟩ := exists_isPullback_factor_of_comp hp' hO
  obtain ⟨w, hw⟩ := hne
  have hCn : C'.Nonempty := ⟨j₁ w, by rw [← hCU] at hw; exact hw⟩
  obtain ⟨j, m, z₁, y, hm, hl, hz₁, hzU, hy, hsub, hB⟩ := hA (q ⁻¹' C') (hC'.preimage q.continuous)
    (gen_meet 𝒪.subtype Subtype.val_injective _ q h₀ hq C' hC'.isOpen hCn)
  let t : Sp 𝒪 ⟶ _ := hO.lift y (𝟙 _) (by simpa [Category.id_comp] using hy)
  have ht1 : t ≫ pullback.fst _ _ = y := hO.lift_fst _ _ _
  have ht2 : t ≫ pullback.snd _ _ = 𝟙 _ := hO.lift_snd _ _ _
  have e1 : specMapOfRingHom₂ 𝒪.subtype ≫ t = z₁ ≫ q := hO.hom_ext (by
    rw [Category.assoc, ht1, hsub, Category.assoc, hqa]) (by
    rw [Category.assoc, ht2, Category.comp_id, Category.assoc, hqf, ← Category.assoc, hz₁, Category.id_comp])
  have hin : ∀ b, t b ∈ C' := fun b => by
    let p : Sp (AlgebraicClosure ℚ) := closedPoint (AlgebraicClosure ℚ)
    have e2 : t (specMapOfRingHom₂ 𝒪.subtype p) = q (z₁ p) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e1]
    have hzU' : q (z₁ p) ∈ C' := hzU
    exact conn_pt t C' hC' _ b (by rw [e2]; exact hzU')
  let z : Sp (ResidueField 𝒪) ⟶ Z := hi.lift (specMapOfRingHom₂ (residue 𝒪) ≫ t) (𝟙 _) (by
    rw [Category.assoc, ht2, Category.comp_id, Category.id_comp])
  have hz1 : z ≫ j₁ = specMapOfRingHom₂ (residue 𝒪) ≫ t := hi.lift_fst _ _ _
  have hza : z ≫ a = specMapOfRingHom₂ (residue 𝒪) ≫ y := by
    rw [← hja, ← Category.assoc, hz1, Category.assoc, ht1]
  refine ⟨z, j, m, hi.lift_snd _ _ _, ?_, hm, hl, fun v hv => ?_⟩
  · let p : Sp (ResidueField 𝒪) := closedPoint (ResidueField 𝒪)
    have e3 : j₁ (z p) = t (specMapOfRingHom₂ (residue 𝒪) p) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hz1]
    rw [← hCU]
    show j₁ (z p) ∈ C'
    rw [e3]
    exact hin _
  · have := hB _ (residue 𝒪) v (by rw [← Category.assoc, ← hza, Category.assoc]; exact hv)
    exact this
end IwahoriModel.ModuliPoints.CMPointLiftSpread
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel.ModuliPoints.CMPointLiftSpread
open _root_.DerivedPatching.CMPointLiftSpread (aff_pt clopen_finite exists_isPullback_factor_of_comp noeth_of specMap_comp_eq₇)
open _root_.IwahoriModel.SG (Dat Lev Sh NaiveModuliObject InfiniteLevelPoint Rel IsImageAtLevel)
open _root_.IwahoriModel.IsogenyCorrespondence (CMe ComponentsContainCMPoint CMPointsOfDenseHeckeOrbit)
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]
  {s₀ : NumberField.RingOfIntegers k →+* R}
theorem quasiProjective_shimuraModel (S : Sh i s₀) : _root_.UnitaryShimuraModels.IsFiniteOverQuasiProjective S.f := by
  obtain ⟨m, M, h, j, hf, hj, hq, e⟩ := S.qp
  have := S.cl
  exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩
theorem lift_at [IsDedekindDomain R] [Algebra.FiniteType ℤ R] (R' : Type) [CommRing R'] [Algebra R R']
    [IsLocalization.Away (2 : R) R'] (hSt : EtaleDuality.StSc 2) (hCm : UniformisedCompactification.Cmp) (hT : IwahoriModel.AlgebraicValuationRingsAbovePrime) (S : Sh i s₀) (ψ : R →+* AlgebraicClosure ℚ) (hψ : Function.Injective ψ) (hs₀ : Function.Injective s₀)
    (hOk : i.Ok s₀) {dm : ℕ} [SmoothOfRelativeDimension dm S.f] :
    ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ))
      [EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪), 𝒪.subtype.comp ρ = ψ → (l : 𝒪) ∈ maximalIdeal 𝒪 →
      LiftAt S 𝒪 ρ := by
  have e2 : ψ 2 = 2 := map_ofNat ψ 2
  have h2 : (2 : R) ≠ 0 := fun h => two_ne_zero (α := AlgebraicClosure ℚ) (e2.symm.trans (by rw [h, map_zero]))
  have hle : Submonoid.powers (2 : R) ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors h2
  have : IsDomain R' := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (2 : R)) R' hle
  have : IsNoetherianRing R' := IsLocalization.isNoetherianRing (Submonoid.powers (2 : R)) R' inferInstance
  have : Monoid.FG (Submonoid.powers (2 : R)) := inferInstance
  have : Algebra.FiniteType ℤ R' := .trans ‹Algebra.FiniteType ℤ R›
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (2 : R)) R')
  have hu : IsUnit (ψ 2) := by rw [e2]; exact IsUnit.mk0 2 two_ne_zero
  let ψ' : R' →+* AlgebraicClosure ℚ := IsLocalization.Away.lift 2 hu
  have hc : ψ'.comp (algebraMap R R') = ψ := IsLocalization.Away.lift_comp (2 : R) hu
  have hi : Function.Injective ψ' := (IsLocalization.lift_injective_iff _).2 fun x y =>
    ((IsLocalization.injective R' hle).eq_iff).trans hψ.eq_iff.symm
  obtain ⟨S', jM, jX, hp, -, -⟩ := ((IwahoriModel.SG.Done.shEx k D i R s₀ hs₀ hOk).2 S).1 R' (Submonoid.powers 2)
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := dm)
  have : SmoothOfRelativeDimension dm S'.f :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension dm) hp ‹_›
  obtain ⟨Xb, fb, jb, hoi, hpr, hjb⟩ := hCm R' _ S'.f (quasiProjective_shimuraModel S') (_root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj _ (quasiProjective_shimuraModel S'))
  have : IsOpenImmersion jb := hoi
  have : SmoothOfRelativeDimension dm (jb ≫ fb) := hjb.symm ▸ ‹SmoothOfRelativeDimension dm S'.f›
  have h2u : IsUnit (2 : R') := by
    have := IsLocalization.Away.algebraMap_isUnit (S := R') (2 : R)
    rwa [map_ofNat] at this
  obtain ⟨r, hr, hl⟩ := hSt R' (AlgebraicClosure ℚ) ψ' hi (by simpa using h2u)
    ⟨-1, by norm_num, fun j h1 h2 => by
      obtain rfl : j = 1 := by omega
      have : (-1 : R') ^ 1 - 1 = -2 := by norm_num
      rw [this]; exact h2u.neg⟩ fb hpr jb dm
  obtain ⟨bad, hbad⟩ := hT.2 R' ψ' r (fun h => hr (hi (by simpa using h)))
  refine ⟨bad, fun l hl' hn 𝒪 _ ρ hρ hm UO Us a fO hq j fs hj C hC => ?_⟩
  obtain ⟨ρ', hρ', hun⟩ := hbad l hl' hn 𝒪 hm
  have hcomp : ρ'.comp (algebraMap R R') = ρ := sub_eq (by rw [hρ, ← RingHom.comp_assoc, hρ', hc])
  obtain ⟨a', -, -, hpa⟩ := exists_isPullback_factor_of_comp (u := specMapOfRingHom₂ ρ') (by rwa [specMap_comp_eq₇, hcomp]) hp
  exact hl 𝒪 ρ' hρ' hun a' fO (hjb.symm ▸ hpa) j fs hj C hC
theorem lift_of [IsDedekindDomain R] [Algebra.FiniteType ℤ R] (hSt : EtaleDuality.StSc 2) (hCm : UniformisedCompactification.Cmp) (hT : IwahoriModel.AlgebraicValuationRingsAbovePrime)
    (S : Sh i s₀) (ψ : R →+* AlgebraicClosure ℚ) (hψ : Function.Injective ψ) (hs₀ : Function.Injective s₀)
    (hOk : i.Ok s₀) {dm : ℕ} [SmoothOfRelativeDimension dm S.f] :
    ∃ bad : Finset ℕ, ∀ l : ℕ, l.Prime → l ∉ bad → ∀ (𝒪 : ValuationSubring (AlgebraicClosure ℚ))
      [EtaleCohomologyTheory.Trait 𝒪 (AlgebraicClosure ℚ)] (ρ : R →+* 𝒪), 𝒪.subtype.comp ρ = ψ → (l : 𝒪) ∈ maximalIdeal 𝒪 →
      LiftAt S 𝒪 ρ :=
  lift_at (dm := dm) (Localization.Away (2 : R)) hSt hCm hT S ψ hψ hs₀ hOk
end
variable {F : Type} [Field F] [NumberField F] [NumberField.IsCMField F]
theorem cmIn_of (hPt : IwahoriModel.CMPointExistence) (hOrb : IwahoriModel.Orb) (hO : CMPointsOfDenseHeckeOrbit) (c : IwahoriModel.UnitaryPELSetting F) (i : Lev c.D) {R : Type} [CommRing R]
    [IsDedekindDomain R] {s₀ : NumberField.RingOfIntegers c.k →+* R} (S : Sh i s₀) (s : R →+* ℂ)
    (hs : Function.Injective s) (hs₀ : Function.Injective s₀) (hOk : i.Ok s₀) (hU : UnitaryLift.Unr F) (e : s.comp s₀ = c.sC) :
    ComponentsContainCMPoint S s := by
  obtain ⟨p, β, j, m, hm, hb, d, Dβ, hD, hDe⟩ := hPt F c i hU
  have key : ∀ t, s.comp s₀ = t → ∀ p : InfiniteLevelPoint c.D t, CMe c.D j m t p.X → (∀ (S' : Sh i t) (U : Set S'.X), IsClopen U →
      U.Nonempty → ∃ (δ : c.D.G) (p' : InfiniteLevelPoint c.D t) (o : NaiveModuliObject i ℂ) (y : Sp ℂ ⟶ S'.X), Rel δ p p' ∧ IsImageAtLevel i p' o ∧
      y ≫ S'.f = 𝟙 _ ∧ y ≫ S'.c = S'.pt (RingHom.id ℂ) o ∧ y (closedPoint ℂ) ∈ U) → ComponentsContainCMPoint S s := by
    intro t e p hp hq
    subst e
    exact hO _ c.D i R s₀ S s p j m hs hs₀ hOk hm hp hq
  refine key c.sC e p ⟨β, d, ?_, ?_⟩ fun S' U h1 h2 => hOrb F c i S' p U hU h1 h2
  · rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]; exact hb
  · rw [hDe] at hD; exact hD
theorem disc_ne {k : Type} [Field k] [NumberField k] (D : Dat k) : D.t₀ ^ 2 - 4 * D.m₀ ≠ 0 := fun h0 => by
  obtain ⟨w, hw⟩ := D.odd
  have : 4 * (w * w + w - D.m₀) + 1 = 0 := by rw [← h0, hw]; ring
  omega
end IwahoriModel.ModuliPoints.CMPointLiftSpread
open _root_.DerivedPatching.CMPointLiftSpread (aff_pt clopen_finite exists_isPullback_factor_of_comp noeth_of specMap_comp_eq₇) in
open _root_.IwahoriModel.ModuliPoints.CMPointLiftSpread in
theorem IwahoriModel.IsogenyCorrespondence.ordAll_of (hPt : IwahoriModel.CMPointExistence) (hOrb : IwahoriModel.Orb) (hLoc : IwahoriModel.LocEnd) (hO : IwahoriModel.IsogenyCorrespondence.CMPointsOfDenseHeckeOrbit) (hD : IwahoriModel.IsogenyCorrespondence.CMDown)
    (hS : IwahoriModel.IsogenyCorrespondence.CMSpread) (hOrd : IwahoriModel.IsogenyCorrespondence.CMPointOrdinaryAtSplitPrimes) (hSt : EtaleDuality.StSc 2) (hCm : UniformisedCompactification.Cmp) (hT : IwahoriModel.AlgebraicValuationRingsAbovePrime) : IwahoriModel.OrdAll := by
  intro F _ _ _ c i R _ _ _ ψ σ s₀ S dm _ _ hUnr hψ hs hOk
  have hs₀ : Function.Injective s₀ := by
    have h : Function.Injective ((σ.comp ψ).comp s₀) := hs ▸ c.sC_inj
    exact Function.Injective.of_comp (f := ⇑(σ.comp ψ)) (by simpa using h)
  have hC : IwahoriModel.IsogenyCorrespondence.ComponentsContainCMPoint S ψ := hD c.k c.D i R s₀ S _ ℂ ψ σ
    (cmIn_of hPt hOrb hO c i S _ (σ.injective.comp hψ) hs₀ hOk hUnr hs)
  obtain ⟨bad₁, hb₁⟩ := lift_of (dm := dm) hSt hCm hT S ψ hψ hs₀ hOk
  obtain ⟨bad₂, hb₂⟩ := hLoc F c hUnr
  obtain ⟨Z₀, a₀, h₀, hp₀⟩ : ∃ (Z₀ : SmallScheme₂) (a₀ : Z₀ ⟶ S.X) (h₀ : Z₀ ⟶ Sp (AlgebraicClosure ℚ)),
    IsPullback a₀ h₀ S.f (specMapOfRingHom₂ ψ) := ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have : QuasiCompact S.f := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj _ (quasiProjective_shimuraModel S)
  have : LocallyOfFiniteType S.f := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj _ (quasiProjective_shimuraModel S)
  have : QuasiCompact h₀ := MorphismProperty.of_isPullback hp₀ ‹_›
  have : LocallyOfFiniteType h₀ := MorphismProperty.of_isPullback hp₀ ‹_›
  have := noeth_of h₀
  have hfin := clopen_finite Z₀
  have hsp := fun (U : Set Z₀) (hU : IsClopen U ∧ U.Nonempty) =>
    spread_of hT hS S ψ hC _ _ hp₀ U hU.1 hU.2
  choose! bU hbU using hsp
  refine ⟨bad₁ ∪ bad₂ ∪ (c.D.t₀ ^ 2 - 4 * c.D.m₀).natAbs.primeFactors ∪ hfin.toFinset.biUnion bU,
    fun l hl hn hsplit 𝒪 _ ρ hρ hm Z h a hZ U hU hne => ?_⟩
  simp only [Finset.mem_union, not_or] at hn
  obtain ⟨⟨⟨hn₁, hn₂⟩, hn₃⟩, hn₄⟩ := hn
  obtain ⟨z, j, m, hz, hzU, hm0, hlm, hcm⟩ := point_of S 𝒪 ρ ψ hρ l (hb₁ l hl hn₁ 𝒪 ρ hρ hm) _ _ hp₀
    (fun U' h1 h2 => hbU U' ⟨h1, h2⟩ l hl (fun hb => hn₄ (Finset.mem_biUnion.2 ⟨U', by simpa using h1, hb⟩)) 𝒪 ρ hρ hm)
    Z h a hZ U hU hne
  have hov : (z ≫ a ≫ S.c) ≫ S.π = specMapOfRingHom₂ ((residue 𝒪).comp ρ) := by
    have := hZ.w
    simp only [IwahoriModel.SG.Sh.f] at this
    rw [Category.assoc, Category.assoc, this, ← Category.assoc, hz, Category.id_comp]
  obtain ⟨v, hv⟩ := S.pt_surj _ _ hov
  refine ⟨z, v, hz, hzU, hv.symm, ?_⟩
  obtain ⟨W, hW, hWt⟩ := aff_pt (z ≫ a)
  have hK := (((IwahoriModel.SG.Done.shEx _ c.D i R s₀ hs₀ hOk).2 S).2 _ _ v (z ≫ a) W hW hWt (by simpa using hv.symm)).1
  have h0 : (l : ResidueField 𝒪) ∈ maximalIdeal (ResidueField 𝒪) := by
    have : (l : ResidueField 𝒪) = 0 := by simpa using (residue_eq_zero_iff _).2 hm
    rw [this]; exact Ideal.zero_mem _
  obtain ⟨L, u, hLl, hOv, -⟩ := hb₂ l hl hn₂ hsplit (ResidueField 𝒪) (((residue 𝒪).comp ρ).comp s₀) h0
  have : IsAlgClosed (ResidueField 𝒪) := EtaleCohomologyTheory.Trait.cl' (O := 𝒪) (K := AlgebraicClosure ℚ)
  have := hOrd F c L (ResidueField 𝒪) _ ⟨v.X, v.ι⟩ j m hOv (hOk.2.2.map ((residue 𝒪).comp ρ)) hK hm0
    (hLl ▸ hlm) (hLl ▸ fun hd => hn₃ (Nat.mem_primeFactors.2 ⟨hl, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 (disc_ne c.D)⟩)) (hcm v hv.symm)
  rw [hLl] at this
  exact this
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂ Trait IsProj)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence CorrespondenceBaseChange₂ HasImagQuadraticSplitAtTwo ProdAt Reps SplitsCompletelyIn)
open IwahoriModel.VH (UUa IsLocalUnitaryEmbedding)
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace OvL ValuedInNumberField HeckePointDescription)
open NumberFieldLocalDvr CorrespondenceComplexBaseChange
namespace ReductionTowerBase
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
structure PELLocalBaseData (c : UnitaryPELSetting F) : Type 1 where
  L : SplitPlaceIdempotents c.D.O c.D.I
  O₀ : Type
  [cr : CommRing O₀]
  [dom : IsDomain O₀]
  [dvr : IsDiscreteValuationRing O₀]
  [cz : CharZero O₀]
  s₀ : 𝓞 c.k →+* O₀
  inj : Function.Injective s₀
  ov : OvL L s₀
  𝒪 : ValuationSubring (AlgebraicClosure ℚ)
  [tr : Trait 𝒪 (AlgebraicClosure ℚ)]
  r : O₀ →+* 𝒪
  [loc : IsLocalHom r]
  rinj : Function.Injective r
  alg : ∀ x : AlgebraicClosure ℚ, IsAlgebraic (𝒪.subtype.comp r).range x
  nf : ValuedInNumberField r
  lws : ∀ w, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : AutomorphyLiftingStatement.Pl E), Nonempty (PELLocalDataAtPlace c.D L w v)
attribute [instance] PELLocalBaseData.cr PELLocalBaseData.dom PELLocalBaseData.dvr PELLocalBaseData.cz PELLocalBaseData.tr PELLocalBaseData.loc
abbrev PELLocalBaseData.toTowerBaseData {c : UnitaryPELSetting F} (B : PELLocalBaseData c) : TowerBaseData :=
  ⟨c.k, c.D, B.L, B.O₀, B.s₀, B.inj, B.ov, B.𝒪, B.r, B.rinj, B.alg, B.nf, B.lws⟩
def Idx (c : UnitaryPELSetting F) (L : SplitPlaceIdempotents c.D.O c.D.I) (u : c.D.I → Pl F) : Prop :=
  (∀ j, (L.l : 𝓞 F) ∈ (u j).asIdeal) ∧ (∀ j, UnitaryLift.cP (u j) = u (L.c j)) ∧ Function.Injective u ∧
    ∀ j, ∃ W : PELLocalDataAtPlace c.D L j (u j), ∀ (jl : GL (Fin (2 * Rank.r)) (Fv F (u j)) →* UUa F), IsLocalUnitaryEmbedding (u j) jl →
      ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1
theorem base_tw (hL : LocEnd) (hV4 : IwahoriModel.SG.V4AllY) (hSh : IwahoriModel.SG.ShEx) (hOrd : OrdAll) (hTr : AlgebraicValuationRingsAbovePrime) (hCmp : UniformisedCompactification.Cmp)
    (hIQ : HasImagQuadraticSplitAtTwo F) (hUnr : UnitaryLift.Unr F) (c : UnitaryPELSetting F) (p : ℕ) (Φ : TraitSchemeProperty) (hp : p.Prime) (hΦ : Spread Φ) :
    ∃ (t : ℕ) (ht : 4 ≤ t) (σ : AlgebraicClosure ℚ →+* ℂ) (m : ℕ), 0 < m ∧ ∀ (n : ℕ) (hn : 4 * Rank.r + 10 ≤ n), m ∣ n →
    ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → SplitsCompletelyIn F ℓ → ∃ (B : PELLocalBaseData c) (u : c.D.I → Pl F)
      (X₀ : TowerLevelModel B.toTowerBaseData (principalLevelOfType c.D n t (by omega) ht) (Rank.r ^ 2 * Fintype.card (InfinitePlace F))) (U₀ : X₀.A.Xs.Opens),
      B.L.l = ℓ ∧ (σ.comp (B.toTowerBaseData.𝒪.subtype.comp B.toTowerBaseData.r)).comp B.toTowerBaseData.s₀ = c.sC ∧ Idx c B.L u ∧ X₀.IsOrd U₀ ∧
      (∀ U : Set X₀.A.Xs, IsClopen U → U.Nonempty → ∃ x : X₀.A.Pts, x.pt ∈ U ∧ x.pt ∈ U₀) ∧
      UniformisedCompactification.IsFibreCompactification p (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) X₀.A.fs U₀ ∧ Nonempty (BoundaryCoverVanishingData X₀ p U₀) ∧ Φ _ _ _ X₀.A := by
  obtain ⟨sQ, σ, hσ⟩ := exists_sQ c.sC c.sC_inj
  obtain ⟨t, ht, m, hm, hall⟩ := hV4 F hUnr c sQ σ hσ p hp
  refine ⟨t, ht, σ, m, hm, fun n hn hmn => ?_⟩
  obtain ⟨R, _, _, ψ, s₀, S, ω, 𝒞, cr, ciso, hψ, hs₀, hft, hok, hsm, -, r, hr, hV⟩ := hall n hn hmn
  have hσ' : (σ.comp ψ).comp s₀ = c.sC := by rw [RingHom.comp_assoc, hs₀, hσ]
  obtain ⟨Xb, fb, jX, hjX, hXb, hjf⟩ := hCmp R S.X S.f (IwahoriModel.ModuliPoints.CMPointLiftSpread.quasiProjective_shimuraModel S) (UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (IwahoriModel.ModuliPoints.CMPointLiftSpread.quasiProjective_shimuraModel S)).1
  have := hjX
  have : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) (jX ≫ fb) := hjf ▸ hsm
  obtain ⟨r', hr', hSt'⟩ := hΦ R ψ hψ fb hXb jX (Rank.r ^ 2 * Fintype.card (InfinitePlace F))
  obtain ⟨bad₁, hLoc⟩ := hL F c hUnr
  obtain ⟨bad₂, hOrd'⟩ := hOrd F c _ R ψ σ s₀ S (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) hIQ hUnr hψ hσ' hok
  obtain ⟨bad₃, hρ⟩ := hTr.2 R ψ (r * r') (by rw [map_mul]; exact mul_ne_zero (fun h => hr (hψ (h.trans (map_zero ψ).symm))) (fun h => hr' (hψ (h.trans (map_zero ψ).symm))))
  refine ⟨bad₁ ∪ bad₂ ∪ bad₃ ∪ n.primeFactors ∪ t.primeFactors, fun ℓ hℓ hbad hsplit => ?_⟩
  simp only [Finset.mem_union, not_or, Nat.mem_primeFactors, not_and] at hbad
  obtain ⟨⟨⟨⟨hb₁, hb₂⟩, hb₃⟩, hbn⟩, hbt⟩ := hbad
  obtain ⟨𝒪, _, hℓ𝒪⟩ := hTr.1 ℓ hℓ
  obtain ⟨ρ, hρψ, hρu⟩ := hρ ℓ hℓ hb₃ 𝒪 hℓ𝒪
  have hn' : ¬ ℓ ∣ n := fun h => hbn hℓ h (by omega)
  have ht' : ¬ ℓ ∣ t := fun h => hbt hℓ h (by omega)
  have hOrdℓ := hOrd' ℓ hℓ hb₂ hsplit 𝒪 ρ hρψ hℓ𝒪
  have hLocℓ := hLoc ℓ hℓ hb₁ hsplit
  have hs₀inj : Function.Injective s₀ := fun x y h => c.sC_inj (by rw [← hσ']; simp [h])
  obtain ⟨O₀, _, _, _, _, _, M₀, hM₀, r₀, hloc, hr₀inj, hr₀ρ, halgInj, hnf, halg, hℓO₀⟩ := locDVR R ψ hψ 𝒪 ρ hρψ ℓ hℓ hℓ𝒪
  let lev := principalLevelOfType c.D n t (by omega) ht
  let s₀' := (algebraMap R O₀).comp s₀
  have inj' : Function.Injective s₀' := halgInj.comp hs₀inj
  have ok' : lev.Ok s₀' := by
    have h1 : IsUnit (n : R) := hok.1
    have h2 : IsUnit (t : R) := hok.2.1
    have h1' : IsUnit (n : O₀) := by simpa using h1.map (algebraMap R O₀)
    have h2' : IsUnit (t : O₀) := by simpa using h2.map (algebraMap R O₀)
    exact ⟨h1', h2', hok.2.2.map (algebraMap R O₀)⟩
  obtain ⟨L, u, hLl, hov, hu1, hu2, huinj, hW⟩ := hLocℓ O₀ s₀' hℓO₀
  obtain ⟨S₀, jM₀, j₀, hpb₀, hjc₀, hpt₀⟩ := ((hSh c.k c.D lev R s₀ hs₀inj hok).2 S).1 O₀ M₀
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := (Rank.r ^ 2 * Fintype.card (InfinitePlace F)))
  have : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) S₀.f :=
    MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) f) hpb₀ hsm
  obtain ⟨Xb₀, fb₀, jX₀, hjX₀, hXb₀, hjf₀⟩ := hCmp O₀ S₀.X S₀.f (IwahoriModel.ModuliPoints.CMPointLiftSpread.quasiProjective_shimuraModel S₀) (UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (IwahoriModel.ModuliPoints.CMPointLiftSpread.quasiProjective_shimuraModel S₀)).1
  have := hjX₀
  have hℓ1 : ¬ L.l ∣ 1 := by rw [hLl]; exact hℓ.not_dvd_one
  let cx : IsogenyCorrespondence.Cx := ⟨c.k, c.D, lev, L, O₀, s₀', inj', ok', hov, hLl ▸ hn', hLl ▸ ht', hℓ1, S₀, (Rank.r ^ 2 * Fintype.card (InfinitePlace F)), Xb₀, fb₀, hXb₀, jX₀, hjf₀⟩
  obtain ⟨A, aA, hsqA⟩ := IsogenyCorrespondence.ambEx cx (AlgebraicClosure ℚ) 𝒪 r₀ hr₀inj halg inferInstance hnf
  have := hloc
  have lws : ∀ j, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : AutomorphyLiftingStatement.Pl E), Nonempty (SG.PELLocalDataAtPlace c.D L j v) :=
    fun j => let ⟨W, _⟩ := hW j; ⟨F, _, _, u j, ⟨W⟩⟩
  let B : PELLocalBaseData c := ⟨L, O₀, s₀', inj', hov, 𝒪, r₀, hr₀inj, halg, hnf, lws⟩
  let X₀ : TowerLevelModel B.toTowerBaseData lev (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) := ⟨ok', hLl ▸ hn', hLl ▸ ht', hℓ1, S₀, Xb₀, fb₀, hXb₀, jX₀, hjf₀, A, aA, hsqA⟩
  let cy : IsogenyCorrespondence.Cy := X₀.cy
  have hpbO₀ : IsPullback (aA ≫ j₀) A.f S.f (specMapOfRingHom₂ ρ) := by
    have := hsqA.paste_horiz hpb₀
    rwa [specMap_comp_specMap₄, hr₀ρ] at this
  have hpbZ : IsPullback (A.i ≫ aA ≫ j₀) A.fs S.f (specMapOfRingHom₂ ((residue 𝒪).comp ρ)) := by
    have := A.sqs.paste_horiz hpbO₀
    rwa [specMap_comp_specMap₄] at this
  have exists_place_above₆ : ∀ x : A.Pts, (x.1 ≫ A.i ≫ aA) ≫ S₀.f = specMapOfRingHom₂ cy.sκ := fun x => by
    rw [Category.assoc, Category.assoc, hsqA.w, reassoc_of% A.sqs.w, reassoc_of% x.2, specMap_comp_specMap₄]
  have hk : cy.sκ.comp (algebraMap R O₀) = (residue 𝒪).comp ρ := by rw [← hr₀ρ]; rfl
  have hAt : ∀ (x : A.Pts) (v : SG.NaiveModuliObject lev cy.κ), cy.AtK x v ↔
      x.1 ≫ (A.i ≫ aA ≫ j₀) ≫ S.c = S.pt ((residue 𝒪).comp ρ) v := fun x v => by
    have h := bridge S S₀ jM₀ j₀ (algebraMap R O₀) hjc₀ hpt₀ cy.sκ (x.1 ≫ A.i ≫ aA) (exists_place_above₆ x) v
    rw [hk] at h
    show (x.1 ≫ A.i ≫ aA) ≫ S₀.c = S₀.pt cy.sκ v ↔ _
    simpa only [Category.assoc] using h
  have : IsAlgClosed cy.κ := EtaleCohomologyTheory.Trait.cl' (O := 𝒪) (K := AlgebraicClosure ℚ)
  rw [map_mul] at hρu
  have hpbO : IsPullback (aA ≫ j₀) A.f (jX ≫ fb) (specMapOfRingHom₂ ρ) := hjf ▸ hpbO₀
  have hspc := hSt' 𝒪 ρ hρψ (isUnit_of_mul_isUnit_right hρu) A (aA ≫ j₀) hpbO
  have hℓκ : ((ℓ : ℕ) : cy.κ) = 0 := by simpa using (IsLocalRing.residue_eq_zero_iff _).2 hℓ𝒪
  have hrκ : ((residue 𝒪).comp ρ) r ≠ 0 := ((isUnit_of_mul_isUnit_left hρu).map (residue 𝒪)).ne_zero
  obtain ⟨U₀, hU₀, hcpt, hvan⟩ := hV ℓ cy.κ ((residue 𝒪).comp ρ) hℓ hℓκ hrκ A.Xs A.fs (A.i ≫ aA ≫ j₀) hpbZ
  have hord : ∀ (x : A.Pts) (u' : SG.NaiveModuliObject lev cy.κ), cy.AtK x u' →
      (x.pt ∈ U₀ ↔ Nat.card {y : u'.X.P cy.κ // ℓ • y = 0} = ℓ ^ c.D.g) := fun x u' hA =>
    (top_le_pre x.1 U₀).symm.trans (hU₀ x.1 u' x.2 ((hAt x u').1 hA))
  have hlz : @IsLocalization R _ M₀ O₀ _ (algebraMap R O₀).toAlgebra := by rw [toAlgebra_algebraMap]; exact hM₀
  have cvd : BoundaryCoverVanishingData X₀ p U₀ := ⟨R, s₀, hs₀inj, hok, S, algebraMap R O₀, rfl, ⟨M₀, hlz⟩, j₀, hpb₀,
    fun T _ s x v hx => bridge S S₀ jM₀ j₀ (algebraMap R O₀) hjc₀ hpt₀ s x hx v, ω, 𝒞, cr, ciso, fun Y π _ _ h2 =>
      hvan Y π fun x => by
        have h3 : UnitaryCusps.CoverCompatibleWithCorrespondence (cr x) (cy.sκ.comp (algebraMap R O₀)) A.fs ((A.i ≫ aA) ≫ j₀) (π ≫ U₀.ι) := h2 x
        rwa [hk, Category.assoc] at h3⟩
  refine ⟨B, u, X₀, U₀, hLl, ?_, ⟨fun j => ?_, hu2, huinj, fun j => (hW j).imp fun W h => h.1⟩, fun x u' hA => ?_,
    fun U hU1 hU2 => ?_, hcpt, ⟨cvd⟩, hspc⟩
  · show (σ.comp (𝒪.subtype.comp r₀)).comp ((algebraMap R O₀).comp s₀) = _
    rw [← hσ', ← hρψ, ← hr₀ρ]; rfl
  · show (L.l : 𝓞 F) ∈ _
    rw [hLl]; exact (hu1 j).1
  · show _ ↔ Nat.card {y : u'.X.P cy.κ // L.l • y = 0} = L.l ^ c.D.g
    rw [hLl]; exact hord x u' hA
  · obtain ⟨z, v, hz1, hzU, hzc, hcard⟩ := hOrdℓ A.Xs A.fs (A.i ≫ aA ≫ j₀) hpbZ U hU1 hU2
    exact ⟨⟨z, hz1⟩, hzU, (hord ⟨z, hz1⟩ v ((hAt ⟨z, hz1⟩ v).2 hzc)).2 hcard⟩
end ReductionTowerBase
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂ Trait IsProj)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence CorrespondenceBaseChange₂ HasImagQuadraticSplitAtTwo ProdAt Reps SplitsCompletelyIn)
open IwahoriModel.VH (UUa IsLocalUnitaryEmbedding)
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace OvL ValuedInNumberField HeckePointDescription)
open NumberFieldLocalDvr CorrespondenceComplexBaseChange
namespace ReductionTowerBase
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem cplx_ex (hTC : ComplexFibreIsModel) (hCU : IsHeckeCorrAnyLevel) (hJ : IsogenyCorrespondence.HeckeCorrespondenceExists) (hC : IsogenyCorrespondence.HeckeCorrIntegralPoints) (hCJP : IsogenyCorrespondence.HeckeCorrGeometricPoints) (hCJE : IsogenyCorrespondence.HeckeCorrLegsFiniteEtale)
    (hUnr : UnitaryLift.Unr F) (c : UnitaryPELSetting F) (g : UnitarySimilitudeGroupData₂ F) (e𝒢 : g.𝒢 ≃* GUa F) (eΓ : g.Γ ≃* GUq F)
    (hι : ∀ γ, ∃ h, e𝒢 (g.ι γ) = ⟨rationalToAdelicGL₂ (eΓ γ).1, h⟩) (hε : ∀ x : UUa F, (e𝒢 (g.ε x)).1 = x.1)
    (N : ℕ) (B : PELLocalBaseData c) (i : Lev c.D) (hK : (g.K N).map e𝒢.toMonoidHom = Kof c i)
    (hUS : ∀ S : Sh i c.sC, ∃ (V : UniformisedComplexVariety g N) (e : V.X ≅ S.X) (eD : V.D ≃ₜ HermitianDomain F),
      e.hom ≫ S.f = V.j ≫ V.f ∧ (∀ (γ : g.Γ) ζ, (eD (γ • ζ)).1 = moebiusAction (eΓ γ).1.val (eD ζ).1) ∧
      ∀ ζ (x : g.𝒢), PtOf c i S (UnitaryCusps.standardFrame (eD ζ).1) (e𝒢 x) ((V.u ζ x).1 ≫ e.hom))
    (dm : ℕ) (X : TowerLevelModel B.toTowerBaseData i dm) (σ : AlgebraicClosure ℚ →+* ℂ)
    (hσ : (σ.comp (B.toTowerBaseData.𝒪.subtype.comp B.toTowerBaseData.r)).comp B.toTowerBaseData.s₀ = c.sC) {ι : Type} (w : ι → Pl F)
    (j : ∀ v, GL (Fin (2 * Rank.r)) (Fv F (w v)) →* UUa F) (hj : ∀ v, IsLocalUnitaryEmbedding (w v) (j v)) (a : ι → c.D.I)
    (lw : ∀ v, PELLocalDataAtPlace c.D B.L (a v) (w v))
    (hlw : ∀ v (jl : GL (Fin (2 * Rank.r)) (Fv F (w v)) →* UUa F), IsLocalUnitaryEmbedding (w v) jl → ∀ δ, (c.eG ((lw v).inc δ)).1 = (jl δ).1)
    (ℓ : ℕ) (hval : ∀ v, Valued.v (ℓ : Fv F (w v)) = WithZero.exp (-1 : ℤ)) :
    ∃ (T : ι → ℕ → GenericallyEtaleCorrespondence X.A) (V : UniformisedComplexVariety g N) (b' : V.X ⟶ X.A.Xe) (cb : ∀ v i, CorrespondenceBaseChange₂ (T v i).d₁ (T v i).d₂ b'),
      (∀ v n, 1 ≤ n → n ≤ 2 * Rank.r → ∃ J : IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx (a v) n, IsogenyCorrespondence.IsBaseChangeHeckeCorr (c := X.cy) J (T v n)) ∧
      IsPullback b' (V.j ≫ V.f) X.A.fe (specMapOfRingHom₂ σ) ∧ (∀ v i, (cb v i).c₁ ≫ V.j ≫ V.f = (cb v i).c₂ ≫ V.j ≫ V.f) ∧
      ∀ v i, 1 ≤ i → i ≤ 2 * Rank.r → ∃ δ, IsUniformiserDiagonal (w v) i δ ∧ V.IsHeckeCorrespondence (g.ε (j v δ)) (cb v i).c₁ (cb v i).c₂ := by
  have hT : ∀ v n, ∃ T : GenericallyEtaleCorrespondence X.A, 1 ≤ n → n ≤ 2 * Rank.r → ∃ J : IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx (a v) n, IsogenyCorrespondence.IsBaseChangeHeckeCorr (c := X.cy) J T := by
    have h : ∀ v n, 1 ≤ n → n ≤ 2 * Rank.r → ∃ T : GenericallyEtaleCorrespondence X.A, ∃ J : IsogenyCorrespondence.HeckeCorrespondenceScheme X.cx (a v) n, IsogenyCorrespondence.IsBaseChangeHeckeCorr (c := X.cy) J T :=
      fun v n h1 h2 => by
        obtain ⟨J⟩ := hJ X.cx (a v) n h2
        obtain ⟨T, hT⟩ := (hC X.cy (a v) n J F (w v) (lw v) h1 h2).1
        exact ⟨T, J, hT⟩
    intro v n
    by_cases hn : 1 ≤ n ∧ n ≤ 2 * Rank.r
    · exact (h v n hn.1 hn.2).imp fun T hT _ _ => hT
    · exact (h v 1 le_rfl (by have := Rank.pos; omega)).imp fun T _ h1 h2 => absurd ⟨h1, h2⟩ hn
  choose T hT using hT
  have hX := hTC B.toTowerBaseData i dm X σ
  rw [hσ] at hX
  obtain ⟨Sx, bSC, hbSC, hobj⟩ := hX
  obtain ⟨V, e, eD, hVf, hγ, hP⟩ := hUS Sx
  have hb' : IsPullback (e.hom ≫ bSC) (V.j ≫ V.f) X.A.fe (specMapOfRingHom₂ σ) := isPullback_iso_comp hbSC e hVf
  have hcb : ∀ v i, ∃ cb : CorrespondenceBaseChange₂ (T v i).d₁ (T v i).d₂ (e.hom ≫ bSC), cb.c₁ ≫ V.j ≫ V.f = cb.c₂ ≫ V.j ≫ V.f :=
    fun v i => correspondenceBaseChange₂_ex (T v i) (V.j ≫ V.f) σ (e.hom ≫ bSC) hb'
  choose cb hcb using hcb
  refine ⟨T, V, e.hom ≫ bSC, cb, hT, hb', hcb, fun v n h1 h4 => ?_⟩
  obtain ⟨J, bJ, hbJ, hbJ1⟩ := hT v n h1 h4
  obtain ⟨δ, hδ⟩ := exists_isUniformiserDiagonal (w v) (hval v) n
  refine ⟨δ, hδ, ?_⟩
  have hδT : δ ∈ _root_.UnitarySimilitudeShimura.HeckeDoubleCoset₂ (w v) (2 * Rank.r) n := DoubleCosetOrbits.mem_Tset_of_isUniformiserDiagonal hδ
  have hsinj : Function.Injective (σ.comp (B.𝒪.subtype.comp B.r)) := σ.injective.comp (Subtype.val_injective.comp B.rinj)
  have hpbS : IsPullback (bSC ≫ X.A.g ≫ X.a) Sx.f X.S.f (specMapOfRingHom₂ (σ.comp (B.𝒪.subtype.comp B.r))) := by
    have := hbSC.paste_horiz (X.A.sqe.paste_horiz X.sq)
    rw [specMap_comp_specMap₄, specMap_comp_specMap₄] at this
    exact this
  have hpbC : IsPullback ((cb v n).bC ≫ (T v n).gC ≫ bJ) (cb v n).c₂ J.c₂ (e.hom ≫ bSC ≫ X.A.g ≫ X.a) := by
    have := (cb v n).sq₂.paste_horiz ((T v n).sq₂.paste_horiz hbJ)
    rw [Category.assoc] at this
    exact this
  have hc1 : (cb v n).c₁ ≫ e.hom ≫ bSC ≫ X.A.g ≫ X.a = ((cb v n).bC ≫ (T v n).gC ≫ bJ) ≫ J.c₁ := by
    have h1 := (cb v n).w₁
    have h2 : (T v n).c₁ ≫ X.a = bJ ≫ J.c₁ := hbJ1
    rw [reassoc_of% h1, reassoc_of% (T v n).w₁, h2]
    simp only [Category.assoc]
  have geq : e𝒢.symm (c.eG ((lw v).inc δ)) = g.ε (j v δ) :=
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext ((hlw v (j v) (hj v) δ).trans (hε _).symm))
  have := hCU F c g e𝒢 eΓ N i V Sx e eD B.L B.O₀ B.s₀ B.inj X.ok B.ov X.hn X.ht X.hm X.S dm X.Xb X.fb X.proj X.j X.jf
    (σ.comp (B.𝒪.subtype.comp B.r)) (bSC ≫ X.A.g ≫ X.a) (a v) (w v) (lw v) n J δ _ _ (cb v n).c₁ (cb v n).c₂ hUnr hK hVf hε
    hsinj hσ hpbS hobj hP hγ hι (hlw v) h1 h4 hδT (hcb v n).symm hpbC hc1 hCJP hCJE
  rwa [geq] at this
theorem idx_ex (c : UnitaryPELSetting F) (L : SplitPlaceIdempotents c.D.O c.D.I) (u : c.D.I → Pl F) (h : Idx c L u) {ι : Type} (w : ι → Pl F)
    (hrep : Reps L.l w) : ∃ (a : ι → c.D.I) (lw : ∀ v, PELLocalDataAtPlace c.D L (a v) (w v)), (∀ x, ∃! v, x = a v ∨ x = L.c (a v)) ∧
      ∀ v (jl : GL (Fin (2 * Rank.r)) (Fv F (w v)) →* UUa F), IsLocalUnitaryEmbedding (w v) jl → ∀ δ, (c.eG ((lw v).inc δ)).1 = (jl δ).1 := by
  obtain ⟨hu1, hu2, huinj, hW⟩ := h
  have hidx : ∀ v, ∃ j, u j = w v := fun v => cover_places c L.prime u huinj hu1 (w v) ((hrep.1 v).1)
  choose a ha using hidx
  have hlw : ∀ v, ∃ W : PELLocalDataAtPlace c.D L (a v) (w v), ∀ (jl : GL (Fin (2 * Rank.r)) (Fv F (w v)) →* UUa F),
      IsLocalUnitaryEmbedding (w v) jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1 := by
    intro v
    obtain ⟨W, hW1⟩ := hW (a v)
    have key : ∀ y (_ : u (a v) = y), ∃ W : PELLocalDataAtPlace c.D L (a v) y, ∀ (jl : GL (Fin (2 * Rank.r)) (Fv F y) →* UUa F),
        IsLocalUnitaryEmbedding y jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1 := by
      rintro _ rfl; exact ⟨W, hW1⟩
    exact key _ (ha v)
  choose lw hlw using hlw
  refine ⟨a, lw, fun x => ?_, hlw⟩
  refine (existsUnique_congr fun v => ?_).1 (hrep.2 (u x) (hu1 x))
  rw [← ha v, hu2, huinj.eq_iff, huinj.eq_iff]
end ReductionTowerBase
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂ Trait IsProj)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence CorrespondenceBaseChange₂ HasImagQuadraticSplitAtTwo ProdAt Reps SplitsCompletelyIn)
open IwahoriModel.VH (UUa IsLocalUnitaryEmbedding)
open IwahoriModel.SG (Dat Lev Sh NaiveModuliObject PELLocalDataAtPlace OvL ValuedInNumberField HeckePointDescription)
open ReductionTowerBase
theorem packTOf (hPU : UnitaryLevelProduct) : PackTOf := by
  intro hU hCof hFK hUp hTC hRC hCU hL hV4 hSh hG hLF hD hJ hC hCJP hCJE hObj hOrd hTr hCmp F _ _ _ hIQ hUnr
  obtain ⟨c, g, e𝒢, eΓ, hι, hε, hK, hUS⟩ := hU F hIQ hUnr
  refine ⟨g, hCof F c g e𝒢 hε hK, fun p Φ hp hΦ => ?_⟩
  obtain ⟨t, ht, σ, m, hm, hall⟩ := base_tw hL hV4 hSh hOrd hTr hCmp hIQ hUnr c p Φ hp hΦ
  have hp0 := hp.pos
  refine ⟨(4 * Rank.r + 10) * (m * p), by positivity, fun n hn0 hmn => ?_⟩
  have hn : 4 * Rank.r + 10 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.le_of_dvd hn0 hmn)
  have hmp : m * p ∣ n := dvd_trans (dvd_mul_left _ _) hmn
  have hpn : p ∣ n := dvd_trans (dvd_mul_left _ _) hmp
  obtain ⟨bad, hbad⟩ := hall n hn (dvd_trans (dvd_mul_right _ _) hmp)
  refine ⟨bad, fun ℓ hℓ hℓb hsplit ι _ w j hrep hj => ?_⟩
  have hcard := hRC F ℓ ι w hℓ hsplit hrep
  refine ⟨hcard, fun e => ?_⟩
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
  have hB := hbad ℓ hℓ hℓb hsplit
  rw [← hcard] at hB
  obtain ⟨B, u, X₀, U₀, rfl, hσ, hidx, hord, hmeet, hcpt, ⟨cvd⟩, hspc⟩ := hB
  obtain ⟨a, lw, hcov, hlw⟩ := idx_ex c B.L u hidx w hrep
  have hN : 0 < n * p ^ e := by positivity
  have hN' : 4 * Rank.r + 10 ≤ n * p ^ e := le_trans hn (Nat.le_mul_of_pos_right _ (by positivity))
  have hℓn : ¬ B.L.l ∣ n := X₀.hn
  have hℓN : ¬ B.L.l ∣ n * p ^ e := fun h => (hℓ.dvd_mul.1 h).elim hℓn fun h => hℓn ((hℓ.dvd_of_dvd_pow h).trans hpn)
  obtain ⟨k1, k2, k3, k4⟩ := hFK c.k c.D n t p e (by omega) ht hp hN (by omega) hpn
  rw [← k1] at k2 k3 k4
  have hKi : (g.K (n * p ^ e)).map e𝒢.toMonoidHom = Kof c ((principalLevelOfType c.D n t (by omega) ht).full (n * p ^ e) hN) := by
    rw [hK _ t hN' ht, Kof, Kof, k1]
  obtain ⟨X, π, πA, πs, hk, hfin, het, hsur, hobj, sqA, ovA, sqs, ovs, hO⟩ := hUp B.toTowerBaseData _ _ (n * p ^ e) hN X₀ hℓN
  have hnu : IsUnit (n : B.O₀) := X₀.ok.1
  have hpu : IsUnit (p : B.O₀) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hpn) hnu
  obtain ⟨Δ, _, _, τ, hpg, hgal⟩ := gal_ex hG hLF X₀ X π hk p e (by show IsUnit ((1 : ℕ) : B.O₀); simp)
    (by show IsUnit ((1 * (n * p ^ e) : ℕ) : B.O₀); push_cast; rw [one_mul]; exact hnu.mul (hpu.pow e)) k2 k3 k4
  have hd : IsUnit (c.sC c.D.dis) := by
    rw [← hσ]; exact X₀.ok.2.2.map (σ.comp (B.𝒪.subtype.comp B.r))
  refine ⟨fun v => prod_ex hD c g e𝒢 hε _ _ hKi B.L (a v) (w v) (lw v) (j v) (hlw v (j v) (hj v)) X.hn X.ht X.hm hd, ?_⟩
  obtain ⟨T, V, b', cb, hT, hb', hcb, hcor⟩ := cplx_ex hTC hCU hJ hC hCJP hCJE hUnr c g e𝒢 eΓ hι hε _ B _ hKi
    (hUS _ _ hKi) _ X σ hσ w j hj a lw hlw B.L.l fun v => (hsplit (w v) (hrep.1 v).1).2
  have hw : ∀ v v', v ≠ v' → w v' ≠ w v ∧ w v' ≠ UnitaryLift.cP (w v) := fun v v' h =>
    not_or.1 fun h' => h ((hrep.2 (w v') (hrep.1 v').1).unique h' (Or.inl rfl))
  have ha : ∀ v v', v ≠ v' → a v' ≠ a v ∧ a v' ≠ B.L.c (a v) := fun v v' h =>
    not_or.1 fun h' => h ((hcov (a v')).unique h' (Or.inl rfl))
  let W : Tower p ι Φ :=
    { b := B.toTowerBaseData, E := F, w := a, v := w, lw := lw, cov := hcov
      comm := fun v v' h => comm_ex hPU c B.L (lw v) (lw v') (j v) (j v') (hlw v _ (hj v)) (hlw v' _ (hj v')) (hj v) (hj v')
        (hw v v' h).1 (hw v v' h).2
      off := fun v v' h => off_ex (lw v) (lw v') (ha v v' h).1 (ha v v' h).2
      ne := hne, pu := hpu, i₀ := principalLevelOfType c.D n t (by omega) ht, i := (principalLevelOfType c.D n t (by omega) ht).full (n * p ^ e) hN
      t_eq := rfl, le := k2, X₀ := X₀, X := X, π := π, hk := hk
      fin := hfin, et := het, sur := hsur, obj := hobj, Δ := Δ, isPGroup₂ := hpg, σ := τ, gal := hgal
      πA := πA, sqA := sqA, ovA := ovA, πs := πs, sqs := sqs, ovs := ovs, U₀ := U₀, ord₀ := hord
      ord := (hO U₀ hord).1, meet := (hO U₀ hord).2 hmeet, cpt := hcpt, cvd := cvd, spc := hspc }
  exact ⟨W, T, V, σ, b', cb, rfl, hT, hb', hcb, hcor⟩
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open _root_.MiddleDegreeVanishing (CorrespondenceBaseChange₂)
open NumberFieldLocalDvr CorrespondenceComplexBaseChange
theorem packOf : PackOf := by
  intro hU hL hCU hV4 hSh hCL hCJP hCJE hObj hClo hOrd hTr hCmp hSI F _ _ _ hIQ hUnr hCod
  obtain ⟨c, g, e𝒢, eΓ, hι, hε, hK⟩ := hU F hIQ hUnr
  refine ⟨g, fun p _ => ?_⟩
  obtain ⟨sQ, σ, hσ⟩ := exists_sQ c.sC c.sC_inj
  obtain ⟨t, ht, m, hm, hall⟩ := hV4 F hUnr hCod c sQ σ hσ p Fact.out
  refine ⟨(4 * Rank.r + 10) * m, by positivity, fun n hn0 hmn => ?_⟩
  have hn : 4 * Rank.r + 10 ≤ n := le_trans (Nat.le_mul_of_pos_right _ hm) (Nat.le_of_dvd hn0 hmn)
  obtain ⟨R, _, _, ψ, s₀, S, hψ, hs₀, hft, hok, hsm, ⟨Sx, jM, jS, hpb, hjc, hpt⟩, r, hr, hV⟩ :=
    hall n hn (dvd_trans (dvd_mul_left m _) hmn)
  have hσ' : (σ.comp ψ).comp s₀ = c.sC := by rw [RingHom.comp_assoc, hs₀, hσ]
  obtain ⟨hKn, hUS⟩ := hK n t hn ht
  have hdm : 0 < Rank.r ^ 2 * Fintype.card (InfinitePlace F) := Nat.mul_pos (pow_pos Rank.pos 2) Fintype.card_pos
  revert Sx
  rw [hσ']
  intro Sx jM jS hpb hjc hpt
  obtain ⟨V, e, eD, hVf, hγ, hP⟩ := hUS Sx
  obtain ⟨Xb, fb, jX, hjX, hXb, hjf⟩ := hCmp R S.X S.f (IwahoriModel.ModuliPoints.CMPointLiftSpread.quasiProjective_shimuraModel S) (UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (IwahoriModel.ModuliPoints.CMPointLiftSpread.quasiProjective_shimuraModel S)).1
  haveI := hjX
  haveI : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) (jX ≫ fb) := hjf ▸ hsm
  obtain ⟨hSt, hIn⟩ := hSI p
  obtain ⟨r', hr', hSt'⟩ := hSt R (AlgebraicClosure ℚ) ψ hψ (by exact_mod_cast (Fact.out : p.Prime).ne_zero) fb hXb jX (Rank.r ^ 2 * Fintype.card (InfinitePlace F))
  obtain ⟨bad₁, hLoc⟩ := hL F c hUnr
  obtain ⟨bad₂, hOrd'⟩ := hOrd F c _ R ψ σ s₀ S (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) hIQ hUnr hψ hσ' hok
  obtain ⟨bad₃, hρ⟩ := hTr.2 R ψ (r * r') (by rw [map_mul]; exact mul_ne_zero (fun h => hr (hψ (h.trans (map_zero ψ).symm))) (fun h => hr' (hψ (h.trans (map_zero ψ).symm))))
  refine ⟨V, bad₁ ∪ bad₂ ∪ bad₃ ∪ n.primeFactors ∪ t.primeFactors, fun ℓ hℓ hbad hsplit ι _ w j hrep hj => ?_⟩
  simp only [Finset.mem_union, not_or, Nat.mem_primeFactors, not_and] at hbad
  obtain ⟨⟨⟨⟨hb₁, hb₂⟩, hb₃⟩, hbn⟩, hbt⟩ := hbad
  obtain ⟨𝒪, _, hℓ𝒪⟩ := hTr.1 ℓ hℓ
  obtain ⟨ρ, hρψ, hρu⟩ := hρ ℓ hℓ hb₃ 𝒪 hℓ𝒪
  have hn' : ¬ ℓ ∣ n := fun h => hbn hℓ h (by omega)
  have ht' : ¬ ℓ ∣ t := fun h => hbt hℓ h (by omega)
  have hOrdℓ := hOrd' ℓ hℓ hb₂ hsplit 𝒪 ρ hρψ hℓ𝒪
  have hLocℓ := hLoc ℓ hℓ hb₁ hsplit
  have hs₀inj : Function.Injective s₀ := fun x y h => c.sC_inj (by rw [← hσ']; simp [h])
  obtain ⟨O₀, _, _, _, _, _, M₀, _, r₀, hloc, hr₀inj, hr₀ρ, halgInj, hnf, halg, hℓO₀⟩ := locDVR R ψ hψ 𝒪 ρ hρψ ℓ hℓ hℓ𝒪
  let lev := principalLevelOfType c.D n t (by omega) ht
  let s₀' := (algebraMap R O₀).comp s₀
  have inj' : Function.Injective s₀' := halgInj.comp hs₀inj
  have ok' : lev.Ok s₀' := by
    have h1 : IsUnit (n : R) := hok.1
    have h2 : IsUnit (t : R) := hok.2.1
    have h1' : IsUnit (n : O₀) := by simpa using h1.map (algebraMap R O₀)
    have h2' : IsUnit (t : O₀) := by simpa using h2.map (algebraMap R O₀)
    exact ⟨h1', h2', hok.2.2.map (algebraMap R O₀)⟩
  obtain ⟨L, u, hLl, hov, hu1, hu2, huinj, hW⟩ := hLocℓ O₀ s₀' hℓO₀
  obtain ⟨S₀, jM₀, j₀, hpb₀, hjc₀, hpt₀⟩ := ((hSh c.k c.D lev R s₀ hs₀inj hok).2 S).1 O₀ M₀
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := Rank.r ^ 2 * Fintype.card (InfinitePlace F))
  haveI : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) S₀.f :=
    MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) f) hpb₀ hsm
  obtain ⟨Xb₀, fb₀, jX₀, hjX₀, hXb₀, hjf₀⟩ := hCmp O₀ S₀.X S₀.f (IwahoriModel.ModuliPoints.CMPointLiftSpread.quasiProjective_shimuraModel S₀) (UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (IwahoriModel.ModuliPoints.CMPointLiftSpread.quasiProjective_shimuraModel S₀)).1
  haveI := hjX₀
  have hℓ1 : ¬ L.l ∣ 1 := by rw [hLl]; exact hℓ.not_dvd_one
  let cx : IsogenyCorrespondence.Cx := ⟨c.k, c.D, lev, L, O₀, s₀', inj', ok', hov, hLl ▸ hn', hLl ▸ ht', hℓ1, S₀, (Rank.r ^ 2 * Fintype.card (InfinitePlace F)), Xb₀, fb₀, hXb₀, jX₀, hjf₀⟩
  obtain ⟨A, aA, hsqA⟩ := IsogenyCorrespondence.ambEx cx (AlgebraicClosure ℚ) 𝒪 r₀ hr₀inj halg inferInstance hnf
  haveI := hloc
  have lws : ∀ j, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : AutomorphyLiftingStatement.Pl E), Nonempty (SG.PELLocalDataAtPlace c.D L j v) :=
    fun j => let ⟨W, _⟩ := hW j; ⟨F, _, _, u j, ⟨W⟩⟩
  let cy : IsogenyCorrespondence.Cy := ⟨cx, AlgebraicClosure ℚ, 𝒪, r₀, hr₀inj, halg, inferInstance, hnf, lws, A, aA, hsqA⟩
  have hidx : ∀ v, ∃ j, u j = w v := fun v =>
    cover_places c hℓ u huinj (fun j => (hu1 j).1) (w v) ((hrep.1 v).1)
  choose a ha using hidx
  have hcov : ∀ j : c.D.I, ∃ v, j = a v ∨ j = L.c (a v) := by
    intro j
    obtain ⟨v, hv, -⟩ := hrep.2 (u j) (hu1 j).1
    refine ⟨v, hv.imp (fun h => huinj (h.trans (ha v).symm)) (fun h => huinj ?_)⟩
    rw [h, ← ha v, hu2]
  have hlw : ∀ v, ∃ W : SG.PELLocalDataAtPlace c.D L (a v) (w v), ∀ (jl : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv F (w v)) →* IwahoriModel.VH.UUa F),
      IwahoriModel.VH.IsLocalUnitaryEmbedding (w v) jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1 := by
    intro v
    obtain ⟨W, hW1, -⟩ := hW (a v)
    have key : ∀ y (_ : u (a v) = y), ∃ W : SG.PELLocalDataAtPlace c.D L (a v) y, ∀ (jl : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv F y) →* IwahoriModel.VH.UUa F),
        IwahoriModel.VH.IsLocalUnitaryEmbedding y jl → ∀ δ, (c.eG (W.inc δ)).1 = (jl δ).1 := by
      rintro _ rfl; exact ⟨W, hW1⟩
    exact key _ (ha v)
  choose lw hlw using hlw
  have hpbO₀ : IsPullback (aA ≫ j₀) A.f S.f (specMapOfRingHom₂ ρ) := by
    have := hsqA.paste_horiz hpb₀
    rwa [specMap_comp_specMap₄, hr₀ρ] at this
  have hpbZ : IsPullback (A.i ≫ aA ≫ j₀) A.fs S.f (specMapOfRingHom₂ ((residue 𝒪).comp ρ)) := by
    have := A.sqs.paste_horiz hpbO₀
    rwa [specMap_comp_specMap₄] at this
  have exists_place_above₆ : ∀ x : A.Pts, (x.1 ≫ A.i ≫ aA) ≫ S₀.f = specMapOfRingHom₂ cy.sκ := fun x => by
    rw [Category.assoc, Category.assoc, hsqA.w, reassoc_of% A.sqs.w, reassoc_of% x.2, specMap_comp_specMap₄]
  have hk : cy.sκ.comp (algebraMap R O₀) = (residue 𝒪).comp ρ := by rw [← hr₀ρ]; rfl
  have hAt : ∀ (x : A.Pts) (v : SG.NaiveModuliObject lev cy.κ), cy.AtK x v ↔
      x.1 ≫ (A.i ≫ aA ≫ j₀) ≫ S.c = S.pt ((residue 𝒪).comp ρ) v := fun x v => by
    have h := bridge S S₀ jM₀ j₀ (algebraMap R O₀) hjc₀ hpt₀ cy.sκ (x.1 ≫ A.i ≫ aA) (exists_place_above₆ x) v
    rw [hk] at h
    show (x.1 ≫ A.i ≫ aA) ≫ S₀.c = S₀.pt cy.sκ v ↔ _
    simpa only [Category.assoc] using h
  have hclo : ∀ U : Set cy.A.Xs, IsClopen U → U.Nonempty → ∃ (x : cy.A.Pts) (u : SG.NaiveModuliObject cy.i cy.κ), x.pt ∈ U ∧ cy.AtK x u ∧
      Nat.card {y : u.X.P cy.κ // cy.L.l • y = 0} = cy.L.l ^ cy.D.g := fun U hU1 hU2 => by
    obtain ⟨z, v, hz1, hzU, hzc, hcard⟩ := hOrdℓ A.Xs A.fs (A.i ≫ aA ≫ j₀) hpbZ U hU1 hU2
    refine ⟨⟨z, hz1⟩, v, hzU, (hAt ⟨z, hz1⟩ v).2 hzc, ?_⟩
    show Nat.card {y : v.X.P cy.κ // L.l • y = 0} = L.l ^ c.D.g
    rw [hLl]; exact hcard
  obtain ⟨G, hRestrictionMapsStabilizers, hY, hJ⟩ := hCL cy ι a F w lw hdm hcov hclo
  haveI : IsAlgClosed cy.κ := EtaleCohomologyTheory.Trait.cl' (O := 𝒪) (K := AlgebraicClosure ℚ)
  have hAρ : (algebraMap 𝒪 (AlgebraicClosure ℚ)).comp ρ = ψ := hρψ
  rw [map_mul] at hρu
  have hpbO : IsPullback (aA ≫ j₀) A.f (jX ≫ fb) (specMapOfRingHom₂ ρ) := hjf ▸ hpbO₀
  obtain ⟨hpu, -, hinjA⟩ := hSt' 𝒪 ρ hAρ (isUnit_of_mul_isUnit_right hρu) (aA ≫ j₀) A.f hpbO A.g A.fe A.sqe A.i A.fs A.sqs
  have hℓκ : ((ℓ : ℕ) : cy.κ) = 0 := by simpa using (IsLocalRing.residue_eq_zero_iff _).2 hℓ𝒪
  have hrκ : ((residue 𝒪).comp ρ) r ≠ 0 := ((isUnit_of_mul_isUnit_left hρu).map (residue 𝒪)).ne_zero
  obtain ⟨U₀, hU₀, hcpt⟩ := hV ℓ cy.κ ((residue 𝒪).comp ρ) hℓ hℓκ hrκ A.Xs A.fs (A.i ≫ aA ≫ j₀) hpbZ
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := Rank.r ^ 2 * Fintype.card (InfinitePlace F))
  haveI : SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) A.fs :=
    MorphismProperty.of_isPullback (P := fun {_ _} f => SmoothOfRelativeDimension (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) f) A.sqs A.sm
  have hpκ : ((p : ℕ) : cy.κ) ≠ 0 := by simpa using (hpu.map (residue 𝒪)).ne_zero
  have hinjY := hIn cy.κ (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) A.Xs A.fs U₀ hpκ hcpt
  have hkey : ∀ x : A.Pts, x.pt ∈ (⋃ v, (G v).Y) ↔ x.pt ∉ (U₀ : Set A.Xs) := fun x => by
    obtain ⟨u', hu'⟩ := S₀.pt_surj cy.sκ ((x.1 ≫ A.i ≫ aA) ≫ S₀.c) (by simpa [SG.Sh.f] using exists_place_above₆ x)
    have hA : cy.AtK x u' := hu'.symm
    have h2 := hU₀ x.1 u' x.2 ((hAt x u').1 hA)
    have h3 := top_le_pre x.1 U₀
    have h4 : Nat.card {y : u'.X.P cy.κ // cy.L.l • y = 0} = cy.L.l ^ cy.D.g ↔ x.pt ∈ (U₀ : Set A.Xs) := by
      show Nat.card {y : u'.X.P cy.κ // L.l • y = 0} = L.l ^ c.D.g ↔ _
      rw [hLl]
      exact h2.symm.trans h3
    exact (hY x u' hA).trans (not_congr h4)
  have hset : (⋃ v, (G v).Y) = ((U₀ : Set A.Xs))ᶜ := by
    have : Smooth A.fs := SmoothOfRelativeDimension.smooth (n := Rank.r ^ 2 * Fintype.card (InfinitePlace F)) (f := A.fs)
    have C := (hClo cy.κ A.Xs A.fs).2.1
    exact Set.Subset.antisymm
      (C _ _ (isClosed_iUnion_of_finite fun v => (G v).clY) U₀.isOpen.isClosed_compl fun x hx => (hkey x).1 hx)
      (C _ _ U₀.isOpen.isClosed_compl (isClosed_iUnion_of_finite fun v => (G v).clY) fun x hx => (hkey x).2 hx)
  have hE : IsPullback (A.g ≫ aA ≫ j₀) A.fe S.f (specMapOfRingHom₂ ψ) := by
    have := A.sqe.paste_horiz hpbO₀
    rwa [specMap_comp_specMap₄, hAρ] at this
  obtain ⟨bSC, hbSC, hbSCj⟩ : ∃ bSC : Sx.X ⟶ A.Xe, IsPullback bSC Sx.f A.fe (specMapOfRingHom₂ σ) ∧ bSC ≫ A.g ≫ aA ≫ j₀ = jS :=
    base_ex hE (by rw [specMap_comp_specMap₄]; exact hpb)
  have hb' : IsPullback (e.hom ≫ bSC) (V.j ≫ V.f) A.fe (specMapOfRingHom₂ σ) := isPullback_iso_comp hbSC e hVf
  have hcb : ∀ v i, ∃ cb : CorrespondenceBaseChange₂ ((G v).T i).d₁ ((G v).T i).d₂ (e.hom ≫ bSC), cb.c₁ ≫ V.j ≫ V.f = cb.c₂ ≫ V.j ≫ V.f :=
    fun v i => correspondenceBaseChange₂_ex ((G v).T i) (V.j ≫ V.f) σ (e.hom ≫ bSC) hb'
  choose cb hcb using hcb
  refine ⟨𝒪, AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance, inferInstance, A, G, σ, e.hom ≫ bSC, cb, hb', hpu,
    hRestrictionMapsStabilizers, hinjA, fun Y₀ i _ hi b hb => hinjY i (hi.trans hset) b hb, hcb, ?_⟩
  intro v i h1 h4
  obtain ⟨J, bJ, hbJ, hbJ1⟩ := hJ v i h1 h4
  obtain ⟨δ, hδ⟩ := exists_isUniformiserDiagonal (w v) (hsplit (w v) (hrep.1 v).1).2 i
  refine ⟨δ, ?_⟩
  have hδT : δ ∈ _root_.UnitarySimilitudeShimura.HeckeDoubleCoset₂ (w v) (2 * Rank.r) i := DoubleCosetOrbits.mem_Tset_of_isUniformiserDiagonal hδ
  let sO : O₀ →+* ℂ := σ.comp (𝒪.subtype.comp r₀)
  have hsinj : Function.Injective sO := σ.injective.comp (Subtype.val_injective.comp hr₀inj)
  have hsr : sO.comp (algebraMap R O₀) = σ.comp ψ := RingHom.ext fun x => by
    show σ ((r₀ (algebraMap R O₀ x) : 𝒪) : AlgebraicClosure ℚ) = σ (ψ x)
    have h1 : r₀ (algebraMap R O₀ x) = ρ x := RingHom.congr_fun hr₀ρ x
    rw [h1, ← RingHom.congr_fun hρψ x]; rfl
  have hsO : sO.comp s₀' = c.sC := by
    show sO.comp ((algebraMap R O₀).comp s₀) = _
    rw [← RingHom.comp_assoc, hsr, hσ']
  have hpbS : IsPullback (bSC ≫ A.g ≫ aA) Sx.f S₀.f (specMapOfRingHom₂ sO) := by
    have := hbSC.paste_horiz (A.sqe.paste_horiz hsqA)
    rw [specMap_comp_specMap₄, specMap_comp_specMap₄] at this
    exact this
  have hobj : ∀ (o : SG.NaiveModuliObject lev ℂ) (y : Sp ℂ ⟶ Sx.X), y ≫ Sx.c = Sx.pt (RingHom.id ℂ) o →
      y ≫ (bSC ≫ A.g ≫ aA) ≫ S₀.c = S₀.pt sO o := fun o y hy => by
    have hyf : y ≫ Sx.f = 𝟙 _ := by
      have h := Sx.pt_over (RingHom.id ℂ) o
      rw [← hy, Category.assoc] at h
      exact h.trans (Spec.map_id _)
    have hx : (y ≫ bSC ≫ A.g ≫ aA) ≫ S₀.f = specMapOfRingHom₂ sO := by
      rw [Category.assoc, hpbS.w, ← Category.assoc, hyf, Category.id_comp]
    have h1 : (y ≫ bSC ≫ A.g ≫ aA) ≫ j₀ = y ≫ jS := by
      simp only [Category.assoc]; rw [hbSCj]
    have h2 : (y ≫ bSC ≫ A.g ≫ aA) ≫ j₀ ≫ S.c = S.pt (sO.comp (algebraMap R O₀)) o := by
      rw [← Category.assoc, h1, Category.assoc, hjc, ← Category.assoc, hy]
      exact (hpt ℂ (RingHom.id ℂ) o).trans (by rw [hsr, RingHom.id_comp])
    have h3 := (bridge S S₀ jM₀ j₀ (algebraMap R O₀) hjc₀ hpt₀ sO _ hx o).2 h2
    rwa [Category.assoc] at h3
  have hpbC : IsPullback ((cb v i).bC ≫ ((G v).T i).gC ≫ bJ) (cb v i).c₂ J.c₂ (e.hom ≫ bSC ≫ A.g ≫ aA) := by
    have := (cb v i).sq₂.paste_horiz (((G v).T i).sq₂.paste_horiz hbJ)
    rw [Category.assoc] at this
    exact this
  have hc1 : (cb v i).c₁ ≫ e.hom ≫ bSC ≫ A.g ≫ aA = ((cb v i).bC ≫ ((G v).T i).gC ≫ bJ) ≫ J.c₁ := by
    have h1 := (cb v i).w₁
    rw [reassoc_of% h1, reassoc_of% ((G v).T i).w₁, hbJ1]
    simp only [Category.assoc]
  have geq : e𝒢.symm (c.eG ((lw v).inc δ)) = g.ε (j v δ) :=
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext ((hlw v (j v) (hj v) δ).trans (hε _).symm))
  have := hCU F c g e𝒢 eΓ n t hn _ ht V Sx e eD L O₀ s₀' inj' ok' hov (hLl ▸ hn') (hLl ▸ ht') hℓ1 S₀ (Rank.r ^ 2 * Fintype.card (InfinitePlace F)) Xb₀ fb₀ hXb₀ jX₀ hjf₀ sO
    (bSC ≫ A.g ≫ aA) (a v) (w v) (lw v) i J δ _ _ (cb v i).c₁ (cb v i).c₂ hUnr hKn hVf hε hsinj hsO hpbS hobj hP hγ hι (hlw v) h1 h4 hδT
    (hcb v i).symm hpbC hc1 hCJP hCJE
  rw [geq] at this
  exact ⟨hδ, this⟩
end IwahoriModel
end
end
