import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.TraceComputation
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.Statement
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace EichlerShimuraIwahori.LocalPropertyRestriction
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem tr {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (o : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, ρ' g = ρ g) :
    (SSt H ρ → SSt H ρ') ∧ (DeR H ρ → DeR H ρ') ∧ (IsHodgeTateLocal H ρ → IsHodgeTateLocal H ρ' ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H ρ' γ M) ∧
    ∀ r N, IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H ρ' r N := by
  obtain ⟨-, a, b, c, d⟩ := (PadicHodge.local_admissibility_laws p).res n H H ρ ρ' 1 1 o (fun g hg => by simpa using hg)
    (fun g hg => by simpa using e g hg)
  exact ⟨a, b, fun h => ⟨(c h).1, fun γ M => by simpa using (c h).2 γ M⟩, fun r N h => by simpa using d r N h⟩

theorem rs {H H' : Subgroup (Γ p)} {ρ : LRep p n} (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) :
    (SSt H ρ → SSt H' ρ) ∧ (DeR H ρ → DeR H' ρ) ∧ (IsHodgeTateLocal H ρ → IsHodgeTateLocal H' ρ ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H' ρ γ M) ∧
    ∀ r N, IsWeilDeligneRepOf H ρ r N → IsWeilDeligneRepOf H' ρ r N := by
  obtain ⟨-, a, b, c, d⟩ := (PadicHodge.local_admissibility_laws p).res n H H' ρ ρ 1 1 o (fun g hg => by simpa using le hg)
    (fun g _ => by simp)
  exact ⟨a, b, fun h => ⟨(c h).1, fun γ M => by simpa using (c h).2 γ M⟩, fun r N h => by simpa using d r N h⟩

theorem isRepL_tr {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : IsRepL H ρ) (le : H' ≤ H)
    (o : IsOpen (H' : Set (Γ p))) (e : ∀ g ∈ H', ρ' g = ρ g) : IsRepL H' ρ' := by
  refine ⟨o, fun a ha b hb => ?_, ?_⟩
  · rw [e a ha, e b hb, e _ (H'.mul_mem ha hb), h.2.1 a (le ha) b (le hb)]
  · exact (h.2.2.mono le).congr fun g hg => by rw [e g hg]

theorem integralLocal_of_le_of_eqOn {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : IsIntegralRepOn H ρ) (le : H' ≤ H)
    (e : ∀ g ∈ H', ρ' g = ρ g) : IsIntegralRepOn H' ρ' := fun g hg i j => by rw [e g hg]; exact h g (le hg) i j

theorem localType_of_le_of_eqOn {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} {J : Matrix (Fin n) (Fin n) ℤ} (h : SemistableCompatibility.TyL J H ρ)
    (le : H' ≤ H) (o : IsOpen (H' : Set (Γ p))) (e : ∀ g ∈ H', ρ' g = ρ g) : SemistableCompatibility.TyL J H' ρ' := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, (tr o e).2.2.2 _ _ ((rs o le).2.2.2 _ _ hr)⟩

theorem sSt_tr {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : SSt H ρ)
    (le : H' ≤ H) (o : IsOpen (H' : Set (Γ p))) (e : ∀ g ∈ H', ρ' g = ρ g) : SSt H' ρ' :=
  (tr o e).1 ((rs o le).1 h)

theorem genL_tr {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (h : SemistableCompatibility.IsWeilDeligneGeneric H ρ) (o : IsOpen (H : Set (Γ p)))
    (e : ∀ g ∈ H, ρ' g = ρ g) : SemistableCompatibility.IsWeilDeligneGeneric H ρ' := fun r N hw Y hY hN =>
  h r N ((tr (ρ := ρ') (ρ' := ρ) o fun g hg => (e g hg).symm).2.2.2 r N hw) Y hY hN

end EichlerShimuraIwahori.LocalPropertyRestriction
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace EichlerShimuraIwahori.LocalPropertyConjugation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem deg_conj_of {s g : Γ p} {a b : ℕ} (h : Deg (s * g * s⁻¹) a b) : Deg g a b := fun y hy => by
  have := h (s y) (by rwa [norm_gal])
  have e : (s * g * s⁻¹) (s y) = s (g y) := by simp [AlgEquiv.mul_apply]
  have e2 : s (g y ^ p ^ b - y ^ p ^ a) = s (g y) ^ p ^ b - s y ^ p ^ a := by simp
  rw [e, ← e2, norm_gal] at this
  exact this

theorem deg_conj {s g : Γ p} {a b : ℕ} : Deg (s * g * s⁻¹) a b ↔ Deg g a b :=
  ⟨deg_conj_of, fun h => deg_conj_of (s := s⁻¹) (by simpa [mul_assoc] using h)⟩

def cj (s : Γ p) (H : Subgroup (Γ p)) : Subgroup (Γ p) := H.comap (MulAut.conj s).toMonoidHom

theorem mem_conjSubgroup_galois_iff {s g : Γ p} {H : Subgroup (Γ p)} : g ∈ cj s H ↔ s * g * s⁻¹ ∈ H := Iff.rfl

theorem isOpen_conjSubgroup_galois {s : Γ p} {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) : IsOpen (cj s H : Set (Γ p)) :=
  o.preimage (by fun_prop : Continuous fun g : Γ p => s * g * s⁻¹)

theorem genL_conj {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (s : Γ p)
    (hG : ∀ U ≤ H, IsOpen (U : Set (Γ p)) → SemistableCompatibility.IsWeilDeligneGeneric U ρ) (o : IsOpen (H' : Set (Γ p)))
    (hs : ∀ g ∈ H', s⁻¹ * g * s ∈ H) (e : ∀ g ∈ H', ρ' g = ρ (s⁻¹ * g * s)) : SemistableCompatibility.IsWeilDeligneGeneric H' ρ' := by
  intro r N hw Y hY hN
  have le : cj s H' ≤ H := fun g hg => by simpa [mul_assoc] using hs _ (mem_conjSubgroup_galois_iff.1 hg)
  have w := ((PadicHodge.local_admissibility_laws p).res n H' (cj s H') ρ' ρ 1 s⁻¹ (isOpen_conjSubgroup_galois o) (fun g hg => by simpa using mem_conjSubgroup_galois_iff.1 hg)
    (fun g hg => by rw [e _ (by simpa using mem_conjSubgroup_galois_iff.1 hg)]; simp [mul_assoc])).2.2.2.2 r N hw
  refine hG _ le (isOpen_conjSubgroup_galois o) _ N w Y (fun g hg a b hd => ?_) hN
  simpa using hY _ (mem_conjSubgroup_galois_iff.1 hg) a b (deg_conj.2 hd)

end EichlerShimuraIwahori.LocalPropertyConjugation
end
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink

noncomputable section
namespace EichlerShimuraIwahori.LocalPropertyAllPlaces
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {j : Qb →+* Ql l} {P : Ideal Zb}

theorem genAt_of (hP : Ind j P) {k : Fld} [FiniteDimensional ℚ k] {σ : AutomorphyLiftingStatement.Rep n (Ol l)} {U : Subgroup (Γ l)}
    (hU : localGaloisComap j k P ≤ U) (hG : ∀ V ≤ U, IsOpen (V : Set (Γ l)) → SemistableCompatibility.IsWeilDeligneGeneric V (localPullbackRep j σ)) : SemistableCompatibility.GenAt k P σ := by
  intro j' hj'
  obtain ⟨γ, e⟩ := exists_gal hP.max hP hj'
  refine LocalPropertyConjugation.genL_conj γ hG (isOpen_localGaloisSubgroup hj' k) (fun g hg => hU ((mem_localSubgroup_iff_conj_mem hP hj' e g).1 hg)) fun g _ => ?_
  simp only [localPullbackRep, res_conj e g]

theorem semistable_of_pullback (hP : Ind j P) {k : Fld} [FiniteDimensional ℚ k] {σ : AutomorphyLiftingStatement.Rep n (Ol l)} {U : Subgroup (Γ l)}
    (hU : localGaloisComap j k P ≤ U) (hrep : IsRep (AutomorphyLiftingStatement.loc k P) σ) (hS : SSt U (localPullbackRep j σ)) : sst n l k P σ :=
  ⟨⟨inferInstance, hP.max, Ind.mem hP, hrep⟩, fun j' hj' =>
    (local_properties_change_embedding (PadicHodge.local_admissibility_laws l) hP hj' σ).2.1 ((LocalPropertyRestriction.rs (isOpen_localGaloisSubgroup hP k) hU).1 hS)⟩

theorem deRham_of_hasHodgeTateWeights (hP : Ind j P) {k : Fld} [FiniteDimensional ℚ k] {σ : AutomorphyLiftingStatement.Rep n (Ol l)} {U : Subgroup (Γ l)}
    (hU : localGaloisComap j k P ≤ U) (hD : DeR U (localPullbackRep j σ)) (M : (Qb →+* Ql l) → Multiset ℤ)
    (hM : ∀ γ : Γ l, HasHT U (localPullbackRep j σ) γ (M ((γ : Ql l →+* Ql l).comp j))) : PadicHodge.deRhamWithHodgeTateWeights n l k P σ M := by
  have r := LocalPropertyRestriction.rs (ρ := localPullbackRep j σ) (isOpen_localGaloisSubgroup hP k) hU
  exact deRham_of_one_embedding (PadicHodge.local_admissibility_laws l) hP inferInstance (r.2.1 hD) fun γ =>
    ((r.2.2.1 ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ hD)).2 γ _).1 (hM γ)

theorem weightsInBox_of_hasHodgeTateWeights (hP : Ind j P) {k : Fld} [FiniteDimensional ℚ k] {σ : AutomorphyLiftingStatement.Rep n (Ol l)} {U : Subgroup (Γ l)}
    {lo hi : ℤ} (hU : localGaloisComap j k P ≤ U) (hrep : IsRep (AutomorphyLiftingStatement.loc k P) σ) (hS : SSt U (localPullbackRep j σ))
    (hD : DeR U (localPullbackRep j σ)) (M : (Qb →+* Ql l) → Multiset ℤ)
    (hM : ∀ γ : Γ l, HasHT U (localPullbackRep j σ) γ (M ((γ : Ql l →+* Ql l).comp j)))
    (hb : ∀ j', Ind j' P → ∀ x ∈ M j', lo ≤ x ∧ x ≤ hi) : SemistableCompatibility.IsSemistableWeightsInRange n lo hi k P σ :=
  ⟨semistable_of_pullback hP hU hrep hS, M, deRham_of_hasHodgeTateWeights hP hU hD M hM, hb⟩

end EichlerShimuraIwahori.LocalPropertyAllPlaces
end
end
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace EichlerShimuraIwahori.FixedFieldOpenSubgroup
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem fd_fixed {U : Subgroup (Γ l)} (o : IsOpen (U : Set (Γ l))) :
    FiniteDimensional ℚ_[l] (IntermediateField.fixedField U) := by
  have c : IsClosed (U : Set (Γ l)) := U.isClosed_of_isOpen o
  rw [← InfiniteGalois.isOpen_iff_finite, InfiniteGalois.fixingSubgroup_fixedField ⟨U, c⟩]
  exact o

theorem fld_ex {ι : Type} [Finite ι] (H : ι → Subgroup (Γ l)) (ρ : ι → LRep l n) (h : ∀ i, IsRepL (H i) (ρ i)) :
    ∃ E₁ : IntermediateField ℚ_[l] (Qp l), FiniteDimensional ℚ_[l] E₁ ∧
      ∀ i, ∀ u ∈ H i, ∀ a b, (ρ i u).val a b ∈ E₁ := by
  choose U oU hU using fun i => W.fix_fld (h i)
  have : ∀ i, FiniteDimensional ℚ_[l] (IntermediateField.fixedField (U i)) := fun i => fd_fixed (oU i)
  refine ⟨⨆ i, IntermediateField.fixedField (U i), inferInstance, fun i u hu a b => ?_⟩
  refine (le_iSup (fun i => IntermediateField.fixedField (U i)) i) ?_
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  have := congrArg (fun M => M a b) (hU i g hg u hu)
  simpa using this

end EichlerShimuraIwahori.FixedFieldOpenSubgroup
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.V
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
structure ExtremeCellSystem (ν : TraitValuation O) (n B : ℕ) where
  X : IntegralModel₂ O K
  qp : X.QP
  J : Type
  [finJ : Fintype J]
  [decJ : DecidableEq J]
  Gn : Type
  [finG : Fintype Gn]
  Δ : DegreeFunctions ν X J
  U : Gn → ModelCorrespondence X X
  st : J → Gn
  mono : ∀ g j y' y, (U g).Rel y' y → Δ.deg j y ≤ Δ.deg j y'
  strict : ∀ j y' y, (U (st j)).Rel y' y → Δ.deg j y' = Δ.deg j y → ∃ m : ℕ, Δ.deg j y = m
  comm : ∀ g g', (U g).hk ∘ₗ (U g').hk = (U g').hk ∘ₗ (U g).hk
  Cl : Finset (J → ℕ)
  card : Cl.card ≤ B
  rounding₂ : ∀ (y : X.Pt) (d : J → ℕ), (∀ j, (d j : ℝ) - 1 / 2 < Δ.deg j y ∧ Δ.deg j y ≤ d j + 1 / 2) → d ∈ Cl
  Y : (J → ℕ) → X.M.Opens
  lim : ∀ d ∈ Cl, Δ.Lim n d (Y d)
  ext : ∀ d ∈ Cl, ∀ j, d j = 0 ∨ ∀ y, Δ.deg j y ≤ d j
attribute [instance] ExtremeCellSystem.finJ ExtremeCellSystem.decJ ExtremeCellSystem.finG
structure SemilinearAutomorphism (A : IntegralModel₂ O K) where
  σ : O ≃+* O
  τ : A.M ⟶ A.M
  [iso : IsIso τ]
  ov : τ ≫ A.f = A.f ≫ specMapOfRingHom₂ σ.toRingHom
  τG : A.G ⟶ A.G
  w : τG ≫ A.g = A.g ≫ τ
attribute [instance] SemilinearAutomorphism.iso
namespace SemilinearAutomorphism
variable {A : IntegralModel₂ O K} (θ : SemilinearAutomorphism A)
def pt (y : A.Pt) : A.Pt := ⟨specMapOfRingHom₂ θ.σ.symm.toRingHom ≫ y.1 ≫ θ.τ, by
  rw [Category.assoc, Category.assoc, θ.ov, ← Category.assoc y.1, y.2, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : θ.σ.symm.toRingHom.comp θ.σ.toRingHom = RingHom.id O := _root_.RingHom.ext fun x => θ.σ.symm_apply_apply x
  rw [this]; exact _root_.AlgebraicGeometry.Spec.map_id _⟩
def IsImagePoint (x x' : A.SpecialFibrePoints₂) : Prop := x'.1 = specMapOfRingHom₂ (ResidueField.mapEquiv θ.σ.symm).toRingHom ≫ x.1 ≫ θ.τ
def Fr (p r : ℕ) : Prop := p.Prime ∧ (p : O) ∈ maximalIdeal O ∧ ∀ a : O, θ.σ a ^ p ^ r - a ∈ maximalIdeal O
def Inv (a : AbstractPiece A.Pt) : Prop := ∀ y, (θ.pt y ∈ a.F ↔ y ∈ a.F) ∧ (θ.pt y ∈ a.N ↔ y ∈ a.N) ∧ (θ.pt y ∈ a.T ↔ y ∈ a.T) ∧
  (θ.pt y ∈ a.T' ↔ y ∈ a.T')
def Eqv {I : Type} (U : I → ModelCorrespondence A A) : Prop := ∀ g y, (U g).hk (Finsupp.single (θ.pt y) 1) =
  ((U g).hk (Finsupp.single y 1)).mapDomain θ.pt
def IsTh (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (b : ℤ) (T : _root_.Module.End Λ (_root_.NearbyCycles.HS Λ μ.B s b)) : Prop :=
  ∀ (μ' : ModelModification Λ A) (o : μ'.Over μ) (r : μ'.B.M ⟶ μ.B.M) (d : μ'.B.G ⟶ μ.B.G) (w : d ≫ μ.B.g = μ'.B.g ≫ r),
    r ≫ μ.a = μ'.a ≫ θ.τ → ∀ s' : TruncationPiece μ'.B.M, s'.TruncationPieceLeOver o.r s → s'.TruncationPieceLeOver r s →
    ∀ z, o.pul s s' b (T z) = (TruncationPiece.lo s' s (_root_.NearbyCycles.psi Λ r d w)).act z b
def IsAct {I : Type} (U : I → ModelCorrespondence A A) (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (b : ℤ)
    (ρ : MvPolynomial (Option I) ℤ →+* _root_.Module.End Λ (_root_.NearbyCycles.HS Λ μ.B s b)) : Prop :=
  NearbyCycles.IsAct U μ s b (ρ.comp (MvPolynomial.rename some).toRingHom) ∧ θ.IsTh μ s b (ρ (MvPolynomial.X none))
variable (Λ) in
def KlT {I : Type} (U : I → ModelCorrespondence A A) (u : MvPolynomial I ℤ) (f : MvPolynomial (Option I) ℤ) (a : AbstractPiece A.Pt) (b : ℤ) : Prop :=
  ∀ (μ : ModelModification Λ A) s ρ, μ.Reps s a → θ.IsAct U μ s b ρ → _root_.NearbyCycles.KillsAfterInverting ρ (MvPolynomial.rename some u) f
end SemilinearAutomorphism
section
variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)
def ExtremeCellSystem.u : MvPolynomial S.Gn ℤ := ∏ g, MvPolynomial.X g
def ExtremeCellSystem.low (d : S.J → ℕ) (c : ℚ) : Set S.X.Pt := {y | ∀ j, (d j : ℝ) - c < S.Δ.deg j y}
def ExtremeCellSystem.upp (d : S.J → ℕ) (e : ℚ) : Set S.X.Pt := {y | ∃ j, (d j : ℝ) + e < S.Δ.deg j y}
def ExtremeCellSystem.thickenedCellPiece (d : S.J → ℕ) : AbstractPiece S.X.Pt := _root_.NearbyCycles.AbstractPiece.cut (S.low d (1 / 2)) (S.low d (1 / 2) ∩ S.upp d (1 / 2))
def ExtremeCellSystem.col (d : S.J → ℕ) (c : ℚ) : AbstractPiece S.X.Pt := ⟨S.upp d 0, S.upp d 0, S.low d c, ∅, subset_rfl⟩
def ExtremeCellSystem.cell₃ (d : S.J → ℕ) : AbstractPiece S.X.Pt := ⟨S.upp d 0, {y | ∃ j, S.Δ.deg j y ≠ d j}, _root_.Set.univ, ∅,
  fun _ ⟨j, h⟩ => ⟨j, by rw [Rat.cast_zero, add_zero] at h; exact h.ne'⟩⟩
def ExtremeCellSystem.Ok (θ : SemilinearAutomorphism S.X) : Prop := (∀ j y, S.Δ.deg j (θ.pt y) = S.Δ.deg j y) ∧ θ.Eqv S.U
def ExtremeCellSystem.CellTwistedOperatorRelation (θ : SemilinearAutomorphism S.X) (d : S.J → ℕ) (g₁ g₂ : S.Gn) (c : ℤ) : Prop := ∃ ρ₁ ρ₂ : S.X.SpecialFibrePoints₂ → S.X.SpecialFibrePoints₂ →₀ ℤ,
  (S.U g₁).Red (S.Y d) (S.Y d) ρ₁ ∧ (S.U g₂).Red (S.Y d) (S.Y d) ρ₂ ∧
  ∀ x x' : S.X.SpecialFibrePoints₂, x.pt ∈ S.Y d → θ.IsImagePoint x x' → ρ₁ x' = c • ρ₂ x
def ExtremeCellSystem.pol (g₁ g₂ : S.Gn) (c : ℤ) : MvPolynomial (Option S.Gn) ℤ :=
  MvPolynomial.X (some g₁) * MvPolynomial.X none - _root_.MvPolynomial.C c * MvPolynomial.X (some g₂)
end
variable (Λ) (l : ℕ)
def T1 : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (θ : SemilinearAutomorphism A) (I : Type) (U : I → ModelCorrespondence A A), _root_.NearbyCycles.Fam Λ U → θ.Eqv U →
  (∀ (μ : ModelModification Λ A) s a b, μ.Reps s a → a.IsStablePiece U → θ.Inv a → ∃! ρ, θ.IsAct U μ s b ρ) ∧
  (∀ (μ' μ : ModelModification Λ A) (o : μ'.Over μ) s s' a a' b ρ ρ', μ.Reps s a → μ'.Reps s' a' → a.HasPieceMap a' → a.IsStablePiece U → a'.IsStablePiece U →
    θ.Inv a → θ.Inv a' → θ.IsAct U μ s b ρ → θ.IsAct U μ' s' b ρ' → ∀ f z, o.pul s s' b (ρ f z) = ρ' f (o.pul s s' b z)) ∧
  (∀ (μ : ModelModification Λ A) s a b ρ u f, μ.Reps s a → a.IsStablePiece U → θ.Inv a → θ.IsAct U μ s b ρ → _root_.NearbyCycles.KillsAfterInverting ρ (MvPolynomial.rename some u) f →
    θ.KlT Λ U u f a b) ∧
  ∀ (s : TruncationPiece A.M) a b T, (_root_.NearbyCycles.ModelModification.refl Λ A).Reps s a → θ.Inv a → θ.IsTh (_root_.NearbyCycles.ModelModification.refl Λ A) s b T →
    s.pre θ.τ = s ∧ ∀ z, T z = (TruncationPiece.lo s s (_root_.NearbyCycles.psi Λ θ.τ θ.τG θ.w)).act z b
def T2 : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (θ : SemilinearAutomorphism A) (I : Type) (U : I → ModelCorrespondence A A), _root_.NearbyCycles.Fam Λ U → θ.Eqv U →
  ∀ (u : MvPolynomial I ℤ) (f g : MvPolynomial (Option I) ℤ) (b : ℤ),
  (∀ a₁ a₂ a₃ : AbstractPiece A.Pt, AbstractPiece.IsAbstractPieceTriple a₁ a₂ a₃ → a₁.IsStablePiece U → a₂.IsStablePiece U → a₃.IsStablePiece U → θ.Inv a₁ → θ.Inv a₂ → θ.Inv a₃ →
    (∃ (μ : ModelModification Λ A) (s₁ s₂ s₃ : TruncationPiece μ.B.M), μ.Reps s₁ a₁ ∧ μ.Reps s₂ a₂ ∧ μ.Reps s₃ a₃) →
    θ.KlT Λ U u f a₁ b → θ.KlT Λ U u g a₃ b → θ.KlT Λ U u (f * g) a₂ b) ∧
  (∀ a a' : AbstractPiece A.Pt, a.HasPieceMap a' → (a'.F = a.F ∧ a'.N = a.N ∧ a'.L = a.L) ∨
      (a.N = a.F ∧ a'.F = ∅ ∧ a'.N = ∅ ∧ a'.T = a.T ∧ a'.T' = a.T' ∪ a.F) ∨
      (a'.F = a.F ∧ a.N ⊆ a'.N ∧ a.Nᶜ ∩ a.T ⊆ a'.Nᶜ ∧ a'.L = a.L) →
    a.IsStablePiece U → a'.IsStablePiece U → θ.Inv a → θ.Inv a' → (∃ (μ : ModelModification Λ A) (s s' : TruncationPiece μ.B.M), μ.Reps s a ∧ μ.Reps s' a') →
      (θ.KlT Λ U u f a b ↔ θ.KlT Λ U u f a' b)) ∧
  (∀ a : AbstractPiece A.Pt, θ.KlT Λ U u f a b → θ.KlT Λ U u (f * g) a b) ∧
  ∀ (a : AbstractPiece A.Pt) (f₀ : MvPolynomial I ℤ), _root_.NearbyCycles.KlA Λ U u f₀ a b → θ.KlT Λ U u (MvPolynomial.rename some f₀) a b
def ForAllSmoothGenericFibreSystems (P : ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (ν : TraitValuation O) (n B : ℕ),
    ExtremeCellSystem (K := K) ν n B → Prop) : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (ν : TraitValuation O) (n B : ℕ)
  (S : ExtremeCellSystem (K := K) ν n B), SmoothOfRelativeDimension n S.X.fG → P O K ν n B S
def T3 : Prop := ForAllSmoothGenericFibreSystems l fun _ _ _ _ _ _ _ _ _ S => ∀ (a : AbstractPiece S.X.Pt) (j : S.J) (m : ℕ) (e : ℚ), e < 1 → a.IsCuttablePiece S.Δ →
  a.IsStablePiece S.U → a.T ⊆ {y | (m : ℝ) < S.Δ.deg j y} → a.T ∩ {y | (m : ℝ) + e < S.Δ.deg j y} ⊆ a.T' → ∀ b, _root_.NearbyCycles.KlA Λ S.U S.u 1 a b
def T4 : Prop := ForAllSmoothGenericFibreSystems l fun _ _ _ _ _ _ _ _ _ S => ∀ (θ : SemilinearAutomorphism S.X), S.Ok θ → ∀ (d : S.J → ℕ) (f : MvPolynomial (Option S.Gn) ℤ)
  (b : ℤ), θ.KlT Λ S.U S.u f (S.cell₃ d) b → θ.KlT Λ S.U S.u f (S.thickenedCellPiece d) b
def T5 : Prop := ForAllSmoothGenericFibreSystems l fun _ _ _ _ _ _ _ _ B S => ∀ (θ : SemilinearAutomorphism S.X), S.Ok θ → ∀ (f : MvPolynomial (Option S.Gn) ℤ) (b : ℤ),
  (∀ d ∈ S.Cl, θ.KlT Λ S.U S.u f (S.thickenedCellPiece d) b) → θ.KlT Λ S.U S.u (f ^ B) (_root_.NearbyCycles.AbstractPiece.cut _root_.Set.univ ∅) b
def PullbackRealisedByPointCounts : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (θ : SemilinearAutomorphism A) (p r : ℕ) (s : TruncationPiece A.M) (β : A.SpecialFibrePoints₂ → A.SpecialFibrePoints₂),
  θ.Fr p r → IsSmoothLocusPiece A s → s.pre θ.τ = s → (∀ x, θ.IsImagePoint x (β x)) →
  IsRealisedByCorrespondence Λ A A s s (fun b => (TruncationPiece.lo s s (_root_.NearbyCycles.psi Λ θ.τ θ.τG θ.w)).actLinearMap b b) fun x => Finsupp.single (β x) 1
def CongruenceRelationOnCell : Prop := ForAllSmoothGenericFibreSystems l fun _ _ _ _ _ _ _ _ _ S => ∀ (θ : SemilinearAutomorphism S.X) (p r : ℕ), S.Ok θ → θ.Fr p r → ∀ d ∈ S.Cl,
  (∀ g₁ g₂ c, S.CellTwistedOperatorRelation θ d g₁ g₂ c → ∀ b, θ.KlT Λ S.U S.u (S.pol g₁ g₂ c) (S.cell₃ d) b) ∧
  ((∀ x : S.X.SpecialFibrePoints₂, x.pt ∈ S.Y d → θ.IsImagePoint x x) → ∀ b, θ.KlT Λ S.U S.u (MvPolynomial.X none - 1) (S.cell₃ d) b)
def PSp : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K), IsProj A.f →
  ∀ b, Function.Bijective (dgo Λ A (_root_.NearbyCycles.TruncationPiece.all _) (_root_.NearbyCycles.TruncationPiece.cut (spP A)) b)
def KillsGenericFibreCohomology {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B) (θ : SemilinearAutomorphism S.X) (f : MvPolynomial (Option S.Gn) ℤ) (b : ℤ) : Prop :=
  ∃ ρ : MvPolynomial (Option S.Gn) ℤ →+* _root_.Module.End Λ (_root_.EtaleCohomologyTheory.EtaleHypercohomology (done Λ S.X.G) b),
    (∀ g, IsHecke Λ (S.U g).d₁ (S.U g).d₂ b (ρ (MvPolynomial.X (some g)))) ∧ ρ (MvPolynomial.X none) = puL Λ θ.τG b ∧
    _root_.NearbyCycles.KillsAfterInverting ρ (MvPolynomial.rename some S.u) f
def SpecialToGenericFibre : Prop := ForAllSmoothGenericFibreSystems l fun _ _ _ _ _ _ _ _ _ S => IsProj S.X.f → ∀ (θ : SemilinearAutomorphism S.X), S.Ok θ → ∀ f b,
  θ.KlT Λ S.U S.u f (_root_.NearbyCycles.AbstractPiece.cut _root_.Set.univ ∅) b → KillsGenericFibreCohomology Λ S θ f b
def CoreT : Prop := ForAllSmoothGenericFibreSystems l fun _ _ _ _ _ _ _ _ B S => IsProj S.X.f → ∀ (θ : SemilinearAutomorphism S.X) (p r : ℕ), S.Ok θ → θ.Fr p r → ∀ b,
  (∀ (ι : Type) [Fintype ι] (g₁ g₂ : ι → S.Gn) (c : ι → ℤ), (∀ d ∈ S.Cl, ∃ i, S.CellTwistedOperatorRelation θ d (g₁ i) (g₂ i) (c i)) →
    KillsGenericFibreCohomology Λ S θ ((∏ i, S.pol (g₁ i) (g₂ i) (c i)) ^ B) b) ∧
  ((∀ x : S.X.SpecialFibrePoints₂, θ.IsImagePoint x x) → KillsGenericFibreCohomology Λ S θ ((MvPolynomial.X none - 1) ^ B) b)
theorem coreT_of (h2 : _root_.EichlerShimuraIwahori.V.T2 Λ l) (h4 : _root_.EichlerShimuraIwahori.V.T4 Λ l) (h5 : _root_.EichlerShimuraIwahori.V.T5 Λ l) (hc : CongruenceRelationOnCell Λ l) (hg : SpecialToGenericFibre Λ l) (hm : ModelProperties Λ l) : CoreT Λ l := by
  intro O K _ _ _ _ _ hl hL ν n B S hs hp θ p r ok fr b
  have fam : _root_.NearbyCycles.Fam Λ S.U := ⟨(hm O K hl hL).2.1 _ S.qp, S.comm⟩
  refine ⟨fun ι _ g₁ g₂ c hr => hg O K hl hL ν n B S hs hp θ ok _ b (h5 O K hl hL ν n B S hs θ ok _ b fun d hd => ?_),
    fun hx => hg O K hl hL ν n B S hs hp θ ok _ b (h5 O K hl hL ν n B S hs θ ok _ b fun d hd =>
      h4 O K hl hL ν n B S hs θ ok d _ b ((hc O K hl hL ν n B S hs θ p r ok fr d hd).2 (fun x _ => hx x) b))⟩
  classical
  obtain ⟨i, hi⟩ := hr d hd
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact (h2 O K hl hL _ θ _ S.U fam ok.2 S.u _ _ b).2.2.1 _
    (h4 O K hl hL ν n B S hs θ ok d _ b ((hc O K hl hL ν n B S hs θ p r ok fr d hd).1 _ _ _ hi b))
end EichlerShimuraIwahori.V
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace SandwichEigenvalueNilpotency

section
variable {L R : Type} [Field L] [Ring R] [Algebra L R]

theorem pow_smul_congr {V : Type} [AddCommGroup V] [Module R V] {A B : R} (h : ∀ v : V, A • v = B • v)
    (m : ℕ) (v : V) : A ^ m • v = B ^ m • v := by
  induction m generalizing v with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, mul_smul, mul_smul, h, ih]

theorem sandwich_sub_smul_nilpotent_of_eigenvector {V A₀ : Type} [AddCommGroup V] [Module L V] [Module R V] [IsScalarTower L R V]
    [AddCommGroup A₀] [Module L A₀] [Module R A₀] [IsScalarTower L R A₀] {e : R} {y₁ : A₀}
    (hid : ∀ v : V, e • e • v = e • v) (hline : ∀ a : A₀, ∃ c : L, e • a = c • y₁) (hy : e • y₁ = y₁)
    (hn : ∀ (X : R) (lam : L), (∀ a : A₀, X • a = lam • a) →
      ∃ m : ℕ, ∀ v : V, (e * X * e - lam • e) ^ m • v = 0)
    (X : R) (lam : L) (hX : X • y₁ = lam • y₁) :
    ∃ m : ℕ, ∀ v : V, (e * X * e - lam • e) ^ m • v = 0 := by
  let X' : R := e * X * e + lam • (1 - e)
  have hX' : ∀ a : A₀, X' • a = lam • a := fun a => by
    obtain ⟨c, hc⟩ := hline a
    simp only [X', add_smul, mul_smul, smul_assoc, sub_smul, one_smul, hc, smul_sub]
    rw [smul_comm X c, hX, smul_comm e c, smul_comm e lam, hy, smul_comm lam c]
    abel
  obtain ⟨m, hm⟩ := hn X' lam hX'
  refine ⟨m, fun v => ?_⟩
  rw [← hm v]
  refine pow_smul_congr (fun w => ?_) m v
  simp only [X', sub_smul, mul_smul, add_smul, smul_assoc, one_smul, smul_sub, smul_add, hid]
  abel
end

section
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem zero_of_nil {E T : Module.End L M} {s : L} (hs : s ≠ 0) {m : ℕ} (h : (E * T * E - s • E) ^ m = 0)
    {x : M} (hx : E x = x) (h0 : E (T x) = 0) : x = 0 := by
  have key : ∀ k : ℕ, ((E * T * E - s • E) ^ k) x = (-s) ^ k • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hx, h0,
        zero_sub, pow_succ, smul_neg, neg_smul, mul_smul, mul_comm]
      rw [smul_comm]
  have := key m
  rw [h, LinearMap.zero_apply] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.2 hs))
end

end SandwichEigenvalueNilpotency
end EichlerShimuraIwahori
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeTraceFixedVectors
open UnitarySimilitudeShimura UnitarySimilitudeShimura.Hk

variable {Γ : Type} [Group Γ] {L₁ L₂ : Subgroup Γ}

def pairMk (L₁ L₂ : Subgroup Γ) (p : (Γ ⧸ L₁) × (L₁ ⧸ L₂.subgroupOf L₁)) : Γ ⧸ L₂ :=
  ((p.1.out * (p.2.out : Γ) : Γ) : Γ ⧸ L₂)

theorem pairMk_inj (hle : L₂ ≤ L₁) : Function.Injective (pairMk L₁ L₂) := by
  rintro ⟨a, c⟩ ⟨a', c'⟩ h
  simp only [pairMk, QuotientGroup.eq] at h
  have h1 : a.out⁻¹ * a'.out ∈ L₁ := by
    have := hle h
    have e : a.out⁻¹ * a'.out = (c.out : Γ) * ((a.out * (c.out : Γ))⁻¹ * (a'.out * (c'.out : Γ))) *
        (c'.out : Γ)⁻¹ := by group
    rw [e]
    exact L₁.mul_mem (L₁.mul_mem c.out.2 this) (L₁.inv_mem c'.out.2)
  have ha : a = a' := by
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' a']
    exact QuotientGroup.eq.2 h1
  subst ha
  have h2 : (c.out : Γ)⁻¹ * (c'.out : Γ) ∈ L₂ := by
    have e : (c.out : Γ)⁻¹ * (c'.out : Γ) = (a.out * (c.out : Γ))⁻¹ * (a.out * (c'.out : Γ)) := by group
    rw [e]; exact h
  have : c = c' := by
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
    refine QuotientGroup.eq.2 ?_
    rw [Subgroup.mem_subgroupOf]
    simpa using h2
  rw [this]

theorem pairMk_surj (δ : Γ ⧸ L₂) :
    ∃ p, pairMk L₁ L₂ p = δ ∧ p.1 = ((δ.out : Γ) : Γ ⧸ L₁) := by
  set a : Γ ⧸ L₁ := ((δ.out : Γ) : Γ ⧸ L₁)
  have hm : a.out⁻¹ * δ.out ∈ L₁ := by
    have : ((a.out : Γ) : Γ ⧸ L₁) = ((δ.out : Γ) : Γ ⧸ L₁) := QuotientGroup.out_eq' a
    exact QuotientGroup.eq.1 this
  let c : L₁ ⧸ L₂.subgroupOf L₁ := ((⟨_, hm⟩ : L₁) : L₁ ⧸ L₂.subgroupOf L₁)
  refine ⟨(a, c), ?_, rfl⟩
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul (L₂.subgroupOf L₁) (⟨_, hm⟩ : L₁)
  have hb' : (c.out : Γ) = a.out⁻¹ * δ.out * ((b : L₁) : Γ) := by
    have := congrArg Subtype.val hb
    simpa [c] using this
  simp only [pairMk]
  rw [hb', ← QuotientGroup.out_eq' δ]
  refine QuotientGroup.eq.2 ?_
  have hb2 : ((b : L₁) : Γ) ∈ L₂ := (Subgroup.mem_subgroupOf).1 b.2
  have e : (a.out * (a.out⁻¹ * δ.out * ((b : L₁) : Γ)))⁻¹ * δ.out = ((b : L₁) : Γ)⁻¹ := by group
  rw [QuotientGroup.out_eq', e]
  exact L₂.inv_mem hb2

variable {R V : Type} [Field R] [AddCommGroup V] [Module R V] {ρ : Γ →* Module.End R V}

def levelTrace (L₁ L₂ : Subgroup Γ) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] (ρ : Γ →* Module.End R V) : Module.End R V :=
  ∑ c : L₁ ⧸ L₂.subgroupOf L₁, ρ (c.out : Γ)

theorem mem_img {φ : Γ → ℤ} (hφ : HFn L₁ φ) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] (δ : Γ ⧸ L₂)
    (h : φ δ.out ≠ 0) : δ ∈ ((sup hφ) ×ˢ (Finset.univ : Finset (L₁ ⧸ L₂.subgroupOf L₁))).image (pairMk L₁ L₂) := by
  obtain ⟨p, hp, hp1⟩ := pairMk_surj (L₁ := L₁) δ
  refine Finset.mem_image.2 ⟨p, Finset.mem_product.2 ⟨(mem_sup hφ).2 ?_, Finset.mem_univ _⟩, hp⟩
  rw [hp1, ← one_mul (QuotientGroup.mk _ : Γ ⧸ L₁).out, phi_out hφ, one_mul]
  exact h

theorem hFn_of_le (hle : L₂ ≤ L₁) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {φ : Γ → ℤ} (hφ : HFn L₁ φ) : HFn L₂ φ :=
  ⟨fun a ha g => hφ.1 a (hle ha) g, (Finset.finite_toSet _).subset fun δ h => mem_img hφ δ h⟩

theorem out_fix [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {x : V} (hx : x ∈ subgroupFixedVectors L₂ ρ) (g : Γ) :
    ρ ((g : Γ ⧸ L₂).out) x = ρ g x := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul L₂ g
  rw [ha, fix_mul hx _ a.2]

theorem tr_fix [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {x : V} (hx : x ∈ subgroupFixedVectors L₂ ρ) : levelTrace L₁ L₂ ρ x ∈ subgroupFixedVectors L₁ ρ := by
  refine mem_subgroupFixedVectors₂.2 fun b hb => ?_
  let b' : L₁ := ⟨b, hb⟩
  simp only [levelTrace, LinearMap.sum_apply, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm b') _ _ fun c => ?_
  simp only [MulAction.toPerm_apply]
  rw [← Module.End.mul_apply, ← map_mul]
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (L₂.subgroupOf L₁) (b' * c.out)
  have e : b' • c = ((b' * c.out : L₁) : L₁ ⧸ L₂.subgroupOf L₁) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [e, ha]
  have ha2 : ((a : L₁) : Γ) ∈ L₂ := (Subgroup.mem_subgroupOf).1 a.2
  simp only [Subgroup.coe_mul]
  exact (fix_mul hx _ ha2).symm

theorem hecke_levelTrace (hle : L₂ ≤ L₁) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {φ : Γ → ℤ} (hφ : HFn L₁ φ) {x : V}
    (hx : x ∈ subgroupFixedVectors L₂ ρ) : hk L₁ ρ φ (levelTrace L₁ L₂ ρ x) = hk L₂ ρ φ x := by
  have hφ₂ := hFn_of_le hle hφ
  have hA : ∀ δ ∉ sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')
  have hB : ∀ δ ∉ ((sup hφ) ×ˢ (Finset.univ : Finset (L₁ ⧸ L₂.subgroupOf L₁))).image (pairMk L₁ L₂),
      φ δ.out = 0 := fun δ h => by by_contra h'; exact h (mem_img hφ δ h')
  rw [hk_apply_eq_sum_of_support_subset φ _ hA, hk_apply_eq_sum_of_support_subset φ _ hB, Finset.sum_image fun p _ q _ h => pairMk_inj hle h,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [levelTrace, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have t := term hφ₂ hx 1 (a.out * (c.out : Γ))
  simp only [one_mul] at t
  simp only [pairMk]
  rw [t, (hφ.1 _ c.out.2 _).2, ← Module.End.mul_apply, ← map_mul]

theorem tr_of_fix [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {y : V} (hy : y ∈ subgroupFixedVectors L₁ ρ) :
    levelTrace L₁ L₂ ρ y = (Fintype.card (L₁ ⧸ L₂.subgroupOf L₁) : R) • y := by
  simp only [levelTrace, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun c _ => mem_subgroupFixedVectors₂.1 hy _ c.out.2, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R]

end HeckeTraceFixedVectors
end EichlerShimuraIwahori
end
end
section
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace FixedVectorTraceGalois
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.HeckeTraceFixedVectors

variable {Γ : Type} [Group Γ] {L₁ L₂ : Subgroup Γ} {F L V₀ : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup V₀] [Module F V₀] (R₀ : Γ →* Module.End F V₀)

theorem fix_le (hle : L₂ ≤ L₁) : subgroupFixedVectors L₁ R₀ ≤ subgroupFixedVectors L₂ R₀ := fun _ hx =>
  mem_subgroupFixedVectors₂.2 fun a ha => mem_subgroupFixedVectors₂.1 hx a (hle ha)

variable (L₁ L₂) in
def fixedVectorTrace [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] : subgroupFixedVectors L₂ R₀ →ₗ[F] subgroupFixedVectors L₁ R₀ :=
  ((levelTrace L₁ L₂ R₀) ∘ₗ (subgroupFixedVectors L₂ R₀).subtype).codRestrict (subgroupFixedVectors L₁ R₀) fun x => tr_fix x.2

variable (L) in
def fixedVectorTraceBaseChange (L₁ L₂ : Subgroup Γ) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] :
    L ⊗[F] subgroupFixedVectors L₂ R₀ →ₗ[L] L ⊗[F] subgroupFixedVectors L₁ R₀ := (fixedVectorTrace L₁ L₂ R₀).baseChange L

variable (L) in
def fixedVectorInclusionBaseChange (hle : L₂ ≤ L₁) : L ⊗[F] subgroupFixedVectors L₁ R₀ →ₗ[L] L ⊗[F] subgroupFixedVectors L₂ R₀ :=
  (Submodule.inclusion (fix_le R₀ hle)).baseChange L

def heckeFunctionOfLevelLe (hle : L₂ ≤ L₁) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] (g : LevelHeckeFunctions L₁) : LevelHeckeFunctions L₂ := ⟨g.1, hFn_of_le hle g.2⟩

theorem inclusion_hecke_trace_eq_hecke_of_level_le (hle : L₂ ≤ L₁) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] (g : LevelHeckeFunctions L₁) :
    fixedVectorInclusionBaseChange L R₀ hle ∘ₗ genV L R₀ g ∘ₗ fixedVectorTraceBaseChange L R₀ L₁ L₂ = genV L R₀ (heckeFunctionOfLevelLe hle g) := by
  have : Submodule.inclusion (fix_le R₀ hle) ∘ₗ heckeOperatorOnFixedVectors R₀ g ∘ₗ fixedVectorTrace L₁ L₂ R₀ = heckeOperatorOnFixedVectors R₀ (heckeFunctionOfLevelLe hle g) :=
    LinearMap.ext fun x => Subtype.ext (hecke_levelTrace hle g.2 x.2)
  rw [fixedVectorInclusionBaseChange, fixedVectorTraceBaseChange, genV, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, this]; rfl

theorem fixedVectorTraceBaseChange_comp_galois [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) :
    fixedVectorTraceBaseChange L R₀ L₁ L₂ ∘ₗ galoisRestrictFixedVectorsBaseChange L L₂ hf = galoisRestrictFixedVectorsBaseChange L L₁ hf ∘ₗ fixedVectorTraceBaseChange L R₀ L₁ L₂ := by
  have : fixedVectorTrace L₁ L₂ R₀ ∘ₗ galoisRestrictFixedVectors L₂ hf = galoisRestrictFixedVectors L₁ hf ∘ₗ fixedVectorTrace L₁ L₂ R₀ := LinearMap.ext fun x => Subtype.ext (by
    simp only [fixedVectorTrace, LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.subtype_apply, coe_galoisRestrictFixedVectors, levelTrace,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, hf])
  rw [fixedVectorTraceBaseChange, galoisRestrictFixedVectorsBaseChange, galoisRestrictFixedVectorsBaseChange, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, this]

theorem fixedVectorInclusionBaseChange_comp_galois (hle : L₂ ≤ L₁) {f : Module.End F V₀} (hf : CommutesWithGroup R₀ f) :
    fixedVectorInclusionBaseChange L R₀ hle ∘ₗ galoisRestrictFixedVectorsBaseChange L L₁ hf = galoisRestrictFixedVectorsBaseChange L L₂ hf ∘ₗ fixedVectorInclusionBaseChange L R₀ hle := by
  have : Submodule.inclusion (fix_le R₀ hle) ∘ₗ galoisRestrictFixedVectors L₁ hf = galoisRestrictFixedVectors L₂ hf ∘ₗ Submodule.inclusion (fix_le R₀ hle) :=
    LinearMap.ext fun x => Subtype.ext rfl
  rw [fixedVectorInclusionBaseChange, galoisRestrictFixedVectorsBaseChange, galoisRestrictFixedVectorsBaseChange, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, this]

end FixedVectorTraceGalois
end EichlerShimuraIwahori
end
end
section
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace FixedVectorInjectivity
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.HeckeTraceFixedVectors EichlerShimuraIwahori.FixedVectorTraceGalois

variable {Γ : Type} [Group Γ] {F L V₀ : Type} [Field F] [Field L] [Algebra F L]
  [AddCommGroup V₀] [Module F V₀] {R₀ : Γ →* Module.End F V₀} {ι : L ≃+* ℂ}

def underlyingFunAddHom (K : Subgroup Γ) (ι : L ≃+* ℂ) : Big K ι →+ (Γ → ℂ) := AddMonoidHom.mk' un (underlyingFunction_add K ι)

theorem underlyingFunction_sum₂ {K : Subgroup Γ} {α : Type} (s : Finset α) (x : α → Big K ι) :
    un (∑ a ∈ s, x a) = ∑ a ∈ s, un (x a) := map_sum (underlyingFunAddHom K ι) x s

def pushedSandwich {L₁ L₂ : Subgroup Γ} (hle : L₂ ≤ L₁) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] (f : LevelHeckeFunctions L₁ →₀ L)
    (sw : LevelHeckeFunctions L₁ → LevelHeckeFunctions L₁) : RR L₂ L := ∑ g ∈ f.support, f g • FreeAlgebra.ι L (heckeFunctionOfLevelLe hle (sw g))

theorem act_pushedSandwich {L₁ L₂ : Subgroup Γ} (hle : L₂ ≤ L₁) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] (f : LevelHeckeFunctions L₁ →₀ L)
    (sw : LevelHeckeFunctions L₁ → LevelHeckeFunctions L₁) :
    act (genV L R₀) (pushedSandwich hle f sw) = fixedVectorInclusionBaseChange L R₀ hle ∘ₗ EVf R₀ f sw ∘ₗ fixedVectorTraceBaseChange L R₀ L₁ L₂ := by
  refine LinearMap.ext fun x => ?_
  simp only [pushedSandwich, UnitarySimilitudeShimura.D.act, map_sum, map_smul, FreeAlgebra.lift_ι_apply, EVf, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  exact (LinearMap.congr_fun (inclusion_hecke_trace_eq_hecke_of_level_le (L := L) R₀ hle (sw g)) x).symm

theorem un_pushX_smul_mkB {L₁ L₂ : Subgroup Γ} (hle : L₂ ≤ L₁) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] (f : LevelHeckeFunctions L₁ →₀ L)
    (sw : LevelHeckeFunctions L₁ → LevelHeckeFunctions L₁) {y : Γ → ℂ} (hy : y ∈ subgroupFixedVectors L₁ (rt Γ)) :
    un (pushedSandwich hle f sw • mkB L₂ ι y) = (Fintype.card (L₁ ⧸ L₂.subgroupOf L₁) : ℂ) • EBf ι f sw y := by
  simp only [pushedSandwich, Finset.sum_smul, underlyingFunction_sum₂, smul_assoc, un_smul_eq_map_smul, big_gen, EBf, LinearMap.sum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h2 := hecke_levelTrace hle (sw g).2 (fix_le (rt Γ) hle hy)
  rw [tr_of_fix hy] at h2
  simp only [heckeFunctionOfLevelLe, un_mkB_eq_self, LinearMap.smul_apply, ← h2, map_smul]
  rw [smul_comm]

theorem inj_up {L₁ L₂ : Subgroup Γ} (hle : L₂ ≤ L₁) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)]
    (hcard : (Fintype.card (L₁ ⧸ L₂.subgroupOf L₁) : L) ≠ 0)
    {y : Γ → ℂ} (hy : y ∈ subgroupFixedVectors L₁ (rt Γ)) (f₁ : LevelHeckeFunctions L₁ →₀ L) (sw₁ : LevelHeckeFunctions L₁ → LevelHeckeFunctions L₁) (hEB : EBf ι f₁ sw₁ y = y)
    (E₂ : Module.End L (L ⊗[F] subgroupFixedVectors L₂ R₀))
    (hZ : ∀ (Z : RR L₂ L) (lamL : L), un (Z • mkB L₂ ι y) = ι lamL • y →
      ∃ m : ℕ, (E₂ * act (genV L R₀) Z * E₂ - lamL • E₂) ^ m = 0)
    {x : L ⊗[F] subgroupFixedVectors L₂ R₀} (hx : E₂ x = x) (h0 : EVf R₀ f₁ sw₁ (fixedVectorTraceBaseChange L R₀ L₁ L₂ x) = 0) : x = 0 := by
  obtain ⟨m, hm⟩ := hZ (pushedSandwich hle f₁ sw₁) (Fintype.card (L₁ ⧸ L₂.subgroupOf L₁) : L) (by
    rw [un_pushX_smul_mkB hle f₁ sw₁ hy, hEB, map_natCast])
  refine SandwichEigenvalueNilpotency.zero_of_nil hcard hm hx ?_
  rw [act_pushedSandwich]
  simp only [LinearMap.comp_apply, h0, map_zero]

theorem inj_vec {K : Subgroup Γ} {y y' : Γ → ℂ}
    (E : Module.End L (L ⊗[F] subgroupFixedVectors K R₀))
    (hZ : ∀ (Z : RR K L) (lamL : L), un (Z • mkB K ι y) = ι lamL • y →
      ∃ m : ℕ, (E * act (genV L R₀) Z * E - lamL • E) ^ m = 0)
    (eR' : RR K L) (hEB' : un (eR' • mkB K ι y') = y')
    (h h' : RR K L) (hh : un (h • mkB K ι y) = y') (hh' : un (h' • mkB K ι y') = y)
    {x : L ⊗[F] subgroupFixedVectors K R₀} (hx : E x = x) (h0 : act (genV L R₀) eR' (act (genV L R₀) h x) = 0) : x = 0 := by
  have e1 : h • mkB K ι y = mkB K ι y' := underlyingFunction_injective K ι hh
  have e2 : eR' • mkB K ι y' = mkB K ι y' := underlyingFunction_injective K ι hEB'
  obtain ⟨m, hm⟩ := hZ (h' * eR' * h) 1 (by
    rw [mul_smul, mul_smul, e1, e2, hh', map_one, one_smul])
  refine SandwichEigenvalueNilpotency.zero_of_nil one_ne_zero hm hx ?_
  simp only [UnitarySimilitudeShimura.D.act, map_mul, Module.End.mul_apply] at h0 ⊢
  rw [h0, map_zero, map_zero]

end FixedVectorInjectivity
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace SandwichElementExistence
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

set_option maxHeartbeats 1600000 in
theorem exists_E' (hS : StSoft) (hC : StC) (hB1 : FixedPointsReduceToOrdinary) (X : Pack T E₀ l)
    (ι : Ql l ≃+* ℂ) {K : Subgroup (UnitarySimilitudeGroupType B C)} (hyp : Hyp k E₀ B N C S) (ho : IsOpen (K : Set (UnitarySimilitudeGroupType B C)))
    (hc : IsCompact (K : Set (UnitarySimilitudeGroupType B C)))
    [FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1)))] {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P)
    {y₁ : UnitarySimilitudeGroupType B C → ℂ} (hy₁ : y₁ ∈ P ⊓ subgroupFixedVectors K (rt _)) (hy₁0 : y₁ ≠ 0) (hmult : HasMultiplicityOneRegular P) (hgen : HasGenericSplitParameters N P)
    {w : Pl k} {ψ : Spl B N w} (hsp : SplitE E₀ w) (hG : GoodAt E₀ K ψ) :
    ∃ (f : LevelHeckeFunctions K →₀ Ql l) (sw : LevelHeckeFunctions K → LevelHeckeFunctions K) (eR : RR K (Ql l)),
      (∀ (_ : T.sm K) (M : Model T E₀ K ψ) (v : Over k w), (l : Zb) ∉ v.P → M.Aff →
        ∀ g, ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (X.R i), hk K (X.R i) (sw g).1 x = 0) ∧
      (∀ x ∈ DoubleCosetFunctions K (Del B C), ∃ c : ℂ, EBf ι f sw x = c • y₁) ∧ EBf ι f sw y₁ = y₁ ∧
      (EVf (X.R (N - 1)) f sw * EVf (X.R (N - 1)) f sw = EVf (X.R (N - 1)) f sw) ∧
      (∀ (Dw : LevelHeckeFunctions K) (lamL : Ql l), (∀ x ∈ P ⊓ subgroupFixedVectors K (rt _), hk K (rt _) Dw.1 x = ι lamL • x) →
        ∃ m : ℕ, (EVf (X.R (N - 1)) f sw * genV (Ql l) (X.R (N - 1)) Dw * EVf (X.R (N - 1)) f sw -
          lamL • EVf (X.R (N - 1)) f sw) ^ m = 0) ∧
      (∀ g, EVf (X.R (N - 1)) f sw * GaloisOnFixedVectors X K g = GaloisOnFixedVectors X K g * EVf (X.R (N - 1)) f sw) ∧
      EVf (X.R (N - 1)) f sw = act (genV (Ql l) (X.R (N - 1))) eR ∧
      (∀ x ∈ subgroupFixedVectors K (rt _), EBf ι f sw x = un (eR • mkB K ι x)) ∧
      ∀ (Z : RR K (Ql l)) (lamL : Ql l), un (Z • mkB K ι y₁) = ι lamL • y₁ →
        ∃ m : ℕ, (EVf (X.R (N - 1)) f sw * act (genV (Ql l) (X.R (N - 1))) Z * EVf (X.R (N - 1)) f sw -
          lamL • EVf (X.R (N - 1)) f sw) ^ m = 0 := by
  have hne : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ := fun h => hy₁0 ((Submodule.mem_bot ℂ).1 (h ▸ hy₁))
  obtain ⟨itg, -, hinc, descentField1, hlev⟩ := hS k E₀ B N C S hyp
  haveI := itg
  have hw : conjPlace k w ≠ w := (descentField1 w 1 hsp one_ne_zero).1
  obtain ⟨a, hI, -, -, hcm⟩ := hinc w ψ hw
  obtain ⟨D, hD⟩ := hC k w N
  obtain ⟨Xf, hXf⟩ := (hlev K ho hc).1
  have hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C)) := automorphicForm_fd Xf hXf
  obtain ⟨n, Pj, hPj, -, hAK, -⟩ := (hlev K ho hc).2.2.2 K le_rfl ho
  have hsim := fun P' (h' : ConstU P') => (stSimple (UnitarySimilitudeGroupType B C) K P' P ho hc (const_irr h') (const_irr hP)).1
  obtain ⟨lam, hlam0, hlam⟩ := D_scalar (E₀ := E₀) ho hc hG hI hcm hP hne hfd hgen hw hD
  have hDw : HFn K (upW K ψ D) :=
    ((sphericalHeckeActionAtPlace_holds k E₀ B N C K w ψ a (UnitarySimilitudeGroupType B C → ℂ) (rt _) ho hc hG hI hcm).2.1 D hD.hf).1
  let D₁ : LevelHeckeFunctions K := ⟨upW K ψ D, hDw⟩
  let R₀ := X.R (N - 1)
  let L := Ql l
  have st : ∀ (P' : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)), ConstU P' → ∀ g : LevelHeckeFunctions K, ∀ x ∈ P' ⊓ subgroupFixedVectors K (rt _),
      hk K (rt _) g.1 x ∈ P' ⊓ subgroupFixedVectors K (rt _) := fun P' h g => heckeOperator_mem_inf_fixedVectors h K _ g.2
  let A₀ := heckeStableSubmodule K ι (P ⊓ subgroupFixedVectors K (rt _)) (st P hP)
  haveI : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K (rt _)) := Submodule.finiteDimensional_of_le (inf_fixK_le_AF hP K)
  haveI : IsSimpleModule (RR K L) A₀ := isSimpleModule_heckeStableSubmodule _ hne (hsim P hP)
  haveI : FiniteDimensional L A₀ := finiteDimensional_heckeStableSubmodule _
  let J := {j : Fin n // Pj j ≠ P ∧ Pj j ⊓ subgroupFixedVectors K (rt _) ≠ ⊥}
  let AjS : J → Submodule (RR K L) (Big K ι) := fun j =>
    heckeStableSubmodule K ι (Pj j.1 ⊓ subgroupFixedVectors K (rt _)) (st _ (hPj j.1))
  haveI : ∀ j : J, FiniteDimensional ℂ ↥(Pj j.1 ⊓ subgroupFixedVectors K (rt _)) := fun j =>
    Submodule.finiteDimensional_of_le (inf_fixK_le_AF (hPj j.1) K)
  haveI : ∀ j : J, IsSimpleModule (RR K L) (AjS j) := fun j => isSimpleModule_heckeStableSubmodule _ j.2.2 (hsim _ (hPj j.1))
  haveI : ∀ j : J, FiniteDimensional L (AjS j) := fun j => finiteDimensional_heckeStableSubmodule _
  have hJ : ∀ j : J, ¬ Nonempty (AjS j ≃ₗ[RR K L] A₀) := fun j ⟨e⟩ => by
    obtain ⟨Tm, hT⟩ := iso_of e.symm
    obtain ⟨Φ, hΦ⟩ := (stSimple (UnitarySimilitudeGroupType B C) K P (Pj j.1) ho hc (const_irr hP) (const_irr (hPj j.1))).2 hne Tm hT
    exact j.2.1 (hmult _ (hPj j.1) Φ hΦ)
  have hμ : ι.symm lam ≠ 0 := fun h => hlam0 (by simpa using congrArg ι h)
  let d : RR K L := FreeAlgebra.ι L D₁
  have hd : ∀ a : A₀, d • a = ι.symm lam • a := fun a => by
    apply Subtype.ext; apply underlyingFunction_injective K ι
    change un (d • (a : Big K ι)) = un (ι.symm lam • (a : Big K ι))
    rw [big_gen, un_smul_eq_map_smul, RingEquiv.apply_symm_apply]
    exact hlam _ a.2
  let y' : A₀ := ⟨mkB K ι y₁, hy₁⟩
  have hy' : y' ≠ 0 := fun h => hy₁0 (congrArg (fun y : A₀ => un (y : Big K ι)) h)
  obtain ⟨z, i1, i2, i3, i4, i5⟩ := SchurDensity.idem (L := L) (R := RR K L) A₀ (HeckeModuleOf K L _ (genV L R₀))
    (fun j : J => AjS j) hJ d hμ hd hy'
  obtain ⟨f, hf1, hf2⟩ := repr (good_heckeOperator_baseChange (L := L) R₀) (good_heckeOperatorOnFunctions K ι) z
  let sw : LevelHeckeFunctions K → LevelHeckeFunctions K := fun g => LevelHeckeFunctions.mul D₁ (LevelHeckeFunctions.mul g D₁)
  let eR : RR K L := d * z * d
  have hEV : EVf R₀ f sw = act (genV L R₀) eR := LinearMap.ext fun x => by
    rw [act_iota_mul_mul_iota_eq_sum (good_heckeOperator_baseChange R₀) D₁ hf1 x trivial]
    simp [EVf, sw, LinearMap.sum_apply]
  have hEB : ∀ x ∈ subgroupFixedVectors K (rt _), EBf ι f sw x = un (eR • mkB K ι x) := fun x hx => EBf_eq f D₁ hf2 hx
  have hgenZ : ∀ (Z : RR K L) (lamL : L), un (Z • mkB K ι y₁) = ι lamL • y₁ →
      ∃ m : ℕ, (EVf R₀ f sw * act (genV L R₀) Z * EVf R₀ f sw - lamL • EVf R₀ f sw) ^ m = 0 := by
    intro Z lamL hZ
    have hZ' : Z • y' = lamL • y' := Subtype.ext (underlyingFunction_injective K ι (by
      change un (Z • mkB K ι y₁) = un (lamL • mkB K ι y₁)
      rw [hZ, un_smul_eq_map_smul]; rfl))
    obtain ⟨m, hm⟩ := EichlerShimuraIwahori.SandwichEigenvalueNilpotency.sandwich_sub_smul_nilpotent_of_eigenvector (V := HeckeModuleOf K L _ (genV L R₀)) i1 i2 i3 i5 Z lamL hZ'
    refine ⟨m, ?_⟩
    rw [hEV]
    have e : act (genV L R₀) eR * act (genV L R₀) Z * act (genV L R₀) eR - lamL • act (genV L R₀) eR =
        act (genV L R₀) (eR * Z * eR - lamL • eR) := by
      simp only [UnitarySimilitudeShimura.D.act, map_sub, map_mul, map_smul]
    rw [e]
    have e2 : act (genV L R₀) (eR * Z * eR - lamL • eR) ^ m =
        act (genV L R₀) ((eR * Z * eR - lamL • eR) ^ m) := by
      simp only [UnitarySimilitudeShimura.D.act, map_pow]
    rw [e2]
    exact LinearMap.ext fun x => hm x
  refine ⟨f, sw, eR, ?_, ?_, ?_, ?_, ?_, ?_, hEV, hEB, hgenZ⟩
  · exact fun hsm M v hl hA g i hi x hx => heckeOperator_conv_localLift_conv_eq_zero hB1 X hyp hsm M v hsp hG hl hA hI hcm hD g.2 i hi x hx
  · intro x hx
    rw [hAK] at hx
    refine Submodule.iSup_induction _ (motive := fun x => ∃ c : ℂ, EBf ι f sw x = c • y₁) hx ?_ ?_ ?_
    · intro j x hx
      by_cases hjP : Pj j = P
      · have hxY : x ∈ P ⊓ subgroupFixedVectors K (rt _) := hjP ▸ hx
        obtain ⟨c, hcc⟩ := i2 ⟨mkB K ι x, hxY⟩
        refine ⟨ι c, ?_⟩
        rw [hEB x hx.2]
        exact congrArg (fun y : A₀ => un (y : Big K ι)) hcc
      · by_cases hb : Pj j ⊓ subgroupFixedVectors K (rt _) = ⊥
        · have : x = 0 := by rw [hb] at hx; exact (Submodule.mem_bot ℂ).1 hx
          exact ⟨0, by rw [this, map_zero, zero_smul]⟩
        · have h4 := i4 ⟨j, hjP, hb⟩ ⟨mkB K ι x, hx⟩
          refine ⟨0, ?_⟩
          rw [hEB x hx.2, zero_smul]
          exact congrArg (fun y : AjS ⟨j, hjP, hb⟩ => un (y : Big K ι)) h4
    · exact ⟨0, by rw [map_zero, zero_smul]⟩
    · rintro x y ⟨c, hc⟩ ⟨c', hc'⟩
      exact ⟨c + c', by rw [map_add, hc, hc', add_smul]⟩
  · rw [hEB y₁ hy₁.2]
    exact congrArg (fun y : A₀ => un (y : Big K ι)) i3
  · rw [hEV]
    exact LinearMap.ext fun x => i1 x
  · intro Dw lamL hDl
    obtain ⟨m, hm⟩ := hgenZ (FreeAlgebra.ι L Dw) lamL (by rw [big_gen]; exact hDl _ hy₁)
    refine ⟨m, ?_⟩
    rwa [UnitarySimilitudeShimura.D.act, FreeAlgebra.lift_ι_apply] at hm
  · intro g
    by_cases hg : g ∈ Gal k
    · rw [hEV, galoisOnFixedVectors_of_mem X K hg]
      exact act_comm (fun g' => gen_gal_comm (pack_cg X (N - 1) hg) g') eR
    · have : GaloisOnFixedVectors X K g = 1 := dif_neg hg
      rw [this, mul_one, one_mul]



end SandwichElementExistence
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace SandwichCombinationLevel
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

def IsSandwichCombination (X : Pack T E₀ l) (ι : Ql l ≃+* ℂ) (L : Subgroup (UnitarySimilitudeGroupType B C)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ))
    (y : UnitarySimilitudeGroupType B C → ℂ) (f : LevelHeckeFunctions L →₀ Ql l) (sw : LevelHeckeFunctions L → LevelHeckeFunctions L) (eR : RR L (Ql l)) : Prop :=
  (∀ x ∈ DoubleCosetFunctions L (Del B C), ∃ c : ℂ, EBf ι f sw x = c • y) ∧ EBf ι f sw y = y ∧
  (EVf (X.R (N - 1)) f sw * EVf (X.R (N - 1)) f sw = EVf (X.R (N - 1)) f sw) ∧
  (∀ (Dw : LevelHeckeFunctions L) (lamL : Ql l), (∀ x ∈ P ⊓ subgroupFixedVectors L (rt _), hk L (rt _) Dw.1 x = ι lamL • x) →
    ∃ m : ℕ, (EVf (X.R (N - 1)) f sw * genV (Ql l) (X.R (N - 1)) Dw * EVf (X.R (N - 1)) f sw -
      lamL • EVf (X.R (N - 1)) f sw) ^ m = 0) ∧
  (∀ g, EVf (X.R (N - 1)) f sw * GaloisOnFixedVectors X L g = GaloisOnFixedVectors X L g * EVf (X.R (N - 1)) f sw) ∧
  EVf (X.R (N - 1)) f sw = act (genV (Ql l) (X.R (N - 1))) eR ∧
  (∀ x ∈ subgroupFixedVectors L (rt _), EBf ι f sw x = un (eR • mkB L ι x)) ∧
  ∀ (Z : RR L (Ql l)) (lamL : Ql l), un (Z • mkB L ι y) = ι lamL • y →
    ∃ m : ℕ, (EVf (X.R (N - 1)) f sw * act (genV (Ql l) (X.R (N - 1))) Z * EVf (X.R (N - 1)) f sw -
      lamL • EVf (X.R (N - 1)) f sw) ^ m = 0

theorem fin_l (k : Fld) [NumberField k] (l : ℕ) [Fact l.Prime] :
    {w : Pl k | ((l : ℕ) : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have hl0 : ((l : ℕ) : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hI : Ideal.span {((l : ℕ) : 𝓞 k)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hl0
  exact (Ideal.finite_factors hI).subset fun w hw => Ideal.dvd_span_singleton.2 hw

theorem small_level_middle_degree_finrank (hS : StSoft) (hC : StC) (hB1 : FixedPointsReduceToOrdinary) (hB2 : OrdinaryFixedPointsDefiniteComparison) (hCN : ParahoricToSphericalLevelPos) (X : Pack T E₀ l) (ι : Ql l ≃+* ℂ) (hyp : Hyp k E₀ B N C S) (hFull : T.Full E₀)
    {L : Subgroup (UnitarySimilitudeGroupType B C)} (hsm : T.sm L) {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (hP : ConstU P) (hmult : HasMultiplicityOneRegular P)
    (hgen : HasGenericSplitParameters N P) {y : UnitarySimilitudeGroupType B C → ℂ} (hy : y ∈ P ⊓ subgroupFixedVectors L (rt _)) (hy0 : y ≠ 0) :
    ∃ (f : LevelHeckeFunctions L →₀ Ql l) (sw : LevelHeckeFunctions L → LevelHeckeFunctions L) (eR : RR L (Ql l)),
      (∀ g, ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors L (X.R i), hk L (X.R i) (sw g).1 x = 0) ∧ IsSandwichCombination X ι L P y f sw eR ∧
      ∃ _ : FiniteDimensional ℚ_[l] (subgroupFixedVectors L (X.R (N - 1))),
        Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f sw)) = N := by
  haveI : FiniteDimensional ℚ_[l] (subgroupFixedVectors L (X.R (N - 1))) := X.fd (N - 1) L hsm
  have hne : P ⊓ subgroupFixedVectors L (rt _) ≠ ⊥ := fun h => hy0 ((Submodule.mem_bot ℂ).1 (h ▸ hy))
  obtain ⟨w, hw, ψ, hsp, hG, M, hA⟩ := (hFull L hsm).2 (fin_l k l).toFinset
  have hwl : ((l : ℕ) : 𝓞 k) ∉ w.asIdeal := fun h => hw ((fin_l k l).mem_toFinset.2 h)
  obtain ⟨Pm, hPm, hund⟩ := WeilDeligneTheory.exists_over k w
  let v : Over k w := ⟨Pm, hPm, hund.symm⟩
  have hl : (l : Zb) ∉ v.P := fun h => hwl (by
    rw [← hund, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h)
  obtain ⟨σ, hσ⟩ := exists_frob k v.P
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact L hsm
  obtain ⟨f, sw, eR, hsw', hEB1, hEB2, hE2, hnil, hcomm, hEV, hEB, hZ⟩ :=
    SandwichElementExistence.exists_E' hS hC hB1 X ι hyp ho hc hP hy hy0 hmult hgen hsp hG
  have hsw := hsw' hsm M v hl hA
  refine ⟨f, sw, eR, hsw, ⟨hEB1, hEB2, hE2, hnil, hcomm, hEV, hEB, hZ⟩, inferInstance, ?_⟩
  have hW : ∀ g, ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw),
      GaloisOnFixedVectors X L g x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw) := by
    rintro g _ ⟨t, rfl⟩
    exact ⟨GaloisOnFixedVectors X L g t, LinearMap.congr_fun (hcomm g) t⟩
  obtain ⟨a, y', α, c, z, hI, hy', hy0', hE, hcz, hz⟩ := aff_data (T := T) hS hyp hsm hP hne hsp hG
  obtain ⟨r₀, hr₀⟩ := place_trace hS hC hB1 hB2 hCN X ι hyp hsm hP hne hgen hy hy0 f sw hsw hEB1 hEB2
    hE2 hnil hcomm M v hsp hG hl hσ hI hy' hy0' hE hcz hz
  have hinv : GaloisOnFixedVectors X L σ⁻¹ * GaloisOnFixedVectors X L σ = 1 := by
    rw [← galoisOnFixedVectors_mul X L (inv_mem hσ.1) hσ.1, inv_mul_cancel, galoisOnFixedVectors_one]
  exact dim_W (GaloisOnFixedVectors X L σ⁻¹) (GaloisOnFixedVectors X L σ) (hW _) (hW _) hinv _ (beta_ne hS hyp hgen ι hsp hI hy' hy0' hE hz) r₀ hr₀

end SandwichCombinationLevel
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace FiniteIndexGaloisAction
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.SandwichCombinationLevel

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem fin_idx [IsTopologicalGroup (UnitarySimilitudeGroupType B C)] {L₁ L₂ : Subgroup (UnitarySimilitudeGroupType B C)} (hc : IsCompact (L₁ : Set (UnitarySimilitudeGroupType B C)))
    (ho : IsOpen (L₂ : Set (UnitarySimilitudeGroupType B C))) : Finite (L₁ ⧸ L₂.subgroupOf L₁) := by
  haveI : CompactSpace L₁ := isCompact_iff_compactSpace.1 hc
  exact Subgroup.quotient_finite_of_isOpen _ (ho.preimage continuous_subtype_val)

theorem exists_h (hS : StSoft) (ι : Ql l ≃+* ℂ) (hyp : Hyp k E₀ B N C S) {L : Subgroup (UnitarySimilitudeGroupType B C)}
    (ho : IsOpen (L : Set (UnitarySimilitudeGroupType B C))) (hc : IsCompact (L : Set (UnitarySimilitudeGroupType B C))) {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)}
    (hP : ConstU P) {y y' : UnitarySimilitudeGroupType B C → ℂ} (hy : y ∈ P ⊓ subgroupFixedVectors L (rt _)) (hy0 : y ≠ 0) (hy' : y' ∈ P ⊓ subgroupFixedVectors L (rt _)) :
    ∃ h : RR L (Ql l), un (h • mkB L ι y) = y' := by
  obtain ⟨itg, -, -, -, -⟩ := hS k E₀ B N C S hyp
  haveI := itg
  have hne : P ⊓ subgroupFixedVectors L (rt _) ≠ ⊥ := fun h => hy0 ((Submodule.mem_bot ℂ).1 (h ▸ hy))
  have st : ∀ g : LevelHeckeFunctions L, ∀ x ∈ P ⊓ subgroupFixedVectors L (rt _), hk L (rt _) g.1 x ∈ P ⊓ subgroupFixedVectors L (rt _) :=
    fun g => heckeOperator_mem_inf_fixedVectors hP L _ g.2
  let A₀ := heckeStableSubmodule L ι (P ⊓ subgroupFixedVectors L (rt _)) st
  haveI : IsSimpleModule (RR L (Ql l)) A₀ :=
    isSimpleModule_heckeStableSubmodule _ hne (stSimple (UnitarySimilitudeGroupType B C) L P P ho hc (const_irr hP) (const_irr hP)).1
  let a : A₀ := ⟨mkB L ι y, hy⟩
  have ha : a ≠ 0 := fun h => hy0 (congrArg (fun z : A₀ => un (z : Big L ι)) h)
  have hsp : Submodule.span (RR L (Ql l)) {a} = ⊤ := by
    refine (eq_bot_or_eq_top (Submodule.span (RR L (Ql l)) {a})).resolve_left fun h => ha ?_
    have := Submodule.mem_span_singleton_self (R := RR L (Ql l)) a
    rw [h] at this
    exact (Submodule.mem_bot _).1 this
  have hm : (⟨mkB L ι y', hy'⟩ : A₀) ∈ Submodule.span (RR L (Ql l)) {a} := by rw [hsp]; trivial
  obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.1 hm
  exact ⟨h, congrArg (fun z : A₀ => un (z : Big L ι)) hh⟩

theorem un_smul_mkB_of_isSandwichCombination {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {L : Subgroup (UnitarySimilitudeGroupType B C)} {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)}
    {y : UnitarySimilitudeGroupType B C → ℂ} (hy : y ∈ P ⊓ subgroupFixedVectors L (rt _)) {f : LevelHeckeFunctions L →₀ Ql l} {sw : LevelHeckeFunctions L → LevelHeckeFunctions L} {eR : RR L (Ql l)}
    (h : IsSandwichCombination X ι L P y f sw eR) : un (eR • mkB L ι y) = y := by
  rw [← h.2.2.2.2.2.2.1 y hy.2]; exact h.2.1

theorem vec_inj {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {L : Subgroup (UnitarySimilitudeGroupType B C)} {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)}
    {y₁ y₂ : UnitarySimilitudeGroupType B C → ℂ} (hy₂ : y₂ ∈ P ⊓ subgroupFixedVectors L (rt _))
    {f₁ : LevelHeckeFunctions L →₀ Ql l} {sw₁ : LevelHeckeFunctions L → LevelHeckeFunctions L} {eR₁ : RR L (Ql l)} (h₁ : IsSandwichCombination X ι L P y₁ f₁ sw₁ eR₁)
    {f₂ : LevelHeckeFunctions L →₀ Ql l} {sw₂ : LevelHeckeFunctions L → LevelHeckeFunctions L} {eR₂ : RR L (Ql l)} (h₂ : IsSandwichCombination X ι L P y₂ f₂ sw₂ eR₂)
    {h h' : RR L (Ql l)} (hh : un (h • mkB L ι y₁) = y₂) (hh' : un (h' • mkB L ι y₂) = y₁)
    {x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors L (X.R (N - 1))} (hx : EVf (X.R (N - 1)) f₁ sw₁ x = x)
    (h0 : EVf (X.R (N - 1)) f₂ sw₂ (act (genV (Ql l) (X.R (N - 1))) h x) = 0) : x = 0 := by
  refine FixedVectorInjectivity.inj_vec (EVf (X.R (N - 1)) f₁ sw₁) h₁.2.2.2.2.2.2.2 eR₂ (un_smul_mkB_of_isSandwichCombination hy₂ h₂) h h' hh hh' hx ?_
  rw [← h₂.2.2.2.2.2.1]; exact h0

theorem lvl_inj {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {L₁ L₂ : Subgroup (UnitarySimilitudeGroupType B C)} (hle : L₂ ≤ L₁)
    [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} {y : UnitarySimilitudeGroupType B C → ℂ}
    (hy : y ∈ P ⊓ subgroupFixedVectors L₁ (rt _))
    {f₁ : LevelHeckeFunctions L₁ →₀ Ql l} {sw₁ : LevelHeckeFunctions L₁ → LevelHeckeFunctions L₁} {eR₁ : RR L₁ (Ql l)} (h₁ : IsSandwichCombination X ι L₁ P y f₁ sw₁ eR₁)
    {f₂ : LevelHeckeFunctions L₂ →₀ Ql l} {sw₂ : LevelHeckeFunctions L₂ → LevelHeckeFunctions L₂} {eR₂ : RR L₂ (Ql l)} (h₂ : IsSandwichCombination X ι L₂ P y f₂ sw₂ eR₂)
    {x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors L₂ (X.R (N - 1))} (hx : EVf (X.R (N - 1)) f₂ sw₂ x = x)
    (h0 : EVf (X.R (N - 1)) f₁ sw₁ (FixedVectorTraceGalois.fixedVectorTraceBaseChange (Ql l) (X.R (N - 1)) L₁ L₂ x) = 0) : x = 0 :=
  FixedVectorInjectivity.inj_up hle (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hy.2 f₁ sw₁ h₁.2.1 _ h₂.2.2.2.2.2.2.2 hx h0

theorem freeAlgebra_act_commute_galois (X : Pack T E₀ l) {L : Subgroup (UnitarySimilitudeGroupType B C)} (h : RR L (Ql l)) (g : G) :
    act (genV (Ql l) (X.R (N - 1))) h * GaloisOnFixedVectors X L g = GaloisOnFixedVectors X L g * act (genV (Ql l) (X.R (N - 1))) h := by
  by_cases hg : g ∈ Gal k
  · rw [galoisOnFixedVectors_of_mem X L hg]
    exact act_comm (fun g' => gen_gal_comm (pack_cg X (N - 1) hg) g') h
  · have : GaloisOnFixedVectors X L g = 1 := dif_neg hg
    rw [this, mul_one, one_mul]

theorem fixedVectorTrace_commute_galois_apply (X : Pack T E₀ l) {L₁ L₂ : Subgroup (UnitarySimilitudeGroupType B C)} [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] (g : G)
    (x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors L₂ (X.R (N - 1))) :
    FixedVectorTraceGalois.fixedVectorTraceBaseChange (Ql l) (X.R (N - 1)) L₁ L₂ (GaloisOnFixedVectors X L₂ g x) = GaloisOnFixedVectors X L₁ g (FixedVectorTraceGalois.fixedVectorTraceBaseChange (Ql l) (X.R (N - 1)) L₁ L₂ x) := by
  by_cases hg : g ∈ Gal k
  · rw [galoisOnFixedVectors_of_mem X L₂ hg, galoisOnFixedVectors_of_mem X L₁ hg]
    exact LinearMap.congr_fun (FixedVectorTraceGalois.fixedVectorTraceBaseChange_comp_galois (X.R (N - 1)) (pack_cg X (N - 1) hg)) x
  · have e1 : GaloisOnFixedVectors X L₂ g = 1 := dif_neg hg
    have e2 : GaloisOnFixedVectors X L₁ g = 1 := dif_neg hg
    rw [e1, e2]; rfl

end FiniteIndexGaloisAction
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace CharpolyRootsNilpotent
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.SandwichCombinationLevel EichlerShimuraIwahori.FiniteIndexGaloisAction

section
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem transport {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {K K₀ : Subgroup (UnitarySimilitudeGroupType B C)} (hle : K₀ ≤ K)
    [Fintype (K ⧸ K₀.subgroupOf K)] {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} {y₁ y : UnitarySimilitudeGroupType B C → ℂ}
    (hy : y ∈ P ⊓ subgroupFixedVectors K (rt _))
    {f₀ : LevelHeckeFunctions K₀ →₀ Ql l} {sw₀ : LevelHeckeFunctions K₀ → LevelHeckeFunctions K₀} {eR₀ : RR K₀ (Ql l)} (h₀ : IsSandwichCombination X ι K₀ P y₁ f₀ sw₀ eR₀)
    {f₁ : LevelHeckeFunctions K₀ →₀ Ql l} {sw₁ : LevelHeckeFunctions K₀ → LevelHeckeFunctions K₀} {eR₁ : RR K₀ (Ql l)} (h₁ : IsSandwichCombination X ι K₀ P y f₁ sw₁ eR₁)
    {f₂ : LevelHeckeFunctions K →₀ Ql l} {sw₂ : LevelHeckeFunctions K → LevelHeckeFunctions K} {eR₂ : RR K (Ql l)} (h₂ : IsSandwichCombination X ι K P y f₂ sw₂ eR₂)
    {h h' : RR K₀ (Ql l)} (hh : un (h • mkB K₀ ι y₁) = y) (hh' : un (h' • mkB K₀ ι y) = y₁)
    {g : G} {β : Ql l} {x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K₀ (X.R (N - 1))} (hx0 : x ≠ 0)
    (hx : EVf (X.R (N - 1)) f₀ sw₀ x = x) (hgx : GaloisOnFixedVectors X K₀ g x = β • x) :
    ∃ x₂ : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1)), x₂ ≠ 0 ∧ EVf (X.R (N - 1)) f₂ sw₂ x₂ = x₂ ∧
      GaloisOnFixedVectors X K g x₂ = β • x₂ := by
  have hy₀ : y ∈ P ⊓ subgroupFixedVectors K₀ (rt _) := ⟨hy.1, FixedVectorTraceGalois.fix_le (rt _) hle hy.2⟩
  set E₁ := EVf (X.R (N - 1)) f₁ sw₁
  set E₂ := EVf (X.R (N - 1)) f₂ sw₂
  set A := act (genV (Ql l) (X.R (N - 1))) h
  set x₁ := E₁ (A x)
  have hx₁0 : x₁ ≠ 0 := fun h0 => hx0 (vec_inj hy₀ h₀ h₁ hh hh' hx h0)
  have hx₁ : E₁ x₁ = x₁ := by
    simp only [x₁]; rw [← Module.End.mul_apply, h₁.2.2.1]
  have hgx₁ : GaloisOnFixedVectors X K₀ g x₁ = β • x₁ := by
    simp only [x₁]
    rw [← Module.End.mul_apply, ← h₁.2.2.2.2.1 g, Module.End.mul_apply, ← Module.End.mul_apply _ A,
      ← freeAlgebra_act_commute_galois X h g, Module.End.mul_apply, hgx, map_smul, map_smul]
  set x₂ := E₂ (FixedVectorTraceGalois.fixedVectorTraceBaseChange (Ql l) (X.R (N - 1)) K K₀ x₁)
  refine ⟨x₂, fun h0 => hx₁0 (lvl_inj hle hy h₂ h₁ hx₁ h0), ?_, ?_⟩
  · simp only [x₂]; rw [← Module.End.mul_apply, h₂.2.2.1]
  · simp only [x₂]
    rw [← Module.End.mul_apply, ← h₂.2.2.2.2.1 g, Module.End.mul_apply, ← fixedVectorTrace_commute_galois_apply, hgx₁, map_smul, map_smul]
end

section
variable {F : Type} [Field F] [IsAlgClosed F] [CharZero F] {n : ℕ}

theorem roots0 {M : Matrix (Fin n) (Fin n) F} (hM : M.det ≠ 0) : (0 : F) ∉ M.charpoly.roots := fun h0 => by
  have hM' : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M.charpoly.roots :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.det_aeval hM' X
  rw [aeval_X] at this
  rw [this] at hM
  exact hM (Multiset.prod_eq_zero (by simpa using h0))

theorem tr_roots (M : Matrix (Fin n) (Fin n) F) (r : ℕ) : (M ^ r).trace = (M.charpoly.roots.map (· ^ r)).sum := by
  have hM : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M.charpoly.roots :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  rw [Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.roots_multiset_prod_X_sub_C]

theorem charpoly_eq_of_trace_pow_eq₃ {M A : Matrix (Fin n) (Fin n) F} (hM : M.det ≠ 0) (hA : A.det ≠ 0)
    (h : ∀ r, (M ^ r).trace = (A ^ r).trace) : M.charpoly = A.charpoly := by
  have hM' : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M.charpoly.roots :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  have hA' : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
    (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  have key := SchurDensity.psum_eq (roots0 hM) (roots0 hA) 0 fun r _ => by rw [← tr_roots, ← tr_roots, h]
  rw [hM', hA', key]

theorem nil_of_roots (M : Matrix (Fin n) (Fin n) F) (H : F[X]) (h : ∀ β ∈ M.charpoly.roots, H.eval β = 0) :
    IsNilpotent (aeval M H) := by
  set s := M.charpoly.roots with hs
  have hM : M.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol s :=
    (IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic
  refine ⟨Multiset.card s, ?_⟩
  have hd : M.charpoly ∣ H ^ Multiset.card s := by
    have : H ^ Multiset.card s = (s.map fun _ => H).prod := by
      rw [Multiset.map_const', Multiset.prod_replicate]
    rw [hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, this]
    exact Multiset.prod_dvd_prod_of_dvd _ _ fun β hβ => dvd_iff_isRoot.2 (h β hβ)
  obtain ⟨c, hc⟩ := hd
  rw [← map_pow, hc, map_mul, Matrix.aeval_self_charpoly, zero_mul]
end

end CharpolyRootsNilpotent
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriConstituentRepresentation
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.SandwichCombinationLevel

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

set_option maxHeartbeats 1600000 in
theorem rep_of (X : Pack T E₀ l) {K₀ : Subgroup (UnitarySimilitudeGroupType B C)} (hsm : T.sm K₀)
    [FiniteDimensional ℚ_[l] (subgroupFixedVectors K₀ (X.R (N - 1)))] (f : LevelHeckeFunctions K₀ →₀ Ql l) (sw : LevelHeckeFunctions K₀ → LevelHeckeFunctions K₀)
    (hE2 : EVf (X.R (N - 1)) f sw * EVf (X.R (N - 1)) f sw = EVf (X.R (N - 1)) f sw)
    (hcomm : ∀ g, EVf (X.R (N - 1)) f sw * GaloisOnFixedVectors X K₀ g = GaloisOnFixedVectors X K₀ g * EVf (X.R (N - 1)) f sw)
    (hfr : Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f sw)) = N) :
    ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
      (∀ g ∈ Gal k, ∀ hW : (∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw),
          GaloisOnFixedVectors X K₀ g x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw)),
        (gen r g).val.charpoly = LinearMap.charpoly ((GaloisOnFixedVectors X K₀ g).restrict hW)) ∧
      ∀ g ∈ Gal k, (∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw), GaloisOnFixedVectors X K₀ g x = x) → r g = 1 := by
  set E := EVf (X.R (N - 1)) f sw
  have hW : ∀ g, ∀ x ∈ LinearMap.range E, GaloisOnFixedVectors X K₀ g x ∈ LinearMap.range E := by
    rintro g _ ⟨t, rfl⟩
    exact ⟨GaloisOnFixedVectors X K₀ g t, LinearMap.congr_fun (hcomm g) t⟩
  obtain ⟨b⟩ := exists_basis_of_finrank _ hfr
  have hEid : ∀ x ∈ LinearMap.range E, E x = x := by
    rintro _ ⟨t, rfl⟩; exact LinearMap.congr_fun hE2 t
  have hcont : ∀ i j, ContinuousOn (fun g => b.repr ⟨GaloisOnFixedVectors X K₀ g (b j), hW g _ (b j).2⟩ i) (Gal k) := fun i j => by
    have h := continuousOn_galoisOnFixedVectors X hsm ((b.coord i) ∘ₗ E.rangeRestrict) (b j : _)
    refine h.congr fun g _ => ?_
    have e : E.rangeRestrict (GaloisOnFixedVectors X K₀ g (b j)) = ⟨GaloisOnFixedVectors X K₀ g (b j), hW g _ (b j).2⟩ :=
      Subtype.ext (hEid _ (hW g _ (b j).2))
    simp only [LinearMap.comp_apply, e, Module.Basis.coord_apply]
  obtain ⟨Rw, hRw1, hRw2⟩ := rw_build b (GaloisOnFixedVectors X K₀) hW (galoisOnFixedVectors_one X K₀) (fun a ha c hc => galoisOnFixedVectors_mul X K₀ ha hc) hcont
  obtain ⟨r, hr, hss, htr, htriv⟩ := gal_build hRw1
  refine ⟨r, hr, hss, fun g hg hW' => ?_, fun g hg h1 => htriv g hg (Units.ext ?_)⟩
  · rw [← LinearMap.charpoly_toMatrix _ b]
    have hdetA : (LinearMap.toMatrix b b ((GaloisOnFixedVectors X K₀ g).restrict hW')).det ≠ 0 := by
      have h1 : LinearMap.toMatrix b b ((GaloisOnFixedVectors X K₀ g).restrict hW') *
          LinearMap.toMatrix b b ((GaloisOnFixedVectors X K₀ g⁻¹).restrict (hW _)) = 1 := by
        rw [← LinearMap.toMatrix_mul]
        have hgg : GaloisOnFixedVectors X K₀ g * GaloisOnFixedVectors X K₀ g⁻¹ = 1 := by
          rw [← galoisOnFixedVectors_mul X K₀ hg (inv_mem hg), mul_inv_cancel, galoisOnFixedVectors_one]
        have : (GaloisOnFixedVectors X K₀ g).restrict hW' * (GaloisOnFixedVectors X K₀ g⁻¹).restrict (hW _) = 1 := LinearMap.ext fun x =>
          Subtype.ext (LinearMap.congr_fun hgg (x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K₀ (X.R (N - 1))))
        rw [this, LinearMap.toMatrix_one]
      exact (Matrix.isUnit_det_of_right_inverse h1).ne_zero
    have hdetM : (gen r g).val.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit (gen r g))).ne_zero
    refine CharpolyRootsNilpotent.charpoly_eq_of_trace_pow_eq₃ hdetM hdetA fun m => ?_
    have hgm := pow_mem hg m
    rw [gen_pow hr hg, htr _ hgm, hRw2 _ hgm, LinearMap.toMatrix_pow,
      Module.End.pow_restrict]
    congr 2
    exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (Fa_map_pow X K₀ hg m)
      (x : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K₀ (X.R (N - 1))))
  · have e : (GaloisOnFixedVectors X K₀ g).restrict (hW g) = LinearMap.id :=
      LinearMap.ext fun x => Subtype.ext (by simp [h1 x x.2])
    rw [hRw2 g hg, e, LinearMap.toMatrix_id]; rfl

end IwahoriConstituentRepresentation
end EichlerShimuraIwahori
end
end
section
open scoped Classical Matrix
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace CharpolyPowerTraces

variable {F V₁ V₂ : Type} [Field F] [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
  [FiniteDimensional F V₁] [FiniteDimensional F V₂]

theorem conj_eq {A₁ : Module.End F V₁} {A₂ : Module.End F V₂} {φ : V₁ →ₗ[F] V₂} (hφ : Function.Injective φ)
    (hd : Module.finrank F V₁ = Module.finrank F V₂) (hc : ∀ x, φ (A₁ x) = A₂ (φ x)) :
    (LinearMap.linearEquivOfInjective φ hφ hd).conj A₁ = A₂ := by
  refine LinearMap.ext fun y => ?_
  set e := LinearMap.linearEquivOfInjective φ hφ hd
  rw [LinearEquiv.conj_apply_apply]
  have : e (A₁ (e.symm y)) = φ (A₁ (e.symm y)) := rfl
  rw [this, hc]
  have : φ (e.symm y) = e (e.symm y) := rfl
  rw [this, LinearEquiv.apply_symm_apply]

theorem charpoly_eq_of_injective_intertwiner {A₁ : Module.End F V₁} {A₂ : Module.End F V₂} {φ : V₁ →ₗ[F] V₂} (hφ : Function.Injective φ)
    (hd : Module.finrank F V₁ = Module.finrank F V₂) (hc : ∀ x, φ (A₁ x) = A₂ (φ x)) :
    LinearMap.charpoly A₁ = LinearMap.charpoly A₂ := by
  rw [← conj_eq hφ hd hc, LinearEquiv.charpoly_conj]

theorem one_inj {A₁ : Module.End F V₁} {A₂ : Module.End F V₂} {φ : V₁ →ₗ[F] V₂} (hφ : Function.Injective φ)
    (hd : Module.finrank F V₁ = Module.finrank F V₂) (hc : ∀ x, φ (A₁ x) = A₂ (φ x)) : A₁ = 1 ↔ A₂ = 1 := by
  rw [← conj_eq hφ hd hc]
  constructor
  · intro h; rw [h]; exact LinearEquiv.conj_id _
  · intro h
    refine LinearMap.ext fun x => ?_
    set e := LinearMap.linearEquivOfInjective φ hφ hd
    have := LinearMap.congr_fun h (e x)
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Module.End.one_apply] at this
    exact e.injective this

variable {V : Type} [AddCommGroup V] [Module F V]

theorem det_ne {W : Submodule F V} {n : ℕ} (b : Module.Basis (Fin n) F W) {A A' : Module.End F V}
    (h : ∀ x ∈ W, A x ∈ W) (h' : ∀ x ∈ W, A' x ∈ W) (hAA : A * A' = 1) :
    (LinearMap.toMatrix b b (A.restrict h)).det ≠ 0 := by
  have h1 : LinearMap.toMatrix b b (A.restrict h) * LinearMap.toMatrix b b (A'.restrict h') = 1 := by
    rw [← LinearMap.toMatrix_mul]
    have : A.restrict h * A'.restrict h' = 1 := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hAA (x : V))
    rw [this, LinearMap.toMatrix_one]
  exact (Matrix.isUnit_det_of_right_inverse h1).ne_zero

theorem tr_pow {W : Submodule F V} {n : ℕ} (b : Module.Basis (Fin n) F W) {A : Module.End F V}
    (h : ∀ x ∈ W, A x ∈ W) (m : ℕ) (hm : ∀ x ∈ W, (A ^ m) x ∈ W) :
    (LinearMap.toMatrix b b (A.restrict h) ^ m).trace = LinearMap.trace F W ((A ^ m).restrict hm) := by
  rw [LinearMap.toMatrix_pow, Module.End.pow_restrict, LinearMap.trace_eq_matrix_trace F b]

end CharpolyPowerTraces
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace SandwichRangeTraceMap
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.SandwichCombinationLevel EichlerShimuraIwahori.FiniteIndexGaloisAction

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

def upMap (X : Pack T E₀ l) (L₁ L₂ : Subgroup (UnitarySimilitudeGroupType B C)) [Fintype (L₁ ⧸ L₂.subgroupOf L₁)]
    (f₁ : LevelHeckeFunctions L₁ →₀ Ql l) (sw₁ : LevelHeckeFunctions L₁ → LevelHeckeFunctions L₁) (f₂ : LevelHeckeFunctions L₂ →₀ Ql l) (sw₂ : LevelHeckeFunctions L₂ → LevelHeckeFunctions L₂) :
    LinearMap.range (EVf (X.R (N - 1)) f₂ sw₂) →ₗ[Ql l] LinearMap.range (EVf (X.R (N - 1)) f₁ sw₁) :=
  (EVf (X.R (N - 1)) f₁ sw₁ ∘ₗ FixedVectorTraceGalois.fixedVectorTraceBaseChange (Ql l) (X.R (N - 1)) L₁ L₂ ∘ₗ
    (LinearMap.range (EVf (X.R (N - 1)) f₂ sw₂)).subtype).codRestrict _ fun _ => LinearMap.mem_range_self _ _

theorem upMap_injective {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {L₁ L₂ : Subgroup (UnitarySimilitudeGroupType B C)} (hle : L₂ ≤ L₁)
    [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} {y : UnitarySimilitudeGroupType B C → ℂ}
    (hy : y ∈ P ⊓ subgroupFixedVectors L₁ (rt _))
    {f₁ : LevelHeckeFunctions L₁ →₀ Ql l} {sw₁ : LevelHeckeFunctions L₁ → LevelHeckeFunctions L₁} {eR₁ : RR L₁ (Ql l)} (h₁ : IsSandwichCombination X ι L₁ P y f₁ sw₁ eR₁)
    {f₂ : LevelHeckeFunctions L₂ →₀ Ql l} {sw₂ : LevelHeckeFunctions L₂ → LevelHeckeFunctions L₂} {eR₂ : RR L₂ (Ql l)} (h₂ : IsSandwichCombination X ι L₂ P y f₂ sw₂ eR₂) :
    Function.Injective (upMap X L₁ L₂ f₁ sw₁ f₂ sw₂) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
  have hx' : EVf (X.R (N - 1)) f₂ sw₂ x = x := by
    obtain ⟨t, ht⟩ := x.2
    rw [← ht, ← Module.End.mul_apply, h₂.2.2.1]
  exact lvl_inj hle hy h₁ h₂ hx' (congrArg Subtype.val hx)

theorem upMap_commute_galois {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {L₁ L₂ : Subgroup (UnitarySimilitudeGroupType B C)}
    [Fintype (L₁ ⧸ L₂.subgroupOf L₁)] {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} {y : UnitarySimilitudeGroupType B C → ℂ}
    {f₁ : LevelHeckeFunctions L₁ →₀ Ql l} {sw₁ : LevelHeckeFunctions L₁ → LevelHeckeFunctions L₁} {eR₁ : RR L₁ (Ql l)} (h₁ : IsSandwichCombination X ι L₁ P y f₁ sw₁ eR₁)
    (f₂ : LevelHeckeFunctions L₂ →₀ Ql l) (sw₂ : LevelHeckeFunctions L₂ → LevelHeckeFunctions L₂) (g : G)
    (hW₂ : ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f₂ sw₂), GaloisOnFixedVectors X L₂ g x ∈ LinearMap.range (EVf (X.R (N - 1)) f₂ sw₂))
    (hW₁ : ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f₁ sw₁), GaloisOnFixedVectors X L₁ g x ∈ LinearMap.range (EVf (X.R (N - 1)) f₁ sw₁))
    (x : LinearMap.range (EVf (X.R (N - 1)) f₂ sw₂)) :
    upMap X L₁ L₂ f₁ sw₁ f₂ sw₂ ((GaloisOnFixedVectors X L₂ g).restrict hW₂ x) = (GaloisOnFixedVectors X L₁ g).restrict hW₁ (upMap X L₁ L₂ f₁ sw₁ f₂ sw₂ x) := by
  apply Subtype.ext
  show EVf (X.R (N - 1)) f₁ sw₁ (FixedVectorTraceGalois.fixedVectorTraceBaseChange (Ql l) (X.R (N - 1)) L₁ L₂ (GaloisOnFixedVectors X L₂ g x)) =
    GaloisOnFixedVectors X L₁ g (EVf (X.R (N - 1)) f₁ sw₁ (FixedVectorTraceGalois.fixedVectorTraceBaseChange (Ql l) (X.R (N - 1)) L₁ L₂ x))
  rw [fixedVectorTrace_commute_galois_apply, ← Module.End.mul_apply, h₁.2.2.2.2.1 g, Module.End.mul_apply]

end SandwichRangeTraceMap
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace FrobeniusHeckeCompatibility
open UnitarySimilitudeShimura UnitarySimilitudeShimura.D UnitarySimilitudeShimura.Hk EichlerShimuraIwahori.SandwichCombinationLevel EichlerShimuraIwahori.FiniteIndexGaloisAction EichlerShimuraIwahori.SandwichRangeTraceMap

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem galoisAction_mem_range_sandwich {X : Pack T E₀ l} {ι : Ql l ≃+* ℂ} {L : Subgroup (UnitarySimilitudeGroupType B C)} {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)}
    {y : UnitarySimilitudeGroupType B C → ℂ} {f : LevelHeckeFunctions L →₀ Ql l} {sw : LevelHeckeFunctions L → LevelHeckeFunctions L} {eR : RR L (Ql l)} (hh : IsSandwichCombination X ι L P y f sw eR) (g : G) :
    ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw), GaloisOnFixedVectors X L g x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨GaloisOnFixedVectors X L g t, LinearMap.congr_fun (hh.2.2.2.2.1 g) t⟩

set_option maxHeartbeats 1600000 in
theorem frobH_of (hS : StSoft) (hC : StC) (hB1 : FixedPointsReduceToOrdinary) (hB2 : OrdinaryFixedPointsDefiniteComparison) (hCN : ParahoricToSphericalLevelPos) (X : Pack T E₀ l)
    (ι : Ql l ≃+* ℂ) (hyp : Hyp k E₀ B N C S) (hFull : T.Full E₀) {K K₀ : Subgroup (UnitarySimilitudeGroupType B C)} (hsm₀ : T.sm K₀)
    (hK₀ : K₀ ≤ K) [FiniteDimensional ℚ_[l] (subgroupFixedVectors K₀ (X.R (N - 1)))] {P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)}
    (hP : ConstU P) (hmult : HasMultiplicityOneRegular P) (hgen : HasGenericSplitParameters N P) {y₁ : UnitarySimilitudeGroupType B C → ℂ} (hy₁ : y₁ ∈ P ⊓ subgroupFixedVectors K (rt _))
    (hy₁0 : y₁ ≠ 0) {f₀ : LevelHeckeFunctions K₀ →₀ Ql l} {sw₀ : LevelHeckeFunctions K₀ → LevelHeckeFunctions K₀} {eR₀ : RR K₀ (Ql l)}
    (h₀ : IsSandwichCombination X ι K₀ P y₁ f₀ sw₀ eR₀) (hfr₀ : Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀)) = N)
    {r : Rep N (Ol l)}
    (hcp : ∀ g ∈ Gal k, ∀ hW : (∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀),
          GaloisOnFixedVectors X K₀ g x ∈ LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀)),
        (gen r g).val.charpoly = LinearMap.charpoly ((GaloisOnFixedVectors X K₀ g).restrict hW))
    (htriv : ∀ g ∈ Gal k, (∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀), GaloisOnFixedVectors X K₀ g x = x) → r g = 1)
    {w : Pl k} {ψ : Spl B N w} {K' : Subgroup (UnitarySimilitudeGroupType B C)} (M' : Model T E₀ K' ψ) (v : Over k w) (hsm' : T.sm K')
    (hK' : K' ≤ K) (hsp : SplitE E₀ w) (hG : GoodAt E₀ K' ψ) (hl : (l : Zb) ∉ v.P)
    {a : GLw w N →* UnitarySimilitudeGroupType B C} {y : UnitarySimilitudeGroupType B C → ℂ} {α : Fin N → ℂ} {c : UnitarySimilitudeGroupType B C} {z : ℂ} (hI : IsInc ψ a) (hy : y ∈ P)
    (hy0 : y ≠ 0) (hE : EigV w N ((rt _).comp a) y α) (hcz : IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c)
    (hz : rt _ c y = z • y) :
    HasFrobeniusCharpoly ι k v.P r (∏ i, (Polynomial.X - Polynomial.C (z * (qw w : ℂ) ^ (N - 1) / α i))) := by
  obtain ⟨itg, -, -, -, -⟩ := hS k E₀ B N C S hyp
  haveI := itg
  obtain ⟨K₃, hK₃, hsm₃, -⟩ := T.small_cofinal K₀ K' hsm₀ (T.small_isOpen_isCompact K' hsm').1
  have h30 : K₃ ≤ K₀ := le_trans hK₃ inf_le_left
  have h3' : K₃ ≤ K' := le_trans hK₃ inf_le_right
  haveI : Fintype (K₀ ⧸ K₃.subgroupOf K₀) :=
    @Fintype.ofFinite _ (fin_idx (T.small_isOpen_isCompact K₀ hsm₀).2 (T.small_isOpen_isCompact K₃ hsm₃).1)
  haveI : Fintype (K' ⧸ K₃.subgroupOf K') :=
    @Fintype.ofFinite _ (fin_idx (T.small_isOpen_isCompact K' hsm').2 (T.small_isOpen_isCompact K₃ hsm₃).1)
  have hyL : ∀ L ≤ K, y₁ ∈ P ⊓ subgroupFixedVectors L (rt _) := fun L hL => ⟨hy₁.1, FixedVectorTraceGalois.fix_le (rt _) hL hy₁.2⟩
  obtain ⟨f₃, sw₃, eR₃, -, h₃, fd₃, hfr₃⟩ :=
    small_level_middle_degree_finrank hS hC hB1 hB2 hCN X ι hyp hFull hsm₃ hP hmult hgen (hyL K₃ (h30.trans hK₀)) hy₁0
  obtain ⟨f', sw', eR', hsw', h', fd', hfr'⟩ :=
    small_level_middle_degree_finrank hS hC hB1 hB2 hCN X ι hyp hFull hsm' hP hmult hgen (hyL K' hK') hy₁0
  haveI := fd₃
  haveI := fd'
  have inj₀ := upMap_injective h30 (hyL K₀ hK₀) h₀ h₃
  have inj' := upMap_injective h3' (hyL K' hK') h' h₃
  have hd₀ : Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f₃ sw₃)) =
      Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f₀ sw₀)) := by rw [hfr₃, hfr₀]
  have hd' : Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f₃ sw₃)) =
      Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f' sw')) := by rw [hfr₃, hfr']
  have cpeq : ∀ g, LinearMap.charpoly ((GaloisOnFixedVectors X K₀ g).restrict (galoisAction_mem_range_sandwich h₀ g)) =
      LinearMap.charpoly ((GaloisOnFixedVectors X K' g).restrict (galoisAction_mem_range_sandwich h' g)) := fun g => by
    have e1 := CharpolyPowerTraces.charpoly_eq_of_injective_intertwiner (F := Ql l) (φ := upMap X K₀ K₃ f₀ sw₀ f₃ sw₃)
      (A₁ := (GaloisOnFixedVectors X K₃ g).restrict (galoisAction_mem_range_sandwich h₃ g)) (A₂ := (GaloisOnFixedVectors X K₀ g).restrict (galoisAction_mem_range_sandwich h₀ g)) inj₀ hd₀
      (upMap_commute_galois h₀ f₃ sw₃ g (galoisAction_mem_range_sandwich h₃ g) (galoisAction_mem_range_sandwich h₀ g))
    have e2 := CharpolyPowerTraces.charpoly_eq_of_injective_intertwiner (F := Ql l) (φ := upMap X K' K₃ f' sw' f₃ sw₃)
      (A₁ := (GaloisOnFixedVectors X K₃ g).restrict (galoisAction_mem_range_sandwich h₃ g)) (A₂ := (GaloisOnFixedVectors X K' g).restrict (galoisAction_mem_range_sandwich h' g)) inj' hd'
      (upMap_commute_galois h' f₃ sw₃ g (galoisAction_mem_range_sandwich h₃ g) (galoisAction_mem_range_sandwich h' g))
    rw [← e1, e2]
  have oneq : ∀ g, (GaloisOnFixedVectors X K' g).restrict (galoisAction_mem_range_sandwich h' g) = 1 → (GaloisOnFixedVectors X K₀ g).restrict (galoisAction_mem_range_sandwich h₀ g) = 1 := fun g h1 => by
    have e1 := CharpolyPowerTraces.one_inj (F := Ql l) (φ := upMap X K₀ K₃ f₀ sw₀ f₃ sw₃)
      (A₁ := (GaloisOnFixedVectors X K₃ g).restrict (galoisAction_mem_range_sandwich h₃ g)) (A₂ := (GaloisOnFixedVectors X K₀ g).restrict (galoisAction_mem_range_sandwich h₀ g)) inj₀ hd₀
      (upMap_commute_galois h₀ f₃ sw₃ g (galoisAction_mem_range_sandwich h₃ g) (galoisAction_mem_range_sandwich h₀ g))
    have e2 := CharpolyPowerTraces.one_inj (F := Ql l) (φ := upMap X K' K₃ f' sw' f₃ sw₃)
      (A₁ := (GaloisOnFixedVectors X K₃ g).restrict (galoisAction_mem_range_sandwich h₃ g)) (A₂ := (GaloisOnFixedVectors X K' g).restrict (galoisAction_mem_range_sandwich h' g)) inj' hd'
      (upMap_commute_galois h' f₃ sw₃ g (galoisAction_mem_range_sandwich h₃ g) (galoisAction_mem_range_sandwich h' g))
    exact e1.1 (e2.2 h1)
  refine ⟨fun s hs => htriv s hs.2 fun x hx => ?_, fun φ hφ => ?_⟩
  · have hF := Fa_eq_one_of_fixes X hs.2 (X.unr K' w ψ M' v hsm' hl (N - 1) s hs)
    have h1 : (GaloisOnFixedVectors X K' s).restrict (galoisAction_mem_range_sandwich h' s) = 1 := LinearMap.ext fun x => Subtype.ext (by
      rw [LinearMap.coe_restrict_apply, hF]; rfl)
    exact congrArg Subtype.val (LinearMap.congr_fun (oneq s h1) ⟨x, hx⟩)
  · have hne' : P ⊓ subgroupFixedVectors K' (rt _) ≠ ⊥ := fun h => hy₁0 ((Submodule.mem_bot ℂ).1 (h ▸ hyL K' hK'))
    obtain ⟨r₂, hr₂⟩ := place_trace hS hC hB1 hB2 hCN X ι hyp hsm' hP hne' hgen (hyL K' hK') hy₁0 f' sw' hsw'
      h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.1 M' v hsp hG hl hφ hI hy hy0 hE hcz hz
    obtain ⟨b'⟩ := exists_basis_of_finrank _ hfr'
    have hg : φ⁻¹ ∈ Gal k := inv_mem hφ.1
    have hAA : GaloisOnFixedVectors X K' φ⁻¹ * GaloisOnFixedVectors X K' φ = 1 := by
      rw [← galoisOnFixedVectors_mul X K' hg hφ.1, inv_mul_cancel, galoisOnFixedVectors_one]
    have hdet := CharpolyPowerTraces.det_ne b' (galoisAction_mem_range_sandwich h' φ⁻¹) (galoisAction_mem_range_sandwich h' φ) hAA
    obtain ⟨-, hcpA⟩ := SchurDensity.charpoly_eq_prod_of_trace_pow _ hdet _ (beta_ne hS hyp hgen ι hsp hI hy hy0 hE hz) r₂ fun m hm => by
      have hm' : ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f' sw'),
          (GaloisOnFixedVectors X K' φ⁻¹ ^ m) x ∈ LinearMap.range (EVf (X.R (N - 1)) f' sw') := fun x hx => by
        rw [← Fa_map_pow X K' hg m]; exact galoisAction_mem_range_sandwich h' _ x hx
      rw [CharpolyPowerTraces.tr_pow b' (galoisAction_mem_range_sandwich h' φ⁻¹) m hm']
      exact hr₂ m hm hm'
    rw [hcp _ hg (galoisAction_mem_range_sandwich h₀ _), cpeq, ← LinearMap.charpoly_toMatrix _ b', hcpA, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp

end FrobeniusHeckeCompatibility
end EichlerShimuraIwahori
end
end
section
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace OrbitSumIndependence
open UnitarySimilitudeShimura HeckeEigenvectors
variable {Γ : Type} [Group Γ] (Δ : Subgroup Γ)

def weightedOrbitSum {K : Subgroup Γ} (S : Finset (Γ ⧸ K)) (h : Γ ⧸ K → ℂ) : ℂ :=
  ∑ s ∈ S, ((cnt (Δ := Δ) S s : ℂ))⁻¹ * h s

variable {Δ}

theorem osum_eq_of_dom {K : Subgroup Γ} {S S' : Finset (Γ ⧸ K)} (D : Dom Δ S) (D' : Dom Δ S') {h : Γ ⧸ K → ℂ}
    (hh : ∀ γ : Δ, ∀ s, h (γ • s) = h s) : weightedOrbitSum Δ S h = weightedOrbitSum Δ S' h := by
  let L : Γ ⧸ K → ℂ := fun v => if v ∈ S' then ((cnt (Δ := Δ) S' v : ℂ))⁻¹ * h v else 0
  have hL : (Function.support L).Finite := S'.finite_toSet.subset fun v hv => by
    by_contra h'; exact hv (by simp [L, show v ∉ S' from h'])
  have t := transport D L hL
  have e1 : ∑ᶠ v, L v = weightedOrbitSum Δ S' h := by
    rw [finsum_eq_sum_of_support_subset (s := S') _ (fun v hv => by
      by_contra h'; exact hv (by simp [L, show v ∉ S' from h']))]
    exact Finset.sum_congr rfl fun v hv => by simp [L, hv]
  have e2 : ∀ v', ∑ᶠ γ : Δ, L (γ • v') = h v' := fun v' => by
    have : ∀ γ : Δ, L (γ • v') = (if γ • v' ∈ S' then ((cnt (Δ := Δ) S' v' : ℂ))⁻¹ else 0) * h v' := fun γ => by
      simp only [L, cnt_smul, hh]; split_ifs <;> simp
    simp_rw [this]
    rw [← finsum_mul]
    have hs := sum_w D' v'
    have e3 : (∑ᶠ γ : Δ, if γ • v' ∈ S' then ((cnt (Δ := Δ) S' v' : ℂ))⁻¹ else 0) = 1 := by
      rw [← hs]
      exact finsum_congr fun γ => by congr
    rw [e3, one_mul]
  rw [← e1, t]
  simp_rw [e2]
  rfl

section level
variable {K K' : Subgroup Γ}

def prj (K : Subgroup Γ) (v : Γ ⧸ K') : Γ ⧸ K := ((Quotient.out v : Γ) : Γ ⧸ K)

theorem prj_mk (hle : K' ≤ K) (x : Γ) : prj K ((x : Γ ⧸ K')) = ((x : Γ) : Γ ⧸ K) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K' x
  unfold prj
  rw [e]
  exact QuotientGroup.eq.2 (by simpa using hle h.2)

theorem prj_smul (hle : K' ≤ K) (g : Γ) (v : Γ ⧸ K') : prj K (g • v) = g • prj K v := by
  induction v using QuotientGroup.induction_on with
  | H x =>
    rw [show g • ((x : Γ) : Γ ⧸ K') = ((g * x : Γ) : Γ ⧸ K') from rfl, prj_mk hle, prj_mk hle]
    rfl

def basePointFibre (K K' : Subgroup Γ) : Set (Γ ⧸ K') := {v | prj K v = ((1 : Γ) : Γ ⧸ K)}

theorem fib_eq (hle : K' ≤ K) (s : Γ ⧸ K) :
    {v : Γ ⧸ K' | prj K v = s} = (fun v => (Quotient.out s : Γ) • v) '' basePointFibre K K' := by
  ext v
  constructor
  · intro hv
    refine ⟨(Quotient.out s : Γ)⁻¹ • v, ?_, by simp⟩
    show prj K _ = _
    rw [prj_smul hle, show prj K v = s from hv]
    calc (Quotient.out s : Γ)⁻¹ • s = (Quotient.out s : Γ)⁻¹ • ((Quotient.out s : Γ) : Γ ⧸ K) := by
          rw [QuotientGroup.out_eq']
      _ = (((Quotient.out s : Γ)⁻¹ * Quotient.out s : Γ) : Γ ⧸ K) := rfl
      _ = _ := by rw [inv_mul_cancel]
  · rintro ⟨u, hu, rfl⟩
    show prj K _ = s
    rw [prj_smul hle, show prj K u = _ from hu, show (Quotient.out s : Γ) • ((1 : Γ) : Γ ⧸ K) =
      ((Quotient.out s * 1 : Γ) : Γ ⧸ K) from rfl, mul_one, QuotientGroup.out_eq']

end level

section level2
variable {K K' : Subgroup Γ}

theorem fib_fin (hle : K' ≤ K) (hfin : (basePointFibre K K').Finite) (s : Γ ⧸ K) : {v : Γ ⧸ K' | prj K v = s}.Finite := by
  rw [fib_eq hle]; exact hfin.image _

theorem fib_card (hle : K' ≤ K) (hfin : (basePointFibre K K').Finite) (s : Γ ⧸ K) :
    (fib_fin hle hfin s).toFinset.card = hfin.toFinset.card := by
  have e : (fib_fin hle hfin s).toFinset = hfin.toFinset.image (fun v => (Quotient.out s : Γ) • v) := by
    ext v; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_ofPred_eq]
    rw [← Set.mem_image, ← fib_eq hle]; rfl
  rw [e, Finset.card_image_of_injective _ (MulAction.injective _)]

theorem exists_dom_osum_prj_eq_card_mul (hle : K' ≤ K) (hfin : (basePointFibre K K').Finite) {S : Finset (Γ ⧸ K)} (D : Dom Δ S)
    (h : Γ ⧸ K → ℂ) : ∃ S' : Finset (Γ ⧸ K'), Dom Δ S' ∧
      weightedOrbitSum Δ S' (fun v => h (prj K v)) = (hfin.toFinset.card : ℂ) * weightedOrbitSum Δ S h := by
  set S' := S.biUnion fun s => (fib_fin hle hfin s).toFinset with hS'
  have memS : ∀ v, v ∈ S' ↔ prj K v ∈ S := fun v => by
    simp only [hS', Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨s, hs, e⟩ => e ▸ hs, fun h' => ⟨_, h', rfl⟩⟩
  have cntE : ∀ v, cnt (Δ := Δ) S' v = cnt (Δ := Δ) S (prj K v) := fun v => by
    unfold cnt
    congr 1
    ext γ
    simp only [Set.mem_ofPred_eq, memS]
    rw [show (γ • v : Γ ⧸ K') = ((γ : Γ) • v) from rfl, prj_smul hle]
    rfl
  have D' : Dom Δ S' := ⟨fun v => by
      have := D.fin (prj K v)
      refine this.subset fun γ hγ => ?_
      simp only [Set.mem_ofPred_eq, memS] at hγ ⊢
      rw [show (γ • v : Γ ⧸ K') = ((γ : Γ) • v) from rfl, prj_smul hle] at hγ
      exact hγ,
    fun v => by
      obtain ⟨γ, hγ⟩ := D.ne (prj K v)
      refine ⟨γ, (memS _).2 ?_⟩
      rw [show (γ • v : Γ ⧸ K') = ((γ : Γ) • v) from rfl, prj_smul hle]
      exact hγ⟩
  refine ⟨S', D', ?_⟩
  unfold weightedOrbitSum
  simp_rw [cntE]
  rw [hS', Finset.sum_biUnion (fun s _ s' _ hss' => Finset.disjoint_left.2 fun v h1 h2 => hss' (by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h1 h2; rw [← h1, ← h2]))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => ((cnt (Δ := Δ) S s : ℂ))⁻¹ * h s) (fun v hv => by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv; rw [hv]), Finset.sum_const, nsmul_eq_mul,
    fib_card hle hfin s]

end level2

section trans
variable {K K₂ : Subgroup Γ} (g : Γ)

def cosetTranslate (K : Subgroup Γ) (g : Γ) (v : Γ ⧸ K₂) : Γ ⧸ K := ((Quotient.out v * g : Γ) : Γ ⧸ K)

def cosetRightTranslateInv (K₂ : Subgroup Γ) (g : Γ) (u : Γ ⧸ K) : Γ ⧸ K₂ := ((Quotient.out u * g⁻¹ : Γ) : Γ ⧸ K₂)

variable {g}

theorem trp_quotient_mk (hK : ∀ x, x ∈ K₂ ↔ g⁻¹ * x * g ∈ K) (x : Γ) :
    cosetTranslate (K₂ := K₂) K g ((x : Γ) : Γ ⧸ K₂) = ((x * g : Γ) : Γ ⧸ K) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K₂ x
  unfold cosetTranslate
  rw [e]
  refine QuotientGroup.eq.2 ?_
  have := inv_mem ((hK h).1 h.2)
  simpa [mul_assoc] using this

theorem trq_quotient_mk (hK : ∀ x, x ∈ K₂ ↔ g⁻¹ * x * g ∈ K) (y : Γ) :
    cosetRightTranslateInv (K := K) K₂ g ((y : Γ) : Γ ⧸ K) = ((y * g⁻¹ : Γ) : Γ ⧸ K₂) := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K y
  unfold cosetRightTranslateInv
  rw [e]
  refine QuotientGroup.eq.2 ?_
  refine (hK _).2 ?_
  simpa [mul_assoc] using h.2

theorem trp_trq_cancel (hK : ∀ x, x ∈ K₂ ↔ g⁻¹ * x * g ∈ K) (u : Γ ⧸ K) : cosetTranslate K g (cosetRightTranslateInv K₂ g u) = u := by
  induction u using QuotientGroup.induction_on with
  | H y => rw [trq_quotient_mk hK, trp_quotient_mk hK, inv_mul_cancel_right]

theorem trq_trp_cancel (hK : ∀ x, x ∈ K₂ ↔ g⁻¹ * x * g ∈ K) (v : Γ ⧸ K₂) : cosetRightTranslateInv K₂ g (cosetTranslate K g v) = v := by
  induction v using QuotientGroup.induction_on with
  | H y => rw [trp_quotient_mk hK, trq_quotient_mk hK, mul_inv_cancel_right]

theorem trp_map_smul (hK : ∀ x, x ∈ K₂ ↔ g⁻¹ * x * g ∈ K) (a : Γ) (v : Γ ⧸ K₂) :
    cosetTranslate K g (a • v) = a • cosetTranslate K g v := by
  induction v using QuotientGroup.induction_on with
  | H y =>
    rw [show a • ((y : Γ) : Γ ⧸ K₂) = ((a * y : Γ) : Γ ⧸ K₂) from rfl, trp_quotient_mk hK, trp_quotient_mk hK, mul_assoc]
    rfl

theorem exists_dom_osum_trp_eq (hK : ∀ x, x ∈ K₂ ↔ g⁻¹ * x * g ∈ K) {S : Finset (Γ ⧸ K)} (D : Dom Δ S) (h : Γ ⧸ K → ℂ) :
    ∃ S₂ : Finset (Γ ⧸ K₂), Dom Δ S₂ ∧ weightedOrbitSum Δ S₂ (fun v => h (cosetTranslate K g v)) = weightedOrbitSum Δ S h := by
  set S₂ := S.image (cosetRightTranslateInv K₂ g) with hS₂
  have memS : ∀ v, v ∈ S₂ ↔ cosetTranslate K g v ∈ S := fun v => by
    simp only [hS₂, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; rwa [trp_trq_cancel hK]
    · intro h'; exact ⟨_, h', trq_trp_cancel hK v⟩
  have cntE : ∀ v, cnt (Δ := Δ) S₂ v = cnt (Δ := Δ) S (cosetTranslate K g v) := fun v => by
    unfold cnt
    congr 1
    ext γ
    simp only [Set.mem_ofPred_eq, memS]
    rw [show (γ • v : Γ ⧸ K₂) = ((γ : Γ) • v) from rfl, trp_map_smul hK]
    rfl
  have D₂ : Dom Δ S₂ := ⟨fun v => by
      refine (D.fin (cosetTranslate K g v)).subset fun γ hγ => ?_
      simp only [Set.mem_ofPred_eq, memS] at hγ ⊢
      rw [show (γ • v : Γ ⧸ K₂) = ((γ : Γ) • v) from rfl, trp_map_smul hK] at hγ
      exact hγ,
    fun v => by
      obtain ⟨γ, hγ⟩ := D.ne (cosetTranslate K g v)
      refine ⟨γ, (memS _).2 ?_⟩
      rw [show (γ • v : Γ ⧸ K₂) = ((γ : Γ) • v) from rfl, trp_map_smul hK]
      exact hγ⟩
  refine ⟨S₂, D₂, ?_⟩
  unfold weightedOrbitSum
  simp_rw [cntE]
  rw [hS₂, Finset.sum_image (fun u _ u' _ e => by rw [← trp_trq_cancel hK u, e, trp_trq_cancel hK])]
  simp_rw [trp_trq_cancel hK]

end trans

end OrbitSumIndependence
end EichlerShimuraIwahori
end
end
section
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
namespace InvariantHermitianPositivity
open UnitarySimilitudeShimura HeckeEigenvectors OrbitSumIndependence
variable {Γ : Type} [Group Γ] {Δ : Subgroup Γ}

def hF (K : Subgroup Γ) (F G : Γ → ℂ) (s : Γ ⧸ K) : ℂ := F (Quotient.out s) * conj (G (Quotient.out s))

def IsRightSubgroupInvariant (K : Subgroup Γ) (F : Γ → ℂ) : Prop := ∀ k ∈ K, ∀ x, F (x * k) = F x

def IsLeftSubgroupInvariant (Δ : Subgroup Γ) (F : Γ → ℂ) : Prop := ∀ γ ∈ Δ, ∀ x, F (γ * x) = F x

theorem rightInvariant_apply_quotient_out {K : Subgroup Γ} {F : Γ → ℂ} (hF : IsRightSubgroupInvariant K F) (x : Γ) : F (Quotient.out ((x : Γ) : Γ ⧸ K)) = F x := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [e, hF h h.2]

theorem hF_mk {K : Subgroup Γ} {F G : Γ → ℂ} (h1 : IsRightSubgroupInvariant K F) (h2 : IsRightSubgroupInvariant K G) (x : Γ) :
    hF K F G ((x : Γ) : Γ ⧸ K) = F x * conj (G x) := by
  simp only [hF, rightInvariant_apply_quotient_out h1, rightInvariant_apply_quotient_out h2]

theorem hF_smul {K : Subgroup Γ} {F G : Γ → ℂ} (h1 : IsRightSubgroupInvariant K F) (h2 : IsRightSubgroupInvariant K G) (l1 : IsLeftSubgroupInvariant Δ F) (l2 : IsLeftSubgroupInvariant Δ G)
    (γ : Δ) (s : Γ ⧸ K) : hF K F G (γ • s) = hF K F G s := by
  induction s using QuotientGroup.induction_on with
  | H x =>
    rw [show γ • ((x : Γ) : Γ ⧸ K) = (((γ : Γ) * x : Γ) : Γ ⧸ K) from rfl, hF_mk h1 h2, hF_mk h1 h2,
      l1 _ γ.2, l2 _ γ.2]

theorem hF_prj {K K' : Subgroup Γ} (hle : K' ≤ K) {F G : Γ → ℂ} (h1 : IsRightSubgroupInvariant K F) (h2 : IsRightSubgroupInvariant K G) (v : Γ ⧸ K') :
    hF K' F G v = hF K F G (prj K v) := by
  simp only [hF, prj, rightInvariant_apply_quotient_out h1, rightInvariant_apply_quotient_out h2]

theorem hF_translate_eq_hF_trp {K K₂ : Subgroup Γ} {g : Γ} (hK : ∀ x, x ∈ K₂ ↔ g⁻¹ * x * g ∈ K) {F G : Γ → ℂ}
    (h1 : IsRightSubgroupInvariant K F) (h2 : IsRightSubgroupInvariant K G) (v : Γ ⧸ K₂) :
    hF K₂ (fun x => F (x * g)) (fun x => G (x * g)) v = hF K F G (cosetTranslate K g v) := by
  simp only [hF, cosetTranslate, rightInvariant_apply_quotient_out h1, rightInvariant_apply_quotient_out h2]

variable (Δ) in
def val {K : Subgroup Γ} (S : Finset (Γ ⧸ K)) (F G : Γ → ℂ) : ℂ :=
  weightedOrbitSum Δ S (hF K F G) / weightedOrbitSum Δ S (hF K 1 1)

theorem one_rightInvariant (K : Subgroup Γ) : IsRightSubgroupInvariant K (1 : Γ → ℂ) := fun _ _ _ => rfl
theorem lInv_one : IsLeftSubgroupInvariant Δ (1 : Γ → ℂ) := fun _ _ _ => rfl

theorem val_indep {K : Subgroup Γ} {S S' : Finset (Γ ⧸ K)} (D : Dom Δ S) (D' : Dom Δ S') {F G : Γ → ℂ}
    (h1 : IsRightSubgroupInvariant K F) (h2 : IsRightSubgroupInvariant K G) (l1 : IsLeftSubgroupInvariant Δ F) (l2 : IsLeftSubgroupInvariant Δ G) : val Δ S F G = val Δ S' F G := by
  unfold val
  rw [osum_eq_of_dom D D' (hF_smul h1 h2 l1 l2), osum_eq_of_dom D D' (hF_smul (one_rightInvariant K) (one_rightInvariant K) lInv_one lInv_one)]

theorem rInv_of_le {K K' : Subgroup Γ} (hle : K' ≤ K) {F : Γ → ℂ} (h : IsRightSubgroupInvariant K F) : IsRightSubgroupInvariant K' F :=
  fun k hk x => h k (hle hk) x

theorem val_level {K K' : Subgroup Γ} (hle : K' ≤ K) (hfin : (basePointFibre K K').Finite) {S : Finset (Γ ⧸ K)}
    (D : Dom Δ S) {S' : Finset (Γ ⧸ K')} (D' : Dom Δ S') {F G : Γ → ℂ} (h1 : IsRightSubgroupInvariant K F) (h2 : IsRightSubgroupInvariant K G)
    (l1 : IsLeftSubgroupInvariant Δ F) (l2 : IsLeftSubgroupInvariant Δ G) : val Δ S' F G = val Δ S F G := by
  obtain ⟨S₃, D₃, e₃⟩ := exists_dom_osum_prj_eq_card_mul hle hfin D (hF K F G)
  obtain ⟨S₄, D₄, e₄⟩ := exists_dom_osum_prj_eq_card_mul hle hfin D (hF K 1 1)
  have c0 : (hfin.toFinset.card : ℂ) ≠ 0 := by
    have : ((1 : Γ) : Γ ⧸ K') ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]; show prj K _ = _; rw [prj_mk hle]
    exact_mod_cast (Finset.card_pos.2 ⟨_, this⟩).ne'
  rw [val_indep D' D₃ (rInv_of_le hle h1) (rInv_of_le hle h2) l1 l2]
  unfold val
  have n1 : weightedOrbitSum Δ S₃ (hF K' F G) = (hfin.toFinset.card : ℂ) * weightedOrbitSum Δ S (hF K F G) := by
    rw [← e₃]; congr 1; funext v; exact hF_prj hle h1 h2 v
  have n2 : weightedOrbitSum Δ S₃ (hF K' 1 1) = (hfin.toFinset.card : ℂ) * weightedOrbitSum Δ S (hF K 1 1) := by
    rw [osum_eq_of_dom D₃ D₄ (hF_smul (one_rightInvariant K') (one_rightInvariant K') lInv_one lInv_one), ← e₄]
    congr 1
  rw [n1, n2, mul_div_mul_left _ _ c0]

theorem val_trans {K K₂ : Subgroup Γ} {g : Γ} (hK : ∀ x, x ∈ K₂ ↔ g⁻¹ * x * g ∈ K) {S : Finset (Γ ⧸ K)}
    (D : Dom Δ S) {S₂ : Finset (Γ ⧸ K₂)} (D₂ : Dom Δ S₂) {F G : Γ → ℂ} (h1 : IsRightSubgroupInvariant K F) (h2 : IsRightSubgroupInvariant K G)
    (l1 : IsLeftSubgroupInvariant Δ F) (l2 : IsLeftSubgroupInvariant Δ G) : val Δ S₂ (fun x => F (x * g)) (fun x => G (x * g)) = val Δ S F G := by
  have r : ∀ {H : Γ → ℂ}, IsRightSubgroupInvariant K H → IsRightSubgroupInvariant K₂ (fun x => H (x * g)) := fun {H} hH k hk x => by
    show H (x * k * g) = H (x * g)
    have := hH _ ((hK k).1 hk) (x * g)
    rw [← this]; congr 1; group
  have l : ∀ {H : Γ → ℂ}, IsLeftSubgroupInvariant Δ H → IsLeftSubgroupInvariant Δ (fun x => H (x * g)) := fun {H} hH γ hγ x => by
    show H (γ * x * g) = H (x * g)
    rw [mul_assoc, hH γ hγ]
  obtain ⟨S₃, D₃, e₃⟩ := exists_dom_osum_trp_eq hK D (hF K F G)
  obtain ⟨S₄, D₄, e₄⟩ := exists_dom_osum_trp_eq hK D (hF K 1 1)
  rw [val_indep D₂ D₃ (r h1) (r h2) (l l1) (l l2)]
  unfold val
  have n1 : weightedOrbitSum Δ S₃ (hF K₂ (fun x => F (x * g)) (fun x => G (x * g))) = weightedOrbitSum Δ S (hF K F G) := by
    rw [← e₃]; congr 1; funext v; exact hF_translate_eq_hF_trp hK h1 h2 v
  have n2 : weightedOrbitSum Δ S₃ (hF K₂ 1 1) = weightedOrbitSum Δ S (hF K 1 1) := by
    rw [osum_eq_of_dom D₃ D₄ (hF_smul (one_rightInvariant K₂) (one_rightInvariant K₂) lInv_one lInv_one), ← e₄]
    congr 1
  rw [n1, n2]

section alg
variable {K : Subgroup Γ} (S : Finset (Γ ⧸ K))

theorem osum_map_add (h h' : Γ ⧸ K → ℂ) : weightedOrbitSum Δ S (h + h') = weightedOrbitSum Δ S h + weightedOrbitSum Δ S h' := by
  unfold weightedOrbitSum; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by simp [mul_add]

theorem orbitSum_smul (c : ℂ) (h : Γ ⧸ K → ℂ) : weightedOrbitSum Δ S (c • h) = c * weightedOrbitSum Δ S h := by
  unfold weightedOrbitSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp; ring

theorem osum_conj_eq_conj_osum (h : Γ ⧸ K → ℂ) : weightedOrbitSum Δ S (fun s => conj (h s)) = conj (weightedOrbitSum Δ S h) := by
  unfold weightedOrbitSum; rw [map_sum]; exact Finset.sum_congr rfl fun s _ => by simp

theorem val_add_l (F F' G : Γ → ℂ) : val Δ S (F + F') G = val Δ S F G + val Δ S F' G := by
  unfold val
  rw [show hF K (F + F') G = hF K F G + hF K F' G from funext fun s => by simp [hF, add_mul], osum_map_add, add_div]

theorem val_smul_l (c : ℂ) (F G : Γ → ℂ) : val Δ S (c • F) G = c * val Δ S F G := by
  unfold val
  rw [show hF K (c • F) G = c • hF K F G from funext fun s => by simp [hF, mul_assoc], orbitSum_smul, mul_div_assoc]

theorem val_add_r (F G G' : Γ → ℂ) : val Δ S F (G + G') = val Δ S F G + val Δ S F G' := by
  unfold val
  rw [show hF K F (G + G') = hF K F G + hF K F G' from funext fun s => by simp [hF, mul_add], osum_map_add, add_div]

theorem val_smul_r (c : ℂ) (F G : Γ → ℂ) : val Δ S F (c • G) = conj c * val Δ S F G := by
  unfold val
  rw [show hF K F (c • G) = conj c • hF K F G from funext fun s => by simp [hF]; ring, orbitSum_smul, mul_div_assoc]

theorem den_real : conj (weightedOrbitSum Δ S (hF K 1 1)) = weightedOrbitSum Δ S (hF K 1 1) := by
  rw [← osum_conj_eq_conj_osum]; congr 1; funext s; simp [hF]

theorem val_conj (F G : Γ → ℂ) : val Δ S G F = conj (val Δ S F G) := by
  unfold val
  rw [map_div₀, den_real, ← osum_conj_eq_conj_osum]
  congr 2; funext s; simp [hF, mul_comm]

theorem osum_re_pos_and_im_eq_zero (D : Dom Δ S) {h : Γ ⧸ K → ℂ} (hr : ∀ s, (h s).im = 0) (hn : ∀ s, 0 ≤ (h s).re)
    (hp : ∃ s ∈ S, 0 < (h s).re) : 0 < (weightedOrbitSum Δ S h).re ∧ (weightedOrbitSum Δ S h).im = 0 := by
  unfold weightedOrbitSum
  have c0 : ∀ s, (0 : ℝ) < cnt (Δ := Δ) S s := fun s => by exact_mod_cast cnt_pos D s
  have t : ∀ s, (((cnt (Δ := Δ) S s : ℂ))⁻¹ * h s) = ((((cnt (Δ := Δ) S s : ℝ))⁻¹ * (h s).re : ℝ) : ℂ) := fun s => by
    apply Complex.ext <;> simp [hr s, Complex.inv_re, Complex.inv_im]
  simp_rw [t]
  rw [← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  obtain ⟨s₀, hs₀, hp₀⟩ := hp
  exact Finset.sum_pos' (fun s _ => mul_nonneg (inv_nonneg.2 (c0 s).le) (hn s))
    ⟨s₀, hs₀, mul_pos (inv_pos.2 (c0 s₀)) hp₀⟩

theorem val_pos (D : Dom Δ S) {F : Γ → ℂ} (h1 : IsRightSubgroupInvariant K F) (l1 : IsLeftSubgroupInvariant Δ F) (F0 : F ≠ 0) :
    0 < (val Δ S F F).re := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 F0
  obtain ⟨γ, hγ⟩ := D.ne ((z : Γ) : Γ ⧸ K)
  have hval : hF K F F (γ • ((z : Γ) : Γ ⧸ K)) = F z * conj (F z) := by
    rw [show γ • ((z : Γ) : Γ ⧸ K) = (((γ : Γ) * z : Γ) : Γ ⧸ K) from rfl, hF_mk h1 h1, l1 _ γ.2]
  have n := osum_re_pos_and_im_eq_zero S D (h := hF K F F) (fun s => by simp [hF, Complex.mul_conj])
    (fun s => by simp [hF, Complex.mul_conj]; exact Complex.normSq_nonneg _)
    ⟨_, hγ, by rw [hval, Complex.mul_conj]; simp [Complex.normSq_pos.2 hz]⟩
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := ⟨_, hγ⟩
  have d := osum_re_pos_and_im_eq_zero S D (h := hF K 1 1) (fun s => by simp [hF]) (fun s => by simp [hF])
    ⟨s₀, hs₀, by simp [hF]⟩
  unfold val
  rw [Complex.div_re]
  have e1 : (weightedOrbitSum Δ S (hF K 1 1)).im = 0 := d.2
  rw [e1, n.2]
  simp only [mul_zero, zero_div, add_zero]
  rw [Complex.normSq_apply, e1, mul_zero, add_zero]
  exact div_pos (mul_pos n.1 d.1) (mul_pos d.1 d.1)
end alg

end InvariantHermitianPositivity
end EichlerShimuraIwahori
end
end
section
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
namespace AutomorphicInnerProductUnitarity
open UnitarySimilitudeShimura HeckeEigenvectors OrbitSumIndependence InvariantHermitianPositivity
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {Δ : Subgroup Γ}

def IsOpenCompact (K : Subgroup Γ) : Prop := IsOpen (K : Set Γ) ∧ IsCompact (K : Set Γ)

theorem isOpenCompact_inf {K K' : Subgroup Γ} (h : IsOpenCompact K) (h' : IsOpenCompact K') [T2Space Γ] : IsOpenCompact (K ⊓ K') :=
  ⟨h.1.inter h'.1, h.2.inter_right (Subgroup.isClosed_of_isOpen K' h'.1)⟩

theorem fib_finite {K K' : Subgroup Γ} (hK : IsOpenCompact K) (hK' : IsOpenCompact K') : (basePointFibre K K').Finite := by
  have : DiscreteTopology (Γ ⧸ K') := QuotientGroup.discreteTopology hK'.1
  have hc : IsCompact ((fun k : Γ => ((k : Γ) : Γ ⧸ K')) '' (K : Set Γ)) :=
    hK.2.image continuous_quot_mk
  refine hc.finite_of_discrete.subset fun v hv => ?_
  refine ⟨Quotient.out v, ?_, QuotientGroup.out_eq' v⟩
  have : ((Quotient.out v : Γ) : Γ ⧸ K) = ((1 : Γ) : Γ ⧸ K) := hv
  have := QuotientGroup.eq.1 this
  simpa using inv_mem this

def conjugation₂ (g : Γ) (K : Subgroup Γ) : Subgroup Γ := K.comap (MulAut.conj g⁻¹).toMonoidHom

theorem mem_conjugateSubgroup_iff₂ (g : Γ) (K : Subgroup Γ) (x : Γ) : x ∈ conjugation₂ g K ↔ g⁻¹ * x * g ∈ K := by
  simp [conjugation₂]

theorem isOpenCompact_conjugateSubgroup (g : Γ) {K : Subgroup Γ} (h : IsOpenCompact K) : IsOpenCompact (conjugation₂ g K) := by
  have e1 : (conjugation₂ g K : Set Γ) = (fun x => g⁻¹ * x * g) ⁻¹' (K : Set Γ) := by ext x; exact mem_conjugateSubgroup_iff₂ g K x
  refine ⟨by rw [e1]; exact h.1.preimage (by continuity), ?_⟩
  have e : (conjugation₂ g K : Set Γ) = (fun x => g * x * g⁻¹) '' (K : Set Γ) := by
    ext x
    simp only [SetLike.mem_coe, mem_conjugateSubgroup_iff₂, Set.mem_image]
    constructor
    · intro hx; exact ⟨_, hx, by group⟩
    · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
  rw [e]; exact h.2.image (by continuity)

section form
variable [T2Space Γ] (hdom : ∀ K : Subgroup Γ, IsOpenCompact K → ∃ S : Finset (Γ ⧸ K), Dom Δ S)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] (φ : Y →ₗ[ℂ] (Γ → ℂ)) (hr : ∀ y, ∃ K : Subgroup Γ, IsOpenCompact K ∧ IsRightSubgroupInvariant K (φ y))

def fixingLevel (y : Y) : Subgroup Γ := Classical.choose (hr y)
theorem oc_kof (y : Y) : IsOpenCompact (fixingLevel φ hr y) := (Classical.choose_spec (hr y)).1
theorem rightInvariant_stabilizingLevel (y : Y) : IsRightSubgroupInvariant (fixingLevel φ hr y) (φ y) := (Classical.choose_spec (hr y)).2

def sof {K : Subgroup Γ} (hK : IsOpenCompact K) : Finset (Γ ⧸ K) := Classical.choose (hdom K hK)
theorem sof_dom {K : Subgroup Γ} (hK : IsOpenCompact K) : Dom Δ (sof hdom hK) := Classical.choose_spec (hdom K hK)

def massNormalisedInnerForm (x y : Y) : ℂ :=
  val Δ (sof hdom (isOpenCompact_inf (oc_kof φ hr x) (oc_kof φ hr y))) (φ y) (φ x)

theorem innerProductForm_eq_finite_level (hl : ∀ y, IsLeftSubgroupInvariant Δ (φ y)) {K : Subgroup Γ} (hK : IsOpenCompact K) {S : Finset (Γ ⧸ K)} (D : Dom Δ S) (x y : Y)
    (h1 : IsRightSubgroupInvariant K (φ x)) (h2 : IsRightSubgroupInvariant K (φ y)) : val Δ S (φ y) (φ x) = massNormalisedInnerForm hdom φ hr x y := by
  have h0 := isOpenCompact_inf (oc_kof φ hr x) (oc_kof φ hr y)
  have h01 := isOpenCompact_inf hK h0
  obtain ⟨S₁, D₁⟩ := hdom _ h01
  have rx : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ x) := rInv_of_le inf_le_left (rightInvariant_stabilizingLevel φ hr x)
  have ry : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ y) := rInv_of_le inf_le_right (rightInvariant_stabilizingLevel φ hr y)
  unfold massNormalisedInnerForm
  rw [← val_level inf_le_left (fib_finite hK h01) D D₁ h2 h1 (hl y) (hl x),
    val_level inf_le_right (fib_finite h0 h01) (sof_dom hdom h0) D₁ ry rx (hl y) (hl x)]

end form

section unitz
variable [T2Space Γ] (hdom : ∀ K : Subgroup Γ, IsOpenCompact K → ∃ S : Finset (Γ ⧸ K), Dom Δ S)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] (φ : Y →ₗ[ℂ] (Γ → ℂ)) (hr : ∀ y, ∃ K : Subgroup Γ, IsOpenCompact K ∧ IsRightSubgroupInvariant K (φ y))
  (hl : ∀ y, IsLeftSubgroupInvariant Δ (φ y))

theorem rInv_add {K : Subgroup Γ} {F G : Γ → ℂ} (h1 : IsRightSubgroupInvariant K F) (h2 : IsRightSubgroupInvariant K G) : IsRightSubgroupInvariant K (F + G) :=
  fun k hk x => by simp [h1 k hk x, h2 k hk x]

theorem rInv_smul {K : Subgroup Γ} {F : Γ → ℂ} (c : ℂ) (h1 : IsRightSubgroupInvariant K F) : IsRightSubgroupInvariant K (c • F) :=
  fun k hk x => by simp [h1 k hk x]

theorem kr (y : Y) {K : Subgroup Γ} (hle : K ≤ fixingLevel φ hr y) : IsRightSubgroupInvariant K (φ y) := rInv_of_le hle (rightInvariant_stabilizingLevel φ hr y)

include hl in
theorem innerProductForm_add_right (x y y' : Y) : massNormalisedInnerForm hdom φ hr x (y + y') = massNormalisedInnerForm hdom φ hr x y + massNormalisedInnerForm hdom φ hr x y' := by
  have hK := isOpenCompact_inf (isOpenCompact_inf (oc_kof φ hr x) (oc_kof φ hr y)) (oc_kof φ hr y')
  have D := sof_dom hdom hK
  have rx : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y ⊓ fixingLevel φ hr y') (φ x) := kr φ hr x (le_trans inf_le_left inf_le_left)
  have ry : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y ⊓ fixingLevel φ hr y') (φ y) := kr φ hr y (le_trans inf_le_left inf_le_right)
  have ry' : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y ⊓ fixingLevel φ hr y') (φ y') := kr φ hr y' inf_le_right
  rw [← innerProductForm_eq_finite_level hdom φ hr hl hK D x (y + y') rx (by rw [map_add]; exact rInv_add ry ry'),
    ← innerProductForm_eq_finite_level hdom φ hr hl hK D x y rx ry, ← innerProductForm_eq_finite_level hdom φ hr hl hK D x y' rx ry', map_add, val_add_l]

include hl in
theorem innerProductForm_smul_right (x y : Y) (c : ℂ) : massNormalisedInnerForm hdom φ hr x (c • y) = c * massNormalisedInnerForm hdom φ hr x y := by
  have hK := isOpenCompact_inf (oc_kof φ hr x) (oc_kof φ hr y)
  have D := sof_dom hdom hK
  have rx : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ x) := kr φ hr x inf_le_left
  have ry : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ y) := kr φ hr y inf_le_right
  rw [← innerProductForm_eq_finite_level hdom φ hr hl hK D x (c • y) rx (by rw [map_smul]; exact rInv_smul c ry),
    ← innerProductForm_eq_finite_level hdom φ hr hl hK D x y rx ry, map_smul, val_smul_l]

include hl in
theorem innerProductForm_add_left (x x' y : Y) : massNormalisedInnerForm hdom φ hr (x + x') y = massNormalisedInnerForm hdom φ hr x y + massNormalisedInnerForm hdom φ hr x' y := by
  have hK := isOpenCompact_inf (isOpenCompact_inf (oc_kof φ hr x) (oc_kof φ hr x')) (oc_kof φ hr y)
  have D := sof_dom hdom hK
  have rx : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr x' ⊓ fixingLevel φ hr y) (φ x) := kr φ hr x (le_trans inf_le_left inf_le_left)
  have rx' : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr x' ⊓ fixingLevel φ hr y) (φ x') := kr φ hr x' (le_trans inf_le_left inf_le_right)
  have ry : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr x' ⊓ fixingLevel φ hr y) (φ y) := kr φ hr y inf_le_right
  rw [← innerProductForm_eq_finite_level hdom φ hr hl hK D (x + x') y (by rw [map_add]; exact rInv_add rx rx') ry,
    ← innerProductForm_eq_finite_level hdom φ hr hl hK D x y rx ry, ← innerProductForm_eq_finite_level hdom φ hr hl hK D x' y rx' ry, map_add, val_add_r]

include hl in
theorem innerProductForm_smul_left (x y : Y) (c : ℂ) : massNormalisedInnerForm hdom φ hr (c • x) y = conj c * massNormalisedInnerForm hdom φ hr x y := by
  have hK := isOpenCompact_inf (oc_kof φ hr x) (oc_kof φ hr y)
  have D := sof_dom hdom hK
  have rx : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ x) := kr φ hr x inf_le_left
  have ry : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ y) := kr φ hr y inf_le_right
  rw [← innerProductForm_eq_finite_level hdom φ hr hl hK D (c • x) y (by rw [map_smul]; exact rInv_smul c rx) ry,
    ← innerProductForm_eq_finite_level hdom φ hr hl hK D x y rx ry, map_smul, val_smul_r]

include hl in
theorem innerProductForm_conj_symm (x y : Y) : massNormalisedInnerForm hdom φ hr y x = conj (massNormalisedInnerForm hdom φ hr x y) := by
  have hK := isOpenCompact_inf (oc_kof φ hr x) (oc_kof φ hr y)
  have D := sof_dom hdom hK
  have rx : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ x) := kr φ hr x inf_le_left
  have ry : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ y) := kr φ hr y inf_le_right
  rw [← innerProductForm_eq_finite_level hdom φ hr hl hK D y x ry rx, ← innerProductForm_eq_finite_level hdom φ hr hl hK D x y rx ry, val_conj]

include hl in
theorem innerProductForm_self_re_pos (inj : Function.Injective φ) (x : Y) (hx : x ≠ 0) : 0 < (massNormalisedInnerForm hdom φ hr x x).re := by
  have hK := oc_kof φ hr x
  have D := sof_dom hdom hK
  rw [← innerProductForm_eq_finite_level hdom φ hr hl hK D x x (rightInvariant_stabilizingLevel φ hr x) (rightInvariant_stabilizingLevel φ hr x)]
  exact val_pos _ D (rightInvariant_stabilizingLevel φ hr x) (hl x) (fun e => hx (inj (e.trans (map_zero φ).symm)))

include hl in
theorem innerProductForm_invariant {H : Type} [Group H] (ρ : Representation ℂ H Y) (a : H →* Γ)
    (heq : ∀ h y, φ (ρ h y) = fun z => φ y (z * a h)) (h : H) (x y : Y) :
    massNormalisedInnerForm hdom φ hr (ρ h x) (ρ h y) = massNormalisedInnerForm hdom φ hr x y := by
  have hK := isOpenCompact_inf (oc_kof φ hr x) (oc_kof φ hr y)
  have D := sof_dom hdom hK
  have rx : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ x) := kr φ hr x inf_le_left
  have ry : IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) (φ y) := kr φ hr y inf_le_right
  have hK₂ := isOpenCompact_conjugateSubgroup (a h) hK
  have D₂ := sof_dom hdom hK₂
  have hc := mem_conjugateSubgroup_iff₂ (a h) (fixingLevel φ hr x ⊓ fixingLevel φ hr y)
  have r : ∀ {F : Γ → ℂ}, IsRightSubgroupInvariant (fixingLevel φ hr x ⊓ fixingLevel φ hr y) F →
      IsRightSubgroupInvariant (conjugation₂ (a h) (fixingLevel φ hr x ⊓ fixingLevel φ hr y)) (fun z => F (z * a h)) := fun {F} hF k hk z => by
    show F (z * k * a h) = F (z * a h)
    have := hF _ ((hc k).1 hk) (z * a h)
    rw [← this]; congr 1; group
  rw [← innerProductForm_eq_finite_level hdom φ hr hl hK₂ D₂ (ρ h x) (ρ h y) (by rw [heq]; exact r rx) (by rw [heq]; exact r ry),
    heq, heq, val_trans hc D D₂ ry rx (hl y) (hl x), innerProductForm_eq_finite_level hdom φ hr hl hK D x y rx ry]

include hdom hr hl in
theorem unitz_of (inj : Function.Injective φ) {H : Type} [Group H] (ρ : Representation ℂ H Y) (a : H →* Γ)
    (heq : ∀ h y, φ (ρ h y) = fun z => φ y (z * a h)) : LocalHarmonicAnalysis.IsUnitarizableSmooth ρ := by
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (massNormalisedInnerForm hdom φ hr)
    (innerProductForm_add_left hdom φ hr hl) (fun c x y => innerProductForm_smul_left hdom φ hr hl x y c)
    (innerProductForm_add_right hdom φ hr hl) (fun c x y => innerProductForm_smul_right hdom φ hr hl x y c), fun x hx => ?_, fun x y => ?_,
    fun g x y => ?_⟩
  · exact innerProductForm_self_re_pos hdom φ hr hl inj x hx
  · exact innerProductForm_conj_symm hdom φ hr hl x y
  · exact innerProductForm_invariant hdom φ hr hl ρ a heq g x y
end unitz

end AutomorphicInnerProductUnitarity
end EichlerShimuraIwahori
end
end
