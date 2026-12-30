import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.Modifications
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.ModificationProperties
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.EquivariantPieces
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.OperatorChains
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.CellFiltration
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.FunctionalSymmetry
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.CorrespondenceGeometry
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.ExtensionByZero
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.LimitOperatorsFitting
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.RelativeFrobenius
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.IntertwiningGenerators
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.CuttingOverValuationRing
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.ThetaActionExistence
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.TwistedModificationMap₂ EichlerShimuraIwahori.ModificationMapPullback EichlerShimuraIwahori.ModificationTwistCharacterisation
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
  (Δ : DegreeFunctions ν A Empty) (θ : SemilinearAutomorphism A) (hG : IsIso θ.τG) (hP : A.HasProperBaseChange Λ)

include hA hl hL Δ in
theorem th_ex (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M) (b : ℤ) : ∃ (μ₁ : ModelModification Λ A) (o₁ : μ₁.Over μ)
    (o₂ : μ₁.Over (twistedModification Λ θ hG μ)) (T : Module.End Λ (HS Λ μ.B s b)),
    ∀ z, o₁.pul s (s.pre o₁.r) b (T z) = o₂.pul s (s.pre o₁.r) b z := by
  obtain ⟨μ₁, ⟨o₁⟩, ⟨o₂⟩⟩ := refine hA hl hL Δ μ (twistedModification Λ θ hG μ)
  let e := LinearEquiv.ofBijective (o₁.pul s (s.pre o₁.r) b) (bijective_pullback_pre hA hl hL Δ o₁ s b)
  exact ⟨μ₁, o₁, o₂, e.symm.toLinearMap ∘ₗ o₂.pul s (s.pre o₁.r) b, fun z => e.apply_symm_apply _⟩

include hA h1 hl hL Δ in
theorem th_comm {I : Type} {U : I → ModelCorrespondence A A} (hF : Fam Λ U) (hE : θ.Eqv U) (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M)
    (a : AbstractPiece A.Pt) (b : ℤ) (hs : μ.Reps s a) (hst : a.IsStablePiece U) (ha : θ.Inv a)
    (ρ0 : MvPolynomial I ℤ →+* Module.End Λ (HS Λ μ.B s b)) (hρ0 : IsAct U μ s b ρ0) (μ₁ : ModelModification Λ A)
    (o₁ : μ₁.Over μ) (o₂ : μ₁.Over (twistedModification Λ θ hG μ)) (T : Module.End Λ (HS Λ μ.B s b))
    (hT : ∀ z, o₁.pul s (s.pre o₁.r) b (T z) = o₂.pul s (s.pre o₁.r) b z) (f : MvPolynomial I ℤ)
    (z : HS Λ μ.B s b) : T (ρ0 f z) = ρ0 f (T z) := by
  have hsT := (reps_iff θ hG μ s a ha).2 hs
  have hs₁ := represents_preimage_of_over h1 hl hL o₁ hs
  obtain ⟨ρ₁, hρ₁⟩ := (((h1 O K hl hL A).2.2.2.2.2.2.2.2.2 I U hF).1 μ₁ _ a b hs₁ hst).exists
  have hθ := TwistedHeckeAction.act_tw θ hG hA h1 hl hL hF hE μ s a b hs hst ha ρ0 hρ0
  have eq := ((h1 O K hl hL A).2.2.2.2.2.2.2.2.2 I U hF).2.1
  have e1 := eq μ₁ μ o₁ s _ a a b ρ0 ρ₁ hs hs₁ (to_refl a) hst hst hρ0 hρ₁ f
  have e2 := eq μ₁ (twistedModification Λ θ hG μ) o₂ s _ a a b ρ0 ρ₁ hsT hs₁ (to_refl a) hst hst hθ hρ₁ f
  apply (bijective_pullback_pre hA hl hL Δ o₁ s b).1
  calc o₁.pul s (s.pre o₁.r) b (T (ρ0 f z)) = o₂.pul s (s.pre o₁.r) b (ρ0 f z) := hT _
    _ = ρ₁ f (o₂.pul s (s.pre o₁.r) b z) := e2 z
    _ = ρ₁ f (o₁.pul s (s.pre o₁.r) b (T z)) := by rw [hT]
    _ = o₁.pul s (s.pre o₁.r) b (ρ0 f (T z)) := (e1 (T z)).symm

end EichlerShimuraIwahori.ThetaActionExistence
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.ExtendedOperatorAction
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.TwistedModificationMap₂ EichlerShimuraIwahori.ModificationMapPullback EichlerShimuraIwahori.ModificationTwistCharacterisation EichlerShimuraIwahori.ThetaActionExistence

section
variable {Λ : Type} [CommRing Λ] {M : Type*} [AddCommGroup M] [Module Λ M] {I : Type}

def extendByCommutingOperator (ρ0 : MvPolynomial I ℤ →+* Module.End Λ M) (T : Module.End Λ M) (h : ∀ f, Commute (ρ0 f) T) :
    MvPolynomial (Option I) ℤ →+* Module.End Λ M :=
  (Polynomial.eval₂RingHom' ρ0 T h).comp (MvPolynomial.optionEquivLeft ℤ I).toRingEquiv.toRingHom

theorem extendByCommutingOperator_X_none (ρ0 : MvPolynomial I ℤ →+* Module.End Λ M) (T : Module.End Λ M) (h : ∀ f, Commute (ρ0 f) T) :
    extendByCommutingOperator ρ0 T h (MvPolynomial.X none) = T := by
  show Polynomial.eval₂ ρ0 T (MvPolynomial.optionEquivLeft ℤ I (MvPolynomial.X none)) = T
  rw [MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X]

theorem extendByCommutingOperator_comp_rename_some (ρ0 : MvPolynomial I ℤ →+* Module.End Λ M) (T : Module.End Λ M) (h : ∀ f, Commute (ρ0 f) T) :
    (extendByCommutingOperator ρ0 T h).comp (MvPolynomial.rename some).toRingHom = ρ0 := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun g => ?_)
  · exact RingHom.congr_fun (RingHom.ext_int (((extendByCommutingOperator ρ0 T h).comp (MvPolynomial.rename some).toRingHom).comp
      MvPolynomial.C) (ρ0.comp MvPolynomial.C)) r
  · show Polynomial.eval₂ ρ0 T (MvPolynomial.optionEquivLeft ℤ I (MvPolynomial.rename some (MvPolynomial.X g))) = _
    rw [MvPolynomial.rename_X, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C]

theorem ext_opt (ρ ρ' : MvPolynomial (Option I) ℤ →+* Module.End Λ M)
    (h₁ : ρ.comp (MvPolynomial.rename some).toRingHom = ρ'.comp (MvPolynomial.rename some).toRingHom)
    (h₂ : ρ (MvPolynomial.X none) = ρ' (MvPolynomial.X none)) : ρ = ρ' := by
  refine MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (ρ.comp MvPolynomial.C)
    (ρ'.comp MvPolynomial.C)) r) fun i => ?_
  cases i with
  | none => exact h₂
  | some g =>
    have := RingHom.congr_fun h₁ (MvPolynomial.X g)
    simpa [MvPolynomial.rename_X] using this
end

variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
  (Δ : DegreeFunctions ν A Empty) (θ : SemilinearAutomorphism A) (hG : IsIso θ.τG) (hP : A.HasProperBaseChange Λ)

include hA h1 hl hL Δ hG hP in
theorem clause1 {I : Type} {U : I → ModelCorrespondence A A} (hF : Fam Λ U) (hE : θ.Eqv U) (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M)
    (a : AbstractPiece A.Pt) (b : ℤ) (hs : μ.Reps s a) (hst : a.IsStablePiece U) (ha : θ.Inv a) : ∃! ρ, θ.IsAct U μ s b ρ := by
  obtain ⟨ρ0, hρ0, -⟩ := ((h1 O K hl hL A).2.2.2.2.2.2.2.2.2 I U hF).1 μ s a b hs hst
  obtain ⟨μ₁, o₁, o₂, T, hT⟩ := th_ex hA hl hL Δ θ hG μ s b
  have hc : ∀ f, Commute (ρ0 f) T := fun f => LinearMap.ext fun z =>
    (th_comm hA h1 hl hL Δ θ hG hF hE μ s a b hs hst ha ρ0 hρ0 μ₁ o₁ o₂ T hT f z).symm
  refine ⟨extendByCommutingOperator ρ0 T hc, ⟨by rw [extendByCommutingOperator_comp_rename_some]; exact hρ0, by
    rw [extendByCommutingOperator_X_none]; exact ModificationTwistAction.th_of hA h1 hl hL Δ θ hG hP μ s a b hs ha μ₁ o₁ o₂ T hT⟩, fun ρ hρ => ?_⟩
  refine ext_opt ρ _ ?_ ?_
  · rw [extendByCommutingOperator_comp_rename_some]
    exact (((h1 O K hl hL A).2.2.2.2.2.2.2.2.2 I U hF).1 μ s a b hs hst).unique hρ.1 hρ0
  · rw [extendByCommutingOperator_X_none]
    refine LinearMap.ext fun z => (bijective_pullback_pre hA hl hL Δ o₁ s b).1 ?_
    rw [hT]
    exact th_char h1 hl hL θ hG μ s a b hs ha _ hρ.2 μ₁ o₁ o₂ z

end EichlerShimuraIwahori.ExtendedOperatorAction
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.TwistedModificationPullback
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.TwistedModificationMap₂ EichlerShimuraIwahori.ModificationMapPullback EichlerShimuraIwahori.ModificationTwistCharacterisation
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
  (Δ : DegreeFunctions ν A Empty) (θ : SemilinearAutomorphism A) (hG : IsIso θ.τG)

def twistedModificationMap {μ' μ : ModelModification Λ A} (o : μ'.Over μ) : (twistedModification Λ θ hG μ').Over (twistedModification Λ θ hG μ) where
  r := o.r
  w := by
    show o.r ≫ μ.a ≫ inv θ.τ = μ'.a ≫ inv θ.τ
    rw [← Category.assoc, o.w]
  pbc := o.pbc
  d := o.d
  wd := o.wd

include hA h1 hl hL Δ hG in
theorem pul_comm_of_isTh (μ' μ : ModelModification Λ A) (o : μ'.Over μ) (s : TruncationPiece μ.B.M) (s' : TruncationPiece μ'.B.M) (a a' : AbstractPiece A.Pt) (b : ℤ)
    (hs : μ.Reps s a) (hs' : μ'.Reps s' a') (hto : a.HasPieceMap a') (ha : θ.Inv a) (ha' : θ.Inv a')
    (T : Module.End Λ (HS Λ μ.B s b)) (T' : Module.End Λ (HS Λ μ'.B s' b)) (hT : θ.IsTh μ s b T)
    (hT' : θ.IsTh μ' s' b T') (z : HS Λ μ.B s b) : o.pul s s' b (T z) = T' (o.pul s s' b z) := by
  obtain ⟨μ₁, ⟨o₁⟩, ⟨o₂⟩⟩ := refine hA hl hL Δ μ' (twistedModification Λ θ hG μ')
  obtain ⟨C1, -, hC1⟩ := ModificationMapPullback.exists_comp_over hA hl hL Δ o o₁
  obtain ⟨C2, -, hC2⟩ := ModificationMapPullback.exists_comp_over hA hl hL Δ (twistedModificationMap θ hG o) o₂
  have hsT := (reps_iff θ hG μ s a ha).2 hs
  have hsT' := (reps_iff θ hG μ' s' a' ha').2 hs'
  have hs₁ : μ₁.Reps (s'.pre o₁.r) a' := represents_preimage_of_over h1 hl hL o₁ hs'
  have le0 : s'.TruncationPieceLeOver o.r s := (h1 O K hl hL A).2.2.2.2.2.2.1 μ' μ o s s' a a' hs hs' hto
  have le1 : (s'.pre o₁.r).TruncationPieceLeOver C1.r s := (h1 O K hl hL A).2.2.2.2.2.2.1 μ₁ μ C1 s _ a a' hs hs₁ hto
  have le2 : (s'.pre o₁.r).TruncationPieceLeOver C2.r s :=
    (h1 O K hl hL A).2.2.2.2.2.2.1 μ₁ (twistedModification Λ θ hG μ) C2 s _ a a' hsT hs₁ hto
  have key := hT μ₁ C1 C2.r C2.d C2.wd (over_twistedModification_comp θ hG C2) (s'.pre o₁.r) le1 le2 z
  apply (bijective_pullback_pre hA hl hL Δ o₁ s' b).1
  calc o₁.pul s' (s'.pre o₁.r) b (o.pul s s' b (T z)) = C1.pul s (s'.pre o₁.r) b (T z) :=
        (hC1 s s' _ le0 (repLe h1 hl hL o₁ hs' hs₁) b (T z)).symm
    _ = C2.pul s (s'.pre o₁.r) b z := key
    _ = o₂.pul s' (s'.pre o₁.r) b ((twistedModificationMap θ hG o).pul s s' b z) :=
        hC2 s s' _ le0 (repLe h1 hl hL o₂ hsT' hs₁) b z
    _ = o₂.pul s' (s'.pre o₁.r) b (o.pul s s' b z) := rfl
    _ = o₁.pul s' (s'.pre o₁.r) b (T' (o.pul s s' b z)) :=
        (th_char h1 hl hL θ hG μ' s' a' b hs' ha' T' hT' μ₁ o₁ o₂ _).symm

include hA h1 hl hL Δ hG in
theorem clause2 {I : Type} {U : I → ModelCorrespondence A A} (hF : Fam Λ U) (μ' μ : ModelModification Λ A) (o : μ'.Over μ) (s : TruncationPiece μ.B.M)
    (s' : TruncationPiece μ'.B.M) (a a' : AbstractPiece A.Pt) (b : ℤ) (ρ : MvPolynomial (Option I) ℤ →+* Module.End Λ (HS Λ μ.B s b))
    (ρ' : MvPolynomial (Option I) ℤ →+* Module.End Λ (HS Λ μ'.B s' b)) (hs : μ.Reps s a) (hs' : μ'.Reps s' a')
    (hto : a.HasPieceMap a') (hst : a.IsStablePiece U) (hst' : a'.IsStablePiece U) (ha : θ.Inv a) (ha' : θ.Inv a')
    (hρ : θ.IsAct U μ s b ρ) (hρ' : θ.IsAct U μ' s' b ρ') (f : MvPolynomial (Option I) ℤ) (z : HS Λ μ.B s b) :
    o.pul s s' b (ρ f z) = ρ' f (o.pul s s' b z) := by
  have hg := ((h1 O K hl hL A).2.2.2.2.2.2.2.2.2 I U hF).2.1 μ' μ o s s' a a' b _ _ hs hs' hto hst hst' hρ.1 hρ'.1
  induction f using MvPolynomial.induction_on generalizing z with
  | C r =>
    have e1 : ρ (MvPolynomial.C r) = (r : Module.End Λ _) := eq_intCast (ρ.comp MvPolynomial.C) r
    have e2 : ρ' (MvPolynomial.C r) = (r : Module.End Λ _) := eq_intCast (ρ'.comp MvPolynomial.C) r
    rw [e1, e2, Module.End.intCast_apply, Module.End.intCast_apply, map_zsmul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hp]
    congr 1
    cases i with
    | none => exact pul_comm_of_isTh hA h1 hl hL Δ θ hG μ' μ o s s' a a' b hs hs' hto ha ha' _ _ hρ.2 hρ'.2 z
    | some g =>
      have := hg (MvPolynomial.X g) z
      simpa [MvPolynomial.rename_X] using this

end EichlerShimuraIwahori.TwistedModificationPullback
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.OperatorActionClauses
open NearbyCycles NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.V EichlerShimuraIwahori.TwistedModelPoints EichlerShimuraIwahori.TwistedModificationMap₂ EichlerShimuraIwahori.ModificationMapPullback EichlerShimuraIwahori.ModificationTwistCharacterisation EichlerShimuraIwahori.ExtendedOperatorAction EichlerShimuraIwahori.TwistedModificationPullback
variable {Λ : Type} [CommRing Λ] {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K]
variable (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) {ν : TraitValuation O} {A : IntegralModel₂ O K}
  (Δ : DegreeFunctions ν A Empty) (θ : SemilinearAutomorphism A) (hG : IsIso θ.τG) (hP : A.HasProperBaseChange Λ)

include hA h1 hl hL Δ hG hP in
theorem clause3 {I : Type} {U : I → ModelCorrespondence A A} (hF : _root_.NearbyCycles.Fam Λ U) (hE : θ.Eqv U) (μ : ModelModification Λ A) (s : TruncationPiece μ.B.M)
    (a : AbstractPiece A.Pt) (b : ℤ) (ρ : MvPolynomial (Option I) ℤ →+* _root_.Module.End Λ (_root_.NearbyCycles.HS Λ μ.B s b)) (u : MvPolynomial I ℤ)
    (f : MvPolynomial (Option I) ℤ) (hs : μ.Reps s a) (hst : a.IsStablePiece U) (ha : θ.Inv a) (hρ : θ.IsAct U μ s b ρ)
    (hk : _root_.NearbyCycles.KillsAfterInverting ρ (MvPolynomial.rename some u) f) : θ.KlT Λ U u f a b := by
  intro μ₂ s₂ ρ₂ hs₂ hρ₂
  obtain ⟨μ', ⟨p⟩, ⟨q⟩⟩ := refine hA hl hL Δ μ μ₂
  have hs' : μ'.Reps (s.pre p.r) a := represents_preimage_of_over h1 hl hL p hs
  have e : s₂.pre q.r = s.pre p.r := reps_piece_unique h1 hl hL (represents_preimage_of_over h1 hl hL q hs₂) hs'
  obtain ⟨ρ', hρ'⟩ := (clause1 hA h1 hl hL Δ θ hG hP hF hE μ' (s.pre p.r) a b hs' hst ha).exists
  have eqp := clause2 hA h1 hl hL Δ θ hG hF μ' μ p s (s.pre p.r) a a b ρ ρ' hs hs' (_root_.EichlerShimuraIwahori.ModificationMapPullback.to_refl a) hst hst ha ha hρ hρ'
  have eqq := clause2 hA h1 hl hL Δ θ hG hF μ' μ₂ q s₂ (s.pre p.r) a a b ρ₂ ρ' hs₂ hs' (_root_.EichlerShimuraIwahori.ModificationMapPullback.to_refl a) hst hst ha ha hρ₂ hρ'
  have hk' : _root_.NearbyCycles.KillsAfterInverting ρ' (MvPolynomial.rename some u) f := by
    intro w
    obtain ⟨z, rfl⟩ := (bijective_pullback_pre hA hl hL Δ p s b).2 w
    obtain ⟨m, hm⟩ := hk z
    exact ⟨m, by rw [← eqp, hm, map_zero]⟩
  intro z₂
  obtain ⟨m, hm⟩ := hk' (q.pul s₂ (s.pre p.r) b z₂)
  refine ⟨m, ?_⟩
  have hinj := (bijective_pullback_pre hA hl hL Δ q s₂ b).1
  rw [e] at hinj
  apply hinj
  rw [eqq, hm, map_zero]

include hA h1 hl hL Δ hG hP in
theorem clause4 (s : TruncationPiece A.M) (a : AbstractPiece A.Pt) (b : ℤ) (T : _root_.Module.End Λ (_root_.NearbyCycles.HS Λ (_root_.NearbyCycles.ModelModification.refl Λ A).B s b))
    (hs : (_root_.NearbyCycles.ModelModification.refl Λ A).Reps s a) (ha : θ.Inv a) (hT : θ.IsTh (_root_.NearbyCycles.ModelModification.refl Λ A) s b T) :
    s.pre θ.τ = s ∧ ∀ z, T z = (_root_.NearbyCycles.TruncationPiece.lo s s (_root_.NearbyCycles.psi Λ θ.τ θ.τG θ.w)).act z b := by
  have hsT := (reps_iff θ hG (_root_.NearbyCycles.ModelModification.refl Λ A) s a ha).2 hs
  have hr : θ.τ ≫ (_root_.NearbyCycles.ModelModification.refl Λ A).a = (_root_.NearbyCycles.ModelModification.refl Λ A).a ≫ θ.τ := by
    show θ.τ ≫ 𝟙 _ = 𝟙 _ ≫ θ.τ
    rw [Category.comp_id, Category.id_comp]
  let orr := overTwistedModification Λ θ hG (_root_.NearbyCycles.ModelModification.refl Λ A) (_root_.NearbyCycles.ModelModification.refl Λ A) hP θ.τ θ.τG θ.w hr
  have e : s.pre θ.τ = s := reps_piece_unique h1 hl hL (represents_preimage_of_over h1 hl hL orr hsT) hs
  refine ⟨e, fun z => ?_⟩
  obtain ⟨o, -, hop⟩ := ((hA.mo O K hl hL ν A Empty Δ).2.2.2.1 (_root_.NearbyCycles.ModelModification.refl Λ A)).1
  have := hT (_root_.NearbyCycles.ModelModification.refl Λ A) o θ.τ θ.τG θ.w hr s (repLe h1 hl hL o hs hs) (repLe h1 hl hL orr hsT hs) z
  rw [hop s s b, _root_.NearbyCycles.HeckeOperatorLift.dgo_self hl hL hA (_root_.NearbyCycles.ModelModification.refl Λ A).B s b] at this
  exact this

end EichlerShimuraIwahori.OperatorActionClauses
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori.V
open NearbyCycles

variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem t1_of (hA : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (hv : TraitHasRealValuation l) : _root_.EichlerShimuraIwahori.V.T1 Λ l := by
  intro O K _ _ _ _ _ hl hL A θ I U hF hE
  obtain ⟨ν⟩ := hv O K hl hL
  obtain ⟨Δ⟩ := HeckeOperatorLift.nonempty_dgs_empty ν A
  have hG := TwistedModificationMap₂.isIso_twist_genericFibre θ hA.md hl hL
  have hP := hF.pb
  exact ⟨fun μ s a b hs hst ha => ExtendedOperatorAction.clause1 hA h1 hl hL Δ θ hG hP hF hE μ s a b hs hst ha,
    fun μ' μ o s s' a a' b ρ ρ' hs hs' hto hst hst' ha ha' hρ hρ' f z =>
      TwistedModificationPullback.clause2 hA h1 hl hL Δ θ hG hF μ' μ o s s' a a' b ρ ρ' hs hs' hto hst hst' ha ha' hρ hρ' f z,
    fun μ s a b ρ u f hs hst ha hρ hk => OperatorActionClauses.clause3 hA h1 hl hL Δ θ hG hP hF hE μ s a b ρ u f hs hst ha hρ hk,
    fun s a b T hs ha hT => OperatorActionClauses.clause4 hA h1 hl hL Δ θ hG hP s a b T hs ha hT⟩

end EichlerShimuraIwahori.V

end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace CollarCore
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.DegreeSetsAndUpSets EichlerShimuraIwahori.DegreeRaisingChain NearbyCycles.PieceAnnihilationDescent
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem coreCol [CharZero K] (h1 : StA1 Λ l) (t1 : T1 Λ l) (hmd : ModelProperties Λ l) (hmo : ModEx Λ l) (hum : UniformStrictGrowth l) (hkl : ModificationLimitVanishing Λ l)
    (hog : OperatorDiagonal Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ) (d : S.J → ℕ)
    (f : MvPolynomial (Option S.Gn) ℤ) (b : ℤ)
    (c : ℚ) (hc0 : 0 < c) (hc1 : c < 1) (hcel : θ.KlT Λ S.U S.u f (S.cell₃ d) b) (μ₁ : ModelModification Λ S.X)
    (s₁ s₀ : TruncationPiece μ₁.B.M) (hs₁ : μ₁.Reps s₁ (S.col d c)) (hs₀ : μ₁.Reps s₀ (S.cell₃ d))
    (hcut : ∀ j ∈ (Finset.univ : Finset S.J), μ₁.Cut S.Δ j (d j : ℚ)) (ρ₁) (hρ₁ : θ.IsAct S.U μ₁ s₁ b ρ₁)
    (z₁ : HS Λ μ₁.B s₁ b) : ∃ m : ℕ, ρ₁ (MvPolynomial.rename some S.u ^ m * f) z₁ = 0 := by
  have hF := TwistActionFamily.fam_generatorCorrespondences S Λ l hmd hl hL
  have inv := invariant_of_cb S θ ok
  have A1 := h1 O K hl hL S.X
  have c4 := A1.2.2.2.1
  obtain ⟨oi, hoi, hoid⟩ := ((hmo O K hl hL ν S.X S.J S.Δ).2.2.2.1 μ₁).1
  obtain ⟨ρ₀, hρ₀⟩ := TwistActionFamily.exists_twist_isAct S Λ l t1 hl hL θ ok hF μ₁ s₀ (S.cell₃ d) b hs₀ (stable_cell S d) (inv _ (cb_cell S d))
  have eqv : ∀ g z, dgo Λ μ₁.B s₁ s₀ b (ρ₁ g z) = ρ₀ g (dgo Λ μ₁.B s₁ s₀ b z) := by
    intro g z
    rw [← hoid]
    exact TwistActionFamily.equivT S Λ l t1 hl hL θ ok hF μ₁ μ₁ oi s₁ s₀ _ _ b ρ₁ ρ₀ hs₁ hs₀ (to_cc S d c hc0) (stable_col S d c)
      (stable_cell S d) (inv _ (collarPiece_degreeCompatible S d c)) (inv _ (cb_cell S d)) hρ₁ hρ₀ g z
  obtain ⟨m, hm⟩ := hcel μ₁ s₀ ρ₀ hs₀ hρ₀ (dgo Λ μ₁.B s₁ s₀ b z₁)
  have hx : dgo Λ μ₁.B s₁ s₀ b (ρ₁ (MvPolynomial.rename some S.u ^ m * f) z₁) = 0 := by rw [eqv]; exact hm
  have hF0 : s₀.F = s₁.F := rep_eq Λ l h1 hl hL μ₁ hs₀.1 hs₁.1
  have hsub : ((s₁.Y : Set μ₁.B.M))ᶜ ⊆ (s₀.Y : Set μ₁.B.M)ᶜ :=
    (A1.2.2.1 μ₁ _ _ _ _ hs₁.2.1 hs₀.2.1).1.mpr (upp_zero_subset_deg_ne S d)
  have hY : s₀.Y ≤ s₁.Y := by
    intro x hx
    by_contra hn
    exact hsub hn hx
  have hsp : μ₁.B.spᶜ ⊆ s₀.Y := by
    intro x hx
    by_contra hn
    exact hx (hs₀.2.1.2.1 hn)
  have ht0 : s₀.t = spP μ₁.B :=
    CollarPieceInclusions.pair_eq_closed s₀.t _ _ (rep_eq Λ l h1 hl hL μ₁ hs₀.2.2.1 (c4 μ₁).2) (rep_eq Λ l h1 hl hL μ₁ hs₀.2.2.2 (c4 μ₁).1)
  have hpts : ∀ y : μ₁.B.Pt, y.red.pt ∈ s₁.Y → (∀ j ∈ (Finset.univ : Finset S.J),
      S.Δ.deg j (y.map μ₁.a μ₁.ov) ≤ (((d j : ℚ)) : ℝ)) ∧ (y.red.pt ∈ s₀.Y ↔
      ∀ j ∈ (Finset.univ : Finset S.J), S.Δ.deg j (y.map μ₁.a μ₁.ov) = (((d j : ℚ)) : ℝ)) := by
    intro y hy
    have e1 := hs₁.2.1.2.2 y
    have e0 := hs₀.2.1.2.2 y
    refine ⟨fun j _ => ?_, fun h0 j _ => ?_, fun hall => ?_⟩
    · by_contra hn
      push_neg at hn
      refine (e1.mpr ⟨j, ?_⟩) hy
      show (d j : ℝ) + ((0 : ℚ) : ℝ) < _
      simpa using hn
    · by_contra hn
      exact (e0.mpr ⟨j, by simpa using hn⟩) h0
    · by_contra h0
      obtain ⟨j, hj⟩ := e0.mp h0
      exact hj (by simpa using hall j (Finset.mem_univ j))
  have hT : μ₁.Rep s₁.t.T {y | ∀ j ∈ (Finset.univ : Finset S.J), (((d j : ℚ)) : ℝ) - c < S.Δ.deg j y} := by
    convert hs₁.2.2.1 using 1
    ext y; simp [ExtremeCellSystem.col, ExtremeCellSystem.low]
  have hT'0 : s₁.t.T' = ∅ := rep_eq Λ l h1 hl hL μ₁ hs₁.2.2.2 (c4 μ₁).1
  obtain ⟨c₀, hc₀, hK⟩ := (hkl O K hl hL ν S.X S.J S.Δ Finset.univ (fun j => (d j : ℚ)) μ₁ s₁ s₀ hcut hsp hF0
    hY ht0 hpts b).2 c hc0 hT'0 hT _ hx
  have hc₀' : (0 : ℚ) < min c₀ (c / 2) := lt_min hc₀ (by linarith)
  have hcc : min c₀ (c / 2) < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨μ₂, o, -, hμ₂⟩ := A1.1 ν S.J S.Δ μ₁ {S.low d (min c₀ (c / 2))} (by
    intro S' hS'
    rw [Finset.mem_singleton] at hS'
    subst hS'
    exact isCuttable_low S d _)
  obtain ⟨T, hT2⟩ := hμ₂ _ (Finset.mem_singleton_self _)
  have hT2' : μ₂.Rep T {y | ∀ j ∈ (Finset.univ : Finset S.J), (((d j : ℚ)) : ℝ) - min c₀ (c / 2) < S.Δ.deg j y} := by
    convert hT2 using 1; ext y; simp [ExtremeCellSystem.low]
  have hx2 := hK μ₂ o (min c₀ (c / 2)) T hT2' hc₀' (min_le_left _ _)
  have hs₂ : μ₂.Reps (s₁.pre o.r) (S.col d c) := A1.2.2.2.2.2.1 μ₂ μ₁ o s₁ _ hs₁
  have hs₂' : μ₂.Reps ((s₁.pre o.r).wt (ClosedPair.cl T hT2'.1)) (S.col d (min c₀ (c / 2))) :=
    ⟨hs₂.1, hs₂.2.1, hT2, (c4 μ₂).1⟩
  obtain ⟨oi2, hoi2, -⟩ := ((hmo O K hl hL ν S.X S.J S.Δ).2.2.2.1 μ₂).1
  have le22' : ((s₁.pre o.r).wt (ClosedPair.cl T hT2'.1)).TruncationPieceLeOver (𝟙 _) (s₁.pre o.r) := by
    have := A1.2.2.2.2.2.2.1 μ₂ μ₂ oi2 _ _ _ _ hs₂ hs₂' (to_c2 S d c _ hcc)
    rwa [hoi2] at this
  have le22 : (s₁.pre o.r).TruncationPieceLeOver (𝟙 _) (s₁.pre o.r) := by
    have := A1.2.2.2.2.2.2.1 μ₂ μ₂ oi2 _ _ _ _ hs₂ hs₂ (to_refl _)
    rwa [hoi2] at this
  have le21 : (s₁.pre o.r).TruncationPieceLeOver o.r s₁ := A1.2.2.2.2.2.2.1 μ₂ μ₁ o _ _ _ _ hs₁ hs₂ (to_refl _)
  obtain ⟨ρ₂, hρ₂⟩ := TwistActionFamily.exists_twist_isAct S Λ l t1 hl hL θ ok hF μ₂ (s₁.pre o.r) (S.col d c) b hs₂ (stable_col S d c)
    (inv _ (collarPiece_degreeCompatible S d c))
  obtain ⟨R, hadm⟩ := DegreeRaisingChain.adm_wd S Λ l hum hmo hl hL d c _ hc₀' hcc hc1
  obtain ⟨G, hGrel, hGop⟩ := (A1.2.2.2.2.2.2.2.2.2 S.Gn S.U hF).2.2.2 μ₂ (DegreeRaisingChain.wordAll S R)
  have hGadm : G.Adm ((s₁.pre o.r).wt (ClosedPair.cl T hT2'.1)) (s₁.pre o.r) :=
    A1.2.2.2.2.2.2.2.2.1 S.X μ₂ μ₂ G _ _ _ _ hs₂' hs₂ _ hGrel hadm
  have pb : μ₂.B.HasProperBaseChange Λ := ((hmd O K hl hL).2.2.1 S.X μ₂).1 ((hmd O K hl hL).2.1 S.X S.qp)
  have hfac := ((hog O K hl hL).2.1 μ₂.B μ₂.B G pb _ _ _ _ le22' hGadm le22).2 b
  have hGρ0 := (hGop _ (S.col d c) b _ hs₂ (stable_col S d c) hρ₂.1).2
  have hGρ : G.op Λ (s₁.pre o.r) (s₁.pre o.r) b = ρ₂ (MvPolynomial.rename some S.u ^ R) := by
    rw [hGρ0, DegreeRaisingChain.prod_wd]; simp
  have hv : ρ₂ (MvPolynomial.rename some S.u ^ R)
      (o.pul s₁ (s₁.pre o.r) b (ρ₁ (MvPolynomial.rename some S.u ^ m * f) z₁)) = 0 := by
    rw [← hGρ, hfac]
    simp only [LinearMap.coe_comp, Function.comp_apply]
    have hp := LinearMap.congr_fun (pullback_dgo Λ l hmo hl hL S.Δ μ₂ μ₁ o s₁ _ _ le21 le22' b) (ρ₁ (MvPolynomial.rename some S.u ^ m * f) z₁)
    simp only [LinearMap.coe_comp, Function.comp_apply] at hp
    rw [← hp, hx2, map_zero, map_zero]
  refine ⟨R + m, TwistActionFamily.action_eq_zero_of_pullback_eq_zero S Λ l h1 t1 hmo hl hL θ ok hF μ₂ μ₁ o s₁ (S.col d c) b ρ₁ ρ₂ hs₁
    (stable_col S d c) (inv _ (collarPiece_degreeCompatible S d c)) hρ₁ hρ₂ _ z₁ ?_⟩
  rw [pow_add, mul_assoc, map_mul]
  change ρ₂ (MvPolynomial.rename some S.u ^ R)
    (ρ₂ (MvPolynomial.rename some S.u ^ m * f) (o.pul s₁ (s₁.pre o.r) b z₁)) = 0
  rw [← TwistActionFamily.equivT S Λ l t1 hl hL θ ok hF μ₂ μ₁ o s₁ (s₁.pre o.r) _ _ b ρ₁ ρ₂ hs₁ hs₂ (to_refl _) (stable_col S d c)
    (stable_col S d c) (inv _ (collarPiece_degreeCompatible S d c)) (inv _ (collarPiece_degreeCompatible S d c)) hρ₁ hρ₂ (MvPolynomial.rename some S.u ^ m * f) z₁]
  exact hv

end CollarCore
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace EichlerShimuraIwahori
namespace CollarAnnihilation
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.DegreeSetsAndUpSets
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {ν : TraitValuation O} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem kills_on_collar_of_cell [CharZero K] (h1 : StA1 Λ l) (t1 : T1 Λ l) (hmd : ModelProperties Λ l) (hmo : ModEx Λ l) (hum : UniformStrictGrowth l) (hkl : ModificationLimitVanishing Λ l)
    (hog : OperatorDiagonal Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (θ : SemilinearAutomorphism S.X) (ok : S.Ok θ) (d : S.J → ℕ)
    (f : MvPolynomial (Option S.Gn) ℤ) (b : ℤ)
    (c : ℚ) (hc0 : 0 < c) (hc1 : c < 1) (hcel : θ.KlT Λ S.U S.u f (S.cell₃ d) b) :
    θ.KlT Λ S.U S.u f (S.col d c) b := by
  classical
  intro μ s ρ hs hρ z
  have hF := TwistActionFamily.fam_generatorCorrespondences S Λ l hmd hl hL
  have inv := invariant_of_cb S θ ok
  have A1 := h1 O K hl hL S.X
  have M := hmo O K hl hL ν S.X S.J S.Δ
  obtain ⟨μa, oa, hcuta, -⟩ := M.1 μ (Finset.univ.image fun j => (j, (d j : ℚ))) (by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    exact Nat.cast_nonneg _)
  obtain ⟨μ₁, o1, -, hrep⟩ := A1.1 ν S.J S.Δ μa {S.upp d 0, {y | ∃ j, S.Δ.deg j y ≠ d j}} (by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with h | h <;> subst h
    · exact isCuttable_upp S d 0
    · convert CuttableCellRepresentatives.isCuttable_ne S.Δ (fun j => (d j : ℚ)) using 1
      ext y; simp)
  obtain ⟨o, -, -⟩ := (M.2.1 μa μ oa).2.2.2.2.1 μ₁ o1
  have hcut : ∀ j ∈ (Finset.univ : Finset S.J), μ₁.Cut S.Δ j (d j : ℚ) := fun j _ =>
    (M.2.1 μ₁ μa o1).2.2.1 j _ (hcuta (j, (d j : ℚ)) (by simp))
  obtain ⟨s₀, hs₀⟩ := A1.2.1 μ₁ (S.cell₃ d) (hrep _ (by simp [ExtremeCellSystem.cell₃])) (hrep _ (by simp [ExtremeCellSystem.cell₃]))
    ⟨_, (A1.2.2.2.1 μ₁).2⟩ ⟨_, (A1.2.2.2.1 μ₁).1⟩
  have hs₁ : μ₁.Reps (s.pre o.r) (S.col d c) := A1.2.2.2.2.2.1 μ₁ μ o s _ hs
  obtain ⟨ρ₁, hρ₁⟩ := TwistActionFamily.exists_twist_isAct S Λ l t1 hl hL θ ok hF μ₁ (s.pre o.r) (S.col d c) b hs₁ (stable_col S d c)
    (inv _ (collarPiece_degreeCompatible S d c))
  obtain ⟨m, hm⟩ := CollarCore.coreCol S Λ l h1 t1 hmd hmo hum hkl hog hl hL θ ok d f b c hc0 hc1 hcel μ₁ (s.pre o.r) s₀ hs₁ hs₀
    hcut ρ₁ hρ₁ (o.pul s (s.pre o.r) b z)
  exact ⟨m, TwistActionFamily.action_eq_zero_of_pullback_eq_zero S Λ l h1 t1 hmo hl hL θ ok hF μ₁ μ o s (S.col d c) b ρ ρ₁ hs (stable_col S d c)
    (inv _ (collarPiece_degreeCompatible S d c)) hρ hρ₁ _ z hm⟩

end CollarAnnihilation
end EichlerShimuraIwahori
end
end
section
noncomputable section
namespace EichlerShimuraIwahori.V
open NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem t4_of (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (h2 : AnnihilationTransfer Λ l) (t1 : T1 Λ l) (t2 : T2 Λ l) (t3 : T3 Λ l) :
    T4 Λ l := by
  intro O K _ _ _ _ _ hl hL ν n B S hs θ ok d f b hcel
  exact PieceThickening.thick S Λ l h1 t2 t3 h.md hl hL hs θ ok d f b
    (CollarAnnihilation.kills_on_collar_of_cell S Λ l h1 t1 h.md h.mo h.um h.kl h.og hl hL θ ok d f b (1 / 2) (by norm_num) (by norm_num) hcel)

end EichlerShimuraIwahori.V

end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.InertiaOnCells
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing EichlerShimuraIwahori.V EichlerShimuraIwahori.ClosedPointImage EichlerShimuraIwahori.CellPieceInvariance EichlerShimuraIwahori.IdentityTwistRelation EichlerShimuraIwahori.CellRelationImage
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] [CharZero K]
  {ν : TraitValuation O} {l : ℕ} {n B : ℕ} (S : ExtremeCellSystem (K := K) ν n B)

theorem X_none_sub_one_kills_cell (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (ht : T1 Λ l) (hτ : PullbackRealisedByPointCounts Λ l) (hg : RealizesWeightedCorrespondence Λ l)
    (hn : RealizesLinearCombination Λ l) (hz : RealisationZeroWeights Λ l) (hl : IsUnit (l : O)) (hL : LiftP O K) (θ : SemilinearAutomorphism S.X) (p r : ℕ) (ok : S.Ok θ)
    (fr : θ.Fr p r) (d : S.J → ℕ) (hd : d ∈ S.Cl) (hfix : ∀ x : S.X.SpecialFibrePoints₂, x.pt ∈ S.Y d → θ.IsImagePoint x x) (b : ℤ) :
    θ.KlT Λ S.U S.u (MvPolynomial.X none - 1) (S.cell₃ d) b := by
  obtain ⟨s, hs, hlim, hY⟩ := exists_piece_reps_cell S h h1 hl hL d hd
  have fam : Fam Λ S.U := ⟨(h.md O K hl hL).2.1 _ S.qp, S.comm⟩
  have T1c := ht O K hl hL S.X θ S.Gn S.U fam ok.2
  obtain ⟨ρ₀, hρ₀, -⟩ := T1c.1 (ModelModification.refl Λ S.X) s (S.cell₃ d) b hs (cell_stable S d) (cell_invariant_of_ok S θ ok d)
  obtain ⟨hpre, hT⟩ := T1c.2.2.2 s (S.cell₃ d) b _ hs (cell_invariant_of_ok S θ ok d) hρ₀.2
  refine T1c.2.2.1 (ModelModification.refl Λ S.X) s (S.cell₃ d) b ρ₀ _ _ hs (cell_stable S d) (cell_invariant_of_ok S θ ok d) hρ₀ fun z => ⟨0, ?_⟩
  have pb : S.X.HasProperBaseChange Λ := fam.pb
  have Rθ := hτ O K hl hL S.X θ p r s (twistClosedPointImage θ) fr hlim hpre (twistClosedPointImage_qr θ)
  have Rid := rl_id_single h hg hl hL S.X pb s hlim
  have RD := hn O K hl hL S.X S.X s s _ _ _ _ 1 (-1) pb Rθ Rid
  have hz0 := hz O K hl hL S.X S.X s s _ _ RD (fun x hx x' hx' => by
    have e : twistClosedPointImage θ x = x := qr_uniq θ (twistClosedPointImage_qr θ x) (hfix x (hY _ hx.1))
    simp [e]) b
  have key : ∀ w : HS Λ S.X s b, (TruncationPiece.lo s s (psi Λ θ.τ θ.τG θ.w)).act w b + -w = 0 := fun w => by
    have hzz := congrArg (fun f => f w) hz0
    simp only [LinearMap.add_apply, one_smul, neg_smul, LinearMap.zero_apply,
      LinearMap.neg_apply, LinearMap.id_apply] at hzz
    exact hzz
  rw [pow_zero, one_mul, map_sub, map_one]
  change ρ₀ (MvPolynomial.X none) z - z = 0
  exact ((congrArg (· - z) (hT z)).trans (sub_eq_add_neg _ _)).trans (key z)

end EichlerShimuraIwahori.InertiaOnCells
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.V
open NearbyCycles

theorem congruenceRelationOnCell_of {Λ : Type} [CommRing Λ] {l : ℕ} (h : NearbyCycleOperatorFacts Λ l) (h1 : StA1 Λ l) (ht : T1 Λ l) (hτ : PullbackRealisedByPointCounts Λ l)
    (hg : RealizesWeightedCorrespondence Λ l) (hc : RealisationComposition Λ l) (hn : RealizesLinearCombination Λ l) (hz : RealisationZeroWeights Λ l) : CongruenceRelationOnCell Λ l := by
  intro O K _ _ _ _ _ hl hL ν n B S hs θ p r ok fr d hd
  exact ⟨fun g₁ g₂ c hcr b => EichlerShimuraIwahori.CellRelationImage.rel_cell S h h1 ht hτ hg hc hn hz hl hL θ p r ok fr d hd g₁ g₂ c hcr b,
    fun hfix b => EichlerShimuraIwahori.InertiaOnCells.X_none_sub_one_kills_cell S h h1 ht hτ hg hn hz hl hL θ p r ok fr d hd hfix b⟩

end EichlerShimuraIwahori.V

end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k]
include k
theorem nearbyCycleOperatorFacts_holds : NearbyCycleOperatorFacts Λ l :=
  ⟨pcApi Λ, mdApi Λ l, gcExM Λ l, opDefM Λ l, opCompM Λ l, opLinM Λ l, opZeroM Λ l, operatorDiagonal_holds Λ l, opGenM Λ l,
    modExM Λ l (k := k), uniformStrictGrowth_holds l, middleDegreeVanishing_holds Λ l (k := k), modificationLimitVanishing_holds Λ l (k := k), limit_piece_operator_reduced_count Λ l k, lift_operator_of_zero_on_divisor Λ l k⟩
theorem operator_action_property_holds : StA1 Λ l := stA1 Λ (nearbyCycleOperatorFacts_holds Λ l k)
theorem stalkSecond_holds : AnnihilationTransfer Λ l := by apply annihilation_transfer; exacts [nearbyCycleOperatorFacts_holds Λ l k, operator_action_property_holds Λ l k]
theorem realisation_stalk_holds : PushforwardFibreFunctions Λ l := rlStk Λ l (pcApi Λ) (mdApi Λ l) (rlShf (Λ := Λ) (l := l) (pcApi Λ) (mdApi Λ l))
theorem limitPieceFrameCartesian_holds : LimitPieceFrameCartesian Λ l := limitPieceFrameCartesian_of_modelProperties (Λ := Λ) (l := l) (pcApi Λ) (mdApi Λ l)
theorem realizesWeightedCorrespondence_holds : RealizesWeightedCorrespondence Λ l := rlGcr_of_fibreFrameComparison (Λ := Λ) (l := l)
  (fibreFrameComparison_of_W Λ l (FibreTransportAtPoint.sheafCutArrowComparison_of Λ l (SheafWeightComparison.cmpWc Λ l) (CutFibreSurjection.cmpWd Λ l) (FibreTransportAtPoint.trNat Λ) (FibreTransportAtPoint.trEx Λ)) (FibreTransportAtPoint.trNat Λ))
  (weights_eq_lift_counts Λ l k) (gcExM Λ l) (realisation_stalk_holds Λ l k) (opDefM Λ l) (mdApi Λ l) (pcApi Λ)
theorem realisation_comp_holds : RealisationComposition Λ l :=
  rlComp_of_compWt (Λ := Λ) (l := l) (k := k) (pcApi Λ) (mdApi Λ l) (CompositeWeightCoherence.compWt_of_modelProperties (Λ := Λ) (l := l) (pcApi Λ) (mdApi Λ l))
theorem realisation_linear_holds : RealizesLinearCombination Λ l := rlLin Λ l (mdApi Λ l) (pcApi Λ)
theorem realisation_zero_holds : RealisationZeroWeights Λ l :=
  realisationZeroWeights_main (Λ := Λ) (l := l) (pcApi Λ) (mdApi Λ l) (realisation_stalk_holds Λ l k) (pointwiseVanishingCriterion_of Λ l (pcApi Λ) (limitPieceFrameCartesian_holds Λ l k) (realisation_stalk_holds Λ l k))
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace WeightCondition
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing ResidueFrobeniusLeg CorrespondenceClosedImmersion FrobeniusCorrespondenceArrows FrobeniusCorrespondenceOperator FrobeniusLegTarget FrameHypotheses FrameCompatibilityAtPoint
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} {s : TruncationPiece A.M} {θ : V.SemilinearAutomorphism A} {p : ℕ} (r : ℕ) (hF : θ.Fr p r)
theorem isWt (H : FrHyp Λ A s θ) (hB : Bdd (nearbyCyclesPiece s Λ)) (hT : IsSmoothLocusPiece A s) (β : A.SpecialFibrePoints₂ → A.SpecialFibrePoints₂) (hβ : ∀ x, θ.IsImagePoint x (β x)) :
    (kappa s r θ hF H.hpre hB).IsWt (fun x => Finsupp.single (β x) 1) := by
  refine ⟨fun x hx x' hx' hno => ?_, fun x hx G' g' p' J' P' φ' ψ χ hBC τ' hτ' w => ?_⟩
  · classical
    rw [Finsupp.single_apply]
    split_ifs with h
    · exfalso
      apply hno
      obtain ⟨a, ha⟩ := lift_C x (Or.inl hx.2.1)
      refine ⟨a, ha, ?_⟩
      rw [← h]
      show a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ = (β x).1
      rw [tgt_leg r θ hF x a ha]
      exact (hβ x).symm
    · rfl
  · obtain ⟨a, ha⟩ := lift_C (s := s) x (Or.inl hx.2.1)
    have hL : (kappa s r θ hF H.hpre hB).c₁ (a (closedPoint _)) ∈ s.L := by
      show frobeniusTwistLeg r hF.1 hF.2.1 θ (a (closedPoint _)) ∈ s.L
      rw [frobeniusTwistLeg_apply]
      have : iota A s (a (closedPoint _)) = x.pt := by
        show (a ≫ iota A s) (closedPoint _) = _
        rw [ha]; rfl
      rw [this]; exact tau_L H.hpre _ hx
    have hw : a ≫ (kappa s r θ hF H.hpre hB).c₂ = 𝟙 _ ≫ x.1 := by rw [Category.id_comp]; exact ha
    let a₀ : (kappa s r θ hF H.hpre hB).LiftableFibrePoints x g' p' :=
      ⟨a, ha, hL, hBC.sq.lift a (𝟙 _) hw, hBC.sq.lift_snd _ _ _, hBC.sq.lift_fst _ _ _⟩
    have huniq : ∀ b : (kappa s r θ hF H.hpre hB).LiftableFibrePoints x g' p', b = a₀ := fun b => by
      obtain ⟨hb, -⟩ := b.2
      exact Subtype.ext ((cancel_mono (iota A s)).1 (hb.trans ha.symm))
    have : Unique ((kappa s r θ hF H.hpre hB).LiftableFibrePoints x g' p') := ⟨⟨a₀⟩, huniq⟩
    rw [finsum_unique]
    have hd : (default : (kappa s r θ hF H.hpre hB).LiftableFibrePoints x g' p') = a₀ := huniq _
    rw [hd]
    have htg : a₀.tg = β x := Subtype.ext (by
      show a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ = (β x).1
      rw [tgt_leg r θ hF x a ha]; exact (hβ x).symm)
    rw [htg, Finsupp.single_eq_same, Int.cast_one, one_smul]
    have hτ : τ' = ((kappa s r θ hF H.hpre hB).frB ψ a₀).comp φ' (𝟙 _) 0 a₀.up_spec.1 := by
      apply (hBC.c₂.bij (𝟙 _) x.1 (Category.id_comp _) 0 0 (by simp) (done Λ _)).1
      simp only
      rw [hτ', DerivedArrowOver.comp_assoc ((kappa s r θ hF H.hpre hB).frB ψ a₀) φ' χ (ef := 𝟙 _)
          (fg := g' ≫ (kappa s r θ hF H.hpre hB).c₂) (efg := x.1) (a := 0) (b := 0) (c := 0) a₀.up_spec.1
          hBC.sq.w.symm (Category.id_comp _) (by omega) (by omega) (by omega), hBC.w,
        ← DerivedArrowOver.comp_assoc ((kappa s r θ hF H.hpre hB).frB ψ a₀) ψ (kappa s r θ hF H.hpre hB).φ (ef := a)
          (fg := g' ≫ (kappa s r θ hF H.hpre hB).c₂) (efg := x.1) (a := 0) (b := 0) (c := 0) a₀.up_spec.2 rfl ha
          (by omega) (by omega) (by omega),
        frB_comp_eq_frC (kappa s r θ hF H.hpre hB) ψ hBC.c₁ a₀]
      exact (key_pt r hF H hB hT x hx a ha).symm
    rw [hτ]
    exact (DerivedArrowOver.act_act _ _ w a₀.up_spec.1 (by omega) (by omega) (by omega)).symm
end WeightCondition
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing FrobeniusCorrespondenceArrows FrobeniusCorrespondenceOperator FrameHypotheses WeightCondition
theorem V.pullbackRealisedByPointCounts_of (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) :
    V.PullbackRealisedByPointCounts Λ l := by
  intro O K _ _ _ _ _ hl hL A θ p r s β hF hT hpre hβ
  obtain ⟨h1, -, -, h4, h5⟩ := hM O K hl hL
  have hK : Bdd (A.Ψ Λ) := ⟨0, (h1 A).2.2.1⟩
  have hpush : (A.φΨ Λ).IsPush := (h1 A).2.2.2.1
  have hpsi := (h4 A A θ.τ θ.τG θ.w).1
  obtain ⟨-, -, -, Y₀, hsm, hY₀⟩ := id hT
  have : Smooth (Y₀.ι ≫ A.f) := hsm
  have hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree :=
    h5 A Y₀.ι (A.eta Λ) (LiftedPointFrames.eta_spec hpush)
  let H : FrHyp Λ A s θ := ⟨hP, hK, hpush, hpsi, Y₀, hsm, hη, hY₀, hpre⟩
  have hB : Bdd (nearbyCyclesPiece s Λ) := ⟨0, (hP.bdd s 0 (h1 A).2.2.1).1⟩
  refine ⟨hT, hT, kappa s r θ hF hpre hB, fun b y => isOp s r θ hF hpre hB hP hT hK b y, isWt r hF H hB hT β hβ⟩
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
namespace EichlerShimuraIwahori.V
variable (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k]
include k
theorem coreT_of_pullbackRealisedByPointCounts (hτ : PullbackRealisedByPointCounts Λ l) : CoreT Λ l := by
  have h := NearbyCycles.nearbyCycleOperatorFacts_holds Λ l k
  have h1 := NearbyCycles.operator_action_property_holds Λ l k
  have h2 := NearbyCycles.stalkSecond_holds Λ l k
  have t1 := t1_of (Λ := Λ) (l := l) h h1 (NearbyCycles.vluEx l)
  have t2 := t2_of (Λ := Λ) (l := l) h h1 h2 t1
  have t3 := t3_of (Λ := Λ) (l := l) h h1 h2
  exact coreT_of Λ l t2 (t4_of (Λ := Λ) (l := l) h h1 h2 t1 t2 t3) (t5_of (Λ := Λ) (l := l) h h1 h2 t1 t2)
    (congruenceRelationOnCell_of h h1 t1 hτ (NearbyCycles.realizesWeightedCorrespondence_holds Λ l k) (NearbyCycles.realisation_comp_holds Λ l k) (NearbyCycles.realisation_linear_holds Λ l k) (NearbyCycles.realisation_zero_holds Λ l k))
    (tGen_of (Λ := Λ) (l := l) (pSp_of (Λ := Λ) (l := l) h.md h.og) t1 h.pc h.md h.od h.og h.gc h1) h.md
end EichlerShimuraIwahori.V
end
section
open EtaleCohomologyTheory
namespace EichlerShimuraIwahori.V
theorem coreT_holds (Λ : Type) [CommRing Λ] (l k : ℕ) [EtaleCohomologyTheory.Coef Λ l k] : CoreT Λ l :=
  coreT_of_pullbackRealisedByPointCounts Λ l k (pullbackRealisedByPointCounts_of Λ l k (NearbyCycles.nearbyCycleOperatorFacts_holds Λ l k).pc (NearbyCycles.nearbyCycleOperatorFacts_holds Λ l k).md)
end EichlerShimuraIwahori.V
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.GaloisIntertwiningGenerators
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EtaleCohomologyTheory NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.PullbackTraceAsOperator EichlerShimuraIwahori.IwahoriGaloisCompatibility EichlerShimuraIwahori.HeckeCoefficientCount EichlerShimuraIwahori.FixedVectorSurjectivity EichlerShimuraIwahori.HeckeEquivariantComparison EichlerShimuraIwahori.GenericFrobeniusInertia EichlerShimuraIwahori.EllAdicOperatorRingHom
  EichlerShimuraIwahori.IntertwiningBaseChange EichlerShimuraIwahori.ListProductReindex
section gen
variable {l : ℕ} [Fact l.Prime] {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℚ_[l] V₁] [AddCommGroup V₂] [Module ℚ_[l] V₂]
  {Φ : V₁ →ₗ[ℚ_[l]] V₂} {Gn : Type} [Fintype Gn] {N : ℕ} (r : MvPolynomial (Option Gn) ℤ →+* Module.End ℚ_[l] V₁)
  (e : Gn ≃ Fin (N + 1) × Bool) (U : ℕ → Bool → Module.End ℚ_[l] V₂) (g : Module.End ℚ_[l] V₂)
theorem gen_u (hU : ∀ (j : Fin (N + 1)) b, Intertwines₂ Φ (r (MvPolynomial.X (some (e.symm (j, b))))) (U j b)) :
    Intertwines₂ Φ (r (MvPolynomial.rename some (∏ g : Gn, MvPolynomial.X g))) (ProdUOperators N U) := by
  have e1 : MvPolynomial.rename some (∏ g : Gn, (MvPolynomial.X g : MvPolynomial Gn ℤ)) = ((List.range (N + 1)).map (ext1 fun j =>
      (MvPolynomial.X (some (e.symm (j, false))) : MvPolynomial (Option Gn) ℤ) *
        MvPolynomial.X (some (e.symm (j, true))))).prod := by
    rw [map_prod]
    simp only [MvPolynomial.rename_X]
    exact prod_equiv_list e (fun g => (MvPolynomial.X (some g) : MvPolynomial (Option Gn) ℤ))
  rw [e1, map_list_prod, List.map_map]
  unfold ProdUOperators
  refine Intertwines₂.list _ _ _ fun j hj => ?_
  have hj' := List.mem_range.1 hj
  simp only [Function.comp_apply, ext1, dif_pos hj', map_mul]
  exact (hU ⟨j, hj'⟩ false).mul (hU ⟨j, hj'⟩ true)
theorem gen_eichlerShimuraOperator_pow (hU : ∀ (j : Fin (N + 1)) b, Intertwines₂ Φ (r (MvPolynomial.X (some (e.symm (j, b))))) (U j b))
    (hg : Intertwines₂ Φ (r (MvPolynomial.X none)) g) (q B : ℕ) :
    Intertwines₂ Φ (r ((∏ i : Fin N, (MvPolynomial.X (some (e.symm (i.succ, false))) * MvPolynomial.X none -
      MvPolynomial.C ((q : ℤ) ^ (N - 1 - (i : ℕ))) * MvPolynomial.X (some (e.symm (i.castSucc, true))))) ^ B))
      (eichlerShimuraOperator N q U g ^ B) := by
  rw [map_pow]
  refine Intertwines₂.pow ?_ _
  rw [prod_fin_list, map_list_prod, List.map_map]
  unfold eichlerShimuraOperator
  refine Intertwines₂.list _ _ _ fun j hj => ?_
  have hj' := List.mem_range.1 hj
  simp only [Function.comp_apply, ext1, dif_pos hj', map_sub, map_mul]
  refine Intertwines₂.sub ((hU (Fin.succ ⟨j, hj'⟩) false).mul hg) fun y => ?_
  rw [eq_intCast MvPolynomial.C, map_intCast, Module.End.mul_apply, Module.End.intCast_apply, map_zsmul,
    hU (Fin.castSucc ⟨j, hj'⟩) true y, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℚ_[l]]
  push_cast
  rfl
theorem intertwines_sub_one_pow (hg : Intertwines₂ Φ (r (MvPolynomial.X none)) g) (B : ℕ) :
    Intertwines₂ Φ (r ((MvPolynomial.X none - 1) ^ B)) ((g - 1) ^ B) := by
  rw [map_pow, map_sub, map_one]
  exact (hg.sub Intertwines₂.one).pow _
omit [Fintype Gn] in
theorem killsOrdinaryPart_of_monic_aeval (W : Submodule ℚ_[l] V₂) (hs : ∀ x ∈ W, ∃ y, Φ y = x) {a b : Module.End ℚ_[l] V₁} {u F : Module.End ℚ_[l] V₂}
    (hu : Intertwines₂ Φ a u) (hf : Intertwines₂ Φ b F) (hk : ∃ Q : ℚ_[l][X], Q.Monic ∧ (∀ j < Q.natDegree, ‖Q.coeff j‖ < 1) ∧
      ∀ y, b (aeval a Q y) = 0) : KillsOrdinaryPart W u F := by
  obtain ⟨Q, hQm, hQs, hQ⟩ := hk
  refine ⟨Q, hQm, hQs, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hs x hx
  rw [← hu.aeval Q y, ← hf, hQ y, map_zero]
end gen
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

section
variable (M : IwahoriLevelModel T E₀ K ψ v c) (hGX : Function.Injective (Pt.gen : M.S.X.Pt → _))
  (hGC : ∀ g, Function.Injective (Pt.gen : (M.S.U g).C.Pt → _)) [∀ g, UniversallyClosed (M.S.U g).C.f]
  [UniversallyClosed M.S.X.f] (L₀ : SmallLevel₂ T) (i : ℕ) (θ : SemilinearAutomorphism M.S.X) (f : MvPolynomial (Option M.S.Gn) ℤ)
  (hρ : ∀ n : ℕ, KillsGenericFibreCohomology (ZMod (l ^ (n + 1))) M.S θ f i)

abbrev Upk (j : ℕ) (b : Bool) : Module.End ℚ_[l] (TowerCohomology₂ T (EtaleCohomologyTheory.W l) i) :=
  hk K (RR (EtaleCohomologyTheory.weilCoh l) L₀) (IwahoriHeckeFunction K ψ c j b)

include hGX hGC in
theorem intertwines_rhoW_hk (g : M.S.Gn) : Intertwines₂ (Phi M i) (rationalCohomologyOperatorHom M.S θ i f hρ (MvPolynomial.X (some g)))
    (hk K (RR (EtaleCohomologyTheory.weilCoh l) L₀) (generatorHeckeFunction M g)) := fun y =>
  (congrArg (Phi M i) (rationalCohomologyOperatorHom_X_some M.S θ i f hρ g y)).trans (Phi_hecke M g hGX (hGC g) L₀ i y).symm

include hGX hGC in
theorem intertwines_rhoW_Upk (j : Fin (N + 1)) (b : Bool) :
    Intertwines₂ (Phi M i) (rationalCohomologyOperatorHom M.S θ i f hρ (MvPolynomial.X (some (M.eG.symm (j, b)))))
      (Upk (l := l) (K := K) (ψ := ψ) (c := c) L₀ i j b) := by
  have e : generatorHeckeFunction M (M.eG.symm (j, b)) = IwahoriHeckeFunction K ψ c j b := by
    simp only [generatorHeckeFunction, Equiv.apply_symm_apply]
  exact (congrArg (fun φ => Intertwines₂ (Phi M i) (rationalCohomologyOperatorHom M.S θ i f hρ (MvPolynomial.X (some (M.eG.symm (j, b)))))
    (hk K (RR (EtaleCohomologyTheory.weilCoh l) L₀) φ)) e).mp (intertwines_rhoW_hk M hGX hGC L₀ i θ f hρ (M.eG.symm (j, b)))

include hGX hGC in
theorem killsOrdinaryPart_of (F : Module.End ℚ_[l] (TowerCohomology₂ T (EtaleCohomologyTheory.W l) i)) (hf : Intertwines₂ (Phi M i) (rationalCohomologyOperatorHom M.S θ i f hρ f) F) :
    KillsOrdinaryPart (subgroupFixedVectors K (RR (EtaleCohomologyTheory.weilCoh l) L₀)) (ProdUOperators N (Upk (l := l) (K := K) (ψ := ψ) (c := c) L₀ i)) F :=
  killsOrdinaryPart_of_monic_aeval _ (Phi_surj M hGX L₀ i) (gen_u (rationalCohomologyOperatorHom M.S θ i f hρ) M.eG _ (intertwines_rhoW_Upk M hGX hGC L₀ i θ f hρ)) hf (exists_monic_rhoW_aeval_eq_zero M.S θ i f hρ (finite_limit_genericFibre M i))
end
theorem intertwines_rhoW_galois (M : IwahoriLevelModel T E₀ K ψ v c) (i : ℕ) (g : G) (hg : g ∈ loc k v.P) (f : MvPolynomial (Option M.S.Gn) ℤ)
    (hρ : ∀ n : ℕ, KillsGenericFibreCohomology (ZMod (l ^ (n + 1))) M.S (M.tw g hg) f i) :
    Intertwines₂ (Phi M i) (rationalCohomologyOperatorHom M.S (M.tw g hg) i f hρ (MvPolynomial.X none)) (rho (EtaleCohomologyTheory.weilCoh l) g) := fun y =>
  (congrArg (Phi M i) (rationalCohomologyOperatorHom_X_none M.S (M.tw g hg) i f hρ y)).trans (Phi_gal M i g hg y).symm
end EichlerShimuraIwahori.GaloisIntertwiningGenerators
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.FrobeniusInertiaAnnihilation
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EichlerShimuraIwahori.V EtaleCohomologyTheory NearbyCycles.IntegralModel₂ EichlerShimuraIwahori.LimitCohomologyOperator EichlerShimuraIwahori.PullbackTraceAsOperator EichlerShimuraIwahori.IwahoriGaloisCompatibility EichlerShimuraIwahori.HeckeCoefficientCount EichlerShimuraIwahori.FixedVectorSurjectivity EichlerShimuraIwahori.HeckeEquivariantComparison EichlerShimuraIwahori.GenericFrobeniusInertia EichlerShimuraIwahori.EllAdicOperatorRingHom
  EichlerShimuraIwahori.IntertwiningBaseChange EichlerShimuraIwahori.ListProductReindex EichlerShimuraIwahori.GaloisIntertwiningGenerators
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I}
  {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w} {v : Over k w} {c : UnitarySimilitudeGroupType B C} {l : ℕ} [Fact l.Prime]

section
variable (M : IwahoriLevelModel T E₀ K ψ v c) (hGX : Function.Injective (Pt.gen : M.S.X.Pt → _))
  (hGC : ∀ g, Function.Injective (Pt.gen : (M.S.U g).C.Pt → _)) [∀ g, UniversallyClosed (M.S.U g).C.f]
  [UniversallyClosed M.S.X.f] (L₀ : SmallLevel₂ T) (i : ℕ)

include hGX hGC in
theorem killsOrdinaryPart_frob (g : G) (hg : g ∈ loc k v.P) (f : MvPolynomial (Option M.S.Gn) ℤ)
    (hf : f = (∏ i : Fin N, M.S.pol (g1 M i) (g2 M i) (cq (w := w) i)) ^ M.Bd)
    (hρ : ∀ n : ℕ, KillsGenericFibreCohomology (ZMod (l ^ (n + 1))) M.S (M.tw g hg) f i) :
    KillsOrdinaryPart (subgroupFixedVectors K (RR (EtaleCohomologyTheory.weilCoh l) L₀)) (ProdUOperators N (Upk (l := l) (K := K) (ψ := ψ) (c := c) L₀ i))
      (eichlerShimuraOperator N (qw w) (Upk (l := l) (K := K) (ψ := ψ) (c := c) L₀ i) (rho (EtaleCohomologyTheory.weilCoh l) g) ^ M.Bd) :=
  killsOrdinaryPart_of M hGX hGC L₀ i (M.tw g hg) f hρ _ ((congrArg (fun f' => Intertwines₂ (Phi M i) (rationalCohomologyOperatorHom M.S (M.tw g hg) i f hρ f') _) hf).mpr
    (gen_eichlerShimuraOperator_pow (rationalCohomologyOperatorHom M.S (M.tw g hg) i f hρ) M.eG _ _ (intertwines_rhoW_Upk M hGX hGC L₀ i (M.tw g hg) f hρ) (intertwines_rhoW_galois M i g hg f hρ)
      (qw w) M.Bd))

include hGX hGC in
theorem killsOrdinaryPart_fixK_prodUOperators (g : G) (hg : g ∈ loc k v.P) (f : MvPolynomial (Option M.S.Gn) ℤ)
    (hf : f = (MvPolynomial.X none - 1) ^ M.Bd) (hρ : ∀ n : ℕ, KillsGenericFibreCohomology (ZMod (l ^ (n + 1))) M.S (M.tw g hg) f i) :
    KillsOrdinaryPart (subgroupFixedVectors K (RR (EtaleCohomologyTheory.weilCoh l) L₀)) (ProdUOperators N (Upk (l := l) (K := K) (ψ := ψ) (c := c) L₀ i))
      ((rho (EtaleCohomologyTheory.weilCoh l) g - 1) ^ M.Bd) :=
  killsOrdinaryPart_of M hGX hGC L₀ i (M.tw g hg) f hρ _ ((congrArg (fun f' => Intertwines₂ (Phi M i) (rationalCohomologyOperatorHom M.S (M.tw g hg) i f hρ f') _) hf).mpr
    (intertwines_sub_one_pow (rationalCohomologyOperatorHom M.S (M.tw g hg) i f hρ) _ (intertwines_rhoW_galois M i g hg f hρ) M.Bd))
end
end EichlerShimuraIwahori.FrobeniusInertiaAnnihilation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.V.IwahoriStalkLift
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ShimuraTowerCohomology EtaleCohomologyTheory EichlerShimuraIwahori.GenericFrobeniusInertia EichlerShimuraIwahori.GaloisIntertwiningGenerators EichlerShimuraIwahori.FrobeniusInertiaAnnihilation
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'

section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]
def pk (E₀ : Fld) {W : Coh l} (hW' : WeilCoh W) (hC' : W.Cris) (L₀ : SmallLevel₂ T) : Pack T E₀ l := {
    V := fun i => ModuleCat.of ℚ_[l] (TowerCohomology₂ T W i)
    R := fun i => RR hW' L₀
    ρ := fun i => rho hW'
    hom := fun i => ⟨fun a ha b hb => rho_mul hW' L₀ ha hb, rho_one hW' L₀⟩
    comm := fun i g _ a => rho_comm hW' L₀ g a
    fd := fun i K hK => ShimuraTowerCohomology.fd hW' L₀ ⟨K, hK⟩
    top := fun i hi => ShimuraTowerCohomology.top hW' L₀ hi
    cont := fun i K hK x hx u => ShimuraTowerCohomology.cont hW' L₀ ⟨K, hK⟩ x hx u
    unr := fun K w ψ M v hK hl i g hg x hx => unr' (K := ⟨K, hK⟩) hW' L₀ M v hl hg x hx
    towerLefschetz := fun K w ψ M v φ σ hK hl hφ hσ => lefschetz_alternating_trace_eventually (K := ⟨K, hK⟩) hW' L₀ M v hφ hl hσ
    conc := fun K w ψ M v φ hK hl hA hφ h1 h2 i hi x hx => by
      rcases lt_or_gt_of_ne hi with h | h
      · exact heckeAction_eq_zero_of_lt_middleDegree (K := ⟨K, hK⟩) hW' L₀ M v hl hA hφ h1 h x hx
      · by_cases h3 : i ≤ 2 * (N - 1)
        · exact heckeAction_eq_zero_of_middleDegree_lt (K := ⟨K, hK⟩) hW' L₀ M v hl hA hφ h2 h h3 x hx
        · have := ShimuraTowerCohomology.top (N := N) hW' (i := i) L₀ (not_le.1 h3)
          exact Subsingleton.elim _ _
    cris := fun K w ψ M v i n r hK hl hr hs => cris' (K := ⟨K, hK⟩) hW' hC' L₀ M v r hl hr hs }
theorem iwahoriLevel_killsOrdinaryPart (E₀ : Fld) {W : Coh l} (hW' : WeilCoh W) (hC' : W.Cris) (L₀ : SmallLevel₂ T)
    (h : ∀ (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (_ : IwahoriLevelModel T E₀ K ψ v c),
      (l : Zb) ∉ v.P → ∀ i, (∀ g ∈ loc k v.P, IsFrob k v.P g⁻¹ → ∃ B : ℕ, KillsOrdinaryPart (subgroupFixedVectors K (RR (i := i) hW' L₀))
        (ProdUOperators N fun j b => hk K (RR hW' L₀) (IwahoriHeckeFunction K ψ c j b))
        (eichlerShimuraOperator N (qw w) (fun j b => hk K (RR hW' L₀) (IwahoriHeckeFunction K ψ c j b)) (rho hW' g) ^ B)) ∧
      ∀ g ∈ Ine v.P ⊓ Gal k, ∃ B : ℕ, KillsOrdinaryPart (subgroupFixedVectors K (RR (i := i) hW' L₀))
        (ProdUOperators N fun j b => hk K (RR hW' L₀) (IwahoriHeckeFunction K ψ c j b)) ((rho hW' g - 1) ^ B)) : PIw (pk E₀ hW' hC' L₀) :=
  fun K w ψ v c _ _ hM hl i => hM.elim fun M => h K w ψ v c M hl i
theorem modelPoint_gen_injective {w : Pl k} {v : Over k w}
    (hMd : ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k], NearbyCycles.ModelProperties Λ l) (hL : NearbyCycles.LiftP (ClosureValuationRing v.P) Qb)
    (hl : (l : Zb) ∉ v.P) (A : NearbyCycles.IntegralModel₂ (ClosureValuationRing v.P) Qb) : Function.Injective (NearbyCycles.IntegralModel₂.Pt.gen : A.Pt → _) :=
  (((hMd (ZMod (l ^ 1)) l 1) (ClosureValuationRing v.P) Qb (isUnit_l hl) hL).1 A).2.2.2.2.2.2.1
theorem modelCorrespondence_universallyClosed {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] {A : NearbyCycles.IntegralModel₂ O K} (h : EtaleCohomologyTheory.IsProj A.f)
    (γ : NearbyCycles.ModelCorrespondence A A) : UniversallyClosed γ.C.f := by
  have hpX : IsProper A.f := EtaleCohomologyTheory.IsProj.isProper h
  rw [← γ.o₂]; infer_instance
theorem universallyClosed_of_isProj {X : UnitarySimilitudeShimura.SmallScheme₃} {O : Type} [CommRing O] {f : X ⟶ EtaleCohomologyTheory.Sp O} (h : EtaleCohomologyTheory.IsProj f) : UniversallyClosed f := by
  have hpX : IsProper f := EtaleCohomologyTheory.IsProj.isProper h
  infer_instance
end

theorem iwahoriEichlerShimuraPackage_of_lift (hC : ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k], CoreT Λ l)
    (hMd : ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k], NearbyCycles.ModelProperties Λ l)
    (hL : ∀ (P : Ideal Zb) [P.IsMaximal], NearbyCycles.LiftP (ClosureValuationRing P) Qb) : IwahoriEichlerShimuraPackage := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C I T l _ W hW hCr ⟨K₀, hK₀⟩
  refine ⟨_, iwahoriLevel_killsOrdinaryPart E₀ (EtaleCohomologyTheory.weilCoh l) (PerfectRingCohomology.cris' l (EtaleCohomologyTheory.W l) (EtaleCohomologyTheory.weilCoh l) (EtaleCohomologyTheory.etIn l)) ⟨K₀, hK₀⟩ fun K w ψ v c M hl i => ?_⟩
  have hGX := modelPoint_gen_injective hMd (hL v.P) hl M.S.X
  have hGC := fun g => modelPoint_gen_injective hMd (hL v.P) hl (M.S.U g).C
  have hpX := universallyClosed_of_isProj M.proj
  have hpC := fun g => modelCorrespondence_universallyClosed M.proj (M.S.U g)
  have h3 := fun g hg (hfr : IsFrob k v.P g⁻¹) => killsOrdinaryPart_frob M hGX hGC ⟨K₀, hK₀⟩ i g hg _ rfl (fun n => genK_of_isFrob hC (hL v.P) M hl g hg hfr n i)
  have h4 := fun g hg (hI : g ∈ Ine v.P) => killsOrdinaryPart_fixK_prodUOperators M hGX hGC ⟨K₀, hK₀⟩ i g hg _ rfl (fun n => genK_sub_one_pow_of_inertia hC (hL v.P) M hl g hg hI n i)
  exact ⟨fun g hg hfr => ⟨M.Bd, h3 g hg hfr⟩, fun g hgI => ⟨M.Bd, h4 g ⟨Ine_le_Dec v.P hgI.1, hgI.2⟩ hgI.1⟩⟩
end EichlerShimuraIwahori.V.IwahoriStalkLift
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory
namespace EichlerShimuraIwahori.V.IwahoriStalkLift
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure EtaleCohomologyTheory.Van.trait_OP'
theorem liftP_localization_at_maximal (P : Ideal Zb) [hP : P.IsMaximal] : NearbyCycles.LiftP (UnitarySimilitudeShimura.ClosureValuationRing P) Qb := by
  refine NearbyCycles.liftQ _ _ fun hf => ?_
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  have h1 : algebraMap Zb (UnitarySimilitudeShimura.ClosureValuationRing P) (p : Zb) ∈ IsLocalRing.maximalIdeal (UnitarySimilitudeShimura.ClosureValuationRing P) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).2 hpP
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.1 hf, Ideal.mem_bot] at h1
  have h2 := (IsLocalization.injective (UnitarySimilitudeShimura.ClosureValuationRing P) P.primeCompl_le_nonZeroDivisors) (h1.trans (map_zero _).symm)
  exact hp.ne_zero (by exact_mod_cast h2)
theorem iwahoriEichlerShimuraPackage_holds : IwahoriEichlerShimuraPackage := iwahoriEichlerShimuraPackage_of_lift (fun Λ _ l k _ => coreT_holds Λ l k) (fun Λ _ l k _ => (NearbyCycles.nearbyCycleOperatorFacts_holds Λ l k).md) fun P _ => liftP_localization_at_maximal P
end EichlerShimuraIwahori.V.IwahoriStalkLift
end
