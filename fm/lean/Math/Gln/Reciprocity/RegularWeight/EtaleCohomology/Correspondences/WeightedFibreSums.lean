import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Sigma
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.Composition
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.LocalPurity
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.GenericFiniteness
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
section
noncomputable section
namespace NearbyCycles
namespace DoubleWeightedSum
variable {Λ : Type} [CommRing Λ]
theorem finsum_finsum_weighted_eq_finsum {B V : Type} {M : Type*} [AddCommGroup M] [Module Λ M] [Finite B] (P : V → B → Prop) (F : B → Type)
    [∀ b, Finite (F b)] (e : ∀ b, F b ≃ {v // P v b}) (huniq : ∀ v b₁ b₂, P v b₁ → P v b₂ → b₁ = b₂)
    (c : V → ℤ) (hc : ∀ v, c v ≠ 0 → ∃ b, P v b) (r : B → ℤ) (r' : ∀ b, F b → ℤ)
    (hr : ∀ b f, r b * r' b f = c (e b f).1) (Y : V → M) :
    ∑ᶠ b, ((r b : ℤ) : Λ) • ∑ᶠ f : F b, ((r' b f : ℤ) : Λ) • Y (e b f).1 = ∑ᶠ v, ((c v : ℤ) : Λ) • Y v := by
  classical
  have := Fintype.ofFinite B
  have : ∀ b, Fintype (F b) := fun b => Fintype.ofFinite (F b)
  let φ : (Σ b, F b) → V := fun p => (e p.1 p.2).1
  have hφ : Function.Injective φ := by
    rintro ⟨b₁, f₁⟩ ⟨b₂, f₂⟩ h
    have h1 := (e b₁ f₁).2
    have h2 := (e b₂ f₂).2
    have hv : (e b₁ f₁).1 = (e b₂ f₂).1 := h
    rw [hv] at h1
    obtain rfl := huniq _ _ _ h1 h2
    have : f₁ = f₂ := (e b₁).injective (Subtype.ext hv)
    subst this
    rfl
  have hsub : Function.support (fun v => ((c v : ℤ) : Λ) • Y v) ⊆ ↑(Finset.univ.image φ) := by
    intro v hv
    rw [Function.mem_support] at hv
    have hcv : c v ≠ 0 := fun h0 => hv (by rw [h0, Int.cast_zero, zero_smul])
    obtain ⟨b, hb⟩ := hc v hcv
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact ⟨⟨b, (e b).symm ⟨v, hb⟩⟩, by simp [φ]⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image (fun p _ q _ h => hφ h),
    finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul, ← Int.cast_mul, hr]
  rw [Fintype.sum_sigma]
end DoubleWeightedSum
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CompositeWeightSum
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements FibreBaseChangeSquare IteratedBaseChangeAction IteratedFibreMaps FibreProductPointTargets
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  {κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s'} {κ : CutCohomologicalCorrespondence Λ A' A s' s}
  {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
  {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
theorem finite_correspondence_fiber {A₁ A₂ : IntegralModel₂ O K} {t₁ : TruncationPiece A₁.M} {t₂ : TruncationPiece A₂.M} (c : CutCohomologicalCorrespondence Λ A₁ A₂ t₁ t₂) {y : A₂.SpecialFibrePoints₂}
    (hy : y.pt ∈ t₂.L) {H : SmallScheme₂} (h₁ : H ⟶ c.C) (h₂ : H ⟶ Sp (ResidueField O)) : Finite (c.LiftableFibrePoints y h₁ h₂) := by
  have := c.fin y hy.1
  refine Finite.of_injective (fun a : c.LiftableFibrePoints y h₁ h₂ =>
    (⟨a.1, a.2.fst, a.2.snd.1⟩ : {b : Sp (ResidueField O) ⟶ c.C // b ≫ c.c₂ = y.1 ∧ c.c₁ (b (closedPoint _)) ∈ t₁.L})) ?_
  intro a b e
  have h := congrArg Subtype.val e
  exact Subtype.ext h
theorem fibre_target_mem_L {A₁ A₂ : IntegralModel₂ O K} {t₁ : TruncationPiece A₁.M} {t₂ : TruncationPiece A₂.M} (c : CutCohomologicalCorrespondence Λ A₁ A₂ t₁ t₂) {y : A₂.SpecialFibrePoints₂} {H : SmallScheme₂}
    {h₁ : H ⟶ c.C} {h₂ : H ⟶ Sp (ResidueField O)} (a : c.LiftableFibrePoints y h₁ h₂) : a.tg.pt ∈ t₁.L := a.2.snd.1
theorem step5 (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ) (ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ)
    (hL : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) (hx : x.pt ∈ s.L)
    {M : Type*} [AddCommGroup M] [Module Λ M] (Y : FibreProductFibre κ' κ x g' p' → M) :
    ∑ᶠ b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x), ((ρ x b.tg : ℤ) : Λ) •
      ∑ᶠ b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b), ((ρ' b.tg b'.tg : ℤ) : Λ) • Y (toF hbc b b').1 =
    ∑ᶠ v : FibreProductFibre κ' κ x g' p', ((ρ x v.middleTarget * ρ' v.middleTarget v.tgO : ℤ) : Λ) • Y v := by
  have := finite_correspondence_fiber κ hx (gC κ x) (correspondenceFibreStructureMap κ x)
  have : ∀ b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x), Finite (κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) :=
    fun b => finite_correspondence_fiber κ' (fibre_target_mem_L κ b) _ _
  refine DoubleWeightedSum.finsum_finsum_weighted_eq_finsum (Λ := Λ) (fun v b => v.1 ≫ pullback.snd κ'.c₂ κ.c₁ = b.1)
    (fun b => κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b)) (fun b => eqv hbc b) ?_ _ ?_ _ _ ?_ Y
  · intro v b₁ b₂ h₁ h₂
    exact Subtype.ext (h₁.symm.trans h₂)
  · intro v hv
    have hr : ρ x v.middleTarget ≠ 0 := left_ne_zero_of_mul hv
    have hM : v.middleTarget.pt ∈ s'.L := by
      by_contra hc
      exact hr (hL x hx _ hc)
    refine ⟨⟨v.1 ≫ pullback.snd κ'.c₂ κ.c₁, v.two, hM,
      pullback.lift (v.1 ≫ pullback.snd κ'.c₂ κ.c₁) (𝟙 _) (by rw [Category.id_comp]; exact v.two),
      pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩, rfl⟩
  · intro b b'
    show ρ x b.tg * ρ' b.tg b'.tg = ρ x (toF hbc b b').1.middleTarget * ρ' (toF hbc b b').1.middleTarget (toF hbc b b').1.tgO
    rw [toF_tgO_eq hbc b b', middleTarget_eq b (toF hbc b b')]
end CompositeWeightSum
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FibreProductWeights
open IntegralModel₂ MiddleDegreeVanishing CompositeCorrespondenceGeometry CompositeWeightCoherence FibreProductWeightStatements CorrespondenceFrames FibreBaseChangeSquare ComparisonTauAction IteratedBaseChangeAction IteratedFibreMaps FibreProductPointTargets FrameValueEquality
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A'' A' A : IntegralModel₂ O K} {s'' : TruncationPiece A''.M} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
  {κ' : CutCohomologicalCorrespondence Λ A'' A' s'' s'} {κ : CutCohomologicalCorrespondence Λ A' A s' s}
theorem act_eq_sum_fibre_over {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ CorrespondenceFibreProduct₂ κ' κ} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
    {Q' : D Λ (Sp (ResidueField O))} {φ' : DerivedArrowOver p' 0 J' Q'} {ψ : DerivedArrowOver g' 0 J' (kF κ' κ)} {χ : DerivedArrowOver x.1 0 Q' (pushPullOfSecondComplex κ' κ)}
    (hbc : IsBC φ' (fibreProductPush κ' κ) ψ χ) (b : κ.LiftableFibrePoints x (gC κ x) (correspondenceFibreStructureMap κ x)) {ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ} (hW' : κ'.IsWt ρ')
    (w : EtaleHypercohomology Q' 0) :
    (κ.frB (DerivedArrowOver.cartesianArrow (gC κ x) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) b).act
        ((pullbackArrow₃ (gC κ x) (pullbackArrow₃ κ.c₁ κ'.u)).act ((pushArrowBaseChange κ' κ hbc).act w 0) 0) 0 =
      ∑ᶠ b' : κ'.LiftableFibrePoints b.tg (gB hbc b) (pB κ' κ hbc b), ((ρ' b.tg b'.tg : ℤ) : Λ) •
        (liftedFibreFrame ψ (toF hbc b b').1).act (φ'.act w 0) 0 := by
  rw [← tB_eq_pullback_act κ' κ b, hW'.2 b.tg (PerPointWeight.target_pt_mem_L b) (phB κ' κ hbc b) (psB κ' κ hbc b) (chB κ' κ b)
    (phB_isBC_phi κ' κ hbc b) (tB κ' κ b) (tB_comp_chB κ' κ b)]
  refine finsum_congr fun b' => ?_
  rw [val_eq]
theorem wtF {ρ' : A'.SpecialFibrePoints₂ → A''.SpecialFibrePoints₂ →₀ ℤ} {ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ} (hW' : κ'.IsWt ρ') (hW : κ.IsWt ρ)
    (hL : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) : WtF κ' κ ρ' ρ := by
  intro x hx G' g' p' J' Q' φ' ψ χ hbc τ' hτ w
  rw [tau_act κ' κ hbc hτ hW hx w]
  refine Eq.trans ?_ (CompositeWeightSum.step5 hbc ρ' ρ hL hx (fun v => (liftedFibreFrame ψ v).act (φ'.act w 0) 0))
  refine finsum_congr fun b => ?_
  rw [act_eq_sum_fibre_over hbc b hW' w]
end FibreProductWeights
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem FibreProductWeightStatements.compWtF : FibreProductWeightStatements.CompWtF Λ l := by
  intro O K _ _ _ _ _ _ _ A'' A' A s'' s' s κ' κ _ _ _ _ _ ρ' ρ hW' hW hL
  exact FibreProductWeights.wtF hW' hW hL
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] {l : ℕ}
theorem CompositeWeightCoherence.compWt_of_modelProperties (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) : CompositeWeightCoherence.CompWt Λ l :=
  CompositeWeightProof.compWt hP hM (FibreProductWeightStatements.compWtF Λ l)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace WeightTransport
open IntegralModel₂ MiddleDegreeVanishing

variable {Λ : Type} [CommRing Λ] {l : ℕ}

theorem isWtS_congr_over {X G Γ : SmallScheme₂} {p : G ⟶ X} {jΓ : Γ ⟶ G} {JG : D Λ G} {eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG} {P K : D Λ X}
    {φ : DerivedArrowOver p 0 JG P} {u : DerivedArrowOver (𝟙 X) 0 K P} {Ω : Type} [Field Ω] {x : Sp Ω ⟶ X} {ε : DerivedArrowOver x 0 (done Λ (Sp Ω)) K}
    {m₁ m₂ : (Sp Ω ⟶ Γ) → Λ} (hm : ∀ a, a ≫ jΓ ≫ p = x → m₁ a = m₂ a) (H : IsStalkWeight jΓ eG φ u x ε m₁) :
    IsStalkWeight jΓ eG φ u x ε m₂ := by
  intro G' g' p' J' P' φ' ψ χ hbc τ' hτ w
  rw [H φ' ψ χ hbc τ' hτ w]
  refine finsum_congr fun a => ?_
  obtain ⟨a', h1, h2⟩ := a.2
  rw [hm a.1 (by rw [← Category.assoc, ← h2, Category.assoc, hbc.sq.w, ← Category.assoc, h1, Category.id_comp])]

theorem isWtS_transport {X G Γ : SmallScheme₂} {p : G ⟶ X} {jΓ : Γ ⟶ G} {JG : D Λ G} {eG : DerivedArrowOver jΓ 0 (done Λ Γ) JG} {P K : D Λ X}
    {φ : DerivedArrowOver p 0 JG P} {u : DerivedArrowOver (𝟙 X) 0 K P} {Ω : Type} [Field Ω] {x₁ x₂ : Sp Ω ⟶ X} (h : x₁ = x₂)
    {ε₁ : DerivedArrowOver x₁ 0 (done Λ (Sp Ω)) K} {ε₂ : DerivedArrowOver x₂ 0 (done Λ (Sp Ω)) K} (hε : h ▸ ε₁ = ε₂) {m : (Sp Ω ⟶ Γ) → Λ}
    (H : IsStalkWeight jΓ eG φ u x₁ ε₁ m) : IsStalkWeight jΓ eG φ u x₂ ε₂ m := by
  subst h; subst hε; exact H

theorem frmTr {O K : Type} [CommRing O] [Field K] [Algebra O K] (A : IntegralModel₂ O K) {Ω : Type} [Field Ω]
    {y₁ y₂ : Sp Ω ⟶ A.M} (h : y₁ = y₂) : h ▸ A.frm Λ y₁ = A.frm Λ y₂ := by
  subst h; rfl

theorem quasiFinite_of_generically_finite : WeightUniquenessBaseChange.QfK := by
  intro O K _ _ _ _ A' A γ x hx
  have := EtaleCoverSide.isOpenImmersion_spm_algebraMap (O := O) (K := K)
  have := EtaleCoverSide.g_op (O := O) (K := K) A
  refine ((genFin_holds O K A' A γ x).image fun z => z ≫ γ.C.g).subset ?_
  intro z hz
  rw [Set.mem_ofPred_eq] at hz
  have w : z ≫ γ.C.f = 𝟙 _ ≫ specMapOfRingHom₂ (algebraMap O K) := by
    rw [← γ.o₂, ← Category.assoc, hz, Category.assoc, A.sq.w, ← Category.assoc, hx]
  refine ⟨γ.C.sq.lift z (𝟙 _) w, ?_, γ.C.sq.lift_fst _ _ _⟩
  show _ ≫ γ.d₂ = x
  rw [← cancel_mono A.g, Category.assoc, γ.w₂, ← Category.assoc, γ.C.sq.lift_fst, hz]

theorem weights_agree_target_side (hWg : GenericFibreWeightsAgree Λ l) (hU : WeightUniquenessBaseChange.WeightUniqueness Λ) (hD : OpDef Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) (hLift : LiftP O K) (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (V V' : A.M.Opens)
    [Smooth (V.ι ≫ A.f)] (hPB : A.HasProperBaseChange Λ) (L : LocalCompactificationData (Λ := Λ) A γ V V') (x : Sp K ⟶ V.toScheme) (xG : Sp K ⟶ A.G)
    (hxG : xG ≫ A.fG = 𝟙 _) (hxx : x ≫ V.ι = xG ≫ A.g) :
    IsStalkWeight L.jΓ L.eG L.φ L.u (x ≫ L.j) ((DerivedArrowOver.u x).comp L.eV (x ≫ L.j) 0) fun a =>
      ((∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = a ≫ (γ.Γo V' V).ι},
        γ.w (e.1 (closedPoint K)) : ℤ) : Λ) := by
  have : IsAlgClosed K := Trait.cl O
  obtain ⟨m, hC, hu⟩ := L.wt K x
  have hmem : (xG ≫ A.g) (closedPoint K) ∈ V := by
    rw [← hxx]
    have : (x ≫ V.ι) (closedPoint K) ∈ Set.range V.ι := ⟨_, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  have hE := hWg O K hl hLift A A γ V (γ.Γo V' V) hPB inf_le_left L.eC L.hC L.κC L.hκC xG hxG hmem
  have hE' := isWtS_transport hxx.symm (frmTr A hxx.symm) hE
  obtain ⟨hPc, -⟩ := hD O K hl hLift A A γ hPB
  have hB : Bdd L.JC := ⟨0, (isGE_and_isLE_of_isExt0 L.hC).1⟩
  have hfin : {a : Sp K ⟶ (γ.Γo V' V).toScheme | a ≫ (γ.Γo V' V).ι ≫ γ.c₂ = x ≫ V.ι}.Finite := by
    refine Set.Finite.of_finite_image (f := fun a => a ≫ (γ.Γo V' V).ι) ((quasiFinite_of_generically_finite O K A A γ xG hxG).subset ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      rw [Set.mem_ofPred_eq] at ha ⊢
      rw [Category.assoc, ha, hxx]
    · intro a _ b _ hab
      exact (cancel_mono (γ.Γo V' V).ι).1 hab
  have heq := hU γ.c₂ hPc (γ.Γo V' V).ι L.eC L.hC (derivedPushArrow γ.c₂ L.JC) (derivedPushArrow_push γ.c₂ hB) _ (x ≫ V.ι) _ hfin _ _ hC hE'
  refine isWtS_congr_over (fun a ha => heq a ?_) hu
  have : IsOpenImmersion L.j := L.oj
  have h1 : a ≫ L.q₂ = x := by
    rw [← cancel_mono L.j, Category.assoc, ← L.h₂]
    simpa using ha
  rw [← L.hq₂, ← Category.assoc, h1]

theorem weights_agree_transpose_side (hWg : GenericFibreWeightsAgree Λ l) (hU : WeightUniquenessBaseChange.WeightUniqueness Λ) (hD : OpDef Λ l) {O K : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [Trait O K] (hl : IsUnit (l : O)) (hLift : LiftP O K) (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (V V' : A.M.Opens)
    [Smooth (V'.ι ≫ A.f)] (hPB : A.HasProperBaseChange Λ) (L : LocalCompactificationData (Λ := Λ) A γ V V') (x : Sp K ⟶ V'.toScheme) (xG : Sp K ⟶ A.G)
    (hxG : xG ≫ A.fG = 𝟙 _) (hxx : x ≫ V'.ι = xG ≫ A.g) :
    IsStalkWeight L.jΓ L.eG L.φ' L.u' (x ≫ L.j') ((DerivedArrowOver.u x).comp L.eV' (x ≫ L.j') 0) fun a =>
      ((∑ᶠ e : {e : Sp K ⟶ γ.E // ∃ z : Sp K ⟶ γ.C.G, e ≫ γ.e = z ∧ z ≫ γ.C.g = a ≫ (γ.Γo V' V).ι},
        γ.w (e.1 (closedPoint K)) : ℤ) : Λ) := by
  have : IsAlgClosed K := Trait.cl O
  obtain ⟨m, hC, hu⟩ := L.wt' K x
  have hmem : (xG ≫ A.g) (closedPoint K) ∈ V' := by
    rw [← hxx]
    have : (x ≫ V'.ι) (closedPoint K) ∈ Set.range V'.ι := ⟨_, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  have hE := hWg O K hl hLift A A γ.flip V' (γ.Γo V' V) hPB inf_le_right L.eC L.hC L.κC L.hκC xG hxG hmem
  have hE' := isWtS_transport hxx.symm (frmTr A hxx.symm) hE
  obtain ⟨hPc, -⟩ := hD O K hl hLift A A γ.flip hPB
  have hB : Bdd L.JC := ⟨0, (isGE_and_isLE_of_isExt0 L.hC).1⟩
  have hfin : {a : Sp K ⟶ (γ.Γo V' V).toScheme | a ≫ (γ.Γo V' V).ι ≫ γ.c₁ = x ≫ V'.ι}.Finite := by
    refine Set.Finite.of_finite_image (f := fun a => a ≫ (γ.Γo V' V).ι) ((quasiFinite_of_generically_finite O K A A γ.flip xG hxG).subset ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      rw [Set.mem_ofPred_eq] at ha
      show (a ≫ (γ.Γo V' V).ι) ≫ γ.c₁ = xG ≫ A.g
      rw [Category.assoc, ha, hxx]
    · intro a _ b _ hab
      exact (cancel_mono (γ.Γo V' V).ι).1 hab
  have heq := hU γ.c₁ hPc (γ.Γo V' V).ι L.eC L.hC (derivedPushArrow γ.c₁ L.JC) (derivedPushArrow_push γ.c₁ hB) _ (x ≫ V'.ι) _ hfin _ _ hC hE'
  refine isWtS_congr_over (fun a ha => heq a ?_) hu
  have : IsOpenImmersion L.j' := L.oj'
  have h1 : a ≫ L.q₁ = x := by
    rw [← cancel_mono L.j', Category.assoc, ← L.h₁]
    simpa using ha
  rw [← L.hq₁, ← Category.assoc, h1]

theorem wtLc_of (hWg : GenericFibreWeightsAgree Λ l) (hU : WeightUniquenessBaseChange.WeightUniqueness Λ) (hD : OpDef Λ l) : WeightUniquenessBaseChange.WtLc Λ l := by
  intro O K _ _ _ _ _ hl hLift A γ V V' _ _ hPB L
  exact ⟨fun x xG hxG hxx => weights_agree_target_side hWg hU hD hl hLift A γ V V' hPB L x xG hxG hxx,
    fun x xG hxG hxx => weights_agree_transpose_side hWg hU hD hl hLift A γ V V' hPB L x xG hxG hxx⟩

end WeightTransport
end NearbyCycles
end
end
