import Gln.Reciprocity.RegularWeight.AbelianVarieties.MonogenicSubgroups.EtaleOrMonogenic
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.IsogeniesAtPoint
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.TorsionBijections
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.IsogenyTransport
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.InvariantDerivations
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyLifting
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.Defs
import Gln.Reciprocity.RegularWeight.AbelianVarieties.IsogenyChains.EtaleCountsAlongIsogenies
section
open CategoryTheory Limits AlgebraicGeometry NumberField
open scoped Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank LocalGL₃ VLf AbelianSchemeWithAction SplitPlaceIdempotents IsIntegralLocalVector)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS bcPt_holds orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels.FiniteSubgroupOrder (bx algebraPointBaseChange_injective bx_surjective app_algebraPointBaseChange)
namespace ChainInMarking
open ValuationBoundedLatticeFlag TorsionMarkingLocal

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] {g : ℕ}
  {w : W} {t : ℕ} {X : AbelianSchemeWithAction O T g} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A} {J : Finset ℕ} {A : Type} [CommRing A] [Algebra T A]

theorem ker_bot (kit : IwahoriModel.LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (x : X.X.P A) (hx : L.IsPrimaryPoint X w x) :
    Hom.app (C.y 0).f _ x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have ty := (C.typ 0 C.bot).2
  have hq : IwahoriModel.IsLinearQuasiInvertible (C.y 0).f := ((kit.atPlace₃ O W L g T w X _ X c _ c).2 1 _ ty.toAtW).1
  have dg := ty.dg
  rw [Nat.sub_zero, Nat.sub_self] at dg
  have dv := (kit.dg O W L g T w X _ X _ hq).2.2.2.2.1.1 dg
  have ol : _root_.UnitaryShimuraModels.IsOrderLinearHom X.i X.i (Hom.id X.X) := fun b => by rw [Hom.id_comp, Hom.comp_id]
  have := (((kit.dv O W L g T).2.2.2.2.2 w X _ X _ _ hq ol).1.1 dv A x ⟨h, hx⟩).1
  rwa [Hom.app_id] at this

theorem mul_app (x : X.X.P A) : Hom.app (L.mul X 1) _ x = L.l • x := by
  rw [IwahoriModel.SplitPlaceIdempotents.mul, Hom.app_nsmul, Hom.app_id, pow_one]

theorem ker_top (kit : IwahoriModel.LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c J) (x : X.X.P A) (hx : L.IsPrimaryPoint X w x) :
    Hom.app (C.y (2 * Rank.r)).f _ x = 0 ↔ L.l • x = 0 := by
  have ty := (C.typ _ C.top).2
  have hq : IwahoriModel.IsLinearQuasiInvertible (C.y (2 * Rank.r)).f := ((kit.atPlace₃ O W L g T w X _ X c _ c).2 1 _ ty.toAtW).1
  have hm : IwahoriModel.IsLinearQuasiInvertible (X := X) (Y := X) (L.mul X 1) :=
    ((kit.atPlace₃ O W L g T w X X X c c c).2 1 _ ((kit.atPlace₃ O W L g T w X X X c c c).1 1)).1
  have dg := ty.dg
  rw [Nat.sub_self, Nat.sub_zero] at dg
  have dv := ((kit.dg O W L g T w X _ X _ hq).2.2.2.1 _ _ _ hm dg C.hgt ty.dv).2 rfl
  rw [← mul_app]
  exact ⟨fun h => (((kit.dv O W L g T).2.2.2.2.2 w X _ X _ _ hq hm.1).1.1 ty.dv A x ⟨h, hx⟩).1,
    fun h => (((kit.dv O W L g T).2.2.2.2.2 w X X _ _ _ hm hq.1).1.1 dv A x ⟨h, hx⟩).1⟩
end

variable {c : AllPlacesAboveLSetting} {T Ω : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  [Algebra T Ω]

def eta {s : c.O₀ →+* Ω} {u : NaiveModuliObject c.i T} {v : NaiveModuliObject c.i Ω} {g : v.X.A ⟶ u.X.A} (hg : IsBaseChangeUpToLocallyTrivial (algebraMap T Ω) u v g)
    (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (θ : Hom p.X v.X) (a : c.ι) : VLf (c.v a) →+ (toAbelianSchemeWithAction u).X.P Ω :=
  (bx bcPt_holds hg.1 Ω).comp (gRead p θ a)

theorem read_of (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) {X : FlagLevelScheme c (sJ fun _ => jA)} {s : c.O₀ →+* T} {z : Sp T ⟶ X.C} (K : IsogenyChainsAtPoint X s z)
    (hs : Function.Injective ((algebraMap T Ω).comp s)) {v : NaiveModuliObject c.i Ω} {g : v.X.A ⟶ K.u.X.A}
    (hg : IsBaseChangeUpToLocallyTrivial (algebraMap T Ω) K.u v g) (p : InfiniteLevelPoint c.D (((algebraMap T Ω).comp s).comp c.s₀)) (θ : Hom p.X v.X)
    (hθ : IwahoriModel.IsogenyCorrespondence.IsLevelImageBy c.i p v θ) (hp : X.toXL₀.IsLevelPointOf ((algebraMap T Ω).comp s) (spm (algebraMap T Ω) ≫ z) p) (a : c.ι) :
    Read (K.C a) (eta hg p θ a) := by
  have inj := algebraPointBaseChange_injective bcPt_holds hg.1 Ω
  have e2 : ∀ b x, orderActionOnPoints K.u.ι b (bx bcPt_holds hg.1 Ω x) = bx bcPt_holds hg.1 Ω (orderActionOnPoints v.ι b x) :=
    fun b x => app_algebraPointBaseChange bcPt_holds hg.1 hg.1 Ω _ _ (hg.2.1 b) x
  have pr : ∀ y, c.L.IsPrimaryPoint (toAbelianSchemeWithAction K.u) (c.w a) (eta hg p θ a y) := fun y => by
    obtain ⟨n, h1, h2⟩ := levelPoint_primary p θ hθ a y
    refine ⟨n, ?_, ?_⟩
    · show _ • bx bcPt_holds hg.1 Ω _ = 0
      rw [← map_nsmul, h1, map_zero]
    · exact (e2 _ _).trans (by rw [h2, map_zero])
  have zr : ∀ y, eta hg p θ a y = 0 ↔ IsIntegralLocalVector y := fun y =>
    (map_eq_zero_iff _ inj).trans (gRead_zero p θ hθ a y)
  have hv := (c.lw a).deg.2
  refine ⟨pr, fun x hx => ?_, zr, fun b hb y => ?_⟩
  · obtain ⟨x', rfl⟩ := bx_surjective bcPt_holds hg.1 Ω x
    obtain ⟨n, h1, h2⟩ := hx
    have k1 : c.L.l ^ n • x' = 0 := inj (by rw [map_nsmul, map_zero]; exact h1)
    have k2 : orderActionOnPoints v.ι ((1 - c.L.e (c.w a)) ^ n) x' = 0 := inj (by rw [← e2, map_zero]; exact h2)
    obtain ⟨y, rfl⟩ := gRead_char p θ hθ a x' ⟨_, pow_pos c.L.prime.pos n, k1⟩ ⟨n, k1, k2⟩
    exact ⟨y, rfl⟩
  · by_cases b0 : b = 0
    · subst b0
      rw [ker_bot h.basicHypotheses (K.C a) _ (pr y), zr, integral_iff_valuationBoundedVector_zero]
      exact valuationBoundedVector_congr fun i => by simp [eF]
    by_cases b1 : b = 2 * Rank.r
    · subst b1
      rw [ker_top h.basicHypotheses (K.C a) _ (pr y), ← map_nsmul, zr, integral_iff_valuationBoundedVector_zero, ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew c.E (c.v a)),
        valuationBoundedVector_smul_iff hv]
      exact valuationBoundedVector_congr fun i => by simp [eF]
    have hx : (a, b) ∈ sJ (fun _ : c.ι => jA) := ⟨by omega, by omega, Finset.mem_range.2 (by omega)⟩
    obtain ⟨u', φ, polarization_condition, hR, hy⟩ := K.rep (a, b) hx
    obtain ⟨v', g', ψ, hg', hψ, hR'⟩ := GeometricPointBaseChange.exists_isogeny_baseChange h _ s (algebraMap T Ω) _ K.u u' φ hR v g hg
    obtain ⟨q, hq⟩ := hp.2 (a, b) hx
    rw [← Category.assoc] at hR'
    have Kx := (hm.kerPt c a _ (c.SubgroupSchemeAtPlace a b) Ω _ _ v v' ψ p θ (by omega) (Nat.sub_le _ _) hs hR' hθ
      (c.dl a b) ((hm.grpM c).1 a b hb).1).1.1 ⟨q, hq⟩ y
    rw [smul_mem_lat_dlt_iff hv] at Kx
    rw [← Kx]
    have hy' : (K.C a).y b = ⟨toAbelianSchemeWithAction u', pcl u', polarization_condition, φ⟩ := hy
    rw [hy']
    show Hom.app φ _ (bx bcPt_holds hg.1 Ω _) = 0 ↔ _
    rw [app_algebraPointBaseChange bcPt_holds hg.1 hg'.1 Ω φ ψ hψ]
    exact map_eq_zero_iff _ (algebraPointBaseChange_injective bcPt_holds hg'.1 Ω)

theorem exists_isogeny_kernel_at_all_places (h : ModuliProblemHypotheses) (hm : ModelSchemeHypotheses) {X : FlagLevelScheme c (sJ fun _ => jA)} {a : c.ι} {j : ℕ} (hj1 : 1 ≤ j) {hj : j ≤ 2 * Rank.r}
    {δ : LocalGL₃ (c.v a)} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ (c.v a) (2 * Rank.r) j) (γX : XC₀ X X a j hj) {s : c.O₀ →+* T} (zγ : Sp T ⟶ γX.C)
    (K : IsogenyChainsAtPoint X s (zγ ≫ γX.c₂)) (K' : IsogenyChainsAtPoint X s (zγ ≫ γX.c₁)) (s' : c.O₀ →+* Ω) (e : (algebraMap T Ω).comp s = s')
    (hs : Function.Injective s') (p p' : InfiniteLevelPoint c.D (s'.comp c.s₀)) (hC : γX.IsCorrespondencePointOf δ s' (spm (algebraMap T Ω) ≫ zγ) p p') :
    ∃ γ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X, IwahoriModel.IsLinearQuasiInvertible γ ∧ ∀ b, ∃ (η : VLf (c.v b) →+ (toAbelianSchemeWithAction K.u).X.P Ω)
      (η' : VLf (c.v b) →+ (toAbelianSchemeWithAction K'.u).X.P Ω), Read (K.C b) η ∧ Read (K'.C b) η' ∧
      ∀ y, Hom.app γ _ (η y) = η' ((c.L.l : DefiniteUnitaryGroup.Ew c.E (c.v b)) • ((LatticeMultiplicationMembership.gg a δ b)⁻¹.val *ᵥ y)) := by
  subst e
  have m2 : (zγ ≫ γX.m) ≫ (c.J a j hj).c₂ = (zγ ≫ γX.c₂) ≫ X.π := by
    rw [Category.assoc, γX.m₂, Category.assoc]
  have m1 : (zγ ≫ γX.m) ≫ (c.J a j hj).c₁ = (zγ ≫ γX.c₁) ≫ X.π := by
    rw [Category.assoc, γX.m₁, Category.assoc]
  obtain ⟨γ, hγ⟩ := (c.J a j hj).ex s (zγ ≫ γX.m) K.u K'.u (by rw [m2]; exact K.hu) (by rw [m1]; exact K'.hu)
  obtain ⟨v, ⟨θ, hθ⟩, hv⟩ := hC.1.1
  have hv' : c.cx.IsObjectAtPoint ((algebraMap T Ω).comp s) (spm (algebraMap T Ω) ≫ (zγ ≫ γX.c₂) ≫ X.π) v := by
    simpa only [Category.assoc] using hv
  obtain ⟨g, hg⟩ := ((h.objAt c.cx).2.2.1 T Ω s (algebraMap T Ω) _ K.u v K.hu).1 hv'
  obtain ⟨v', g', ψ, hg', hψ, hR'⟩ := GeometricPointBaseChange.exists_isogeny_baseChange h _ s (algebraMap T Ω) _ K.u K'.u γ hγ v g hg
  rw [← Category.assoc] at hR'
  obtain ⟨θ', hθ', hrel⟩ := (hm.kerPt c a j (c.J a j hj) Ω _ _ v v' ψ p θ hj1 hj hs hR' hθ δ hδ).2 p' hC.2.2
  refine ⟨γ, ((h.basicHypotheses.atPlace₃ c.D.O c.D.I c.L c.D.g T (c.w a) (toAbelianSchemeWithAction K.u) (toAbelianSchemeWithAction K'.u) (toAbelianSchemeWithAction K.u) _ _ (pcl K.u)).2 1 γ
    ((c.J a j hj).atPlace₃ hγ).1).1, fun b => ⟨eta hg p θ b, eta hg' p' θ' b, ?_, ?_, fun y => ?_⟩⟩
  · exact read_of h hm K hs hg p θ hθ (by rw [← Category.assoc]; exact hC.1) b
  · exact read_of h hm K' hs hg' p' θ' hθ' (by rw [← Category.assoc]; exact hC.2.1) b
  · show Hom.app γ _ (bx bcPt_holds hg.1 Ω _) = bx bcPt_holds hg'.1 Ω _
    rw [app_algebraPointBaseChange bcPt_holds hg.1 hg'.1 Ω γ ψ hψ]
    congr 1
    have := LatticeKernelComposition.key p p' θ θ' ψ (Hom.id _) a b δ hrel y
    rw [Hom.id_comp, Hom.app_id] at this
    exact this

theorem gg_apply_self (a : c.ι) (δ : LocalGL₃ (c.v a)) : LatticeMultiplicationMembership.gg a δ a = δ := by
  simp only [LatticeMultiplicationMembership.gg]; rw [Pi.mulSingle_eq_same]

theorem gg_apply_of_ne (a b : c.ι) (δ : LocalGL₃ (c.v a)) (hb : b ≠ a) : LatticeMultiplicationMembership.gg a δ b = 1 := by
  simp only [LatticeMultiplicationMembership.gg]; exact Pi.mulSingle_eq_of_ne (M := fun b : c.ι => LocalGL₃ (c.v b)) hb δ

end ChainInMarking
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace OrdinaryTangentBound
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem primary_actP {X : AbelianSchemeWithAction O κ g} {w : W} {T : Type} [CommRing T] [Algebra κ T] {x : X.X.P T} (b : O)
    (h : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint X w (orderActionOnPoints X.i b x) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, ?_, ?_⟩
  · simp only [orderActionOnPoints] at *; rw [← map_nsmul, h1, map_zero]
  · rw [← IwahoriModel.OrderActionQuasiInverse.pt_mul, mul_comm, IwahoriModel.OrderActionQuasiInverse.pt_mul, h2]; simp [orderActionOnPoints]
theorem ord_bound (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) {X₀ X₁ : AbelianSchemeWithAction O κ g} (τ₀ : L.FrobeniusTwistData₃ 1 X₀ X₁) (hrk : L.HasHeightAndDimension X₀)
    (d : X₁.X.Lie) {s : ℕ} (b : Fin s → d.V) (hb : LinearIndependent κ b) (ht : ∀ i, TanIn d (L.KernelAtPlace w τ₀.V) (b i)) :
    Nat.card {x : X₁.X.P κ // L.KernelAtPlace w τ₀.V κ x} * L.l ^ s ≤ L.l ^ Rank.r := by
  have tw := K.tw O W L g κ hl
  have hV : IsLinearQuasiInvertible τ₀.V := (tw.2.2 1 X₀ X₁ τ₀).2.1
  have hFV : Hom.comp τ₀.F τ₀.V = L.mul X₁ 1 := (tw.2.2 1 X₀ X₁ τ₀).2.2.1
  obtain ⟨X₂, ⟨τ₁⟩⟩ := tw.1 1 X₁
  have hF : IsLinearQuasiInvertible τ₁.F := (tw.2.2 1 X₁ X₂ τ₁).1
  have hN : L.HasKernelDegreeAtPlace w τ₀.V Rank.r := by
    have := (((rank_calculus_of_localIsogenyCalculus K) O W L g κ hl X₀).2 hrk).2.2 w 1 X₁ τ₀
    simpa using this.2.1
  have gN := IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L X₁ w τ₀.V
  obtain ⟨n₀, -, hS₀⟩ := (K.fs κ g X₁.X d _ _ hN).1 g X₂.X τ₁.F
  have gS₀ : ((L.KernelAtPlace w τ₀.V).ker τ₁.F).IsGrp := fun T _ _ =>
    ⟨⟨(gN T).1, map_zero _⟩, fun x y hx hy => ⟨(gN T).2 x y hx.1 hy.1, by rw [map_sub, hx.2, hy.2, sub_self]⟩⟩
  obtain ⟨Y, π, π', hπl, hππ, hker⟩ := K.qt O g κ X₁ _ n₀ L.l gS₀ hS₀ L.prime.pos (fun T _ _ x hx => by
    refine ⟨?_, fun c => ⟨⟨?_, primary_actP c hx.1.2⟩, ?_⟩⟩
    · have := congrArg (fun f => Hom.app f _ x) hFV
      simp only [Hom.comp_app, hx.1.1, map_zero, pow_one, Hom.app_nsmul_id] at this
      exact this.symm
    · rw [UnitaryShimuraModels.IsogenyPointLifting.isOrderLinearHom_app hV.1, hx.1.1]; simp [orderActionOnPoints]
    · rw [UnitaryShimuraModels.IsogenyPointLifting.isOrderLinearHom_app hF.1, hx.2]; simp [orderActionOnPoints])
  have dv := K.dv O W L g κ
  have hQπ' := dv.2.2.2.1 X₁ Y π π' L.l L.prime.pos hπl hππ
  have hQπ : IsLinearQuasiInvertible π := (dv.2.2.2.1 Y X₁ π' π L.l L.prime.pos hQπ'.1.1 hQπ'.2).1
  obtain ⟨ρ, hρ⟩ := (dv.2.2.2.2.2 w X₁ Y X₀ π τ₀.V hQπ hV.1).2.2.2 1 π' (by rw [hππ]; show _ = L.l ^ 1 • _; rw [pow_one]) (fun u =>
    ((dv.2.2.2.2.2 u X₁ Y X₀ π τ₀.V hQπ hV.1).1).2 (fun T _ _ x hx => ⟨((hker T x).1 hx.1).1.1, hx.2⟩))
  have hQρ : IsLinearQuasiInvertible ρ := (dv.2.2.2.2.1 X₁ Y X₀ π ρ ρ hQπ).2.2.1 (by rw [hρ]; exact hV)
  have dg := K.dg O W L g κ w
  obtain ⟨a, ha⟩ := (dg X₁ Y Y π hQπ).1
  obtain ⟨c, hc⟩ := (dg Y X₀ X₀ ρ hQρ).1
  have hac : a + c = Rank.r := by
    have h1 := (dg X₁ Y X₀ π hQπ).2.2.1 ρ a c hQρ ha hc
    rw [hρ] at h1
    exact (dg X₁ X₀ X₀ τ₀.V hV).2.1 _ _ h1 hN
  have dz := K.dz O W L g κ hl w X₁ X₂ τ₁ d
  have hDv : L.DividesAtPlace w τ₁.F τ₁.F := ((dv.2.2.2.2.2 w X₁ X₂ X₂ τ₁.F τ₁.F hF hF.1).1).2 (fun _ _ _ _ h => h)
  have hTF := (dz.2.1 X₂ τ₁.F hF.1).2.1 hDv
  have hs : L.l ^ s ≤ L.l ^ a := by
    refine DerivedPatching.tangent_lowerBound_holds κ L.l g (L.l ^ a) s X₁.X d (L.KernelAtPlace w π) b L.prime hl
      (IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L X₁ w π) ha hb (fun i h => ?_)
    have hv := ht i
    have hmem : b i ∈ L.TangentKernelAt w X₁ d τ₁.F := by
      rw [hTF]; exact (Submodule.mem_inf.1 (((dz.2.1 X₀ τ₀.V hV.1).1 (b i)).2 hv)).1
    have hFk := ((dz.2.1 X₂ τ₁.F hF.1).1 (b i)).1 hmem h
    exact ⟨(hker _ _).2 ⟨hv h, hFk.1⟩, (hv h).2⟩
  obtain ⟨dY⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y.X).1
  have fsY := K.fs κ g Y.X dY _ _ hc
  have := fsY.2.1
  have hinj : Nat.card {x : X₁.X.P κ // L.KernelAtPlace w τ₀.V κ x} ≤ Nat.card {y : Y.X.P κ // L.KernelAtPlace w ρ κ y} := by
    refine Nat.card_le_card_of_injective (fun x => ⟨Hom.app π _ x.1, ?_, IwahoriModel.EtaleTwistKernel.primaryAt_hom_apply L hQπ.1 x.2.2⟩) ?_
    · rw [← Hom.comp_app, hρ]; exact x.2.1
    · intro x y hxy
      have h0 : Hom.app π _ (x.1 - y.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
      have h1 := ((hker κ _).1 h0).2
      exact Subtype.ext (sub_eq_zero.1 (IwahoriModel.EtaleTwistKernel.frob_inj τ₁ h1))
  calc Nat.card {x : X₁.X.P κ // L.KernelAtPlace w τ₀.V κ x} * L.l ^ s ≤ L.l ^ c * L.l ^ a :=
        Nat.mul_le_mul (hinj.trans fsY.2.2.1) hs
    _ = L.l ^ Rank.r := by rw [← pow_add, add_comm, hac]
end
end OrdinaryTangentBound
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
namespace TangentGeneratorBound
open SpecialFibreTangentEquiv DualNumberIdealAndGroupGenerators
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem primary_points_map {X : AbelianSchemeWithAction O κ g} {w : W} {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B]
    (f : A →ₐ[κ] B) {y : X.X.P A} (h : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (P.map X.X f y) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, by rw [← map_nsmul, h1, map_zero], ?_⟩
  simp only [orderActionOnPoints] at h2 ⊢
  rw [TangentAnnihilationCoordinates.app_map, h2, map_zero]
theorem kernelAt_map {X : AbelianSchemeWithAction O κ g} {Z : AbS κ g} (V : Hom X.X Z) (w : W) {A B : Type} [CommRing A] [Algebra κ A]
    [CommRing B] [Algebra κ B] (f : A →ₐ[κ] B) {y : X.X.P A} (h : L.KernelAtPlace w V A y) : L.KernelAtPlace w V B (P.map X.X f y) :=
  ⟨by rw [TangentAnnihilationCoordinates.app_map, h.1, map_zero], primary_points_map f h.2⟩
theorem kill_l (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) (w : W) {X₀ X₁ : AbelianSchemeWithAction O κ g} (τ₀ : L.FrobeniusTwistData₃ 1 X₀ X₁) {T : Type} [CommRing T]
    [Algebra κ T] {x : X₁.X.P T} (hx : L.KernelAtPlace w τ₀.V T x) : L.l • x = 0 := by
  have hFV : Hom.comp τ₀.F τ₀.V = L.mul X₁ 1 := ((K.tw O W L g κ hl).2.2 1 X₀ X₁ τ₀).2.2.1
  have := congrArg (fun f => Hom.app f _ x) hFV
  simp only [Hom.comp_app, hx.1, map_zero, pow_one, Hom.app_nsmul_id] at this
  exact this.symm
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
variable (L) in
def ptS {Y : AbelianSchemeWithAction O κ g} {Z : AbS κ g} (V : Hom Y.X Z) (w : W) : AddSubgroup (Y.X.P κ) where
  carrier := {y | L.KernelAtPlace w V κ y}
  zero_mem' := ((IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L Y w V) κ).1
  add_mem' {x y} hx hy := by
    have h0 := (IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L Y w V) κ
    have := h0.2 x (0 - y) hx (h0.2 0 y h0.1 hy)
    rwa [zero_sub, sub_neg_eq_add] at this
  neg_mem' {x} hx := by
    have h0 := (IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L Y w V) κ
    have := h0.2 0 x h0.1 hx
    rwa [zero_sub] at this
theorem mem_ptS {Y : AbelianSchemeWithAction O κ g} {Z : AbS κ g} (V : Hom Y.X Z) (w : W) (y : Y.X.P κ) :
    y ∈ ptS L V w ↔ L.KernelAtPlace w V κ y := Iff.rfl
variable (L) in
def kernelTangentSubmodule {Y : AbelianSchemeWithAction O κ g} {Z : AbS κ g} (V : Hom Y.X Z) (w : W) (d : Y.X.Lie) : Submodule κ d.V where
  carrier := {v | TanIn d (L.KernelAtPlace w V) v}
  zero_mem' := by
    intro h
    have h0 := (IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L Y w V) (DualNumber κ)
    rw [TensorProduct.tmul_zero, map_zero]; exact h0.1
  add_mem' {x y} hx hy := by
    intro h
    have h0 := (IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L Y w V) (DualNumber κ)
    have := h0.2 _ (0 - _) (hx h) (h0.2 0 _ h0.1 (hy h))
    rw [zero_sub, sub_neg_eq_add] at this
    rw [TensorProduct.tmul_add, map_add]; exact this
  smul_mem' c v hv := by
    intro _
    show L.KernelAtPlace w V _ (tv d (c • v))
    rw [← tangentPoint_smul]
    exact kernelAt_map V w (scale₃ c) (hv dualNumberEpsIdeal_mul_self)
theorem mem_kernelTangentSubmodule {Y : AbelianSchemeWithAction O κ g} {Z : AbS κ g} (V : Hom Y.X Z) (w : W) (d : Y.X.Lie) (v : d.V) :
    v ∈ kernelTangentSubmodule L V w d ↔ TanIn d (L.KernelAtPlace w V) v := Iff.rfl
end
section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
  {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
theorem gen_bound (K : LocalIsogenyCalculus) (hl : (L.l : κ) = 0) {X : AbelianSchemeWithAction O (TrivSqZeroExt κ M) g} (D : SquareZeroDeformation L X) (w : W)
    (hrk : L.HasHeightAndDimension D.X₀) : ∃ G : List (D.X₀'.X.P (DualNumber κ)), G.length ≤ Rank.r ∧ (∀ x₁ ∈ G, L.KernelAtPlace w D.τ₀.V _ x₁) ∧
      ∀ I : Ideal (TrivSqZeroExt κ M), (∀ x₁ ∈ G, ∀ (A : Type) [CommRing A] [Algebra (TrivSqZeroExt κ M) A]
        [Algebra κ A] [IsScalarTower κ (TrivSqZeroExt κ M) A] (x : D.X'.X.P A) (ψ : DualNumber κ →ₐ[κ] A),
        I ≤ RingHom.ker (algebraMap _ A) → (P.map D.X₀'.X ψ x₁).1 = x.1 ≫ D.k → Hom.app D.τ.V _ x = 0) →
      D.KillsTangentKernel w I := by
  obtain ⟨d⟩ := (UnitaryShimuraModels.lieEx_holds κ g D.X₀'.X).1
  have hN : L.HasKernelDegreeAtPlace w D.τ₀.V Rank.r := by
    have := (((rank_calculus_of_localIsogenyCalculus K) O W L g κ hl D.X₀).2 hrk).2.2 w 1 D.X₀' D.τ₀
    simpa using this.2.1
  have fs := K.fs κ g D.X₀'.X d _ _ hN
  have : Finite (ptS L D.τ₀.V w) := fs.2.1
  haveI : Fact L.l.Prime := ⟨L.prime⟩
  have hk : ∀ h : ptS L D.τ₀.V w, L.l • h = 0 := fun h => Subtype.ext (by
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact kill_l K hl w D.τ₀ h.2)
  obtain ⟨e, bH, hcard, hgen⟩ := gens_ex L.l (ptS L D.τ₀.V w) hk
  let bT := Module.finBasis κ (kernelTangentSubmodule L D.τ₀.V w d)
  have hli : LinearIndependent κ (fun i => (bT i : d.V)) :=
    bT.linearIndependent.map' (kernelTangentSubmodule L D.τ₀.V w d).subtype (Submodule.ker_subtype _)
  have hob := OrdinaryTangentBound.ord_bound K hl w D.τ₀ hrk d _ hli (fun i => (bT i).2)
  have hes : e + Module.finrank κ (kernelTangentSubmodule L D.τ₀.V w d) ≤ Rank.r := by
    have h2 : L.l ^ (e + Module.finrank κ (kernelTangentSubmodule L D.τ₀.V w d)) ≤ L.l ^ Rank.r := by
      rw [pow_add, ← hcard]; exact hob
    exact (Nat.pow_le_pow_iff_right L.prime.one_lt).1 h2
  refine ⟨List.ofFn (fun i => P.map D.X₀'.X (iota κ) (bH i : D.X₀'.X.P κ)) ++
    List.ofFn (fun j => tv d (bT j : d.V)), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_ofFn]; exact hes
  · intro x₁ hx
    rw [List.mem_append, List.mem_ofFn, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact kernelAt_map _ w (iota κ) (bH i).2
    · exact (mem_kernelTangentSubmodule _ w d _).1 (bT j).2 dualNumberEpsIdeal_mul_self
  · intro I hG
    have hS : ∀ x₁ ∈ List.ofFn (fun i => P.map D.X₀'.X (iota κ) (bH i : D.X₀'.X.P κ)) ++
        List.ofFn (fun j => tv d (bT j : d.V)), x₁ ∈ gdS D I :=
      fun x₁ hx => (cond_iff D I x₁).1 (fun A _ _ _ _ x ψ hI hx' => hG x₁ hx A x ψ hI hx')
    have hc : ∀ y : ptS L D.τ₀.V w, P.map D.X₀'.X (iota κ) (y : D.X₀'.X.P κ) ∈ gdS D I := by
      let S' : AddSubgroup (ptS L D.τ₀.V w) :=
        { carrier := {y | P.map D.X₀'.X (iota κ) (y : D.X₀'.X.P κ) ∈ gdS D I}
          zero_mem' := by
            show P.map D.X₀'.X (iota κ) 0 ∈ gdS D I
            rw [map_zero]; exact (gdS D I).zero_mem
          add_mem' := fun {y y'} hy hy' => by
            show P.map D.X₀'.X (iota κ) ((y : D.X₀'.X.P κ) + y') ∈ gdS D I
            rw [map_add]; exact (gdS D I).add_mem hy hy'
          neg_mem' := fun {y} hy => by
            show P.map D.X₀'.X (iota κ) (-(y : D.X₀'.X.P κ)) ∈ gdS D I
            rw [map_neg]; exact (gdS D I).neg_mem hy }
      exact hgen S' (fun i => hS _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩)))
    have ht : ∀ v ∈ kernelTangentSubmodule L D.τ₀.V w d, tv d v ∈ gdS D I := by
      let T' : Submodule κ (kernelTangentSubmodule L D.τ₀.V w d) :=
        { carrier := {v | tv d (v : d.V) ∈ gdS D I}
          zero_mem' := by
            show tv d 0 ∈ gdS D I
            rw [tangentPoint_zero]; exact (gdS D I).zero_mem
          add_mem' := fun {v v'} hv hv' => by
            show tv d ((v : d.V) + v') ∈ gdS D I
            rw [tangentPoint_add]; exact (gdS D I).add_mem hv hv'
          smul_mem' := fun c v hv => by
            show tv d (c • (v : d.V)) ∈ gdS D I
            rw [← tangentPoint_smul]; exact isCompatibleDualPoint_map D I hv _ }
      have htop : T' = ⊤ := by
        rw [eq_top_iff, ← bT.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hS _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))
      intro v hv
      have : (⟨v, hv⟩ : kernelTangentSubmodule L D.τ₀.V w d) ∈ T' := htop ▸ Submodule.mem_top
      exact this
    intro A _ _ _ _ x x₁ ψ hI hx hK
    obtain ⟨v, hv⟩ := decomp d x₁
    have hy : L.KernelAtPlace w D.τ₀.V κ (P.map D.X₀'.X (proj κ) x₁) := kernelAt_map _ w (proj κ) hK
    have hvT : v ∈ kernelTangentSubmodule L D.τ₀.V w d := by
      rw [mem_kernelTangentSubmodule]; intro h
      have e1 : tv d v = x₁ - P.map D.X₀'.X (iota κ) (P.map D.X₀'.X (proj κ) x₁) := eq_sub_of_add_eq' hv.symm
      have := ((IwahoriModel.AdelicLattices.LevelSubgroupIntegrality.isGrp_kernelAt_over_field L D.X₀' w D.τ₀.V) (DualNumber κ)).2 _ _ hK (kernelAt_map _ w (iota κ) hy)
      rw [← e1] at this; exact this
    have hmem := (gdS D I).add_mem (hc ⟨_, hy⟩) (ht v hvT)
    rw [← hv] at hmem
    have hC := (cond_iff D I x₁).2 hmem
    exact hC A x ψ hI hx
end
end TangentGeneratorBound
end UnitaryVanishing
end
end
