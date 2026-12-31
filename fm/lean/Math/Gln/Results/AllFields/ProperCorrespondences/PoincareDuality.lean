import Gln.Results.AllFields.ProperCorrespondences.CupProductPairing
import Gln.Results.Clauses.Motives.Correspondences.ChowUnconditionalSteps
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.RetractionUniqueness
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.FiniteLevelRetraction
import Gln.Results.Clauses.Schemes.Modifications.OpenInSmoothProjective
import Gln.Results.Clauses.EtaleCohomology.Mixed.OpenClosedFunctors
import Gln.Results.Clauses.EtaleCohomology.Mixed.RelativeCohomologyFunctoriality
import Gln.Results.Clauses.EtaleCohomology.Mixed.Semipurity
import Gln.Results.Clauses.EtaleCohomology.Mixed.BaseChange

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct pull pullInt rat one oneInt component)
open Chow.Key (rt exists_rt_eq_smul map_padicInt_smul₂ rt_pullInt_eq_pull pow_ne)
open Chow.Duality (range_component component_cover)
open Proper (IsSmoothProper)

namespace Pairing

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ} {T V X Y : Scheme.{0}}

theorem components {f : X ⟶ Spec (.of Qb)} (hf : IsSmoothProper d f) (C : irreducibleComponents X) : IsOpenImmersion (component C) := by
  have := hf.1
  have := hf.2
  have := SmoothOfRelativeDimension.smooth d f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  have : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents
  have := Chow.Sheets.isOpenImmersion C (O := ⊤) fun x _ => PerfectRingCohomology.T.stalk_dom f x
  exact (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion (Scheme.topIso _).hom _).1 this

theorem isOpen {C : irreducibleComponents X} (op : IsOpenImmersion (component C)) : IsOpen C.1 :=
  range_component C ▸ (component C).isOpenEmbedding.isOpen_range

theorem small {f : X ⟶ Spec (.of Qb)} (hf : IsSmoothProper d f) (W : X.Opens) (h : Dense (W : Set X)) : Mixed.IsSmall f (W : Set X)ᶜ d := by
  intro Ω _ _ x hx pre mem
  obtain ⟨C, m⟩ := Chow.Sheets.exists_mem (x (IsLocalRing.closedPoint Ω))
  have op := components hf C
  have := hf.1
  have sm : SmoothOfRelativeDimension (0 + d) (component C ≫ f) := inferInstance
  rw [zero_add] at sm
  obtain ⟨z, z₁, z₂⟩ := h.inter_open_nonempty _ (isOpen op) ⟨_, m⟩
  obtain ⟨z, rfl⟩ := (range_component C).ge z₁
  exact (Mixed.baseChange_laws.restrict f (component C) (W : Set X)ᶜ d).1
    (Mixed.baseChange_laws.small (component C ≫ f) d (component C ⁻¹ᵁ W) (Chow.Sheets.isIntegral C) sm ⟨z, z₂⟩) Ω x hx pre ⟨mem, (range_component C).ge m⟩

theorem component_eq {π : Y ⟶ X} (hπ : IsModification π) (op : ∀ C : irreducibleComponents Y, IsOpenImmersion (component C)) {C : irreducibleComponents X} (o : IsOpen C.1)
    {A B : irreducibleComponents Y} {a b : Y} (ha : a ∈ A.1) (hb : b ∈ B.1) (ha' : π a ∈ C.1) (hb' : π b ∈ C.1) : A = B := by
  obtain ⟨W, -, dense, iso⟩ := hπ
  have : IsOpenImmersion ((π ⁻¹ᵁ W).ι ≫ π) := by
    rw [← morphismRestrict_ι]
    infer_instance
  have emb := ((π ⁻¹ᵁ W).ι ≫ π).isOpenEmbedding
  have k (A : irreducibleComponents Y) : IsOpen (((π ⁻¹ᵁ W).ι ≫ π) '' ((π ⁻¹ᵁ W).ι ⁻¹' A.1)) :=
    emb.isOpenMap _ ((isOpen (op A)).preimage (π ⁻¹ᵁ W).ι.continuous)
  have ne (A : irreducibleComponents Y) (a) (ha : a ∈ A.1) (ha' : π a ∈ C.1) : (C.1 ∩ ((π ⁻¹ᵁ W).ι ≫ π) '' ((π ⁻¹ᵁ W).ι ⁻¹' A.1)).Nonempty := by
    obtain ⟨z, ⟨z₁, z₂⟩, z₃⟩ := dense.inter_open_nonempty _ ((isOpen (op A)).inter (o.preimage π.continuous)) ⟨a, ha, ha'⟩
    exact ⟨π z, z₂, ⟨z, z₃⟩, z₁, rfl⟩
  obtain ⟨_, -, ⟨z, hz, rfl⟩, z', hz', e⟩ := C.2.1.2 _ _ (k A) (k B) (ne A a ha ha') (ne B b hb hb')
  obtain rfl := emb.injective e
  exact (component_cover op _).unique ((range_component A).ge hz) ((range_component B).ge hz')

variable (ℓ) in
def unit (c : V ⟶ X) : H ℓ X 0 := rat (EtaleCohomologyTheory.adicTrace c 0 (oneInt ℓ V))

theorem unit_inside (t : T ⟶ Spec (.of Qb)) [LocallyOfFiniteType t] (c : V ⟶ X) [IsOpenImmersion c] [IsClosedImmersion c] (b : T ⟶ X)
    (h : Set.range b ⊆ Set.range c) : pull b 0 (unit ℓ c) = one ℓ T := by
  have S := Chow.st_cup ℓ
  have w := IsOpenImmersion.lift_fac c b h
  have e : pullInt b 0 (EtaleCohomologyTheory.adicTrace c 0 (oneInt ℓ V)) = ∑ _k : Unit, pullInt (IsOpenImmersion.lift c b h) 0 (oneInt ℓ V) :=
    EtaleCohomologyTheory.adicPullback_trace (l := ℓ) t c b Unit (fun _ => IsOpenImmersion.lift c b h) (fun _ => w)
      (fun p x _ e => ⟨(), (cancel_mono c).1 (by rw [Category.assoc, w, e]), fun _ _ => rfl⟩) 0 _
  rw [unit, S.rat_pull, e, Fintype.sum_unique, ← S.rat_pull]
  exact S.pull_one _

theorem unit_outside (t : T ⟶ Spec (.of Qb)) [LocallyOfFiniteType t] (c : V ⟶ X) [IsOpenImmersion c] [IsClosedImmersion c] (b : T ⟶ X)
    (h : ∀ p, b p ∉ Set.range c) : pull b 0 (unit ℓ c) = 0 := by
  have S := Chow.st_cup ℓ
  have e : pullInt b 0 (EtaleCohomologyTheory.adicTrace c 0 (oneInt ℓ V)) = ∑ k : Empty, pullInt (k.elim : T ⟶ V) 0 (oneInt ℓ V) :=
    EtaleCohomologyTheory.adicPullback_trace (l := ℓ) t c b Empty (fun k => k.elim) (fun k => k.elim) (fun p x _ e => by
      have pt : UnitarySimilitudeShimura.Sp Qb := IsLocalRing.closedPoint Qb
      refine (h (p pt) ⟨x pt, ?_⟩).elim
      rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]) 0 _
  rw [unit, S.rat_pull, e, Fintype.sum_empty, Chow.Duality.rat_zero S]

attribute [local irreducible] EtaleCohomologyTheory.W

theorem injective {f : X ⟶ Spec (.of Qb)} (hf : IsSmoothProper d f) {π : Y ⟶ X} (var : IsVariety d (π ≫ f)) (hπ : IsModification π) {i : ℕ} (x : H ℓ X i)
    (hx : pull π i x = 0) : x = 0 := by
  have C := Chow.st_cup ℓ
  have := hf.1
  have := hf.2
  have := var.isProper
  have : IsProper π := .of_comp π f
  have : EtaleCohomologyTheory.IsQuasiCompactSeparated (UnitarySimilitudeShimura.Sp Qb) := ⟨inferInstance, inferInstance⟩
  have : EtaleCohomologyTheory.IsQuasiCompactSeparated X := EtaleCohomologyTheory.IsQuasiCompactSeparated.of_hom f
  obtain ⟨W, d₁, d₂, iso⟩ := hπ
  have L := Proper.level (Proper.unique Mixed.subs (Mixed.hrs Mixed.subs) Mixed.baseChange_laws (Mixed.semi Mixed.baseChange_laws (Mixed.semiAffine Mixed.baseChange_laws))) ℓ Qb EtaleCohomologyTheory.natCast_Qb_ne_zero f d π W
    ⟨SchemeModifications.isRelProj var (𝟙 Y) π (Category.id_comp _), iso, small hf W d₁, small ⟨var.1, var.isProper⟩ _ d₂⟩ i
  have inj (y : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i) (hy : pullInt π i y = 0) : y = 0 := Subtype.ext (funext fun n => by
    obtain ⟨r, hr, -⟩ := L n
    have e : EtaleCohomologyTheory.ConstantSheafCohomology.pull π (EtaleCohomologyTheory.Zn ℓ n) i (y.1 n) = 0 := (EtaleCohomologyTheory.IntegralAdicCohomology.pull_apply π i n y).symm.trans (congrArg (fun z : EtaleCohomologyTheory.IntegralAdicCohomology ℓ Y i => z.1 n) hy)
    exact (hr _).symm.trans ((congrArg r e).trans r.map_zero))
  obtain ⟨c, c0, x₀, e⟩ := exists_rt_eq_smul C x
  obtain ⟨m, hm⟩ := C.rat_eq (pullInt π i x₀) 0 (show rt C _ = rt C _ by rw [rt_pullInt_eq_pull, e, map_smul, hx, smul_zero, map_zero])
  have k := congrArg (rt C) (inj ((ℓ : ℤ_[ℓ]) ^ m • x₀) (by rw [map_smul, hm, smul_zero]))
  rw [map_padicInt_smul₂, e, map_zero, smul_smul] at k
  exact (smul_eq_zero.1 k).resolve_left (mul_ne_zero (PadicInt.coe_ne_zero.2 (pow_ne m)) (PadicInt.coe_ne_zero.2 c0))

attribute [local irreducible] adicCupProduct Chow.trace Chow.primeTrace unit

theorem cut (a : T ⟶ Y) (π : Y ⟶ X) {i j k : ℕ} (h : i + j = k) (x : H ℓ X i) (y : H ℓ X j) (ε : H ℓ X 0) :
    (pull (a ≫ π) 0 ε = one ℓ T → pull a k (pull π k (adicCupProduct k h x (adicCupProduct j (zero_add j) ε y))) = pull a k (pull π k (adicCupProduct k h x y))) ∧
      (pull (a ≫ π) 0 ε = 0 → pull a k (pull π k (adicCupProduct k h x (adicCupProduct j (zero_add j) ε y))) = 0) := by
  have S := Chow.st_cup ℓ
  have key (y) : pull a k (pull π k (adicCupProduct k h x y)) = adicCupProduct k h (pull (a ≫ π) i x) (pull (a ≫ π) j y) :=
    (Chow.Duality.pull_comp a π k _).symm.trans (S.pull_cup _ h x y)
  have e := S.pull_cup (a ≫ π) (zero_add j) ε y
  refine ⟨fun h₁ => ?_, fun h₀ => ?_⟩
  · rw [h₁, S.one_cup] at e
    exact (key _).trans ((congrArg _ e).trans (key y).symm)
  · rw [h₀, LinearMap.map_zero, LinearMap.zero_apply] at e
    exact (key _).trans ((congrArg _ e).trans (LinearMap.map_zero _))

theorem nondeg {f : X ⟶ Spec (.of Qb)} (hf : IsSmoothProper d f) {π : Y ⟶ X} (var : IsVariety d (π ≫ f)) (hπ : IsModification π) {i j : ℕ} (h : i + j = 2 * d)
    (x : H ℓ X i) (hx : ∀ y, Chow.trace ℓ d (π ≫ f) (pull π _ (adicCupProduct _ h x y)) = 0) : x = 0 := by
  have S := Chow.st_cup ℓ
  obtain ⟨fin, pr, op, -⟩ := (Chow.st_sheets Qb d Y).2 _ (Chow.Duality.isPure var)
  replace op := op var.1
  have := Fintype.ofFinite (irreducibleComponents Y)
  have := var.isProper
  refine Levels.cup_nondeg hf h x fun y => injective hf var hπ _ (Chow.Duality.eq_zero_of_parts S _ op (component_cover op) _ fun A => ?_)
  refine ((Chow.Leaves.prime Qb ℓ Chow.Duality.cast_ne d _).1 _ (pr A)).2.2.1.1 ?_
  obtain ⟨a, ha⟩ := A.2.1.nonempty
  obtain ⟨C, ha'⟩ := Chow.Sheets.exists_mem (π a)
  have oc := components hf C
  have inside : pull (component A ≫ π) 0 (unit ℓ (component C)) = one ℓ _ := unit_inside (component A ≫ π ≫ f) _ _ (by
    rintro _ ⟨p, rfl⟩
    rw [range_component]
    exact A.2.1.isConnected.isPreconnected.subset_isClopen
      (IsClopen.preimage ⟨isClosed_of_mem_irreducibleComponents _ C.2, isOpen oc⟩ π.continuous) ⟨a, ha, ha'⟩ ((range_component A).le ⟨p, rfl⟩))
  have outside (B : irreducibleComponents Y) (ne : B ≠ A) : pull (component B ≫ π) 0 (unit ℓ (component C)) = 0 :=
    unit_outside (component B ≫ π ≫ f) _ _ fun p m => ne (component_eq hπ op (isOpen oc) ((range_component B).le ⟨p, rfl⟩) ha ((range_component C).le m) ha')
  have e := (Chow.Duality.trace_single (π ≫ f) _ A fun B ne => (cut _ π h x y _).2 (outside B ne)).symm.trans (hx _)
  exact ((congrArg _ ((cut _ π h x y _).1 inside)).symm.trans e).trans (LinearMap.map_zero _).symm

end Pairing

theorem perfect : St_Geo → St_Trace → St_Perfect := fun geo tr ℓ _ d X f hf => by
  refine ⟨Levels.allFin hf, Levels.finite hf, Levels.subsingleton hf, fun i j h x hx => ?_⟩
  have pure := (geo.pure f d).2 hf
  obtain ⟨Y, π, var, hπ⟩ := geo.cover Qb f d pure
  have e := tr ℓ d X f pure Y π (Chow.Duality.isPure var) hπ
  exact Pairing.nondeg hf var hπ h x fun y => (LinearMap.congr_fun e _).symm.trans (hx y)

end MainClauses.ArithmeticGeometry.ProperChow
