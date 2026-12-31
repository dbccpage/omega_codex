import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.MinimalModels
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Reciprocity.RegularWeight.Algebra.Patching.NilpotentTwist
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open IsLocalRing

noncomputable section
namespace NormFunctor.IdealFunctionSpaces
section fn
variable {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] {𝔟 : Ideal T}

theorem ex_sum (F : Finset T) {x : N} (hx : x ∈ (Ideal.span (F : Set T) • ⊤ : Submodule T N)) :
    ∃ c : T → N, x = ∑ g ∈ F, g • c g := by
  classical
  induction hx using Submodule.smul_induction_on' with
  | smul r hr n _ =>
    obtain ⟨b, _, rfl⟩ := Submodule.mem_span_finset.1 hr
    refine ⟨fun g => b g • n, ?_⟩
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [smul_smul, mul_comm]
  | add x _ y _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by simp [smul_add, Finset.sum_add_distrib]⟩

theorem fn_mem {Y : Type} (h : 𝔟.FG) {f : Y → N} (hf : ∀ y, f y ∈ (𝔟 • ⊤ : Submodule T N)) :
    f ∈ (𝔟 • ⊤ : Submodule T (Y → N)) := by
  obtain ⟨F, rfl⟩ := h
  choose c hc using fun y => ex_sum F (hf y)
  have e : f = ∑ g ∈ F, g • (fun y => c y g) := by
    ext y
    rw [hc y]
    simp [Finset.sum_apply]
  rw [e]
  exact sum_mem fun g hg => Submodule.smul_mem_smul (Ideal.subset_span hg) trivial

theorem lin_mem {X X' : Type} [AddCommGroup X] [Module T X] [AddCommGroup X'] [Module T X'] (φ : X →ₗ[T] X')
    {x : X} (hx : x ∈ (𝔟 • ⊤ : Submodule T X)) : φ x ∈ (𝔟 • ⊤ : Submodule T X') := by
  induction hx using Submodule.smul_induction_on' with
  | smul r hr n _ => rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
  | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

theorem ev_mem {Y : Type} {f : Y → N} (hf : f ∈ (𝔟 • ⊤ : Submodule T (Y → N))) (y : Y) :
    f y ∈ (𝔟 • ⊤ : Submodule T N) :=
  lin_mem (LinearMap.proj y) hf

def piQuotientIdealEquiv (h : 𝔟.FG) (Y N : Type) [AddCommGroup N] [Module T N] :
    ((Y → N) ⧸ (𝔟 • ⊤ : Submodule T (Y → N))) ≃ₗ[T] (Y → N ⧸ (𝔟 • ⊤ : Submodule T N)) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ _ (((𝔟 • ⊤ : Submodule T N).mkQ).compLeft Y) fun f hf => by
      rw [LinearMap.mem_ker]
      ext y
      exact (Submodule.Quotient.mk_eq_zero _).2 (ev_mem hf y))
    ⟨fun p q => by
      induction p using Submodule.Quotient.induction_on with | _ f =>
      induction q using Submodule.Quotient.induction_on with | _ g =>
      intro e
      refine (Submodule.Quotient.eq _).2 (fn_mem h fun y => ?_)
      exact (Submodule.Quotient.eq _).1 (congr_fun e y),
    fun q => by
      choose f hf using fun y => Submodule.Quotient.mk_surjective _ (q y)
      exact ⟨Submodule.Quotient.mk f, funext hf⟩⟩

theorem piQuotientIdealEquiv_mk (h : 𝔟.FG) {Y : Type} (f : Y → N) (y : Y) :
    piQuotientIdealEquiv h Y N (Submodule.Quotient.mk f) y = Submodule.Quotient.mk (f y) := rfl
end fn

section free
variable {B T X κ : Type} [CommRing B] [IsLocalRing B] [Finite B] [CommRing T] [AddCommGroup X] [Module T X]

theorem nil_max : ∃ r, maximalIdeal B ^ r = ⊥ := by
  have : IsArtinianRing B := inferInstance
  obtain ⟨r, hr⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hr
  exact ⟨r, hr⟩

theorem pi_free (ι : Type) : Module.Free B (ι → B) := by
  have : Module.Flat B (ι → B) := Module.Flat.iff_forall_isTrivialRelation.2 fun {l f x} e =>
    DerivedPatching.MinimalModelAnnihilator.pi_triv e
  obtain ⟨r, hr⟩ := nil_max (B := B)
  exact DerivedPatching.MinimalModelAnnihilator.free_of_nil hr

theorem fr_fn (s : B →+* T) (Y : Type) (u : X ≃+ (κ → B)) (hu : ∀ b v, u (s b • v) = b • u v) :
    ∃ (ι : Type) (u' : (Y → X) ≃+ (ι →₀ B)), ∀ b v, u' (s b • v) = b • u' v := by
  have := pi_free (B := B) (Y × κ)
  let e : (Y → X) ≃+ (Y × κ → B) :=
    (AddEquiv.piCongrRight fun _ => u).trans (LinearEquiv.curry B B Y κ).symm.toAddEquiv
  have he : ∀ b v, e (s b • v) = b • e v := fun b v => by
    ext ⟨y, k⟩
    exact congr_fun (hu b (v y)) k
  refine ⟨_, e.trans (Module.Free.chooseBasis B (Y × κ → B)).repr.toAddEquiv, fun b v => ?_⟩
  simp only [AddEquiv.trans_apply, he]
  exact (Module.Free.chooseBasis B (Y × κ → B)).repr.map_smul b (e v)
end free
end NormFunctor.IdealFunctionSpaces
end
end
section

open IsLocalRing NormFunctor.IdealFunctionSpaces

noncomputable section
namespace NormFunctor.CochainInclusion
section dif
variable {T T' Γ N N' Q : Type} [CommRing T] [CommRing T'] [Group Γ] [AddCommGroup N] [Module T N]
  [AddCommGroup N'] [Module T' N'] [AddCommGroup Q]

theorem d_app (ρ : Representation T Γ N) (j : ℕ) (v : (Fin j → Γ) → N) (g : Fin (j + 1) → Γ) :
    ((inhomogeneousCochainComplex ρ).d j v : (Fin (j + 1) → Γ) → N) g = ρ (g 0) (v fun i => g i.succ) +
      ∑ i : Fin (j + 1), (-1 : T) ^ ((i : ℕ) + 1) • v (Fin.contractNth i (· * ·) g) := by
  show ((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d j (j + 1)).hom v g = _
  rw [groupCohomology.inhomogeneousCochains.d_def]; rfl

theorem sgn_map (φ : N →+ Q) (k : ℕ) (x : N) : φ ((-1 : T) ^ k • x) = ((-1 : ℤ) ^ k) • φ x := by
  have : (-1 : T) ^ k • x = ((-1 : ℤ) ^ k) • x := by
    rw [← Int.cast_smul_eq_zsmul T]
    simp
  rw [this, map_zsmul]

theorem d_rel (ρ : Representation T Γ N) (ρ' : Representation T' Γ N') (φ : N →+ Q) (ψ : N' →+ Q)
    (h : ∀ γ x x', φ x = ψ x' → φ (ρ γ x) = ψ (ρ' γ x')) (j : ℕ) (v : (Fin j → Γ) → N)
    (v' : (Fin j → Γ) → N') (hv : ∀ y, φ (v y) = ψ (v' y)) (g : Fin (j + 1) → Γ) :
    φ (((inhomogeneousCochainComplex ρ).d j v : (Fin (j + 1) → Γ) → N) g) = ψ (((inhomogeneousCochainComplex ρ').d j v' : (Fin (j + 1) → Γ) → N') g) := by
  rw [d_app, d_app, map_add, map_add, h _ _ _ (hv _), map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sgn_map, sgn_map, hv]
end dif

section lev
variable {A R 𝕋 ι W Γ : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Group Γ] {a : A →+* 𝕋} {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ}
  (L : IwahoriLevelModule A R 𝕋 ι W Γ a α M δ) (Y : Type)

omit [CommRing A] in
theorem diamondAugmentationIdeal_fg : (diamondAugmentationIdeal δ).FG := Submodule.fg_span (Set.finite_range _)

theorem norm_fg : (ratioNormIdeal M δ).FG :=
  Submodule.fg_span ((Set.finite_range fun p : ι × ι =>
    ∑ i ∈ Finset.range M, ((δ p.1 * (δ p.2)⁻¹ : Rˣ) : R) ^ i).subset (by
      rintro x ⟨l, l', rfl⟩
      exact ⟨(l, l'), rfl⟩))

theorem ideal_fg [Finite A] (𝔠 : Ideal A) : 𝔠.FG :=
  ⟨(Set.toFinite (𝔠 : Set A)).toFinset, by simp⟩

def inclusionOnFunctions : (Y → L.M₀) →+ ((Y → L.M₁) ⧸ (diamondAugmentationIdeal δ • ⊤ : Submodule R (Y → L.M₁))) :=
  (piQuotientIdealEquiv diamondAugmentationIdeal_fg Y L.M₁).symm.toLinearMap.toAddMonoidHom.comp (L.inc.compLeft Y)

theorem piQuotientIdealEquiv_inclusionOnFunctions (f : Y → L.M₀) (y : Y) : piQuotientIdealEquiv diamondAugmentationIdeal_fg Y L.M₁ (inclusionOnFunctions L Y f) y = L.inc (f y) := by
  simp [inclusionOnFunctions]

variable {Y}

theorem inc_apply_eq_mk_of_inclusionOnFunctions_eq {f : Y → L.M₀} {x : Y → L.M₁} (h : inclusionOnFunctions L Y f = Submodule.Quotient.mk x) (y : Y) :
    L.inc (f y) = Submodule.Quotient.mk (x y) := by
  rw [← piQuotientIdealEquiv_inclusionOnFunctions, h, piQuotientIdealEquiv_mk]

theorem inclusionOnFunctions_d (j : ℕ) (f : (Fin j → Γ) → L.M₀) (x : (Fin j → Γ) → L.M₁)
    (h : inclusionOnFunctions L _ f = Submodule.Quotient.mk x) :
    inclusionOnFunctions L (Fin (j + 1) → Γ) ((inhomogeneousCochainComplex L.ρ₀).d j f) = Submodule.Quotient.mk ((inhomogeneousCochainComplex L.ρ₁).d j x) := by
  apply (piQuotientIdealEquiv diamondAugmentationIdeal_fg (Fin (j + 1) → Γ) L.M₁).injective
  funext g
  exact (piQuotientIdealEquiv_inclusionOnFunctions L _ _ g).trans ((d_rel L.ρ₀ L.ρ₁ L.inc ((diamondAugmentationIdeal δ • ⊤ : Submodule R L.M₁).mkQ.toAddMonoidHom)
    L.inc_ρ j f x (inc_apply_eq_mk_of_inclusionOnFunctions_eq L h) g).trans (piQuotientIdealEquiv_mk diamondAugmentationIdeal_fg _ g).symm)

theorem inclusionOnFunctions_smul (t : 𝕋) (f : Y → L.M₀) : inclusionOnFunctions L Y (t • f) = α t • inclusionOnFunctions L Y f := by
  apply (piQuotientIdealEquiv diamondAugmentationIdeal_fg Y L.M₁).injective
  funext g
  rw [map_smul (piQuotientIdealEquiv diamondAugmentationIdeal_fg Y L.M₁) (α t), Pi.smul_apply, piQuotientIdealEquiv_inclusionOnFunctions, piQuotientIdealEquiv_inclusionOnFunctions]
  exact L.inc_smul t (f g)

theorem inclusionOnFunctions_pr (x : Y → L.M₁) : inclusionOnFunctions L Y (L.pr.compLeft Y x) =
    Submodule.Quotient.mk (∑ w, (L.s w).compLeft Y x) := by
  apply (piQuotientIdealEquiv diamondAugmentationIdeal_fg Y L.M₁).injective
  funext g
  rw [piQuotientIdealEquiv_inclusionOnFunctions, piQuotientIdealEquiv_mk, Finset.sum_apply]
  exact L.incModuleProjectionEqSum (x g)

theorem mem_smul_top_of_inclusionOnFunctions_mem [Finite A] (𝔠 : Ideal A) (f : Y → L.M₀)
    (h : inclusionOnFunctions L Y f ∈ (𝔠.map (α.comp a) • ⊤ : Submodule R _)) : f ∈ (𝔠.map a • ⊤ : Submodule 𝕋 (Y → L.M₀)) := by
  refine fn_mem ((ideal_fg 𝔠).map a) fun y => L.inc_inj 𝔠 (f y) ?_
  rw [← piQuotientIdealEquiv_inclusionOnFunctions]
  exact ev_mem (lin_mem (piQuotientIdealEquiv diamondAugmentationIdeal_fg Y L.M₁).toLinearMap h) y

theorem exists_mk_sub_inclusionOnFunctions_mem [Finite A] (𝔠 𝔠' : Ideal A) (h2 : ∀ x, 2 * x ∈ 𝔠 → x ∈ 𝔠') (x : Y → L.M₁)
    (h : ∀ w, (L.s w).compLeft Y x - x ∈ ((diamondAugmentationIdeal δ ⊔ 𝔠.map (α.comp a)) • ⊤ : Submodule R (Y → L.M₁))) :
    ∃ f, Submodule.Quotient.mk x - inclusionOnFunctions L Y f ∈ (𝔠'.map (α.comp a) • ⊤ : Submodule R _) := by
  choose f hf using fun y => L.inv 𝔠 𝔠' h2 (x y) fun w => ev_mem (h w) y
  refine ⟨f, ?_⟩
  have h3 : piQuotientIdealEquiv diamondAugmentationIdeal_fg Y L.M₁ (Submodule.Quotient.mk x - inclusionOnFunctions L Y f) ∈
      (𝔠'.map (α.comp a) • ⊤ : Submodule R (Y → L.M₁ ⧸ (diamondAugmentationIdeal δ • ⊤ : Submodule R L.M₁))) := by
    refine fn_mem ((ideal_fg 𝔠').map _) fun y => ?_
    rw [map_sub, Pi.sub_apply, piQuotientIdealEquiv_inclusionOnFunctions, piQuotientIdealEquiv_mk]
    exact hf y
  have h4 := lin_mem (piQuotientIdealEquiv diamondAugmentationIdeal_fg Y L.M₁).symm.toLinearMap h3
  simpa using h4
end lev
end NormFunctor.CochainInclusion
end
end
section

open IsLocalRing NormFunctor.IdealFunctionSpaces NormFunctor.CochainInclusion

noncomputable section
namespace NormFunctor.LevelCochainFreeness
section lev
variable {A R 𝕋 ι W Γ : Type} [CommRing A] [Finite A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Group Γ] {a : A →+* 𝕋} {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ}
  (L : IwahoriLevelModule A R 𝕋 ι W Γ a α M δ)

def lvl (h₁ : TermsFreeOverGroupAlgebra (inhomogeneousCochainComplex L.ρ₁) (α.comp a) M δ) (h₀ : (inhomogeneousCochainComplex L.ρ₀).Fr a) : IwahoriLevelComplex A R 𝕋 ι W a α M δ where
  C₁ := inhomogeneousCochainComplex L.ρ₁
  C₀ := inhomogeneousCochainComplex L.ρ₀
  s w j := (L.s w).compLeft (Fin j → Γ)
  inc j := inclusionOnFunctions L (Fin j → Γ)
  pr j := L.pr.compLeft (Fin j → Γ)
  fix := L.fix
  perm := L.perm
  free₁ := h₁
  free₀ := h₀
  s_d w j x := funext fun g => d_rel L.ρ₁ L.ρ₁ (L.s w) (AddMonoidHom.id _)
    (fun γ y _ e => (L.s_ρ w γ y).trans (congrArg (L.ρ₁ γ) e)) j x _ (fun _ => rfl) g
  s_smul w _ r x := fn_mem norm_fg fun y => L.s_smul w r (x y)
  s_one _ x := funext fun y => L.s_one (x y)
  s_mul w w' _ x := fn_mem norm_fg fun y => L.s_mul w w' (x y)
  inc_d j y x h := inclusionOnFunctions_d L j y x h
  inc_smul _ f y := inclusionOnFunctions_smul L f y
  projectionSurjective₂ _ := L.moduleProjectionSurjective.comp_left
  incProjectionEqSum _ x := inclusionOnFunctions_pr L x
  inc_inj _ 𝔠 y h := mem_smul_top_of_inclusionOnFunctions_mem L 𝔠 y h
  inv _ 𝔠 𝔠' h2 x h := exists_mk_sub_inclusionOnFunctions_mem L 𝔠 𝔠' h2 x h
end lev

theorem fr_zero {A T Γ N : Type} [CommRing A] [IsLocalRing A] [Finite A] [CommRing T] [Group Γ] [AddCommGroup N]
    [Module T N] (ρ : Representation T Γ N) (s : A →+* T) (h : IsProductOfCopies s N) : (inhomogeneousCochainComplex ρ).Fr s := fun j => by
  obtain ⟨κ, u, hu⟩ := h
  exact fr_fn s (Fin j → Γ) u hu

theorem alg_loc {A ι : Type} [CommRing A] [IsLocalRing A] [Finite A] [Fintype ι] {l : ℕ} (n : ℕ) (hl : l.Prime)
    (hlA : (l : A) ∈ maximalIdeal A) :
    IsLocalRing (AddMonoidAlgebra A (ι → ZMod (l ^ n))) ∧ Finite (AddMonoidAlgebra A (ι → ZMod (l ^ n))) := by
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨r, hr⟩ := nil_max (B := A)
  have hn : ∀ x ∈ maximalIdeal A, IsNilpotent x := fun x hx => ⟨r, by
    have := Ideal.pow_mem_pow hx r
    rwa [hr, Ideal.mem_bot] at this⟩
  obtain ⟨h, -⟩ := AugmentationMap.local_alg (A := A) (G := ι → ZMod (l ^ n)) l n hl (hn _ hlA) (fun g => by
    funext i
    simp) hn
  exact ⟨h, AugmentationMap.fin_alg⟩
end NormFunctor.LevelCochainFreeness

namespace NormFunctor.C
theorem levelCochainReduction_holds : LevelCochainReduction := by
  intro A R 𝕋 ι W Γ _ _ _ _ _ _ _ _ _ _ _ a α l n δ L hl hlA
  obtain ⟨h, -⟩ := id (LevelCochainFreeness.alg_loc (ι := ι) n hl hlA)
  have hf := (LevelCochainFreeness.alg_loc (A := A) (ι := ι) n hl hlA).2
  refine ⟨LevelCochainFreeness.lvl L ?_ (LevelCochainFreeness.fr_zero _ _ L.free₀), rfl, rfl⟩
  obtain ⟨s, h1, h2, h3⟩ := L.free₁
  refine ⟨s, h1, fun i _ => ?_, LevelCochainFreeness.fr_zero _ _ h3⟩
  convert h2 i
end NormFunctor.C
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)

noncomputable section
namespace NormFunctor.HeckeFixedSubmoduleBasics

section gen
variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)

theorem mem_fixedVectors_iff₂ {J : Subgroup 𝒢} {x : N} : x ∈ fixedVectors₂ ρ J ↔ ∀ u ∈ J, ρ u x = x := by
  simp [fixedVectors₂, Submodule.mem_iInf, sub_eq_zero]

theorem fixedVectors_anti₂ {J J' : Subgroup 𝒢} (h : J ≤ J') : fixedVectors₂ ρ J' ≤ fixedVectors₂ ρ J := fun _ hx =>
  (mem_fixedVectors_iff₂ ρ).2 fun u hu => (mem_fixedVectors_iff₂ ρ).1 hx u (h hu)

def IsHeckeCosetRepresentatives₂ (U V : Subgroup 𝒢) (g : 𝒢) (X : Finset 𝒢) : Prop :=
  (∀ x ∈ X, x ∈ U) ∧ ∀ u ∈ U, ∃! x, x ∈ X ∧ g⁻¹ * (x⁻¹ * u) * g ∈ V

variable {U V : Subgroup 𝒢} {g : 𝒢} {X : Finset 𝒢}

theorem term_eq {x : N} (hx : x ∈ fixedVectors₂ ρ V) (y z : U) (h : y⁻¹ * z ∈ TameTaylorWilesSystems.cap U V g) :
    ρ ((z : 𝒢) * g) x = ρ ((y : 𝒢) * g) x := by
  have hk := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h
  have e : (z : 𝒢) * g = ((y : 𝒢) * g) * (g⁻¹ * ((y⁻¹ * z : U) : 𝒢) * g) := by
    simp [mul_assoc]
  rw [e, map_mul, Module.End.mul_apply, (mem_fixedVectors_iff₂ ρ).1 hx _ hk]

theorem fin_of_reps (hX : IsHeckeCosetRepresentatives₂ U V g X) : Finite (U ⧸ TameTaylorWilesSystems.cap U V g) := by
  refine Finite.of_surjective (fun x : X => (QuotientGroup.mk (⟨x, hX.1 x x.2⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g)) ?_
  intro c
  induction c using QuotientGroup.induction_on with | H u => ?_
  obtain ⟨x, ⟨hxX, hx⟩, -⟩ := hX.2 u u.2
  exact ⟨⟨x, hxX⟩, QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 (by simpa using hx))⟩

theorem heckeOperator_eq_sum_quotient₂ [Fintype (U ⧸ TameTaylorWilesSystems.cap U V g)] (x : N) :
    hkG ρ U V g x = ∑ c : U ⧸ TameTaylorWilesSystems.cap U V g, ρ ((c.out : 𝒢) * g) x := by
  rw [hkG, finsum_eq_sum_of_fintype, LinearMap.sum_apply]

theorem heckeOperator_eq_sum_representatives₂ (hX : IsHeckeCosetRepresentatives₂ U V g X) {x : N} (hx : x ∈ fixedVectors₂ ρ V) :
    hkG ρ U V g x = ∑ y ∈ X, ρ (y * g) x := by
  have := fin_of_reps hX
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  rw [heckeOperator_eq_sum_quotient₂]
  symm
  refine Finset.sum_bij (fun y hy => (QuotientGroup.mk (⟨y, hX.1 y hy⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro x1 h1 x2 h2 e
    have e' := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 (QuotientGroup.eq.1 e)
    obtain ⟨y, -, hy⟩ := hX.2 x2 (hX.1 x2 h2)
    have a1 := hy x1 ⟨h1, by simpa [mul_assoc] using e'⟩
    have a2 := hy x2 ⟨h2, by simpa using V.one_mem⟩
    rw [a1, a2]
  · intro c _
    induction c using QuotientGroup.induction_on with | H u => ?_
    obtain ⟨y, ⟨hyX, hy⟩, -⟩ := hX.2 u u.2
    exact ⟨y, hyX, QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 (by simpa using hy))⟩
  · intro y hy
    exact (term_eq ρ hx ⟨y, hX.1 y hy⟩ (Quotient.out (QuotientGroup.mk (⟨y, hX.1 y hy⟩ : U) : U ⧸ TameTaylorWilesSystems.cap U V g))
      (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm)).symm

theorem heckeOperator_mem_fixedVectors [Finite (U ⧸ TameTaylorWilesSystems.cap U V g)] {x : N} (hx : x ∈ fixedVectors₂ ρ V) : hkG ρ U V g x ∈ fixedVectors₂ ρ U := by
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  let F : U → N := fun y => ρ ((y : 𝒢) * g) x
  have hF : ∀ y z : U, (QuotientGroup.mk y : U ⧸ TameTaylorWilesSystems.cap U V g) = QuotientGroup.mk z → F z = F y :=
    fun y z e => term_eq ρ hx y z (QuotientGroup.eq.1 e)
  rw [mem_fixedVectors_iff₂]; intro u hu
  rw [heckeOperator_eq_sum_quotient₂, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U)) _ _ fun c => ?_
  have e1 : F ((MulAction.toPerm (⟨u, hu⟩ : U) c).out) = F (⟨u, hu⟩ * c.out) := by
    apply hF
    rw [MulAction.toPerm_apply, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rfl
  have e3 : ρ u (ρ ((c.out : 𝒢) * g) x) = F (⟨u, hu⟩ * c.out) := by
    simp only [F, Subgroup.coe_mul, mul_assoc, map_mul (f := ρ) u, Module.End.mul_apply]
  rw [e3, ← e1]

theorem reps_in {L : Subgroup 𝒢} (hLU : L ≤ U) (hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U V g))
    (hfac : ∀ u ∈ U, ∃ x ∈ L, g⁻¹ * (x⁻¹ * u) * g ∈ V) :
    ∃ X : Finset 𝒢, IsHeckeCosetRepresentatives₂ U V g X ∧ ∀ x ∈ X, x ∈ L := by
  haveI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  choose nf hnN hnI using fun c : U ⧸ TameTaylorWilesSystems.cap U V g => hfac _ c.out.2
  have hout : ∀ (c : U ⧸ TameTaylorWilesSystems.cap U V g) (u : 𝒢) (hu : u ∈ U), c = QuotientGroup.mk ⟨u, hu⟩ →
      g⁻¹ * ((c.out : 𝒢)⁻¹ * u) * g ∈ V := by
    intro c u hu hc
    have h := QuotientGroup.eq.1 ((QuotientGroup.out_eq' c).trans hc)
    have := TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.1 h
    simpa [mul_assoc] using this
  refine ⟨Finset.univ.image nf, ⟨fun x hx => ?_, fun u hu => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; exact hLU (hnN c)
  · obtain ⟨c, hc⟩ : ∃ c : U ⧸ TameTaylorWilesSystems.cap U V g, c = QuotientGroup.mk ⟨u, hu⟩ := ⟨_, rfl⟩
    refine ⟨nf c, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩, ?_⟩
    · have e : g⁻¹ * ((nf c)⁻¹ * u) * g =
          (g⁻¹ * ((nf c)⁻¹ * c.out) * g) * (g⁻¹ * ((c.out : 𝒢)⁻¹ * u) * g) := by group
      rw [e]; exact V.mul_mem (hnI c) (hout c u hu hc)
    · rintro x ⟨hx, hxu⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hx
      have : c' = c := by
        rw [hc, ← QuotientGroup.out_eq' c']
        refine QuotientGroup.eq.2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap.2 ?_)
        have e : g⁻¹ * ((c'.out : 𝒢)⁻¹ * u) * g =
            (g⁻¹ * ((nf c')⁻¹ * c'.out) * g)⁻¹ * (g⁻¹ * ((nf c')⁻¹ * u) * g) := by group
        have h := V.mul_mem (V.inv_mem (hnI c')) hxu
        rw [← e] at h
        simpa [mul_assoc] using h
      rw [this]
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx; exact hnN c

theorem reps_ex (hfin : Finite (U ⧸ TameTaylorWilesSystems.cap U V g)) : ∃ X : Finset 𝒢, IsHeckeCosetRepresentatives₂ U V g X := by
  obtain ⟨X, hX, -⟩ := reps_in (L := U) (V := V) (g := g) le_rfl hfin
    fun u hu => ⟨u, hu, by simpa using V.one_mem⟩
  exact ⟨X, hX⟩

theorem fin_iff {U V : Subgroup 𝒢} {g : 𝒢} : Finite (U ⧸ TameTaylorWilesSystems.cap U V g) ↔
    (V.map (MulAut.conj g).toMonoidHom).relIndex U ≠ 0 := by
  rw [Subgroup.relIndex, Subgroup.index_ne_zero_iff_finite]; rfl

end gen

section prod
variable {T ι : Type} [CommRing T] [Fintype ι] {G : ι → Type} [∀ i, Group (G i)] {N : Type} [AddCommGroup N]
  [Module T N] (ρ : Representation T (∀ i, G i) N)

def locR (i : ι) : Representation T (G i) N := MonoidHom.comp ρ (MonoidHom.mulSingle G i)

theorem reps_pi {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} {X : ∀ i, Finset (G i)}
    (hX : ∀ i, IsHeckeCosetRepresentatives₂ (J i) (J' i) (g i) (X i)) :
    IsHeckeCosetRepresentatives₂ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g (Fintype.piFinset X) := by
  refine ⟨fun x hx i _ => (hX i).1 _ (Fintype.mem_piFinset.1 hx i), fun u hu => ?_⟩
  choose y hy hy' using fun i => (hX i).2 (u i) (hu i (Set.mem_univ i))
  refine ⟨y, ⟨Fintype.mem_piFinset.2 fun i => (hy i).1, fun i _ => (hy i).2⟩, ?_⟩
  rintro z ⟨hz, hzu⟩
  funext i
  exact hy' i _ ⟨Fintype.mem_piFinset.1 hz i, hzu i (Set.mem_univ i)⟩

theorem fin_pi {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} (h : ∀ i, Finite (J i ⧸ TameTaylorWilesSystems.cap (J i) (J' i) (g i))) :
    Finite (Subgroup.pi Set.univ J ⧸ TameTaylorWilesSystems.cap (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g) := by
  choose X hX using fun i => reps_ex (h i)
  exact fin_of_reps (reps_pi hX)

theorem heckeOperator_pi_eq_sum_piFinset {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i} {X : ∀ i, Finset (G i)}
    (hX : ∀ i, IsHeckeCosetRepresentatives₂ (J i) (J' i) (g i) (X i)) {x : N} (hx : x ∈ fixedVectors₂ ρ (Subgroup.pi Set.univ J')) :
    hkG ρ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g x = ∑ f ∈ Fintype.piFinset X, ρ (f * g) x :=
  heckeOperator_eq_sum_representatives₂ ρ (reps_pi hX) hx

theorem reps_self {G₀ : Type} [Group G₀] (U : Subgroup G₀) : IsHeckeCosetRepresentatives₂ U U 1 ({1} : Finset G₀) := by
  refine ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact U.one_mem, fun u hu => ⟨1, ⟨by simp, by simpa using hu⟩, ?_⟩⟩
  rintro y ⟨hy, -⟩
  exact Finset.mem_singleton.1 hy

theorem heckeOperator_pi_eq_local_comp_update {J J' : ∀ i, Subgroup (G i)} {g : ∀ i, G i}
    (hf : ∀ i, Finite (J i ⧸ TameTaylorWilesSystems.cap (J i) (J' i) (g i))) (i₀ : ι) {x : N}
    (hx : x ∈ fixedVectors₂ ρ (Subgroup.pi Set.univ J')) :
    hkG ρ (Subgroup.pi Set.univ J) (Subgroup.pi Set.univ J') g x =
      hkG (locR ρ i₀) (J i₀) (J' i₀) (g i₀)
        (hkG ρ (Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (Subgroup.pi Set.univ J')
          (Function.update g i₀ 1) x) := by
  choose X hX using fun i => reps_ex (hf i)
  have hX' : ∀ i, IsHeckeCosetRepresentatives₂ (Function.update J i₀ (J' i₀) i) (J' i) (Function.update g i₀ 1 i)
      (Function.update X i₀ {1} i) := by
    intro i
    by_cases h : i = i₀
    · subst h; simpa using reps_self (J' i)
    · simpa [Function.update_of_ne h] using hX i
  have hfin := fin_of_reps (reps_pi hX')
  have hy := heckeOperator_mem_fixedVectors ρ hx (U := Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (g := Function.update g i₀ 1)
  have hy' : hkG ρ (Subgroup.pi Set.univ (Function.update J i₀ (J' i₀))) (Subgroup.pi Set.univ J')
      (Function.update g i₀ 1) x ∈ fixedVectors₂ (locR ρ i₀) (J' i₀) := by
    refine (mem_fixedVectors_iff₂ _).2 fun u hu => (mem_fixedVectors_iff₂ ρ).1 hy _ fun i _ => ?_
    by_cases h : i = i₀
    · subst h; simpa using hu
    · simpa [Pi.mulSingle_eq_of_ne h] using Subgroup.one_mem _
  rw [heckeOperator_eq_sum_representatives₂ _ (hX i₀) hy', heckeOperator_pi_eq_sum_piFinset ρ hX hx, heckeOperator_pi_eq_sum_piFinset ρ hX' hx]
  simp only [map_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun f _ => (f i₀, Function.update f i₀ 1)) (fun p _ => Function.update p.2 i₀ p.1)
    ?_ ?_ ?_ ?_ ?_
  · intro f hf'
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.1 hf' i₀, Fintype.mem_piFinset.2 fun i => ?_⟩
    by_cases h : i = i₀
    · subst h; simp
    · simpa [Function.update_of_ne h] using Fintype.mem_piFinset.1 hf' i
  · rintro ⟨a, f⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    refine Fintype.mem_piFinset.2 fun i => ?_
    by_cases h : i = i₀
    · subst h; simpa using h1
    · simpa [Function.update_of_ne h] using Fintype.mem_piFinset.1 h2 i
  · intro f _; simp
  · rintro ⟨a, f⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    have h3 : f i₀ = 1 := by simpa using Fintype.mem_piFinset.1 h2 i₀
    refine Prod.ext (by simp) ?_
    funext i
    by_cases h : i = i₀
    · subst h; simp [h3]
    · simp [Function.update_of_ne h]
  · intro f _
    simp only [locR, MonoidHom.comp_apply, MonoidHom.mulSingle_apply]
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    funext i
    by_cases h : i = i₀
    · subst h; simp
    · simp [Function.update_of_ne h, Pi.mulSingle_eq_of_ne h]

end prod

section kone
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem mem_iwahori_iff₃ {x : Gv v m} : x ∈ IwahoriSubgroup₃ v m ↔ (∀ i j, Valued.v (x.val i j) ≤ 1 ∧
    Valued.v ((x⁻¹).val i j) ≤ 1) ∧ ∀ i j : Fin m, j < i → Valued.v (x.val i j) < 1 :=
  TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx

theorem diag_one {y : Gv v m} (hy : y ∈ IwahoriSubgroup₃ v m) (j : Fin m) : Valued.v (y.val j j) = 1 :=
  TameTaylorWilesSystems.DoubleCosetRepresentatives₅.diag_unit TameTaylorWilesSystems.finIdx hy j

theorem valuation_mul_lt_one_of_le_of_lt₂ {a b : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) : Valued.v (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_mul_left ha _).trans_lt (by rwa [one_mul])

theorem valuation_mul_lt_one_of_lt_of_le₂ {a b : Fv v} (ha : Valued.v a < 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) < 1 := by
  rw [mul_comm]; exact valuation_mul_lt_one_of_le_of_lt₂ hb ha

theorem valuation_add_lt_one₃ {a b : Fv v} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

theorem diag_mul {x y : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (hy : y ∈ IwahoriSubgroup₃ v m) (i : Fin m) :
    Valued.v ((x * y).val i i - x.val i i * y.val i i) < 1 := by
  have hx' := mem_iwahori_iff₃.1 hx
  have hy' := mem_iwahori_iff₃.1 hy
  have e : (x * y).val i i - x.val i i * y.val i i = ∑ k ∈ Finset.univ.erase i, x.val i k * y.val k i := by
    rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with h | h
  · exact valuation_mul_lt_one_of_lt_of_le₂ (hx'.2 i k h) (hy'.1 k i).1
  · exact valuation_mul_lt_one_of_le_of_lt₂ (hx'.1 i k).1 (hy'.2 k i h)

theorem diag_inv {x : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (i : Fin m) :
    Valued.v ((x⁻¹).val i i * x.val i i - 1) < 1 := by
  have h := diag_mul ((IwahoriSubgroup₃ v m).inv_mem hx) hx i
  rw [inv_mul_cancel] at h
  have e : (1 : Gv v m).val i i = 1 := by simp
  rw [e, ← Valuation.map_neg] at h
  simpa using h

def HasPowerDiagonal (M : ℕ) (g : Gv v m) : Prop := ∀ i, ∃ y : Fv v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1

theorem dp_congr {g h : Gv v m} (hg : HasPowerDiagonal M g) (e : ∀ i, Valued.v (h.val i i - g.val i i) < 1) : HasPowerDiagonal M h := by
  intro i
  obtain ⟨y, hy, hy'⟩ := hg i
  refine ⟨y, hy, ?_⟩
  have := valuation_add_lt_one₃ (e i) hy'
  simpa using this

theorem dp_one : HasPowerDiagonal M (1 : Gv v m) := fun i => ⟨1, by simp, by simp⟩

theorem dp_mul {g h : Gv v m} (hg : g ∈ IwahoriSubgroup₃ v m) (hh : h ∈ IwahoriSubgroup₃ v m) (a : HasPowerDiagonal M g) (b : HasPowerDiagonal M h) : HasPowerDiagonal M (g * h) := by
  intro i
  obtain ⟨y, hy, hy'⟩ := a i
  obtain ⟨z, hz, hz'⟩ := b i
  refine ⟨y * z, by rw [map_mul, hy, hz, one_mul], ?_⟩
  have e : (g * h).val i i - (y * z) ^ M = ((g * h).val i i - g.val i i * h.val i i) +
      (g.val i i * (h.val i i - z ^ M) + (g.val i i - y ^ M) * z ^ M) := by rw [mul_pow]; ring
  rw [e]
  refine valuation_add_lt_one₃ (diag_mul hg hh i) (valuation_add_lt_one₃ (valuation_mul_lt_one_of_le_of_lt₂ (diag_one hg i).le hz') (valuation_mul_lt_one_of_lt_of_le₂ hy' ?_))
  rw [map_pow, hz, one_pow]

theorem dp_inv {g : Gv v m} (hg : g ∈ IwahoriSubgroup₃ v m) (a : HasPowerDiagonal M g) : HasPowerDiagonal M g⁻¹ := by
  intro i
  obtain ⟨y, hy, hy'⟩ := a i
  have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
  refine ⟨y⁻¹, by rw [map_inv₀, hy, inv_one], ?_⟩
  have hc : y ^ M * y⁻¹ ^ M = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
  have e : (g⁻¹).val i i - y⁻¹ ^ M = y⁻¹ ^ M * (((g⁻¹).val i i * g.val i i - 1) -
      (g⁻¹).val i i * (g.val i i - y ^ M)) := by
    linear_combination (-(g⁻¹).val i i) * hc
  have h1 : Valued.v (y⁻¹ ^ M) ≤ 1 := by rw [map_pow, map_inv₀, hy, inv_one, one_pow]
  rw [e, sub_eq_add_neg]
  exact valuation_mul_lt_one_of_le_of_lt₂ h1 (valuation_add_lt_one₃ (diag_inv hg i) (by
    rw [Valuation.map_neg]; exact valuation_mul_lt_one_of_le_of_lt₂ ((mem_iwahori_iff₃.1 ((IwahoriSubgroup₃ v m).inv_mem hg)).1 i i).1 hy'))

theorem mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal {g : Gv v m} : g ∈ IwahoriPowerSubgroup v m M ↔ g ∈ IwahoriSubgroup₃ v m ∧ HasPowerDiagonal M g := by
  constructor
  · intro h
    refine Subgroup.closure_induction (p := fun g _ => g ∈ IwahoriSubgroup₃ v m ∧ HasPowerDiagonal M g) (fun x hx => hx)
      ⟨(IwahoriSubgroup₃ v m).one_mem, dp_one⟩ (fun x y _ _ hx hy => ⟨(IwahoriSubgroup₃ v m).mul_mem hx.1 hy.1, dp_mul hx.1 hy.1 hx.2 hy.2⟩)
      (fun x _ hx => ⟨(IwahoriSubgroup₃ v m).inv_mem hx.1, dp_inv hx.1 hx.2⟩) h.2
  · exact fun h => ⟨h.1, Subgroup.subset_closure ⟨h.1, h.2⟩⟩

theorem iwahoriPowerSubgroup_le_iwahori₂ : IwahoriPowerSubgroup v m M ≤ IwahoriSubgroup₃ v m := inf_le_left

theorem conj_mem_iwahoriPowerSubgroup_of_mem_iwahori {u g : Gv v m} (hu : u ∈ IwahoriSubgroup₃ v m) (hg : g ∈ IwahoriPowerSubgroup v m M) : u * g * u⁻¹ ∈ IwahoriPowerSubgroup v m M := by
  obtain ⟨hI, hD⟩ := mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.1 hg
  have hui := (IwahoriSubgroup₃ v m).inv_mem hu
  have hug := (IwahoriSubgroup₃ v m).mul_mem hu hI
  refine mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨(IwahoriSubgroup₃ v m).mul_mem hug hui, dp_congr hD fun i => ?_⟩
  have e : (u * g * u⁻¹).val i i - g.val i i = ((u * g * u⁻¹).val i i - (u * g).val i i * (u⁻¹).val i i) +
      (((u * g).val i i - u.val i i * g.val i i) * (u⁻¹).val i i +
        g.val i i * ((u⁻¹).val i i * u.val i i - 1)) := by ring
  rw [e]
  exact valuation_add_lt_one₃ (diag_mul hug hui i) (valuation_add_lt_one₃ (valuation_mul_lt_one_of_lt_of_le₂ (diag_mul hu hI i) ((mem_iwahori_iff₃.1 hui).1 i i).1)
    (valuation_mul_lt_one_of_le_of_lt₂ (diag_one hI i).le (diag_inv hu i)))

theorem mem_iwahoriPowerSubgroup_of_congr_one {g : Gv v m} (h : ∀ i j, Valued.v ((g.val - 1) i j) < 1) : g ∈ IwahoriPowerSubgroup v m M := by
  have hI : g ∈ IwahoriSubgroup₃ v m := by
    show g ∈ TameTaylorWilesSystems.Par v _
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.near_one h
  refine mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨hI, fun i => ⟨1, by simp, ?_⟩⟩
  simpa using h i i

theorem iwahori_le_maximalCompact₃ : IwahoriSubgroup₃ v m ≤ Kx v m := fun x hx => by
  rw [(TameTaylorWilesSystems.finIdx F v m (fun _ => 0) (fun _ => 0) 1).2.1 x]
  exact ⟨(mem_iwahori_iff₃.1 hx).1, fun i j h => absurd h (lt_irrefl _)⟩

theorem res_fin : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

theorem res_eq {a b : v.adicCompletionIntegers F} (h : IsLocalRing.residue _ b = IsLocalRing.residue _ a) :
    Valued.v ((a : Fv v) - b) < 1 := by
  have h2 : a - b ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) :=
    (IsLocalRing.residue_eq_zero_iff _).1 (by rw [map_sub, h, sub_self])
  have h3 := (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (Fv v) _)) (a := a - b)).1 h2
  simpa using h3

theorem inv_mul_mem_iwahoriPowerSubgroup_of_diag_congr {x y : Gv v m} (hx : x ∈ IwahoriSubgroup₃ v m) (hy : y ∈ IwahoriSubgroup₃ v m)
    (h : ∀ i, Valued.v (y.val i i - x.val i i) < 1) : x⁻¹ * y ∈ IwahoriPowerSubgroup v m M := by
  have hxi := (IwahoriSubgroup₃ v m).inv_mem hx
  refine mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨(IwahoriSubgroup₃ v m).mul_mem hxi hy, fun i => ⟨1, by simp, ?_⟩⟩
  have e2 : (x⁻¹ * y).val i i - 1 ^ M = ((x⁻¹ * y).val i i - (x⁻¹).val i i * y.val i i) +
      ((x⁻¹).val i i * (y.val i i - x.val i i) + ((x⁻¹).val i i * x.val i i - 1)) := by
    rw [one_pow]; ring
  rw [e2]
  exact valuation_add_lt_one₃ (diag_mul hxi hy i) (valuation_add_lt_one₃ (valuation_mul_lt_one_of_le_of_lt₂ ((mem_iwahori_iff₃.1 hxi).1 i i).1 (h i)) (diag_inv hx i))

def dgR (x : IwahoriSubgroup₃ v m) (i : Fin m) : IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
  IsLocalRing.residue _ ⟨(x : Gv v m).val i i, ((mem_iwahori_iff₃.1 x.2).1 i i).1⟩

theorem valuation_diag_sub_lt_one_of_residue_eq {x y : IwahoriSubgroup₃ v m} {i : Fin m} (h : dgR x i = dgR y i) :
    Valued.v ((y : Gv v m).val i i - (x : Gv v m).val i i) < 1 :=
  res_eq (a := ⟨(y : Gv v m).val i i, ((mem_iwahori_iff₃.1 y.2).1 i i).1⟩)
    (b := ⟨(x : Gv v m).val i i, ((mem_iwahori_iff₃.1 x.2).1 i i).1⟩) h

theorem relIndex_iwahoriPowerSubgroup_ne_zero₂ : (IwahoriPowerSubgroup v m M).relIndex (IwahoriSubgroup₃ v m) ≠ 0 := by
  have := res_fin (v := v)
  have h : Finite (IwahoriSubgroup₃ v m ⧸ (IwahoriPowerSubgroup v m M).subgroupOf (IwahoriSubgroup₃ v m)) :=
    TameTaylorWilesSystems.ParahoricHeckeTheory.finite_quot _ (dgR (v := v) (m := m)) fun x y e => Subgroup.mem_subgroupOf.2
      (inv_mul_mem_iwahoriPowerSubgroup_of_diag_congr x.2 y.2 fun i => valuation_diag_sub_lt_one_of_residue_eq (congrFun e i))
  exact Subgroup.index_ne_zero_iff_finite.2 h

theorem loc_fin {J J' : Subgroup (Gv v m)} (hJ : J ≤ Kx v m) (hJ' : IwahoriPowerSubgroup v m M ≤ J') (g : Gv v m) :
    Finite (J ⧸ TameTaylorWilesSystems.cap J J' g) := by
  rw [fin_iff]
  have h1 := fin_iff.1 (TameTaylorWilesSystems.finIdx F v m (fun _ => 0) (fun i => i.val) g).1
  have h2 : ((IwahoriPowerSubgroup v m M).map (MulAut.conj g).toMonoidHom).relIndex
      ((IwahoriSubgroup₃ v m).map (MulAut.conj g).toMonoidHom) ≠ 0 := by
    rw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
    exact relIndex_iwahoriPowerSubgroup_ne_zero₂
  have h3 := Subgroup.relIndex_ne_zero_trans h2 h1
  intro h4
  refine h3 (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.map_mono hJ') ?_)
  exact Subgroup.relIndex_eq_zero_of_le_right hJ h4

end kone
end NormFunctor.HeckeFixedSubmoduleBasics

end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)
open NormFunctor.HeckeFixedSubmoduleBasics

noncomputable section
namespace NormFunctor.HeckeCompositionNormalizer

section gen
variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)
variable {I : Subgroup 𝒢}

theorem heckeOperator_comp_eq_mul {L : Subgroup 𝒢} (hNI : L ≤ I) {t1 t2 : 𝒢}
    (hc1 : ∀ n ∈ L, t1 * n * t1⁻¹ ∈ L) (hc2 : ∀ n ∈ L, t2 * n * t2⁻¹ ∈ L)
    (h3 : ∀ n ∈ L, (t1 * t2)⁻¹ * n * (t1 * t2) ∈ I → (t1 * t2)⁻¹ * n * (t1 * t2) ∈ L)
    {X1 X2 : Finset 𝒢} (hX1 : IsHeckeCosetRepresentatives₂ I I t1 X1) (hX2 : IsHeckeCosetRepresentatives₂ I I t2 X2)
    (hN1 : ∀ x ∈ X1, x ∈ L) (hN2 : ∀ x ∈ X2, x ∈ L) {m : N} (hm : m ∈ fixedVectors₂ ρ I) :
    hkG ρ I I t1 (hkG ρ I I t2 m) = hkG ρ I I (t1 * t2) m := by
  let f : 𝒢 × 𝒢 → 𝒢 := fun p => p.1 * t1 * p.2 * t1⁻¹
  have fN : ∀ p ∈ X1 ×ˢ X2, f p ∈ L := fun p hp => by
    rw [Finset.mem_product] at hp
    have := L.mul_mem (hN1 _ hp.1) (hc1 _ (hN2 _ hp.2))
    simpa [f, mul_assoc] using this
  have uq : ∀ p ∈ X1 ×ˢ X2, ∀ p' ∈ X1 ×ˢ X2,
      (t1 * t2)⁻¹ * ((f p)⁻¹ * f p') * (t1 * t2) ∈ I → p = p' := by
    intro p hp p' hp' h
    have hp1 := Finset.mem_product.1 hp
    have hp2 := Finset.mem_product.1 hp'
    have hq := h3 _ (L.mul_mem (L.inv_mem (fN p hp)) (fN p' hp')) h
    have hw : t1⁻¹ * (p.1⁻¹ * p'.1) * t1 ∈ L := by
      have e : t1⁻¹ * (p.1⁻¹ * p'.1) * t1 =
          p.2 * (t2 * ((t1 * t2)⁻¹ * ((f p)⁻¹ * f p') * (t1 * t2)) * t2⁻¹) * p'.2⁻¹ := by
        simp only [f]; group
      rw [e]; exact L.mul_mem (L.mul_mem (hN2 _ hp1.2) (hc2 _ hq)) (L.inv_mem (hN2 _ hp2.2))
    obtain ⟨y, -, hy⟩ := hX1.2 p'.1 (hX1.1 _ hp2.1)
    have e1 : p.1 = p'.1 := (hy _ ⟨hp1.1, hNI hw⟩).trans (hy _ ⟨hp2.1, by simpa using I.one_mem⟩).symm
    have hw2 : t2⁻¹ * (p.2⁻¹ * p'.2) * t2 ∈ L := by
      have e : t2⁻¹ * (p.2⁻¹ * p'.2) * t2 = (t1 * t2)⁻¹ * ((f p)⁻¹ * f p') * (t1 * t2) := by
        simp only [f]; rw [e1]; group
      rw [e]; exact hq
    obtain ⟨y2, -, hy2⟩ := hX2.2 p'.2 (hX2.1 _ hp2.2)
    have e2 : p.2 = p'.2 := (hy2 _ ⟨hp1.2, hNI hw2⟩).trans (hy2 _ ⟨hp2.2, by simpa using I.one_mem⟩).symm
    exact Prod.ext e1 e2
  have hX : IsHeckeCosetRepresentatives₂ I I (t1 * t2) ((X1 ×ˢ X2).image f) := by
    refine ⟨fun z hz => ?_, fun u hu => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz; exact hNI (fN p hp)
    · obtain ⟨x, ⟨hx, hxu⟩, -⟩ := hX1.2 u hu
      obtain ⟨y, ⟨hy, hyu⟩, -⟩ := hX2.2 _ hxu
      have hxy : (x, y) ∈ X1 ×ˢ X2 := Finset.mem_product.2 ⟨hx, hy⟩
      have hxyu : (t1 * t2)⁻¹ * ((f (x, y))⁻¹ * u) * (t1 * t2) ∈ I := by
        have e : (t1 * t2)⁻¹ * ((f (x, y))⁻¹ * u) * (t1 * t2) =
            t2⁻¹ * (y⁻¹ * (t1⁻¹ * (x⁻¹ * u) * t1)) * t2 := by
          simp only [f]; group
        rw [e]; exact hyu
      refine ⟨f (x, y), ⟨Finset.mem_image_of_mem _ hxy, hxyu⟩, ?_⟩
      rintro z ⟨hz, hzu⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      refine congrArg f (uq p hp (x, y) hxy ?_)
      have e : (t1 * t2)⁻¹ * ((f p)⁻¹ * f (x, y)) * (t1 * t2) =
          ((t1 * t2)⁻¹ * ((f p)⁻¹ * u) * (t1 * t2)) *
            ((t1 * t2)⁻¹ * ((f (x, y))⁻¹ * u) * (t1 * t2))⁻¹ := by group
      rw [e]; exact I.mul_mem hzu (I.inv_mem hxyu)
  have hfin := fin_of_reps hX2
  have hm2 := heckeOperator_mem_fixedVectors ρ hm (U := I) (g := t2)
  rw [heckeOperator_eq_sum_representatives₂ ρ hX1 hm2, heckeOperator_eq_sum_representatives₂ ρ hX hm]
  rw [Finset.sum_image (by intro p hp p' hp' e; exact uq p hp p' hp' (by rw [e]; simpa using I.one_mem)),
    Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [heckeOperator_eq_sum_representatives₂ ρ hX2 hm, map_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Module.End.mul_apply, ← map_mul]
  congr 2; simp only [f]; group

structure NormalisesSubgroup (I : Subgroup 𝒢) (d : 𝒢) : Prop where
  l : ∀ u ∈ I, d⁻¹ * u * d ∈ I
  r : ∀ u ∈ I, d * u * d⁻¹ ∈ I

theorem reps_nz {d : 𝒢} (hd : NormalisesSubgroup I d) : IsHeckeCosetRepresentatives₂ I I d {1} := by
  refine ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact I.one_mem, fun u hu =>
    ⟨1, ⟨by simp, by simpa using hd.l u hu⟩, ?_⟩⟩
  rintro y ⟨hy, -⟩
  exact Finset.mem_singleton.1 hy

theorem heckeOperator_eq_of_normalisesSubgroup {d : 𝒢} (hd : NormalisesSubgroup I d) {x : N} (hx : x ∈ fixedVectors₂ ρ I) : hkG ρ I I d x = ρ d x := by
  rw [heckeOperator_eq_sum_representatives₂ ρ (reps_nz hd) hx]; simp

theorem heckeOperator_one_apply {x : N} (hx : x ∈ fixedVectors₂ ρ I) : hkG ρ I I 1 x = x := by
  rw [heckeOperator_eq_sum_representatives₂ ρ (reps_self I) hx]; simp

theorem nz_fix {d : 𝒢} (hd : NormalisesSubgroup I d) {x : N} (hx : x ∈ fixedVectors₂ ρ I) : ρ d x ∈ fixedVectors₂ ρ I := by
  refine (mem_fixedVectors_iff₂ ρ).2 fun u hu => ?_
  have e : u * d = d * (d⁻¹ * u * d) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, (mem_fixedVectors_iff₂ ρ).1 hx _ (hd.l u hu)]

theorem reps_left {d g : 𝒢} (hd : NormalisesSubgroup I d) {X : Finset 𝒢} (hX : IsHeckeCosetRepresentatives₂ I I g X) :
    IsHeckeCosetRepresentatives₂ I I (d * g) (X.image fun y => d * y * d⁻¹) := by
  refine ⟨fun z hz => ?_, fun u hu => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz; exact hd.r _ (hX.1 y hy)
  · obtain ⟨y, ⟨hy, hyu⟩, hu'⟩ := hX.2 _ (hd.l u hu)
    have e : ∀ y : 𝒢, (d * g)⁻¹ * ((d * y * d⁻¹)⁻¹ * u) * (d * g) = g⁻¹ * (y⁻¹ * (d⁻¹ * u * d)) * g := fun y => by
      group
    refine ⟨d * y * d⁻¹, ⟨Finset.mem_image_of_mem _ hy, by rw [e]; exact hyu⟩, ?_⟩
    rintro z ⟨hz, hzu⟩
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hz
    rw [e] at hzu
    rw [hu' y' ⟨hy', hzu⟩]

theorem reps_right {d g : 𝒢} (hd : NormalisesSubgroup I d) {X : Finset 𝒢} (hX : IsHeckeCosetRepresentatives₂ I I g X) : IsHeckeCosetRepresentatives₂ I I (g * d) X := by
  refine ⟨hX.1, fun u hu => ?_⟩
  have e : ∀ y : 𝒢, (g * d)⁻¹ * (y⁻¹ * u) * (g * d) = d⁻¹ * (g⁻¹ * (y⁻¹ * u) * g) * d := fun y => by group
  have e' : ∀ y : 𝒢, g⁻¹ * (y⁻¹ * u) * g = d * ((g * d)⁻¹ * (y⁻¹ * u) * (g * d)) * d⁻¹ := fun y => by group
  obtain ⟨y, ⟨hy, hyu⟩, hu'⟩ := hX.2 u hu
  refine ⟨y, ⟨hy, by rw [e]; exact hd.l _ hyu⟩, ?_⟩
  rintro z ⟨hz, hzu⟩
  exact hu' z ⟨hz, by rw [e']; exact hd.r _ hzu⟩

theorem apply_heckeOperator_of_normalisesSubgroup {d g : 𝒢} (hd : NormalisesSubgroup I d) (hf : Finite (I ⧸ TameTaylorWilesSystems.cap I I g)) {x : N} (hx : x ∈ fixedVectors₂ ρ I) :
    ρ d (hkG ρ I I g x) = hkG ρ I I (d * g) x := by
  obtain ⟨X, hX⟩ := reps_ex hf
  rw [heckeOperator_eq_sum_representatives₂ ρ hX hx, heckeOperator_eq_sum_representatives₂ ρ (reps_left hd hX) hx, Finset.sum_image, map_sum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2; group
  · intro a _ b _ e
    simpa using e

theorem heckeOperator_apply_of_normalisesSubgroup {d g : 𝒢} (hd : NormalisesSubgroup I d) (hf : Finite (I ⧸ TameTaylorWilesSystems.cap I I g)) {x : N} (hx : x ∈ fixedVectors₂ ρ I) :
    hkG ρ I I g (ρ d x) = hkG ρ I I (g * d) x := by
  obtain ⟨X, hX⟩ := reps_ex hf
  rw [heckeOperator_eq_sum_representatives₂ ρ hX (nz_fix ρ hd hx), heckeOperator_eq_sum_representatives₂ ρ (reps_right hd hX) hx]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Module.End.mul_apply, ← map_mul, mul_assoc]

end gen

section loc
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem integralUnipotent_le_iwahoriPowerSubgroup : (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv v m)) ≤ IwahoriPowerSubgroup v m M := fun x hx =>
  mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨TameTaylorWilesSystems.DoubleCosetRepresentatives₅.Nn_le TameTaylorWilesSystems.finIdx hx, fun i => ⟨1, by simp, by simp [hx.1.2.1 i]⟩⟩

theorem diagonal_conj_mem_iwahoriPowerSubgroup (ϖ : (Fv v)ˣ) (n : Fin m → ℤ) {y : Gv v m} (hy : y ∈ IwahoriPowerSubgroup v m M)
    (h : (uniformiserDiagonal₂ ϖ n)⁻¹ * y * uniformiserDiagonal₂ ϖ n ∈ IwahoriSubgroup₃ v m) : (uniformiserDiagonal₂ ϖ n)⁻¹ * y * uniformiserDiagonal₂ ϖ n ∈ IwahoriPowerSubgroup v m M := by
  refine mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨h, dp_congr (mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.1 hy).2 fun i => ?_⟩
  rw [TameTaylorWilesSystems.IntegralUnitriangular₂.conj_val]
  simp

theorem exists_unipotent_dia_conj_mem_iwahoriPower {ϖ : (Fv v)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) {n : Fin m → ℤ} (hn : Antitone n) {u : Gv v m}
    (hu : u ∈ IwahoriPowerSubgroup v m M) : ∃ x ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv v m)),
      (uniformiserDiagonal₂ ϖ n)⁻¹ * (x⁻¹ * u) * uniformiserDiagonal₂ ϖ n ∈ IwahoriPowerSubgroup v m M := by
  obtain ⟨x, hx, hl⟩ := TameTaylorWilesSystems.DoubleCosetRepresentatives₅.ul TameTaylorWilesSystems.finIdx (iwahoriPowerSubgroup_le_iwahori₂ hu)
  have hy : x⁻¹ * u ∈ IwahoriPowerSubgroup v m M := (IwahoriPowerSubgroup v m M).mul_mem ((IwahoriPowerSubgroup v m M).inv_mem (integralUnipotent_le_iwahoriPowerSubgroup hx)) hu
  exact ⟨x, hx, diagonal_conj_mem_iwahoriPowerSubgroup ϖ n hy (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.lower_conj TameTaylorWilesSystems.finIdx hϖ hn (iwahoriPowerSubgroup_le_iwahori₂ hy) hl)⟩

theorem valuation_unit_zpow_eq_one₂ {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (k : ℤ) :
    Valued.v ((u ^ k : (Fv v)ˣ) : Fv v) = 1 := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hu, one_zpow]

theorem diagonal_unit_zpow_mem_iwahori {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (n : Fin m → ℤ) : uniformiserDiagonal₂ u n ∈ IwahoriSubgroup₃ v m := by
  have h : ∀ n : Fin m → ℤ, ∀ i j, Valued.v ((uniformiserDiagonal₂ u n).val i j) ≤ 1 := fun n i j => by
    show Valued.v (Matrix.diagonal (fun i => ((u ^ n i : (Fv v)ˣ) : Fv v)) i j) ≤ 1
    by_cases e : i = j
    · subst e; rw [Matrix.diagonal_apply_eq, valuation_unit_zpow_eq_one₂ hu]
    · rw [Matrix.diagonal_apply_ne _ e, map_zero]; exact zero_le
  refine mem_iwahori_iff₃.2 ⟨fun i j => ⟨h n i j, ?_⟩, fun i j e => ?_⟩
  · have e := TameTaylorWilesSystems.IntegralUnitriangular₂.dia_neg_inv_eq_dia u (-n)
    rw [neg_neg] at e
    rw [e]; exact h (-n) i j
  · show Valued.v (Matrix.diagonal (fun i => ((u ^ n i : (Fv v)ˣ) : Fv v)) i j) < 1
    rw [Matrix.diagonal_apply_ne _ e.ne', map_zero]; exact zero_lt_one

theorem diagonal_zpow_pow (u : (Fv v)ˣ) (n : Fin m → ℤ) (k : ℕ) : uniformiserDiagonal₂ u n ^ k = uniformiserDiagonal₂ u (k • n) := by
  induction k with
  | zero =>
    refine Units.ext ?_
    show (1 : Matrix (Fin m) (Fin m) (Fv v)) = Matrix.diagonal _
    simp
  | succ k ih => rw [pow_succ, ih, ← TameTaylorWilesSystems.IntegralUnitriangular₂.dia_add_eq_mul, succ_nsmul]

theorem dia_pow_mem_iwahoriPowerSubgroup {u : (Fv v)ˣ} (hu : Valued.v (u : Fv v) = 1) (n : Fin m → ℤ) : uniformiserDiagonal₂ u n ^ M ∈ IwahoriPowerSubgroup v m M := by
  rw [diagonal_zpow_pow]
  refine mem_iwahoriPowerSubgroup_iff_hasPowerDiagonal.2 ⟨diagonal_unit_zpow_mem_iwahori hu _, fun i => ⟨((u ^ n i : (Fv v)ˣ) : Fv v), valuation_unit_zpow_eq_one₂ hu _, ?_⟩⟩
  have e : (uniformiserDiagonal₂ u (M • n)).val i i = ((u ^ n i : (Fv v)ˣ) : Fv v) ^ M := by
    show Matrix.diagonal _ i i = _
    rw [Matrix.diagonal_apply_eq, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    simp [mul_comm]
  rw [e, sub_self, map_zero]; exact zero_lt_one

end loc
end NormFunctor.HeckeCompositionNormalizer

end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂)
open NormFunctor.HeckeFixedSubmoduleBasics NormFunctor.HeckeCompositionNormalizer

noncomputable section
namespace NormFunctor.AntitoneHeckeRelation
variable {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m M : ℕ}

theorem pi_mem {G : Fin q → Type} [∀ i, Group (G i)] {J : ∀ i, Subgroup (G i)} {x : ∀ i, G i} :
    x ∈ Subgroup.pi Set.univ J ↔ ∀ i, x i ∈ J i := by
  simp [Subgroup.mem_pi]

theorem shape {J : Subgroup (GQ w m)} (hJ : J ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _)) :
    ∃ Jl : ∀ i, Subgroup (Gv (w i) m), J = Subgroup.pi Set.univ Jl ∧
      ∀ i, Jl i ≤ Kx (w i) m ∧ IwahoriPowerSubgroup (w i) m M ≤ Jl i := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hJ
  rcases hJ with rfl | rfl | rfl
  · exact ⟨_, rfl, fun i => ⟨le_rfl, iwahoriPowerSubgroup_le_iwahori₂.trans iwahori_le_maximalCompact₃⟩⟩
  · exact ⟨_, rfl, fun i => ⟨iwahori_le_maximalCompact₃, iwahoriPowerSubgroup_le_iwahori₂⟩⟩
  · exact ⟨_, rfl, fun i => ⟨iwahoriPowerSubgroup_le_iwahori₂.trans iwahori_le_maximalCompact₃, le_rfl⟩⟩

theorem finite_heckeQuotient_of_mem_levels {J J' : Subgroup (GQ w m)} (hJ : J ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _))
    (hJ' : J' ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _)) (g : GQ w m) : Finite (J ⧸ TameTaylorWilesSystems.cap J J' g) := by
  obtain ⟨Jl, rfl, h⟩ := shape hJ
  obtain ⟨Jl', rfl, h'⟩ := shape hJ'
  exact fin_pi fun i => loc_fin (h i).1 (h' i).2 (g i)

theorem iwahoriPowerSubgroupPi_mem_levels : IwahoriPowerSubgroupPi w m M ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _) := by simp

theorem finite_heckeQuotient_iwahoriPowerSubgroupPi (g : GQ w m) : Finite (IwahoriPowerSubgroupPi w m M ⧸ TameTaylorWilesSystems.cap (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g) :=
  finite_heckeQuotient_of_mem_levels iwahoriPowerSubgroupPi_mem_levels iwahoriPowerSubgroupPi_mem_levels g

theorem iwahori_normalizes_powerSubgroup {d : GQ w m} (hd : d ∈ IwQ w m) : NormalisesSubgroup (IwahoriPowerSubgroupPi w m M) d :=
  ⟨fun u hu => pi_mem.2 fun i => by
      have := conj_mem_iwahoriPowerSubgroup_of_mem_iwahori ((IwahoriSubgroup₃ _ m).inv_mem (pi_mem.1 hd i)) (pi_mem.1 hu i)
      simpa using this,
    fun u hu => pi_mem.2 fun i => conj_mem_iwahoriPowerSubgroup_of_mem_iwahori (pi_mem.1 hd i) (pi_mem.1 hu i)⟩

variable {u : ∀ i, (Fv (w i))ˣ}

theorem diamondElementPi_mem_iwahoriPi (hu : ∀ i, Valued.v (u i : Fv (w i)) = 1) (z : Fin q × Fin m) : diamondElementPi u z ∈ IwQ w m := by
  refine pi_mem.2 fun i => ?_
  by_cases h : i = z.1
  · subst h
    simp only [diamondElementPi, Pi.mulSingle_eq_same]
    exact diagonal_unit_zpow_mem_iwahori (hu _) _
  · simp only [diamondElementPi, Pi.mulSingle_eq_of_ne h]
    exact Subgroup.one_mem _

theorem diamondElementPi_pow_mem_iwahoriPowerSubgroupPi (hu : ∀ i, Valued.v (u i : Fv (w i)) = 1) (z : Fin q × Fin m) :
    diamondElementPi u z ^ M ∈ IwahoriPowerSubgroupPi w m M := by
  refine pi_mem.2 fun i => ?_
  simp only [diamondElementPi, ← Pi.mulSingle_pow]
  by_cases h : i = z.1
  · subst h
    simp only [Pi.mulSingle_eq_same]
    exact dia_pow_mem_iwahoriPowerSubgroup (hu _) _
  · simp only [Pi.mulSingle_eq_of_ne h]
    exact Subgroup.one_mem _

abbrev IntegralUnipotentAtQ : Subgroup (GQ w m) := Subgroup.pi Set.univ fun i => (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv (w i) m))

theorem integralUnipotentAtQ_le_iwahoriPowerSubgroupPi : (IntegralUnipotentAtQ : Subgroup (GQ w m)) ≤ IwahoriPowerSubgroupPi w m M := fun x hx => pi_mem.2 fun i => integralUnipotent_le_iwahoriPowerSubgroup (pi_mem.1 hx i)

variable {ϖ : ∀ i, (Fv (w i))ˣ}

theorem exists_unipotent_hecke_representatives (hϖ : ∀ i, TameTaylorWilesSystems.Unif (ϖ i)) {a : Fin q → Fin m → ℤ} (ha : ∀ i, Antitone (a i)) :
    ∃ X : Finset (GQ w m), IsHeckeCosetRepresentatives₂ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (a i)) X ∧
      ∀ x ∈ X, x ∈ (IntegralUnipotentAtQ : Subgroup (GQ w m)) :=
  reps_in integralUnipotentAtQ_le_iwahoriPowerSubgroupPi (finite_heckeQuotient_iwahoriPowerSubgroupPi _) fun u hu => by
    choose x hx hx' using fun i => exists_unipotent_dia_conj_mem_iwahoriPower (M := M) (hϖ i) (ha i) (pi_mem.1 hu i)
    exact ⟨x, pi_mem.2 hx, pi_mem.2 hx'⟩

theorem conj_diagonal_mem_unipotent_of_antitone (hϖ : ∀ i, TameTaylorWilesSystems.Unif (ϖ i)) {a : Fin q → Fin m → ℤ} (ha : ∀ i, Antitone (a i)) :
    ∀ n ∈ (IntegralUnipotentAtQ : Subgroup (GQ w m)), (fun i => uniformiserDiagonal₂ (ϖ i) (a i)) * n * (fun i => uniformiserDiagonal₂ (ϖ i) (a i))⁻¹ ∈
      (IntegralUnipotentAtQ : Subgroup (GQ w m)) := fun n hn =>
  pi_mem.2 fun i => TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_mem_unitriangular_of_antitone (hϖ i) (ha i) (pi_mem.1 hn i)

theorem hecke_diagonal_comp_of_antitone {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (GQ w m) N)
    (hϖ : ∀ i, TameTaylorWilesSystems.Unif (ϖ i)) {a b : Fin q → Fin m → ℤ} (ha : ∀ i, Antitone (a i)) (hb : ∀ i, Antitone (b i))
    {x : N} (hx : x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)) :
    hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (a i))
        (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (b i)) x) =
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (a i + b i)) x := by
  have e : ((fun i => uniformiserDiagonal₂ (ϖ i) (a i)) * fun i => uniformiserDiagonal₂ (ϖ i) (b i) : GQ w m) = fun i => uniformiserDiagonal₂ (ϖ i) (a i + b i) :=
    funext fun i => (TameTaylorWilesSystems.IntegralUnitriangular₂.dia_add_eq_mul _ _ _).symm
  obtain ⟨X1, hX1, hN1⟩ := exists_unipotent_hecke_representatives (M := M) hϖ ha
  obtain ⟨X2, hX2, hN2⟩ := exists_unipotent_hecke_representatives (M := M) hϖ hb
  rw [← e]
  refine heckeOperator_comp_eq_mul ρ integralUnipotentAtQ_le_iwahoriPowerSubgroupPi (conj_diagonal_mem_unipotent_of_antitone hϖ ha) (conj_diagonal_mem_unipotent_of_antitone hϖ hb) ?_ hX1 hX2 hN1 hN2 hx
  rw [e]
  intro n hn h
  exact pi_mem.2 fun i => TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_Nn TameTaylorWilesSystems.finIdx (ϖ i) (a i + b i) (pi_mem.1 hn i) (iwahoriPowerSubgroup_le_iwahori₂ (pi_mem.1 h i))

end NormFunctor.AntitoneHeckeRelation

namespace NormFunctor.C
open NormFunctor.AntitoneHeckeRelation

theorem hExactM : NormFunctor.C.HExact := by
  intro F _ _ q w m M ϖ u T N _ _ _ ρ hT hm
  have hu : ∀ i, Valued.v (u i : Fv (w i)) = 1 := fun i => (hT i).unit
  refine ⟨fun J hJ J' hJ' g => ⟨finite_heckeQuotient_of_mem_levels hJ hJ' g, fun x hx => ?_⟩, fun z => ⟨diamondElementPi_pow_mem_iwahoriPowerSubgroupPi hu z, diamondElementPi_mem_iwahoriPi hu z⟩,
    fun x hx => ⟨heckeOperator_one_apply ρ hx, fun z => heckeOperator_eq_of_normalisesSubgroup ρ (iwahori_normalizes_powerSubgroup (diamondElementPi_mem_iwahoriPi hu z)) hx,
      fun g z => ⟨apply_heckeOperator_of_normalisesSubgroup ρ (iwahori_normalizes_powerSubgroup (diamondElementPi_mem_iwahoriPi hu z)) (finite_heckeQuotient_iwahoriPowerSubgroupPi g) hx, heckeOperator_apply_of_normalisesSubgroup ρ (iwahori_normalizes_powerSubgroup (diamondElementPi_mem_iwahoriPi hu z)) (finite_heckeQuotient_iwahoriPowerSubgroupPi g) hx⟩,
      fun a b ha hb => hecke_diagonal_comp_of_antitone ρ (fun i => (hT i).unif) ha hb hx⟩⟩
  have := finite_heckeQuotient_of_mem_levels hJ hJ' g
  exact heckeOperator_mem_fixedVectors ρ hx

end NormFunctor.C

end
end
