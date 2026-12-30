import Gln.Results.Clauses.Motives.Projectors.Steps
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.TraceDuality
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.GoodReduction

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits Filter CharactersWithLocalConditions UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.GoodReductionPurity

namespace MainClauses.ArithmeticGeometry.Projector

namespace Count

variable {ℓ : ℕ} [Fact ℓ.Prime] {W : Coh ℓ} {d : ℕ} {C C' X X' Z : Scheme.{0}}

theorem sp_comp {y : X ⟶ Sp Qb} {c : C ⟶ X} (hy : SP d y) (hc : IsFiniteEtale c) : SP d (c ≫ y) := by
  obtain ⟨smooth, M, e, finite, eq⟩ := hy
  obtain ⟨_, _⟩ := hc
  refine ⟨?_, M, c ≫ e, inferInstance, by rw [Category.assoc, eq]⟩
  have key : SmoothOfRelativeDimension (0 + d) (c ≫ y) := inferInstance
  rwa [zero_add] at key

theorem finiteEtale_of_isIso (e : C ⟶ X) [IsIso e] : IsFiniteEtale e := ⟨inferInstance, inferInstance⟩

variable (hW : WeilCoh W)
include hW

theorem tr_comp {y : Z ⟶ Sp Qb} {a : C ⟶ X} {c : X ⟶ Z} (hy : SP d y) (ha : IsFiniteEtale a) (hc : IsFiniteEtale c) (i : ℕ) (x : W.H C i) :
    W.tr (a ≫ c) i x = W.tr c i (W.tr a i x) := by
  rcases lt_or_ge (2 * d) i with lt | le
  · exact ((hW.fin y d hy).2 i lt).elim _ _
  obtain ⟨b, left, adj⟩ := hW.pd d
  have sum : i + (2 * d - i) = 2 * d := by omega
  have hac : IsFiniteEtale (a ≫ c) := by
    obtain ⟨_, _⟩ := ha
    obtain ⟨_, _⟩ := hc
    exact ⟨inferInstance, inferInstance⟩
  refine sub_eq_zero.1 (left y i _ hy sum _ fun z => ?_)
  rw [map_sub, LinearMap.sub_apply, (adj y _ i _ hy hac sum).1, (adj y c i _ hy hc sum).1, (adj _ a i _ (sp_comp hy hc) ha sum).1,
    hW.pull_comp, Category.assoc, LinearMap.comp_apply, sub_self]

theorem tr_pull {y : X ⟶ Sp Qb} (hy : SP d y) (e : C ⟶ X) [IsIso e] (i : ℕ) (x : W.H X i) : W.tr e i (W.pull e i x) = x := by
  have key := hW.tr_pull y e d 1 hy (finiteEtale_of_isIso e) (fun p _ => by simp [← IsIso.eq_comp_inv]) i
  rw [Nat.cast_one, one_smul] at key
  exact LinearMap.congr_fun key x

theorem pull_inv (e : C ⟶ X) [IsIso e] (i : ℕ) (x : W.H C i) : W.pull e i (W.pull (inv e) i x) = x := by
  rw [← LinearMap.comp_apply, ← hW.pull_comp, IsIso.hom_inv_id, hW.pull_id, LinearMap.id_apply]

theorem pull_tr {y : X ⟶ Sp Qb} (hy : SP d y) (e : C ⟶ X) [IsIso e] (i : ℕ) (x : W.H C i) : W.pull e i (W.tr e i x) = x := by
  rw [← pull_inv hW e i x, tr_pull hW hy]

theorem intertwine {y : X' ⟶ Sp Qb} (hy : SP d y) {c₁ c₂ : C ⟶ X} {c₁' c₂' : C' ⟶ X'} (h : IsFiniteEtale c₂) (h' : IsFiniteEtale c₂') (eC : C ⟶ C') (eX : X ⟶ X')
    [IsIso eC] [IsIso eX] (s₁ : eC ≫ c₁' = c₁ ≫ eX) (s₂ : eC ≫ c₂' = c₂ ≫ eX) (i : ℕ) (x : W.H X' i) :
    W.tr c₂ i (W.pull c₁ i (W.pull eX i x)) = W.pull eX i (W.tr c₂' i (W.pull c₁' i x)) := by
  have one : W.pull c₁ i (W.pull eX i x) = W.pull eC i (W.pull c₁' i x) := by
    rw [← LinearMap.comp_apply, ← hW.pull_comp, ← s₁, hW.pull_comp, LinearMap.comp_apply]
  have two := tr_comp hW hy (finiteEtale_of_isIso eC) h' i (W.pull eC i (W.pull c₁' i x))
  rw [tr_pull hW (sp_comp hy h'), s₂, tr_comp hW hy h (finiteEtale_of_isIso eX)] at two
  rw [one, ← two, pull_tr hW hy]

omit hW

variable {k : Fld} {f : X ⟶ Spec (.of k)}

theorem isIso_galMap (f : X ⟶ Spec (.of k)) {g : G} (hg : g ∈ Gal k) : IsIso (galMap f (algebraMap k Qb) (g : Qb →+* Qb)) := by
  refine ⟨galMap f (algebraMap k Qb) ((g⁻¹ : G) : Qb →+* Qb), ?_, ?_⟩
  · rw [← ShimuraTowerCohomology.galMap_comp _ _ (ShimuraTowerCohomology.gal_fix hg) (ShimuraTowerCohomology.gal_fix (inv_mem hg)), ← ShimuraTowerCohomology.coe_mul, mul_inv_cancel, ShimuraTowerCohomology.coe_one, ShimuraTowerCohomology.galMap_id]
  · rw [← ShimuraTowerCohomology.galMap_comp _ _ (ShimuraTowerCohomology.gal_fix (inv_mem hg)) (ShimuraTowerCohomology.gal_fix hg), ← ShimuraTowerCohomology.coe_mul, inv_mul_cancel, ShimuraTowerCohomology.coe_one, ShimuraTowerCohomology.galMap_id]

def action (W : Coh ℓ) (c : Correspondence d f) (i : ℕ) : Module.End ℚ_[ℓ] (W.H (bc f (algebraMap k Qb)) i) :=
  W.tr (bcMap _ c.c₂ c.h₂) i ∘ₗ W.pull (bcMap _ c.c₁ c.h₁) i

include hW

theorem commute (h : IsVariety d f) (c : Correspondence d f) (i : ℕ) {g : G} (hg : g ∈ Gal k) :
    Commute (action W c i) (W.gal f (algebraMap k Qb) i g) := by
  have := isIso_galMap f hg
  have := isIso_galMap c.g hg
  have fe := ShimuraTowerCohomology.finiteEtale_baseChangeMap (φ := algebraMap k Qb) c.c₂ c.h₂ ⟨c.finite, c.etale⟩
  exact LinearMap.ext (intertwine hW (ShimuraTowerCohomology.smoothProjective_baseChange _ h.sp) fe fe _ _ (ShimuraTowerCohomology.galMap_bcMap' _ c.c₁ c.h₁) (ShimuraTowerCohomology.galMap_bcMap' _ c.c₂ c.h₂) i)

omit hW in
def graph (h : IsVariety d f) (e : X ⟶ X) (he : e ≫ f = f) : Correspondence d f :=
  ⟨X, f, e, 𝟙 X, he, Category.id_comp f, h, inferInstance, inferInstance⟩

theorem action_graph (h : IsVariety d f) (e : X ⟶ X) (he : e ≫ f = f) (i : ℕ) : action W (graph h e he) i = W.pull (bcMap _ e he) i := by
  refine LinearMap.ext fun x => ?_
  change W.tr (bcMap _ (𝟙 X) (Category.id_comp f)) i (W.pull (bcMap _ e he) i x) = _
  have key := tr_pull hW (ShimuraTowerCohomology.smoothProjective_baseChange (algebraMap k Qb) h.sp) (𝟙 _) i (W.pull (bcMap _ e he) i x)
  rw [hW.pull_id, LinearMap.id_apply] at key
  rw [ShimuraTowerCohomology.bcMap_id]
  exact key

theorem conj_model [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {c : Correspondence d f} {Y : Scheme.{0}} {f₀ : Y ⟶ Sp (LocalizedIntegers w)} {p : X ⟶ Y}
    {c₀ : IntegralCorrespondence f₀} {q : c.C ⟶ c₀.C} (h₀ : IsVariety d f₀) (hp : IsPullback p f f₀ (spectrumMap₂ (LocalizedIntegers.toK w))) (hq : IsPullback q c.g c₀.g (spectrumMap₂ (LocalizedIntegers.toK w)))
    (s₁ : q ≫ c₀.c₁ = c.c₁ ≫ p) (s₂ : q ≫ c₀.c₂ = c.c₂ ≫ p) (i : ℕ) {g : G} (hg : g ∈ Gal k) :
    ∃ e : W.H (bc f₀ (LocalizedIntegers.toQ w)) i ≃ₗ[ℚ_[ℓ]] W.H (bc f (algebraMap k Qb)) i,
      action W c i * W.gal f (algebraMap k Qb) i g = e.conj (W.op c₀ i * W.gal f₀ (LocalizedIntegers.toQ w) i g) := by
  have sp := ShimuraTowerCohomology.smoothProjective_baseChange (LocalizedIntegers.toQ w) h₀.sp
  let e : W.H (bc f₀ (LocalizedIntegers.toQ w)) i ≃ₗ[ℚ_[ℓ]] W.H (bc f (algebraMap k Qb)) i := LinearEquiv.ofLinearMap (W.pull (ShimuraTowerCohomology.isoGen hp).hom i)
    (W.tr (ShimuraTowerCohomology.isoGen hp).hom i) (LinearMap.ext (pull_tr hW sp _ i)) (LinearMap.ext (tr_pull hW sp _ i))
  refine ⟨e, LinearMap.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
  have gal : W.gal f (algebraMap k Qb) i g (W.pull (ShimuraTowerCohomology.isoGen hp).hom i x) = W.pull (ShimuraTowerCohomology.isoGen hp).hom i (W.gal f₀ (LocalizedIntegers.toQ w) i g x) := by
    rw [Coh.gal, Coh.gal, ← LinearMap.comp_apply, ← hW.pull_comp, ← ShimuraTowerCohomology.isoGen_gal hp hg, hW.pull_comp, LinearMap.comp_apply]
  refine (congrArg (action W c i) gal).trans ?_
  exact intertwine hW sp (ShimuraTowerCohomology.finiteEtale_baseChangeMap c.c₂ c.h₂ ⟨c.finite, c.etale⟩) c₀.fe (ShimuraTowerCohomology.isoGen hq).hom (ShimuraTowerCohomology.isoGen hp).hom
    (ShimuraTowerCohomology.isoGen_bcMap hp hq _ c₀.h₁ _ c.h₁ s₁) (ShimuraTowerCohomology.isoGen_bcMap hp hq _ c₀.h₂ _ c.h₂ s₂) i _

omit hW

theorem lefschetz [NumberField k] {c : Correspondence d f} {w : HeightOneSpectrum (𝓞 k)} {σ : Gal(Qb/k)} (model : Extends c w)
    (frobenius : IsFrobenius w σ) : ∃ N : ℕ → ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (W : Coh ℓ), WeilCoh W → (ℓ : 𝓞 k) ∉ w.asIdeal → ∀ᶠ r in atTop,
      ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * LinearMap.trace ℚ_[ℓ] _ (action W c i * W.gal f (algebraMap k Qb) i (up σ⁻¹) ^ r) = N r := by
  obtain ⟨Y, f₀, p, c₀, q, h₀, hp, hq, s₁, s₂⟩ := model
  obtain ⟨𝔓, max, lies, congruence⟩ := frobenius
  let v : UnitarySimilitudeShimura.Over k w := ⟨𝔓, max, lies.over⟩
  have := EtaleCohomologyTheory.Van.trait_OP v.P
  choose s hs using EtaleCohomologyTheory.Van.exists_red v h₀.sp
  have frob : IsFrob k v.P (up σ) := by
    refine ⟨up_mem σ, fun x => ?_⟩
    change σ • x - x ^ Nat.card (𝓞 k ⧸ 𝔓.under (𝓞 k)) ∈ 𝔓
    rw [← lies.over]
    exact congruence x
  refine ⟨fun r => ∑ᶠ z, c₀.cnt v (s z) fun z' => v.Fr r z' z, fun ℓ _ W hW away => ?_⟩
  have away' : (ℓ : 𝓞 Qb) ∉ 𝔓 := fun h => away (by
    rw [lies.over, Ideal.mem_comap, map_natCast]
    exact h)
  filter_upwards [hW.lefschetzWeights k w v f₀ d c₀ s (up σ) h₀.sp away' frob hs] with r hr
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hr.2.trans (map_finsum (Nat.castRingHom ℚ_[ℓ]) hr.1).symm)
  obtain ⟨e, he⟩ := conj_model hW h₀ hp hq s₁ s₂ i (pow_mem (up_mem σ⁻¹) r)
  rw [← FrobeniusEtaleAction.gal_power hW (up_fixes σ⁻¹), he, LinearMap.trace_conj', up_inv]

theorem act_eq (c : Correspondence d f) (i : ℕ) : c.act ℓ i = action (EtaleCohomologyTheory.W ℓ) c i := rfl

theorem galois_eq (i : ℕ) (σ : Gal(Qb/k)) : galois f ℓ i σ = (EtaleCohomologyTheory.W ℓ).gal f (algebraMap k Qb) i (up σ) := pull_eq_gal (EtaleCohomologyTheory.W ℓ)

end Count

open _root_.MainClauses.ArithmeticGeometry.Projector.Count in
theorem st_count : St_count := by
  intro k _ X f d h
  refine ⟨fun c ℓ _ i g => ?_, fun e => ⟨graph h e.left (CategoryTheory.Over.w e), fun ℓ _ i => ?_⟩, fun c v g model frobenius => ?_⟩
  · rw [act_eq, galois_eq]
    exact commute (EtaleCohomologyTheory.weilCoh ℓ) h c i (up_mem g)
  · exact (act_eq _ i).trans (action_graph (EtaleCohomologyTheory.weilCoh ℓ) h _ _ i)
  · obtain ⟨N, hN⟩ := lefschetz model frobenius
    refine ⟨N, fun ℓ _ away => ?_⟩
    filter_upwards [hN ℓ (EtaleCohomologyTheory.W ℓ) (EtaleCohomologyTheory.weilCoh ℓ) away] with r hr
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hr
    rw [act_eq, galois_eq]

end MainClauses.ArithmeticGeometry.Projector
