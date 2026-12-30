import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.PlaceStages
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.OneStage
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.FixedPointLaw
import Gln.GaussianModel.RankTwo.Descent.Modules.FibreDimension
import Gln.GaussianModel.RankTwo.Descent.Modules.SmallerDepth
import Gln.GaussianModel.RankTwo.Descent.Modules.FieldChange
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.ReducedMeans

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Descent Filter Topology ValuedField MeasureTheory

variable {τ : Scale} {L Ω k k₀ : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] [Tensor k₀] {S : GenericSurface Ω} {F : Far W} {f : SitedFieldEmbedding S.const.lin (FieldUltrapower F.𝒰 L)} {P : F.I → Type}
  {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] (𝒯 : Table F f w) (Z : ∀ i, Stage L Ω (P i)) {f' : SitedFieldEmbedding S.const.lin k} {f₀ : SitedFieldEmbedding S.const.lin k₀}
  {u : ∀ i, Weight (P i)} {Γ : F.I → L.Sub Unit} {A : Ω.Sub Unit} {Λ m δ : ℝ} {T : Set Site}
set_option linter.unusedSectionVars false

@[simps] def target : Target (fields F) P own where
  N _ := ⊤
  ker i z := toField F i ((Z i).ker z)
  r i := (Z i).r
  pos i := (Z i).pos
  le _ _ := le_top
  rank i z := by simpa using (Z i).rank z
  flat _ := flat_of_tensor _
  flat_ker _ _ := flat_of_tensor _
  countable := countable_auxSet
  on _ := Class.top _
  on_ker i z := Point.on _ ((Z i).on_ker z)

theorem exists_meaning (𝒱 : Valued S f' F.𝒰 (fields F) w) {σ : SitedFieldEmbedding k₀ k} (comm : σ.comp f₀ = f') {Y : Presented k₀ S} (sites : Y.sites = own)
    (source : Y.source = ⊤) (rel : ∀ n, 𝒱.stages.Takes (target Z).reduce (σ (Y.rel n)) (Y.kernel n) (Y.err n)) : ∃ M : Y.Meaning f₀,
      (∀ (J : k₀.Sub Unit) A δ, M.Takes J A δ ↔ 𝒱.stages.Takes (target Z).reduce (σ J) A δ) ∧
      ∀ {A Λ m}, 𝒱.stages.Holds (target Z).reduce ⊤ A (Y.unit * Λ) (Y.unit * m * (1 - rk A)) → 0 ≤ Λ → On reserved A → M.SpansAt reserved A ⊤ Λ m := by
  have e : (Y.map σ.toPoint).source = ⊤ := by simp [Presented.map, source]
  have p : 𝒱.stages.Presents (target Z).reduce (Y.map σ.toPoint) := ⟨sites, ⟨_, e ▸ 𝒱.stages.const.top, by simp⟩, fun n => ⟨e ▸ le_top, rel n⟩⟩
  refine ⟨(p.meaning.restricts comm).meaning, fun J A δ => ⟨fun h => h.2.2, fun h => ⟨sites ▸ h.off, by simp [e], h⟩⟩, fun h l a => ?_⟩
  refine (p.meaning.restricts comm).spansAt rfl (p.spansAt 𝒱.generic_stages ?_ l countable_reserved disjoint_stage_sites_reserved a (σ.on (Class.top _)))
  rw [e, Lax.map_top, top_inf_eq]; exact h

namespace Table

def Above (u : ∀ i, Weight (P i)) (Γ : F.I → L.Sub Unit) (A : Ω.Sub Unit) (Λ m : ℝ) : Prop :=
  ∀ a, 𝒯.fns.Rep A a → (∀ x, On ownᶜ (a x)) → ∀ ε > 0, ∀ θ > 0, ∀ᶠ i in F.𝒰, ∀ s ≥ θ,
    m ≤ (u i).hull (Λ / (Z i).r) (redMod s (toField F i (Γ i))) (fun z => redMod s (toField F i ((Z i).ker z ⊔ a ⟨i, z⟩))) + ε

def Small (d : F.I → ℝ) (J : F.I → L.Sub Unit) (A : Ω.Sub Unit) (δ : ℝ) : Prop := ∃ B b η, 𝒯.fns.Rep B b ∧ On ownᶜ B ∧ (∀ x, On ownᶜ (b x)) ∧ η + exc B A ≤ δ ∧
  ∀ ε > 0, ∀ᶠ i in F.𝒰, (w i fun z => Q.reductionRankModulo (F.p i, F.v i) (d i) (J i) ((Z i).ker z ⊔ b ⟨i, z⟩)) ≤ (η + ε) * (Z i).r

def HasLaw (g : ∀ i, P i → Lattices.Lat) {f₁ : SitedFieldEmbedding S.const.lin F.K} (𝒬 : Quadrics S f₁) (U : Set Lattices.Lat) : Prop :=
  ∀ (α : Type) [Finite α] (p : α → Equiv.Perm Site) (m), ∀ θ > 0,
    SameMeanRanks (𝒬.w.restrict (𝒬.plane ⁻¹' U)) ((Weight.ulim F.𝒰 w).restrict {z | ∀ᶠ i in F.𝒰, g i (z i) ∈ U}) (fun z => redMod θ (blockOf (𝒬.value z) p m))
      fun z => redMod θ (blockOf ((𝒯.seqs.push F.limit.point f₁).value z) p m)

variable {𝒯 Z Q}

theorem Above.intro {B b Λ' m'} (r : 𝒯.fns.Rep B b) (o : ∀ x, On ownᶜ (b x)) (le : ∀ i, u i ≤ w i) (p : 0 ≤ Λ') (l : Λ' ≤ Λ) (d : m + Λ * dist B A ≤ m')
    (h : ∀ ε > 0, ∀ θ > 0, ∀ᶠ i in F.𝒰, ∀ s ≥ θ,
      m' ≤ (u i).hull (Λ' / (Z i).r) (redMod s (toField F i (Γ i))) (fun z => redMod s (toField F i ((Z i).ker z ⊔ b ⟨i, z⟩))) + ε) :
    𝒯.Above Z u Γ A Λ m := fun a r' o' ε e θ t => by
  have near := (tendsto_mean (𝒯.fns.dist r r')).const_mul Λ
  filter_upwards [h _ (half_pos e) θ t, near.eventually_le_const (lt_add_of_pos_right _ (half_pos e))] with i h near s k
  have r0 := (Z i).pos; have Λ0 := p.trans l
  have x {a b : L.Sub Unit} (o : On ownᶜ a) (o' : On ownᶜ b) (z) : exc ((Z i).ker z ⊔ a) ((Z i).ker z ⊔ b) ≤ (Z i).r * exc a b := by
    have := (flat_of_tensor ((Z i).ker z)).excess_pow_sup (On.indep o ((Z i).on_ker z) disjoint_compl_left) (On.indep o' ((Z i).on_ker z) disjoint_compl_left)
    rw [pow_unit] at this
    grw [← (Z i).rank z, mul_comm, ← this, excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, zero_add]; exact exc_nonneg ..
  have y := (abs_le.1 ((u i).abs_hull_sub_le (Λ := Λ / (Z i).r) (redMod s (toField F i (Γ i))) (redMod s (toField F i (Γ i)))
    (fun z => redMod s (toField F i ((Z i).ker z ⊔ b ⟨i, z⟩))) fun z => redMod s (toField F i ((Z i).ker z ⊔ a ⟨i, z⟩)))).2
  grw [dist_self, Weight.apply_le (le i) fun _ => dist_nonneg, (w i).mono (g := fun z => (Z i).r * dist (b ⟨i, z⟩) (a ⟨i, z⟩)) fun z => by
    grw [Spec.dist_le, Spec.dist_le, dist_eq_excess_add_excess, x (o _) (o' _), x (o' _) (o _), dist_eq_excess_add_excess, mul_add]] at y
  rw [Weight.const_mul, ← mul_assoc, div_mul_cancel₀ _ r0.ne'] at y
  replace h := h s k; grw [l] at h; linarith

theorem exists_copy {s} (o : On ownᶜ A) (e : sys ⊤ A = S.prod s) : ∃ (T : Set Site) (a : (Σ i, P i) → L.Sub Unit), Disjoint own T ∧ (∀ x, On T (a x)) ∧
    𝒯.fns.Rep A a ∧ IsCopy S (fun i z m => toField F i (𝒯.value i z m)) s T A fun i z => toField F i (a ⟨i, z⟩) := by
  obtain ⟨T, B, b, c, d⟩ := exists_isCopy S (K := fun _ => L) 𝒯.value s countable_auxSet
  obtain ⟨g, f, rfl⟩ := exists_perm_of_sys countable_auxSet (On.compl c.on d) o (c.sys.trans e.symm)
  refine ⟨g '' T, fun x => perm g (b x.1 x.2), Site.image_of_fix f ▸ (Set.disjoint_image_iff g.injective).2 d, fun _ => On.image (c.on_value 𝒯.on_value ..) g, ?_⟩
  clear o e d
  induction c with
  | zero => simpa using And.intro 𝒯.fns.bot IsCopy.zero
  | member h m =>
    simpa [perm_mul, Set.image_image] using
      And.intro (𝒯.fns.perm (g * h) (𝒯.member m)) (IsCopy.member (S := S) (v := fun i z m => toField F i (𝒯.value i z m)) (g * h) m)
  | add c c' d x y =>
    replace d := (Set.disjoint_image_iff g.injective).2 d
    simpa [Set.image_union, fun i z => (toField F i).map_sup_of_indep (On.indep (On.image (c.on_value 𝒯.on_value i z) g)
      (On.image (c'.on_value 𝒯.on_value i z) g) d)] using And.intro (𝒯.fns.sup x.1 y.1) (x.2.add y.2 d)

namespace Gives
variable {𝒱 : Valued S f' F.𝒰 (fields F) w}

theorem holds {x} {σ : SitedFieldEmbedding k₀ k} (h : 𝒯.Gives 𝒱 x σ) (big : ∀ᶠ j in 𝒱.l, 1 ≤ j.1) (low : 𝒯.Above Z u Γ A Λ m) (le : ∀ i, u i ≤ w i) (o : On ownᶜ A)
    (p : 0 ≤ Λ) : 𝒱.stages.Holds (target Z).reduce ⊤ A Λ m := by
  obtain ⟨a, T, r, -, d, oa⟩ := 𝒯.fns.exists_off countable_auxSet o
  replace oa x := On.compl (oa x) d
  refine .intro p 𝒱.stages.const.top (h.values r) (fun _ => Point.on _ (Point.on _ (oa _))) fun ε e => ?_
  filter_upwards [big, 𝒱.index.eventually (low a r oa ε e 1 one_pos)] with ⟨s, i⟩ big low
  have := (Z i).pos
  grw [low s big, zero_add, sub_le_iff_le_add', add_le_add_iff_right, (u i).hull_mono_left _ le_rfl le_top]
  refine Weight.hull_le_hull _ (fun J _ => mul_le_mul_of_nonneg_left ((Weight.apply_le (le i) fun _ => exc_nonneg ..).trans
    ((w i).share_mono (fun z => ?_) le_rfl)) (by positivity)) (div_nonneg p this.le)
  exact sup_le ((redMod s).mono ((toField F i).mono le_sup_left)) ((redMod s).mono ((toField F i).mono le_sup_right))

variable {k : Lin} [Tensor k] [ValuedField k] {f' : SitedFieldEmbedding S.const.lin k} {𝒱 : Valued S f' F.𝒰 (fields F) w} {σ : SitedFieldEmbedding F.K k} (h : 𝒯.Gives 𝒱 F.limit.point σ)
  {f₁ : SitedFieldEmbedding S.const.lin F.K} {𝒬 : Quadrics S f₁} {g : ∀ i, P i → Lattices.Lat} {U : Set Lattices.Lat}
include h

theorem hasLaw (deep : 𝒱.IsDeep) (s : IsScalingEmbedding σ 1) (law : 𝒯.HasLaw g 𝒬 U) :
    𝒱.HasLaw σ (fun i => (w i).restrict (g i ⁻¹' U)) 𝒬.toSample (𝒬.w.restrict (𝒬.plane ⁻¹' U)) := fun α ι κ _ _ _ p m φ c _ C e θ o => by
  simp only [test_eq_rk (K := F.K) _ _ o, Lax.map_prod, (law α p m θ o).test]
  refine tendsto_restrict w (fun i => g i ⁻¹' U) fun z => ?_
  rw [h.value, ← Lax.map_prod, ← test_eq_rk _ _ o]
  convert deep.test φ (fun i => (blockOf (fun m => toField F i (𝒯.value i (z i) m)) p m).prod (c i)) o using 2
  have l (m) := h.lim fun i => 𝒯.value i (z i) m
  nth_rw 1 [← mul_one θ, ← s.test_eq _ _ o]
  congr 1; simp only [Valued.lim] at l e ⊢; rw [ultralimit_prod₂]; simp [blockOf, l, e]

theorem fills {Y : Presented F.K S} {M : Y.Meaning f₁} (means : 𝒱.Means (target Z) σ M) (steady : 𝒬.Steady 𝒬.w) {𝒜} (dense : volume.MeasureDense 𝒜) (alg : IsSetAlgebra 𝒜)
    (law : ∀ V ∈ 𝒜, 𝒯.HasLaw g 𝒬 V) (mem : U ∈ 𝒜) {s ε} (o : On ownᶜ A) (e : sys ⊤ A = S.prod s) (Λ0 : 0 ≤ Λ)
    (low : 𝒯.Above Z (fun i => (w i).restrict (g i ⁻¹' U)) Γ A (Y.unit * Λ) (Y.unit * (1 - rk A) * (Λ * volume.real U - ε))) :
    ∃ T : Set Site, T.Countable ∧ Disjoint own T ∧
      ∀ X, X.Countable → own ∪ T ⊆ X → (∀ i, On X (Γ i)) → M.fibre.Fills 𝒬 X (red (F.limit.lim Γ)) A Λ (U.indicator fun _ => Λ) ε := by
  obtain ⟨T, a, d, oa, r, copy⟩ := 𝒯.exists_copy o e
  rw [← h.value] at copy
  replace oa x := On.compl (oa x) d
  replace law V m := h.hasLaw means.deep means.scales (law V m)
  refine ⟨T, copy.countable, d, fun X c l ox => ?_⟩
  have : HasLim Γ := .of_on c ox
  have u0 := Y.pos; have a0 := sub_nonneg.2 (rk_le_one A)
  refine Valued.fills copy d Λ0 means c l (fun i => Point.on _ (ox i)) (h.lim Γ) (fun _ => le_top) steady fun U' m' η p => ?_
  obtain ⟨ζ, z, small⟩ := exists_pos_mul_lt p (1 + Y.unit * Λ * (1 - rk A))
  obtain ⟨V, v, near⟩ := dense.approx U' m' (by finiteness) ζ z
  replace near : volume.real (symmDiff V U') ≤ ζ := symmDiff_comm V U' ▸ (ENNReal.toReal_lt_of_lt_ofReal near).le
  have z' : 0 ≤ Y.unit * Λ * (1 - rk A) * ζ := by positivity
  have mU := dense.measurable U mem; have mV := dense.measurable V v
  refine ⟨V, _, mV, by linarith, fun i => Weight.restrict_le _ _, law V v, Valued.FibreAbove.of_le (u := fun i => (w i).restrict (g i ⁻¹' U))
    (m := Y.unit * (1 - rk A) * (Λ * volume.real U - ε)) copy d (by positivity) (fun ε e => ?_) (fun _ => le_top) (fun i => ?_)
    (law _ (alg.sdiff_mem mem v)).mass.atMost ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with θ (p : 0 < θ)
    filter_upwards [low a r oa ε e θ p] with i h
    have x z := (Z i).on_ker z
    simpa only [target_r, target_ker, fun z => (toField F i).map_sup_of_indep (On.indep_compl (x z) (oa ⟨i, z⟩)),
      fun z => (redMod_indep p ((toField F i).on (x z)) ((toField F i).on (oa ⟨i, z⟩))).2] using h θ le_rfl
  · rw [← Weight.restrict_union _ (Set.disjoint_sdiff_right.preimage _)]; gcongr; intro z; simp; tauto
  · have x : (𝒬.w.restrict (𝒬.plane ⁻¹' (U \ V))).mass = volume.real (U \ V) := by
      rw [← integral_indicator_one (mU.diff mV), ← 𝒬.law (measurable_one.indicator (mU.diff mV)) ((Bdd.const 1).indicator _)]; exact Weight.restrict_apply ..
    have y : volume.real (U' ∩ U) ≤ volume.real (U ∩ V) + ζ := by
      grw [← near, ← measureReal_union_le]; exact measureReal_mono fun z => by simp [Set.mem_symmDiff]; tauto
    rw [x, setIntegral_indicator mU, setIntegral_const, smul_eq_mul, ← measureReal_inter_add_sdiff (s := U) mV]
    grw [y]; linarith

end Gives

section
variable {f₁ : SitedFieldEmbedding S.const.lin F.K} (h : 𝒯.IsGeneric f₁) {c : ℝ} (unit : F.HasUnit Q c)
include h unit

theorem IsGeneric.exists_shallow (V : ValuedProd F.𝒰 (fields F) fun _ => 1) : ∃ (σ : SitedFieldEmbedding F.K V.K) (𝒱 : Valued S (σ.comp f₁) F.𝒰 (fields F) w),
    𝒱.l = depths F.𝒰 atTop (fun _ => 1) ∧ 𝒱.point = V.point ∧ 𝒯.Gives 𝒱 F.limit.point σ ∧ IsScalingEmbedding σ 1 := by
  have test {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X : F.I → L.Sub ι) [HasLim X] {s} (p : 0 < s) :
      Tendsto (fun i => test s m (toField F i (X i))) F.𝒰 (𝓝 (test s m (F.limit.lim X))) :=
    (F.limit.tendsto_test_lim m X p).congr' (unit.eventually_pos.mono fun i o => (test_toPlace (x := (F.p i, F.v i)) o.2 p ..).symm)
  obtain ⟨σ, 𝒱, l, p, g⟩ := h.exists_valued (eventually_gt_atTop 0) (.of_forall fun _ => one_pos) V.point
    (fun Y => let ⟨X, _, e⟩ := V.exists_lim Y; ⟨ulim _ X, e⟩) (tendsto_deep V) F.limit.point
    (fun _ _ => Function.Surjective.denseRange fun Y => let ⟨X, _, e⟩ := F.limit.exists_lim Y; ⟨ulim _ X, e⟩)
    (fun m X _ => tendsto_depths ((eventually_gt_atTop 0).mono fun s p => by simpa only [mul_one] using test m X p) (tendsto_test_atTop m (F.limit.lim X)))
    (fun _ _ => le_rfl) h.comm
  refine ⟨σ, 𝒱, l, p, g, one_pos, fun m X o => ?_⟩
  obtain ⟨X, _, rfl⟩ := F.limit.exists_lim X
  have := (Valued.isDeep V 𝒱 l p).test m (fun i => toField F i (X i)) o
  rw [g.lim] at this; rw [mul_one]; exact tendsto_nhds_unique this (test m X o)

variable {d : F.I → ℝ} (big : Tendsto d F.𝒰 atTop) {x : Galois.Point (FieldUltrapower F.𝒰 L) k} (hx : Remote.IsReduction F.v (fun i => d i * Q.unit (F.p i, F.v i)) (𝓝[>] 0) x)
  (dense : ∀ (ι : Type) [Finite ι], DenseRange fun X : (FieldUltrapower F.𝒰 L).Sub ι => x X) (comm : ∀ {ι : Type} [Finite ι] (C : S.const.lin.Sub ι), x (f C) = f' C)
include big hx dense comm

theorem IsGeneric.exists_deep {θ} (e : θ = fun i => d i * unitAt W (F.p i, F.v i) Q) (pos : ∀ᶠ i in F.𝒰, 0 < θ i) (V : ValuedProd F.𝒰 (fields F) θ)
    (le : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) X, rk ((F.limit.point X).map m) ≤ rk ((x X).map m)) :
    ∃ (σ : SitedFieldEmbedding k V.K.Res) (𝒱 : Valued S (σ.comp f') F.𝒰 (fields F) w), 𝒱.l = depths F.𝒰 (𝓝[>] 0) θ ∧ 𝒱.point = V.redPoint ∧ 𝒯.Gives 𝒱 x σ ∧
      ∀ {J A δ} [HasLim J], 𝒯.Small Q Z d J A δ → On ownᶜ A → 𝒱.stages.Takes (target Z).reduce (σ (x (ulim F.𝒰 J))) A δ := by
  obtain ⟨σ, 𝒱, l, p, g⟩ := h.exists_valued (d := 𝓝[>] 0) self_mem_nhdsWithin pos V.redPoint
    (fun Y => by obtain ⟨Y, rfl⟩ := red_surjective Y; obtain ⟨X, _, rfl⟩ := V.exists_lim Y; exact ⟨ulim _ X, rfl⟩) (tendsto_shallow V) x dense
    (fun m X _ => tendsto_map'_iff.2 <| Arithmetic.ArithmeticSynthesis.tendsto_means hx
      ((big.eventually_ge_atTop 0).mono fun _ p => mul_nonneg p (Square.Crossings.unit_nonneg _)) tendsto_id m X fun s o ε q => by
        filter_upwards [unit.eventually_pos, pos] with i ⟨_, u⟩ p
        refine (dist_eq_zero.2 ((test_toPlace (x := (F.p i, F.v i)) u (mul_pos o p) m (X i)).trans ?_).symm).trans_lt q
        exact congrArg (Arithmetic.ArithmeticSynthesis.meanAt (F.v i) · m (X i)) (by simp only [e, unitAt]; field))
    (fun m X => le m X) comm
  refine ⟨σ, 𝒱, l, p, g, fun ⟨B, b, η, r, o, o', le, small⟩ off => ?_⟩
  rw [← g.lim]
  refine (𝒱.takes (target Z) (g.values r) o (fun _ _ => Point.on _ (o' _)) (fun _ => le_top) fun ε q => ?_).mono le_rfl off le
  rw [l, eventually_depths]
  filter_upwards [Ioc_mem_nhdsGT one_pos] with s ⟨s0, s1⟩
  filter_upwards [small ε q, pos, big.eventually_gt_atTop 0] with i small p d0
  subst e
  have q := mul_pos s0 p
  simp only [← excMod_toPlace (W := W) ((pos_iff_pos_of_mul_pos p).1 d0) d0] at small
  refine le_trans (Weight.mono _ (fun z => excMod_le_excMod q (mul_le_of_le_one_left p.le s1) le_rfl
    ((toField F i).map_sup_of_indep (On.indep_compl ((Z i).on_ker z) (o' ⟨i, z⟩))).le) ?_ ?_) small <;>
    exact .of_mem fun _ => ⟨excMod_nonneg _ _ (le_of_lt ‹_›), (excMod_le_rk _ _ ‹_›).trans (rk_le_one _)⟩

theorem IsGeneric.exists_meanings {y : Galois.Point k F.K} (hy : ∀ {ι : Type} [Finite ι] (X : (FieldUltrapower F.𝒰 L).Sub ι), y (x X) = F.limit.point X) {e : SitedFieldEmbedding k₀ k}
    (he : e.comp f₀ = f') {Y : Presented k₀ S} (sites : Y.sites = own) (source : Y.source = ⊤)
    (rel : ∀ n, ∃ J, HasLim J ∧ e (Y.rel n) = x (ulim F.𝒰 J) ∧ 𝒯.Small Q Z d J (Y.kernel n) (Y.err n)) :
    ∃ (M₀ : Y.Meaning f₀) (M : (Y.map (y.comp e.toPoint)).Meaning f₁), (∀ (J : k₀.Sub Unit) A δ, M₀.Takes J A δ → M.Takes (y (e J)) A δ) ∧
      (∀ {u Γ A Λ m}, 𝒯.Above Z u Γ A (Y.unit * Λ) (Y.unit * m * (1 - rk A)) → (∀ i, u i ≤ w i) → 0 ≤ Λ → On reserved A → M₀.SpansAt reserved A ⊤ Λ m) ∧
      ∃ (V : ValuedProd F.𝒰 (fields F) fun _ => 1) (σ : SitedFieldEmbedding F.K V.K) (𝒱 : Valued S (σ.comp f₁) F.𝒰 (fields F) w),
        𝒯.Gives 𝒱 F.limit.point σ ∧ 𝒱.Means (target Z) σ M := by
  have large : Tendsto (fun i => d i * unitAt W (F.p i, F.v i) Q) F.𝒰 atTop := big.atTop_mul_pos unit.pos unit.tendsto
  have pos := large.eventually_gt_atTop 0
  obtain ⟨V, -⟩ := exists_valuedProd F.𝒰 (fields F) (θ := fun _ => 1) (.of_forall fun _ => one_pos)
  obtain ⟨D, -⟩ := exists_valuedProd F.𝒰 (fields F) pos
  obtain ⟨σ, 𝒱, l, p, g, scales⟩ := h.exists_shallow unit V
  obtain ⟨σ', 𝒟, l', p', g', takes⟩ := h.exists_deep (Z := Z) unit big hx dense comm rfl pos D fun m X => by grw [← hy, y.map_le, y.rk_eq]
  obtain ⟨z, hz⟩ := ValuedLimit.exists_rescale_red (t := fun i => Tests.of (fields F i)) D V (.of_forall fun _ => Tests.mono_of) (.of_forall fun _ => one_pos)
    (by simpa using large)
  have square {ι : Type} [Finite ι] (X : k.Sub ι) : z (σ' X) = σ (y X) :=
    (dense ι).induction_on X (isClosed_eq (z.continuous.comp σ'.continuous) (σ.continuous.comp y.continuous)) fun X => by
      obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
      rw [hy, ← g.lim, ← g'.lim, Valued.lim, Valued.lim, p, p']; exact hz _
  have deeper {J : k.Sub Unit} {A δ} (t : 𝒟.stages.Takes (target Z).reduce (σ' J) A δ) : 𝒱.stages.Takes (target Z).reduce (σ (y J)) A δ := by
    refine square J ▸ Valued.takes_of_deeper z (Point.ext fun _ _ C => ?_) (Point.ext fun _ _ X => ?_) (g.value.trans g'.value.symm) (fun u m c => ?_) t
    · exact (square (f' C)).trans (by rw [← comm, hy, h.comm]; rfl)
    · obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; rw [p, p']; exact hz X
    obtain ⟨s, m, o⟩ := ((eventually_depths.1 (l' ▸ m)).and eventually_mem_nhdsWithin).exists
    exact l ▸ eventually_depths.2 (.of_forall fun t => (((large.const_mul_atTop o).eventually_ge_atTop (c * (t * 1))).and m).mono fun _ h => ⟨_, h⟩)
  have true (n) : 𝒟.stages.Takes (target Z).reduce (σ' (e (Y.rel n))) (Y.kernel n) (Y.err n) := by
    obtain ⟨J, _, e, small⟩ := rel n
    exact e ▸ takes small (sites ▸ (Y.off n).2)
  obtain ⟨M₀, t₀, spans⟩ := exists_meaning Z 𝒟 (σ := σ'.comp e) (f₀ := f₀) (he ▸ rfl) sites source true
  obtain ⟨M, t, -⟩ := exists_meaning Z 𝒱 (Y := Y.map (y.comp e.toPoint)) rfl sites (by simp [Presented.map, source]) fun n => deeper (true n)
  refine ⟨M₀, M, fun _ _ _ k => (t ..).2 (deeper ((t₀ ..).1 k)), fun low le p o => spans (g'.holds ?_ low le (On.compl o disjoint_stage_sites_reserved) (mul_nonneg Y.pos.le p)) p o,
    V, σ, 𝒱, g, Valued.isDeep V 𝒱 l p, scales, rfl, sites, by simp [Presented.map, source, target, Valued.lim], (t ..).1⟩
  exact l' ▸ eventually_depths.2 (eventually_nhdsWithin_of_forall fun s o => (large.const_mul_atTop o).eventually_ge_atTop 1)

end
end Table
end RankTwoForms.Lift.Near
