import Gln.GaussianModel.RankTwo.Descent.Modules.FibreRelationLaw
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HallLemma
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableValuedFamilies

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Equiv Points
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [ValuedField k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {I : Type} {𝒰 : Ultrafilter I}
  [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {P : I → Type} {w u : ∀ i, Weight (P i)} {𝒱 : Valued S f 𝒰 K w}
  {Λ m δ : ℝ} {T R X : Set Site}
set_option linter.unusedSectionVars false

@[simps toMeaning sites source] def Presented.Meaning.fibre {Y : Presented k S} (M : Y.Meaning f) : Y.Fibre f where
  toMeaning := M
  sites := Y.sites
  countable := Y.countable
  subset := le_rfl
  source := Y.source
  basis := relOfMat 1 ⊓ Y.source.comap .fst
  on_basis := Class.inf _ (Class.relOfMat _) (Class.comap _ Y.on_source)
  iso := by constructor <;> ext <;> simp only [mem_map_fst, mem_map_snd, mem_comap_inl, mem_comap_inr] <;> simp +contextual [eq_comm]

theorem Presented.Meaning.fibre_basis {Y : Presented k S} (M : Y.Meaning f) {J} (l : J ≤ Y.source) : M.fibre.basis.relImage J = J := by
  ext x; simpa [fibre] using @l x

theorem Target.mul_hull_le {L : I → Lin} [∀ i, Sited (L i)] (τ : Target L P T) {i} (u : Weight (P i)) {x g g' d Z : (L i).Sub Unit} {a Y : P i → _} (j)
    (c : X.Countable) (sub : T ⊆ X) (ox : On X x) (oa : ∀ z, On (X \ T) (a z)) (og : On Tᶜ g) (og' : On Xᶜ g') (od : On Tᶜ d) (oY : ∀ z, On Tᶜ (Y z)) (q : Flat g')
    (le : Z ≤ τ.N i) (p : 0 ≤ Λ) : (1 - rk g') * u.hull (Λ / τ.r i) x (fun z => τ.ker i z ⊔ a z) ≤ exc (x ⊓ g) (j ⊔ τ.N i ⊓ d) + exc j Z + exc x (x ⊓ g ⊔ x ⊓ g') +
      Λ * ((u fun z => exc Z (τ.ker i z ⊔ Y z)) / τ.r i + u fun z => exc d (Y z) + (exc g (a z) - exc g (Y z) + exc (a z ⊓ g) (Y z))) := by
  have r := τ.pos i
  have h z : exc ((Z ⊔ τ.N i ⊓ d) ⊓ g) (τ.ker i z ⊔ a z) ≤ exc Z (τ.ker i z ⊔ Y z) + τ.r i * (exc d (Y z) + (exc g (a z) - exc g (Y z) + exc (a z ⊓ g) (Y z))) := by
    have h₁ := τ.excess_ker_pow_sup_le (i := i) (Z := (Z ⊔ τ.N i ⊓ d) ⊓ g) (B := a z) (by rw [pow_unit]; order) (Class.inf _ (oY z) og) (by sites [oa z]) z
    have h₂ := τ.excess_ker_pow_sup_le (i := i) (Z := τ.N i ⊓ d) (by simp) od (oY z) z
    have h₃ : exc (Y z ⊓ g) (a z) = exc g (a z) - exc g (Y z) + exc (a z ⊓ g) (Y z) := by simp only [excess_eq_rank_sub_rank_inf₂, inf_comm, inf_left_comm]; ring
    rw [(τ.flat_ker i z).sup_inf (On.indep_compl (τ.on_ker i z) (oY z)).symm (On.indep_compl (τ.on_ker i z) og).symm] at h₁
    rw [excess_eq_zero₂.2 (show τ.N i ⊓ d ≤ _ ⊔ d by order)] at h₂
    grw [excess_inf_inf, excess_sup_le₂ Z, h₂, h₃, excess_eq_zero₂.2 (le_sup_right (b := g)), pow_unit] at h₁
    linarith
  grw [Descent.mul_hull_le u c ox (fun z => by sites [oa z, τ.on_ker i z]) og' q (by positivity) g, u.hull_le _ _ _ ((Z ⊔ τ.N i ⊓ d) ⊓ g), Weight.share, u.mono h,
    excess_inf_le₂ (x ⊓ g), excess_eq_zero₂.2 (inf_le_right (a := x)), excess_triangle₄ (x ⊓ g) (j ⊔ τ.N i ⊓ d) (Z ⊔ _), excess_sup_right_le]
  rw [Weight.map_add, Weight.const_mul]; apply le_of_eq; field

private theorem generic_values_condition_sample {Q : Sample S f} {q} (h : Q.IsGeneric q) {B : Ω.Sub Unit} {b} [HasLim b] (a : Q.Values q (fnOver S f B) b) : q.IsMeanExchangeable b :=
  .of_turn fun g ε e => by
    obtain ⟨Θ, c, -, -, d⟩ := S.swaps g ∅ Set.countable_empty (by simp) (X := B) trivial ε e
    refine ⟨f (S.const.toLin Θ), (h.mean_dist (X := fnOver S f (turn Θ B)) ?_ (Tracks.copy a g)).trans_lt ?_⟩
    · rw [← fnEmb_apply, map_turn, fnEmb_apply, fnOver_const S f c]
      have k := Q.values_const q (packAlong Unit (f (S.const.toLin Θ)))
      rw [Hom.map_packAlong] at k
      unfold turn pack left inter
      exact (Tracks.inf k ((Tracks.finsetInf (fun i : Unit => Tracks.comap a (.pull (·, i))) _).comap .fst)).map .snd
    · simpa only [← fnEmb_apply, ← (fnEmb S f).map_perm, (fnEmb S f).dist_eq] using d

private theorem rankModulo_le_of_general_subspace {ρ} {N N' a b : k.Sub Unit} {G H D : k.Res.Sub Unit} {r t : ℝ} (iso : GraphIso ρ ⊥ N ⊥ N') (oρ : On T ρ) (ob : On T b) (oa : On Tᶜ a)
    (i : Indep H (red a)) (hG : G ≤ red N') (hD : D ≤ red N') (rH : rk H = min r (rk G)) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    exc D (red (ρ.relImage (a ⊔ b))) + (rk H * (1 - t) - exc H (red (ρ.relImage (a ⊔ b)))) ≤
      exc D (red a ⊔ red (ρ.relImage b)) + (rk H - exc G (red (ρ.relImage b))) * (1 - t) +
        (|min (min r (rk G)) (exc G (red (ρ.relImage b))) - exc H (red (ρ.relImage b))| + |exc N b - r| + |rk a - t|) := by
  have h₁ : (red (ρ.relImage b) ⊔ red a) ⊓ red N' ≤ red (ρ.relImage (a ⊔ b)) := by
    rw [sup_inf_assoc_of_le _ (red.mono iso.relImage_le), ← iso.target, ← red.map_inf_of_indep (by sites)]
    grw [(flat_of_tensor a).inf_le_relImage (by sites)]
    exact sup_le (red.mono (relImage_mono le_rfl le_sup_right)) (red.mono (relImage_mono le_rfl le_sup_left))
  replace h₁ := (excess_mono₃ (le_refl D) h₁).trans (excess_inf_le₂ ..)
  rw [excess_eq_zero₂.2 hD, sup_comm _ (red a)] at h₁
  have h₂ := excess_mono₃ (le_refl H) (red.mono ((flat_of_tensor a).relImage_sup_le (X := b) (R := ρ) (by sites) (by sites)))
  rw [pow_unit, sup_comm a (ρ.relImage b), red.map_sup_of_indep (by sites), (flat_of_tensor _).rankModulo_sup_flat_eq_mul_corank i (red.indep (by sites)), red.rk_eq] at h₂
  have h₃ : exc G (red (ρ.relImage b)) ≤ exc N b := by grw [hG, Spec.excess_spec_le, ← iso.relImage_source, iso.excess_relImage le_rfl bot_le]
  have h₄ := excess_le_rk₂ G (red (ρ.relImage b))
  have h₅ := (excess_le_rk₂ H (red (ρ.relImage b))).trans (rk_le_one H)
  have h₆ := exc_nonneg H (red (ρ.relImage b))
  generalize exc G (red (ρ.relImage b)) = x, exc H (red (ρ.relImage b)) = y at *
  have h₇ : x - y ≤ |min (min r (rk G)) x - y| + |exc N b - r| := by grind
  nlinarith [abs_nonneg (rk a - t), le_abs_self (rk a - t), add_nonneg (abs_nonneg (min (min r (rk G)) x - y)) (abs_nonneg (exc N b - r))]

theorem restrict_le_add {P : Type} (w : Weight P) (U V : Set P) {φ : P → ℝ} (h : ∀ z, |φ z| ≤ 1) : w.restrict V φ ≤ w.restrict U φ + w.prob (symmDiff V U) := by
  have : Bdd φ := ⟨1, h⟩
  simpa [Weight.restrict_apply] using w.le_add_prob (f := V.indicator φ) (g := U.indicator φ) (c := 1) (symmDiff V U) (by grind [Set.indicator]) (by grind [Set.indicator])
    (this.indicator _) (this.indicator _)

namespace Valued
variable [∀ i, (w i).IsMean] {τ : Target K P T} {k₀ : Lin} [Tensor k₀] [ValuedField k₀] {f₀ : SitedFieldEmbedding S.const.lin k₀} {σ : SitedFieldEmbedding k₀ k} {Y : Presented k₀ S}
  {M : Y.Meaning f₀} {s : Multiset Member} {A : Ω.Sub Unit} {a : ∀ i, P i → (K i).Sub Unit} {x : ∀ i, (K i).Sub Unit}

variable (𝒱 τ σ M) in
structure Means : Prop where
  deep : 𝒱.IsDeep
  scales : IsScalingEmbedding σ 1
  comm : σ.comp f₀ = f
  sites : Y.sites = T
  source : 𝒱.lim τ.N = σ Y.source
  takes {J : k₀.Sub Unit} {A δ} : M.Takes J A δ → 𝒱.stages.Takes τ.reduce (σ J) A δ

theorem IsDeep.means (deep : 𝒱.IsDeep) {Y : Presented k S} (p : 𝒱.stages.Presents τ.reduce Y) (source : Y.source = 𝒱.lim τ.N) : 𝒱.Means τ (.id k) p.meaning :=
  ⟨deep, .id, rfl, p.sites, source.symm, And.right⟩

variable (𝒰 u τ a x Λ m) in
def FibreAbove : Prop := ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰,
  m ≤ (u i).hull (Λ / τ.r i) (redMod θ (x i)) (fun z => redMod θ (τ.ker i z) ⊔ redMod θ (a i z)) + ε

variable (copy : IsCopy S 𝒱.value s R A a) (dis : Disjoint T R) (Λ0 : 0 ≤ Λ)

section
include copy dis Λ0

theorem FibreAbove.of_le {u₁ u₂ : ∀ i, Weight (P i)} {η m' : ℝ} (low : FibreAbove 𝒰 u Λ m τ a x) (nx : ∀ i, x i ≤ τ.N i) (le : ∀ i, u i ≤ u₁ i + u₂ i)
    (mass : AtMost 𝒰 (fun i => (u₂ i).mass) η) (hm : m' ≤ m - η * (Λ * (1 - rk A))) : FibreAbove 𝒰 u₁ Λ m' τ a x := fun ε e => (low _ (half_pos e)).mono fun θ h => by
  filter_upwards [h, mass.mul_const (mul_nonneg Λ0 (sub_nonneg.2 (rk_le_one A))) _ (half_pos e)] with i h mass
  have r := τ.pos i
  grw [(u i).hull_le_hull_add (w' := u₁ i) (Λ' := Λ / τ.r i) (B := fun z => redMod θ (τ.ker i z) ⊔ redMod θ (a i z)) (ε := (u₂ i).mass * (Λ * (1 - rk A))) fun J j => ?_] at h
  · linarith
  have b z : exc J (redMod θ (τ.ker i z) ⊔ redMod θ (a i z)) ≤ τ.r i * (1 - rk A) := by
    simpa [excess_of_ge₂ le_top, excess_eq_zero₂.2 le_top, copy.rk_value 𝒱.on_value 𝒱.rk_value] using τ.reduce.excess_ker_pow_sup_le (i := (θ, i)) (Z := J)
      (by simpa using j.trans ((redMod θ).mono (nx i))) (Class.top _) ((redMod θ).on (On.compl (copy.on_value 𝒱.on_value i z) dis)) z
  grw [Weight.share, le i _ (by fun_prop) fun _ => exc_nonneg .., Weight.add_apply, (u₂ i).le_mass_mul b, Weight.share]
  apply le_of_eq; field

variable (means : 𝒱.Means τ σ M) (c : X.Countable) (sub : T ∪ R ⊆ X) (ox : ∀ i, On X (x i)) {C : k₀.Sub Unit} (hC : 𝒱.lim x = σ C)
include means c sub ox hC

set_option maxHeartbeats 400000 in
theorem FibreAbove.le_excess_red_relImage {Q : Sample S f₀} {v q : Weight Q.P} (low : FibreAbove 𝒰 u Λ m τ a x) (law : 𝒱.HasLaw σ u Q v) (gen : Q.IsGeneric q) (st : Q.Steady q)
    (le : v ≤ q) (le' : ∀ i, u i ≤ w i) {J F b G D} {ρ : k₀.Sub (Unit ⊕ Unit)} (t : M.Takes J F δ) (hF : A ≤ F) (val : Q.Values q (fnOver S f₀ F) b)
    (oρ : On Xᶜ ρ) (oG : On Xᶜ G) (oD : On Tᶜ D) (hJ : ρ.relImage J ≤ Y.source) (hG : G ≤ red (ρ.map .snd)) :
    rk G * m ≤ exc (red C ⊓ G) (red (ρ.relImage J) ⊔ red Y.source ⊓ D) +
      Λ * (δ + v fun z => exc D (red (ρ.relImage (b z))) + (rk G * (1 - rk A) - exc G (red (ρ.relImage (b z))))) := by
  have := HasLim.of_on c ox
  have index : Tendsto Prod.snd (depths 𝒰 (𝓝[>] 0) fun _ => 1) 𝒰 := tendsto_snd_depths
  have := Unbounded.of_tendsto index
  obtain ⟨V, rep⟩ := exists_limit_rep_ultralimit (l := depths 𝒰 (𝓝[>] 0) fun _ => 1) Prod.snd (fun j => redMod j.1) (red.comp 𝒱.point)
    (fun Y => by obtain ⟨Y, rfl⟩ := red_surjective Y; exact (𝒱.surjective Y).imp fun _ => congrArg _) fun m X _ =>
    tendsto_depths (eventually_mem_nhdsWithin.mono fun θ p => (means.deep.test m X p).congr fun i => by rw [mul_one]; exact test_eq_rk _ _ p) (tendsto_test_zero ..)
  replace rep {X : ∀ i, (K i).Sub Unit} [HasLim X] {Z} (e : 𝒱.lim X = σ Z) : (V.restrict means.scales.res).Rep (red Z) fun j => redMod j.1 (X j.2) := by
    rw [Limit.restrict_Rep, means.scales.res_red, ← e]; exact rep X
  generalize V.restrict means.scales.res = V at rep
  have lift {G : k₀.Res.Sub Unit} {N} {X : Set Site} (c : X.Countable) (o : On Xᶜ G) (n : On Xᶜ N) (l : G ≤ ValuedField.red N) :
      ∃ H ≤ N, red H = G ∧ ∃ g, HasLim g ∧ 𝒱.lim g = σ H ∧ ∀ i, On Xᶜ (g i) := by
    obtain ⟨⟨T₁, l₁, c₁, o⟩, T₂, l₂, c₂, n⟩ := And.intro (On.exists_countable o) (On.exists_countable n)
    obtain ⟨H, T₃, -, -, d, o, le, rfl⟩ := exists_lift_fresh (Y := Data.sub N) (c₁.union c₂) c (by sites) (On.inl o) (by simpa)
    exact ⟨H, by simpa using le, rfl, 𝒱.exists_lim c (σ.on (by sites))⟩
  obtain ⟨G', -, oG', compl⟩ := (rich_top (Ω := k₀.Res)).exists_isCompl_off auxiliaryOperator_top c oG
  obtain ⟨G, hg, rfl, g, _, eg, og⟩ := lift c oG (Class.map _ oρ) hG
  obtain ⟨G', -, rfl, g', _, eg', og'⟩ := lift c oG' (Class.top _) (by simp)
  obtain ⟨D, -, rfl, d, _, ed, od⟩ := lift τ.countable oD (Class.top _) (by simp)
  obtain ⟨j, _, ej, -⟩ := 𝒱.exists_lim (X := σ (ρ.relImage J)) Set.countable_empty (by simp)
  have steady Y : Tendsto (fun j : ℝ × I => v fun z => excMod j.1 Y (ρ.relImage (b z))) (depths 𝒰 (𝓝[>] 0) fun _ => 1) _ :=
    have := gen.isMean
    tendsto_depths (.of_forall fun _ => by simp) (v.steady_iff.1 ((st.allSteady val ρ).of_le (p := zero_le_one) fun f b p => by simpa using le f b p) Y)
  obtain ⟨r, _, er, oρ⟩ := 𝒱.exists_lim c (σ.on oρ)
  have (n : Bool) : HasLim (n.rec d g : ∀ i, (K i).Sub Unit) := by cases n <;> assumption
  have sum : 1 - rk (red G') = rk (red G) := sub_eq_of_eq_add (by rw [rk_add_of_isCompl compl]; simp)
  have oC : On X (red C) := red.on (σ.on_iff.1 (hC ▸ 𝒱.point.on (on_ultralimit (.of_forall ox))))
  have split : exc (red C) (red C ⊓ red G ⊔ red C ⊓ red G') = 0 := by rw [← (On.indep_compl oC oG).inf_sup (On.indep_compl oC oG'), compl.sup_eq_top]; simp
  have small {x y : ℝ} (h : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 6), x + Λ * δ ≤ y + (rk (red G) * ε + ε + Λ * ((δ + 2 * ε ^ 2) / (1 - 6 * ε) + 8 * ε))) : x ≤ y := by
    simpa using continuousWithinAt_const.closure_le (x := 0) (by simp) (ContinuousAt.continuousWithinAt (by fun_prop (disch := simp))) h
  refine small fun ε ⟨ε0, ε1⟩ => ?_
  have all := le_of_tendsto_of_tendsto (((V.rk (rep eg')).const_sub 1).mul_const (m - ε))
    ((((V.exc (V.inf (rep hC) (rep eg)) (V.sup (rep ej) (V.inf (rep means.source) (rep ed)))).add_const ε).add
      (V.exc (rep hC) (V.sup (V.inf (rep hC) (rep eg)) (V.inf (rep hC) (rep eg'))))).add
      ((((steady D).add (((law.mass.comp index).mul ((V.rk (rep eg)).mul_const (1 - rk A))).sub (steady G))).add_const
        ((δ + 2 * ε ^ 2) / (1 - 6 * ε) + 8 * ε)).const_mul Λ)) ?_
  · rw [sum, split] at all
    simp only [Weight.share, Weight.map_add, Weight.map_sub, Weight.const] at all ⊢; linarith
  refine eventually_depths.2 ?_
  filter_upwards [law.exists_layers means.deep means.scales means.comm gen le (means.takes t) copy hF val r j g (fun n : Bool => n.rec d g) (fun i => by sites [oρ i])
    (D := fun n : Bool => n.rec D G) er (Bool.rec ed eg) (by rw [ej, er, means.source]; simpa using σ.mono hJ) (by rw [eg, er]; simpa using σ.mono hg) ε0 ε1,
    low ε ε0, self_mem_nhdsWithin] with θ h low p
  filter_upwards [h, low] with i ⟨Z, nZ, Y, oY, h₁, h₂, h₃, h₄⟩ low
  rw [mul_one]
  have oa := copy.on_value 𝒱.on_value i
  have h := τ.reduce.mul_hull_le (i := (θ, i)) (u i) (a := fun z => redMod θ (a i z)) (g := redMod θ (g i)) (redMod θ (j i)) c (by sites) ((redMod θ).on (ox i))
    (fun z => (redMod θ).on (by sites [oa z])) ((redMod θ).on (by sites [og i])) ((redMod θ).on (og' i)) ((redMod θ).on (od i)) oY (flat_redMod _ _) nZ Λ0
  have e z : exc (redMod θ (g i)) (redMod θ (a i z)) = rk (redMod θ (g i)) * (1 - rk A) := by
    simpa [copy.rk_value 𝒱.on_value 𝒱.rk_value] using (flat_redMod θ (a i z)).rankModulo_sup_flat_eq_mul_corank (J := ⊥) (On.indep ((redMod θ).on (og i)) ((redMod θ).on (oa z)) (by sites)) (by simp)
  simp only [fun z => (redMod_indep p (Y := g i) (oa z) (by sites [og i])).1] at h₃
  simp only [Target.reduce_N, Target.reduce_ker, Target.reduce_r, e, Weight.map_add, Weight.map_sub, Weight.const, Function.comp] at h ⊢
  replace h₂ := (le' i _ (by fun_prop) fun _ => exc_nonneg ..).trans h₂
  replace h₃ := (le' i _ (by fun_prop) fun _ => exc_nonneg ..).trans h₃
  rw [mul_div_right_comm, ← div_le_iff₀ (τ.pos i)] at h₂
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 low) (sub_nonneg.2 (rk_le_one _))).trans (h.trans ?_)
  gcongr _ + ?_ + _ + _ * ?_
  have h₅ := abs_le.1 (h₄ false); have h₆ := abs_le.1 (h₄ true)
  dsimp only at h₅ h₆; linarith

set_option maxHeartbeats 400000 in
theorem fills (nx : ∀ i, x i ≤ τ.N i) {Q : Quadrics S f₀} (st : Q.Steady Q.w) {μ : Lattices.Lat → ℝ} {e : ℝ}
    (h : ∀ U, MeasurableSet U → ∀ η > 0, ∃ V u, MeasurableSet V ∧ MeasureTheory.volume.real (symmDiff V U) ≤ η ∧ (∀ i, u i ≤ w i) ∧
      𝒱.HasLaw σ u Q.toSample (Q.w.restrict (Q.plane ⁻¹' V)) ∧ FibreAbove 𝒰 u (Y.unit * Λ) (Y.unit * (1 - rk A) * ((∫ x in U, μ x) - e) - η) τ a x) :
    M.fibre.Fills Q X (red C) A Λ μ e := by
  intro U N N' J ρ B a' b G D δ T' meas c' d oρ oB oa ob oG oD iso va vb hG hD t
  refine le_of_forall_pos_le_add fun ε₀ pos => ?_
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt pos (3 * (Y.unit * Λ) + 1)
  obtain ⟨V, u, meas', near, le', law, low⟩ := h U meas ε ε0
  have le := Q.w.restrict_le (Q.plane ⁻¹' V)
  replace near {φ} (h : ∀ z, |φ z| ≤ 1) : Q.w.restrict (Q.plane ⁻¹' V) φ ≤ Q.w.restrict (Q.plane ⁻¹' U) φ + ε := by
    grw [restrict_le_add Q.w (Q.plane ⁻¹' U) _ h, ← near, ← MeasureTheory.integral_indicator_one (meas'.symmDiff meas),
      ← Q.law (measurable_one.indicator (meas'.symmDiff meas)) ((Bdd.const 1).indicator _)]; rfl
  generalize Q.w.restrict (Q.plane ⁻¹' V) = v at le law near
  have u0 := Y.pos
  have α0 := sub_nonneg.2 (rk_le_one A)
  have Λ1 := mul_nonneg u0.le Λ0
  have := HasLim.of_on c ox; have := HasLim.of_on c' ob; have := generic_values_condition_sample Q.generic vb
  have : HasLim fun z => ρ.relImage (b z) := .of_on c' fun z => Class.relImage _ oρ (ob z)
  have hJ := M.le_source t
  have oY := Y.on_source
  simp only [Presented.Meaning.fibre_sites, means.sites] at oa oD oY
  rw [M.fibre_basis hJ, M.fibre_source]
  replace hJ : ρ.relImage J ≤ Y.source := (relImage_mono le_rfl hJ).trans (by
    simpa [relImage_bot, iso.slack] using (flat_of_tensor Y.source).relImage_sup_le (X := ⊥) (R := ρ) (by simp) (by sites))
  have cap := low.le_excess_red_relImage copy dis Λ1 means c sub ox hC law Q.generic st le le' (G := ⊤) (ρ := relOfMat 1) (M.bot (means.sites ▸ On.compl copy.on dis)) le_rfl va
    (Class.relOfMat _) (Class.top _) (Class.top _) (by simp) (by simp [← relImage_top])
  rw [excess_eq_zero₂.2 (by simpa using red.mono (σ.le_iff.1 (hC ▸ means.source ▸ 𝒱.point.mono (ultralimit_mono₄ (.of_forall nx)) : σ C ≤ σ Y.source)))] at cap
  simp only [add_sub_cancel, rk_top, Nat.card_unique, Nat.cast_one, one_mul, zero_add, Weight.const] at cap
  have e₁ := (tendsto_ae_iff (.exc ..)).1 (Q.generic.type.tendsto_excess (Q.values_const Q.w N) vb)
  have e₂ := (tendsto_ae_iff (.rk _)).1 (((fnEmb S f₀).rk_eq A) ▸ Q.generic.type.tendsto_rk va)
  have r0 := exc_nonneg (Fun.const k₀ N) (fnOver S f₀ B)
  have r1 := (excess_le_rk₂ (Fun.const k₀ N) (fnOver S f₀ B)).trans (rk_le_one _)
  generalize exc (Fun.const k₀ N) (fnOver S f₀ B) = r at e₁ r0 r1 ⊢
  obtain ⟨l, g⟩ := exists_isGeneral (r := min r (rk G)) c' c d.symm oG (le_min r0 (rk_nonneg _)) (min_le_right ..)
  have := g.neBot
  have oc z : On T' (ρ.relImage (b z)) := Class.relImage _ oρ (ob z)
  obtain ⟨H, ⟨hH, rH, oH⟩, e₃⟩ := (g.mem.and (g.generates Q.w (fun z => red (ρ.relImage (b z))) (fun z => red.on (oc z)) ε0)).exists
  have main := low.le_excess_red_relImage copy dis Λ1 means c sub ox hC law Q.generic st le le' t le_sup_left ((fnEmb S f₀).map_sup A B ▸ va.sup vb : Q.Values Q.w (fnEmb S f₀ (A ⊔ B)) _)
    (On.compl oρ d) oH oD hJ (iso.target ▸ hH.trans hG)
  grw [v.mono fun z => rankModulo_le_of_general_subspace iso oρ (ob z) (by sites [oa z]) (by sites [red.on (oa z)]) hG hD rH (rk_nonneg A) (rk_le_one A), Weight.map_add,
    le (fun z => _ + |rk (a' z) - _|) (by fun_prop) fun _ => by positivity, excess_mono₃ (inf_le_inf_left _ hH) le_rfl] at main
  have one (X Y : k₀.Res.Sub Unit) : 0 ≤ exc X Y ∧ exc X Y ≤ 1 := ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_one _)⟩
  have n₁ := near (φ := fun z => exc D (red (a' z) ⊔ red (ρ.relImage (b z)))) fun _ => by grind only [abs_le]
  have n₂ := near (φ := fun z => r - exc G (red (ρ.relImage (b z)))) fun _ => by grind only [abs_le]
  simp only [Weight.map_add, Weight.map_sub, Weight.mul_const, Weight.const, e₁, e₂] at main n₂ ⊢
  grw [e₃.le, n₁] at main
  linarith [mul_le_mul_of_nonneg_left cap (sub_nonneg.2 (rH.trans_le (min_le_left ..))), mul_le_mul_of_nonneg_left n₂ (mul_nonneg Λ1 α0),
    mul_le_mul_of_nonneg_left r1 ε0.le, mul_nonneg (mul_nonneg Λ1 ε0.le) (rk_nonneg A)]

end

include Λ0 in
theorem Means.hasDim (means : 𝒱.Means τ σ M) {Q : Quadrics S f₀} (st : Q.Steady Q.w) {μ : Lattices.Lat → ℝ} {e : ℝ}
    (h : ∀ U, MeasurableSet U → ∀ η > 0, ∃ V u, MeasurableSet V ∧ MeasureTheory.volume.real (symmDiff V U) ≤ η ∧ (∀ i, u i ≤ w i) ∧
      𝒱.HasLaw σ u Q.toSample (Q.w.restrict (Q.plane ⁻¹' V)) ∧ ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in 𝒰,
        Y.unit * (S.prod s).rank * ((∫ x in U, μ x) - e) - η ≤ (τ.targetSample i * plain (𝒱.value i) s).hullAt (u i) θ (Y.unit * Λ / τ.r i)) :
    M.fibre.HasDim Q s Λ μ e := by
  obtain ⟨R, A, a, c, d⟩ := exists_isCopy S 𝒱.value s τ.countable
  refine ⟨R, A, c.countable, d.mono_left means.sites.le, c.on, c.sys, fills c d Λ0 means (Y.countable.union c.countable) (by rw [means.sites])
    (fun i => On.inl (means.sites ▸ τ.on i)) means.source (fun _ => le_rfl) st fun U meas η p => ?_⟩
  obtain ⟨V, u, meas, near, le, law, h⟩ := h U meas η p
  refine ⟨V, u, meas, near, le, law, fun ε e => (h.and self_mem_nhdsWithin).mono fun θ ⟨h, q⟩ => h.mono fun i h => le_add_of_le_of_nonneg ?_ e.le⟩
  have := HasLim.of_on c.countable (c.on_value 𝒱.on_value i)
  rw [← c.sample_top_eq_plain 𝒱.on_value, hullAt_product q _ (τ.on _) (τ.on_ker _) (Class.top _) (fun z => On.compl (c.on_value 𝒱.on_value i z) d) (τ.le _)
    (fun _ => rankModulo_red_of_le le_top) (div_nonneg (mul_nonneg Y.pos.le Λ0) (τ.pos _).le), c.rank] at h
  simpa using h

end Valued
end RankTwoForms.Descent
