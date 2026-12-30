import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.ColoursFromCover
import Gln.Motives.AbelianVarieties.Model.Tensor
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter ShtukaTheory.ModelOverPrimes
open AbelianMotives (Z kappa logPrime QGroup)
open AbelianMotives.Cloth (IsRed CurveSquareRulesPrice Realised Almost)
open GaussianFoundations (Lin Sheaves Places Flow)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Onto IsPart)
open GaussianFoundations.Crossings (IsFrob)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd)
open ShtukaTheory.Scaling (Indep)
open scoped ENNReal
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Zn : Zones L} {S : Sites Zn.D} {𝒲 : HeightedPlaceSystem} {𝒵 : Flow}
  {c : GaussianFoundations.Curve L 𝒵} {γ : 𝒵 →ₜ* GalQ}

structure ProductSpaceData (I : 𝒲.In S) (Ω : Type) where
  left : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)
  ψ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)
  prod : IsProd left ψ
  emb : IsEmb left
  right : BoundedLatticeHom (𝒲.L Ω) (L.Sub Unit)
  right_eq (Y) : right Y = ψ (I.sub Y)
  indep (T) : Indep right (left T)
  ht_cond (T) {Y} : 𝒲.ht Y ≠ ∞ → extendedHeight (left T ⊔ right Y) ≤ extendedHeight (left T) + .ofReal (1 - GaussianFoundations.rk (left T)) * 𝒲.ht Y
  rightAt (ω Δ) : BoundedLatticeHom ((𝒲.R ω Δ).L Ω) ((I.site ω).Red Δ)
  right_stability (ω Δ Y) : (I.site ω).red Δ (right Y) = rightAt ω Δ ((𝒲.red ω Δ).sub Y)
  indepAt (ω Δ T) : Indep (rightAt ω Δ) ((I.site ω).red Δ (left T))
  sym (e : Ω ≃ Ω) : ∃ g : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit), GaussianFoundations.Flag.Map.IsEmb g ∧ (∀ T, g (left T) = left T) ∧ (∀ Y, g (right Y) = right (𝒲.map e Y)) ∧
    ∀ (ω : Site S) Δ Y Y', GaussianFoundations.rk (ω.red Δ (g Y) ⊓ ω.red Δ (g Y')) = GaussianFoundations.rk (ω.red Δ Y ⊓ ω.red Δ Y')

variable [Layers S]

theorem exists_productSpaceData (I : 𝒲.In S) (Ω : Type) [Finite Ω] [Nonempty Ω] : Nonempty (ProductSpaceData I Ω) := by
  have p := FiniteCoverTheory.DivisibilityMarkings.Host.isProd (W := L)
  choose e he eq using fun ω Δ => I.red_eq ω Δ Ω
  choose f hf fq ind using fun ω Δ => (I.site ω).exists_factor p Δ
  exact ⟨{
    left := FiniteCoverTheory.DivisibilityMarkings.Host.left
    ψ := FiniteCoverTheory.DivisibilityMarkings.Host.right
    prod := p
    emb := FiniteCoverTheory.DivisibilityMarkings.Host.isEmb_left
    right := I.right Ω
    right_eq := I.right_apply
    indep T Y := (FiniteCoverTheory.DivisibilityMarkings.Host.len_left_inf_right T (I.sub Y)).trans (by rw [TensorSquare₂.len_left, (I.embed Ω).rk_eq])
    ht_cond T Y y := by
      by_cases b : extendedHeight T = ∞
      · rw [FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.ht_left, b, top_add]; exact le_top
      · exact I.ht_cond ⟨T, GaussianFoundations.Flag.eheight_ne_top.1 b, rfl⟩ y
    rightAt ω Δ := TensorSquare₂.hom (GaussianFoundations.Flag.Map.IsEmb.comp (hf ω Δ) (he ω Δ))
    right_stability ω Δ Y := (fq ..).symm.trans (congrArg (f ω Δ) (eq ω Δ Y).symm)
    indepAt ω Δ T Y := by
      rw [Site.len_red, TensorSquare₂.len_left, ← (he ω Δ).rk_eq Y]
      exact ind ω Δ T (e ω Δ Y)
    sym γ := by
      obtain ⟨τ, -, hτ⟩ := I.iso γ
      obtain ⟨g, k, a, b⟩ := (FiniteCoverTheory.DivisibilityMarkings.Host.isEmb_smul τ).exists_tensor
      exact ⟨g, k.embed, a, fun Y => (b _).trans (congrArg _ (hτ Y).symm), fun ω => ω.len_red_inf_emb k⟩ }⟩

theorem measurable_meet (Δ : ℝ) (Y Y' : L.Sub Unit) : Measurable fun ω : Site S => GaussianFoundations.rk (ω.red Δ Y ⊓ ω.red Δ Y') :=
  Site.measurable_red_inf Δ Y Y'

theorem antitone_meet (ω : Site S) (Y Y' : L.Sub Unit) : Antitone fun Δ => GaussianFoundations.rk (ω.red Δ Y ⊓ ω.red Δ Y') := by
  simpa only [Site.len_red_inf] using Layers.antitone ω Y Y'

theorem det (I : 𝒲.In S) (A : Finset Nat.Primes) {Δ : ℝ} (Y Y' : L.Sub Unit) (pos : 0 < Δ) : extendedHeight (Y ⊓ Y') +
    ∑ q ∈ A, ∫⁻ ω, .ofReal (Δ * (GaussianFoundations.rk ((I.site ω).red Δ Y ⊓ (I.site ω).red Δ Y') - GaussianFoundations.rk (Y ⊓ Y'))) ∂𝒲.above q.val ≤ extendedHeight Y + extendedHeight Y' :=
  I.det_sum A pos Y Y'

theorem isRed (ω : Site S) {Δ : ℝ} (pos : 0 < Δ) {φ : GaussianFoundations.Flag.Map (L.Sub Unit) (L.Sub Unit)} (e : IsEmb φ) :
    IsRed ω.v (Δ * ω.ord) ((ω.red Δ).comp φ) := by
  refine ⟨GaussianFoundations.Flag.Map.IsSpec.comp (ω.grade_red Δ) e.embed.toIsSpec, fun X Y => ?_⟩
  have a := mul_pos pos ω.ord_pos
  have k : GaussianFoundations.rk (ω.red Δ (φ X) ⊓ ω.red Δ (φ Y)) =
      GaussianFoundations.rk (GaussianFoundations.Motives.redAt ω.v (Δ * ω.ord) X ⊓ GaussianFoundations.Motives.redAt ω.v (Δ * ω.ord) Y) := by
    rw [ω.len_red_inf_emb e, ω.len_red_inf, ω.share_of_pos pos]; exact rfl
  rw [GaussianFoundations.Flag.Map.comp_apply, GaussianFoundations.Flag.Map.comp_apply, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, k, ω.len_red, e.embed.rk_eq,
    GaussianFoundations.SlidingFunctions.Curves.excTo_eq_locDist _ _ _ a.le, ω.regular.locDist_eq a]
  simp only [GaussianFoundations.rk_inf_eq_dist, GaussianFoundations.Spec.rk_eq]
  ring

omit [Layers S] in
theorem ae_allPlaces_of_site (I : 𝒲.In S) {P : PrimePlace L → Prop} (h : ∀ᵐ ω, P (I.site ω).x) : ∀ᵐ x ∂allPlaces Zn.D, P x := by
  rw [← (Site.measurePreserving_x (S := S)).map_eq, Site.measurableEmbedding_x.ae_map_iff]
  refine (Measure.ae_ae_of_ae_prod (I.law.quasiMeasurePreserving.ae h)).mono fun s k => ?_
  obtain ⟨g, k⟩ := k.exists
  rwa [I.site_place] at k

theorem exists_cut_ne_top {Ω : Type} {x : 𝒲.Flag Ω} (h : 𝒲.height x ≠ ⊤) (s t : ℝ) (lt : s < t) :
    ∃ u ∈ Ioo s t, 𝒲.ht (Ω := Ω) (x u) ≠ ⊤ := by
  by_contra! k
  refine h (top_unique (le_trans ?_ (setLIntegral_le_lintegral (Ioo s t) _)))
  rw [setLIntegral_congr_fun measurableSet_Ioo k]
  simp [lt]

omit [Layers S] in
theorem ProductSpaceData.respects {X : Colours 𝒲} {I : 𝒲.In S} {π₀} (h : Carries X I c π₀) {Ω : Type} [Finite Ω] [Nonempty Ω] (M : ProductSpaceData I Ω)
    {C : 𝒲.Place → 𝒲.Flag Ω} {K B Y : L.Sub Unit} {σ t : ℝ} (st : X.Step C) (cap : ∀ ω, C ω ≤ 0 ∧ Capped (C ω) ∧ 𝒲.height (C ω) ≠ ⊤)
    (b : GaussianFoundations.Bdl B) (flat : AbelianMotives.Cloth.Flat B σ K) (le : Y ≤ M.left B) (pos : 0 < t)
    (obeys : ∀ q : Nat.Primes, ∀ u > (0 : ℝ), ∀ᵐ ω ∂𝒲.above q.val,
      (I.site ω).red u Y ≤ (I.site ω).red u (M.left K ⊔ M.right (Scaling.step (C ω) u))) :
    ∃ Y' ≤ Y, Y' ≤ M.left K ⊔ M.right (Scaling.step (X.hn C) (σ + 2 * t)) ∧ extendedHeight Y' + .ofReal (t * GaussianFoundations.exc Y Y') ≤ extendedHeight Y := by
  have e := I.embed Ω
  have cp (y : 𝒲.Flag Ω) (u) : M.right (Scaling.step y u) = M.ψ ((GaussianFoundations.Flag.map y I.sub) (-u)) :=
    (M.right_eq _).trans (congrArg M.ψ (Model.flagMap_apply e.toIsSpec y _).symm)
  obtain ⟨m, marks, eq, out, mean⟩ := h.av st
  have zero : 𝒲.height (0 : 𝒲.Flag Ω) = 0 := by
    refine (lintegral_congr fun u => ?_).trans lintegral_zero
    rw [GaussianFoundations.Flag.zero_apply]
    split_ifs
    exacts [𝒲.ht_top Ω, 𝒲.ht_bot Ω]
  have ok (x) : Capped (m x) ∧ 𝒲.height (m x) ≠ ⊤ := by
    by_cases g : x ∈ S.good
    · obtain ⟨ω, s⟩ := I.site_surjective ⟨x, g⟩
      have := (cap ω).2
      rwa [eq, s] at this
    · rw [out x g, zero]; exact ⟨capped_zero, ENNReal.zero_ne_top⟩
  have := exists_le_sup_av_eht_le (τ := 0) M.prod flat.isBundleFlat b flat.le
    (fun R r l l' => by rw [add_zero]; exact flat.slope R r l l') pos le
    (marks.map (GaussianFoundations.Flag.map · I.sub) (GaussianFoundations.Flag.map_zero _)) (fun x => (ok x).1.imp fun _ k => k.imp fun _ => inCap_map _)
    (fun x s u l => (exists_cut_ne_top (ok x).2 s u l).imp fun u k =>
      ⟨k.1, by rw [Model.flagMap_apply e.toIsSpec]; exact GaussianFoundations.Flag.eheight_ne_top.1 (I.ht_eq _ ▸ k.2)⟩)
    fun u p => ae_allPlaces_of_site I <| by
      obtain ⟨T, -, C', prime, -, hC⟩ := st
      filter_upwards [ae_all_iff.2 fun q => ae_imp_of_ae_restrict (obeys q u p)] with ω k
      rw [← Site.red_le_iff _ p, ← eq, ← cp]
      by_cases i : 𝒲.char ω ∈ T
      · exact k ⟨_, (prime _ i).1⟩ rfl
      · refine ((I.site ω).red u).mono (le_top.trans (le_sup_of_le_right ?_))
        rw [hC, ite_eq_right i, Scaling.step, GaussianFoundations.Flag.zero_apply, ite_eq_left (neg_nonpos.2 p.le), TopHomClass.map_top]
  rwa [← mean, ← cp, ENNReal.ofReal_zero, add_zero] at this

end ShtukaTheory.Positive.Cover
