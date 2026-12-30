import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Readings
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence

noncomputable section
namespace SteinbergRankThree.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives GaussianFoundations.Flag Filter

variable {L L' : Lin} [World L] [World L'] {F : SubField L} {b : ℕ} {I : Type} (R : SitedCharts L b I)

theorem nonempty_charts (q : ∀ c, (R.q c).In (F ·)) (n : ∀ γ, F.toClass.HasMap (R.gate γ).1.1) (j : PartialFieldEmb F L')
    (neutral : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F X → Neutral X → Neutral (j X)) : Nonempty (SitedCharts L' b I) := by
  choose z e using fun c => Full.exists_flag_incl _ (q c)
  have app c t : (z c).map (.ofEmb j.toSitedFieldEmbedding.toEmb) t = j (R.q c t) := congr(j ($(e c) t))
  have sites {ι : Type} [Finite ι] {S} {X : L.Sub ι} (x : F X) : On S X → On S (j X) :=
    fun ⟨T, l, c, f⟩ => ⟨T, l, c, fun g k => by rw [← j.map_perm g x, f g k]⟩
  exact ⟨{
    gate := Split.toAut ⟨⟨fun γ => j.onMap (R.gate γ).1.1, by simp⟩, fun γ δ => by simp only [map_mul]; exact j.onMap_comp (n γ) (n δ)⟩ fun γ => by
      have := neutral (n γ) (R.gate γ).2.1; rwa [← j.graph_onMap (n γ)] at this
    q c := (z c).map (.ofEmb j.toSitedFieldEmbedding.toEmb)
    neutral_q c t := app c t ▸ neutral (q c t) (R.neutral_q c t)
    law_q c := by rw [← R.law_q, ← e, (Map.isEmb_ofEmb _).law, (Map.isEmb_ofEmb _).law]
    pair_q c c' := by rw [← R.pair_q, ← e, ← e, (Map.isEmb_ofEmb _).pair, (Map.isEmb_ofEmb _).pair]
    gate_q r := GaussianFoundations.Flag.ext fun t => by
      change Lin.Map.image (j.onMap _) (GaussianFoundations.Flag.map _ _ t) = _
      rw [app, app, ← j.map_image (n _) (q _ t), ← R.gate_q r]; rfl
    site := R.site
    on_q c t := app c t ▸ sites (q c t) (R.on_q c t)
    on_gate g := by have := sites (n _) (R.on_gate g); rwa [← j.graph_onMap (n _)] at this }⟩

theorem in_q (h : ∀ i (s : SignType) (t : ℚ), F (R.q (.single i s) t)) (c) : (R.q c).In (F ·) := by
  have lat : IsLat (α := L.Sub Unit) (F ·) := ⟨by in_class, by in_class, fun _ _ => by in_class, fun _ _ => by in_class⟩
  induction c using Finsupp.induction_linear with
  | zero => exact R.q_zero ▸ lat.zero
  | add _ _ p q => exact R.q_add .. ▸ p.add q lat (F.closed _)
  | single i a =>
    rw [← abs_mul_sign a, ← Finsupp.smul_single', R.q_smul _ (abs_nonneg a)]
    exact (in_of_dense _ (F.closed _) (Rat.denseRange_cast.mono (Set.range_subset_iff.2 fun t => by exact h i _ t))).smul lat _

variable (F) in
def ExtensionsHaveReadings : Prop := ∀ ⦃L' : Lin⦄ [World L'] (j : PartialFieldEmb F L'),
  (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, F X → Neutral X → Neutral (j X)) → HasReadings L'

theorem eventually_extensionsHaveReadings [HasCopies L] [h : HasReadings L] {Θ : Integers.Theta L} {Z} (N : Cover Θ Z) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ExtensionsHaveReadings 𝔽.field := by
  have key (b : ℕ) : ∀ᶠ 𝔽 : SmallField N in atTop, Fact (1 < b) →
      ∃ R : SitedCharts L b ℕ, (∀ c, (R.q c).In (𝔽.field ·)) ∧ ∀ γ, 𝔽.field.toClass.HasMap (R.gate γ).1.1 := eventually_imp_distrib_left.2 fun _ => by
    obtain ⟨R, -⟩ := h.sited b ℕ
    have gate γ : ∀ᶠ 𝔽 : SmallField N in atTop, 𝔽.field.toClass.HasMap (R.gate γ).1.1 :=
      have ⟨T, f, o⟩ := γ.2; SmallField.eventually_mem (N.act.constants_le (R.gate γ).2.1) (f.image _) (R.on_gate o)
    filter_upwards [eventually_countable_forall.2 gate, eventually_countable_forall.2 fun x : ℕ × SignType × ℚ => SmallField.eventually_mem
      (N.act.constants_le (R.neutral_q (.single x.1 x.2.1) x.2.2)) (Set.toFinite _) (R.on_q _ _)] with 𝔽 g q
    exact ⟨R, in_q R fun i s t => q (i, s, t), g⟩
  filter_upwards [eventually_countable_forall.2 key] with 𝔽 key L' _ j neutral
  refine Split.hasReadings fun b _ I _ _ => ?_
  obtain ⟨R, q, g⟩ := key b ‹_›
  exact (nonempty_charts R q g j neutral).map (Split.restrict · (nonempty_embedding_nat I).some)

end SteinbergRankThree.Join
