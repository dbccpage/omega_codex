import Gln.GaussianModel.Foundations.Motives.Readings.Main
import Gln.GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives GaussianFoundations.Flag

variable {L L' : Lin} [World L] [World L']

theorem exists_flag_incl {F : SubField L} (y : L.SubspaceFlag) (h : ∀ t, F (y t)) : ∃ z : F.lin.SubspaceFlag, z.map (.ofEmb F.incl.toEmb) = y := by
  obtain ⟨μ, l⟩ := y.exists_law
  exact ⟨⟨fun t => F.toLin (y t), fun s t le => F.incl.le_iff.1 (by simpa [h] using y.antitone le), μ, l.finite, by simpa using l.univ,
    fun t => by rw [l.tail, ← F.incl.rk_eq, F.incl_toLin (h t)]; rfl, l.memLp⟩, GaussianFoundations.Flag.ext fun t => F.incl_toLin (h t)⟩

theorem hasReadings_of_constants [h : HasReadings L] (j : PartialFieldEmb (constants L) L')
    (neutral : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (j X)) : HasReadings L' := Split.hasReadings fun ℓ _ I _ _ => by
  obtain ⟨R, -⟩ := h.sited ℓ I
  choose z e using fun c => exists_flag_incl (F := constants L) _ (R.neutral_q c)
  have app c t : (z c).map (.ofEmb j.toSitedFieldEmbedding.toEmb) t = j (R.q c t) := congr(j ($(e c) t))
  have n γ : (constants L).toClass.HasMap (R.gate γ).1.1 := (R.gate γ).2.1
  have sites {ι : Type} [Finite ι] {S} {X : L.Sub ι} (x : Neutral X) : On S X → On S (j X) :=
    fun ⟨T, l, c, f⟩ => ⟨T, l, c, fun g k => by rw [← j.map_perm g x, f g k]⟩
  exact ⟨{
    gate := Split.toAut ⟨⟨fun γ => j.onMap (R.gate γ).1.1, by simp⟩, fun γ δ => by simp only [map_mul]; exact j.onMap_comp (n γ) (n δ)⟩ fun γ => by
      have := neutral (n γ); rwa [← j.graph_onMap (n γ)] at this
    q c := (z c).map (.ofEmb j.toSitedFieldEmbedding.toEmb)
    neutral_q c t := app c t ▸ neutral (R.neutral_q c t)
    law_q c := by rw [← R.law_q, ← e, (Map.isEmb_ofEmb _).law, (Map.isEmb_ofEmb _).law]
    pair_q c c' := by rw [← R.pair_q, ← e, ← e, (Map.isEmb_ofEmb _).pair, (Map.isEmb_ofEmb _).pair]
    gate_q r := GaussianFoundations.Flag.ext fun t => by
      change Lin.Map.image (j.onMap _) (GaussianFoundations.Flag.map _ _ t) = _
      rw [app, app, ← j.map_image (n _) (R.neutral_q _ t), ← R.gate_q r]; rfl
    site := R.site
    on_q c t := app c t ▸ sites (R.neutral_q c t) (R.on_q c t)
    on_gate g := by have := sites (n _) (R.on_gate g); rwa [← j.graph_onMap (n _)] at this }⟩

end SteinbergRankThree.Full
