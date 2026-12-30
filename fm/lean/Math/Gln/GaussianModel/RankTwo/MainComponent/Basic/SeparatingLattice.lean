import Gln.GaussianModel.RankTwo.MainComponent.Basic.Dimension

noncomputable section
namespace RankTwoForms.Component.Surface.Stock
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {m : Level} {ε : ℝ}
  {p : (I → Samp K P) → ℝ → ℝ → Prop} (s : 𝓢.Stock 𝒰 κ p) (hm : 0 ≤ m) (e : 0 < ε)
include s hm e

theorem exists_separator : ∃ C, ∀ ⦃X a b⦄, p X a b → C ≤ a → C ≤ b → ∀ᶠ i in 𝒰, ∀ N A [HasLim A], sampledSystem₂ N A = X i →
    letI σ := 𝓢.w.lenShare (vanish (lat N) A fun z => m (𝓢.plane z))
    ∃ J ≤ lat N, lat N ≲ J ∧ (∀ S, On S N → (∀ z, On S (A z)) → Lies S J) ∧ σ J ≤ ε * 𝓢.w (X i).rank ∧
      ∀ Y ≤ lat N, len Y J ≤ a * b * κ i * (σ Y + ε * 𝓢.w (X i).rank) := by
  obtain ⟨t, q, u, -⟩ := exists_bound m 0
  set L := (t + ε) / ε
  have : 0 < L := by positivity
  obtain ⟨C, H⟩ := s.separate hm (ε := ε / (1 + L)) (by positivity)
  refine ⟨C, fun X a b h x y => (H h x y).mono fun i H N A _ n => ?_⟩
  have f := s.flat h
  have c := mul_pos (mul_pos f.fst_pos f.snd_pos) (f.unit_pos i); have := f.rank_pos i
  specialize H N A n
  generalize a * b * κ i = k at H c
  let B := vanish (lat N) A fun z => m (𝓢.plane z)
  have w : lat N ≲ᵤ B := .vanish (m.bdd _) .rfl
  have j := 𝓢.w.isLenMinimiser (L * k) (lat N) B
  refine ⟨_, j.le, j.within, fun S o => lies_of_countable (fun T c l o => 𝓢.w.lies_lenMinimiser _ c l fun z => Lies.vanish l (o z)) (lies_lat.2 o), ?_, fun Y l => ?_⟩
  · obtain ⟨J, l, v, a, b⟩ := H _ le_rfl
    have x := (le_add_of_nonneg_left (len_nonneg ..)).trans (j.cost_minimiser_length_le l)
    grw [b, 𝓢.w.lenShare_vanish_mono (Y := lat N) (m' := fun _ => t) le_rfl fun _ => u _, 𝓢.w.lenShare_vanish_const _ _ q.le, span_lat, ← Samp.mean_rank_sampled, n,
      show 𝓢.w.lenShare B J ≤ _ from a] at x
    exact le_of_mul_le_mul_left (x.trans_eq (by simp only [L]; field_simp; ring)) (by positivity)
  · obtain ⟨J, k, v, a, b⟩ := H Y l
    have := j.within
    grw [len_triangle Y J _, j.len_le (k.trans l), 𝓢.w.lenShare_quot_le B J _, b, show 𝓢.w.lenShare B J ≤ _ from a]
    apply le_of_eq; field_simp; ring

theorem exists_sublattice : ∃ C, ∀ ⦃N : Fam K P I⦄ ⦃a b S Y⦄, p N.familySample a b → C ≤ a → C ≤ b → N.IsSupportedOn S → (∀ i, Lies (S i) (Y i)) → Y ≤ N.lat →
    ∃ J ≤ Y, (∀ i, Lies (S i) (J i)) ∧ 𝓢.share 𝒰 N J m ≤ ε ∧ 𝓢.LengthLe 𝒰 κ N Y J (a * b * (𝓢.share 𝒰 N Y m + ε)) := by
  refine (s.exists_separator hm e).imp fun C H N a b S Y h x y o z l => ?_
  have f := s.flat h
  have := f.fst_pos; have := f.snd_pos
  have : ∀ i, Nonempty {J : K.Mod Unit // Lies (S i) J} := fun i => ⟨_, z i⟩
  let σ (i) := 𝓢.w.lenShare (vanish (N.lat i) (N.kernel i) fun z => m (𝓢.plane z))
  have key : ∀ᶠ i in 𝒰, ∃ J : {J // Lies (S i) J}, Y i ≲ J.1 ∧ σ i (Y i ⊓ J) ≤ ε * 𝓢.w (N.familySample i).rank ∧
      len (Y i) J ≤ a * b * κ i * (σ i (Y i) + ε * 𝓢.w (N.familySample i).rank) := (H h x y).mono fun i H => by
    obtain ⟨J, j, w, s, a, b⟩ := H (N.source i) (N.kernel i) rfl
    exact ⟨⟨J, s _ (o.source i) (o.kernel i)⟩, (l i).trans_within w, (𝓢.w.lenShare_le_lenShare _ inf_le_right (N.withinAll i j _)).trans a, b _ (l i)⟩
  obtain ⟨J, key⟩ := Filter.skolem.1 key
  refine ⟨Y ⊓ fun i => J i, inf_le_left, fun i => Class.inf _ (z i) (J i).2,
    le_of_tendsto (f.tendsto_share (inf_le_left.trans l) m) (key.mono fun i h => (div_le_iff₀ (f.rank_pos i)).2 h.2.1), fun δ q => ?_⟩
  filter_upwards [key, (f.share_le_iff (𝒰 := 𝒰) (m := m) l).1 le_rfl (δ / (a * b)) (by positivity)] with i h (u : σ i _ ≤ _)
  have := f.unit_pos i
  exact ⟨.inf .rfl h.1, by grw [Pi.inf_apply, len_inf, h.2.2, u]; apply le_of_eq; field_simp; ring⟩

end RankTwoForms.Component.Surface.Stock
