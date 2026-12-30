import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.TransferPrinciple

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureTheory.MeasureSpace H] [OpensMeasurableSpace H] (L : Cuts K P H) {ρ θ : σ → H → P → ℝ≥0}

theorem Cuts.schwarz (h : IsNef θ) (w : IsWeight ρ) : ∃ b : ℕ → ℝ, ∀ s τ, IsWeight τ →
    L.Le s (fun i g z => τ i g z * θ i g z) → L.Le s ρ → L.Le s fun i g z => stair b i g z * θ i g z := by
  obtain ⟨𝕜, k, n⟩ := (h.schwarz.and h.eventually).exists
  choose t k using fun R => k R _ L.bounded
  choose u b using fun R => (w.eventually_le (R + 1) L.bounded).exists
  refine ⟨u + t, fun s τ v l m => ⟨l.1, 𝕜, ?_⟩⟩
  choose c a using fun R => (v.eventually_le R L.bounded).exists
  have x : IsWeight (stair c : σ → H → P → ℝ≥0) := (isMetric_stair c).toIsWeight
  obtain ⟨_, l⟩ := (l.mono (τ := fun i g z => stair c i g z * θ i g z) fun R => ((Set.finite_Iic R).eventually_all.2 fun R _ => a R).mono
    fun i a g m z r => by gcongr; exact a _ (level_le.2 r) g (subset_closure m) z (level_le.1 le_rfl)).out
  refine (Models.var ()).leOver (𝕜 := 𝕜) (s := fun _ => s) (fun _ => x.mul h.toIsWeight) (fun _ => l.descend (x.mul h.toIsWeight) fun R g => ?_) ?_
  · obtain ⟨_, a, b⟩ := n R {g} isCompact_singleton
    filter_upwards [b] with i b y z r j
    obtain ⟨_, m, e⟩ := b g rfl
    rw [j.eq r ((NefOn.of_closure a m).congr e.symm), stair, stair, j.level_eq]
  filter_upwards [L.shadow_obeys .., eventually_countable_forall.2 fun R => (Models.var ()).bdd (𝕜 := 𝕜) (s := fun _ => s)
    (m.bdd ((b R).mono fun _ b g m => b g (subset_closure m))) (.of_forall fun _ _ _ h => h _)] with y ⟨g, _, o⟩ d R ε p
  replace g (i) := subset_closure (g i)
  choose e x using fun R => (x.eventually_le R L.bounded).exists
  filter_upwards [o () R, (Set.finite_Iic R).eventually_all.2 fun R _ => (k R).and ((o () R).and ((d R).and (x R)))] with i f j
  refine ⟨f.1, fun z r => le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_⟩
  obtain ⟨k, o, d, x⟩ := j _ (level_le.2 r)
  rw [stair, Pi.add_apply, size_add]
  exact k _ (g i) (size (e (level z)) i) _ _ (Sec_mono le_rfl (fun z r => by gcongr; exact x _ (g i) z r) o) d z (level_le.1 le_rfl)

end SteinbergRankThree.Lam
