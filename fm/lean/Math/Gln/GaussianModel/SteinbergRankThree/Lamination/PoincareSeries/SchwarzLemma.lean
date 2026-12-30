import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Topology
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.NefWideWeights

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  {ρ μ : σ → H → P → ℝ≥0}

structure IsSchwarz (ρ : σ → H → P → ℝ≥0) : Prop extends IsWeight ρ where
  out : ∀ᶠ 𝕜 in atTop, ∀ R g, ∃ t, ∀ᶠ i in σ.𝒰, ∀ B ε : ℝ≥0, ∀ f ∈ Sec 𝕜 (region P R) (B • ρ i g),
    (∀ z ∈ region P R, ‖f z‖₊ ≤ ε) → ∀ z ∈ region P R, ‖f z‖₊ ≤ ε * size t i * ρ i g z

theorem IsMetric.isSchwarz (h : IsMetric ρ) : IsSchwarz ρ := by
  refine ⟨h.1, .of_forall fun 𝕜 R g => ?_⟩
  obtain ⟨t, l⟩ := h.ge R g
  exact ⟨-t, l.mono fun i l B ε f _ b z m => by grw [← l z m, b z m]; simp [size_neg]⟩

theorem IsNef.isSchwarz (h : IsNef ρ) : IsSchwarz ρ :=
  ⟨h.1, h.schwarz.mono fun _ h R g => (h R {g} isCompact_singleton).imp fun _ h => h.mono fun _ h => h g rfl⟩

namespace IsSchwarz

theorem of_mul (h : IsSchwarz (μ * ρ)) (m : IsMetric μ) (w : IsWeight ρ) : IsSchwarz ρ := by
  refine ⟨w, h.out.mono fun 𝕜 h R g => ?_⟩
  obtain ⟨⟨t, h⟩, ⟨a, l⟩, b, u⟩ := And.intro (h R g) (And.intro (m.ge R g) (m.le R g))
  refine ⟨t + b, ?_⟩
  filter_upwards [h, l, u] with i h l u B ε f x y z r
  refine (h (B / size a i) ε f (Sec_mono subset_rfl (fun z r => ?_) x) y z r).trans ?_
  · dsimp; grw [← l z r]; simp [← mul_assoc]
  · dsimp; grw [u z r]; simp [size_add, mul_assoc]

theorem mul_left (h : IsSchwarz ρ) (m : IsMetric μ) : IsSchwarz (μ * ρ) := by
  refine ⟨m.1.mul h.1, h.out.mono fun 𝕜 h R g => ?_⟩
  obtain ⟨⟨t, h⟩, ⟨a, l⟩, b, u⟩ := And.intro (h R g) (And.intro (m.ge R g) (m.le R g))
  refine ⟨t - a, ?_⟩
  filter_upwards [h, l, u] with i h l u B ε f x y z r
  refine (h (B * size b i) ε f (Sec_mono subset_rfl (fun z r => ?_) x) y z r).trans ?_
  · dsimp; grw [u z r, mul_assoc]
  · dsimp; grw [← l z r, ← mul_assoc, mul_assoc ε _ (size a i), ← size_add, sub_add_cancel]

theorem uniform (h : IsSchwarz ρ) : ∀ᶠ 𝕜 in atTop, ∀ R C, IsCompact C → ∃ t, ∀ᶠ i in σ.𝒰, ∀ g ∈ C, ∀ B ε : ℝ≥0, ∀ f ∈ Sec 𝕜 (region P R) (B • ρ i g),
    (∀ z ∈ region P R, ‖f z‖₊ ≤ ε) → ∀ z ∈ region P R, ‖f z‖₊ ≤ ε * size t i * ρ i g z := by
  filter_upwards [h.out] with 𝕜 k R C c
  refine (eventually_curry_iff.1 (h.1.uniform (l := atTop.curry σ.𝒰) R c subset_rfl
    (p := fun (q : ℝ × σ) g => ∀ B ε : ℝ≥0, ∀ f ∈ Sec 𝕜 (region P R) (B • ρ q.2 g),
      (∀ z ∈ region P R, ‖f z‖₊ ≤ ε) → ∀ z ∈ region P R, ‖f z‖₊ ≤ ε * size q.1 q.2 * ρ q.2 g z) ?_ fun g _ => ?_)).exists
  · intro q g g' e h B ε f x y z r
    rw [← e _ r]; exact h B ε f (Sec_mono subset_rfl (fun z r => by simp [e _ r]) x) y z r
  · obtain ⟨t, k⟩ := k R g
    exact eventually_curry_iff.2 ((eventually_ge_atTop t).mono fun t' l => k.mono fun i k B ε f x y z r => by grw [k B ε f x y z r, l])

theorem leOver_inf [OpensMeasurableSpace H] (h : IsSchwarz ρ) (L : Cuts K P H) : ∀ᶠ 𝕜 in atTop, ∀ (s : L.Fun) (μ ν), IsMetric μ → IsMetric ν →
    L.LeOver 𝕜 s (μ * ρ) → L.LeOver 𝕜 s (ν * ρ) → L.LeOver 𝕜 s ((μ ⊓ ν) * ρ) := by
  filter_upwards [h.uniform] with 𝕜 k s μ ν m n a b
  have v (k : Fin 2) := Cuts.Models.var (L := L) k
  have q := (v 0).leOver (𝕜 := 𝕜) (𝕜' := 𝕜) (τ := (μ ⊓ ν) * ρ) (s := fun _ => s) (ρ := ![μ * ρ, ν * ρ])
    (Fin.forall_fin_two.2 ⟨m.1.mul h.1, n.1.mul h.1⟩) (Fin.forall_fin_two.2 ⟨a, b⟩)
  apply q
  filter_upwards [L.shadow_obeys 𝕜 (fun _ => s) ![μ * ρ, ν * ρ], ((v 0).sub (v 1)).null_over (𝕜 := 𝕜) (ρ := ![μ * ρ, ν * ρ]) (s := fun _ => s)
    (sub_self s) (.of_forall fun _ _ _ h => (h 0).sub (h 1))] with x ⟨w, _, o⟩ e R ε p
  obtain ⟨t, k⟩ := k R _ L.bounded
  obtain ⟨⟨c, l⟩, d, u⟩ := And.intro (n.eventually_ge R L.bounded).exists ((m.1.sup n.1).eventually_le R L.bounded).exists
  filter_upwards [k, l, u, o 0 R, o 1 R, e R (c - t)] with i k l u a b e
  specialize u _ (subset_closure (w i))
  replace a : x.f i 0 ∈ Sec 𝕜 (region P R) fun z => μ i (x.g i) z * ρ i (x.g i) z := a
  replace b : x.f i 1 ∈ Sec 𝕜 (region P R) fun z => ν i (x.g i) z * ρ i (x.g i) z := b
  have y : x.f i 0 - x.f i 1 ∈ Sec 𝕜 (region P R) (size d i • ρ i (x.g i)) := Submodule.sub_mem _
    (Sec_mono subset_rfl (fun z r => mul_le_mul_left (le_sup_left.trans (u z r)) (ρ i (x.g i) z)) a)
    (Sec_mono subset_rfl (fun z r => mul_le_mul_left (le_sup_right.trans (u z r)) (ρ i (x.g i) z)) b)
  refine ⟨a.1, fun z r => le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_⟩
  simp only [Pi.mul_apply, Pi.inf_apply, min_mul, le_inf_iff]
  have k := k _ (subset_closure (w i)) _ _ _ y e z r
  grw [← size_add, sub_add_cancel, l _ (subset_closure (w i)) z r] at k
  exact ⟨a.2 z r, by simpa using (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le k (b.2 z r))⟩

theorem le_inf [OpensMeasurableSpace H] (h : IsSchwarz ρ) {L : Cuts K P H} {s ν} (m : IsMetric μ) (n : IsMetric ν) (a : L.Le s (μ * ρ))
    (b : L.Le s (ν * ρ)) : L.Le s ((μ ⊓ ν) * ρ) :=
  ⟨a.1, ((h.leOver_inf L).and (a.eventually.and b.eventually)).exists.imp fun _ h => h.1 s μ ν m n h.2.1 h.2.2⟩

end IsSchwarz

end SteinbergRankThree.Lam
