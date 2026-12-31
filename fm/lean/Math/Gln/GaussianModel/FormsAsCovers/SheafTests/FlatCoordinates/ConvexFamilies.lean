import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand.Limit Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction
variable {P α β ι : Type} [Divisors P] [TopologicalSpace α] [TopologicalSpace β] {Z Z' : Set P} {u v : P → ℝ} {f g : α → P → ℝ}

def ConvexAt (Z : Set P) (u : P → ℝ) : Prop := ∃ v, IsConvex v ∧ Z.EqOn u v

def FlatAt (Z : Set P) (u : P → ℝ) : Prop := ConvexAt Z u ∧ ConvexAt Z fun p => -u p

theorem ConvexAt.of (h : IsConvex u) : ConvexAt Z u := ⟨u, h, eqOn_refl _ _⟩

theorem ConvexAt.mono (h : ConvexAt Z u) (l : Z' ⊆ Z) : ConvexAt Z' u := h.imp fun _ k => ⟨k.1, k.2.mono l⟩

theorem ConvexAt.congr (h : ConvexAt Z u) (e : ∀ p ∈ Z, v p = u p) : ConvexAt Z v := h.imp fun _ k => ⟨k.1, EqOn.trans e k.2⟩

theorem ConvexAt.add : ConvexAt Z u → ConvexAt Z v → ConvexAt Z fun p => u p + v p
  | ⟨_, a, b⟩, ⟨_, c, d⟩ => ⟨_, a.add c, fun _ m => congrArg₂ (· + ·) (b m) (d m)⟩

theorem ConvexAt.max : ConvexAt Z u → ConvexAt Z v → ConvexAt Z fun p => max (u p) (v p)
  | ⟨_, a, b⟩, ⟨_, c, d⟩ => ⟨_, a.max c, fun _ m => congrArg₂ Max.max (b m) (d m)⟩

theorem ConvexAt.mul {c : ℝ} (l : 0 ≤ c) : ConvexAt Z u → ConvexAt Z fun p => c * u p
  | ⟨_, a, b⟩ => ⟨_, a.const_mul l, fun _ m => congrArg (c * ·) (b m)⟩

theorem ConvexAt.sum [Fintype ι] {u : ι → P → ℝ} (h : ∀ i, ConvexAt Z (u i)) : ConvexAt Z fun p => ∑ i, u i p := by
  choose v a b using h
  exact ⟨_, .sum (s := .univ) fun i _ => a i, fun _ m => Finset.sum_congr rfl fun i _ => b i m⟩

theorem FlatAt.mono (h : FlatAt Z u) (l : Z' ⊆ Z) : FlatAt Z' u := ⟨h.1.mono l, h.2.mono l⟩

theorem FlatAt.congr (h : FlatAt Z u) (e : ∀ p ∈ Z, v p = u p) : FlatAt Z v := ⟨h.1.congr e, h.2.congr fun p m => by rw [e p m]⟩

theorem FlatAt.zero : FlatAt Z fun _ => 0 := ⟨.of .zero, .of (by simpa using .zero)⟩

theorem FlatAt.neg (h : FlatAt Z u) : FlatAt Z fun p => -u p := ⟨h.2, by simpa using h.1⟩

theorem FlatAt.add (h : FlatAt Z u) (k : FlatAt Z v) : FlatAt Z fun p => u p + v p := ⟨h.1.add k.1, (h.2.add k.2).congr fun _ _ => neg_add ..⟩

theorem FlatAt.sub (h : FlatAt Z u) (k : FlatAt Z v) : FlatAt Z fun p => u p - v p := h.add k.neg

variable (P) in
def DiscretePlace : Type := P

instance : TopologicalSpace (DiscretePlace P) := ⊥

instance : DiscreteTopology (DiscretePlace P) := ⟨rfl⟩

def ev (p : P) : (DiscretePlace P →ᵇ ℝ) →L[ℝ] ℝ := majorant p • BoundedContinuousFunction.evalCLM (α := DiscretePlace P) ℝ p

theorem ev_apply (p : P) (F : DiscretePlace P →ᵇ ℝ) : ev p F = majorant p * F p := rfl

theorem sizeLE_ev (F : DiscretePlace P →ᵇ ℝ) : SizeLE (ev · F) ‖F‖ := fun p => by
  rw [mul_comm]
  exact (norm_mul (majorant p) (F p)).trans_le (mul_le_mul (abs_of_pos (majorant_pos p)).le (F.norm_coe_le_norm p) (norm_nonneg _) (majorant_pos p).le)

theorem norm_le_of_size {F : DiscretePlace P →ᵇ ℝ} {M} (h : SizeLE (ev · F) M) : ‖F‖ ≤ M :=
  (F.norm_le h.nonneg).2 fun (p : P) => le_of_mul_le_mul_left
    (by simpa [ev_apply, abs_of_pos (majorant_pos p), mul_comm M] using h p) (majorant_pos p)

theorem exists_ev (h : IsConvex u) : ∃ F : DiscretePlace P →ᵇ ℝ, ∀ p, ev p F = u p :=
  let ⟨M, s⟩ := h.exists_size
  ⟨.ofNormedAddCommGroupDiscrete (α := DiscretePlace P) (fun p : P => u p / majorant p) M fun p : P => by
    rw [norm_div, Real.norm_of_nonneg (majorant_pos p).le, div_le_iff₀ (majorant_pos p)]; exact s p,
    fun p => mul_div_cancel₀ _ (majorant_pos p).ne'⟩

theorem isClosed_cone : IsClosed {F : DiscretePlace P →ᵇ ℝ | IsConvex (ev · F)} :=
  isClosed_of_closure_subset fun F h => IsConvex.of_limit fun ε e =>
    let ⟨G, a, b⟩ := Metric.mem_closure_iff.1 h ε e
    ⟨_, a, by simpa using (sizeLE_ev (F - G)).mono (dist_eq_norm F G ▸ b.le)⟩

def Fam (Z : Set P) (f : α → P → ℝ) : Prop :=
  ∃ F : α → DiscretePlace P →ᵇ ℝ, Continuous F ∧ (∀ a, IsConvex (ev · (F a))) ∧ ∀ a, ∀ p ∈ Z, f a p = ev p (F a)

namespace Fam

theorem of_size (c : ∀ a, IsConvex (f a)) (h : ∀ a, ∀ ε > 0, ∀ᶠ b in 𝓝 a, SizeLE (fun p => f b p - f a p) ε) : Fam Z f := by
  choose F e using fun a => exists_ev (c a)
  refine ⟨F, continuous_iff_continuousAt.2 fun a => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε l =>
    (h a ε l).mono fun b s => mem_closedBall_iff_norm.2 (norm_le_of_size (by simpa [e] using s)), by simpa [e] using c, by simp [e]⟩

theorem const : ConvexAt Z u → Fam Z fun _ : α => u
  | ⟨_, a, b⟩ => let ⟨F, e⟩ := exists_ev a; ⟨fun _ => F, continuous_const, fun _ => by simpa [e], fun _ p m => (b m).trans (e p).symm⟩

theorem congr (h : Fam Z f) (e : ∀ a, ∀ p ∈ Z, g a p = f a p) : Fam Z g :=
  let ⟨F, a, b, c⟩ := h; ⟨F, a, b, fun x p m => (e x p m).trans (c x p m)⟩

theorem mono (h : Fam Z f) (l : Z' ⊆ Z) : Fam Z' f := let ⟨F, a, b, c⟩ := h; ⟨F, a, b, fun x p m => c x p (l m)⟩

theorem comp (h : Fam Z f) {k : β → α} (hk : Continuous k) : Fam Z fun b => f (k b) :=
  let ⟨F, a, b, c⟩ := h; ⟨F ∘ k, a.comp hk, fun _ => b _, fun _ => c _⟩

theorem add : Fam Z f → Fam Z g → Fam Z fun a p => f a p + g a p
  | ⟨F, a, b, c⟩, ⟨G, a', b', c'⟩ => ⟨F + G, a.add a', fun x => by simpa using (b x).add (b' x), fun x p m => by simp [c x p m, c' x p m]⟩

theorem mul (h : Fam Z f) {k : α → ℝ} (hk : Continuous k) (l : ∀ a, 0 ≤ k a) : Fam Z fun a p => k a * f a p :=
  let ⟨F, a, b, c⟩ := h
  ⟨fun a => k a • F a, hk.smul a, fun x => by simpa using (b x).const_mul (l x), fun x p m => by simp [c x p m]⟩

theorem sum (s : Finset ι) {f : ι → α → P → ℝ} (h : ∀ i ∈ s, Fam Z (f i)) : Fam Z fun a p => ∑ i ∈ s, f i a p := by
  induction s using Finset.cons_induction with
  | empty => exact const (.of .zero)
  | cons i s n ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem max : Fam Z f → Fam Z g → Fam Z fun a p => max (f a p) (g a p)
  | ⟨F, a, b, c⟩, ⟨G, a', b', c'⟩ =>
    have e (x) (p : P) : ev p (F x ⊔ G x) = Max.max (ev p (F x)) (ev p (G x)) := mul_max_of_nonneg _ _ (majorant_pos p).le
    ⟨fun x => F x ⊔ G x, a.sup a', fun x => by simpa only [e] using (b x).max (b' x), fun x p m => by simp only [e, c x p m, c' x p m]⟩

theorem continuous (h : Fam Z f) {p} (m : p ∈ Z) : Continuous (f · p) :=
  let ⟨_, a, _, c⟩ := h; ((ev p).continuous.comp a).congr fun x => (c x p m).symm

theorem tsum {f : ι → α → P → ℝ} {M : ι → ℝ} (h : ∀ i, Fam univ (f i)) (s : ∀ i a, SizeLE (f i a) (M i)) (hM : Summable M) :
    Fam Z fun a p => ∑' i, f i a p := by
  choose F a b c using h
  simp only [mem_univ, true_imp_iff] at c
  have s' i x := (s i x).congr (c i x)
  have l i x := norm_le_of_size (s' i x)
  have e x (p : P) := (ev p).map_tsum (hM.of_norm_bounded (l · x))
  exact ⟨_, continuous_tsum a hM l, fun x => by simpa only [e] using .tsum (b · x) (s' · x) hM, fun x p _ => by simp only [e, c]⟩

theorem exists_sup (h : Fam Z f) {K : Set α} (hK : IsCompact K) (n : K.Nonempty) :
    ∃ v, IsConvex v ∧ ∀ p ∈ Z, IsGreatest ((f · p) '' K) (v p) := by
  have ⟨F, a, b, c⟩ := h
  refine ⟨_, .sSup (f := fun x p => ev p (F x)) (fun x _ => b x) (fun x _ ε l => ?_) hK, fun p m => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (Metric.tendsto_nhds.1 (a.tendsto x) ε l)] with y (d : dist _ _ < ε)
    simpa using (sizeLE_ev (F y - F x)).mono (dist_eq_norm (F y) _ ▸ d.le)
  · simpa only [← c _ p m] using (hK.image (h.continuous m)).isGreatest_sSup (n.image _)

theorem convexAt (h : Fam Z f) {K : Set α} (hK : IsCompact K) (l : ∀ p ∈ Z, ∀ a ∈ K, f a p ≤ u p) (e : ∀ p ∈ Z, ∃ a ∈ K, f a p = u p) :
    ConvexAt Z u := by
  obtain rfl | ⟨p, m⟩ := Z.eq_empty_or_nonempty
  · exact ⟨_, .zero, eqOn_empty _ _⟩
  obtain ⟨v, a, b⟩ := h.exists_sup hK ((e p m).imp fun _ => And.left)
  exact ⟨v, a, fun p m => IsGreatest.unique ⟨e p m, forall_mem_image.2 (l p m)⟩ (b p m)⟩

theorem integral [FirstCountableTopology α] [LocallyCompactSpace α] [SecondCountableTopology β] [T2Space β] [MeasurableSpace β]
    [OpensMeasurableSpace β] {μ : Measure β} [IsLocallyFiniteMeasure μ] {K : Set β} (hK : IsCompact K) (one : μ K = 1) {f : α → β → P → ℝ}
    (h : Fam Z fun x : α × β => f x.1 x.2) : Fam Z fun a p => ∫ b in K, f a b p ∂μ := by
  obtain ⟨F, a, b, c⟩ := h
  have i x : IntegrableOn (fun y => F (x, y)) K μ := (a.comp (.prodMk_right x)).continuousOn.integrableOn_compact hK
  have : IsProbabilityMeasure (μ.restrict K) := ⟨by simpa⟩
  refine ⟨fun x => ∫ y in K, F (x, y) ∂μ, continuous_parametric_integral_of_continuous (f := fun x y => F (x, y)) a hK, fun x => ?_, fun x p m => ?_⟩
  · exact Convex.integral_mem (s := {F : DiscretePlace P →ᵇ ℝ | IsConvex (ev · F)})
      (fun _ (h : IsConvex _) _ (k : IsConvex _) _ _ l l' _ => by simpa using (h.const_mul l).add (k.const_mul l')) isClosed_cone
      (.of_forall fun _ => b _) (i x)
  · simp only [← (ev p).integral_comp_comm (i x), ← c _ p m]

end Fam

def FlatFam (Z : Set P) (f : α → P → ℝ) : Prop := Fam Z f ∧ Fam Z fun a p => -f a p

namespace FlatFam

theorem const (h : FlatAt Z u) : FlatFam Z fun _ : α => u := ⟨.const h.1, .const h.2⟩

theorem comp (h : FlatFam Z f) {k : β → α} (hk : Continuous k) : FlatFam Z fun b => f (k b) := ⟨h.1.comp hk, h.2.comp hk⟩

theorem neg (h : FlatFam Z f) : FlatFam Z fun a p => -f a p := ⟨h.2, by simpa using h.1⟩

theorem add (h : FlatFam Z f) (k : FlatFam Z g) : FlatFam Z fun a p => f a p + g a p := ⟨h.1.add k.1, (h.2.add k.2).congr fun _ _ _ => neg_add ..⟩

theorem sub (h : FlatFam Z f) (k : FlatFam Z g) : FlatFam Z fun a p => f a p - g a p := h.add k.neg

theorem sum (s : Finset ι) {f : ι → α → P → ℝ} (h : ∀ i ∈ s, FlatFam Z (f i)) : FlatFam Z fun a p => ∑ i ∈ s, f i a p :=
  ⟨.sum s fun i m => (h i m).1, by simpa using Fam.sum s fun i m => (h i m).2⟩

theorem mul (h : FlatFam Z f) {k : α → ℝ} (hk : Continuous k) : FlatFam Z fun a p => k a * f a p := by
  have {f} (h : FlatFam Z f) : Fam Z fun a p => k a * f a p :=
    ((h.1.mul (k := fun a => k a + |k a|) (by fun_prop) fun _ => add_abs_nonneg _).add (h.2.mul hk.abs fun _ => abs_nonneg _)).congr
      fun _ _ _ => by ring
  exact ⟨this h, by simpa using this h.neg⟩

end FlatFam
end FormsAsCovers.Tests.Flat
