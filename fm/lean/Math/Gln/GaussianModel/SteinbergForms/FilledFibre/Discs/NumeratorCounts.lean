import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.ListCounts

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set Discs
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small toMap)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open Limit (Common Outline Level)
open Stage (mix)
open Matrix (diagonal)
open scoped Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G α ι κ : Type} [Group Γ] [Group G] [Fintype α] [Fintype ι] [Fintype κ]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {W : Walls m} {t θ δ ε η ρ lo hi : ℝ}

variable {K' : Lin} [Tensor K'] [ValuedField K'] {ν : Type} [Finite ν]

omit [SteinbergRankThree.Datum] in
theorem lead_near {M : K.Mod ι} {N : K'.Mod ν} (v : M ≲ ball 0) (w : N ≲ ball 0) {a b : ℝ} (x : 0 ≤ a) (y : 0 ≤ b) (p : 0 < δ)
    (h : |a * len M (ball t) - b * len N (ball t)| ≤ δ * η / 2) (k : |a * len M (ball (t + δ)) - b * len N (ball (t + δ))| ≤ δ * η / 2) :
    a * rk (lead t M) ≤ b * rk (lead (t + δ) N) + η ∧ b * rk (lead t N) ≤ a * rk (lead (t + δ) M) + η := by
  obtain ⟨⟨c, d⟩, e, f⟩ := And.intro (Discs.len_sub_mem v (le_add_of_nonneg_right (a := t) p.le)) (Discs.len_sub_mem w (le_add_of_nonneg_right (a := t) p.le))
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (abs_le.1 h) (abs_le.1 k)
  constructor <;> refine le_of_mul_le_mul_left ?_ p
  exacts [by linarith [mul_le_mul_of_nonneg_left c x, mul_le_mul_of_nonneg_left f y], by linarith [mul_le_mul_of_nonneg_left d x, mul_le_mul_of_nonneg_left e y]]

omit [SteinbergRankThree.Datum] in
theorem lead_limit {I : Type} {l : Filter I} [l.NeBot] {M : I → K.Mod ι} {N : K'.Mod ν} (v : ∀ i, M i ≲ ball 0) (w : N ≲ ball 0)
    (h : ∀ t, Tendsto (fun i => len (M i) (ball t)) l (𝓝 (len N (ball t)))) (p : t < θ) :
    ((∀ᶠ i in l, rk (lead θ (M i)) ≤ ε) → rk (lead t N) ≤ ε) ∧ ((∀ᶠ i in l, ε ≤ rk (lead t (M i))) → ε ≤ rk (lead θ N)) := by
  have q := sub_pos.2 p
  constructor <;> refine fun k => le_of_mul_le_mul_left ?_ q
  · exact (Discs.len_sub_mem w p.le).1.trans (le_of_tendsto ((h θ).sub (h t)) (k.mono fun i k => (Discs.len_sub_mem (v i) p.le).2.trans (by gcongr)))
  · exact (Discs.len_sub_mem w p.le).2.trans' (ge_of_tendsto ((h θ).sub (h t)) (k.mono fun i k => (Discs.len_sub_mem (v i) p.le).1.trans' (by gcongr)))

theorem tendsto_len_matrix {I : Type} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V] {f : ι → κ → I → Bop K} (h : ∀ a b, Limited 𝒰 (f a b)) (t) :
    Tendsto (fun i => len ((toMap (.of (f · · i))).act (ball 0)) (ball t)) 𝒰 (𝓝 (len ((toMap (.of fun a b => limitBoundedOperator V (f a b))).act (ball 0)) (ball t))) := by
  classical
  have e {K : Lin} [Tensor K] [ValuedField K] (f : Matrix ι κ (Bop K)) :
      toMap f = ∑ a, ∑ b, (Lin.Map.ofMat (.extend fun _ : Unit => a)).comp ((Bop.val (f a b)).comp (.ofMat (.pull fun _ => b))) := by
    ext x i; rw [Bop.toMap_apply, Finset.sum_comm]; simp [Mat.extend_app, Function.extend_def]
  simpa [e] using (Tends.sum .univ fun a _ => .sum .univ fun b _ => (Tends.ofMat (.extend fun _ : Unit => a)).comp
    (((h a b).tends V).comp (.ofMat (.pull fun _ => b)))).tendsto_len IsScaled.out t

variable (X) in
structure Sample where
  {V : ℕ → Finset Rim}
  {d : ℕ → Leaf.Side → ℝ}
  discs : ℕ → Finset Rim
  P : FineListLimitData X V d

variable (X) in
def samples (𝒴 : ℕ → Filter (Roots ℂ_[SteinbergRankThree.Datum.ℓ])) (Y : Set (Pt (m + 1))) (w : ℝ) : Filter (Sample X) where
  sets := {p | ∃ (good : ℕ → Set _) (M : ℕ → ℕ), (∀ k, good k ∈ 𝒴 k) ∧ ∀ s : Sample X, s.P.set ⊆ Y → (∀ k, s.d k = Sum.elim (fun _ => w) fun _ => w / (s.discs k).card) →
    (∀ᶠ k in X.𝒦, s.discs k ⊆ s.V k ∧ M k ≤ (s.discs k).card ∧ ∀ c ∈ s.discs k, c.centre ∈ good k ∧ 2 * (s.discs k).card ≤ c.depth) → s ∈ p}
  univ_sets := ⟨fun _ => univ, 0, by simp⟩
  sets_of_superset := fun ⟨g, M, a, h⟩ l => ⟨g, M, a, fun s x y z => l (h s x y z)⟩
  inter_sets := fun ⟨f, M, a, h⟩ ⟨g, N, b, k⟩ => ⟨f ⊓ g, M ⊔ N, fun i => inter_mem (a i) (b i), fun s x y z =>
    ⟨h s x y (z.mono fun _ z => ⟨z.1, le_sup_left.trans z.2.1, fun c i => (z.2.2 c i).imp_left And.left⟩),
      k s x y (z.mono fun _ z => ⟨z.1, le_sup_right.trans z.2.1, fun c i => (z.2.2 c i).imp_left And.right⟩)⟩⟩

end SteinbergForms.Filling.Stokes
