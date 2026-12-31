import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.EdgeValues
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.AdditiveSetFunction
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.SignMean

noncomputable section

namespace SteinbergRankThree.Picard.Wild.TestTree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles Function Finset MeasureTheory Filter Topology
open scoped Pointwise

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] {ι κ : Type} [Fintype ι] [Fintype κ] {𝒯 : TestTree K}
  {j : SitedFieldEmbedding K Ω} (𝒱 : 𝒯.Values j) {X : 𝒯.Star ι} {d E ε t L : ℝ} {k : Gt → ℝ} {U : Set Gt} {g g₀ : Gt} {B : ι → Set Gt} (h : 𝒯.Lattices) (N : 𝒯.Numbers d E k)

variable (𝒯) in
def Density (U A A' : Set Gt) (f : Gt × Gt → ℝ) (ε : ℝ) : Prop := ∀ p ∈ closure U ×ˢ closure U, ∃ V c, 𝒯.Nearly V c ε ∧
  ∀ᶠ b in 𝓝 p, |f b - c| ≤ ε ∧ ∀ a ∈ A, ∀ a' ∈ A', b.2 * a' * (b.1 * a)⁻¹ ∈ V

include N in
theorem eventually_density (c : Continuous k) (b : IsCompact (closure U)) (pos : 0 < ε) (u u' : Gt) :
    ∀ᶠ Z in (𝓝 (1 : Gt)).smallSets, 𝒯.Density U (u • Z) (u' • Z) (fun b => k (b.2 * (u' * u⁻¹) * b.1⁻¹)) ε := by
  refine (Eventually.curry (p := fun x : _ × _ => ∃ V c, 𝒯.Nearly V c ε ∧ ∀ᶠ b : Gt × Gt in 𝓝 x.2, |k (b.2 * (u' * u⁻¹) * b.1⁻¹) - c| ≤ ε ∧
    ∀ a ∈ u • (x.1 : Set Gt), ∀ a' ∈ u' • x.1, b.2 * a' * (b.1 * a)⁻¹ ∈ V) ((b.prod b).mem_prod_nhdsSet_of_forall fun p _ => ?_)).mono fun _ h => h.self_of_nhdsSet
  obtain ⟨V, v, near⟩ := N.signed (p.2 * (u' * u⁻¹) * p.1⁻¹) ε pos
  obtain ⟨Z, z, W, w, l⟩ := mem_nhds_prod_iff.1 <| Continuous.tendsto' (f := fun x : (Gt × Gt) × Gt × Gt => x.2.2 * (u' * x.1.2) * (x.2.1 * (u * x.1.1))⁻¹)
    (by fun_prop) ((1, 1), p) _ (by simp [mul_assoc]) v
  obtain ⟨A, a, A', a', s⟩ := mem_nhds_prod_iff.1 z
  have osc := Continuous.tendsto (f := fun b : Gt × Gt => k (b.2 * (u' * u⁻¹) * b.1⁻¹)) (by fun_prop) p (Metric.closedBall_mem_nhds _ pos)
  filter_upwards [(eventually_smallSets_subset.2 (inter_mem a a')).prod_mk (eventually_mem_nhds_iff.2 (inter_mem osc w))] with x m
  refine ⟨V, _, near, mem_of_superset m.2 fun b n => ⟨n.1, ?_⟩⟩
  rintro _ ⟨e, i, rfl⟩ _ ⟨e', i', rfl⟩
  exact @l ((e, e'), b) ⟨s ⟨(m.1 i).1, (m.1 i').2⟩, n.2⟩

namespace Star.Tree

include h

theorem number_two (T : X.Tree (Fin 2)) (s) : T.number s = 𝒯.size (s 0) * 𝒯.size (s 1) * corank (j X.treeEdgeSum ⊔ T.tip 𝒱 s 0 ⊔ T.tip 𝒱 s 1) := by
  simp [T.number_eq 𝒱 s h, univ_fin2, sup_assoc]

include N

theorem corank_three (T : X.Tree κ) (s a b c) (p : a ≠ b) (q : a ≠ c) (r : b ≠ c) : corank (j X.treeEdgeSum ⊔ T.tip 𝒱 s a ⊔ T.tip 𝒱 s b ⊔ T.tip 𝒱 s c) = 0 := by
  have := N.three (T.comap ![a, b, c] (by simp [Injective, Fin.forall_fin_succ, p, q, r, p.symm, q.symm, r.symm])) ![s a, s b, s c]
  rw [number_eq 𝒱 _ _ h] at this
  simpa [show (univ : Finset (Fin 3)) = {0, 1, 2} from rfl, tip, sup_assoc] using (mul_eq_zero.1 this).resolve_left (prod_pos fun _ _ => size_pos _).ne'

include 𝒱 in
theorem signed_near (T : X.Tree (Fin 2)) (e : ∀ a, T.S a = (· * g) ⁻¹' U) (meas : MeasurableSet U) (bdd : IsCompact (closure U)) (pos : 0 < X.jets)
    {f : Gt × Gt → ℝ} (c : Continuous f) (sub : ∀ i, ∀ a ∈ support (X.α i), g⁻¹ * a * g₀ ∈ B i) (near : 𝒯.Density U (B (T.up 0)) (B (T.up 1)) f ε) :
    |∑ s : ℤˣ, ∑ s' : ℤˣ, (s : ℤ) * (s' : ℤ) * (T.number ![s, s'] / X.jets) + 2 * ∫ b in U ×ˢ U, f b| ≤ 2 * (2 * ε * volume.real U ^ 2) := by
  let n (s) (S S') := 𝒯.size (s 0) * 𝒯.size (s 1) * corank (j X.treeEdgeSum ⊔ T.tip 𝒱 s 0 ((· * g) ⁻¹' S) ⊔ T.tip 𝒱 s 1 ((· * g) ⁻¹' S'))
  let q (S S') := (∑ s : ℤˣ, ∑ s' : ℤˣ, (s : ℤ) * (s' : ℤ) * n ![s, s'] S S') / X.jets
  let P {S S'} (a : S ⊆ U) (b : S' ⊆ U) (m : MeasurableSet S) (m' : MeasurableSet S') :=
    T.part (fun a => (· * g) ⁻¹' ![S, S'] a) (fun a => measurable_mul_const g (by fin_cases a <;> assumption))
      fun a => e a ▸ Set.preimage_mono (by fin_cases a <;> assumption)
  suffices |q U U / -2 - ∫ b in U ×ˢ U, f b| ≤ 2 * ε * (volume.real U * volume.real U) by
    simp only [← mul_div_assoc, ← sum_div, T.number_two 𝒱 h, e]
    change |q U U + _| ≤ _
    rw [abs_le] at this ⊢; constructor <;> linarith
  refine near_integral meas bdd c (q · · / -2) (fun S a S' b Z m m' z => ?_) fun p m => ?_
  · have split (s x y) := (P a b m m').corank_split 𝒱 s h x (measurable_mul_const g z) <|
      ((P a b m m').isDistrib 𝒱 s h).sup (relations_mem₂ _ _ _ h) (tip_mem_values _ _ _ h y (measurable _ y) le_rfl)
    have l (s) : n s S S' = n s (S ∩ Z) S' + n s (S \ Z) S' := by
      simp only [n, ← mul_add, sup_right_comm (j X.treeEdgeSum) (T.tip 𝒱 s 0 _)]; exact congrArg _ (split s 0 1)
    have r (s) : n s S S' = n s S (S' ∩ Z) + n s S (S' \ Z) := by simp only [n, ← mul_add]; exact congrArg _ (split s 1 0)
    exact ⟨by simp only [q, l, mul_add, sum_add_distrib, add_div], by simp only [q, r, mul_add, sum_add_distrib, add_div]⟩
  obtain ⟨V, r, near, w⟩ := near p m
  refine ⟨_, w, r, fun _ => And.left, fun S a S' b m m' l => ?_⟩
  have := near (P a b m m') fun x p x' p' y q y' q' => by simpa [mul_assoc] using (@l (y * g, y' * g) ⟨q, q'⟩).2 _ (sub _ x p) _ (sub _ x' p')
  simp only [show ∀ s, (P a b m m').number s = n s S S' from number_two 𝒱 h _,
    show (P a b m m').jets = X.jets * (volume.real S * volume.real S') by simp [jets, P, measureReal_def], abs_le] at this
  simp only [q, abs_le]; generalize ∑ s : ℤˣ, (_ : ℝ) = x at this ⊢
  constructor <;> field_simp <;> linarith

theorem count_near {n : ℕ} (T : X.Tree (Σ _ : ι, Fin (n + 2))) (up : ∀ a, T.up a = a.1) (S : ∀ a, T.S a = (· * g) ⁻¹' U)
    (meas : MeasurableSet U) (bdd : IsCompact (closure U)) (pos : 0 < X.jets) {f : ι → ι → Gt × Gt → ℝ} (c : ∀ i i', Continuous (f i i'))
    (sub : ∀ i, ∀ a ∈ support (X.α i), g⁻¹ * a * g₀ ∈ B i) (near : ∀ i i', 𝒯.Density U (B i) (B i') (f i i') ε)
    (A : ℤˣ → Finset (Fin (n + 2))) (lo : ∀ s, t - L ≤ #(A s) / 𝒯.size s) (hi : ∀ s, #(A s) / 𝒯.size s ≤ t) (l : ∀ s, 1 / 𝒯.size s ≤ L) (s : ι → ℤˣ) :
    |(corank X.treeEdgeSum - (∑ e, exc (univ.inf fun i => (A (e * s i)).inf fun a => value 𝒱 (X.leaf i) (T.copy ⟨i, a⟩) (e * s i) ((· * g) ⁻¹' U)) (j X.treeEdgeSum)) / 2) / X.jets -
      loss d (volume.real U) (Fintype.card ι) t X.width (∑ i, ∑ i', (s i : ℤ) * (s i' : ℤ) * ∫ b in U ×ˢ U, f i i' b)| ≤
        error d (volume.real U) (Fintype.card ι) t X.width (E * (1 + ∑ i, (X.peak i + 1))) L ε := by
  let T₁ (a) := T.comap ![a] (injective_of_subsingleton _)
  let T₂ (a b) (n : a ≠ b) := T.comap ![a, b] (by simp [Injective, Fin.forall_fin_two, n, n.symm])
  let x (i s) := (T₁ ⟨i, 0⟩).number ![s] / X.jets
  let z (i i' s s') := (T₂ ⟨i, 0⟩ ⟨i', 1⟩ (by simp)).number ![s, s'] / X.jets
  have p := 𝒯.size_pos
  have nonneg {m} (T : X.Tree (Fin m)) (s) : 0 ≤ T.number s / X.jets :=
    div_nonneg (T.number_eq 𝒱 s h ▸ mul_nonneg (prod_pos fun _ _ => p _).le (corank_nonneg _)) pos.le
  have count (s : ι → ℤˣ) : ∑ i, #(A (s i)) / 𝒯.size (s i) * x i (s i) - (∑ i, ∑ i', #(A (s i)) / 𝒯.size (s i) * (#(A (s i')) / 𝒯.size (s i')) * z i i' (s i) (s i') -
      ∑ i, #(A (s i)) / 𝒯.size (s i) * (1 / 𝒯.size (s i)) * z i i (s i) (s i)) / 2 =
      (corank X.treeEdgeSum - exc (univ.inf fun i => (A (s i)).inf fun a => value 𝒱 (X.leaf i) (T.copy ⟨i, a⟩) (s i) ((· * g) ⁻¹' U)) (j X.treeEdgeSum)) / X.jets := by
    have one (a) : corank (j X.treeEdgeSum ⊔ T.tip 𝒱 (s ·.1) a) = X.jets * (x a.1 (s a.1) / 𝒯.size (s a.1)) := by
      have := p (s a.1)
      simp only [x]; rw [number_congr 𝒱 _ _ h (T₁ a) (by simp [T₁, up]) (by simp [T₁, S]), number_eq 𝒱 _ _ h]
      simp [T₁, tip, field]
    have := (T.isDistrib 𝒱 (s ·.1) h).corank_eq (relations_mem₂ _ _ _ h) (fun a => T.tip_mem_values 𝒱 _ h a (T.measurable a) le_rfl) (T.corank_three 𝒱 h N _)
      (fun a b => X.jets * (z a.1 b.1 (s a.1) (s b.1) / (𝒯.size (s a.1) * 𝒯.size (s b.1)))) (fun a b n => by
        have := p (s a.1); have := p (s b.1)
        simp only [z]; rw [number_congr 𝒱 _ _ h (T₂ a b n) (by simp [T₂, up, Fin.forall_fin_two]) (by simp [T₂, S]), number_two 𝒱 h]
        simp [T₂, tip, field]) (univ.sigma fun i => A (s i))
    simp only [one, ← mul_sum] at this
    simp only [tip, up, S, inf_sigma, sum_sigma, sum_const, nsmul_eq_mul] at this
    rw [show ∀ Y, corank X.treeEdgeSum - exc Y (j X.treeEdgeSum) = corank (j X.treeEdgeSum ⊔ Y) by simp [corank, exc, sup_comm], this, ← mul_sub, mul_div_assoc, ← mul_sub,
      mul_div_cancel_left₀ _ pos.ne']
    simp only [mul_sum]; congr! 2 with i; ring; congr! 2 with i; congr! 1; ring; ring
  have := mean_near s (x := x) (z := z) (P := 2 * d * X.width * volume.real U) (Q := 2 * (d * volume.real U) ^ 2) (E := E * (1 + ∑ i, (X.peak i + 1)) * volume.real U)
    (fun s => div_nonneg (by simp) (p s).le) lo hi (fun s => (one_div_pos.2 (p s)).le) l (fun _ _ => nonneg ..) (fun _ _ _ _ => nonneg ..)
    (fun i => by
      have := N.one (T₁ ⟨i, 0⟩)
      rw [show (T₁ _).jets = X.jets * volume.real U by simp [jets, T₁, S, measureReal_def]] at this
      simp only [x, ← sum_div, abs_le] at this ⊢; constructor <;> field_simp <;> linarith)
    (fun i i' => by simp only [z, ← sum_div, N.two]; simp [jets, T₂, S, measureReal_def, field])
    fun i i' => signed_near 𝒱 h N _ (fun _ => S _) meas bdd pos (c i i') sub (by simpa [T₂, up] using near i i')
  simp only [count (_ * s ·)] at this
  simp only [sum_signs, abs_le, loss, error, sub_div, add_div, div_right_comm _ 2 X.jets] at this ⊢
  constructor <;> linarith only [this]

end Star.Tree

end SteinbergRankThree.Picard.Wild.TestTree
