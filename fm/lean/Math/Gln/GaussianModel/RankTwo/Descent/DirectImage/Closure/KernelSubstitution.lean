import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.Defs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.HullAsTest
import Gln.GaussianModel.RankTwo.BaseChange.Values.FunctionField
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Heights.Thick
open scoped BigOperators
variable {E k : Lin} [Tensor E] [Tensor k] {ι κ α β : Type} [Finite ι] [Finite κ] [Finite α] {T : Set Site} {P : SubField k} {Λ : ℝ}
  {X : ℕ → k.Sub ι} {Y N : k.Sub ι}

variable (T P X Y) in
def Dominates : Prop := ∀ n (Z : k.Sub (ι × Fin n)), On Tᶜ Z → (∀ j, exc (Y.left _) Z ≤ exc ((X j).left _) Z) ∧
  (P Z → Tendsto (fun j => exc ((X j).left _) Z) atTop (𝓝 (exc (Y.left _) Z)))

theorem excess_map_left (φ : Mat κ ι) (X : k.Sub κ) (Z : k.Sub ι) : exc (X.map φ) Z = exc X (Z.comap φ) := by
  have a := rk_exact φ (X ⊓ Z.comap φ)
  rw [Lin.Sub.map_inf_comap, inf_assoc, inf_of_le_right (show ker φ ≤ Z.comap φ from Lin.Sub.comap_mono _ bot_le)] at a
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact φ X]

theorem dominates_tuple {A' : ℕ → β → k.Sub Unit} {A} (h : Covers T P A' A) (b : α → β) {g : α → Equiv.Perm Site} (x : ∀ a, ∀ s ∈ T, g a s = s)
    (φ : Mat (α × Unit) ι) : Dominates T P (fun j => (tuple b g (A' j)).map φ) ((tuple b g A).map φ) := fun n Z z => by
  let ψ : Mat ((α × Fin n) × Unit) (ι × Fin n) := (φ.left (Fin n)).comp (.pull fun p => ((p.1.1, p.2), ()))
  have e (A : β → k.Sub Unit) : exc (((tuple b g A).map φ).left _) Z = ∑ᶠ p : α × Fin n, rk (A (b p.1)) - rk (tuple (b ·.1) (g ·.1) A ⊓ Z.comap ψ) := by
    have := Fintype.ofFinite α
    have : (tuple b g A).left (Fin n) = (tuple (α := α × Fin n) (b ·.1) (g ·.1) A).map (.pull fun p => ((p.1.1, p.2), ())) := by
      ext v; simp [tuple]
      exact ⟨fun h => ⟨fun p => v ((p.1.1, ()), p.1.2), fun a i => h i a, rfl⟩, fun ⟨w, h, e⟩ i a => e ▸ h a i⟩
    rw [left_map, this, excess_map_left, excess_map_left, excess_eq_rank_sub_rank_inf₂]
    simp [tuple, ψ, finsum_eq_sum_of_fintype, Lin.Sub.comap_comap]
  simp only [e, h.rk_eq]
  exact ⟨fun j => sub_le_sub_left (h.le j (α := α × Fin n) (b ·.1) (g := (g ·.1)) (x ·.1) ((On _).comap z)) _,
    fun p => (h.tendsto (α := α × Fin n) (b ·.1) (g := (g ·.1)) (x ·.1) ((On _).comap z) (P.comap p)).const_sub _⟩

private theorem excess_sup_eq_sub₂ (J X B : k.Sub ι) : exc J (X ⊔ B) = exc (J ⊔ X) B - exc X B := by simp [exc, sup_assoc]

omit [Tensor k] in
theorem mem_kernels {n : ℕ} {P : Class k} {X : Fin n → k.Sub ι} (x : ∀ i, P (X i)) : P (kernels X) := P.reindex (P.pi x)

theorem hullTest_sup {n : ℕ} (G) (N X : k.Sub ι) (b : Fin n → k.Sub ι) : hullTest G N (fun i => X ⊔ b i) =
    hullTest G N b + (exc (X.left _) (N.tens G ⊔ kernels b) - exc (X.left _) (kernels b)) / rk G := by
  have e : X.left (Fin n) = kernels fun _ => X := by ext; simp [kernels]
  have : kernels (fun i => X ⊔ b i) = X.left _ ⊔ kernels b := by simp [e, kernels, pi_sup, reindex_sup]
  simp only [hullTest, this, exc, sup_left_comm (N.tens G)]; ring

variable [Complete k] [Complete E]

namespace Dominates
variable (h : Dominates T P X Y) (t : T.Countable) (o : On Tᶜ N) (l : 0 ≤ Λ)
include t o l

include h in
theorem rawHull_le [IsRich k] (j) {B} (oB : On Tᶜ B) : rawHull (Fun.const k).range Λ (Fun.const k N) (Fun.const k Y ⊔ B) + Λ * exc (Fun.const k Y) B ≤
    rawHull (Fun.const k).range Λ (Fun.const k N) (Fun.const k (X j) ⊔ B) + Λ * exc (Fun.const k (X j)) B := by
  obtain ⟨b, -, off, rfl⟩ := exists_ultralimit_on oB
  have e (X : k.Sub ι) : Fun.const k X ⊔ ulim _ b = ulim _ fun i => X ⊔ b i := by simp
  simp only [e, Fun.rawHull_eq, ← Fun.share_eq]
  wlog one : 1 ≤ Λ generalizing Λ
  · have i : Λ * Fun.mean.mass ≤ 1 := by simp; linarith
    rw [Weight.hull_of_le_one _ _ _ i, Weight.hull_of_le_one _ _ _ i, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by simpa using this zero_le_one le_rfl) l
  obtain ⟨U, u, s, n, x, y, m⟩ := Site.exists_large <| (Site.eventually_subset t).and <| (eventually_on N).and <| (eventually_on (X j)).and <|
    (eventually_on Y).and (eventually_countable_forall.2 fun i => eventually_on (b i))
  have t (c : ℝ) : Tendsto (fun ε => c + ε * rk N) (𝓝[>] 0) (𝓝 c) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (t _) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  obtain ⟨r, p, q⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat Λ).sqrt.const_mul 3).eventually_lt_const (u := ε) (by simpa))).exists
  obtain ⟨G, -, g, rfl, le⟩ := exists_mean_hullTest (rich_top (Ω := k)) u one p q
  have e (X : k.Sub ι) : (Fun.mean.pow r fun y => hullTest G N fun i => X ⊔ b (y i)) + r / rk G * Fun.mean.share b X =
      Fun.mean.pow r fun y => hullTest G N (fun i => b (y i)) + exc (X.left _) (N.tens G ⊔ kernels fun i => b (y i)) / rk G := by
    simp (disch := fun_prop) [hullTest_sup, excess_left_kernels, fun a => Fun.mean.pow_eval (n := r) (f := fun i => exc X (b i)) a, Weight.share]; ring
  grw [le _ n fun i => Class.sup _ y (m i), ← mean_hullTest_le _ p n (fun i => Class.sup _ x (m i)) g, add_right_comm, e, e]
  gcongr 1
  refine Weight.mono _ fun y => ?_
  gcongr _ + ?_ / _; · exact rk_nonneg _
  exact (h r _ (Class.sup _ (Class.tens _ o (On.mono g (Set.compl_subset_compl.2 s))) (mem_kernels fun _ => off _))).1 j

theorem tendsto_rawHull [IsRich E] {f : SitedFieldEmbedding E k} (h : Dominates T f.range X Y) (c : f.range N) {S : Surf E} {B} (m : S.V.field B) (oB : On Tᶜ B) :
    Tendsto (fun j => rawHull (Fun.const k).range Λ (Fun.const k N) (Fun.const k (X j) ⊔ Fun.map f B)) atTop
      (𝓝 (rawHull (Fun.const k).range Λ (Fun.const k N) (Fun.const k Y ⊔ Fun.map f B))) := by
  replace m : S.fieldOver f (Fun.map f B) := SubField.sup_right ⟨_, m, rfl⟩
  obtain ⟨b, -, off, rfl⟩ := exists_ultralimit_on oB
  have e (X : k.Sub ι) : Fun.const k X ⊔ Fun.map f (ulim _ b) = ulim _ fun i => X ⊔ f (b i) := by simp
  simp only [e, Fun.rawHull_eq]
  wlog one : 1 ≤ Λ generalizing Λ
  · have i : Λ * Fun.mean.mass ≤ 1 := by simp; linarith
    simpa [Weight.hull_of_le_one _ _ _ i l] using (this zero_le_one le_rfl).const_mul Λ
  rw [SitedFieldEmbedding.uprod_ultralimit] at m
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (4 * Λ + rk N + 1)
  obtain ⟨r, r0, s⟩ := ((eventually_gt_atTop 0).and (S.eventually_samples m p)).exists
  obtain ⟨z, s⟩ := s.exists
  have := NeZero.of_pos r0
  obtain ⟨U, u, sub, n, y, x⟩ := Site.exists_large <| (Site.eventually_subset t).and <| (eventually_on N).and <|
    (eventually_on Y).and (eventually_countable_forall.2 fun i => (eventually_on (X i)).and (eventually_on (f (b i))))
  obtain ⟨G, k, g, price, le⟩ := exists_hullTest (Fin r) f.rich_range u one p
  have share (J) : |(Weight.uniform (Fin r)).share (fun a => f (b (z a))) J - Fun.mean.share (fun i => f (b i)) J| ≤ δ := by
    rw [Fun.share_eq, abs_sub_comm]
    simpa [Weight.share, Weight.uniform_apply, excess_eq_rank_sub_rank_inf₂, Finset.expect_eq_sum_div_card] using s.self J
  have sup {P} (w : Weight P) (a : P → _) (X J) : w.share (ι := ι) (fun i => X ⊔ f (a i)) J = w.share (fun i => f (a i)) (J ⊔ X) - w.share (fun i => f (a i)) X := by
    simp (disch := fun_prop) [Weight.share, excess_sup_eq_sub₂]
  have near {X} (o : On U X) : Fun.mean.hull Λ N (fun i => X ⊔ f (b i)) - hullTest G N (fun a => X ⊔ f (b (z a))) ∈ Set.Icc (-(2 * Λ * δ)) (2 * Λ * δ + δ * rk N) := by
    have a := le n fun a => Class.sup _ o (x (z a)).2
    have c := price ▸ hullTest_le n (fun a => Class.sup _ o (x (z a)).2) g
    have i : Fun.mean.hull Λ N (fun i => X ⊔ f (b i)) ≤ (Weight.uniform (Fin r)).hull Λ N (fun a => X ⊔ f (b (z a))) + 2 * Λ * δ :=
      Weight.hull_le_hull_add _ fun J _ => by rw [sup, sup]; nlinarith [abs_le.1 (share X), abs_le.1 (share (J ⊔ X))]
    have j : (Weight.uniform (Fin r)).hull Λ N (fun a => X ⊔ f (b (z a))) ≤ Fun.mean.hull Λ N (fun i => X ⊔ f (b i)) + 2 * Λ * δ :=
      Weight.hull_le_hull_add _ fun J _ => by rw [sup, sup]; nlinarith [abs_le.1 (share X), abs_le.1 (share (J ⊔ X))]
    constructor <;> linarith
  have v : (f.range.toClass ⊓ On Tᶜ) (kernels fun a => f (b (z a))) := mem_kernels fun _ => ⟨⟨_, trivial, rfl⟩, f.on (off _)⟩
  have w := Class.sup _ (Class.tens (f.range.toClass ⊓ On Tᶜ) ⟨c, o⟩ ⟨k, by sites⟩) v
  have t := ((((h r _ w.2).2 w.1).sub ((h r _ v.2).2 v.1)).div_const (rk G)).const_add (hullTest G N fun a => f (b (z a)))
  simp only [← hullTest_sup] at t
  filter_upwards [Metric.tendsto_nhds.1 t δ p] with j d
  rw [Real.dist_eq, abs_lt] at d ⊢
  constructor <;> linarith [(near y).1, (near y).2, (near (x j).1).1, (near (x j).1).2]

end Dominates
end RankTwoForms.Descent.Image
