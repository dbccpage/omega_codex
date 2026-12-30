import Gln.GaussianModel.TensorProducts.CuspForms.Smooth.GermDerivativeBounds

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit Cusp.Smooth Filter Topology
open scoped ContDiff SchwartzMap

variable {n : ℕ} {ι κ : Type} {R a : ι → ℝ} {S : ι → Set ℕ} {K : ι → Set (Fin n → 𝔸)} {F W : ι → GL (Fin n) 𝔸 → ℂ}

theorem Cusp.IsSmooth.mild {F : GL (Fin n) 𝔸 → ℂ} (s : Cusp.IsSmooth F) : MildSmooth R fun _ => F := mild_of_smooth s

theorem MildSmooth.mul (f : MildSmooth R F) (w : MildSmooth R W) : MildSmooth R fun i h => F i h * W i h := mild_mul f w

theorem mildSmooth_position {χ : ℝ → ℂ} (d : ContDiff ℝ ∞ χ) (s : HasCompactSupport χ) (a : ι → ℝ) :
    MildSmooth R fun i (h : GL (Fin n) 𝔸) => χ (position h - a i) :=
  mild_comp (s.toSchwartzMap d) contDiffAt_logDet (.const 1) fun i h => ⟨.id .., position h - a i, ContinuousLinearMap.norm_id_le,
    .of_forall fun x g e => congrArg χ (by simp [position_join, e, add_sub_assoc])⟩

theorem mildSmooth_covector (Ψ : 𝓢(Euc (Fin n), ℂ)) (s : HasCompactSupport Ψ) (j : Fin n) {u : ι → Euc (Fin n)} {r : ι → ℝ} (bu : Bounded R u)
    (pos : ∀ i, 0 < r i) (inv : Bounded R fun i => (r i)⁻¹) : MildSmooth R fun i (h : GL (Fin n) 𝔸) => Ψ ((r i)⁻¹ • (real (h⁻¹.1 j) - u i)) := by
  let β : Euc (Fin n) →L[ℝ] Mat n →L[ℝ] Euc (Fin n) := (LinearMap.mk₂ ℝ (fun (v : Euc (Fin n)) (y : Mat n) => WithLp.toLp 2 fun k => ∑ l, v l * y l k)
    (by intros; ext; simp [add_mul, Finset.sum_add_distrib]) (by intros; ext; simp [Finset.mul_sum, mul_assoc])
    (by intros; ext; simp [mul_add, Finset.sum_add_distrib]) (by intros; ext; simp [Finset.mul_sum, mul_left_comm])).toContinuousBilinearMap
  have val (v y k) : β v y k = ∑ l, v l * y l k := rfl
  obtain ⟨C, le⟩ := s.isCompact.isBounded.exists_norm_le
  refine mild_comp (B := fun i => ‖β‖ * (|C| + ‖(r i)⁻¹ • u i‖)) Ψ contDiffAt_inverse (by bounded) fun i h => ?_
  have move {g : GL (Fin n) ℝ} {x : Cusp.Smooth.Mat n} (e : g.1 = 1 + Matrix.of x) : (r i)⁻¹ • (real ((Chain.join g 1 * h)⁻¹.1 j) - u i) =
      β ((r i)⁻¹ • real (h⁻¹.1 j)) (fun a b => (1 + Matrix.of x : Matrix _ _ ℝ)⁻¹ a b) + -((r i)⁻¹ • u i) := by
    rw [smul_sub, sub_eq_add_neg, map_smul, _root_.smul_apply, ← e, ← Matrix.coe_units_inv, mul_inv_rev, Cusp.Smooth.join_inv]
    congr 2
    ext k
    rw [val, real_apply, Units.val_mul, Matrix.mul_apply, Prod.fst_sum]; rfl
  by_cases m : (r i)⁻¹ • (real (h⁻¹.1 j) - u i) ∈ tsupport Ψ
  · refine ⟨_, _, β.le_opNorm_of_le ?_, .of_forall fun x g e => congrArg Ψ (move e)⟩
    grw [← le_abs_self C, ← le _ m, smul_sub]; exact norm_le_norm_sub_add ..
  have c := ((β ((r i)⁻¹ • real (h⁻¹.1 j))).continuous.continuousAt.comp contDiffAt_inverse.continuousAt).tendsto.add_const (-((r i)⁻¹ • u i))
  rw [Function.comp_apply, ← move (g := 1) (by simp), Cusp.Smooth.join_one, one_mul] at c
  refine ⟨0, (r i)⁻¹ • (real (h⁻¹.1 j) - u i), by rw [norm_zero]; positivity, (c.eventually (notMem_tsupport_iff_eventuallyEq.1 m)).mono fun x z g e => ?_⟩
  rw [move e, _root_.zero_apply, zero_add, image_eq_zero_of_notMem_tsupport m]; exact z

theorem mildSmooth_finite (f : ι → GL (Fin n) 𝔸f → ℂ) {B : ι → ℝ} (b : Bounded R B) (le : ∀ i k, ‖f i k‖ ≤ B i) :
    MildSmooth R fun i h => f i (finiteGL h) := by
  refine of_germs b (fun i h _ => f i (finiteGL h)) (fun _ _ => contDiffAt_const) (fun i h => .of_forall fun _ _ _ => by simp [Chain.join])
    fun k => ⟨1, zero_le_one, fun i h => ?_⟩
  cases k
  · simpa using (le ..).trans (le_big _)
  · simpa [iteratedFDeriv_succ_const] using pow_nonneg (big_pos _).le _

theorem Expands.dilate [NeZero n] (e : Expands R S 0 (fun _ => .univ) F) (b : Bounded R fun i => Real.exp |a i|) {c : ι → ℂ} (k : Bounded R c) :
    Expands R S a (fun _ => .univ) fun i h => c i * F i (dilation n (a i) * h) := by
  obtain ⟨W, w, -, δ, small, near⟩ := e
  have move (i) (g h : GL (Fin n) 𝔸) := (Cusp.Smooth.commute_dilation (a i) g).left_comm h
  refine ⟨fun i h => c i * W i (dilation n (a i) * h), ⟨fun i h u m => ?_, ?_, ?_, fun z => ?_, ?_⟩, by simp, _, k.norm.mul_negligible small, fun i h => ?_⟩
  · rw [← mul_assoc _ h, w.twist _ _ m, mul_left_comm]
  · exact w.level.imp fun _ => .imp_right fun l i => (l i).imp fun _ l => ⟨l.1, l.2.1, fun k m h => by simp only [move, l.2.2 k m]⟩
  · have e (i h) : germ (fun h => W i (dilation n (a i) * h)) h = germ (W i) (dilation n (a i) * h) := by unfold germ; simp only [move]
    refine (mildSmooth_finite (fun i _ => c i) k.norm fun _ _ => le_rfl).mul ⟨fun i h => e i h ▸ w.smooth.1 _ _, ?_⟩
    exact w.smooth.2.imp fun _ => .imp_right fun l k => (l k).imp fun _ l i h => e i h ▸ l _ _
  · simpa [Cusp.Smooth.position_dilation] using w.short (right_ne_zero_of_mul z)
  · obtain ⟨Q, δ, q, small, le⟩ := w.tail
    refine ⟨_, _, b.mul q, k.norm.mul_negligible small, fun i h s far => ?_⟩
    simp only [norm_mul, ← Finset.mul_sum, ← mul_assoc _ h]
    gcongr
    refine le _ _ _ fun γ m u o f => far γ m u o ?_
    simpa [← Cusp.Smooth.dilation_inv, mul_assoc] using Cusp.Smooth.framed_dilation f (-a i)
  · simp only [poincare, tsum_mul_left, ← mul_sub, norm_mul, ← mul_assoc _ h]
    gcongr; exact near ..

theorem Expands.comp (h : Expands R S a K F) (e : κ → ι) :
    Expands (fun k => R (e k)) (fun k => S (e k)) (fun k => a (e k)) (fun k => K (e k)) fun k => F (e k) :=
  let ⟨W, ⟨twist, ⟨_, b, level⟩, ⟨d, _, b', smooth⟩, short, _, _, q, z, tail⟩, mem, _, small, near⟩ := h
  ⟨fun k => W (e k), ⟨fun _ => twist _, ⟨_, b.comp e, fun _ => level _⟩, ⟨fun _ => d _, _, b'.comp e, fun j => (smooth j).imp fun _ l _ => l _⟩, short,
    _, _, q.comp e, z.comp e, fun _ => tail _⟩, fun _ => mem _, _, small.comp e, fun _ => near _⟩

theorem Expands.exists_le (h : Expands R S a K F) :
    ∃ C : ℕ, ∀ S' : ι → Set ℕ, (∀ i, ∀ d ∈ S i, d ≤ big (R i) ^ C → d ∈ S' i) → Expands R S' a K F := by
  obtain ⟨W, ⟨twist, ⟨M, b, level⟩, smooth, short, Q, δ, q, z, tail⟩, rest⟩ := h
  obtain ⟨C, le⟩ := (b.max q).exists_le
  refine ⟨C, fun S' sub => ⟨W, ⟨twist, ⟨M, b, fun i => (level i).imp fun d l => ⟨sub i d l.1 ?_, l.2⟩⟩, smooth, short, Q, δ, q, z, fun i h s far =>
    tail i h s fun γ m u o f => far γ m u o ⟨f.1, f.2.imp fun d l => ⟨sub i d l.1 ?_, l.2⟩⟩⟩, rest⟩⟩
  exacts [l.2.1.trans (le_of_max_le_left (le i)), l.2.1.trans (le_of_max_le_right (le i))]

end GaussianTensorProducts
