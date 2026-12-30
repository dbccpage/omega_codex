import Gln.GaussianModel.RankTwo.Congruence.Rows.Bound.TubePointBound
import Gln.GaussianModel.RankTwo.Congruence.Rows.WitnessOperations
import Gln.GaussianModel.RankTwo.Foundations.Weights.Cells

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Lattices Filter Topology Finset

variable {K : Lin} [Tensor K] [ValuedField K] {Q ι : Type} [Fintype ι] {𝒰 : Ultrafilter ℝ} {𝒱 : Ultrafilter Q} {A I : G × Q → K.Sub Unit}
  {N : K.Sub Unit} {M : K.Mod Unit} {r v D w θ e e' δ : ℝ}

abbrev tubes (𝒰 : Ultrafilter ℝ) (𝒱 : Ultrafilter Q) : Weight (G × Q) := (mean 𝒰).prod (ultrafilterLimitMean 𝒱)

theorem restrict_tubes (U : Set G) (f : G × Q → ℝ) : (tubes 𝒰 𝒱).restrict (Prod.fst ⁻¹' U) f = (mean 𝒰).restrict U fun g => ultrafilterLimitMean 𝒱 fun q => f (g, q) := by
  simp only [Weight.restrict_apply, Weight.prod_apply]
  exact Weight.congr _ fun g => by by_cases m : g ∈ U <;> simp [m]

theorem IsSystem.tendsto (h : IsSystem 𝒰 𝒱 N A r) : Tendsto (fun g => ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) (mean 𝒰).ae (𝓝 r) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 (((mean 𝒰).eq_zero_iff fun _ => abs_nonneg _).1 h.rank)

variable (𝒱) in
def _root_.RankTwoForms.Congruence.Witness.degree (Z : Witness M A I θ) (D r e : ℝ) (g : G) : ℝ := D / r * ultrafilterLimitMean 𝒱 fun q => Z.gain e (A (g, q)) (I (g, q))

@[fun_prop] theorem bdd_degree (Z : Witness M A I θ) : Bdd (Z.degree 𝒱 D r e) := (Bdd.const _).mul (bdd_gain 𝒱 Z e)

theorem degree_le (Z : Witness M A I θ) (x : IsSystem 𝒰 𝒱 ⊤ A r) (y : IsSystem 𝒰 𝒱 ⊤ I v) (b : M ≲ ball 0) (hD : 0 ≤ D) (he : 0 < e)
    (l : Z.length * (D * v) ≤ w) (d : 0 < δ) : ∀ᶠ g in (mean 𝒰).ae, Z.degree 𝒱 D r e g ≤ w + δ := by
  have := x.pos
  filter_upwards [(((x.tendsto.mul y.tendsto).const_mul (Z.length : ℝ)).const_mul (D / r)).eventually_le_const (u := w + δ) (by field_simp; nlinarith)] with g h
  exact le_trans (mul_le_mul_of_nonneg_left (Bound.gain_mem (N := ⊤) Z (by simpa) he g).2 (by positivity)) h

theorem exists_full (Z : Witness M A I θ) (y : IsSystem 𝒰 𝒱 ⊤ I v) (b : M ≲ ball 0) (hD : 0 ≤ D) (hr : 0 < r) (he : 0 < e') (le : e' ≤ e)
    (l : Z.length * (D * v) ≤ w) (k : ℝ) : ∃ Z' : Witness (M ⊔ ball (k + 1)) A I θ, Z'.length = Z.length ∧
      ∀ᶠ g in (mean 𝒰).ae, Z.degree 𝒱 D r e g ≤ Z'.degree 𝒱 D r e' g + (w + 1) / r * tubeLen 𝒱 A (ball k) (M ⊔ ball (k + 1)) g := by
  have m l : Lies (Z.copy l '' Z.sites)ᶜ (M ⊔ ball (k + 1)) := Class.sup _ (Z.lies_base l) (by simp)
  refine ⟨Z.mono le_sup_left m, rfl, ?_⟩
  filter_upwards [((y.tendsto.const_mul D).const_mul (Z.length : ℝ)).eventually_le_const (u := w + 1) (by linarith)] with g h
  have gen a : gens (M ⊔ ball (k + 1)) (M ⊔ sub a) ≤ len (ball k) (M ⊔ ball (k + 1) ⊔ sub a) := by
    have := le_len_sup_twist (ball k) (M ⊔ sub a) zero_le_one
    rw [twist_ball, add_comm, one_mul, sup_right_comm] at this
    rwa [← gens_sup, show M ⊔ ball (k + 1) ⊔ (M ⊔ sub a) = ball (k + 1) ⊔ (M ⊔ sub a) by order, gens_sup]
  have := le_of_tendsto_of_tendsto' (tendsto_ultrafilterLimitMean 𝒱 _ (Bound.bdd_gain' Z e (A ⟨g, ·⟩) (I ⟨g, ·⟩)))
    ((tendsto_ultrafilterLimitMean 𝒱 _ (Bound.bdd_gain' (Z.mono le_sup_left m) e' (A ⟨g, ·⟩) (I ⟨g, ·⟩))).add
      (((Bound.tendsto_len 𝒱 (A ⟨g, ·⟩) (ball k) (M ⊔ ball (k + 1))).mul (tendsto_ultrafilterLimitMean 𝒱 fun q => exc ⊤ (I (g, q)))).const_mul (Z.length : ℝ))) fun q => by
    have e : exc ⊤ (I (g, q)) = 1 - rk (I (g, q)) := by simp [exc]
    grw [Z.gain_anti he le, Z.gain_le_mono le_sup_left m (by within) he (Z.on_kernel · _) (Z.on_block _), ← e, gen]
    exact exc_nonneg ..
  have z := (tubeLen_mem 𝒱 (L := ball k) (L' := M ⊔ ball (k + 1)) A g).1
  unfold Witness.degree
  grw [this, ← h]
  unfold tubeLen; apply le_of_eq; ring

theorem sum_cells_le {P : Type} (μ : Weight P) (cell : P → ι) (E : P → Prop) [DecidablePred E] (C : ℝ) {f f' : ι → P → ℝ} {x : P → ℝ}
    (b : ∀ i, Bdd (f i)) (b' : ∀ i, Bdd (f' i)) (bx : Bdd x) (z : ∀ g, 0 ≤ x g) (l : ∀ i, ∀ δ > 0, ∀ᶠ g in μ.ae, f i g ≤ w + δ)
    (l' : ∀ i, ∀ᶠ g in μ.ae, f i g ≤ f' i g + x g) : ∑ i, μ.restrict (cell ⁻¹' {i}) (f i) ≤
      (μ fun g => if E g then f' (cell g) g else -C) + (w + C) * (μ fun g => if E g then 0 else 1) + μ x := by
  have k {f : ι → P → ℝ} (b : ∀ i, Bdd (f i)) : Bdd fun g => f (cell g) g :=
    .of_abs_le (fun g => single_le_sum (f := (|f · g|)) (by simp) (mem_univ _)) (.sum _ fun i => (b i).abs)
  have := k b'
  rw [← μ.const_mul, ← μ.map_add, ← μ.map_add]
  refine (μ.apply_cells cell f).ge.trans (μ.le_of_forall_pos (fun δ d => ?_) (k b) (((this.ite E (.const _)).add (by fun_prop)).add bx))
  filter_upwards [eventually_all.2 (l · δ d), eventually_all.2 l'] with g h h'
  split_ifs <;> linarith [h (cell g), h' (cell g), z g]

end RankTwoForms.Congruence.Rows
