import Gln.GaussianModel.SteinbergForms.Crossing.Sections.PairingLimit
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Defs
noncomputable section
namespace SteinbergForms.Sections.Mapping
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Lifting MeasureTheory
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n q L : ℕ} [n.AtLeastTwo] [NeZero q] {G : DimGroup} {Ω N : Lin} [Tensor Ω] [Complete Ω] {P I ι : Type}
  [MulAction G P] [Fintype ι] [DecidableEq ι] {V : Variety Ω G P} {F : V.Ground} {Y : Fibre n K} {Z : Y.Pt → Bool} {S U W R : Set Site} {μ : Mapping G Y}
  {E : Filling.Divisor n} {w t : ℝ} {e : G → ℝ} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]

abbrev _root_.SteinbergForms.Sections.Covering.Pulls.mapping [IsRich Ω] {v : V.Var} {C : Covering v Y} [C.V.Smooth] {Φ} (h : C.Pulls Φ) : Mapping G Y := { C with
  Φ, pulls := h.pulls, framed := h.framed.choose, width_eq := h.framed.choose_spec
  pos k := by
    obtain ⟨σ, c, p, e⟩ := h.framed.choose.diagonal
    have := congrFun ((e _).symm.trans (h.framed.choose_spec 1)) (σ.symm k)
    exact pos_of_mul_pos_right (one_pos.trans_eq (by simpa using this.symm)) (p (σ.symm k)).le }

variable (L μ E w t) in
structure Starts (ω : Width) where
  weight : Bool → Fin 2 → ℚ
  τ : Width
  wide (c : Bool) : μ.Wide (.std n (weight c ·))
  far (k : Fin 2) : t ≤ τ k
  step : (weight true · : Width) = (weight false · : Width) + μ.Φ τ
  eq : Divisor.deg E = (weight true · : Width) + μ.Φ ((L + 1) • ω)
  big : n ^ 3 • μ.orders w ≤ Divisor.deg E

theorem exists_rational (μ : Mapping G Y) (d : Width) {a b : ℝ} (lt : a < b) : ∃ (x : Fin 2 → ℚ) (τ : Width), (∀ k, τ k ∈ Set.Ioo a b) ∧ d = (x · : Width) + μ.Φ τ := by
  have inv := Function.LeftInverse.rightInverse_of_surjective μ.width_eq (LinearMap.surjective_of_injective (f := μ.Φ.toLinearMap) (Function.LeftInverse.injective μ.width_eq))
  obtain ⟨x, m⟩ := (DenseRange.piMap fun _ : Fin 2 => Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ((isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo (a := a) (b := b)).preimage
    (μ.framed.width.continuous_of_finiteDimensional.comp (continuous_sub_left d))) ⟨d - μ.Φ fun _ => (a + b) / 2, fun _ _ => by
      simp only [Function.comp, sub_sub_cancel, μ.width_eq]; constructor <;> linarith⟩
  exact ⟨x, _, fun k => m k trivial, (add_sub_cancel ..).symm.trans (congrArg _ (inv _).symm)⟩

variable (L μ w t) in
theorem eventually_starts : ∀ᶠ d in atTop, ∃ ω : Width, (∀ k, ω k ∈ Set.Icc 1 2) ∧ Nonempty (μ.Starts L (.std n d) w t ω) := by
  obtain ⟨b, wide⟩ := eventually_atTop.1 μ.eventually_wide
  filter_upwards [eventually_ge_atTop (n ^ 3 • μ.orders w), eventually_ge_atTop (b + μ.Φ (fun _ => max t 0 + 1) + μ.Φ fun _ => 2 * (L + 1))] with d big le
  have pos := L.cast_add_one_pos (α := ℝ)
  obtain ⟨x, ω, m, rfl⟩ := μ.exists_rational d (lt_two_mul_self pos)
  obtain ⟨y, τ, k, step⟩ := μ.exists_rational (x ·) (lt_add_one (max t 0))
  have low : b ≤ (y · : Width) := le_of_add_le_add_right (le_of_add_le_add_right (le.trans (by
    have mono : Monotone μ.Φ := fun _ _ h => by simpa using μ.nonneg (sub_nonneg.2 h)
    rw [step]; exact add_le_add (add_le_add le_rfl (mono (k · |>.2.le))) (mono (m · |>.2.le)))))
  refine ⟨fun i => ω i / (L + 1), fun i => ⟨(one_le_div pos).2 (m i).1.le, (div_le_iff₀ pos).2 (m i).2.le⟩, (cond · x y), τ, fun c => wide _ ?_ _ (Divisor.deg_std _),
    fun i => le_of_max_le_left (k i).1.le, step, (Divisor.deg_std _).trans (congrArg (_ + μ.Φ ·) (funext fun i => by simp; field_simp)), big.trans (Divisor.deg_std _).ge⟩
  exact c.rec low (low.trans ((le_add_of_nonneg_right (μ.nonneg fun i => le_of_max_le_right (k i).1.le)).trans step.ge))

namespace Over
variable (o : μ.Over F)

abbrev copy {j} (e : o.emb = j) : μ.Over F := { o with emb := j, const := e ▸ o.const, map_space := e ▸ o.map_space, map_D := e ▸ o.map_D }

theorem exists_vector [HasRationals K] (A : Acting S q Y Z) (ℓ : Line F W) (room : Room S U W Y) (three : 2 < n) (long : max n (2 * G.m) < L) (s : μ.Starts L E w t ℓ.ω)
    {y : I → Cyc N F} {X : I → ℕ → K.Sub Unit} (late : ∀ i, Late μ.var.toGround w 𝒰 (o.frame (y i).frame) (y i).cell (X i)) (valid : ∀ i m, ((y i).at' (X i m)).Valid R)
    (count : R.Countable) (off : Disjoint (U ∪ W) R) (int : Integrable e) {big : I → ℝ} (small : ∀ i, max 1 (max (big i) ‖(y i).frame.width‖) ≤ t) {c : I → ι → ℝ} {b : ι → I}
    (basis : ∀ k, c (b k) = Pi.single k 1) {z : Bool → (ℕ → Cell G) → ι → ℝ}
    (h : ∀ k i, ∀ᶠ β in nested G.thin, ∀ slim, (o.path (β := β) A ℓ room three (s.wide k) long slim).One 𝒰 e (big i) (y i) (X i) (c i ⬝ᵥ z k β)) :
    ∃ ξ, (∀ k, Tendsto (fun β => z true β k / ℓ.scale β L) (nested G.thin) (𝓝 (ξ k))) ∧ ∀ i f, o.Numbers 𝒰 A (y i) (X i) E f → ∫ g, e g * f g = c i ⬝ᵥ ξ := by
  have lim (i f) (has : o.Numbers 𝒰 A (y i) (X i) E f) := o.tendsto_one A ℓ room three long (late i) (valid i) count off s.wide (fun k => (small i).trans (s.far k))
    (by simpa only [Divisor.deg_std] using s.step) (by simpa only [Divisor.deg_std] using s.eq) s.big has int (h · i)
  choose f has using fun k => o.exists_numbers A room three (late (b k)) (valid _) off s.big
  have each (k) := lim _ _ (has k)
  simp only [basis, single_one_dotProduct] at each
  exact ⟨_, each, fun i f has => tendsto_nhds_unique (lim i f has) (by
    simpa only [dotProduct, Finset.sum_div, mul_div_assoc] using tendsto_finsetSum .univ fun k _ => (each k).const_mul (c i k))⟩

end Over
end SteinbergForms.Sections.Mapping
