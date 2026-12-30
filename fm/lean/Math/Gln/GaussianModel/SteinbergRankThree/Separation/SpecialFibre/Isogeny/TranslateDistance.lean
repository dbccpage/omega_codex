import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Gaps

noncomputable section
namespace SteinbergRankThree.Separation.Coords.Windows
open GaussianFoundations Lin.Sub Filter Topology

theorem exists_dist_eq (L : Lin) [Ranked L] : ∃ Y, ∀ B : Bool → L.Sub Unit, dist (B true) (B false) = 2 * exc (pi B) Y - exc (pi B) ⊥ := by
  let f : Mat (Bool × Unit) Unit := .of fun x k => x (true, k) + x (false, k)
  refine ⟨ker f, fun B => ?_⟩
  have e : (pi B).map f = B true ⊔ B false := by
    ext x; simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map, Lin.Sub.mem_pi, f, Mat.of_app]
    exact ⟨fun ⟨_, m, e⟩ => ⟨_, m _, _, m _, e⟩, fun ⟨a, m, b, n, e⟩ => ⟨fun i => cond i.1 a b i.2, Bool.forall_bool.2 ⟨n, m⟩, e⟩⟩
  have a := rk_exact f (pi B)
  have b := rk_pi B
  rw [e] at a; rw [Fintype.sum_bool] at b
  rw [dist_eq_two_mul_excess, excess_bot₂, exc, exc]; linarith [rk_sup_add_inf (pi B) (ker f)]

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {P : Val K} {good : Val K → CMPoint → Prop} {y : CMPoint} {v w : Addr}

theorem exists_mean_dist (L : Lin) [Ranked L] : ∃ Y, ∀ B : Addr → Bool → L.Sub Unit, (∀ j, Continuous (B · j)) → ∀ R,
    mean R (fun t => dist (B t true) (B t false)) = 2 * mean R (fun t => exc (pi (B t)) Y) - mean R fun t => exc (pi (B t)) ⊥ :=
  (exists_dist_eq L).imp fun Y e B c R => by
    have : Continuous fun t => pi (B t) := by have := continuous_pi c; fun_prop
    simp only [e]; rw [mean_sub, mean_const_mul]

variable (𝒲 : 𝒞.Windows good)
include 𝒲

theorem exists_tendsto_gap (g : good P y) (a) (h : Gt) (v) : ∃ r, ∀ u,
    Tendsto (fun R => mean R fun t => 𝒞.gap P a y (h⁻¹ • y) (u + t) ((u + t) * h.1.1 + v)) atTop (𝓝 r) := by
  obtain ⟨Y, e⟩ := exists_mean_dist P.L.Res
  let l (j) : 𝒞.Letter Unit := ⟨(), a, cond j 1 h, 0, cond j 0 v⟩
  choose r t using 𝒲.tendsto l g
  refine ⟨2 * r Y - r ⊥, fun u => (((t Y u).const_mul 2).sub (t ⊥ u)).congr fun R => ?_⟩
  rw [← e _ fun j => by fun_prop]; simp [l, Letter.val, gap]

theorem tendsto_drift (g : good P y) (a u u') : Tendsto (fun R => 𝒞.meanGap P R a y y u u') atTop (𝓝 (𝒞.drift P a y (u' - u))) := by
  obtain ⟨r, h⟩ := 𝒲.exists_tendsto_gap g a 1 (u' - u)
  replace h (w) : Tendsto (fun R => 𝒞.meanGap P R a y y w (w + (u' - u))) atTop (𝓝 r) := by simpa [meanGap, add_right_comm w] using h w
  have e : 𝒞.drift P a y (u' - u) = r := by simpa [drift] using (h 0).limUnder_eq
  simpa [e] using h u

theorem eventually_drift (a) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ R in atTop, ∀ P y, good P y → ∀ u u', |𝒞.meanGap P R a y y u u' - 𝒞.drift P a y (u' - u)| ≤ ε := by
  obtain ⟨R₀, h⟩ := 𝒲.uniform (fun _ : Bool => a) (ε := ε / 6) (by positivity)
  refine (eventually_ge_atTop R₀).mono fun R l P y g u u' => ?_
  obtain ⟨Y, e⟩ := exists_mean_dist P.L.Res
  choose r h using h P y g (cond · 0 (u' - u))
  have k (R) (l : R₀ ≤ R) : |𝒞.meanGap P R a y y u u' - (2 * r Y - r ⊥)| ≤ ε / 2 := by
    have e : 𝒞.meanGap P R a y y u u' = _ := .trans (by simp [meanGap, gap, add_right_comm u _ (u' - u)])
      (e (fun t j => P.red (𝒞.val a y 0 (u + t + cond j 0 (u' - u)))) (fun _ => by fun_prop) R)
    have a := abs_le.1 (h Y R l u)
    have b := abs_le.1 (h ⊥ R l u)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine le_of_tendsto ((𝒲.tendsto_drift g a u u').const_sub _).abs ((eventually_ge_atTop R₀).mono fun S m => ?_)
  have a := abs_le.1 (k R l)
  have b := abs_le.1 (k S m)
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable (g : good P y)
include g

theorem drift_nonneg (a v) : 0 ≤ 𝒞.drift P a y v := by simpa using ge_of_tendsto' (𝒲.tendsto_drift g a 0 v) fun _ => meanGap_nonneg ..

theorem drift_neg (a v) : 𝒞.drift P a y (-v) = 𝒞.drift P a y v := by
  simpa using tendsto_nhds_unique (𝒲.tendsto_drift g a v 0) ((𝒲.tendsto_drift g a 0 v).congr fun _ => meanGap_comm ..)

theorem drift_add_le (a v w) : 𝒞.drift P a y (v + w) ≤ 𝒞.drift P a y v + 𝒞.drift P a y w := by
  have t := 𝒲.tendsto_drift g a
  simpa using le_of_tendsto_of_tendsto' (t 0 (v + w)) ((t 0 v).add (t v (v + w))) fun _ => meanGap_triangle ..

theorem drift_period {a} (h : v ∈ 𝒞.periods a) : 𝒞.drift P a y v = 0 := by
  have t := 𝒲.tendsto_drift g a (0 + 0) (0 + v)
  simp only [𝒞.meanGap_add_period P _ y y 0 0 (𝒞.zero_mem_periods a) h] at t
  simpa [eq_comm] using t

theorem continuous_drift (a) : Continuous (𝒞.drift P a y) := continuous_iff_continuousAt.2 fun v => Metric.tendsto_nhds.2 fun ε p => by
  filter_upwards [(tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually (𝒞.eventually_meanGap a (half_pos p))] with w h
  have h : 𝒞.drift P a y (v - w) ≤ ε / 2 := le_of_tendsto' (𝒲.tendsto_drift g a w v) fun R => by simpa using h P R y v
  have b := 𝒲.drift_add_le g a w (v - w)
  have c := 𝒲.drift_add_le g a v (w - v)
  have d := 𝒲.drift_neg g a (v - w)
  simp only [add_sub_cancel, neg_sub] at b c d
  exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩

theorem zero_mem_collapsed : 0 ∈ 𝒞.collapsed P y := ⟨zero_mem _, fun a _ _ => 𝒲.drift_period g (by simpa using 𝒞.zero_mem_periods a)⟩

theorem add_mem_collapsed (h : v ∈ 𝒞.collapsed P y) (k : w ∈ 𝒞.collapsed P y) : v + w ∈ 𝒞.collapsed P y :=
  ⟨add_mem h.1 k.1, fun a f e => (𝒲.drift_nonneg g ..).antisymm' (by simpa [add_mul, h.2 a f e, k.2 a f e] using 𝒲.drift_add_le g a (v * f.1.1) (w * f.1.1))⟩

theorem isClosed_collapsed : IsClosed (𝒞.collapsed P y) := by
  simp only [collapsed, ← realPart₂_eq_zero, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_eq continuous_realPart₂₂ continuous_const).inter <| isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((𝒲.continuous_drift g a).comp (by fun_prop)) continuous_const

theorem exists_drift_mul (a) (d : Dˣ) : ∃ b, ∀ v, 𝒞.drift P b y v = 𝒞.drift P a y (addr d * v) := by
  refine (𝒞.affine a d 0).imp fun b e v => eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨r, h⟩ := (𝒲.eventually_drift a (half_pos p)).exists
  refine le_of_tendsto ((sub_zero v ▸ 𝒲.tendsto_drift g b 0 v : Tendsto (fun R => 𝒞.meanGap P R b y y 0 v) _ (𝓝 (𝒞.drift P b y v))).dist tendsto_const_nhds) ?_
  filter_upwards [eventually_mean_units (unitAddr d) 1 1 r (half_pos p)] with R k
  simpa [meanGap, gap, e, mul_add, Real.dist_eq] using k (fun t => 𝒞.gap P a y y t (addr d * v + t)) (by fun_prop) (fun _ => abs_gap_le ..)
    (𝒞.drift P a y (addr d * v)) (ε / 2) fun w => by simpa [meanGap, add_assoc] using h P y g (re w) (addr d * v + re w)

theorem mul_mem_collapsed (u) (h : v ∈ 𝒞.collapsed P y) : u * v ∈ 𝒞.collapsed P y := by
  refine denseRange_addr.induction_on u ((𝒲.isClosed_collapsed g).preimage (continuous_mul_const v)) fun d => ?_
  obtain rfl | n := eq_or_ne d 0
  · simpa using 𝒲.zero_mem_collapsed g
  refine ⟨mul_mem_finite _ h.1, fun a f e => ?_⟩
  obtain ⟨b, k⟩ := 𝒲.exists_drift_mul g a (.mk0 d n)
  rw [mul_assoc, ← h.2 b f e, k, Units.val_mk0]

end SteinbergRankThree.Separation.Coords.Windows
