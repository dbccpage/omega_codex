import Gln.Reciprocity.FontaineMazur.Fibres.Sections

noncomputable section

open Finset Real MetricLattice RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

open Bundle

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} {b θ Γ T x₀ : ℝ}
  {J : Jets V S b θ Γ T} {z : Marking K W} {centres : Finset ℝ} {τ : Tensor S W Q} {t s r x : ℝ} {p : ℕ}

theorem Jets.maps {M : Q.Sub} {y : RealFiltration W.Sub} {j : ℤ} {u v r' a e R : ℝ} {g κ : K}
    (ht : t ∈ levels θ) (hp : p.Prime) (hj : j ≠ 0) (hr : 0 ≤ r) (hr' : r' ≤ θ)
    (near : |u + j * log p - v| + r + θ ^ 2 ≤ r') (hs : 0 ≤ s) (hθ : 0 ≤ θ) (ha : 0 < a)
    (bounded : y.IsBounded R) (ge : const (-a) ≤ y) (he : 0 ≤ e) (depth : a * e ≤ b * exp (min u (u + j * log p)))
    (h : ∀ σ ∈ Set.Icc (0 : ℝ) 1, M ≤ τ.left (J.jet t σ v r' (g ^ j * κ)) ⊔ τ.right (y.step (-(a * σ)))) :
    Maps τ M (J.jet t s u r κ) ((a * (s + θ)) • e • V p g +ᵥ filtLat (e • V p g) y) := by
  have hδ : 0 ≤ e • V p g := smul_nonneg he (V.nonneg p g)
  rw [← filtLat_translate hδ bounded]
  refine maps_filtLat hδ (isBounded_translate bounded _) fun c hc => ?_
  have hca : 0 ≤ c / a := by positivity
  rw [step_translate, show -c - a * (s + θ) = -(a * (c / a + s + θ)) by field_simp; ring]
  rcases le_total 1 (c / a + s + θ) with big | small
  · rw [const_le_iff.1 ge _ (by nlinarith), Sub.red_top (smul_nonneg hc hδ)]
    exact maps_o τ
  refine maps_red (smul_nonneg hc hδ) (h _ ⟨by positivity, small⟩)
    (Sub.red_le_of_depth_le (J.red_le ht hp hj hr hr' near hs (by linarith) small g κ) ?_)
  rw [smul_smul]
  refine smul_le_smul_of_nonneg_right ?_ (V.nonneg p g)
  calc c * e = c / a * (a * e) := by field_simp
    _ ≤ _ := by linear_combination mul_le_mul_of_nonneg_left depth hca

omit [Group K] in
theorem sum_places_le (p : ℕ) : ∑ g, V p g ≤ P p := by
  by_cases h : p ∈ bad
  · simpa [V.eq_zero h] using P.nonneg p
  · exact (V.sum_eq h).le

variable (V b z) in
def dataDepth (x : ℝ) : Λ := ∑ v ∈ marked z x ×ˢ (univ : Finset K), (b * exp x / v.1) • V v.1 v.2

variable (V b z) in
def markLat (x : ℝ) (κ : K) : W.Lat := meet (marked z x ×ˢ (univ : Finset K)) fun v =>
  filtLat ((b * exp x / v.1) • V v.1 v.2) (z (x - log v.1) (v.2⁻¹ * κ))

namespace Setup

variable (H : Setup J z centres x₀)
include H

theorem apart (x : ℝ) (s : Finset (ℕ × K)) : Depth.Apart s fun v => (b * exp x / v.1) • V v.1 v.2 :=
  (V.apart s).smul fun v _ => by have := H.scale_pos; positivity

theorem dataDepth_nonneg (x : ℝ) : 0 ≤ dataDepth V b z x := (H.apart x _).sum_nonneg

theorem dataDepth_le (x : ℝ) : dataDepth V b z x ≤ ∑ p ∈ marked z x, (b * exp x / p) • P p := by
  have := H.scale_pos
  rw [dataDepth, sum_product]
  refine sum_le_sum fun p _ => ?_
  simp only [← smul_sum]
  exact smul_le_smul_of_nonneg_left (sum_places_le p) (by positivity)

theorem size_dataDepth (hx : x₀ ≤ x) : size (dataDepth V b z x) ≤ b * exp x * Γ := by
  have := H.scale_pos
  refine (size_mono (H.dataDepth_le x)).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (H.weight_le x hx) (by positivity)))
  rw [P.size_sum_smul fun p hp => (of_mem_marked hp).1, mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem size_smul_dataDepth (hx : x₀ ≤ x) : size (Γ⁻¹ • dataDepth V b z x) ≤ b * exp x := by
  rw [size_smul, inv_mul_le_iff₀ H.conductor_pos]
  linarith [H.size_dataDepth hx]

theorem le_markLat (x : ℝ) (κ : K) : -(Γ⁻¹ • dataDepth V b z x) +ᵥ W.o ≤ markLat V b z x κ := by
  have hΓ := inv_nonneg.2 H.conductor_pos.le
  rw [dataDepth, smul_sum]
  exact vadd_le_meet (fun v hv => smul_nonneg hΓ ((H.apart x _).nonneg v hv)) fun v hv =>
    (boundedBy_filtLat ((H.apart x _).nonneg v hv) (H.isBounded _ _) hΓ).ge

theorem size_overlap (x : ℝ) (hp : p.Prime) {δ : ℝ} (hδ : 0 ≤ δ) :
    size (Γ⁻¹ • dataDepth V b z x ⊓ δ • P p) ≤ b * log p := by
  have hb := H.scale_pos
  have le : Γ⁻¹ • dataDepth V b z x ≤ ∑ q ∈ insert p (marked z x), b • P q := by
    refine (smul_le_smul_of_nonneg_left (H.dataDepth_le x) (inv_nonneg.2 H.conductor_pos.le)).trans
      (le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_insert _ _) fun q _ _ => smul_nonneg hb.le (P.nonneg q)))
    rw [smul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨c, hc, near, -⟩ := H.exists_centre _ (of_mem_marked hq).2
    have : exp (x - log q) ≤ 2 := (le_log_iff_exp_le two_pos).1 (by
      linarith [(abs_le.1 near).2, H.centre_nonpos c hc, H.tiny, log_two_gt_d9])
    rw [exp_sub, exp_log (by exact_mod_cast (of_mem_marked hq).1.pos)] at this
    rw [smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ (P.nonneg q)
    rw [inv_mul_le_iff₀ H.conductor_pos, mul_div_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (this.trans H.two_le) hb.le
  have eq : δ • P p = ∑ q ∈ insert p (marked z x), (if q = p then δ else 0) • P q := by simp
  refine (size_mono (inf_le_inf le eq.le)).trans ?_
  rw [(P.apart _).sum_inf_sum, sum_eq_single_of_mem p (mem_insert_self _ _) fun q _ ne => by simp [ne, hb.le],
    size_smul, P.size_eq hp]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (log_natCast_nonneg p)

theorem maps_place {M : Q.Sub} (h : Vanishes J z centres τ t M) (ht : t ∈ levels θ) (hs : 0 ≤ s)
    (hr : r ∈ Set.Icc 0 (2 * θ ^ 2)) (prime : p.Prime) (g κ : K) :
    Maps τ M (J.jet t s x r κ) ((s + θ) • (b * exp x / p) • V p g +ᵥ
      filtLat ((b * exp x / p) • V p g) (z (x - log p) (g⁻¹ * κ))) := by
  have hb := H.scale_pos
  by_cases ne : z (x - log p) = 0
  · have hδ : 0 ≤ (b * exp x / p) • V p g := smul_nonneg (by positivity) (V.nonneg p g)
    rw [ne, Pi.zero_apply, filtLat_zero hδ]
    exact (maps_o τ).mono (Lat.le_vadd (smul_nonneg (add_nonneg hs H.pos.le) hδ) _)
  obtain ⟨c, hc, near, eq⟩ := H.exists_centre _ ne
  have e : x + ((-1 : ℤ) : ℝ) * log p = x - log p := by push_cast; ring
  rw [eq, ← one_mul (s + θ)]
  refine J.maps (j := -1) (v := c) ht prime (by norm_num) hr.1 H.radius_mem.2 (by rw [e]; linarith [hr.2]) hs
    H.pos.le one_pos (H.isBounded _ _) ((const_mono (by linarith [H.inv_le])).trans (H.const_le _ _))
    (by positivity) ?_ (by simpa using h c hc (g⁻¹ * κ))
  rw [e, min_eq_right (by linarith [log_natCast_nonneg p]), exp_sub, exp_log (by exact_mod_cast prime.pos),
    one_mul, mul_div_assoc]

theorem maps_markLat {M : Q.Sub} (h : Vanishes J z centres τ t M) (ht : t ∈ levels θ) (hs : 0 ≤ s)
    (hr : r ∈ Set.Icc 0 (2 * θ ^ 2)) (x : ℝ) (κ : K) :
    Maps τ M (J.jet t s x r κ) ((s + θ) • dataDepth V b z x +ᵥ markLat V b z x κ) :=
  maps_sum_meet (add_nonneg hs H.pos.le) (H.apart x _).nonneg fun v hv =>
    H.maps_place h ht hs hr (of_mem_marked (mem_product.1 hv).1).1 v.2 κ

theorem far_le : (T + 1) / θ ^ 7 + T ≤ θ * exp x₀ := by
  have pos := H.pos; have hT := H.nonneg
  calc _ = θ * (((θ + θ ^ 8) * T + θ) / θ ^ 9) := by field_simp; ring
    _ ≤ θ * ((1 * T + 1) / θ ^ 9) := by gcongr θ * ((?_ * T + ?_) / _) <;> grw [H.tiny] <;> norm_num
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left H.far pos.le

theorem one_le_far : 1 ≤ θ * exp x₀ := by
  have : 1 ≤ (T + 1) / θ ^ 7 := (one_le_div (pow_pos H.pos 7)).2
    ((pow_le_one₀ H.pos.le (by linarith [H.tiny])).trans (by linarith [H.nonneg]))
  linarith [H.far_le, H.nonneg]

theorem mul_exp_pos₂ (x : ℝ) : 0 < b * exp x := mul_pos H.scale_pos (exp_pos x)

variable [W.IsNeutral]

theorem eta_eq_smul_harderNarasimhan_markLat (x : ℝ) (κ : K) : eta V b z x κ = (b * exp x)⁻¹.toNNReal • (markLat V b z x κ).hn := by
  rw [eta, barycentre_eq_harderNarasimhan_meet (H.apart x _) (inv_nonneg.2 H.conductor_pos.le) (fun _ _ => H.isBounded _ _)
    fun _ _ => H.le_zero _ _, markLat]

theorem val_markLat (x : ℝ) (κ : K) : val (markLat V b z x κ) = b * exp x * (eta V b z x κ).mean := by
  rw [H.eta_eq_smul_harderNarasimhan_markLat, mean_inv_smul (H.mul_exp_pos₂ x), Lat.mean_harderNarasimhan]

theorem eta_le_zero (x : ℝ) (κ : K) : eta V b z x κ ≤ const 0 := by
  rw [H.eta_eq_smul_harderNarasimhan_markLat, const_zero]
  exact (smul_le_smul_of_le _ ((Lat.harderNarasimhan_mono meet_le_o).trans Lat.harderNarasimhan_o_eq_zero.le)).trans (RealFiltration.smul_zero _).le

theorem const_le_eta (hx : x₀ ≤ x) (κ : K) : const (-1) ≤ eta V b z x κ := const_le_iff.2 fun a ha => by
  rw [H.eta_eq_smul_harderNarasimhan_markLat, step_inv_smul (H.mul_exp_pos₂ x)]
  exact const_le_iff.1 (Lat.const_le_harderNarasimhan (H.le_markLat x κ)) _ (by
    rw [size_neg]; nlinarith [H.size_smul_dataDepth hx, H.mul_exp_pos₂ x])

theorem isBounded_eta (hx : x₀ ≤ x) (κ : K) : (eta V b z x κ).IsBounded 1 :=
  isBounded_of_le zero_le_one (H.const_le_eta hx κ) (H.eta_le_zero x κ)

end Setup

namespace Sections

variable [W.IsNeutral] {U : Q.Sub} {M : ℝ → Q.Sub} (H : Sections x₀ J z centres τ U M)
include H

theorem le_jet_sup_step_harderNarasimhan (ht : t ∈ levels θ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc 0 (2 * θ ^ 2)) {κ : K}
    {Y : W.Lat} (h : Maps τ (M t) (J.jet t s x r κ) Y) : M t ≤ τ.left (J.jet t s x r κ) ⊔
      τ.right (Y.hn.step (b * exp x * (t - 1 - Γ * (s + θ)) - b * (θ * exp x₀))) :=
  le_sup_step (h.le_left_sup_right_step_harderNarasimhan ((H.le t ht).trans inf_le_left) (H.slopes t ht)
    (J.slopes_jet ht hs ⟨hr.1, by linarith [hr.2, H.sq_le, H.pos]⟩ x κ))
    (by linear_combination mul_le_mul_of_nonneg_left H.far_le H.scale_pos.le)

theorem steep (x : ℝ) (κ : K) : Steep τ (levels θ) M (J.jet · θ x (θ ^ 2) κ) (b * exp x)
    (2 * (Γ * θ) * (b * exp x) + θ * (b * exp x₀)) := by
  have := H.pos; have := H.scale_pos; have := H.conductor_pos
  exact ⟨H.dim_eq, H.mul_exp_pos₂ x, by positivity, fun t => H.le_one, fun t ht Y h => le_sup_step
    (H.le_jet_sup_step_harderNarasimhan ht ⟨H.pos.le, by linarith [H.tiny]⟩ ⟨by positivity, by linarith [sq_nonneg θ]⟩ h) (by linarith)⟩

theorem le_step_eta (ht : t ∈ levels θ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc 0 (2 * θ ^ 2))
    (hx : x₀ ≤ x) (κ : K) :
    M t ≤ τ.left (J.jet t s x r κ) ⊔ τ.right ((eta V b z x κ).step (t - 1 - 2 * Γ * s - 3 * (Γ * θ))) := by
  have := H.le_jet_sup_step_harderNarasimhan ht hs hr (H.maps_markLat ((H.vanishes t ht).mono (H.le t ht)) ht hs.1 hr x κ)
  rw [Lat.harderNarasimhan_vadd, step_translate, size_smul] at this
  rw [H.eta_eq_smul_harderNarasimhan_markLat, step_inv_smul (H.mul_exp_pos₂ x)]
  refine le_sup_step this ?_
  have h₁ := mul_le_mul_of_nonneg_left (H.size_dataDepth hx) (add_nonneg hs.1 H.pos.le)
  have h₂ : b * (θ * exp x₀) ≤ b * (Γ * θ * exp x) := by
    have := H.pos; have := H.scale_pos; have := H.conductor_pos
    gcongr b * (?_ * exp ?_); linarith [H.two_mul_le]
  linarith

theorem holds_eta (hx : x₀ ≤ x) (κ : K) :
    Holds τ (levels θ) M (J.jet · θ x (θ ^ 2) κ) ((eta V b z x κ).translate (5 * (Γ * θ))) :=
  ⟨(H.const_le_eta hx κ).trans (le_translate_of_nonneg _ (by linarith [H.two_mul_le, H.pos])), fun t ht =>
    le_sup_step (y := eta V b z x κ) (H.le_step_eta ht ⟨H.pos.le, by linarith [H.tiny]⟩
      ⟨by positivity, by linarith [sq_nonneg θ]⟩ hx κ) (by linarith)⟩

theorem maps_eta (ht : t ∈ levels θ) (hp : p.Prime) {j : ℕ} (hj : 1 ≤ j) (hx : x₀ ≤ x + j * log p) {δ : ℝ}
    (hδ : 0 ≤ δ) (depth : 2 * Γ * δ ≤ b * exp x) (g κ : K) :
    Maps τ (M t) (J.jet t θ x (θ ^ 2) κ) ((1 - t + 7 * (Γ * θ)) • δ • V p g +ᵥ
      filtLat (δ • V p g) (eta V b z (x + j * log p) (g ^ j * κ))) := by
  have bounded := H.isBounded_eta hx (g ^ j * κ)
  have := J.maps (τ := τ) (M := M t) (j := j) (u := x) (v := x + j * log p) (r := θ ^ 2) (r' := 2 * θ ^ 2)
    (a := 2 * Γ) (g := g) (κ := κ) ht hp (by omega) (by positivity) (by linarith [H.sq_le, H.pos])
    (by simp; linarith) H.pos.le H.pos.le (by linarith [H.two_le]) (isBounded_translate bounded (1 - t + 3 * (Γ * θ)))
    (((const_mono (by linarith [H.two_le])).trans (H.const_le_eta hx _)).trans
      (le_translate_of_nonneg _ (by linarith [H.two_mul_le, H.pos, H.le_one ht]))) hδ
    (by rwa [min_eq_left (le_add_of_nonneg_right (by positivity))]) fun σ hσ => by
      rw [zpow_natCast, step_translate]
      exact le_sup_step (H.le_step_eta ht hσ ⟨by positivity, le_rfl⟩ hx _) (by linarith)
  rw [filtLat_translate (smul_nonneg hδ (V.nonneg p g)) bounded, vadd_vadd, ← add_smul] at this
  convert this using 3
  ring

end Sections

end FontaineMazurTheory.Fibres
