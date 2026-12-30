import Gln.GaussianModel.Foundations.Zeros.Binomial.LayerSlope
import Gln.GaussianModel.Foundations.Zeros.Binomial.Grading
import Gln.GaussianModel.Foundations.Graphs.Boxes.LimitFormula

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Real
open Rules (Square Factor Fits)
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {S : Spectrum Z} {κ : Measure Z} {P : Z → ℝ} {a b c k s t x y ε : ℝ}

local notation "μ" => Rules.mass
local notation "ν" => Rules.comass

namespace Binom

def strip (Z : Flow) (t x : ℝ) : Z → ℝ := {z | -x ≤ Z.pos z ∧ Z.pos z ≤ x}.indicator fun _ => t

theorem profile_strip (p : 0 ≤ t) (x) : IsProfile (strip Z t x) := .const (Z.isCompact_setOf_pos_mem_Icc ..).measurableSet (Z.isCompact_setOf_pos_mem_Icc ..).isBounded p

theorem band_strip_symm (p : 0 ≤ t) (x) : Band (strip Z t x) t (-x) x :=
  ⟨(profile_strip p x).1, indicator_le_self' fun _ _ => p, mem_of_indicator_ne_zero⟩

theorem mass_strip (t) (p : 0 ≤ x) : μ (strip Z t x) = 2 * x * t := by
  rw [Rules.mass, strip, integral_indicator_const _ (Z.isCompact_setOf_pos_mem_Icc ..).measurableSet, Measure.real, Z.volume_pos_mem_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring

theorem le_integral_box (p : IsProfile P) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ σ, |Z.pos σ| ≤ x + y → k ≤ Z.exp σ * C.box (P σ) a ((Z.exp σ)⁻¹ * b)) :
    4 * x * y * k ≤ ∫ σ, Z.exp σ * ∫ ϑ, C.box (P σ) (strip Z a x (σ * ϑ)) ((Z.exp σ)⁻¹ * strip Z b y ϑ) := by
  have i := C.isEven.integrable p (profile_strip hb y) (profile_strip ha x)
  have := integral_mono ((Boxes.integrable_sides (profile_strip zero_le_one y).2 (profile_strip zero_le_one x).2).mul_const k) i fun ⟨σ, ϑ⟩ => by
    by_cases z : strip Z 1 y ϑ * strip Z 1 x (σ * ϑ) = 0
    · simp only [z, zero_mul]
      exact mul_nonneg (Z.exp_pos _).le (C.isEven.nonneg (p.1 _) (mul_nonneg (inv_pos.2 (Z.exp_pos _)).le ((profile_strip hb y).1 _)) ((profile_strip ha x).1 _))
    have u := mem_of_indicator_ne_zero (left_ne_zero_of_mul z); have v := mem_of_indicator_ne_zero (right_ne_zero_of_mul z)
    simp only [Boxes.integrand, strip, indicator_of_mem u, indicator_of_mem v, one_mul]
    rw [C.isEven.symm]; exact h σ (abs_le.2 (by constructor <;> linarith [u.1, u.2, v.1, v.2, Z.pos_mul σ ϑ]))
  rw [integral_mul_const, Boxes.integral_sides, ← Rules.mass, ← Rules.mass, mass_strip _ hx, mass_strip _ hy, Measure.volume_eq_prod, integral_prod _ i] at this
  simp only [Boxes.integrand, integral_const_mul, C.isEven.symm _ (_ * _)] at this
  linarith

theorem Tower.no_room [C.Wide] {F₁ F₂ : Factor C} {A B : Z → ℝ} {M l u v e w : ℝ} {a b p q T : ℕ} (t : Tower F₁ F₂ A B M)
    (l₁ : Layers F₁.sites (fun i => F₁.K (A ⊓ fun _ => i / q)) (q * T) (l / q) (u / q / w) e)
    (l₂ : Layers F₁.sitesᶜ (fun i => F₂.K (P ⊓ fun _ => i / q)) (q * T) (l / q) (v / q / w) e) (w₁ : F₁.width = w) (w₂ : F₂.width = w)
    (fin : ∀ s ≥ 0, C.Fin (A ⊓ fun _ => s)) (ha : ∀ σ, A σ ≤ a) (hp : ∀ σ, P σ ≤ p) (ends : F₂.K P ≤ tower F₁ F₂ A B) (m : μ B ≤ b * v)
    (eT : T = a + b + 1 + p) (hq : 0 < q) (hl : 0 ≤ l) :
    l * ((a + b - 1 / q) * μ A * μ B + w ^ 2 * exc (F₂.K (P ⊓ fun _ => a + b + 1)) (tower F₁ F₂ A B) - u * v * a * b * (a + b) / 2) ≤
      towerDeg C A B w w + T * (T + 1 / q) * e * u * v := by
  have top (n : ℕ) : (q * n : ℕ) / (q : ℝ) = n := by push_cast; field_simp
  have w₀ := w₁ ▸ F₁.width_pos
  have k := l₁.no_room l₂ (m := q * a) (n := q * b) (q := q) (p := q * p) (by positivity) t.isBundle_tower
    (by rw [top, inf_of_le_left ha]; exact le_sup_left) (by rwa [top, inf_of_le_left hp]) (fun i => ?_) (by rw [eT]; ring)
  · grw [show q * a + q * b + q = q * (a + b + 1) by ring, top, t.corank_tower_eq, t.ht_le, w₁, w₂] at k
    push_cast at k
    generalize exc (F₂.K _) (tower F₁ F₂ A B) = x at k ⊢
    refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left k (sq_nonneg w)).trans_eq ?_) <;> field_simp
  · have f (i : ℕ) := (fin (i / q) (by positivity)).profile
    have c (i) := t.right.corank_tower_eq_mul t.apart t.wide₁ t.wide₂ (f i) ((Rules.mass_mono (f i) t.fin.profile inf_le_left).trans (by simpa using t.left.comass))
    have d : 1 - rk (F₂.K B) ≤ (q * b : ℕ) * (v / q / w) := by
      grw [rk_K_eq_one_sub_mass_div_width F₂ t.right.fin.profile (by linarith [t.right.mass, t.wide₂]), sub_sub_cancel, w₂, m]; exact le_of_eq (by push_cast; field_simp)
    refine (excess_mono₃ le_rfl (sup_le_sup_left le_sup_right _)).trans ?_
    rw [exc, ← sup_assoc, sup_of_le_left (l₁.isSubbundlePair_succ i).3]
    unfold tower at c
    linear_combination c (i + 1) - c i + mul_le_mul (l₁.rk_le i) d (sub_nonneg.2 (rk_le_one _)) ((l₁.nonneg i).trans (l₁.rk_le i))

variable [C.Wide] [C.Subadditive] [C.Cancels] [C.Composes] [C.Flat] [C.Spreads] [Riemann] (g : S.Gives C.energy) (cr : C.energy.Crosses κ) (full : Full κ)
include g cr full

theorem layers_narrowProfile (χ : ContDiffBump (0 : ℝ)) (h : χ.rOut ≤ 1 / 4) (p : 0 ≤ s) (T : ℕ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ w in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ (F : Factor C) {U}, F.width = w → F.sites ⊆ U →
      Layers U (fun i => F.K (scaledBumpProfile Z χ s r ⊓ fun _ => i / q)) (q * T) (log r⁻¹ / q) (2 * χ.rOut * r / q / w) (ε * log r⁻¹) := by
  filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    (layer_slope g cr full T.cast_nonneg (ε := ε / 10) (by positivity)), eventually_gt_atTop 0] with q k pos
  filter_upwards [(eventually_all_finset (.Ioc 0 (q * T))).2 fun i m => k (i / q) ⟨by have := (Finset.mem_Ioc.1 m).1; positivity,
    (div_le_iff₀' (by positivity)).2 (mod_cast (Finset.mem_Ioc.1 m).2)⟩] with w k
  filter_upwards [(eventually_all_finset _).2 k, Ioc_mem_nhdsGT one_pos, tendsto_log_inv.eventually_ge_atTop 0]
  rintro r k ⟨r₀, r₁⟩ _ F U rfl sub
  have fin (t) (n : t ≥ 0) : C.Fin (scaledBumpProfile Z χ s r ⊓ fun _ => t) := (tame_narrowProfile_inf_const χ g (by linarith) p r₀ r₁ n).1
  have f (i : ℕ) := fin (i / q) (by positivity)
  have band : Band (scaledBumpProfile Z χ s r) s (-χ.rOut * r) (χ.rOut * r) := by simpa only [zero_sub, zero_add] using band_narrowProfile χ p r₀
  have zero : F.K (scaledBumpProfile Z χ s r ⊓ fun _ => (0 : ℕ) / q) = ⊤ := by rw [Nat.cast_zero, zero_div, inf_of_le_right band.1]; exact F.K_zero
  have mono : Monotone fun i : ℕ => scaledBumpProfile Z χ s r ⊓ fun _ => (i / q : ℝ) := fun _ _ _ => inf_le_inf_left _ fun _ => by gcongr
  have w := F.width_pos; have := χ.rOut_pos
  refine ⟨zero, fun i => F.bundle_kernel_of_finite (f i), fun i j l => F.K_anti (f i).profile (f j).profile (mono l), fun _ => F.on_K' sub, fun i => ?_, fun i l => ?_⟩
  · grw [sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..), le_div_iff₀' w, F.width_mul_excess_kernel_le (f i).profile (f _).profile, sup_of_le_right (mono i.le_succ),
      ← Rules.mass_sub (f _).profile (f i).profile,
      Rules.mass_mono ((f _).profile.sub (f i).profile (mono i.le_succ)) (profile_strip (t := 1 / q) (by positivity) (χ.rOut * r)), mass_strip _ (by positivity)]
    · exact le_of_eq (by ring)
    refine fun σ => le_indicator_apply (fun _ => ?_) fun n => ?_
    · have : (0 : ℝ) ≤ 1 / q := by positivity
      simp only [Pi.sub_apply, Pi.inf_apply, Nat.cast_succ, add_div]; grind
    · simp only [Pi.sub_apply, Pi.inf_apply, not_not.1 (mt band.mem (by rwa [neg_mul]))]
      rw [min_eq_left (by positivity), min_eq_left (by positivity), sub_self]
  rcases i.eq_zero_or_pos with rfl | n
  · rw [zero, (slopesGe_top _).h1_eq (isSubbundlePair_top (F.bundle_kernel_of_finite (f _))) (by simp)]; positivity
  · convert (le_div_iff₀' w).2 (k i (Finset.mem_Ioc.2 ⟨n, l.le⟩) F le_rfl _ ⟨χ.rOut_pos, h⟩ _ _ band fin) using 1
    · simp only [Nat.cast_succ, Function.comp_apply]; ring_nf
    · simp only [Function.comp_apply]; ring

theorem thick_layers {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ w in atTop, ∀ᶠ r in 𝓝[>] 0, ∃ A B P,
    Gentle C (Z.adj A) (w / 2) ∧ Gentle C B (w / 2) ∧ C.energy.Tame P ∧ Band P (a + b + 1) (-r) r ∧
    (∀ σ, |Z.pos σ| ≤ δ * r / 8 → A σ = a) ∧ (∀ σ, |Z.pos σ| ≤ r / 8 → B σ = b) ∧ ∀ F₁ F₂ : Factor C, F₁.width = w → F₂.width = w →
      Tower F₁ F₂ A B (w / 2) → exc (F₂.K P) (tower F₁ F₂ A B) ≤ ε * δ * r ^ 2 / w ^ 2 := by
  obtain ⟨p, hp, z⟩ := box_thick C b (2 * a)
  obtain ⟨T, eT⟩ : ∃ T, T = a + b + 1 + p := ⟨_, rfl⟩
  filter_upwards [Ioc_mem_nhdsGT (a := 1 / 10) (b := 0) (by simp), eventually_small (g := fun _ => ε)
    (f := fun δ => a * b * (a + b) / 8 * (1 + (1 + δ) ^ 2) + T * (T + δ) * δ / 4 - (a + b - δ) * a * b * (1 - δ) * (1 - 3 * δ) / 4) (by linarith)]
    with δ ⟨δ₀, δ₁⟩ small
  obtain ⟨α, α₀, α₁⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = (1 - δ) * δ / 4 ∧ χ.rOut = δ / 4 := ⟨⟨_, _, by nlinarith, by nlinarith⟩, rfl, rfl⟩
  obtain ⟨β, β₀, β₁⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = (1 - 3 * δ) / 4 ∧ χ.rOut = (1 - 2 * δ) / 4 := ⟨⟨_, _, by linarith, by linarith⟩, rfl, rfl⟩
  obtain ⟨γ, γ₀, γ₁⟩ : ∃ χ : ContDiffBump (0 : ℝ), χ.rIn = (1 - δ) / 4 ∧ χ.rOut = 1 / 4 := ⟨⟨_, _, by linarith, by linarith⟩, rfl, rfl⟩
  obtain ⟨q, hq, fine, l₁, l₂⟩ := ((eventually_gt_atTop 0).and (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const δ₀).and
    ((layers_narrowProfile g cr full α (by linarith) a.cast_nonneg T δ₀).and (layers_narrowProfile g cr full γ γ₁.le p.cast_nonneg T δ₀)))).exists
  have a₁ : (1 : ℝ) ≤ a := mod_cast ha
  have a₀ : (0 : ℝ) < a := mod_cast ha
  have b₀ : (0 : ℝ) < b := mod_cast hb
  filter_upwards [l₁, l₂, eventually_gt_atTop 0, (tendsto_id.atTop_div_const two_pos).eventually
    ((gentle_scaledBumpProfile g α (by linarith) a₀).and (gentle_scaledBumpProfile g β (by linarith) b₀))] with w l₁ l₂ w₀ ⟨gA, gB⟩
  filter_upwards [l₁, l₂, gA, gB, Ioc_mem_nhdsGT one_pos, tendsto_log_inv.eventually_gt_atTop 0,
    eventually_comass_narrowProfile_le α g (c := a * ((1 + δ) * δ / 2)) (by linarith) a₀.le (by gcongr; linarith [mul_pos δ₀ δ₀]),
    eventually_height_narrowProfile_le α g (c := a ^ 2 * ((1 + δ) ^ 2 * δ / 4)) (by linarith) a₀ (by gcongr; linarith [pow_pos δ₀ 2, pow_pos δ₀ 3]) w₀.le,
    eventually_height_narrowProfile_le β g (c := b ^ 2 * ((1 + δ) / 4)) (by linarith) b₀ (by gcongr; linarith) w₀.le]
    with r l₁ l₂ gA gB ⟨r₀, r₁⟩ L₀ (nA : ν _ ≤ _) (hA : w * ν _ + C.E _ ≤ _) (hB : w * ν _ + C.E _ ≤ _)
  have tP := tame_narrowProfile_inf_const γ g (s := a + b + 1) (by linarith) p.cast_nonneg r₀ r₁ (by positivity)
  have bA := band_narrowProfile (Z := Z) α a₀.le r₀; have bP := band_narrowProfile (Z := Z) γ p.cast_nonneg r₀
  have δr₀ := mul_pos δ₀ r₀; have δr₁ := mul_le_mul_of_nonneg_right δ₁ r₀.le; have := mul_le_mul_of_nonneg_left δr₁ δ₀.le
  refine ⟨_, _, _, gA.2, gB.1, tP, (bP.of_le tP.nonneg inf_le_left fun _ => min_le_right ..).mono (by rw [γ₁]; linarith) (by rw [γ₁]; linarith),
    fun σ h => by apply narrowProfile_eq_of_mem_inner α r₀ <;> rw [α₀] <;> linarith [abs_le.1 h], fun σ h => by apply narrowProfile_eq_of_mem_inner β r₀ <;> rw [β₀] <;> linarith [abs_le.1 h],
    fun F₁ F₂ w₁ w₂ t => ?_⟩
  replace l₁ := l₁ F₁ w₁ le_rfl; replace l₂ := l₂ F₂ w₂ t.apart.subset_compl_left
  have mA : _ ≤ μ _ := (mass_narrowProfile_mem_Icc (Z := Z) α a₀.le r₀).1; have mB : _ ≤ μ _ := (mass_narrowProfile_mem_Icc (Z := Z) β b₀.le r₀).1
  have mB' : μ (scaledBumpProfile Z β b r) ≤ b * (2 * γ.rOut * r) := (mass_narrowProfile_mem_Icc β b₀.le r₀).2.trans (by rw [mul_comm r]; gcongr; linarith)
  have ends := t.K_le (tame_narrowProfile γ g (by linarith) p.cast_nonneg r₀ r₁).1 ((band_narrowProfile β b₀.le r₀).fits_adj bA z
    (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by rw [β₁]; linarith [log_two_gt_d9]))
    fun σ x y => by rw [α₁, β₁] at x y; refine (narrowProfile_eq_of_mem_inner γ r₀ ?_ ?_).ge <;> rw [γ₀] <;> linarith)
  have k := t.no_room l₁ l₂ w₁ w₂ (fun s n => (tame_narrowProfile_inf_const α g (by linarith) a₀.le r₀ r₁ n).1) bA.2 bP.2 ends mB' eT hq L₀.le
  have := Rules.comass_nonneg t.fin.profile; have := Rules.mass_nonneg t.right.fin.profile; have := Rules.mass_nonneg t.fin.profile
  have := α.rIn_pos; have := α.rOut_pos; have := γ.rOut_pos
  have : 0 ≤ a + b - δ := by linarith only [a₁, b₀, δ₁]
  grw [towerDeg, hA, hB, nA, fine, ← mA] at k
  nth_grw 1 [← mB] at k
  grw [mB', α₀, α₁, β₀, γ₁] at k
  rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_right₀ L₀]
  linear_combination k + log r⁻¹ * δ * r ^ 2 * small

theorem box_whole [C.Sharp] {m n : ℕ} (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (ha : a < m) (hb : b < n) : C.box (m + n + 1) a b = 0 := by
  refine le_antisymm (le_of_not_gt fun pos => ?_) (C.isEven.nonneg (by positivity) a₀ b₀)
  obtain ⟨k, k₀, k₁⟩ := exists_between pos
  obtain ⟨a', x, y⟩ := exists_between ha
  obtain ⟨η, ⟨η₀, η₁⟩, za, zb⟩ := ((Filter.eventually_mem_set.2 (Ioc_mem_nhdsGT one_pos)).and
    ((box_thin C x (a₀.trans_lt x)).and (box_thin C hb (b₀.trans_lt hb)))).exists
  obtain ⟨ε, ε₀, ε₁⟩ := exists_pos_mul_lt (show 0 < η * k / 64 by positivity) a
  obtain ⟨δ, h, δ₀, δ₁⟩ := ((thick_layers g cr full (Nat.cast_pos.1 (a₀.trans_lt ha)) (Nat.cast_pos.1 (b₀.trans_lt hb)) ε₀).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨w, h, w₀⟩ := (tendsto_natCast_atTop_atTop.eventually (h.and (eventually_gt_atTop 0))).exists
  obtain ⟨ρ, ρ₀, near⟩ := Metric.eventually_nhds_iff.1 (((continuous_exp.mul (C.isEven.comp (c := fun ξ => exp (-ξ) * (m + n + 1))
    (a := fun _ => a) (b := fun ξ => exp (-ξ) * b) (by fun_prop) (by fun_prop) (by fun_prop))).tendsto 0).eventually_const_le (u := k) (by simpa))
  obtain ⟨r, ⟨A, B, P, gA, gB, tP, bP, eA, eB, h⟩, s₁, s₂, s₃, r₀, r₁⟩ := (h.and ((eventually_small (f := fun _ => a') (g := fun r => exp (-r) * m) (by simpa)).and
    ((eventually_small (f := fun r => 2 * r * (m + n + 1)) (g := fun r => w - 2 * (r / 16) * b) (by simpa using w₀)).and
    ((eventually_small (f := fun r => 2 * (δ * r / 16) * η) (g := fun _ => w) (by simpa using w₀)).and (Ioo_mem_nhdsGT (lt_min ρ₀ one_pos)))))).exists
  rw [lt_min_iff] at r₁
  have δr := mul_le_of_le_one_left r₀.le δ₁
  have := integral_box_le gA gB tP.1 tP.2 (profile_strip a₀ (δ * r / 16)) (profile_strip b₀ (r / 16)) (profile_strip η₀.le (δ * r / 16)) ?_ ?_ (by linarith) ?_
    (by rw [mass_strip _ (by positivity)]; exact s₃.le) h
  · rw [mass_strip _ (by positivity), mass_strip _ (by positivity)] at this
    grw [← le_integral_box (k := k) (Square.Fin.profile tP.1).adj a₀ b₀ (by positivity) (by positivity)] at this
    · linarith [mul_lt_mul_of_pos_left ε₁ (show 0 < δ ^ 2 * r ^ 3 by positivity)]
    refine fun σ l => (near (y := Z.pos σ) (by simp; linarith)).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    simp only [Flow.adj, Flow.exp, exp_neg]
    exact C.isEven.anti (mul_nonneg (by positivity) (bP.1 _)) a₀ (by positivity) (by grw [bP.2])
  · refine (band_strip_symm a₀ _).fits (band_strip_symm η₀.le _) za (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9])) fun σ _ _ => ?_
    grw [Flow.adj, eA _ (by rw [Z.pos_inv, abs_le]; constructor <;> linarith), s₁, Flow.exp, ← exp_neg]; gcongr; linarith
  · exact (band_strip_symm b₀ _).fits (band_strip_symm η₀.le _) zb (by gcongr; exact (le_log_iff_exp_le two_pos).1 (by linarith [log_two_gt_d9]))
      fun σ _ _ => (eB _ (abs_le.2 ⟨by linarith, by linarith⟩)).ge
  · grw [Rules.mass_mono (Square.Fin.profile tP.1) (profile_strip (t := m + n + 1) (by positivity) r) fun σ =>
      le_indicator_apply (fun _ => bP.2 σ) fun n => (not_not.1 (mt bP.mem n)).le, mass_strip _ r₀.le, mass_strip _ (by positivity)]
    exact s₂

end Binom

theorem binomial [C.Wide] [C.Subadditive] [C.Cancels] [C.Composes] [C.Flat] [C.Spreads] [C.Sharp] [Riemann] (g : S.Gives C.energy)
    (cr : C.energy.Crosses κ) (full : Full κ) (ha : 0 ≤ a) (hb : 0 ≤ b) : C.box (a + b) a b = 0 := by
  refine tendsto_nhds_unique (l := 𝓝[>] 0) (f := fun h : ℝ => C.box (a + b + 3 * h) a b)
    (tendsto_nhdsWithin_of_tendsto_nhds ((C.isEven.comp (by fun_prop) (by fun_prop) (by fun_prop)).tendsto' _ _ (by simp)))
    (tendsto_nhds_of_eventually_eq (eventually_nhdsWithin_of_forall fun h (p : 0 < h) => ?_))
  refine C.box_le ?_ (mul_div_cancel₀ a p.ne').ge (mul_div_cancel₀ b p.ne').ge (Binom.box_mul
    (Binom.box_whole g cr full (by positivity) (by positivity) (Nat.lt_succ_floor (a / h)) (Nat.lt_succ_floor (b / h))) p)
  push_cast; grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity)]
  exact le_of_eq (by field_simp; ring)

end GaussianFoundations.Zeros
