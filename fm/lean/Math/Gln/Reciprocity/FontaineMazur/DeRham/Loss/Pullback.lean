import Gln.Reciprocity.FontaineMazur.DeRham.Loss.JetLatticeWithSections
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Taylor
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.OrderCondition
import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.Main

noncomputable section

open Filter hiding map_sup map_inf map_top map_bot
open Topology MeasureTheory NumberField IsDedekindDomain MetricLattice FontaineMazurTheory.Format FontaineMazurTheory.DeRham.Jet.Filled
open RealFiltration (const)
open Fintype (card)

namespace FontaineMazurTheory.DeRham.Jet.Taylor

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {Λ : DepthSpace} {G : Ground Λ} {F : Type} [Field F] [NumberField F]
  {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V) {𝔭 : HeightOneSpectrum (𝓞 F)} {a δ n : ℝ} {b 𝔡 : ℕ} {γ : Γ} {t : ℝ}

theorem tendsto_order (ha : 0 ≤ a) : Tendsto (fun h => order a h / h) atTop (𝓝 a) := by
  simpa [add_div] using (tendsto_nat_floor_mul_div_atTop ha).add tendsto_inv_atTop_zero

theorem eventually_mul_order_le (ha : 0 ≤ a) {c : ℕ} (lt : c * a < n) : ∀ᶠ h in atTop, c * order a h ≤ ⌊n * h⌋₊ := by
  filter_upwards [((tendsto_order ha).const_mul (c : ℝ)).eventually_le_const lt, eventually_gt_atTop 0] with h le pos
  exact Nat.le_floor (by rwa [Nat.cast_mul, ← div_le_iff₀ pos, mul_div_assoc])

theorem ae_weight_mem {x : RealFiltration G.Sub} (hx : x ∈ Set.Icc (const (-a)) (const 0)) : ∀ᵐ s ∂x.law, s ∈ Set.Icc (-a) 0 :=
  (ae_le_of_const_le hx.1).and (ae_le_of_le_const hx.2)

theorem integral_quadratic {x : RealFiltration G.Sub} (hx : x ∈ Set.Icc (const (-a)) (const 0)) {f : ℝ → ℝ} (u v w : ℝ)
    (eq : ∀ t ∈ Set.Icc 0 a, f t = u - v * t + w * t ^ 2) : ∫ s, f (-s) ∂x.law = u + v * ∫ s, s ∂x.law + w * ‖x‖ ^ 2 := by
  have int {g : ℝ → ℝ} (cont : Continuous g) : Integrable g x.law := Measure.restrict_eq_self_of_ae_mem (ae_weight_mem hx) ▸ cont.integrableOn_Icc
  rw [integral_congr_ae (g := fun s => u + v * s + w * s ^ 2) ((ae_weight_mem hx).mono fun s h =>
      (eq _ ⟨neg_nonneg.2 h.2, neg_le.1 h.1⟩).trans (by ring)),
    integral_add (int (by fun_prop)) (int (by fun_prop)), integral_add (int (by fun_prop)) (int (by fun_prop)),
    integral_const_mul, integral_const_mul, x.integral_sq_law]
  simp

variable (𝔭 a δ b γ t) in
def upTo (h : ℝ) : Submodule (𝓞 F) (Slots Γ a h → 𝓞 F) := jets 𝔭 (order a h) ⌊δ * h⌋₊ b γ ⌊t * h⌋₊

variable (𝔭 a δ b γ) in
def whole (h : ℝ) : Submodule (𝓞 F) (Slots Γ a h → 𝓞 F) := jets 𝔭 (order a h) ⌊δ * h⌋₊ b γ (order a h)

omit [NumberField F] in
theorem whole_le : whole 𝔭 a δ b γ ≤ upTo 𝔭 a δ b γ t := fun _ _ hv => mem_jets.2 fun j _ => mem_jets.1 hv j j.2

omit [NumberField F] in
theorem upTo_anti {s : ℝ} (le : s ≤ t) : ∀ᶠ h in atTop, upTo 𝔭 a δ b γ t h ≤ upTo 𝔭 a δ b γ s h :=
  (eventually_ge_atTop 0).mono fun _ _ _ hv => mem_jets.2 fun j lt => mem_jets.1 hv j (lt.trans_le (by gcongr))

omit [NumberField F] in
theorem holds_whole {γ' : Γ} (ne : γ' ≠ γ) : Holds γ' (whole 𝔭 a δ b γ) := fun _ _ zero =>
  mem_jets.2 fun j _ => zero (γ, j) ne.symm ▸ zero_mem _

variable (ha : 0 < a) (hδ : 0 < δ)
include ha hδ

theorem eventually_exponent_le (b : ℕ) : ∀ᶠ h in atTop, ∀ j : Fin (order a h), ⌊δ * h⌋₊ + b * j ≤ ⌊(δ + b * a) * h⌋₊ :=
  (eventually_ge_atTop 0).mono fun h _ j => Nat.le_floor <| by
    grw [j.is_le, Nat.cast_add, Nat.cast_mul, Nat.floor_le (by positivity), Nat.floor_le (by positivity)]
    linarith

omit [NumberField F] in
theorem within_whole : Within 𝔭 (δ + b * a) (whole 𝔭 a δ b γ) := (eventually_exponent_le ha hδ b).mono fun _ le _ hv =>
  mem_jets.2 fun j _ => Ideal.pow_le_pow_right (le j) (mem_smul_top.1 hv _)

omit [NumberField F] in
theorem within_upTo : Within 𝔭 (δ + b * a) (upTo 𝔭 a δ b γ t) := (within_whole ha hδ).mono whole_le

variable [Nonempty Γ] (hΔ : 0 < (δ + b * a) • V 𝔭) (y : Γ → RealFiltration G.Sub)

theorem monotone_upTo (γ : Γ) : Monotone fun s => Φ.red (fun _ => default) (upTo 𝔭 a δ b γ (-s)) hΔ := fun _ _ le =>
  Φ.red_mono _ hΔ (within_upTo ha hδ) (upTo_anti (neg_le_neg le))

theorem filled_whole (γ : Γ) :
    filled Φ hΔ y (whole 𝔭 a δ b γ) = stairs (y γ) fun s => Φ.red (fun _ => default) (upTo 𝔭 a δ b γ (-s)) hΔ := by
  rw [filled_eq Φ hΔ y (within_whole ha hδ) (fun _ : Unit => γ) fun _ ne => holds_whole (by simpa using ne), iSup_const]
  refine congrArg _ (funext fun s => Φ.red_congr _ hΔ ((eventually_exponent_le ha hδ b).mono fun h le => ?_))
  generalize -s = t
  refine le_antisymm (sup_le (fun v hv => mem_jets.2 fun j lt => Ideal.pow_le_pow_right (le j) (mem_cell.1 hv _ (.inr lt))) (whole_le h))
    fun v hv => Submodule.mem_sup.2 ⟨fun i => if i.1 ≠ γ ∨ i.2 < ⌊t * h⌋₊ then 0 else v i,
      mem_cell.2 fun i c => (if_pos c).symm ▸ zero_mem _, _, mem_jets.2 fun j _ => ?_, add_sub_cancel ..⟩
  by_cases lt : j < ⌊t * h⌋₊
  · simpa [lt] using mem_jets.1 hv j lt
  · simp [lt]

theorem val_upTo (mem : t ∈ Set.Icc 0 a) :
    -val (Φ.lat (fun _ => default) 𝔭 (upTo 𝔭 a δ b γ t)) = 𝔭.normalizedLogNorm * (t * (δ + b * t / 2)) / (card Γ * a) := by
  have floor := tendsto_nat_floor_mul_div_atTop mem.1
  have lim := ((floor.mul ((tendsto_nat_floor_mul_div_atTop hδ.le).add (((floor.sub tendsto_inv_atTop_zero).const_mul (b : ℝ)).div_const 2))).const_mul
    𝔭.normalizedLogNorm).div ((tendsto_order ha.le).const_mul (card Γ : ℝ)) (by positivity)
  rw [sub_zero] at lim
  refine tendsto_nhds_unique (Φ.tendsto_length _ ⟨_, within_upTo ha hδ⟩) ((lim.congr' ?_).mono_left Φ.le_atTop)
  filter_upwards [eventually_gt_atTop 0] with h pos
  rw [Pi.div_apply, Format.length, upTo, colength_jets (Nat.le_succ_of_le (by grw [mem.2])), Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  field_simp

variable {y} (hy : ∀ γ, y γ ∈ Set.Icc (const (-a)) (const 0))
include hy

theorem val_filled_whole (γ : Γ) : val (filled Φ hΔ y (whole 𝔭 a δ b γ)).lat =
    𝔭.normalizedLogNorm / (card Γ * a) * (δ * ∫ s, s ∂(y γ).law - b / 2 * ‖y γ‖ ^ 2) := by
  rw [filled_whole Φ ha hδ, val_lat_stairs _ (monotone_upTo Φ ha hδ hΔ γ),
    integral_quadratic (hy γ) (f := fun t => val (Φ.red (fun _ => default) (upTo 𝔭 a δ b γ t) hΔ).lat) 0
      (𝔭.normalizedLogNorm / (card Γ * a) * δ) (-(𝔭.normalizedLogNorm / (card Γ * a) * (b / 2))) fun t mem => by
        rw [Φ.lat_red _ hΔ (within_upTo ha hδ)]
        linear_combination -val_upTo Φ (𝔭 := 𝔭) (b := b) (γ := γ) ha hδ mem]
  ring

theorem val_iInf_sections {z : Γ → 𝓞 F} {r : 𝓞 F} (hz : HasDifferent 𝔭.asIdeal z 𝔡) (hr : HasOrder 𝔭 r b) (deep : 2 * 𝔡 * a < δ)
    (large : card Γ * a < n) (hd : 0 < δ • V 𝔭) :
    val (⨅ γ, G.reduce hd (Transfer.sections (Φ.lineSub n (.some (z γ))) (y γ))).lat = card Γ * a / n *
      (∑ γ, val (filled Φ hΔ y (whole 𝔭 a δ b γ)).lat + coker (lat Φ 𝔭 a fun h => disc 𝔭.asIdeal z r (order a h)) (marked (coord Φ a) y)) := by
  have hn : 0 < n := large.trans' (by positivity)
  obtain ⟨hL, meet, sum⟩ := filled_iInf Φ hΔ y id (D := whole 𝔭 a δ b) (fun _ => within_whole ha hδ) fun _ _ => holds_whole
  have room := eventually_mul_order_le ha.le large
  have pull : ∀ᶠ h in atTop, ∀ γ, ∀ k ≤ order a h, (jets 𝔭 (order a h) ⌊δ * h⌋₊ b γ k).comap (onLine z r _ ⌊n * h⌋₊) =
      reduce 𝔭 ⌊δ * h⌋₊ (vanishing ⌊n * h⌋₊ (.some (z γ)) k) := room.mono fun h room γ k le =>
    comap_jets z hr le (Nat.le_succ_of_le ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans room))
  let τ (h) : _ →ₗ[𝓞 F] Slots Γ a h → 𝓞 F := onLine z r (order a h) ⌊n * h⌋₊
  have hL' : Within 𝔭 δ fun h => ((⨅ γ, whole 𝔭 a δ b γ) h).comap (τ h) := pull.mono fun h pull => by
    beta_reduce
    rw [iInf_apply, Submodule.comap_iInf]
    exact le_iInf fun γ => above_reduce.trans (pull γ _ le_rfl).ge
  obtain ⟨Y, eq⟩ : ∃ Y, (fun h => LinearMap.range (τ h) ⊔ (⨅ γ, whole 𝔭 a δ b γ) h) = Y := ⟨_, rfl⟩
  have le : ⨅ γ, whole 𝔭 a δ b γ ≤ Y := eq ▸ fun _ => le_sup_right
  have low (γ : Γ) (t) : ⨅ γ, whole 𝔭 a δ b γ ≤ upTo 𝔭 a δ b γ t := iInf_le_of_le γ whole_le
  have key := Φ.val_stairs_comap (θ := card Γ * a / n) (fun _ => default) (fun _ => default) hΔ hd τ hL hL' (by positivity)
    ((((tendsto_order ha.le).const_mul (card Γ : ℝ)).div (tendsto_order hn.le) hn.ne').congr' ((eventually_gt_atTop 0).mono fun h pos => by
      simp only [Pi.div_apply, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, order]; field_simp))
    (fun γ (_ : Unit) => y γ) (fun γ _ s => upTo 𝔭 a δ b γ (-s) ⊓ Y) fun γ _ s => ⟨le_inf (low γ _) le, inf_le_of_right_le eq.ge⟩
  have onto (h) : (Y h).comap (τ h) = ⊤ := eq ▸ LinearMap.range_le_iff_comap.1 le_sup_left
  have line (γ) : (stairs (y γ) fun s => Φ.red (fun _ => default) (fun h => (upTo 𝔭 a δ b γ (-s) h).comap (τ h)) hd) =
      G.reduce hd (Transfer.sections (Φ.lineSub n (.some (z γ))) (y γ)) := by
    have mono : Monotone fun s => Φ.lineSub n (.some (z γ)) (-s) := fun _ _ le => Φ.line_sub hn ▸ (Φ.line hn).antitone _ (neg_le_neg le)
    rw [Transfer.sections, reduce_along hd _ mono]
    refine stairs_congr_ae _ (fun _ _ le => Φ.red_mono _ hd (hL'.mono fun h => Submodule.comap_mono (low γ _ h))
      ((upTo_anti (neg_le_neg le)).mono fun _ => Submodule.comap_mono)) (fun _ _ le => Bundle.reduce_mono hd (mono le))
      ((ae_weight_mem (hy γ)).mono fun s mem => ?_)
    rw [Formats.lineSub, Φ.reduce_sub _ hd (moderate_lineFamily _ _ _)]
    exact Φ.red_congr _ hd ((pull.and (eventually_ge_atTop 0)).mono fun h ⟨pull, _⟩ => pull γ _ (Nat.le_succ_of_le (by grw [neg_le.1 mem.1])))
  simp only [iSup_const, eq, Pi.inf_apply, Submodule.comap_inf, onto, inf_top_eq, line, Φ.red_inf _ hΔ (within_upTo ha hδ) (hL.mono le),
    stairs_inf _ (monotone_upTo Φ ha hδ hΔ _) monotone_const, stairs_const, ← filled_whole Φ ha hδ, ← iInf_inf, ← meet] at key
  have same : (lat Φ 𝔭 a fun h => disc 𝔭.asIdeal z r (order a h)) = Φ.lat (fun _ => default) 𝔭 Y := Φ.lat_congr _ <| by
    filter_upwards [room, eventually_mul_order_le (c := 2 * 𝔡) (n := δ) ha.le (by simpa)] with h room deep
    rw [← eq, comap_disc hz hr deep, ← range_onLine z r room]
    exact congrArg _ (iInf_apply (f := whole 𝔭 a δ b)).symm
  have sup : filled Φ hΔ y (⨅ γ, whole 𝔭 a δ b γ) ⊔ G.tensor.redLeft hΔ (Φ.red (fun _ => default) Y hΔ) = filled Φ hΔ y Y := by
    rw [filled, sup_assoc, ← map_sup, sup_eq_right.2 (Φ.red_mono _ hΔ hL (.of_forall le)), filled]
  rw [key, same, coker_eq Φ hΔ y (hL.mono le), ← sum, ← sup, Bundle.Red.lat_sup, Bundle.Red.lat_inf,
    eq_sub_of_add_eq (ValuedLattice.val_sup_add_val_inf _ _), Tensor.lat_redLeft, Tensor.val_lat, Φ.lat_red _ hΔ (hL.mono le), G.dim_eq, Bundle.val_o]
  ring

end FontaineMazurTheory.DeRham.Jet.Taylor
