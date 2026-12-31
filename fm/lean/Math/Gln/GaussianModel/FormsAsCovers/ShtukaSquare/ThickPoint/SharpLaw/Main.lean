import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.GenericFibre
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.DegreeExchange

noncomputable section

namespace FormsAsCovers.Blur.Thick.Ladder
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Filter Topology Powers OpHom
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.True (ground)
open FormsAsCovers.Blur.Contact (value)
open FormsAsCovers.Blur.Dense (SquareField)
open scoped Pointwise Grand.Volume BigOperators

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {ε γ : ℝ} {μ : Law L n} {β : Set (Diagonal.Label n)}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝕂" => Op (SubField.lin (True.Ground.k (ground 𝓖)))
local notation "𝓚" => True.Ground.fibre (ground 𝓖) 𝓖
local notation "𝓣" => Compositum.smallness 𝓚
local notation "Y₁" => ofFEmb (SquareField.fst L n)
local notation "X₁" => ofFEmb (SquareField.snd L n)

theorem tendsto_mean (μ : Law L n) {f : Touch L n → ℝ} (h : ∀ z, f z ∈ Set.Icc 0 1) :
    Tendsto (fun s : (k : ℕ) × (Fin (k + 1) → Touch L n) => 𝔼 i, f (s.2 i)) μ.𝒰 (𝓝 (μ.mean f)) :=
  tendsto_nhds_limUnder <| (isCompact_Icc.ultrafilter_le_nhds' (μ.𝒰.map _) (Filter.mem_map.2 (univ_mem' fun _ =>
    ⟨Finset.expect_nonneg fun _ _ => (h _).1, Finset.expect_le Finset.univ_nonempty fun _ _ => (h _).2⟩))).imp fun _ h => h.2

theorem indicator_mem (s : Set (Touch L n)) (z) : s.indicator 1 z ∈ Set.Icc (0 : ℝ) 1 := by by_cases m : z ∈ s <;> simp [m]

theorem prob_mono (w : μ.Within β) {s t : Set (Touch L n)} (h : ∀ z ∈ s, z.label ∈ β → z ∈ t) : μ.prob s ≤ μ.prob t :=
  le_of_tendsto_of_tendsto (tendsto_mean μ (indicator_mem s)) (tendsto_mean μ (indicator_mem t)) (Eventually.mono w fun z k => Finset.expect_le_expect fun i _ =>
    Set.indicator_apply_le' (fun m => (Set.indicator_of_mem (h _ m (k i)) _).ge) fun _ => (indicator_mem ..).1)

theorem congruent (a : 𝔽) (p : 0 < ε) : ∀ᶠ t in atTop, ∀ᶠ h in 𝓝 1, ∀ z : Touch L n, z.label = h → ∀ θ > 0, (Equation.single (flow t a)).Holds (θ / t) ε z := by
  obtain ⟨s, small⟩ := (Contact.eventually_modulus_lt a.graph (half_pos p)).exists
  have cont : Continuous fun g : Diagonal.Label n => Sht.act (matrices L) g.1 a.graph := (Sht.continuous_act a.graph).comp (continuous_subtype_val.subtype_mk (·.2.1))
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually_lt_const (half_pos s.2)] with t t0 big
  filter_upwards [Metric.tendsto_nhds.1 (cont.tendsto 1) ε p]
  rintro _ near z rfl θ θ0
  have c := z.isContact
  have one := Contact.rks_sub_le_dist (θ := .exp θ.log * s) (.mk _ (c.left.v_nonneg (flow θ a))) (.mk _ (c.right.v_nonneg (flow θ a)))
  simp only [𝒪.coe_mk, Contact.graph_value] at one
  replace one := one.trans (c.dist_le ..)
  rw [show (flow θ a).graph = _ from graph_ofFEmb .., Contact.modulus_flow] at one
  have two : ‖value z.y (flow θ a) - value (z.y.comp (Sht.act _ z.label.1)) (flow θ a)‖ ≤ ε / 2 := by
    have := show dist (toOp z.E (value z.y (flow θ a))).graph (toOp z.E (value (z.y.comp (Sht.act _ z.label.1)) (flow θ a))).graph = _ from Op.dist_graph
    rw [← map_sub, OpHom.rank_map, Contact.graph_value, Contact.graph_value, show (flow θ a).graph = _ from graph_ofFEmb .., SitedFieldEmbedding.comp_apply, Sht.act_flow,
      z.y.isometry.dist_eq, (Sht.flow ..).isometry.dist_eq, dist_comm] at this
    rw [OneMemClass.coe_one, Sht.act_one] at near; linarith
  refine (Dense.thin_single (θ := (Far.Pos.exp θ.log * s).1 / 2) ?_ (value z.y (flow θ a) - value z.x (flow θ a))).mono le_rfl ?_ (Set.range_subset_iff.2 fun _ => ?_)
  · rw [Positive.val_mul, Far.Pos.exp_coe, Real.exp_log θ0, mul_div_assoc]; exact mul_lt_mul_of_pos_left big θ0
  · grw [← sub_add_sub_cancel _ (value (z.y.comp (Sht.act _ z.label.1)) (flow θ a)), rks_add_le, one, rks_le_rank]; linarith
  show value z.y (flow _ (flow t a)) - ∑ _ : Unit, value z.y (flow _ 1) * value z.x (flow _ (flow t a)) = _
  rw [Fintype.sum_unique, map_one, map_one, one_mul, flow_mul (div_pos θ0 t0) t0, div_mul_cancel₀ _ t0.ne']

variable (𝓖 μ γ) in
def Seldom : Prop := ∀ δ > 0, ∃ η > 0, ∀ θ > 0, ∀ (ι : Type) [Fintype ι] (a b : ι → 𝔽), (𝓣).TinySet η (.range a) → 1 - η ≤ ‖∑ i, Y₁ (a i) * X₁ (b i)‖ →
  μ.prob {z | rks θ (∑ i, value z.y (flow θ (a i)) * value z.x (flow θ (b i))) ≤ γ} ≤ δ

set_option maxHeartbeats 800000 in
theorem exists_seldom (𝓖 : Setting L n) (two : 2 ≤ frank n) (p : 0 < ε) : ∃ β ∈ 𝓝 1, ∀ μ : Law L n, μ.Within β → μ.IsStout 𝓖 8 ε → Seldom 𝓖 (ε / 2) μ := by
  obtain ⟨R⟩ : Nonempty (Unit → 𝓖.factor.Ruler) := inferInstance
  obtain ⟨𝓢⟩ : Nonempty (((ground 𝓖).fibre 𝓖).smallness.Stable late (((ground 𝓖).fibre 𝓖).ruler R)) := inferInstance
  obtain ⟨d, dim⟩ := ((ground 𝓖).fibre 𝓖).exists_nat 𝓢
  obtain ⟨P, X, rungs, bounded, fills⟩ := exists_rungs 𝓢 dim
  obtain ⟨J, _, a, r₀, r0, ladder⟩ := rungs.exists_system_few_functions p
  obtain ⟨t, t1, cell⟩ := ((eventually_gt_atTop 1).and (eventually_all.2 fun j => congruent (a j) p)).exists
  have t0 := one_pos.trans t1
  refine ⟨_, eventually_all.2 cell, fun μ within stout δ δ0 => ?_⟩
  obtain ⟨c, c0, stout⟩ := stout J (flow t ∘ a) δ δ0
  obtain ⟨V, V0, few⟩ := ladder (min (c / 4) (1 / 32)) ⟨by positivity, min_le_right ..⟩
  obtain ⟨w, w0, few⟩ := 𝓢.exists_tiny few
  obtain ⟨s, s0, sized⟩ := exists_sized rungs bounded fills (c := c / 3 / 3) (by positivity)
  let C := (8 * Fintype.card J + 1) * (16 * t / s)
  obtain ⟨η, η0, ⟨η1, η3⟩, η2⟩ := (((eventually_lt_nhds (show 0 < ε / 6 by positivity)).and (eventually_lt_nhds (show 0 < min (c / 4) (1 / 32) by positivity))).and
    (((continuous_const_mul (9 * V * C ^ (frank n - 1))).tendsto' 0 0 (mul_zero _)).eventually_lt_const c0)).exists_gt
  obtain ⟨ν, ν0, strong⟩ := exists_strong rungs bounded fills η0 (lt_min w0 (div_pos c0 three_pos))
  refine ⟨min ν η, lt_min ν0 η0, fun θ θ0 ι _ f g tiny full => le_of_not_gt fun often => ?_⟩
  obtain ⟨e, one, narrow, strong, holds⟩ := strong ι f g (tiny.mono (min_le_left ..)) (by linarith [min_le_right ν η])
  obtain ⟨t', t'0, t'1, back⟩ : ∃ t' > 0, t' < θ ∧ t' = θ / t := ⟨_, div_pos θ0 t0, div_lt_self θ0 ‹_›, rfl⟩
  obtain ⟨k₀, stout⟩ := stout t' t'0 ⟨e.ι, e.κ, flow t ∘ e.a, flow t ∘ e.b, fun j => flow t ∘ e.m j⟩ <| often.trans_le <| prob_mono within fun z (m : _ ≤ ε / 2) k =>
    ⟨by simpa only [Equation.Holds, Function.comp, flow_mul t'0 t0, (eq_div_iff t0.ne').1 back] using (holds z θ0 t'1).mono (ε' := ε) le_rfl (by linarith) subset_rfl,
      fun j => back ▸ k j z rfl θ θ0⟩
  obtain ⟨u, stout, ut, u1, u2⟩ := (stout.and_eventually ((eventually_ge_atTop t).and <| (((tendsto_id.atTop_div_const t0).const_mul_atTop s0).atTop_div_const (r := 8) (by norm_num)).eventually
    ((eventually_ge_atTop (r₀ : ℝ)).and (eventually_ge_atTop (2 * k₀ : ℝ))))).exists
  have u0 := t0.trans_le ut
  have r1 : (0 : ℝ) < r₀ := mod_cast r0
  dsimp only [id] at u1 u2
  obtain ⟨i, lo, hi⟩ := exists_nat_pow_near ((one_le_div r1).2 u1) one_lt_two
  obtain ⟨r, hr⟩ : ∃ r, r = 2 ^ i * r₀ := ⟨_, rfl⟩
  have rr : (r : ℝ) = 2 ^ i * r₀ := mod_cast hr
  have pos : 0 < r := by rw [hr]; positivity
  rw [le_div_iff₀ r1, ← rr] at lo; rw [div_lt_iff₀ r1, pow_succ', mul_assoc, ← rr] at hi
  obtain ⟨π, U, o, below, few⟩ := few (fun _ => .image e.a .univ) (fun _ => by simpa using one) (.of_forall fun _ => by simpa using narrow.mono (min_le_left ..)) e (3 * η) (by positivity)
    (by simp) (strong.imp_right fun h => h.imp fun _ h => ⟨h.1, le_trans (by linarith) h.2.1, h.2.2⟩) i r hr
  obtain ⟨j, ⟨o', base⟩, few, size, κ0, sep⟩ := ((frequently_tiny 𝓢 (δ := c / 3 / 3) (by positivity)).and_eventually <| few.and <|
    (tendsto_term.eventually (sized _ (by positivity) U o below (u / t) (by push_cast; linarith))).and (eventually_sep U)).exists
  obtain ⟨off, N, many, few⟩ := few o'
  obtain ⟨ψ, const⟩ := exists_flow_const 𝓖 t0
  obtain ⟨ψ', const'⟩ := exists_flow_const 𝓖 (inv_pos.2 t0)
  have low {δ A} (h : ((ground 𝓖).fibre 𝓖).smallness.TinySet δ A) : Sized 𝓖 δ (u / t) A := tiny_flow h (by positivity) (inv_le_one_of_one_le₀ ((one_le_div t0).2 ut))
  refine (stout (Fintype.card J * (8 * r) + r) (le_add_left (by exact_mod_cast (by linarith : (k₀ : ℝ) ≤ r))) _ _ _ ((4 * r) ^ d * j.κ) (by positivity) ?_ ?_
    ((few.image _ const).mono le_self_add le_rfl le_rfl le_rfl) ?_).not_gt ?_
  · exact ⟨1, ⟨1, one.imp fun _ h => by simp [h], 1, ⟨1, Finset.one_subset.1 (o _), 1, o', one_mul 1⟩, one_mul 1⟩, map_one _⟩
  · simpa only [Sized, Set.image_image, flow_mul (inv_pos.2 u0) t0, inv_div, inv_mul_eq_div] using sized_mul (A := .range (π • e.a))
      (low (((narrow.mono (min_le_right ..)).copy π).subset (Set.range_comp (π • ·) e.a).le)) (sized_mul size (low base) sep)
      (Set.forall_mem_range.2 fun i c m => (prod_apart.1 (off c m)).1.apply i)
  · refine le_trans ?_ (le_of_eq_of_le (a := excess (Op (ground 𝓖).k.lin) ((4 * r) ^ d * j.κ) N ∅) ?_ (excess_image_le ψ' (flow t⁻¹).toRingHom const' _ _))
    · linarith [min_le_left (c / 4) (1 / 32)]
    rw [Set.image_empty, Set.image_image]; exact congrArg (excess _ _ · ∅) ((Set.image_congr fun a _ => flow_inv t0 a).trans (Set.image_id N)).symm
  have le : (Fintype.card J * (8 * r) + r : ℕ) * u ≤ C * r ^ 2 := by
    grw [show u ≤ 16 * t / s * r by field_simp at hi ⊢; linarith]; push_cast; exact le_of_eq (by simp only [C]; ring)
  have r2 : (1 : ℝ) ≤ r := mod_cast pos
  have big : ((r : ℝ) ^ 2) ^ (frank n - 1) ≤ (4 * r) ^ d := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ r2 (le_dim 𝓢 two dim)).trans (by gcongr; linarith)
  grw [le, mul_pow C, big]
  linarith [mul_lt_mul_of_pos_right η2 (show 0 < (4 * r : ℝ) ^ d * j.κ by positivity)]

theorem Seldom.root (h : Seldom 𝓖 (γ ^ 2) μ) : Seldom 𝓖 γ μ := fun δ p => by
  obtain ⟨η, η0, h⟩ := h δ p
  refine ⟨η / 3, by positivity, fun θ θ0 ι _ a b tiny full => ?_⟩
  have eq {E : Type} [OpField E] (y x : 𝔽 →ₒ E) : ∑ i : ι × ι, y (ev (a i.1) * od (a i.2)) * x (ev (b i.1) * od (b i.2)) = ev (∑ i, y (a i) * x (b i)) * od (∑ i, y (a i) * x (b i)) := by
    simp only [map_sum, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul, map_ev, map_oddEmbedding]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm ..
  have ap {E : Type} [OpField E] (f : E) : ev f ⫫ od f ∧ ∃ g h : 𝔖, ev f = g • f ∧ od f = h • f :=
    ⟨(lies_move _ (Nominal.lies _)).apart (lies_move _ (Nominal.lies _)) (by rw [Set.disjoint_left]; rintro _ ⟨_, -, rfl⟩; simp [TestsBoundedBy.even, TestsBoundedBy.odd]),
      _, _, (exists_move_eq TestsBoundedBy.even f).choose_spec, (exists_move_eq TestsBoundedBy.odd f).choose_spec⟩
  refine le_trans (prob_mono (β := .univ) (.of_forall (by simp)) fun z (m : _ ≤ γ) _ => ?_) (h θ θ0 (ι × ι) (fun i => ev (a i.1) * od (a i.2)) (fun i => ev (b i.1) * od (b i.2))
    ((tiny.tens tiny).subset (Set.range_subset_iff.2 fun i : ι × ι => mul_mem_tens (Set.mem_range_self i.1) (Set.mem_range_self i.2))) ?_)
  · have int : 0 ≤ v (∑ i, value z.y (flow θ (a i)) * value z.x (flow θ (b i))) := le_v_sum fun i _ => v_mul_nonneg
      (Contact.Exact.v_nonneg (y := z.y) (fun θ _ _ A B => by simpa using z.isContact.left.comp (Sht.act _ z.label.1⁻¹) θ A B) _) (z.isContact.right.v_nonneg _)
    refine le_of_eq_of_le (b := rks θ (ev (∑ i, value z.y (flow θ (a i)) * value z.x (flow θ (b i))) * od (∑ i, value z.y (flow θ (a i)) * value z.x (flow θ (b i)))))
      (congrArg _ (eq ((ofOp z.E).comp ((ofFEmb z.y).comp (flow θ))) ((ofOp z.E).comp ((ofFEmb z.x).comp (flow θ))))) ?_
    generalize ∑ i, value z.y (flow θ (a i)) * value z.x (flow θ (b i)) = f at int m
    obtain ⟨off, g, h, e, e'⟩ := ap f
    refine le_trans (ge_of_tendsto (((tendsto_rks_right θ f).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).mul_const (rks θ f))
      (eventually_mem_nhdsWithin.mono fun s (l : θ < s) => ?_)) ((mul_self_le_mul_self (rks_nonneg ..) m).trans (sq γ).ge)
    have := Zero.rks_tensor_le off (by simpa [e]) s θ
    rw [rks_eq_zero (s := θ - s) (a := od f) ((EReal.coe_neg'.2 (sub_neg.2 l)).trans_le (by simpa [e']))] at this
    exact this.trans (by simp [e, e'])
  obtain ⟨off, g, h, e, e'⟩ := ap (∑ i, Y₁ (a i) * X₁ (b i))
  rw [eq, (OpField.tensor off).2, e, e', rank_smul, rank_smul]; nlinarith [sq_nonneg (1 - ‖∑ i, Y₁ (a i) * X₁ (b i)‖)]

theorem Seldom.isSharp (h : Seldom 𝓖 γ μ) (p : 0 < γ) : μ.IsSharp 𝓖 := fun δ δ0 => by
  obtain ⟨c, c0, c1⟩ := exists_between (max_lt (sub_lt_self 1 (half_pos δ0)) one_pos)
  obtain ⟨near, c0⟩ := max_lt_iff.1 c0
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one p c1
  have : Seldom 𝓖 (c ^ 2 ^ k) μ := fun δ p => (h δ p).imp fun η => .imp_right fun h θ z ι _ a b t f => (h θ z ι a b t f).trans' <|
    prob_mono (β := .univ) (.of_forall (by simp)) fun _ m _ => le_trans m ((pow_le_pow_of_le_one c0.le c1.le Nat.lt_two_pow_self.le).trans small.le)
  replace : Seldom 𝓖 c μ := by
    clear small
    induction k with
    | zero => simpa
    | succ k ih => exact ih (.root (by rwa [← pow_mul]))
  obtain ⟨η, η0, h⟩ := this _ (half_pos δ0)
  refine ⟨η, η0, fun θ θ0 ι _ a b size full => ?_⟩
  replace h := h θ θ0 ι (flow θ⁻¹ ∘ a) (flow θ⁻¹ ∘ b) (by rwa [Set.range_comp]) (full.trans (norm_flow a b _).ge)
  simp only [Function.comp, flow_mul θ0 (inv_pos.2 θ0), mul_inv_cancel₀ θ0.ne', flow_one] at h
  refine le_of_add_le_add_right (a := δ / 2) (le_trans (b := c) (by linarith) (le_trans ?_ (add_le_add le_rfl h)))
  refine ge_of_tendsto' ((tendsto_mean μ fun _ => ⟨rks_nonneg .., rks_le_one ..⟩).add (tendsto_mean μ (indicator_mem _))) fun s => ?_
  rw [← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun i _ => ?_
  classical
  rw [Set.indicator_apply]; split_ifs with m
  exacts [c1.le.trans (le_add_of_nonneg_left (rks_nonneg ..)), (add_zero _).ge.trans' (le_of_not_ge m)]

theorem exists_isSharp (𝓖 : Setting L n) (two : 2 ≤ frank n) (p : 0 < ε) (h : ∀ β ∈ 𝓝 1, ∃ μ : Law L n, μ.Within β ∧ μ.IsStout 𝓖 8 ε) (m : β ∈ 𝓝 1) :
    ∃ μ : Law L n, μ.Within β ∧ μ.IsSharp 𝓖 := by
  obtain ⟨β', m', seldom⟩ := exists_seldom 𝓖 two p
  obtain ⟨μ, w, stout⟩ := h _ (inter_mem m m')
  exact ⟨μ, Eventually.mono w fun _ h i => (h i).1, (seldom μ (Eventually.mono w fun _ h i => (h i).2) stout).isSharp (half_pos p)⟩

end FormsAsCovers.Blur.Thick.Ladder
