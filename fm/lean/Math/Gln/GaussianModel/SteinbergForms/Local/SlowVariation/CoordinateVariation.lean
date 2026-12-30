import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.Defs
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.ColumnImage
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.ClosureProperties
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.StackedForms

noncomputable section
namespace SteinbergForms.Local.Slow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Set Theta Filling Filling.Chow
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped Topology MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {m n : ℕ} {G H Δ A I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {k K₀ K : Lin} [Tensor k] [Tensor K₀] [Tensor K]
  [ValuedField K] {V : ValuedPow 𝒰 1 K} {out : I → O} {z : O → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl} {b ε η : ℝ}

section
variable [NeZero n] {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} (Y : Filled Γ V out z)

def centres : Filter Y.Pt := ⨆ g, Y.gauss.mean.ae.map (Y.toric.move g)

theorem ae_le_centres : Y.gauss.mean.ae ≤ centres Y := le_iSup_of_le 1 (by rw [Y.toric.move_one, map_id])

def contacts : Approach Y.toFibre where
  filter := ((𝓝 1).smallSets.curry (atTop.curry ((centres Y).curry (atTop.curry Y.large))) ⊓
    𝓟 {(U, a, y, c, x) | Atom.Meets Y U a c y x ∧ ∀ k i, Y.ord x (.coord k i) = 0}).map (·.2.2)
  deep h := by
    simp only [eventually_map, eventually_inf_principal, eventually_curry_iff]
    exact .of_forall fun _ => .of_forall fun _ => .of_forall fun y => (h y).mono fun _ h => .of_forall fun _ _ => h
  large := tendsto_iff_eventually.2 fun _ h => by
    simp only [eventually_map, eventually_inf_principal, eventually_curry_iff]
    exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => h.mono fun _ h _ => h
  flat := mem_inf_of_right fun _ h k => h.2 k 0

variable {Y}

theorem eventually_contacts {P : Y.Pt × ℝ × Y.Pt → Prop} : (∀ᶠ p in (contacts Y).filter, P p) ↔ ∃ U ∈ 𝓝 1, ∀ W ⊆ U, ∀ᶠ a in atTop, ∀ᶠ y in centres Y, ∀ᶠ c in atTop, ∀ᶠ x in Y.large,
    Atom.Meets Y W a c y x → (∀ k i, Y.ord x (.coord k i) = 0) → P (y, c, x) := by
  simp only [contacts, eventually_map, eventually_inf_principal, eventually_curry_iff, eventually_smallSets, ← and_imp]; rfl

theorem tendsto_base {x y : I → G × SteinbergForms.Leaf.Pt n} (a : Proper 𝒰 Y.disc x) (b : Proper 𝒰 Y.disc y) : Tendsto (fun i => ‖(x i).2.base - (y i).2.base‖) 𝒰 (𝓝 0) :=
  Metric.tendsto_nhds.2 fun ε e => by
    filter_upwards [a.base, b.base, Y.disc_subset fun _ => half_pos e] with i a b l
    rw [dist_zero_right, norm_norm, ← dist_eq_norm, ← add_halves ε]
    exact (dist_triangle_right ..).trans_lt (add_lt_add (l a) (l b))

end

variable [IsScaled V]

theorem rk_doubles {e : Bop K} {v} {a : I → Bop K} (h : Doubles e v) (lim : Limited 𝒰 a) (new : ∀ i, e * a i = a i) :
    2 * (limitBoundedOperator V a).rank ≤ rk ((limitBoundedOperator V (v 0 * a ·)).val.range ⊔ (limitBoundedOperator V (v 1 * a ·)).val.range) := by
  obtain ⟨w, h⟩ := h
  have key (i j) : (limitBoundedOperator V fun _ => w i).val.image (limitBoundedOperator V (v j * a ·)).val.range = if i = j then (limitBoundedOperator V a).val.range else ⊥ := by
    rw [← Bop.range_mul, ← limitBoundedOperator_mul V]; simp only [← mul_assoc, h]; split <;> simp [new]
  have x := (limitBoundedOperator V fun _ => w 0).val.excess_image_le₄ (limitBoundedOperator V (v 0 * a ·)).val.range (limitBoundedOperator V (v 1 * a ·)).val.range
  have y := (limitBoundedOperator V fun _ => w 1).val.rk_image_le (limitBoundedOperator V (v 1 * a ·)).val.range
  simp only [key, ↓reduceIte, zero_ne_one, excess_bot₂] at x y
  rw [exc] at x; rw [Bop.rank]; linarith

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} [AdicField σ K] [Complete k] [IsRich k]
  [Complete K₀] [Local.Unbounded 𝒰] {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} (Y : Filled Γ V out z) (𝒮 : Sections σ A toH mat) (ι : G →* H)
  (c : Generic (m := m) (H := H) (A := A) k K₀ K)

structure Input : Prop where
  cheap : Y.HasFormOfSmallImage (Marked.problems K 𝒮 ι c.adele c.matrix (Real.exp c.ratio))
  good : ∀ᶠ y in centres Y, Tamed 𝒰 (Y.pt y) ∧ c.Good 𝒮 ι V (Y.pt y)

namespace Input
variable {Y 𝒮 ι c} (dense : c.IsDense 𝒮 ι) (cont : Continuous ι) (d : ℕ) (b0 : 0 < b) (B : ℝ)
include dense cont b0

theorem step (ε0 : 0 < ε) : ∀ᶠ κ in 𝓝[>] 0, ∀ {I O : Type} {𝒰 : Ultrafilter I} [Local.Unbounded 𝒰] {V : ValuedPow 𝒰 1 K} [IsScaled V] {out : I → O} {z}
    {Y : Filled Γ V out z}, Input Y 𝒮 ι c → ∀ (p : Pattern k A) (s t u M : ℝ), (p.map c.far).Regular c.family d b → (∀ a, On Y.sitesᶜ (p.mark a)) → 0 ≤ s →
    s + ε * M ≤ t → t < u → p.degree + t ≤ M → M ∈ Ioc 0 B → (contacts Y).Holds (κ * M) (rk ((p.map c.far).step c.family u) - rk ((p.map c.far).step c.family s) + 5 * ε)
      fun y => (p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V (Y.pt y)) t := by
  obtain ⟨β, ⟨key, βε⟩, β0⟩ := ((((exists_problem dense cont d b0 B ε0).and (eventually_le_nhds ε0)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi 0))).exists
  let N := overshoot m (β / 2)
  filter_upwards [key N (one_le_overshoot m (half_pos β0)), self_mem_nhdsWithin] with κ key (κ0 : 0 < κ) I O 𝒰 _ V _ out z Y h p s t u M reg off s0 st tu tM M0
  obtain ⟨Q, mem, r, v, dis, fills, two, U, hU, key⟩ := key V p s t M _ reg Y.countable off s0 st tM M0
  obtain ⟨f, ⟨D, mf⟩, rank, cheap⟩ := h.cheap β β0 Q mem dis _ _ fills
  choose g mg range int using fun j => (contacts Y).exists_integral (.of_mem (Y.mul_mem (Y.const_mem (limitBoundedOperator V fun _ => v j)) mf))
  have values : ∀ᶠ x in Y.large, Proper 𝒰 Y.disc (Y.pt x) ∧ ∃ a, Q.AddsSmallColength 𝒰 N r β (Y.pt x) a ∧ Limited 𝒰 a ∧ (∀ i, Q.new * a i = a i ∧ ‖a i‖ ≤ 1 ∧ (a i).On Q.freeᶜ) ∧
      (f x).rank = (limitBoundedOperator V a).rank ∧ ∀ j, (g j x).range = (limitBoundedOperator V (v j * a ·)).val.range := by
    filter_upwards [cheap, eventually_all.2 range, Map.eventually_proper Y countable_empty] with x ⟨a, c, lim, new, e⟩ range p
    exact ⟨p.1, a, c, lim, new, congrArg rk e, fun j => by rw [range, Pi.mul_apply, limitBoundedOperator_mul V, Bop.range_mul, Bop.range_mul, e]⟩
  have pos := mul_pos κ0 M0.1; have := mul_pos ε0 M0.1
  refine ⟨_, inferInstance, _, _, (mg 0).copair (mg 1), (Y.gauss.mean.mono_ae (g := fun y => 2 * ε + rk ((p.map c.far).step c.family u) - 2 * rk (f y).val.range) ?_).trans ?_, ?_⟩
  · obtain ⟨l, key⟩ := key.exists
    filter_upwards [ae_le_centres Y h.good, Y.gauss.ae_le values] with y ⟨tame, good⟩ ⟨_, a, cheap, lim, new, rank, range⟩
    have small (j) := le_of_tendsto ((tendsto_excMod_atTop _ _).comp (tendsto_id.const_mul_atTop pos))
      ((key _ tame good).mono fun _ h => h _ a (tame.beside hU) cheap lim new j)
    have x := (excess_sup_le₂ ..).trans (add_le_add (small 0) (small 1))
    have w := rk_step_le (fun T => (good T).symm) (HaveSameType.regular (l := ()) good reg) (by linarith) tu
    rw [range_copair, range, range, ← Bop.rank, rank, exc, sup_comm]
    rw [exc] at x; linarith [rk_doubles (V := V) two lim (new · |>.1)]
  · simp only [Weight.map_sub, Weight.const_mul, Frames.List.rank, Bop.rank] at rank ⊢
    linarith [Y.gauss.mean.le_const (f := fun _ => 2 * ε + rk ((p.map c.far).step c.family u)) fun _ => le_rfl]
  have near : ∀ᶠ q in (contacts Y).filter, ∀ j,
      excMod (κ * M * q.2.1) (g j q.2.2).range ((p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V (Y.pt q.1)) t) ≤ ε := by
    refine eventually_contacts.2 ⟨U, hU, fun W sub => key.mono fun l key => ?_⟩
    filter_upwards [h.good, (iSup_le fun g => (Y.toric.tendsto_move g).mono_left Y.gauss.ae_le : centres Y ≤ Y.large) (Map.eventually_proper Y countable_empty)] with y ⟨tame, good⟩ py
    refine (key _ tame good).mono fun D key => values.mono fun x ⟨px, a, cheap, lim, new, _, range⟩ meets _ j => ?_
    rw [range]; exact key _ a ⟨tendsto_base px py.1, meets.mono fun _ => .imp_left (@sub _)⟩ cheap lim new j
  filter_upwards [near, eventually_all.2 int, (contacts Y).pos pos] with q near int θ0
  have one (j) := ((len_mono_left (le_lat_iff.2 ⟨by simp, int j⟩) _ (within_sup (lat_le_ball _))).trans (mul_excMod (g j q.2.2).range _ θ0).ge).trans
    (mul_le_mul_of_nonneg_left (near j) θ0.le)
  rw [act_copair]
  refine ⟨sup_le (int 0) (int 1), (len_sup_le _ _ _ (within_sup (sup_le (int 0) (int 1)))).trans ?_⟩
  linarith [one 0, one 1, mul_pos ε0 θ0, mul_le_mul_of_nonneg_right (rk_mono ((p.map c.far).step_mono c.family (show s ≤ u by linarith))) θ0.le]

theorem value (η0 : 0 < η) (ε0 : 0 < ε) : ∀ᶠ κ in 𝓝[>] 0, ∀ {I O : Type} {𝒰 : Ultrafilter I} [Local.Unbounded 𝒰] {V : ValuedPow 𝒰 1 K} [IsScaled V] {out : I → O} {z}
    {Y : Filled Γ V out z}, Input Y 𝒮 ι c → ∀ (p : Pattern k A) (M : ℝ), (p.map c.far).Regular c.family d b → η * M ≤ p.slack →
    p.degree + p.slack ≤ M → M ≤ B → (contacts Y).Holds (κ * M) ε fun y => (p.map ((V.diag one_pos).comp c.const)).value (c.value 𝒮 ι V (Y.pt y)) := by
  obtain ⟨N, N0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).eventually_lt_const ε0)).exists
  have := NeZero.of_pos N0
  obtain ⟨δ, δ0, δε⟩ := exists_pos_mul_lt (sub_pos.2 small) (N * 7)
  obtain ⟨n, big⟩ := exists_lt_nsmul δ0 1
  have n0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; norm_num at big)
  filter_upwards [step (Γ := Γ) dense cont d b0 B (ε := min δ (η / (2 * n) / N)) (by positivity), self_mem_nhdsWithin] with κ key (κ0 : 0 < κ) I O 𝒰 _ V _ out z Y h p M reg lo hi MB
  replace key := key h
  wlog off : ∀ a, On Y.sitesᶜ (p.mark a) generalizing p with H
  · obtain ⟨R, -, cr, -, -, mark, -⟩ := p.apart
    obtain ⟨g, far⟩ := Site.exists_disjoint cr Y.countable
    convert (H (p.move g) (Map.map_move p g c.far ▸ reg.move g) lo hi fun i => On.mono (On.image (mark i) g) far.subset_compl_left).perm g⁻¹ using 2
    rw [Map.map_move, ← Pattern.perm_value]; simp
  have s0 := p.slack_pos
  have M0 : 0 < M := by linarith [p.degree_pos]
  have pos := mul_pos κ0 M0
  have slot (i : Fin N) : ∃ τ ∈ Icc (0 : ℝ) 1, (contacts Y).Holds (κ * M) (6 * δ)
      fun y => (p.map ((V.diag one_pos).comp c.const)).step (c.value 𝒮 ι V (Y.pt y)) (p.slack * ((i + τ) / N)) := by
    obtain ⟨x, x0, x1, jump⟩ := exists_jump_le (fun x => rk ((p.map c.far).step c.family (p.slack * ((i + x / (2 * n)) / N)))) (n := n) (ε := δ)
      (((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)).trans_lt (by simpa using big))
    have le : (x + 1) / (2 * n) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    refine ⟨_, ⟨by positivity, le⟩, (key p (p.slack * ((i + x / (2 * n)) / N)) _ (p.slack * ((i + (x + 1 + 1) / (2 * n)) / N)) M reg off (by positivity) ?_
      (by gcongr _ * ((_ + ?_ / _) / _); exact lt_add_one _) ?_ ⟨M0, MB⟩).mono pos (by grw [min_le_left]; linarith)⟩
    · grw [min_le_right, div_mul_eq_mul_div, div_mul_eq_mul_div, lo]; exact Eq.le (by ring)
    · grw [le, ← hi, mul_le_of_le_one_right s0.le (div_le_one_of_le₀ (mod_cast i.2) (by simp))]
  choose τ box slot using slot
  refine (Approach.Holds.finsetSup .univ fun i => (slot i).inf (η := 7 * δ) pos (by linarith) (.const ((p.map ((V.diag one_pos).comp c.const)).slots N i))).near
    (δ := 4 / N) pos (fun y => ?_) (by rw [Finset.card_fin]; linarith)
  simpa only [Maass.Partition.mix, Lin.Sub.pow_unit] using (p.map ((V.diag one_pos).comp c.const)).dist_mix_of_le (x := c.value 𝒮 ι V (Y.pt y))
    (fun i : Fin N => Pattern.off_step _ _ (p.slack * ((i + τ i) / N))) (fun i => Pattern.step_mono _ _ (by grw [Pattern.map_slack, (box i).2, one_le_two]))
    fun i => Pattern.step_mono _ _ (by grw [Pattern.map_slack, ← (box i).1, add_zero])

end SteinbergForms.Local.Slow.Input
