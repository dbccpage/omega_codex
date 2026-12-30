import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ConvergentSequences
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ClosedSubspaces

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Finset Stage Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W}
  {g o t : Point} {I J I' J' : W.Part} {q : ℕ} {e A : ℝ} {τ : ι → Transport.Test H} {u : W.Endo t}

open Product

theorem Product.gap_spans (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (o t) : gap (g + o + t) (𝒟.span (o + t) I) (𝒟.span t (𝒟.span o I)) = 0 := by
  rw [Family.span.eq_def 𝒟 o, 𝒟.span_sup, 𝒟.span_bot, Family.span.eq_def 𝒟 t, sup_right_idem, add_assoc]
  exact gap_eq_zero.2 ⟨Sits.sup (h.span_span fine o t).le (.of_le le_rfl), .of_le (sup_le_sup_right (span_span o t I) _)⟩

theorem Product.under_fault {x : F.Axis} {C D N} (R : 𝒟.Reg x 1 C D) (h : 𝒟.Def g I) (a : ∀ e, Tends (g + e) N (𝒟.span e I)) {θ t : ℚ≥0} (p : 0 < θ)
    (l : t + (x.r + 1) * θ ≤ 1) : Under (fun k => fault (W.vertex x θ) (g + x.i.by t) (N k) ⊤) (|D θ| * ((x.r + 2) * (|C| * 𝒟.kernel g (x.i.by 1) I ⊤))) := by
  let f k (j : ℕ) := gap (g + x.i.by (t + j * θ)) (.principal (N k)) (𝒟.span (x.i.by (t + j * θ)) I)
  have z k j : 0 ≤ f k j := gap_nonneg ..
  have top e : gap (g + e) (.principal ⊤) (𝒟.span e ⊤) = 0 := by
    rw [Order.Ideal.principal_top]; exact gap_eq_zero.2 ⟨(sits_top h.has.pos e).mono le_rfl le_sup_left, .of_le le_top⟩
  have main k := R.fault (N := ⊤) (A := N k) (η := ∑ j ∈ .range (x.r + 2), f k j) h (.top h.has) le_top p l fun j m =>
    add_le_of_le_of_nonpos (single_le_sum (f := f k) (fun j _ => z k j) (mem_range_succ_iff.2 m)) (top _).le
  have irr := (range (x.r + 2)).sum_le_card_nsmul _ _ fun (j : ℕ) m => R.irr_le (t := t + j * θ) h (.top h.has) le_top
    (l.trans' (by gcongr; exact mod_cast mem_range_succ_iff.1 m))
  refine (((Under.const _).add (.sum (f := fun j k => f k j) fun _ _ => .of_tendsto (a _))).mul (abs_nonneg (D θ))).mono (fun k => (main k).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (sum_nonneg fun _ _ => R.nonneg ..) (sum_nonneg fun j _ => z k j)))) ?_
  rw [sum_const_zero, add_zero]
  exact mul_le_mul_of_nonneg_left (irr.trans_eq (by rw [Family.kernel_top, card_range, nsmul_eq_mul, add_zero]; push_cast; rfl)) (abs_nonneg _)

variable [NeZero d] {U : Setup F}

theorem Frame.gridErrorConstant_nonneg (F : Frame ι X H) (q) : 0 ≤ F.gridErrorConstant q := by unfold gridErrorConstant; positivity

theorem Setup.gridKernelConstant_nonneg (U : Setup F) (q) : 0 ≤ U.gridKernelConstant q := by unfold gridKernelConstant; positivity

theorem Stage.Part.spanIrregularity_nonneg (h : W.plain.Def g I) (q) : 0 ≤ I.spanIrregularity q g := ge_of_tendsto' ((trend h (Family.isFine_plain W)).flaws _) fun _ => Stage.quotientIrregularity_nonneg

theorem Stage.Part.test_sum {κ : Type} {s : Finset κ} {τ : κ → ι → Transport.Test H} {A : κ → ℝ} (h : W.plain.Def g I) (b : ∀ j ∈ s, F.Bounds (grid q 1 1 1) (τ j) (A j))
    (c : κ → ℝ) : I.test (∑ j ∈ s, c j • τ j) q g = ∑ j ∈ s, c j * I.test (τ j) q g :=
  ((tendsto_finsetSum s fun j m => ((trend h (Family.isFine_plain W)).tendsto_test_limUnder (b j m)).const_mul (c j)).congr fun _ => (Frame.Bounds.test_sum b c g _).symm).limUnder_eq

namespace Family.Suits

variable (s : 𝒟.Suits U q) (one : 1 ≤ g .slow)
include s one

theorem defect_le_of_isShut (h : 𝒟.HasSmallQuotientKernels g q I e e) : I.spanIrregularity q g ≤ U.gridKernelConstant q * e := by
  have z : 0 ≤ e := (𝒟.kernel_nonneg ..).trans (h.second 0 q.zero_le)
  have a := approx_spec (s.fine.plain h.isDef)
  have key {x} (m : x ∈ [F.first, F.second]) {o} {r t θ : ℚ≥0} (flat : o .slow = 0) (n : x.i.by 1 .slow = 0) (small : 𝒟.kernel (g + o) (x.i.by 1) (𝒟.span o I) ⊤ ≤ 3 * (d + 1) * e)
      (le : r ≤ 1) (p : 0 < θ) (l : t + (x.r + 1) * θ ≤ 1) {G} (row : g + Dir.slow.by r + o + x.i.by t = G) :
      Under (fun k => fault (W.vertex x θ) G (approx g I k) ⊤) (|U.D x.r 1 θ| * ((x.r + 2) * (|U.C 1| * (6 * (d + 1)))) * e) := by
    obtain ⟨R⟩ := (s.reg x m).reg one_pos le_rfl
    have k := s.fine.slow r h.isDef
    subst row
    refine (under_fault R (k.span s.fine flat) (fun t => Tends.congr (by rw [add_assoc _ o]; exact a.tends_span h.isDef s.fine r _) (gap_spans k s.fine o t)) p l).mono (fun _ => le_rfl) ?_
    rw [add_right_comm, (h.isDef.span s.fine flat).kernel_slow (.top (h.isDef.has.add o)) s.fine n]
    simp only [mul_assoc]; gcongr _ * (_ * (_ * ?_))
    exact (Steps.ratio_le (le_add_right (le.trans one)) (𝒟.kernel_nonneg ..)).trans (by linarith)
  refine Under.le ?_ ((trend h.isDef s.fine).flaws _)
  simp only [fun k => defect_eq_sum_fault_of_isTame (a.tame k), Setup.gridKernelConstant, sum_mul, sum_filter]
  refine .sum fun o m => .sum fun j _ => ?_
  obtain ⟨i, li, b, lb, r, lr, rfl⟩ := mem_box m
  have wide := s.wide; rw [F.span_grid s.wide.pos] at wide
  have pos : (0 : ℚ≥0) < q := mod_cast s.wide.pos
  split_ifs with n; swap; exact (Under.const 0).mono (fun _ => le_rfl) (by positivity)
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  · refine key (x := F.first) (.head _) (r := r / q) (t := i / q) (grid_flat q 0 b) (by simp) ((inv_mul_le_iff₀ (by positivity)).1 ((h.first b (by omega)).kernel_le s.fine (by simp)
      (h.isDef.span s.fine (grid_flat ..)) (.top (h.isDef.has.add _)) le_top (by positivity))) (tick_le (by omega)) (pos_of_ne_zero n) ?_ (by simp [grid]; abel)
    refine le_of_eq_of_le ?_ (tick_le (a := i + (F.r₁ + 1)) (q := q) (by omega)); simp [grid, Frame.axis]; ring
  · refine key (x := F.second) (.tail _ (.head _)) (r := r / q) (t := b / (2 * q)) (grid_flat q i 0) (by simp)
      ((h.second i (by omega)).trans (le_mul_of_one_le_left z (by linarith [d.cast_nonneg (α := ℝ)]))) (tick_le (by omega)) (pos_of_ne_zero n) ?_ (by simp [grid]; abel)
    refine le_of_eq_of_le ?_ (tick_le (a := b + (F.r₂ + 1)) (q := 2 * q) (by omega)); simp [grid, Frame.axis]; ring
  · simp [grid, Frame.axis] at n
  · exact (Under.const 0).mono (fun k => ((fault_top ..).trans (a.slow k _ _)).le) (by positivity)

theorem spanIrregularity_bot (has : 𝒟.Has g) : 𝒟.bot.spanIrregularity q g = 0 := by
  have key {x} (m : x ∈ [F.first, F.second]) (o) : 𝒟.Lasts x.i (3 * (d + 1))⁻¹ (g + o) (𝒟.span o 𝒟.bot) ⊤ 0 := fun N n _ _ => by
    rw [span_bot, span_bot, inv_mul_le_iff₀ (by positivity)]
    linarith [((s.reg x m).slopes n).1, excess_nonneg₃ (g + o) N 𝒟.bot]
  refine le_antisymm (mul_zero (U.gridKernelConstant q) ▸ s.defect_le_of_isShut one ⟨.bot has, fun _ _ => key (.head _) _, fun a _ => nonpos_of_mul_nonpos_right (a := (3 * (d + 1) : ℝ)⁻¹) ?_ (by positivity)⟩)
    (Part.spanIrregularity_nonneg (s.fine.plain (.bot has)) q)
  exact (key (x := F.second) (.tail _ (.head _)) _).kernel_le s.fine (by simp) ((Def.bot has).span s.fine (grid_flat q a 0)) (.top (has.add _)) le_top (by positivity)

theorem spanIrregularity_le_add_of_gap_le (a : 𝒟.Def g I) (b : 𝒟.Def g J) (near : OnGrid q fun o => gap (g + o) (𝒟.span o I) (𝒟.span o J) ≤ e) : J.spanIrregularity q g ≤ I.spanIrregularity q g + F.gridErrorConstant q * e :=
  have a := trend a s.fine; have b := trend b s.fine
  (a.under b s.wide one near).bound (b.flaws _) (a.flaws _) fun k => defect_le_add_far (b.tame k) ..

variable (bounds : F.Bounds (grid q 1 1 1) τ A)
include bounds

theorem test_near (a : 𝒟.Def g I) (b : 𝒟.Def g J) (near : OnGrid q fun o => gap (g + o) (𝒟.span o I) (𝒟.span o J) ≤ e) :
    |I.test τ q g - J.test τ q g| ≤ F.cost (grid q 1 1 1) * A * (I.spanIrregularity q g + J.spanIrregularity q g + F.gridErrorConstant q * e) :=
  have a := trend a s.fine; have b := trend b s.fine
  (a.under b s.wide one near).bound_mul (cost_errorConstant_mul_nonneg bounds) ((a.tendsto_test_limUnder bounds).sub (b.tendsto_test_limUnder bounds)).abs ((a.flaws _).add (b.flaws _)) fun _ =>
    (bounds.near ..).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (apart_le_far ..)) (cost_errorConstant_mul_nonneg bounds))

set_option linter.unusedSectionVars false in
theorem test_module (h : 𝒟.Def g I) (Z : W.Sub) : letI w := grid q 1 1 1
    |I.test τ q g - test τ w g Z| ≤ F.cost (grid q 1 1 1) * A * (I.spanIrregularity q g + quotientIrregularity w g Z + ∑ o ∈ F.wideBox w, gap (g + o) (𝒟.span o I) ↓Z) :=
  have a := trend h s.fine
  have k o : Tends (g + o) (approx g I) (𝒟.span o I) := by simpa using (approx_spec (s.fine.plain h)).tends_span h s.fine 0 o
  (Under.sum fun o _ => (k o).under (A := fun _ => Z) (J := ↓Z) (by simp [Tends])).bound_mul (cost_errorConstant_mul_nonneg bounds) ((a.tendsto_test_limUnder bounds).sub_const _).abs ((a.flaws _).add_const _)
    fun _ => bounds.near ..

end Family.Suits

structure Product.Pairs (𝒟 : Family W) (q : ℕ) (u : W.Endo t) (g : Point) (I J I' J' : W.Part) (e : ℝ) : Prop where
  fine : 𝒟.IsFine
  wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q
  one : 1 ≤ g .slow
  flat : t .slow = 0
  isDef : 𝒟.Def g I ∧ 𝒟.Def g J ∧ 𝒟.Def (g + t) I' ∧ 𝒟.Def (g + t) J'
  into : OnGrid q fun o => gap (g + o) (𝒟.span o I) (𝒟.span o J ⊓ u.comap (𝒟.span o I')) ≤ e
  onto : OnGrid q fun o => gap (g + t + o) (𝒟.span o J') (u.map (𝒟.span o J) ⊔ 𝒟.span o I') ≤ e

namespace Product.Pairs

theorem of_compl (fine : 𝒟.IsFine) (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (one : 1 ≤ g .slow) (isDef : 𝒟.Def g I ∧ 𝒟.Def g J ∧ 𝒟.Def g I' ∧ 𝒟.Def g J')
    (near : OnGrid q fun o => gap (g + o) (𝒟.span o I) (𝒟.span o J ⊓ 𝒟.span o I') ≤ e ∧ gap (g + o) (𝒟.span o J') (𝒟.span o J ⊔ 𝒟.span o I') ≤ e) :
    Pairs 𝒟 q (Scalar.one W).endo g I J I' J' e := by
  refine ⟨fine, wide, one, rfl, ?_, ?_, ?_⟩ <;> simp only [add_zero, Deform.map_one, Deform.comap_one]
  exacts [isDef, fun a k b l => (near a k b l).1, fun a k b l => (near a k b l).2]

theorem convergesAtTwists_approx_span (h : Pairs 𝒟 q u g I J I' J' e) : ConvergesAtTwists g (approx g I) (𝒟.span · I) ∧ ConvergesAtTwists g (approx g J) (𝒟.span · J) ∧
    ConvergesAtTwists (g + t) (approx (g + t) I') (𝒟.span · I') ∧ ConvergesAtTwists (g + t) (approx (g + t) J') (𝒟.span · J') :=
  let ⟨a, b, a', b'⟩ := h.isDef; ⟨trend a h.fine, trend b h.fine, trend a' h.fine, trend b' h.fine⟩

theorem irregularity_extension_le (h : Pairs 𝒟 q u g I J I' J' e) (sharp : u.shift = F.deg t) : J'.spanIrregularity q (g + t) ≤ I'.spanIrregularity q (g + t) + J.spanIrregularity q g + I.spanIrregularity q g + 2 * (F.gridErrorConstant q * e) := by
  obtain ⟨a, b, a', b'⟩ := h.convergesAtTwists_approx_span
  have ker := b.inf (a'.pull a.pos u h.flat)
  rw [two_mul]
  refine ((a.under ker h.wide h.one h.into).add (b'.under ((b.push u h.flat).sup a') h.wide (le_add_right h.one) h.onto)).bound (b'.flaws _)
    (((a'.flaws _).add (b.flaws _)).add (a.flaws _)) fun k => ?_
  linarith [b.irregularity_push_sup_le a' sharp h.flat (grid q 1 1 1) k, defect_le_add_far (ker.tame k) (grid q 1 1 1) (approx g I k),
    (defect_le_add_far (b'.tame k) (grid q 1 1 1) (u.push (approx g J k) ⊔ approx (g + t) I' k)).trans_eq (congrArg _ (far_comm ..))]

theorem spanIrregularity_add_le_of_pairs (h : Pairs 𝒟 q (Scalar.one W).endo g I J I' J' e) : J.spanIrregularity q g + I'.spanIrregularity q g ≤ I.spanIrregularity q g + J'.spanIrregularity q g + 2 * (F.gridErrorConstant q * e) := by
  obtain ⟨a, b, a', b'⟩ := h.convergesAtTwists_approx_span
  have into := h.into; have onto := h.onto
  simp only [add_zero, Deform.map_one, Deform.comap_one] at a' b' into onto
  rw [two_mul]
  refine ((a.under (b.inf a') h.wide h.one into).add (b'.under (b.sup a') h.wide h.one onto)).bound ((b.flaws _).add (a'.flaws _)) ((a.flaws _).add (b'.flaws _)) fun k => ?_
  linarith [b.irregularity_supermodular a' (grid q 1 1 1) k, defect_le_add_far ((b.inf a').tame k) (grid q 1 1 1) (approx g I k), defect_le_add_far ((b.sup a').tame k) (grid q 1 1 1) (approx g J' k)]

theorem test_le (h : Pairs 𝒟 q u g I J I' J' e) (bounds : F.Bounds (grid q 1 1 1) τ A) {y} (l : I.spanIrregularity q g + J.spanIrregularity q g + I'.spanIrregularity q (g + t) + J'.spanIrregularity q (g + t) + 2 * (F.gridErrorConstant q * e) ≤ y) :
    |J'.test τ q (g + t) - I'.test τ q (g + t) - (J.test τ q g - I.test τ q g)| ≤ F.cost (grid q 1 1 1) * A * y := by
  obtain ⟨a, b, a', b'⟩ := h.convergesAtTwists_approx_span
  rw [two_mul] at l
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l (cost_errorConstant_mul_nonneg bounds))
  refine ((a.under (b.inf (a'.pull a.pos u h.flat)) h.wide h.one h.into).add (b'.under ((b.push u h.flat).sup a') h.wide (le_add_right h.one) h.onto)).bound_mul (cost_errorConstant_mul_nonneg bounds)
    (((b'.tendsto_test_limUnder bounds).sub (a'.tendsto_test_limUnder bounds)).sub ((b.tendsto_test_limUnder bounds).sub (a.tendsto_test_limUnder bounds))).abs ((((a.flaws _).add (b.flaws _)).add (a'.flaws _)).add (b'.flaws _)) fun k => ?_
  exact (bounds.map u a.pos fun o _ => ⟨a.tame k o, b.tame k o, a'.tame k o, b'.tame k o⟩).trans (mul_le_mul_of_nonneg_left
    ((add_assoc ..).trans_le (add_le_add le_rfl (add_le_add (apart_le_far ..) (apart_le_far ..)))) (cost_errorConstant_mul_nonneg bounds))

end Product.Pairs

end FormsAsCovers.Summit.Products.Lat
