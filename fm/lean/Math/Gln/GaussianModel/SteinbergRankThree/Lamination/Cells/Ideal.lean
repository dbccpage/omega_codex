import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Kernel
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Weight
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Division
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.Schwarz

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Function Set Cuts
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ψ : Gt → ℝ} {𝕜 : Coef} {x : Point} {w : ℝ}

theorem taylorPoly_eq_zero_of_gap {R n y f} {B : ℝ≥0} (r : y ∈ region Hs R) (m : f ∈ Sec 𝕜 (region Hs R) fun z => B * gap y z ^ n) :
    taylorPoly n y f = 0 := taylorPoly_eq_zero.2 <| m.1.zeroAt_iff.2 ⟨B, 1, fun z e _ => m.2 z <| mem_region_iff_height.2 <| by
  grw [height_le_spread y, e, one_mul, mem_region_iff_height.1 r]⟩

theorem exists_le_prod_gap (F : Finset Hs) : ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ 𝕜 R B (n : Hs → ℕ), ∀ f ∈ Sec 𝕜 (region Hs R) fun _ => B,
    (∀ y ∈ region Hs R, taylorPoly (n y) y f = 0) → ∀ z ∈ region Hs R, ‖f z‖₊ ≤ B * ∏ y ∈ F, (C * gap y z) ^ n y := by
  classical
  obtain ⟨C₀, o, near⟩ := schwarz_near
  obtain ⟨C, big, far⟩ := ((eventually_ge_atTop C₀).and (F.eventually_all.2 fun y _ => F.eventually_all.2 fun z _ => eventually_ge_atTop (gap y z)⁻¹)).exists
  refine ⟨C, o.trans big, fun 𝕜 R B n f m e z r => ?_⟩
  by_cases! h : ∀ y ∈ F, 1 ≤ C * gap y z
  · exact le_mul_of_le_of_one_le (m.2 z r) (Finset.one_le_prod fun y a => one_le_pow₀ (h y a))
  obtain ⟨y, a, l⟩ := h
  obtain ⟨s, near⟩ := near y z (by grw [big, l])
  have same {y z} (s : spread y z = 1) (r : y ∈ region Hs R) : z ∈ region Hs R := mem_region_iff_height.2 <| by
    grw [height_le_spread y, s, one_mul, mem_region_iff_height.1 r]
  have r := same ((spread_comm ..).trans s) r
  grw [near 𝕜 f _ B m.1 (taylorPoly_eq_zero.1 (e y r)) fun z s _ => m.2 z (same s r), big, ← F.mul_prod_erase _ a]
  refine mul_le_mul_right (le_mul_of_one_le_right' (Finset.one_le_prod fun v b => one_le_pow₀ ?_)) _
  have := (inv_le_iff_one_le_mul₀ (pos_of_ne_zero (mt gap_eq_zero.1 (F.ne_of_mem_erase b)))).1 (far v (F.mem_of_mem_erase b) y a)
  grw [gap_triangle v z, mul_max, gap_comm z, le_max_iff] at this
  exact this.resolve_right l.not_ge

theorem exists_null_jets (F : Finset Hs) (has : ∀ y ∈ F, 𝕜.Has y) (t : Hs → ℝ) {f : σ → Hs → Cl} (fn : ∀ i, IsFn 𝕜 (f i)) (m : IsMult f)
    (e : ∀ y ∈ F, IsNull fun i => taylorPoly (expo (t y) i) y (f i)) :
    ∃ g : σ → Hs → Cl, (∀ i, IsFn 𝕜 (g i)) ∧ IsNull g ∧ ∀ y ∈ F, ∀ i, taylorPoly (expo (t y) i) y (f i - g i) = 0 := by
  have a : IsFn 𝕜 fun z : Unit → Hs => z () := isFn_apply ()
  have b : IsFn 𝕜 fun (z : Hs) (_ : Unit) => z := isFn_pi fun _ => isFn_id
  have h (y : F) := isGraph_const (has y y.2) ()
  obtain ⟨g, -, n, k⟩ := exists_vanishing h (fun y => .expo (t y)) .univ (fun y _ z _ ne => by
      obtain ⟨v, d⟩ := ne_iff.1 (coord_injective.ne (Subtype.coe_injective.ne ne))
      let e : Fn 𝕜 (Unit → Hs) := ⟨fun p => (coord (p ()) v - coord z.1 v) / (coord y.1 v - coord z.1 v),
        mem_Fn.2 ((((isFn_coord v).comp a).sub (isFn_const (has z z.2 v))).div (isFn_const (inv_mem (sub_mem (has y y.2 v) (has z z.2 v)))))⟩
      exact Ideal.isCoprime_iff_exists.2 ⟨1 - e, IsGraph.mem_ideal _ (by simp [e, sub_ne_zero.2 d]), e, IsGraph.mem_ideal _ (by simp [e]), by simp⟩)
    (fun i => ⟨_, mem_Fn.2 ((fn i).comp a)⟩) (m.comp a) fun y _ => by unfold taylorAlong; simpa using (e y y.2).comp a
  refine ⟨_, fun i => (mem_Fn.1 (g i).2).comp b, n.comp b, fun y o i => funext fun z => ?_⟩
  have := congrArg (·.1 fun _ => z) ((h _).tay_eq_zero.2 (k ⟨y, o⟩ (by simp) i))
  rw [IsGraph.coe_tay] at this
  have e (y : Hs) : update (fun _ => z) () y = fun _ => y := funext fun _ => update_self ..
  simpa [taylorAlong, e, Pi.sub_def] using this

namespace IsSimple

theorem exists_le_cellWeight (h : IsSimple ψ) (x) {Z : Set G} (c : IsCompact Z) (R) : ∃ t, ∀ᶠ i : σ in σ.𝒰, ∀ g ∈ Z, ∀ 𝕜 B,
    ∀ f ∈ Sec 𝕜 (region Hs R) fun _ => B, (∀ y ∈ region Hs R, taylorPoly (expo (thickness x ψ (place g y)) i) y f = 0) →
      ∀ z ∈ region Hs R, ‖f z‖₊ ≤ B * size t i * cellWeight x ψ i g z := by
  obtain ⟨F, -, e⟩ := h.exists_points (σ := σ) x c R
  obtain ⟨C, o, k⟩ := exists_le_prod_gap F
  obtain ⟨s, top⟩ := (h.finite.insert 0).bddAbove
  refine (((IsCount.expo s).mul_const F.card).pow_le_size (σ := σ) C).imp fun t l => ?_
  filter_upwards [l, (h.finite.insert 0).eventually_all.2 fun _ m => scaledExponent_mono (top m)] with i l top g m 𝕜 B f b v z r
  grw [k 𝕜 R B _ f b v z r, e F le_rfl i g m z r, ← l, mul_assoc, pow_mul, Finset.pow_card_mul_prod]
  gcongr _ * ∏ _ ∈ _, ?_ with y
  grw [mul_pow, pow_le_pow_right₀ o (top _ (h.thickness_mem ..))]

theorem isSchwarz (h : IsSimple ψ) (x) : IsSchwarz (cellWeight (σ := σ) x ψ) :=
  ⟨h.isWeight x, .of_forall fun 𝕜 R g => (h.exists_le_cellWeight x isCompact_singleton R).imp fun _ k => k.mono fun i k B ε f m b =>
    k g rfl 𝕜 ε f ⟨m.1, b⟩ fun y r => taylorPoly_eq_zero_of_gap r (Sec_mono le_rfl (fun z _ => mul_le_mul_right (h.cellWeight_le x i g y z) B) m)⟩

end IsSimple

namespace Cuts

variable {L : Cuts K Hs G} {s : L.Fun}

theorem Le.mem_cellKer {ρ} (l : L.Le s fun i g z => ρ i g z * cellWeight x ψ i g z) (w : IsWeight ρ) (h : IsSimple ψ) : s ∈ L.cellKer x ψ := by
  refine (mem_cellKer_iff_thickness h).2 fun y t Z m k => ?_
  have o := isOper_taylorPoly (σ := σ) (.expo t) y
  rw [jetsOn_apply, only_app Z o]
  refine Le.eq_zero <| (l.only m fun R => ?_).app (w.mul ((IsWeight.of_bounded fun _ => ⟨1, fun z _ => gap_le_one y z⟩).power (.expo t))) o
    (.of_forall fun 𝕜 _ _ _ => ?_)
  · filter_upwards [(h.finite.insert 0).eventually_all.2 fun r _ => eventually_imp_distrib_left.2 (scaledExponent_mono (σ := σ) (s := t) (t := r))] with i e g p z _
    grw [h.cellWeight_le x i g y, pow_le_pow_right_of_le_one' (gap_le_one ..) (e _ (h.thickness_mem ..) (k g p.1))]
  obtain ⟨R, r⟩ := exists_region y
  obtain ⟨c, l⟩ := (w.eventually_le R L.bounded).exists
  refine ⟨R, l.mono fun i l g p f q z _ => ?_⟩
  simp [taylorPoly_eq_zero_of_gap r (Sec_mono le_rfl (fun z m => mul_le_mul_left (l g (subset_closure p) z m) _) q)]

theorem exists_le_cellWeight (e : L.only .univ s = s) (m : s ∈ L.cellKer x ψ) (h : IsSimple ψ) :
    ∃ c, L.Le s fun i g z => stair c i g z * cellWeight x ψ i g z := by
  obtain ⟨B, l⟩ := exists_le e
  have w := (isMetric_stair (σ := σ) (H := G) (P := Hs) B).1
  choose c k using h.exists_le_cellWeight (σ := σ) x L.bounded
  choose d u using fun R => (w.eventually_le R L.bounded).exists
  refine ⟨d + c, (transfer (α := Unit) (s := fun _ : Unit => s) (fun _ => .var ()) (fun _ => .var ()) (fun _ => w)
    (fun _ : Unit => (isMetric_stair (d + c)).1.mul (h.isWeight x)) (fun _ => l) ?_).elim fun s' p => by simpa only [p.2 ()] using p.1 ()⟩
  filter_upwards [eventually_has_cellPoints x] with 𝕜 has
  have F := finite_cellPoints x h.compact L.bounded
  have V := h.finite.insert 0
  have M (y t) : MeasurableSet {g | thickness x ψ (place g y) = t} := (h.isStep_thickness x y).measurableSet {t}
  have N (y) (o : 𝕜.Has y) (t) := (((Models.var (L := L) ()).app (isOper_taylorPoly (.expo t) y)).only (M y t)).null_over (𝕜 := 𝕜) (s := fun _ => s)
    (ρ := fun _ => stair B) ((mem_cellKer_iff_thickness h).1 m y t _ (M y t) fun _ e => Eq.ge e) (.of_forall fun i g f p => by
      split_ifs; exacts [(isLinear_taylorPoly o _).isFn (p _), isFn_zero])
  replace has (R y) (m : y ∈ (F R).toFinset) : 𝕜.Has y := ((F R).mem_toFinset.1 m).2.elim fun _ m => has _ _ _ m.2
  filter_upwards [shadow_obeys .., eventually_countable_forall.2 fun R => (F R).toFinset.eventually_all.2 fun y m =>
    V.eventually_all.2 fun t _ => N y (has R y m) t] with v ⟨win, fn, bound⟩ N _ R r ε p
  replace win (i) := subset_closure (win i)
  choose t t₁ t₂ using fun y => (σ.𝒰.eventually_exists_mem_iff (P := fun t i => thickness x ψ (place (v.g i) y) = t) V).1
    (.of_forall fun i => ⟨_, h.thickness_mem .., rfl⟩)
  obtain ⟨g, o, null, jet⟩ := exists_null_jets _ (has R) t (fn · ())
    ⟨⟨𝕜, .of_forall (fn · ())⟩, fun R => ⟨d R, by filter_upwards [u R, bound () R] with i l q z m using (q.2 z m).trans (l _ (win i) z m)⟩⟩
    fun y m => (N R y m _ (t₁ y)).congr ((t₂ y).mono fun i e => by simp [e])
  filter_upwards [null R r, (F R).eventually_all.2 fun y _ => t₂ y,
    (finite_Iic R).eventually_all.2 fun R _ => (k R).and ((u R).and ((bound () R).and (null R (d R))))] with i null t₂ q
  refine ⟨fun _ => v.f i () - g i, fun _ => ⟨(fn i ()).sub (o i), fun z m => le_mul_of_one_le_of_le (by simpa using p.le) ?_⟩,
    fun _ _ z m => by simpa using null z m⟩
  obtain ⟨k, u, b, q⟩ := q _ (level_le.2 m)
  simp only [stair, Pi.add_apply, size_add]
  refine k _ (win i) 𝕜 _ _ (sub_mem (Sec_mono le_rfl (u _ (win i)) b) ⟨o i, q⟩) (fun y r => ?_) z (level_le.1 le_rfl)
  by_cases n : thickness x ψ (place (v.g i) y) = 0
  · simp [n]
  obtain ⟨u, a, b⟩ := h.exists_thickness n
  have : y ∈ (F R).toFinset := (F R).mem_toFinset.2 ⟨region_mono (level_le.2 m) r, _, win i, u, subset_closure (b.trans_ne n), a⟩
  rw [t₂ y ((F R).mem_toFinset.1 this), jet y this]

end Cuts

theorem Label.T_cellWeight (L : Label K Hs Γ G) (_ : 0 ≤ w) (h : IsSimple ψ) (x) :
    L.T (canonical w) (metric w * cellWeight x ψ) = L.sections (canonical w) ⊓ L.cellKer x ψ := by
  have m := isMetric_metric (σ := σ) w
  have e := (h.isSchwarz x).mul_left m
  refine le_antisymm (fun s p => ?_) fun s ⟨p, q⟩ => ?_
  · obtain ⟨p, t, l⟩ := (mem_T e.1).1 p
    simp only [Pi.mul_apply, ← mul_assoc] at l
    exact ⟨p, l.mem_cellKer ((IsMetric.size t).mul m).1 h⟩
  obtain ⟨c, l⟩ := Cuts.exists_le_cellWeight (mem_sections.1 p).1 q h
  exact mem_T_of_schwarz p e (keeps_cellWeight w x ψ) ((isMetric_stair c).div m) (l.trans fun i g z => by simp [← mul_assoc, (metric_pos ..).ne'])

end SteinbergRankThree.Lam
