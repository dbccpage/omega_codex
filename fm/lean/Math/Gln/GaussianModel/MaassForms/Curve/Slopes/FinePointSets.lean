import Gln.GaussianModel.MaassForms.Curve.MarkedSections
import Gln.GaussianModel.MaassForms.Curve.Values

noncomputable section

namespace Maass.Slopes

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {M N : Marking Ω G P ι} {R S X Y : Ω.Sub ι} {a ε : ℝ}

theorem le_marks : S ≤ T.marks M ↔ S ≤ (T.K 0).pow ι ∧ ∀ m ∈ M, S ≤ T.mark m.1 m.2 := by simp only [Frame.marks, le_inf_iff, le_iInf_iff]

theorem marks_le : T.marks M ≤ (T.K 0).pow ι := inf_le_left

theorem marks_union : T.marks (M ∪ N) = T.marks M ⊓ T.marks N := by rw [Frame.marks, iInf_union, inf_inf_distrib_left]; rfl

theorem marking_empty : v.IsMarking (∅ : Marking Ω G P ι) := ⟨Set.finite_empty, nofun, nofun⟩

theorem marking_union (k : v.IsMarking M) (n : v.IsMarking N) : v.IsMarking (M ∪ N) :=
  ⟨k.finite.union n.finite, fun m => Or.rec (k.div m) (n.div m), fun m => Or.rec (k.const m) (n.const m)⟩

theorem const_marks (m : T ∈ v.frames) (k : v.IsMarking M) : v.const (T.marks M) := by
  obtain ⟨s, rfl⟩ := k.finite.exists_finset_coe
  have z := v.const_K_zero m
  have : v.const ((T.K 0).pow ι ⊓ s.inf fun m => T.mark m.1 m.2) := v.const.inf (v.const.pow z) <| v.const.finsetInf fun p h =>
    v.const.sup (v.const.pow (v.const_K m (k.div p h))) (v.const.inf (k.const p h) (v.const.pow z))
  rwa [Finset.inf_eq_iInf] at this

theorem exists_off (k : v.IsMarking M) (X : Ω.Sub ι) (Y : Ω.Sub κ) (w : ℝ) :
    ∃ T ∈ v.frames, T.width = w ∧ On T.sitesᶜ X ∧ On T.sitesᶜ Y ∧ ∀ m ∈ M, On T.sitesᶜ m.2 := by
  obtain ⟨R, c, x, y, m⟩ := Site.exists_large ((eventually_on X).and ((eventually_on Y).and (k.finite.eventually_all.2 fun m _ => eventually_on m.2)))
  obtain ⟨T, t, e, d⟩ := v.exists_frame w c
  exact ⟨T, t, e, On.compl x d, On.compl y d, fun p h => On.compl (m p h) d⟩

theorem excess_inf_le_sum₃ {I : Type*} (l : S ≤ Y) (s : Finset I) (X : I → Ω.Sub ι) : exc S (Y ⊓ s.inf X) ≤ ∑ i ∈ s, exc S (X i) := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero₂.2 l]
  | cons i s _ h => rw [Finset.inf_cons, Finset.sum_cons, inf_left_comm]; exact (excess_inf_le₂ ..).trans (by gcongr)

theorem excess_inf_eq_sub₂ (l : X ≤ Y) (S : Ω.Sub ι) : exc (S ⊓ Y) X = exc S X - exc S Y := by
  simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 l]; ring

structure CellFamily (v : C.Var) where
  cell : Profile G
  pts : Finset P
  rational : ∀ y ∈ pts, v.Rational y
  disjoint : (pts : Set P).PairwiseDisjoint cell.about

def CellFamily.div (c : CellFamily v) : Divisor G P := ∑ y ∈ c.pts, c.cell.about y

def CellFamily.marks (c : CellFamily v) (R : Ω.Sub ι) : Marking Ω G P ι := (fun y => (c.cell.about y, v.val y R)) '' c.pts

variable (v) in
def fine (a : ℝ) : Filter (CellFamily v) :=
  (thin G).bind fun α => Filter.comap (fun c => (c.pts : Set P)) (far G P).smallSets ⊓ 𝓟 {c | c.cell = α ∧ c.div.mass = a}

theorem eventually_fine {p : CellFamily v → Prop} :
    (∀ᶠ c in fine v a, p c) ↔ ∀ᶠ α in thin G, ∃ U ∈ far G P, ∀ c : CellFamily v, ↑c.pts ⊆ U → c.cell = α ∧ c.div.mass = a → p c := by
  simp only [fine, eventually_bind, eventually_inf_principal, ((far G P).hasBasis_smallSets.comap _).eventually_iff]; rfl

theorem fine_mass : ∀ᶠ c in fine v a, c.div.mass = a := eventually_fine.2 (.of_forall fun _ => ⟨_, univ_mem, fun _ _ => And.right⟩)

theorem fine_far {p : Profile G → P → Prop} (h : ∀ᶠ α in thin G, ∀ᶠ y in far G P, p α y) : ∀ᶠ c in fine v a, ∀ y ∈ c.pts, p c.cell y :=
  eventually_fine.2 (h.mono fun _ h => ⟨_, h, fun _ s e _ m => e.1 ▸ s m⟩)

theorem fine_free (k : v.IsMarking M) : ∀ᶠ c in fine v a, ∀ m ∈ M, Disjoint m.1 c.div :=
  k.finite.eventually_all.2 fun m _ => (fine_far (.of_forall (eventually_disjoint · m.1))).mono fun _ h => (disjoint_sum_left.2 h).symm

theorem fine_neBot (p : 0 < a) : (fine v a).NeBot := by
  classical
  refine ⟨fun h => ?_⟩
  have t : Tendsto (fun n : ℕ => a / n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat a,
    (eventually_gt_atTop 0).mono fun n h => div_pos p (Nat.cast_pos.2 h)⟩
  obtain ⟨n, ⟨α, ⟨U, u, h⟩, e⟩, z⟩ := ((t.eventually (exists_thin_mass (eventually_fine.1 (eventually_false_iff_eq_bot.2 h)))).and (eventually_gt_atTop 0)).exists
  obtain ⟨g, f⟩ := exists_tendsto_far G v.base
  obtain ⟨x, r, d⟩ := exists_disjoint_cells α ((f.frequently (p := v.Rational) (.of_forall fun _ => v.rational_base.smul _)).and_eventually u)
  have i : Injective x := fun i j k => by_contra fun q => (div_pos p (Nat.cast_pos.2 z)).ne' <| by
    rw [← e, ← mass_about α (x j), mass_eq_zero]; exact Divisor.ext fun y => by simpa [k] using disjoint_def.1 (d q) y
  refine h ⟨α, (Finset.range n).map ⟨x, i⟩, Finset.forall_mem_map.2 fun j _ => (r j).1, ?_⟩ (Finset.forall_mem_map.2 fun j _ => (r j).2) ⟨rfl, ?_⟩
  · exact Finset.forall_mem_map.2 fun j _ => Finset.forall_mem_map.2 fun k _ q => d (ne_of_apply_ne _ q)
  · simp [CellFamily.div, e]; field_simp

variable [IsRich Ω]

namespace CellFamily

variable (c : CellFamily v)

theorem isDiv : v.Div c.div := Finset.sum_induction _ v.Div (fun _ _ => .add) v.div_zero fun y m => (c.rational y m).div _

theorem sum_mul (r : ℝ) : ∑ _ ∈ c.pts, r * c.cell.mass = r * c.div.mass := by simp only [div, mass_sum, mass_about, Finset.mul_sum]

theorem marking (r : v.field R) : v.IsMarking (c.marks R) :=
  ⟨c.pts.finite_toSet.image _, Set.forall_mem_image.2 fun y m => (c.rational y m).div _, Set.forall_mem_image.2 fun y m => v.const_val (c.rational y m) r⟩

theorem le_div : ∀ m ∈ c.marks R, m.1 ≤ c.div :=
  Set.forall_mem_image.2 fun _ m => Finset.single_le_sum_of_canonicallyOrdered (f := c.cell.about) m

theorem on_union {U : Set Site} (r : v.field R) (o : On U R) (k : ∀ m ∈ M, On U m.2) : ∀ m ∈ M ∪ c.marks R, On U m.2 := by
  rintro m (h | ⟨y, -, rfl⟩); exacts [k m h, (v.val y).on r o]

theorem marks_eq : T.marks (c.marks R) = (T.K 0).pow ι ⊓ c.pts.inf fun y => T.mark (c.cell.about y) (v.val y R) := by
  rw [Frame.marks, marks, iInf_image, Finset.inf_eq_iInf]; rfl

theorem sum_le (l : S ≤ (T.K 0).pow ι) : exc S ((T.K c.div).pow ι) - exc S (T.marks (c.marks R)) ≤
    ∑ y ∈ c.pts, (exc S ((T.K (c.cell.about y)).pow ι) - exc S (T.mark (c.cell.about y) (v.val y R))) := by
  have e : (T.K c.div).pow ι = (T.K 0).pow ι ⊓ c.pts.inf fun y => (T.K (c.cell.about y)).pow ι := by
    ext; simp only [div, T.K_sum c.disjoint, mem_pow, mem_inf, mem_finsetInf, forall_and]
    exact and_congr_right' ⟨fun h y m i => h i y m, fun h i y m => h y m i⟩
  rw [← excess_inf_eq_sub₂ (le_marks.2 ⟨pow_mono (T.K_le _), fun m h => le_sup_of_le_left (pow_mono (T.K_anti (c.le_div m h)))⟩), e]
  refine (excess_inf_le_sum₃ (inf_le_left.trans l) ..).trans (Finset.sum_le_sum fun y m => ?_)
  have : T.marks (c.marks R) ≤ T.mark (c.cell.about y) (v.val y R) := by rw [c.marks_eq]; exact inf_le_right.trans (Finset.inf_le m)
  exact (excess_mono₃ (inf_le_inf_left S this) le_rfl).trans_eq (excess_inf_eq_sub₂ le_sup_left S)

end CellFamily

theorem field_mark (m : T ∈ v.frames) (r : v.field R) (α : Profile G) : v.field (T.mark (α.about v.pt) R) :=
  v.field.sup (v.field.pow (v.field_K m α)) (v.field.inf r (v.field.pow (v.const_le (v.const_K_zero m))))

theorem val_mark (m : T ∈ v.frames) (r : v.dom T R) (α : Profile G) (y) : v.val y (T.mark (α.about v.pt) R) = T.mark (α.about y) (v.val y R) := by
  have i (E) := (On.indep_compl (T.on_K E) r.2).symm
  rw [Frame.mark, (v.val y).map_layer_pow r.1 (v.const_le (v.const_K_zero m)) (v.field_K m α) (i _) (i _) (T.K_le _), v.val_K y m,
    v.val_const y (v.const_K_zero m), Frame.mark]

theorem thin_far (k : v.IsMarking M) (m : T ∈ v.frames) (w : 0 < T.width) (o : ∀ m ∈ M, On T.sitesᶜ m.2) (x : v.dom T X) (r : v.dom T R) (p : 0 < ε) :
    ∀ᶠ α in thin G, ∀ᶠ y in far G P, |exc (v.Γ T X ⊓ T.marks M) (T.mark (α.about y) (v.val y R)) -
      T.unit * exc (v.markedStep M X T.width) R * α.mass| ≤ ε * α.mass := by
  filter_upwards [(v.tendsto_dist_markedStep k m o x).eventually_lt_const p, thin_mass_pos, tendsto_mass_thin.eventually_le_const w] with α d q l
  have c := v.const.inf (v.const_Γ T X) (const_marks m k)
  generalize v.Γ T X ⊓ T.marks M = S at *
  have t := v.tendsto_excess_value (v.const_le c) (field_mark m r.1 α)
  simp only [val_mark m r, v.val_const _ c] at t
  refine (t.sub_const _).abs.eventually_le_const (lt_of_le_of_lt ?_ ((div_lt_iff₀ q).1 d))
  have i {X : Ω.Sub ι} (o : On T.sitesᶜ X) (E) := (On.indep_compl (T.on_K E) o).symm
  have s := v.on_stepm k x.1 x.2 o T.width
  generalize v.markedStep M X T.width = Y at *
  have e : exc (T.mark (α.about v.pt) Y) (T.mark (α.about v.pt) R) = T.unit * exc Y R * α.mass := by
    rw [Frame.mark, Frame.mark, exc_pow_sup_inf_pow (i s _) (i s _) (i r.2 _) (i r.2 _) (T.K_le _), T.rk_K_of_le (by simpa using w.le), T.rk_K_of_le (by simpa)]
    simp; ring
  have e' : exc S (T.mark (α.about v.pt) R) = exc (S ⊔ (T.K (α.about v.pt)).pow ι) (T.mark (α.about v.pt) R) := by
    simp only [exc, Frame.mark, sup_assoc, sup_left_idem]
  have f (A B D : Ω.Sub ι) : exc A D - exc B D ≤ dist A B := by linarith [excess_triangle₄ A B D, excess_le_dist₂ A B]
  rw [← e, e']; exact abs_sub_le_iff.2 ⟨f .., (f ..).trans_eq (dist_comm ..)⟩

def CellFamily.cost (c : CellFamily v) (M : Marking Ω G P ι) (R X : Ω.Sub ι) : ℝ := v.htm (M ∪ c.marks R) X - v.htm M X

theorem cost_eventually_fine_markedHeight_increment_mem_Icc (k : v.IsMarking M) (r : v.field R) :
    ∀ᶠ c in fine v a, ∀ X Y, v.Subbundle₃ X → v.Subbundle₃ Y → X ≤ Y → c.cost M R Y - c.cost M R X ∈ Set.Icc 0 (a * (rk Y - rk X)) := by
  filter_upwards [fine_mass, fine_free k] with c e f X Y x y l
  exact e ▸ v.cost_markedHeight_union_sub_sub_mem_Icc k (c.marking r) c.isDiv f c.le_div x y l

theorem cost_tendsto_mul_excess_fine (k : v.IsMarking M) (r : v.field R) (x : v.Subbundle₃ X) (p : 0 < a) : Tendsto (·.cost M R X) (fine v a) (𝓝 (a * exc X R)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
  replace e : 0 < ε / 3 := by positivity
  have t := (v.tendsto_markedHeight k x).comp (tendsto_atTop_add_const_right _ (-a) tendsto_id)
  have t' := ((by fun_prop : Continuous fun Y => a * exc Y R).tendsto X).comp (v.tendsto_stepm k x)
  obtain ⟨w, w₀, w₁, w₂⟩ := ((eventually_gt_atTop 0).and ((t.eventually_const_le (sub_lt_self _ e)).and (Metric.tendsto_nhds.1 t' _ e))).exists
  obtain ⟨T, m, rfl, oX, oR, o⟩ := exists_off k X R w
  have f := v.mem_field_of_bdl x
  have u := T.unit_pos
  filter_upwards [fine_mass, fine_free k, fine_far (thin_far k m w₀ o ⟨f, oX⟩ ⟨r, oR⟩ (div_pos (mul_pos u e) p))] with c mass free near
  have jets {E} (d : v.Div E) (l : E ≤ c.div) :
      exc (v.Γ T X ⊓ T.marks M) ((T.K E).pow ι) = T.unit * (v.h0m M X T.width - v.h0m M X (T.width - E.mass)) := by
    rw [excess_eq_rank_sub_rank_inf₂, v.rk_Γ_marks k m o ⟨f, oX⟩, v.rk_Γ_marks_inf k m o ⟨f, oX⟩ d fun m h => (free m h).mono_right l, mul_sub]
  have drop : exc (v.Γ T X ⊓ T.marks M) (T.marks (c.marks R)) = T.unit * (v.h0m M X T.width - v.h0m (M ∪ c.marks R) X T.width) := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, ← marks_union, v.rk_Γ_marks k m o ⟨f, oX⟩, v.rk_Γ_marks (marking_union k (c.marking r)) m (c.on_union r oR o) ⟨f, oX⟩, mul_sub]
  have l : v.Γ T X ⊓ T.marks M ≤ _ := inf_le_right.trans marks_le
  generalize v.Γ T X ⊓ T.marks M = S at *
  simp only [comp_apply, id, ← sub_eq_add_neg, Real.dist_eq, abs_lt] at w₁ w₂
  generalize exc (v.markedStep M X T.width) R = ρ at *
  have up : exc S (T.marks (c.marks R)) ≤ (T.unit * ρ + T.unit * (ε / 3) / a) * c.div.mass := by
    rw [c.marks_eq, ← c.sum_mul]
    exact (excess_inf_le_sum₃ l ..).trans (Finset.sum_le_sum fun y h => by linarith [(abs_le.1 (near y h)).2])
  have low : exc S ((T.K c.div).pow ι) - exc S (T.marks (c.marks R)) ≤ (T.unit * (rk X - ρ) + T.unit * (ε / 3) / a) * c.div.mass := by
    rw [← c.sum_mul]
    refine (c.sum_le l).trans (Finset.sum_le_sum fun y h => ?_)
    rw [jets ((c.rational y h).div _) (c.le_div (R := R) _ ⟨y, h, rfl⟩), mass_about]
    nlinarith [(abs_le.1 (near y h)).1, v.h0m_le_add k f (sub_le_self T.width c.cell.mass_nonneg)]
  rw [jets c.isDiv le_rfl] at low
  rw [drop, mass, add_mul, div_mul_cancel₀ _ p.ne', mul_assoc, ← mul_add] at up low
  rw [← mul_sub] at low
  rw [mul_le_mul_iff_right₀ u] at up low
  obtain ⟨c₁, c₂⟩ := mass ▸ v.cost_markedHeight_union_sub_h0m_mem_Icc k (c.marking r) c.isDiv free c.le_div x T.width
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le, CellFamily.cost]
  constructor <;> linarith [v.mul_rk_sub_h0m_le_markedHeight k x T.width, w₂.1, w₂.2]

end Maass.Slopes
