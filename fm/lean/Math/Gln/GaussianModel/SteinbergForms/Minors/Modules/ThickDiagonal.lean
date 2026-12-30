import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Set
open Cell (simplex)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι : Type} [MulAction G P] [Fintype ι] {U V C : Set G} {s t η : ℝ} {f : Profile G}
  {T T' : Frame Ω G P} {S : Variety Ω G P}

theorem mem_simplex' {u a} : (u, a) ∈ simplex f ↔ a.Pos ∧ ∑ i, a i < f u := by simp

theorem simplex_smul (p : 0 < s) (f : Profile G) : simplex (s • f) = s • simplex f := by
  refine SetLike.ext fun ⟨u, a⟩ => ?_
  have := Cell.mul_mem_scale (t := fun _ => s) (u := u) (a := s⁻¹ • a) (ψ := simplex f) fun _ => p
  rw [show (fun _ => s) * s⁻¹ • a = a by ext; simp [p.ne']] at this
  refine .trans ?_ this.symm
  simp [Width.Pos, p, p.le, ← mul_add, inv_mul_lt_iff₀ p]

theorem supp_simplex (c : IsClosed V) (h : Function.support f ⊆ V) : (simplex f).supp ⊆ V := (Cell.supp_subset_iff c).2 fun _ _ m =>
  h ((Finset.sum_nonneg fun i _ => (Cell.pos m i).le).trans_lt (mem_simplex'.1 m).2).ne'

theorem peak_simplex_le (h : ∀ u, f u ≤ t) : (simplex f).peak ≤ fun _ => t := Cell.peak_le (fun _ => (f.nonneg 1).trans (h 1)) fun u _ m i =>
  (Finset.single_le_sum (fun i _ => (Cell.pos m i).le) (Finset.mem_univ i)).trans ((mem_simplex'.1 m).2.le.trans (h u))

variable (G) in
def corner : ℝ := G.orders.real {a | a.Pos ∧ ∑ i, a i < 1}

theorem area_simplex_le (v : volume U ≠ ⊤) (h : ∀ u, f u ≤ U.indicator 1 u) : (simplex f).area ≤ volume.real U * corner G := by
  rw [corner, ← measureReal_prod_prod]
  refine measureReal_mono (fun ⟨u, a⟩ m => ?_) (Measure.prod_prod (μ := volume) (ν := G.orders) U _ ▸ ENNReal.mul_ne_top v
    (measure_ne_top_of_subset (s := {a : Width | a.Pos ∧ ∀ i, a i < (1 : Width) i}) (fun a m =>
      ⟨m.1, fun i => (Finset.single_le_sum (fun i _ => (m.1 i).le) (Finset.mem_univ i)).trans_lt m.2⟩)
      ((G.orders_box zero_le_one).trans_ne ENNReal.ofReal_ne_top)))
  have l := (mem_simplex'.1 m).2.trans_le (h u)
  have k := mem_of_indicator_ne_zero ((Finset.sum_nonneg fun i _ => (Cell.pos m i).le).trans_lt l).ne'
  exact ⟨k, Cell.pos m, l.trans_eq (indicator_of_mem k _)⟩

theorem le_area_simplex (h : ∀ u ∈ C, 1 ≤ f u) : volume.real C * corner G ≤ (simplex f).area := by
  rw [corner, ← measureReal_prod_prod]
  exact measureReal_mono (fun _ m => mem_simplex'.2 ⟨m.2.1, m.2.2.trans_le (h _ m.1)⟩) (simplex f).finite

variable (U) in
abbrev Bump := {f : Profile G // ∀ u, f u ≤ U.indicator 1 u}

instance : SemilatticeSup (Bump U) := Subtype.semilatticeSup fun _ _ a b u => sup_le (a u) (b u)
instance : Nonempty (Bump U) := ⟨0, indicator_nonneg (by simp)⟩

theorem Bump.le_one (f : Bump U) (u) : f.1 u ≤ 1 := (f.2 u).trans (indicator_le_self' (by simp) u)
theorem Bump.support (f : Bump U) : Function.support f.1 ⊆ U := fun u n => mem_of_indicator_ne_zero (((f.1.nonneg u).lt_of_ne' n).trans_le (f.2 u)).ne'
theorem Bump.smul_le (f : Bump U) (p : 0 ≤ s) (u) : (s • f.1) u ≤ s := by simpa [p] using mul_le_of_le_one_right p (f.le_one u)
theorem Bump.support_smul (f : Bump U) (s : ℝ) : Function.support (s • f.1) ⊆ U := fun u n => f.support fun z => n (by simp [z])

theorem exists_bump (c : IsCompact C) (l : C ⊆ interior U) : ∃ f : Bump U, ∀ u ∈ C, f.1 u = 1 :=
  have ⟨f, e, s, k⟩ := exists_profile c isOpen_interior l
  ⟨⟨f, le_indicator (fun u _ => k u) fun _ n => (not_not.1 fun z => n (interior_subset (s z))).le⟩, e⟩

variable (G) in
theorem corner_pos : 0 < corner G := by
  obtain ⟨V, c, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨f, e⟩ := exists_bump (U := V) (isCompact_singleton (x := 1)) (by simpa [mem_interior_iff_mem_nhds])
  exact pos_of_mul_pos_right ((Cell.area_pos.2 (Cell.ne_zero.2 ⟨1, fun _ => 1 / 3, by norm_num [e]⟩)).trans_le (area_simplex_le c.measure_ne_top f.2))
    measureReal_nonneg

theorem tendsto_area (c : IsCompact (closure U)) (z : volume (frontier U) = 0) :
    Tendsto (fun f : Bump U => (simplex f.1).area) atTop (𝓝 (volume.real U * corner G)) := by
  have v := measure_ne_top_of_subset subset_closure c.measure_ne_top (μ := volume)
  refine tendsto_order.2 ⟨fun r l => ?_, fun r l => .of_forall fun f => (area_simplex_le v f.2).trans_lt l⟩
  obtain n | p := lt_or_ge r 0
  · exact .of_forall fun _ => n.trans_le (Cell.area_nonneg _)
  have q := corner_pos G
  rw [← div_lt_iff₀ q, Measure.real, ← ENNReal.ofReal_lt_iff_lt_toReal (by positivity) v, ← measure_interior_of_null_frontier z] at l
  obtain ⟨C, s, c, l⟩ := isOpen_interior.exists_lt_isCompact l
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) c.measure_ne_top, div_lt_iff₀ q] at l
  obtain ⟨f, e⟩ := exists_bump c s
  exact (eventually_ge_atTop f).mono fun g k => l.trans_le (le_area_simplex fun u m => (e u m).ge.trans (k u))

variable (T T' U t) in
def thick : Ω.Sub Unit := ⨅ p : Iio t × Bump U, T.D T' (simplex (p.1.1 • p.2.1))

theorem thick_le (l : s < t) (f : Bump U) : thick U t T T' ≤ T.D T' (simplex (s • f.1)) := iInf_le_of_le (⟨s, l⟩, f) le_rfl
theorem thick_anti (l : s ≤ t) : thick U t T T' ≤ thick U s T T' := le_iInf fun p => thick_le (p.1.2.trans_le l) _
theorem on_thick : On (T.sites ∪ T'.sites) (thick U t T T') := on_iInf fun _ => T.on_D ..

theorem tendsto_iInf {I J : Type*} {l : Filter J} {X : I → Ω.Sub Unit} {Y : J → Ω.Sub Unit} (a : ∀ i, ∀ᶠ j in l, Y j ≤ X i) (b : ∀ᶠ j in l, ⨅ i, X i ≤ Y j) :
    Tendsto Y l (𝓝 (⨅ i, X i)) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨s, near⟩ := (Metric.tendsto_nhds.1 (tendsto_finsetInf X) ε p).exists
  filter_upwards [b, s.eventually_all.2 fun i _ => a i] with j b a
  rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 b, add_zero]
  exact ((excess_mono₃ (Finset.le_inf a) le_rfl).trans (excess_le_dist₂ ..)).trans_lt near

theorem tendsto_bump : Tendsto (fun p : ℝ × Bump U => T.D T' (simplex (p.1 • p.2.1))) (𝓝[<] t ×ˢ atTop) (𝓝 (thick U t T T')) :=
  tendsto_iInf (fun p => (Eventually.prod_mk (Ioo_mem_nhdsLT p.1.2) (eventually_ge_atTop p.2)).mono fun q h => T.D_anti T' (Cell.simplex_mono fun u => by
      simpa using mul_le_mul (max_le_max_right 0 h.1.1.le) (h.2 u) (p.2.1.nonneg u) le_sup_right))
    ((eventually_mem_nhdsWithin.prod_inl _).mono fun _ h => thick_le h _)

theorem tendsto_thick : Tendsto (thick U · T T') (𝓝[≤] t) (𝓝 (thick U t T T')) :=
  tendsto_iInf (fun p => nhdsWithin_le_nhds ((eventually_gt_nhds p.1.2).mono fun _ l => thick_le l _)) (eventually_nhdsWithin_of_forall fun _ => thick_anti)

theorem exists_above (c : IsCompact (closure U)) (z : volume (frontier U) = 0) (sub : closure U ⊆ interior V) (p : 0 < s) (l : s < t) (e : 0 < η) :
    ∃ f g : Bump V, (∀ u ∈ U, 1 ≤ f.1 u) ∧ (simplex (s • g.1)).area ≤ η ∧ ∀ T T' : Frame Ω G P, Disjoint T.sites T'.sites →
      thick U t T T' ⊓ T.D T' (simplex (s • g.1)) ≤ T.D T' (simplex (s • f.1)) := by
  have q := corner_pos G
  obtain ⟨N, n, o, small⟩ := (frontier U).exists_isOpen_lt_of_lt (.ofReal (η / s ^ (2 * G.m) / corner G)) (z.trans_lt (by positivity))
  obtain ⟨C, k, a, b⟩ := exists_compact_between (c.of_isClosed_subset isClosed_frontier frontier_subset_closure) (o.inter isOpen_interior)
    (subset_inter n (frontier_subset_closure.trans sub))
  obtain ⟨g, one⟩ := exists_bump (U := N ∩ V) k (by rwa [interior_inter, o.interior_eq])
  obtain ⟨f, eq⟩ := exists_bump (U := U) (c.diff (isOpen_interior (s := C))) fun u m => not_not.1 fun n => m.2 (a ⟨m.1, n⟩)
  let up {W} (l : W ⊆ V) (f : Bump W) : Bump V := ⟨f.1, fun u => (f.2 u).trans (indicator_le_indicator_of_subset l (by simp) u)⟩
  refine ⟨up (subset_closure.trans (sub.trans interior_subset)) f ⊔ up inter_subset_right g, up inter_subset_right g, fun u m => (em (u ∈ interior C)).elim
    (fun i => le_sup_of_le_right (one u (interior_subset i)).ge) fun n => le_sup_of_le_left (eq u ⟨subset_closure m, n⟩).ge, ?_, fun T T' d => ?_⟩
  · replace small := (measure_mono (inter_subset_left (t := V))).trans_lt small
    rw [simplex_smul p, Cell.area_smul, max_eq_left p.le, ← le_div_iff₀' (by positivity)]
    exact (area_simplex_le small.ne_top g.2).trans ((le_div_iff₀ q).1 (ENNReal.toReal_lt_of_lt_ofReal small).le)
  grw [thick_le l f, ← Frame.D_sup d]
  exact T.D_anti T' fun ⟨u, a⟩ => by
    change _ ∈ simplex (s • (f.1 ⊔ g.1)) → _; simp [p.le, mul_max_of_nonneg, and_or_left, up]

theorem excess_space_le₂ {T : Tuple Ω G P ι} (m : ∀ i, T.frame i ∈ S.frames) (w : ∀ i, 1 ≤ (T.frame i).width) {a b} (n : a ≠ b) {ψ : Cell G} {g : G}
    (small : ψ.supp ⊆ (g * ·) ⁻¹' S.nhd) (thin : S.bound • ψ.peak ≤ 1) :
    exc T.space ((T.frame a).D (T.frame b) ψ) ≤ 3 ^ (2 * G.m) * ψ.area * rk T.space := by
  classical
  have fit (i) : S.Fits (T.frame i) (g • ψ) :=
    ⟨m i, by rw [Cell.supp_translate_eq]; exact fun u k => by simpa using small k, by simpa using thin.trans (w i)⟩
  have k := S.excess_diagonal_le₃ (fit a) ((fit b).translate g⁻¹) (T.disjoint n)
  have v : G.vol ((T.frame a).width + (T.frame b).width + S.bound • ψ.peak) ≤ G.vol ((3 : ℝ) • ((T.frame a).width * (T.frame b).width)) :=
    G.vol_mono (add_nonneg (add_nonneg (Frame.width_pos _).le (Frame.width_pos _).le) (smul_nonneg S.bound_pos.le ψ.peak_nonneg)) fun j => by
      have := w a j; have := w b j; have := thin j; dsimp at *; nlinarith
  obtain ⟨N, o, e⟩ : ∃ N, On ((T.frame a).sites ∪ (T.frame b).sites)ᶜ N ∧ T.space = (T.frame a).space ⊓ (T.frame b).space ⊓ N :=
    ⟨Finset.inf {a, b}ᶜ (T.frame · |>.space), Class.finsetInf _ fun i m => On.mono (Frame.on_space _)
      ((T.disjoint (by rintro rfl; simp at m)).union_right (T.disjoint (by rintro rfl; simp at m))).subset_compl_right, by rw [Tuple.space, ← Finset.union_compl {a, b}, Finset.inf_union]; simp⟩
  have p := Class.inf _ (On.inl (T.frame a).on_space) (On.inr (T.frame b).on_space)
  have := excess_inf_sup_eq_mul₆ p ((T.frame a).on_D _ ψ) o (Class.bot _) disjoint_compl_right
  rw [sup_bot_eq, excess_bot₂] at this
  rw [e, this, (On.indep_compl p o).rk_inf, ← mul_assoc, (On.indep (Frame.on_space _) (Frame.on_space _) (T.disjoint n)).rk_inf]
  have := (T.frame a).unit_pos; have := (T.frame b).unit_pos; have := ψ.area_nonneg
  simp only [Frame.D_translate_right, inv_smul_smul, Cell.peak_translate, Cell.area_translate] at k
  refine mul_le_mul_of_nonneg_right (k.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by positivity))
    (mul_nonneg (Frame.unit_pos _).le this)).trans_eq ?_)) (rk_nonneg _)
  simp [Frame.rk_space, G.vol_smul, G.vol_mul]; ring

end SteinbergForms.Minors.Modules
