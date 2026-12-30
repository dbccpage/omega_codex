import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.VolumeUpperBound

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Hodge Hodge.Variety

theorem Hodge.Timelike.tendsto_zero_of_dot {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LorentzAxis E] {h : E} {l : Filter I} {f : I → E}
    (t : Timelike h) (d : Tendsto (h ⬝ f ·) l (𝓝 0)) (s : ∀ ε > 0, ∀ᶠ i in l, -ε ≤ f i ⬝ f i) : Tendsto f l (𝓝 0) := by
  obtain ⟨C, c, b⟩ := t.exists_norm_le
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_
  have p : 0 < ε ^ 2 / 2 := by positivity
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (C * (h ⬝ h))
  filter_upwards [s δ q, ((d.pow 2).const_mul (2 * C)).eventually_lt_const (u := ε ^ 2 / 2) (by simpa using p)] with i x y
  exact lt_of_pow_lt_pow_left₀ 2 e.le (by linarith [b (f i), mul_le_mul_of_nonneg_left x (mul_pos c t.pos).le])

namespace Surface.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]
  {T T' : Frame Ω G P} {x : P} {ζ : Profile G} {t t' ε : ℝ}

abbrev kernelClass (T : Frame Ω G P) (x : P) (B α : Profile G) : v.variety.Cl := v.variety.cls (sys (T.K x B) (T.K v.pt α))

def cellTerm (T : Frame Ω G P) (x : P) (ζ : Profile G) (t : ℝ) (α : Profile G) : v.variety.Cl := t⁻¹ • (T.width • v.H - v.kernelClass T x (t • ζ) α)

structure CellFits (T : Frame Ω G P) (x : P) (ζ : Profile G) (t : ℝ) : Prop where
  rational : v.Rational x
  mem : T ∈ v.frames
  pos : 0 < t
  fits : S.Fits T (t • ζ)

namespace CellFits
variable {v} (h : v.CellFits T x ζ t) (h' : v.CellFits T' x ζ t') (s : tsupport ζ ⊆ S.nhd)
include h

omit [IsRich Ω] [v.Pointed] in
theorem hasProductCorankLeCost_sq_mul_area : v.HasProductCorankLeCost T (T.K x (t • ζ)) (t ^ 2 * ζ.area) := by simpa [h.pos.le] using hasProductCorankLeCost_K h.rational h.mem h.fits

omit [IsRich Ω] [v.Pointed] in
theorem leaf {δ p : ℝ} (d : 0 < δ) (e : 0 < p) : ∀ᶠ α in thin G, v.CellLeaf x (ζ.lower δ) (sys (T.K x (t • ζ)) (T.K v.pt α)) T.width t p := by
  have t0 := h.pos
  filter_upwards [h.hasProductCorankLeCost_sq_mul_area.generates, v.thin_leaf (ζ := ζ.lower δ) (B := t • ζ) h.mem t0.le
    ⟨t * δ, mul_pos t0 d, le_def.2 fun g => by simp only [Divisor.smul_apply, lower_apply, max_eq_left t0.le, max_eq_left d.le,
      max_eq_left (mul_pos t0 d).le, mul_max_of_nonneg _ _ t0.le, mul_sub, mul_zero, le_rfl]⟩ e] with α r l using l x _ h.hasProductCorankLeCost_sq_mul_area.const le_rfl r

theorem tendsto_degree : Tendsto (v.H ⬝ v.cellTerm T x ζ t ·) (thin G) (𝓝 0) := by
  simpa [cellTerm] using (h.hasProductCorankLeCost_sq_mul_area.tendsto_degree.const_sub T.width).const_mul t⁻¹

include h' in
theorem tendsto_dot : Tendsto (fun a : _ × _ => v.cellTerm T x ζ t a.1 ⬝ v.cellTerm T' x ζ t' a.2 -
    (v.kernelClass T x (t • ζ) a.1 ⬝ v.kernelClass T' x (t' • ζ) a.2 - T.width * T'.width) / (t * t')) (thin G ×ˢ thin G) (𝓝 0) := by
  convert ((h.tendsto_degree.comp tendsto_fst).const_mul (T'.width / t')).add ((h'.tendsto_degree.comp tendsto_snd).const_mul (T.width / t)) using 2
  · simp only [cellTerm, Function.comp_apply, smul_dot, dot_smul, sub_dot, dot_sub, Stage.H_dot_H, dot_comm (v.kernelClass ..) v.H]; ring
  · simp

theorem le_dot_self (e : 0 < ε) : ∀ᶠ α in thin G, -ζ.area - ε ≤ v.cellTerm T x ζ t α ⬝ v.cellTerm T x ζ t α := by
  have := h.pos
  filter_upwards [((h.tendsto_dot h).eventually_const_lt (neg_lt_zero.2 (half_pos e))).diag_of_prod,
    h.hasProductCorankLeCost_sq_mul_area.le_volume (ε := t * t * (ε / 2)) (by positivity)] with α a b
  linear_combination (norm := (apply le_of_eq; field)) a.le + b / (t * t)

include h' s

theorem kernel_dot_le (e : 0 < ε) : ∀ᶠ a in thin G ×ˢ thin G,
    v.kernelClass T x (t • ζ) a.1 ⬝ v.kernelClass T' x (t' • ζ) a.2 ≤ T.width * T'.width - t * t' * ζ.area + ε := by
  have q := half_pos e
  obtain ⟨δ, d, near⟩ := ((ζ.tendsto_area_lower.const_mul ((t + t') ^ 2)).eventually_const_lt (sub_lt_self _ q)).exists_gt
  obtain ⟨W, pos, fit⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (S.bound * ((t + t') * (ζ.lower δ).peak)))).exists
  obtain ⟨p, p0, wide, small⟩ := ((eventually_lt_nhds (half_pos pos)).and
    (((show Continuous fun p => (W + (T.width + p + (T'.width + p))) ^ 2 by fun_prop).tendsto 0).eventually_lt_const (lt_add_of_pos_right _ q))).exists_gt
  have one {T t} (h : v.CellFits T x ζ t) := (h.leaf d p0).and ((h.hasProductCorankLeCost_sq_mul_area.le_volume (half_pos q)).and
    ((h.hasProductCorankLeCost_sq_mul_area.tendsto_degree.const_mul (2 * W)).eventually_const_lt (sub_lt_self _ (half_pos q))))
  filter_upwards [(one h).prod_mk (one h')] with a ⟨⟨l, b, c⟩, l', b', c'⟩
  have := volume_leaves_le (v := v) (X := ![sys (T.K x (t • ζ)) (T.K v.pt a.1), sys (T'.K x (t' • ζ)) (T'.K v.pt a.2)])
    (w := ![T.width, T'.width]) (t := ![t, t']) (p := fun _ => p) (Fin.forall_fin_two.2 ⟨l, l'⟩)
    ((tsupport_subset (ζ.lower_le_self δ)).trans s) pos (by simp; linarith) (by simpa using fit)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_dot, dot_add, smul_dot, dot_smul, Stage.H_dot_H,
    dot_comm (v.variety.cls _) v.H] at this
  linarith [dot_comm (v.kernelClass T x (t • ζ) a.1) (v.kernelClass T' x (t' • ζ) a.2)]

theorem dot_le (e : 0 < ε) : ∀ᶠ a in thin G ×ˢ thin G, v.cellTerm T x ζ t a.1 ⬝ v.cellTerm T' x ζ t' a.2 ≤ -ζ.area + ε := by
  have := h.pos; have := h'.pos
  filter_upwards [(h.tendsto_dot h').eventually_lt_const (half_pos e), h.kernel_dot_le h' s (ε := t * t' * (ε / 2)) (by positivity)] with α a b
  linear_combination (norm := (apply le_of_eq; field)) a.le + b / (t * t')

theorem tendsto_sub : Tendsto (fun a : _ × _ => v.cellTerm T x ζ t a.1 - v.cellTerm T' x ζ t' a.2) (thin G ×ˢ thin G) (𝓝 0) := by
  refine v.tower.timelike_H.tendsto_zero_of_dot
    (by simpa using (h.tendsto_degree.comp tendsto_fst).sub (h'.tendsto_degree.comp tendsto_snd)) fun ε e => ?_
  have q := half_pos (half_pos e)
  filter_upwards [(h.le_dot_self q).prod_mk (h'.le_dot_self q), h.dot_le h' s q] with a ⟨b, b'⟩ c
  simp only [sub_dot, dot_sub]
  linarith [dot_comm (v.cellTerm T x ζ t a.1) (v.cellTerm T' x ζ t' a.2)]

omit h' in
theorem exists_limit : ∃ e, ∀ {T t}, v.CellFits T x ζ t → Tendsto (v.cellTerm T x ζ t) (thin G) (𝓝 e) := by
  have u {T' t'} (h' : v.CellFits T' x ζ t') :
      Tendsto (fun a : _ × _ => (v.cellTerm T x ζ t a.1, v.cellTerm T' x ζ t' a.2)) (thin G ×ˢ thin G) (uniformity _) :=
    tendsto_uniformity_iff_dist_tendsto_zero.2 (by simpa [dist_eq_norm] using (h.tendsto_sub h' s).norm)
  obtain ⟨e, l⟩ := cauchy_map_iff_exists_tendsto.1 (cauchy_map_iff'.2 (u h))
  exact ⟨e, fun h' => by simpa using tendsto_map'_iff (g := Prod.snd).2 ((l.comp tendsto_fst).congr_uniformity (u h'))⟩

end CellFits
end Surface.Var
end SteinbergRankThree
