import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.Inclusions
import Gln.GaussianModel.SteinbergForms.Frames.Defs

noncomputable section

namespace SteinbergForms.Variety.Var.Carries
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Correction

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {T T' : Frame Ω G P}
  {α : Cell G} {X : Sys Ω} {ε δ : ℝ} (h : v.Carries)
include h

theorem widen (m : T ∈ v.frames) (m' : T' ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (l : ∀ i, T.width i < T'.width i) (e : 0 < ε) :
    Into v.const ε (v.pad T α) (v.pad T' α) := by
  obtain ⟨C, big, V, nhd, small, car⟩ := h.carriers
  have c0 := S.bound_pos.trans_le big
  obtain ⟨n, n0, lw⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j =>
    (tendsto_const_div_atTop_nhds_zero_nat (C * (T'.width j - T.width j))).eventually (ge_mem_nhds (T.width_pos j)))).exists
  let u : Width := fun j => (T'.width j - T.width j) / n
  have p : u.Pos := fun j => div_pos (sub_pos.2 (l j)) (by positivity)
  obtain ⟨d, ⟨K⟩⟩ := car ⟨p.smul (inv_pos.2 c0), (smul_inv_smul₀ c0.ne' u).le, fun j => (mul_div_assoc ..).ge.trans (lw j), f.wide⟩ n0
  have up i (l : i ≤ n) : Into v.const 0 (v.pad (K.T 0 0) α) (v.pad (K.T 0 i) α) := by
    induction i with
    | zero => exact .refl ..
    | succ i h => simpa using (h (by omega)).trans (K.into_succ nhd small ⟨f.small, le_rfl⟩ f.wide l)
  simpa using ((h.copies m (K.mem 0 0) f z (by simp [K.width_eq]) _ (half_pos e)).trans (up n le_rfl)).trans
    (h.copies (K.mem 0 n) m' (K.fits (e := 0) v.subset ⟨f.small, le_rfl⟩ f.wide _) z
      (funext fun j => by simp only [K.width_apply 0 le_rfl, Matrix.cons_val_zero, u]; field) _ (half_pos e))

theorem into_of_has (x : v.Has ε T.width α X) (m : T ∈ v.frames) (e : ε < δ) : Into v.const δ (v.pad T α) X := by
  obtain ⟨η, a, b⟩ := exists_between e
  obtain ⟨T', m', w, f, i⟩ := x.into η a
  simpa using (h.copies m m' (f.of_width_le (v.subset m) w.le) x.ne_zero w.symm _ (sub_pos.2 b)).trans i

theorem corrects : v.Corrects := by
  obtain ⟨C, bound, V, nhd, small, car⟩ := h.carriers
  have one := S.one_le_bound
  obtain ⟨τ, τ0, eτ⟩ : ∃ τ > 0, C * τ = 32⁻¹ := ⟨32⁻¹ / C, div_pos (by simp) (by linarith), mul_div_cancel₀ _ (by linarith)⟩
  have ev : ∀ᶠ γ : Cell G in G.thin, ∀ {s : Width}, s.Pos → (s • γ).Within V (τ • s) := by
    filter_upwards [Cell.thin_support nhd, Cell.thin_peak_le (Width.pos_const.2 τ0)] with γ a b s p
    exact ⟨(Cell.supp_scale_subset ..).trans a, Cell.peak_scale p γ ▸ fun j => (mul_le_mul_of_nonneg_left (b j) (p j).le).trans_eq (mul_comm ..)⟩
  refine ⟨fun m m' f z l _ => h.widen m m' f z l, 4⁻¹ ^ 32, by positivity, ⌈C⌉₊, ev.mono fun γ sγ => ev.mono fun β sβ r big s w ε X Y p lw x y => ?_⟩
  replace big := Nat.ceil_le.1 big
  replace lw (j) : r / 8 * s j ≤ w j := lw j
  refine .of_forall fun δ l => ?_
  have d : 0 < (δ - (ε + 2 * 2⁻¹ ^ r)) / 2 := by linarith
  obtain ⟨t, t0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (10 * r : ℝ)).eventually (ge_mem_nhds d))).exists
  have thin : C • τ • s ≤ (32⁻¹ : ℝ) • s := by rw [smul_smul, eτ]
  have leaf := (smul_le_smul_of_nonneg_right bound (p.smul τ0).le).trans thin
  have wide : C • (32⁻¹ : ℝ) • s ≤ w - (r / 16 : ℝ) • s := fun j => by dsimp; nlinarith [lw j, p j]
  have root := leaf.trans ((le_smul_of_one_le_left (p.smul (by simp)).le (one.trans bound)).trans wide)
  obtain ⟨_, ⟨K⟩⟩ := car (a := 30) (n := 31 * r + t ^ 2 + 31) ⟨p.smul τ0, thin, wide, root⟩ (by omega)
  have fits := K.fits (e := 0) v.subset ⟨(sβ p).1.trans small, (sβ p).2⟩ root
  have e₁ : (K.T 1 (30 + 1)).width = s := funext fun j => by rw [K.width_apply _ (by omega)]; simp; ring
  have e₂ : (K.T 0 (2 * r)).width = w := funext fun j => by rw [K.width_apply _ (by omega)]; simp; ring
  have i := K.into_power y.ne_zero (sβ p) fits (sβ p) (sγ p) (K.fits (e := 1) v.subset ⟨(sγ p).1.trans small, (sγ p).2⟩ leaf) x.over (ε := 2 * 4⁻¹ ^ 32)
    (h.into_of_has (ε := 4⁻¹ ^ 32) (by rwa [e₁]) (K.mem ..) (by norm_num)) (by norm_num) (by norm_num) t0 (by omega) r (by omega)
  have j := h.into_of_has (T := K.T 0 (2 * r)) (α := s • β) (X := Y) (by rwa [e₂]) (K.mem ..) (lt_add_of_pos_right ε d)
  have le : (K.T 0 (2 * r)).width ≤ w + (r / 2 : ℝ) • s := e₂.trans_le (le_add_of_nonneg_right (smul_nonneg (by positivity) p.le))
  obtain ⟨T, m, e⟩ := v.exists_frame ((Frame.width_pos _).mono le)
  have f := (fits _).of_width_le (v.subset m) (le.trans e.ge)
  rw [mul_comm _ Y, ← e]
  refine has_of_into m f y.ne_zero (y.over.mul (x.over.pow r)) fun η l => ?_
  refine ((h.widen m (K.mem ..) f y.ne_zero (fun j => ?_) (sub_pos.2 l)).trans (i.trans (j.mul_right _))).mono (by linear_combination lt)
  rw [K.width_apply _ (by omega), e]; simp; nlinarith [p j]

end SteinbergForms.Variety.Var.Carries
