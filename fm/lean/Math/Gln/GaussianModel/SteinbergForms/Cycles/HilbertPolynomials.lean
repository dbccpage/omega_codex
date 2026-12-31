import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.HilbertPolynomial
import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.CorankBounds
import Gln.GaussianModel.SteinbergForms.Cycles.GraphIntegrals

namespace SteinbergForms.Sheaf
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergForms.Cycle
variable {G : DimGroup} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (G ι κ) in
theorem exists_reach (v : ℝ) : ∃ w, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
    {Y : Sheaf Ω G P ι}, Y.IsBundle F v → ∀ (π : ι → κ) g, Y.HasPoly S π g w (Y.poly S π g) ∧ ∀ k, (Y.poly S π g).degreeOf k ≤ G.m := by
  classical
  obtain ⟨w, one, split⟩ := Flat.exists_splitsAt G ι v
  refine ⟨w + (2 * G.m * Fintype.card κ + 1) * Fintype.card (Σ _ : Unit, ι) * (w + w), ?_⟩
  intro Ω _ _ _ P _ S _ F Y b π g
  obtain ⟨U, u, o⟩ := Y.exists_liesOn; obtain ⟨p, d, h⟩ := (split b).exists_poly (by positivity) u o π g
  suffices k : Y.HasPoly S π g _ p by rw [k.poly_eq]; exact ⟨k, d⟩
  intro M m l k
  obtain ⟨s, fix, off⟩ := exists_copy (S := U ∩ M.sitesᶜ) (u.mono Set.inter_subset_left) M.countable u (disjoint_compl_left.mono_left Set.inter_subset_right)
  rw [← Y.number_move M π g s, (o.inter k).move_eq fix]
  exact h _ _ ⟨by simpa, fun _ => S.move_mem (m _) s, fun _ => rfl⟩ fun _ => l ..

variable (G ι κ) in
theorem exists_quotRank_relations_le_of_card_smul_le (v t : ℝ) : ∃ C, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    {T : Stop Ω G P ι} {M : Tuple Ω G P κ}, (∀ i, S.Fits (T.frame i) (T.cell i) ∧ ∀ a, (T.frame i).width a ≤ v) → Disjoint T.sites M.sites →
    (∀ k, M.frame k ∈ S.frames ∧ ∀ a, (M.frame k).width a ∈ Set.Icc (Fintype.card ι • v) t) → ∀ π g,
      exc (T.space ⊓ M.space) (T.edgeDiagonal M π g) ≤ C * (T.unit * M.unit) * ∏ i, (T.cell i).area := by
  refine ⟨G.vol (fun _ => t + (t + t)) ^ Fintype.card κ, ?_⟩
  intro Ω _ _ _ P _ S _ T M f d m π g
  have := Flat.corank_le (f · |>.1.mem) (m · |>.1) d π (w := fun _ => t)
    (fun k a => (Finset.sum_apply a .univ (T.frame · |>.width)).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (f i).2 a).trans ((m k).2 a).1)) (fun k a => ((m k).2 a).2)
    (fun i => Flat.small_about (f i).1.small (g i)) fun i => by simpa using (f i).1.wide
  simp only [Cell.area_about] at this
  have k := Flat.inf_marked_le (Y := ⟨T.toTuple, T.cell, ⊥⟩) ⟨fun i => (T.subset_sites i).trans d.subset_compl_right, Class.bot _⟩ π g
  simp only [Flat.marked, inf_bot_eq, bot_sup_eq, ← T.diagonalSum_eq_null, Function.comp_apply] at k
  refine this.trans' ?_; rw [Flat.corank, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; exact sub_le_sub_left (rk_mono (le_inf inf_le_left k)) _

variable (G ι κ) in
theorem exists_abs_euler_le (v : ℝ) : ∃ C, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    {F : S.Ground} {Y : Sheaf Ω G P ι}, Y.IsBundle F v → ∀ (π : ι → κ) g, |Y.euler S π g| ≤ C * ∏ i, (Y.cell i).area := by
  obtain ⟨w₀, reach⟩ := exists_reach G ι κ v
  obtain ⟨w, pos, l, l'⟩ : ∃ w, 0 < w ∧ w₀ ≤ w ∧ Fintype.card ι • v ≤ w := ⟨max 1 (max w₀ (Fintype.card ι • v)), by simp⟩
  obtain ⟨N, a, sum⟩ := exists_weights (κ × Fin 2) G.m w; obtain ⟨C, h⟩ := exists_quotRank_relations_le_of_card_smul_le G ι κ v (w + N)
  refine ⟨(∑ j, |a j|) * C, ?_⟩
  intro Ω _ _ _ P _ S _ F Y b π g
  rw [euler, ← sum _ (reach b π g).2, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨U, u, o⟩ := Y.exists_liesOn; obtain ⟨M, m, e, d⟩ := S.exists_tuple u (w := fun (_ : κ) _ => w + j.1) fun _ _ => by positivity
  have k := (reach b π g).1 M m (fun _ _ => e _ ▸ le_add_of_le_of_nonneg l (by positivity)) (o.mono d.subset_compl_right)
  have p := mul_pos Y.unit_pos M.unit_pos
  simp only [e] at k; simp only [Pi.zero_apply, zero_add, ← k, abs_mul]; gcongr
  rw [number, abs_of_nonneg (div_nonneg (exc_nonneg ..) p.le), div_le_iff₀ p, mul_right_comm]
  exact (excess_mono₃ le_rfl le_sup_right).trans (h (T := ⟨Y.toTuple, Y.cell⟩) (fun i => ⟨b.fits i, fun a => (b.within.width i a).2⟩) (d.mono_left o.sites)
    (fun k => ⟨m k, fun _ => e k ▸ ⟨le_add_of_le_of_nonneg l' (by positivity), by simp⟩⟩) π g)

variable (G ι κ) in
theorem exists_quotRank_relations_le (v : ℝ) : ∃ w, ∀ t, ∃ C, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    {F : S.Ground} {T : Stop Ω G P ι} {M : Tuple Ω G P κ}, T.IsSlim F v → Disjoint T.sites M.sites →
    (∀ k, M.frame k ∈ F.frames ∧ ∀ a, (M.frame k).width a ∈ Set.Icc w t) → ∀ π g,
      exc (T.space ⊓ M.space) (T.edgeDiagonal M π g) ≤ C * (T.unit * M.unit) * ∏ i, (T.cell i).area :=
  ⟨_, fun t => (exists_quotRank_relations_le_of_card_smul_le G ι κ v t).imp fun _ h _ _ _ _ _ _ _ _ F _ _ s d m => h (fun i => ⟨s.fits s i, (s.width i · |>.2)⟩) d (m · |>.imp_left (F.subset ·))⟩

end SteinbergForms.Sheaf
