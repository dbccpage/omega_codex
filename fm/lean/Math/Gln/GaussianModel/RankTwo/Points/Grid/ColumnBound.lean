import Gln.GaussianModel.RankTwo.Points.Grid.ColumnInclusion
import Gln.GaussianModel.RankTwo.Points.Grid.RandomGrids
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.SubspaceLimit

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations Maass Planes Filter Component Topology ValuedField Finset
open GaussianFoundations.Motives (Qbar)

theorem bdd_lenAt {K : Lin} [Tensor K] [ValuedField K] {α P : Type} {s : Finset α} {Θ} {Y : K.Mod Unit} (l : Y ≤ ball 0) (p : 0 ≤ Θ) (E : P → α → _) :
    Bdd fun z => lenAt s Θ Y (E z) := .of_mem fun _ => ⟨lenAt_nonneg, lenAt_le l p⟩

theorem LocalRingAtPrime.exists_div (p : RayPrime) (a : LocalRingAtPrime p) (x y : ℕ) : ∃ z : LocalRingAtPrime p, (x : ZMod p) ≠ y → z * (x - y) = a ∧ LocalRingAtPrime.toQbar p z = LocalRingAtPrime.toQbar p a / (x - y) := by
  by_cases h : (x : ZMod p) = y; · simp [h]
  have u := LocalRingAtPrime.isUnit_int (p := p) (m := x - y) (by simpa [sub_eq_zero]); push_cast at u
  obtain ⟨z, e⟩ := u.dvd (a := a); rw [mul_comm] at e
  exact ⟨z, fun _ => ⟨e.symm, eq_div_of_mul_eq (by simpa using (u.map (LocalRingAtPrime.toQbar p)).ne_zero) (by simpa using congrArg (LocalRingAtPrime.toQbar p) e.symm)⟩⟩

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Λ Λ' : Levels W} {M n : ℕ} {a Θ v : ℝ}
  {X : Samp F.K F.Pt} {N : F.K.Sub Unit} {A : F.Pt → F.K.Sub Unit}

theorem zeros_congr {l c c'} (h : ∀ᶠ i in F.𝒰, c i = c' i) : zeros F Λ l c n = zeros F Λ l c' n :=
  have (c : F.I → Qbar) : HasLim fun i => (Λ.frame (l i)).kernel Unit 1 (c i) (n : ℝ)⁻¹ := .of_on Λ.finite.countable fun _ => Λ.on_kernel
  F.limit.lim_congr (h.mono fun _ h => by rw [h])

theorem Model.ae_column (E : Model F Λ Λ' M n) (c) (p : 0 ≤ Θ) (l : Θ < M) (q : 0 < v) (o : On (Λ.sites ∪ Λ'.sites)ᶜ N)
    (k : ∀ z, On (Λ.sites ∪ Λ'.sites)ᶜ (A z)) : ∀ᶠ ω in (drawMean F).ae,
    E.grid.swap.rowLen A (lat N) Θ c ω ≤ columnLen F Λ M A N Θ v (steps Θ v) ω.1.1 (ω.rows n) (ω.cols n c) + M * (4 * M) / n := by
  filter_upwards [E.ae_plot, ae_good F n] with ω ⟨P, e⟩ g
  choose z hz using fun r i => LocalRingAtPrime.exists_div (F.p i) (LocalRingAtPrime.muInv _).1 (ω.cols n c i) (ω.rows n r i)
  have hz := g.eventually.mono fun i h r => hz r i (h.ne (Sum.inr_ne_inl (a := r) (b := c)))
  simp only [LocalRingAtPrime.toQbar_muInv, div_eq_mul_inv, ← mul_inv] at hz
  have h := Pair.column_le P c (z := (z · ·.1)) (hz.mono fun _ h => univ_mem' (f := (τ.𝒰 : Filter τ)) fun _ r => (h r).1) p l q o fun r => k (ω.pt n r c)
  simp only [E.zeros_fst, fun r => zeros_congr (Λ := Λ) (n := n) (l := fun i => F.p i * M) (hz.mono fun _ h => (h r).2)] at h
  rw [sup_congr rfl fun t m => congrArg (twist t <| lat ·) (E.polys_fst (v := (t + v) / M) (by have := nonneg_of_mem_steps q t m; positivity))] at h
  convert mul_le_mul_of_nonneg_left h M.cast_nonneg using 1
  · refine (E.len_eq ..).trans ?_
    simp only [Component.Grid.van, Cone.van, inf_singleton, Cone.swap, e]; rfl
  · rw [mul_add, mul_div_assoc]; rfl

theorem rowBound_swap [HasModels F] (h : ∀ᶠ Λ in fresh W, ColumnRule F Λ X a) : F.grids.swap.RowBound X a := fun Θ p η q => by
  obtain ⟨S, c, o, k⟩ := exists_common_sites X.source X.kernel
  obtain ⟨v, pos, near⟩ := ((by fun_prop : ContinuousAt (fun v => F.w X.rank * ((Θ + v) ^ 2 / 2 + a * (Θ + v))) 0).eventually_lt_const
    (lt_add_of_pos_right _ (by positivity : 0 < η / 3))).exists_gt
  refine eventually_map.2 (eventually_grid.2 ?_)
  filter_upwards [h, eventually_disjoint c] with Λ h d
  filter_upwards [eventually_disjoint c] with Λ' d'
  filter_upwards [h ⟨inferInstance, by sites, by sites, X.kernel_le, X.sampled_source_kernel⟩ Θ p v pos (η / 3) (by positivity) _ (nonneg_of_mem_steps (Θ := Θ) pos),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop Θ] with M h l
  filter_upwards [h, (tendsto_const_div_atTop_nhds_zero_nat (M * (4 * M) : ℝ)).eventually_le_const (by positivity : 0 < η / 3)] with n h small E c
  refine ((drawMean F).mono_ae (E.ae_column c p l pos (by sites) (by sites)) ((Bdd.const _).mul ?_) ((Bdd.const _).mul ?_ |>.add (.const _))).trans ?_
  · simp only [Component.Grid.van, Cone.van, inf_singleton]; exact bdd_lenAt (lat_le_ball _) p _
  · exact bdd_lenAt (inf_le_of_right_le (lat_le_ball _)) p _
  rw [Weight.map_add, drawMean_apply F fun l y x => columnLen F Λ M X.kernel X.source Θ v (steps Θ v) l y (x c)]
  simp only [Weight.pow_eval, Weight.const, Weight.IsMean.mass_eq, add_zero] at near ⊢; linarith

end RankTwoForms.Points.Grid
