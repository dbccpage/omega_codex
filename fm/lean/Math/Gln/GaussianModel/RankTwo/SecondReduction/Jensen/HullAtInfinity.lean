import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.RegularRows
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullBound

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Congruence
open Lattices (G)

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {s : Set P} {A : P → K.Sub Unit} {M : K.Mod Unit} {Λ c : ℝ}

theorem eventually_hull_le [HasLim A] (h : (w.restrict s).MeanLossTendstoZero A) (rest : (w.restrict sᶜ).share A ⊤ < c) (b : M ≲ ball 0) (pos : 0 ≤ Λ) :
    ∀ᶠ θ in atTop, w.hull Λ (span M) A ≤ w.hullAt θ Λ M A + Λ * c := by
  obtain rfl | pos := pos.eq_or_lt
  · exact (eventually_ge_atTop 0).mono fun θ _ => by linarith [w.hull_le_mul 0 (span M) A, w.hullAt_nonneg θ 0 M A]
  wlog le : M ≤ ball 0
  · obtain ⟨t, le⟩ := b; simpa using this h rest le.within pos.le pos le
  replace le := le_lat_span le
  have split := (w.restrict s).hull_add_le (v := w.restrict sᶜ) (Λ := Λ) (N := span M) (A := A)
  grw [w.restrict_add_compl, (w.restrict sᶜ).hull_mono_left A le_rfl le_top, (w.restrict sᶜ).hull_le_mul] at split
  filter_upwards [((Weight.tendsto_hullAt_atTop h Λ (span M)).add (tendsto_len_div_atTop M)).eventually_const_le
    (u := w.hull Λ (span M) A - Λ * c + rk (span M)) (by nlinarith), eventually_gt_atTop 0] with θ near θ0
  have : θ * (w.restrict s).hullAt θ Λ (lat (span M)) A + len M (ball θ) - θ * rk (span M) ≤ θ * w.hullAt θ Λ M A := by
    rw [Weight.mul_hullAt _ _ _ _ _, Weight.mul_hullAt _ _ _ _ _]
    refine w.le_lenHull fun J l v => ?_
    have a := (w.restrict s).lenHull_le_inf Λ (lat (span M)) (vanish (lat (span M)) A fun _ => θ) (J ⊔ ball θ)
    rw [inf_comm, sup_inf_assoc_of_le _ (l.trans le), inf_comm, lat_inf_ball _ θ0.le, Weight.lenShare_sup_of_le _ fun _ => le_sup_left] at a
    have b : (w.restrict s).lenShare (vanish (lat (span M)) A fun _ => θ) J ≤ w.lenShare (vanish M A fun _ => θ) J :=
      (Weight.lenShare_mono (C := vanish M A fun _ => θ) _ (fun _ => by unfold vanish; gcongr) le_rfl).trans (w.restrict_le s _ (bdd_len J (vanish M A fun _ => θ)) fun _ => len_nonneg ..)
    nlinarith [len_triangle (lat (span M)) (M ⊔ ball θ) (J ⊔ ball θ), len_sup_right M J (ball θ), len_eq_of_le_left le (ball θ), len_lat_ball (span M) θ0.le]
  refine le_of_mul_le_mul_left ?_ θ0
  linear_combination this + θ * near + mul_div_cancel₀ (len M (ball θ)) θ0.ne'

theorem eventually_loss_le (h : (w.restrict s).MeanLossTendstoZero A) (rest : (w.restrict sᶜ).share A ⊤ < c) (Y) :
    ∀ᶠ θ in atTop, (w fun z => exc Y (A z) - excMod θ Y (A z)) ≤ c := by
  filter_upwards [(h 1 (.pi fun _ => Y)).eventually_le_const (sub_pos.2 rest), eventually_gt_atTop 0] with θ le pos
  have eq (X : Fin 1 → K.Sub Unit) : exc (Lin.Sub.pi X) (.pi fun _ => Y) - excMod θ (.pi X) (.pi fun _ => Y) = exc Y (X 0) - excMod θ Y (X 0) := by
    simp [excMod_eq_excess _ _ pos, excess_pi₂, excess_swap₂ (X 0) Y, excess_swap₂ (redMod θ (X 0)) (redMod θ Y)]
  simp only [eq, Weight.pow_succ_apply, Weight.pow_zero_apply, Fin.cons_zero] at le
  have := (w.restrict sᶜ).mono (f := fun z => exc Y (A z) - excMod θ Y (A z)) (g := fun z => exc ⊤ (A z))
    (fun z => (sub_le_self _ (excMod_nonneg _ _)).trans (excess_mono₃ le_top le_rfl)) (by simp only [excMod_eq_excess _ _ pos]; fun_prop)
  rw [← w.restrict_add_compl s, Weight.add_apply]; rw [Weight.share] at le; linarith

theorem share_infinity_lt (p : RayPrime) {Q : Type} {𝒰 𝒱 r} {A : G × Q → K.Sub Unit} (sys : Rows.IsSystem 𝒰 𝒱 ⊤ A r) (u : (𝒰 : Filter ℝ) ≤ atTop) :
    (((Rows.mean 𝒰).prod (ultrafilterLimitMean 𝒱)).restrict {z | Affine p z.1}ᶜ).share A ⊤ < 2 * r / p := by
  have r0 := sys.pos
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  have le := le_of_tendsto (Rows.tendsto_mean u _) (((eventually_affine p).filter_mono u).mono fun _ h => h.le)
  calc _ ≤ Rows.mean 𝒰 fun g => |(ultrafilterLimitMean 𝒱 fun q => exc ⊤ (A (g, q))) - r| + r * if Affine p g then 0 else 1 := by
        rw [Weight.share, Weight.restrict_apply, Weight.prod_apply]; simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq]
        refine Weight.mono _ fun g => ?_
        by_cases k : Lattices.coord g 1 1 ∈ p.asIdeal <;> simp [Affine, k, ← sub_le_iff_le_add, le_abs_self]
    _ < _ := by grw [Weight.map_add, sys.rank, Weight.const_mul, le]; field_simp; linarith

end RankTwoForms.Integers.Jensen
