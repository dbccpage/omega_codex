import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.MaassForms.RichFields.DirectIntegral

namespace RankTwoForms.Same.Places
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ T : Type} [Finite ι] [Finite κ] [MeasurableSpace T] (m : Mat ι κ) {θ : ℝ}

theorem lead_eq_red (t) (X : K.Sub ι) : lead t ((lat X).map m) = (red (X.comap .fst ⊓ (scalarRel t).comap (.pair .snd (m.comp .fst)))).map .snd := by
  rw [← fib_lat_map, lead, ← fib_inf_ball]
  congr 1; ext y
  have b (z : ι ⊕ κ → _) : z ∈ (ball 0 : K.Mod _) ↔ z ∈ (ball 0 : K.Mod ι).prod (ball 0) := by simp
  rw [Lin.Sub.mem_inf, ← mem_twist (t := t), twist_twist, add_neg_cancel, twist_zero]
  simp only [lat, Hom.map_inf, Hom.map_comap, Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap, b, Lin.Sub.mem_prod, Mat.pair_app]
  constructor
  · rintro ⟨⟨x, h, e⟩, k⟩
    exact ⟨Sum.elim x y, ⟨⟨by simpa using h.1, rel_scalarRel.2 (by simpa using e.symm)⟩, by simpa using h.2, by simpa⟩, by simp⟩
  · rintro ⟨z, ⟨⟨h, e⟩, k⟩, rfl⟩
    exact ⟨⟨_, ⟨h, by simpa using k.1⟩, by simpa using (rel_scalarRel.1 e).symm⟩, by simpa using k.2⟩

variable {u : Label K T} {v : Label K.Res T} {A : T → K.Sub ι} {X : K.Sub ι} (h : u.HasIntegral A X) (e : ∀ V, red (u V) = v V) (p : 0 < θ)
include h e p

theorem test_integral : test θ m X = ∫ t, test θ m (A t) ∂u.law := by
  have each t : rk (lead t ((lat X).map m)) = ∫ g, rk (lead t ((lat (A g)).map m)) ∂u.law := by
    simp only [lead_eq_red]
    rw [← Label.law_eq_of_rk_eq (v := v) (u := u) fun V => e V ▸ red.rk_eq _]
    exact ((((h.comap _).inf ((Label.hasIntegral_const fun V => by
      obtain ⟨S, -, o⟩ := exists_on (u V); exact (On.indep_compl o (on_scalarRel ..)).symm).comap _)).point red e).map _).rk_eq
  simp only [test_eq_integral _ _ p, each, intervalIntegral.integral_of_le zero_le_one]
  refine integral_integral_swap (.of_bound (Measurable.aestronglyMeasurable ?_) (Nat.card κ) (.of_forall fun _ => by simp [Function.uncurry, rk_le_card, abs_of_nonneg]))
  refine measurable_of_tendsto_metrizable (fun n => ((h.measurable.approx n).comp Prod.snd measurable_snd).measurable_bind
    (fun X (z : ℝ × T) => rk (lead (z.1 * θ) ((lat X).map m))) fun X => (monotone_rk_lead _).measurable.comp (by fun_prop)) (tendsto_pi_nhds.2 fun z => ?_)
  have c : Continuous fun X : K.Sub ι => rk (lead (z.1 * θ) ((lat X).map m)) := by simp only [lead_eq_red]; fun_prop
  exact (c.tendsto _).comp (h.measurable.tendsto_approx z.2)

theorem test_setIntegral {V} (s : MeasurableSet V) : exc ((redMod θ X).map m) (redMod θ ((u Vᶜ).pow κ)) = ∫ t in V, test θ m (A t) ∂u.law := by
  classical
  have k := u.hasIntegral_event (ι := κ) s.compl
  have eq (X : K.Sub ι) (Y) : exc ((redMod θ X).map m) (redMod θ Y) = test θ (m.comp .fst + .snd) (X.prod Y) - rk Y := by
    rw [test_eq_rk _ _ p, Lax.map_prod, map_prod_comp_add, exc, (redMod θ).rk_eq]
  rw [eq, test_integral _ (h.prod k) e p, k.rk_eq, ← integral_sub _ (integrable_rk k.measurable), ← integral_indicator s]
  · congr! with t; rw [← eq]; by_cases l : t ∈ V <;> simp [l, test_eq_rk _ _ p]
  exact (integrable_rk (h.prod k).measurable).mono' ((lipschitz_test _ p).continuous.comp_stronglyMeasurable (h.prod k).measurable).aestronglyMeasurable
    (.of_forall fun _ => (abs_of_nonneg (test_nonneg _ _ p.le)).trans_le (test_le_rk _ _ p))

end RankTwoForms.Same.Places
