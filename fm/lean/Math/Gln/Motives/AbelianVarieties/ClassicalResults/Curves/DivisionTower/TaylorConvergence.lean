import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Filter Topology

namespace Sums

def taylorSeries (F : ℂ → ℂ) : PowerSeries ℂ := .mk fun n => iteratedDeriv n F 0 / n.factorial

variable {F G : ℂ → ℂ}

theorem taylorSeries_congr (h : F =ᶠ[𝓝 0] G) : taylorSeries F = taylorSeries G := by
  ext n; simp only [taylorSeries, PowerSeries.coeff_mk, h.iteratedDeriv_eq n]

theorem taylorSeries_const (c : ℂ) : taylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  rw [taylorSeries, PowerSeries.coeff_mk, iteratedDeriv_const, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

theorem taylorSeries_id : taylorSeries (fun t => t) = PowerSeries.X := by
  ext n
  rw [taylorSeries, PowerSeries.coeff_mk, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  split_ifs with h <;> simp [h]

theorem constantCoeff_taylorSeries : (taylorSeries F).constantCoeff = F 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, taylorSeries, PowerSeries.coeff_mk]; simp

theorem taylorSeries_add (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    taylorSeries (F + G) = taylorSeries F + taylorSeries G := by
  ext n
  simp only [taylorSeries, PowerSeries.coeff_mk, map_add]
  rw [iteratedDeriv_add hF.contDiffAt hG.contDiffAt, add_div]

theorem taylorSeries_mul (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) :
    taylorSeries (F * G) = taylorSeries F * taylorSeries G := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [taylorSeries, PowerSeries.coeff_mk]
  rw [iteratedDeriv_mul hF.contDiffAt hG.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose ℂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  have h (m : ℕ) : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have := h n
  have := h i
  have := h (n - i)
  field_simp

theorem hasSum_taylorSeries (hF : AnalyticAt ℂ F 0) :
    ∀ᶠ t in 𝓝 0, HasSum (fun n => (taylorSeries F).coeff n * t ^ n) (F t) := by
  filter_upwards [hasFPowerSeriesAt_iff.1 hF.hasFPowerSeriesAt] with t ht
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add] at ht
  simp only [taylorSeries, PowerSeries.coeff_mk]
  convert ht using 2
  exact mul_comm _ _

def taylorHom {A : Type} [CommRing A] (p : ℂ → A →+* ℂ) (h : ∀ f, AnalyticAt ℂ (fun t => p t f) 0) :
    A →+* PowerSeries ℂ where
  toFun f := taylorSeries fun t => p t f
  map_one' := by simp only [map_one, taylorSeries_const]
  map_zero' := by simp only [map_zero, taylorSeries_const]
  map_add' f f' := by simp only [map_add]; exact taylorSeries_add (h f) (h f')
  map_mul' f f' := by simp only [map_mul]; exact taylorSeries_mul (h f) (h f')

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ} {C : Tower ℓ g r}

theorem eq_of_parameter (hC : C.level 0 = Algebra.adjoin Qbar (Set.range C.y)) (hP : Parameter C)
    (α β : C.A →+* PowerSeries ℂ) (hc : ∀ c, α (algebraMap Qbar C.A c) = β (algebraMap Qbar C.A c))
    (αt : α C.t = .X) (βt : β C.t = .X) (αy : ∀ i, .X ∣ α (C.y i)) (βy : ∀ i, .X ∣ β (C.y i)) :
    ∀ f ∈ C.level 0, α f = β f := by
  have key (n : ℕ) : ∀ f ∈ C.level 0, PowerSeries.X ^ n ∣ α f - β f := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy (i) : C.y i ∈ C.level 0 := hC ▸ Algebra.subset_adjoin ⟨i, rfl⟩
      intro f hf
      rw [hC] at hf
      induction hf using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨G, hG, H, e⟩ := hP i
        rw [e]
        simp only [map_add, map_mul, map_sum, αt, βt]
        rw [add_sub_add_comm, ← mul_sub, ← Finset.sum_sub_distrib]
        refine dvd_add (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih G hG)) (Finset.dvd_sum fun k _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun l _ => ?_
        obtain ⟨a, ha⟩ := ih _ (hy k)
        obtain ⟨b, hb⟩ := ih _ (hy l)
        obtain ⟨c, hc⟩ := ih _ (H k l).2
        obtain ⟨u, hu⟩ := αy l
        obtain ⟨v, hv⟩ := βy k
        refine ⟨a * u * α (H k l) + v * b * α (H k l) + v * β (C.y l) * c, ?_⟩
        calc _ = (α (C.y k) - β (C.y k)) * α (C.y l) * α (H k l) + β (C.y k) * (α (C.y l) - β (C.y l)) * α (H k l)
              + β (C.y k) * β (C.y l) * (α (H k l) - β (H k l)) := by ring
          _ = _ := by rw [ha, hb, hc, hu, hv]; ring
      | algebraMap c => simp [hc]
      | add x y _ _ a b => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add a b
      | mul x y _ _ a b =>
        rw [map_mul, map_mul, show α x * α y - β x * β y = α x * (α y - β y) + (α x - β x) * β y by ring]
        exact dvd_add (b.mul_left _) (a.mul_right _)
  intro f hf
  ext n
  rw [← sub_eq_zero, ← map_sub]
  exact PowerSeries.X_pow_dvd_iff.1 (key (n + 1) f hf) n n.lt_succ_self

theorem analyticAt_point {d δ e period betti} (T : Analytic' C δ e period betti) (G : Generic' C d δ)
    (hZ : T.NoZero) (hT : T.ExistsTheta) (f : C.A) : AnalyticAt ℂ (fun t => T.point (T.γ t) f) 0 := by
  obtain ⟨j, hj⟩ := G.exists_level f
  obtain ⟨k, φ, hφ, h⟩ := hT j f hj
  have : AnalyticAt ℂ (fun t => φ (T.γ t) / T.θ none (T.γ t) ^ k) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [T.inverse, T.analyticAt.eventually_analyticAt] with t ht hγ
    exact ((hφ.differentiable _).comp t hγ.differentiableAt).div
      ((((T.isTheta none).differentiable _).comp t hγ.differentiableAt).pow k)
      (pow_ne_zero k (T.θ_ne hZ _ ht.1))
  refine this.congr ?_
  filter_upwards [T.inverse] with t ht using (h _ ht.1).symm

end Sums

open Sums in
theorem lSums (ℓ : ℕ) [Fact ℓ.Prime] (g r : ℕ) : LSums ℓ g r := by
  intro hO C d δ e period betti T G hF hP hZ hT f
  have an := analyticAt_point T G hZ hT
  let α : C.A →+* PowerSeries ℂ := taylorHom (fun t => T.point (T.γ t)) an
  let β : C.A →+* PowerSeries ℂ := (PowerSeries.map e).comp C.taylor.toRingHom
  have hα (u) : α u = taylorSeries fun t => T.point (T.γ t) u := rfl
  have hβ (u) : β u = PowerSeries.map e (C.taylor u) := rfl
  have β0 (u) : (β u).constantCoeff = e (C.taylor u).constantCoeff := by
    rw [hβ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h0 (u) : (α u).constantCoeff = (β u).constantCoeff := by
    rw [β0, hα, constantCoeff_taylorSeries, T.γ_zero, T.point_zero]
  have βy (i) : (β (C.y i)).constantCoeff = 0 := by rw [β0, G.origin, map_zero]
  have level0 : ∀ u ∈ C.level 0, α u = β u := by
    refine eq_of_parameter G.level_zero hP α β (fun c => ?_) ?_ ?_
      (fun i => PowerSeries.X_dvd_iff.2 ((h0 _).trans (βy i))) (fun i => PowerSeries.X_dvd_iff.2 (βy i))
    · rw [hα, hβ, AlgHom.commutes, ← PowerSeries.C_eq_algebraMap, PowerSeries.map_C, ← taylorSeries_const]
      refine taylorSeries_congr ?_
      filter_upwards [T.inverse] with t ht using T.point_const c _ ht.1
    · rw [hα, ← taylorSeries_id]
      refine taylorSeries_congr ?_
      filter_upwards [T.inverse] with t ht using ht.2
    · rw [hβ, G.taylor_t, PowerSeries.map_X]
  have all : α f = β f := by
    obtain ⟨j, hj⟩ := G.exists_level f
    obtain ⟨a, ha⟩ := hO C d δ G (PowerSeries ℂ) j (α.comp (C.level j).val.toRingHom) β fun u hu => level0 u hu
    replace ha : ∀ u : C.level j, α u = β (C.deck a u) := ha
    by_cases h : ∀ b, a ≠ ℓ ^ j • b
    · obtain ⟨n, u, w, e1⟩ := hF j a h
      have := congrArg (fun x => (β x).constantCoeff) e1
      simp only [map_sum, map_mul, map_sub, map_one, ← ha, h0, sub_self, zero_mul, Finset.sum_const_zero] at this
      exact absurd this zero_ne_one
    · obtain ⟨b, hb⟩ := not_forall.1 h
      rw [ha ⟨f, hj⟩, not_not.1 hb, Tower.mem_level.1 hj]
  filter_upwards [T.inverse, hasSum_taylorSeries (an f)] with t ht hs
  refine ⟨ht.1, ?_⟩
  rw [← hα, all, hβ] at hs
  simpa only [PowerSeries.coeff_map] using hs

end AbelianMotives.ClassicalResults₂.Curves
