import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NormalGeneration.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv.IntegralThetaCharacteristics
open Complex
open SiegelFamily (sym siegel IsClassicalThetaFunction classicalThetaSeries)
open scoped Real

variable {g d : ℕ} {τ : sym g}

theorem th_congr {c c' : Fin g → ℤ} (h : ∀ i, (d : ℤ) ∣ c i - c' i) : th d c τ = th d c' τ := by
  choose k hk using h
  funext z
  simp only [th]
  refine (tsum_congr fun ν => ?_).trans ((Equiv.addRight k).tsum_eq _)
  have h1 : ∀ i, (d * ν i + c i : ℤ) = d * (Equiv.addRight k ν) i + c' i := fun i => by
    simp only [Equiv.coe_addRight, Pi.add_apply]
    linear_combination hk i
  simp only [h1]

theorem theta_eq_classical_of_reduced (hd : 0 < d) (c : Fin g → Fin d) : th d (fun i => ((c i : ℕ) : ℤ)) τ = classicalThetaSeries d c τ := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  funext z
  simp only [th, classicalThetaSeries]
  refine tsum_congr fun ν => ?_
  congr 1
  simp only [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp

def res (hd : 0 < d) (c : Fin g → ℤ) : Fin g → Fin d := fun i => ⟨(c i % d).toNat, by
  have h1 := Int.emod_lt_of_pos (c i) (Int.natCast_pos.2 hd)
  have h2 := Int.emod_nonneg (c i) (Int.natCast_pos.2 hd).ne'
  omega⟩

theorem res_dvd (hd : 0 < d) (c : Fin g → ℤ) (i) : (d : ℤ) ∣ c i - ((res hd c i : ℕ) : ℤ) := by
  have h2 := Int.emod_nonneg (c i) (Int.natCast_pos.2 hd).ne'
  have h3 : ((res hd c i : ℕ) : ℤ) = c i % d := Int.toNat_of_nonneg h2
  rw [h3]
  exact ⟨c i / d, by linear_combination -Int.emod_add_mul_ediv (c i) d⟩

theorem th_eq_res (hd : 0 < d) (c : Fin g → ℤ) : th d c τ = classicalThetaSeries d (res hd c) τ := by
  rw [← theta_eq_classical_of_reduced hd, th_congr (res_dvd hd c)]

theorem cl_th (hS : SiegelFamily.StSeries) (hd : 0 < d) (hτ : τ ∈ siegel g) (c : Fin g → ℤ) (u : Fin g → ℂ) :
    IsClassicalThetaFunction d τ u fun z => th d c τ (z + u) := by
  rw [th_eq_res hd]
  exact (((hS g).2.2 d _ hd).2 τ hτ).2 u

theorem analytic_th (hS : SiegelFamily.StSeries) (hd : 0 < d) (hτ : τ ∈ siegel g) (c : Fin g → ℤ) :
    AnalyticOnNhd ℂ (th d c τ) Set.univ := by
  rw [th_eq_res hd]
  intro z _
  exact AnalyticAt.comp (f := fun z : Fin g → ℂ => (τ, z)) (((hS g).2.2 d (res hd c) hd).1 (τ, z) hτ)
    (analyticAt_const.prod analyticAt_id)

theorem th_indep (hB : SiegelFamily.StBasis) (hd : 0 < d) (hτ : τ ∈ siegel g) {ι : Type} [Fintype ι] (c : ι → Fin g → ℤ)
    (hc : ∀ m m', (∀ i, (d : ℤ) ∣ c m i - c m' i) → m = m') (k : ι → ℂ) (h : ∀ z, ∑ m, k m * th d (c m) τ z = 0) (m : ι) :
    k m = 0 := by
  have h1 := (hB g d τ 0 hd hτ).1.comp (fun m => res hd (c m)) fun m m' hm => hc m m' fun i => by
    have h2 := res_dvd hd (c m) i
    have h3 := res_dvd hd (c m') i
    have h4 : res hd (c m) = res hd (c m') := hm
    rw [h4] at h2
    simpa using dvd_sub h2 h3
  refine Fintype.linearIndependent_iff.1 h1 k ?_ m
  funext z
  simpa [th_eq_res hd, Finset.sum_apply] using h z

theorem mem_of_dual (hB : SiegelFamily.StBasis) (hd : 0 < d) (hτ : τ ∈ siegel g) {w : Fin g → ℂ} {s : Set ((Fin g → ℂ) → ℂ)}
    (h : ∀ ξ : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ℂ, (∀ f ∈ s, ξ f = 0) → ∀ c, ξ (fun z => th d c τ (z + w)) = 0) {f} (hf : IsClassicalThetaFunction d τ w f) :
    f ∈ Submodule.span ℂ s := by
  by_contra hn
  obtain ⟨ξ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨k, hk⟩ := (hB g d τ w hd hτ).2 f hf
  have h3 : f = ∑ c, k c • fun z => th d (fun i => ((c i : ℕ) : ℤ)) τ (z + w) := by
    funext z
    simp [hk, theta_eq_classical_of_reduced hd, Finset.sum_apply]
  apply h1
  rw [h3, map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_smul, h ξ (fun f hf => h2 (Submodule.subset_span hf)), smul_zero]

theorem dual_product (hP : KProduct) {e a b : ℕ} (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (hτ : τ ∈ siegel g)
    (ξ : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ℂ) (α β : Fin g → ℤ) (w t : Fin g → ℂ) :
    ξ ((fun z => th (e * a) α τ (z + (w + b • t))) * fun z => th (e * b) β τ (z + (w - a • t))) =
      ∑ μ : Fin g → Fin (a + b), ξ (fun z => th (e * (a + b)) (fun i => α i + β i + e * a * (μ i : ℕ)) τ (z + w)) *
        th (e * a * b * (a + b)) (fun i => b * α i - a * β i + e * a * b * (μ i : ℕ)) τ t := by
  have hab : (a : ℂ) + b ≠ 0 := by exact_mod_cast (Nat.add_pos_left ha b).ne'
  simp only [mul_comm (ξ _), ← smul_eq_mul, ← map_smul, ← map_sum]
  congr 1
  funext z
  have h1 : (fun i => (a * (z + (w + b • t)) i + b * (z + (w - a • t)) i) / (a + b)) = z + w := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    field_simp
    ring
  have h2 : (fun i => ((z + (w + b • t)) i - (z + (w - a • t)) i) / (a + b)) = t := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    field_simp
    ring
  have h3 := hP g e a b α β τ (z + (w + b • t)) (z + (w - a • t)) he ha hb hτ
  rw [h1, h2] at h3
  simp only [smul_eq_mul, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply]
  rw [h3]
  exact Finset.sum_congr rfl fun μ _ => mul_comm _ _

theorem fin_eq_of_dvd {n : ℕ} {x y : Fin n} (h : (n : ℤ) ∣ ((x : ℕ) : ℤ) - (y : ℕ)) : x = y := by
  have h1 := x.2
  have h2 := y.2
  have h3 := Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

end AbelianMotives.ClassicalResults₂.Cv.IntegralThetaCharacteristics
