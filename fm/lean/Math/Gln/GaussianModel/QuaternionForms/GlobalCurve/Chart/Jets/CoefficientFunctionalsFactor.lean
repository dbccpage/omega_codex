import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Defs

noncomputable section
namespace QuaternionForms.Global.Charts.Jets
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite
open scoped ENNReal PowerSeries
open PowerSeries (C X coeff)
variable {L E : Type} [CField L] [OpField E] {N : ℕ} {μ ν : E⟦X⟧ →+ E} {c : Const L →+* E} {π : ℕ → (Const L)⟦X⟧}

structure Level (N : ℕ) (μ : E⟦X⟧ →+ E) : Prop where
  mul (s x) : μ (s * C x) = μ s * x
  kill (s) : μ (X ^ N * s) = 0

namespace Level
variable (h : Level N μ)
include h

theorem comp (f : E⟦X⟧) : Level N (μ.comp (.mulLeft f)) :=
  ⟨by simp [← mul_assoc, h.mul], fun s => by simpa [← ((PowerSeries.commute_X f).pow_right N).left_comm] using h.kill (f * s)⟩

theorem left (x : E) : Level N ((AddMonoidHom.mulLeft x).comp μ) := ⟨by simp [mul_assoc, h.mul], by simp [h.kill]⟩

theorem congr {s t} (d : X ^ N ∣ s - t) : μ s = μ t := d.elim fun x e => by rw [← sub_eq_zero, ← map_sub, e, h.kill]

theorem eq_sum (s) : μ s = ∑ m ∈ .range N, μ (X ^ m) * coeff m s := by
  simp only [← h.mul, ← map_sum]
  exact h.congr (PowerSeries.X_pow_dvd_iff.2 fun m l => by simp [PowerSeries.coeff_X_pow, l])

theorem rank_le (x s) : ‖μ (C x * s)‖ ≤ N * ‖x‖ := by
  rw [h.eq_sum]
  exact (norm_sum_le_of_le _ (n := fun _ => ‖x‖) (by simp [← mul_assoc, rank_mul_le_mid])).trans (by simp)

theorem rk_le {J : RIdeal E⟦X⟧} {Y : RIdeal E} (l : ∀ s ∈ J, μ s ∈ Y) (s) : Rk (img (μ s)) Y ≤ SRk ⊤ J := by
  have e (x : Eᵐᵒᵖ) (s : E⟦X⟧) : x • s = s * C x.unop := by ext; simp
  let f : E⟦X⟧ →ₗ[Eᵐᵒᵖ] E := ⟨μ.toAddHom, fun x s => e x s ▸ h.mul ..⟩
  refine le_trans ?_ (Rk.comap_apply (φ := (C (R := E)).op) (X := ⊤) ⟨.id _, e⟩ (by simp) fun s _ => ⟨s, trivial, (sub_self s).symm ▸ J.zero_mem⟩).ge
  exact (Rk.mono_left (X' := .map f ⊤) (img_le.2 ⟨s, trivial, rfl⟩)).trans ((Rk.map_left ..).trans_le (Rk.anti_right l))

end Level

variable (le : ∀ x, ‖c x‖ ≤ ‖x‖)
include le

theorem Level.ext (h : Level N μ) (k : Level N ν) {H : Set (Poly (Const L))}
    (d : ∀ s ε, 0 < ε → ∃ φ ∈ H, ∃ p, ‖1 - p‖ < ε ∧ X ^ N ∣ s * C p - row (cs L) π φ)
    (e : ∀ φ ∈ H, μ (.map c (row (cs L) π φ)) = ν (.map c (row (cs L) π φ))) (s) : μ s = ν s := by
  rw [h.eq_sum, k.eq_sum]
  refine Finset.sum_congr rfl fun m _ => congrArg (· * _) (eq_of_forall_dist_le fun ε z => ?_)
  obtain ⟨φ, i, p, l, d⟩ := d (X ^ m) ε z
  replace d := map_dvd (PowerSeries.map c) d
  simp only [map_pow, map_sub, map_mul, PowerSeries.map_X, PowerSeries.map_C] at d
  replace e := (h.congr d).trans ((e φ i).trans (k.congr d).symm)
  replace e : μ (X ^ m) * c p = ν (X ^ m) * c p := by rwa [h.mul, k.mul] at e
  have := (rank_mul_le_right (μ (X ^ m) - ν (X ^ m)) _).trans ((le _).trans l.le)
  rwa [map_sub, map_one, mul_one_sub, sub_mul, e, sub_self, sub_zero, ← dist_eq_norm] at this

theorem exists_level (d : ∀ s ε, 0 < ε → ∃ φ p, ‖1 - p‖ < ε ∧ X ^ N ∣ s * C p - row (cs L) π φ) (t : Poly (Const L) →+ E)
    (mul : ∀ φ x, t (op x • φ) = t φ * c x) (ker : ∀ φ, X ^ N ∣ row (cs L) π φ → t φ = 0) :
    ∃ μ, Level N μ ∧ ∀ φ, μ (.map c (row (cs L) π φ)) = t φ := by
  have bound n : ∀ φ, (∀ i, n ≤ i → i < N → coeff i (row (cs L) π φ) = 0) → ‖t φ‖ ≤ ∑ i ∈ .range n, ‖coeff i (row (cs L) π φ)‖ := by
    induction n with
    | zero => exact fun φ z => by simpa using ker φ (PowerSeries.X_pow_dvd_iff.2 fun i => z i i.zero_le)
    | succ n ih =>
      intro φ z
      generalize e : coeff n (row (cs L) π φ) = x
      obtain ⟨s, r⟩ := OpField.regular x
      have a := ih (op (1 - s * x) • φ) fun i l k => by
        rw [row_mul, cs_apply, PowerSeries.coeff_mul_C]
        obtain rfl | l := l.eq_or_lt
        · simp [e, mul_sub, ← mul_assoc, r]
        · simp [z i l k]
      simp only [row_mul, cs_apply, PowerSeries.coeff_mul_C] at a
      grw [Finset.sum_le_sum fun i _ => rank_mul_le_left (coeff i (row (cs L) π φ)) _, mul, map_sub, map_one, mul_one_sub] at a
      rw [Finset.sum_range_succ, e]
      linarith [norm_sub_norm_le (t φ) (t φ * c (s * x)), rank_mul_le_right (t φ) (c (s * x)), le (s * x), rank_mul_le_right s x]
  have cont {ι : Type} {l : Filter ι} {ψ : ι → _} (h : ∀ i < N, Tendsto (fun n => coeff i (row (cs L) π (ψ n))) l (𝓝 0)) :
      Tendsto (fun n => ‖t (ψ n)‖) l (𝓝 0) := squeeze_zero (by simp) (fun n => bound N _ (by omega))
    (by simpa using tendsto_finsetSum (.range N) fun i m => (h i (Finset.mem_range.1 m)).norm)
  choose φ p near dv using fun m n : ℕ => d (X ^ m) (1 / (n + 1)) (by positivity)
  have lim m i (l : i < N) : Tendsto (fun n => coeff i (row (cs L) π (φ m n))) atTop (𝓝 (coeff i (X ^ m))) := by
    have : Tendsto (p m) atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (by simp) (fun n => (norm_sub_rev ..).trans_le (near m n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [mul_one] using (this.const_mul (coeff i (X ^ m))).congr fun n => by simpa [sub_eq_zero] using PowerSeries.X_pow_dvd_iff.1 (dv m n) i l
  choose Λ h using fun m => cauchySeq_tendsto_of_complete (u := fun n => t (φ m n)) <| cauchySeq_iff_tendsto_dist_atTop_0.2 <| by
    simpa [dist_eq_norm] using cont (l := atTop) (ψ := fun n : ℕ × ℕ => φ m n.1 - φ m n.2) fun i l => by
      simpa [prod_atTop_atTop_eq] using ((lim m i l).comp tendsto_fst).sub ((lim m i l).comp tendsto_snd)
  refine ⟨.mk' (fun s => ∑ m ∈ .range N, Λ m * coeff m s) (by simp [mul_add, Finset.sum_add_distrib]), ⟨by simp [Finset.sum_mul, mul_assoc],
    fun s => Finset.sum_eq_zero (s := .range N) (f := fun m => Λ m * coeff m (X ^ N * s)) fun m l => by simp [PowerSeries.coeff_X_pow_mul', (Finset.mem_range.1 l).not_ge]⟩, fun ψ => ?_⟩
  rw [AddMonoidHom.mk'_apply]
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun m _ => (h m).mul_const _) (tendsto_iff_norm_sub_tendsto_zero.2 ?_)
  simpa [mul] using cont (l := atTop) (ψ := fun n => ∑ m ∈ .range N, op (coeff m (row (cs L) π ψ)) • φ m n - ψ) fun i l => by
    simp only [map_sub, map_sum, row_mul, cs_apply]
    simpa [PowerSeries.coeff_X_pow, l] using
      (tendsto_finsetSum (.range N) fun m _ => (lim m i l).mul_const (coeff m (row (cs L) π ψ))).sub_const (coeff i (row (cs L) π ψ))

end QuaternionForms.Global.Charts.Jets
