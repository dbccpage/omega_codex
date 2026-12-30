import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.PetridisFlag

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {B V M : ∀ n, Sys (Ω n)} {θ μ ν Λ L : ℝ}

theorem Split.petridis (b : 𝓕.Over B) (v : 𝓕.Over V) (m : 𝓕.Over M) (t0 : 0 < θ) (l0 : 0 < L) (n0 : 0 ≤ ν) (m0 : 0 ≤ μ) (le : μ ≤ Λ) (g : θ * μ ≤ 𝓕.hull (M * V) (θ * Λ)) :
    (𝓕.hull B ν - 𝓕.hull (B * V) L / θ) * (𝓕.hull (M * V) (θ * Λ) - θ * μ) ≤ ν * (θ * (𝓕.hull (B * M) Λ - 𝓕.hull (B * M) μ + 𝓕.hull (B * V) L / L * Λ)) := by
  classical
  have z := m0.trans le
  have late {X Λ} (x : 𝓕.Over X) (l : 0 ≤ Λ) : Tendsto (fun T : 𝓕.Pad => 𝓕.hullIn (T.sys * X) T.κ Λ) (𝓕.late .univ) (𝓝 (𝓕.hull X Λ)) := by
    simpa [hullOver_univ x l] using tendsto_hullOver .univ x l
  have pad {Λ} (l : 0 ≤ Λ) : Tendsto (fun T : 𝓕.Pad => 𝓕.hull (T.sys * (B * M)) Λ) (𝓕.late .univ) (𝓝 (𝓕.hull (B * M) Λ)) :=
    hullOver_univ (b.mul m) l ▸ (tendsto_hullOver_pad .univ (b.mul m) l).congr fun T => hullOver_univ (T.over.mul (b.mul m)) l
  have c := late (b.mul v) l0.le
  refine le_of_tendsto_of_tendsto' (((late b n0).sub (c.div_const _)).mul_const _) (((((pad z).sub (pad m0)).add ((c.div_const _).mul_const _)).const_mul _).const_mul _) fun T => ?_
  obtain ⟨σ, d, ρ, f⟩ := Change.exists_isFlags (r := fun _ => 1) (T.over.mul b) v T.κ_pos (fun _ => one_pos) l0
  specialize f θ t0
  simp only [mul_one, mul_assoc] at f
  have o := T.over.mul (b.mul m)
  have : σ θ * (𝓕.hull (M * V) (θ * Λ) - θ * μ) ≤ θ * (𝓕.hull (T.sys * (B * M)) Λ - 𝓕.hull (T.sys * (B * M)) μ + 𝓕.hullIn (T.sys * (B * V)) T.κ L / L * Λ) :=
    le_of_tendsto_of_tendsto' (((late (m.mul v) (by positivity)).sub_const _).const_mul _) ((((late o z).sub (late o m0)).add_const _).const_mul _) fun U => by
      simpa only [mul_one, mul_assoc, mul_left_comm U.sys T.sys, mul_left_comm U.sys B] using f.lower (U.over.mul m) U.κ_pos m0 le
  have w : d θ ≤ 𝓕.hullIn (T.sys * (B * V)) T.κ L / θ := (le_div_iff₀' t0).2 (by linarith [f.total, f.nonneg])
  have g := sub_nonneg.2 g
  grw [← this, ← mul_assoc ν]
  gcongr; linarith [f.hull n0]

theorem vol_ruzsa [Nonempty ι] {ξ η ρ : 𝓕.Cl} (x : Nef ξ) (y : Nef η) (r : Nef ρ) : 𝓕.vol (ξ + η) * 𝓕.vol ρ ≤ 𝓕.vol (ρ + ξ) * 𝓕.vol (ρ + η) := by
  have m0 := (r.add x).vol_nonneg; have v0 := (r.add y).vol_nonneg
  obtain b0 | b0 := r.vol_nonneg.eq_or_lt
  · rw [← b0, mul_zero]; positivity
  suffices ∀ θ > 𝓕.vol (ρ + η) / 𝓕.vol ρ, 𝓕.vol (ξ + η) ≤ θ * 𝓕.vol (ρ + ξ) from
    (le_div_iff₀ b0).1 (Degree.le_of_small (fun δ => (𝓕.vol (ρ + η) / 𝓕.vol ρ + δ) * 𝓕.vol (ρ + ξ)) (fun δ d => this _ (by linarith)) (by ring))
  intro θ big
  have t0 : 0 < θ := big.trans_le' (by positivity)
  by_contra! lt
  obtain ⟨Λ, e⟩ : ∃ Λ, θ * Λ = 𝓕.vol (ξ + η) := ⟨_, mul_div_cancel₀ _ t0.ne'⟩
  have le : 𝓕.vol (ρ + ξ) ≤ Λ := le_of_mul_le_mul_left (e ▸ lt.le) t0
  have gap : 0 < (𝓕.vol ρ - 𝓕.vol (ρ + η) / θ) * (𝓕.vol (ξ + η) - θ * 𝓕.vol (ρ + ξ)) := mul_pos (sub_pos.2 ((div_lt_comm₀ b0 t0).1 big)) (sub_pos.2 lt)
  have w0 := (x.add y).vol_nonneg
  obtain ⟨M, m, rfl⟩ := x.exists_cls
  obtain ⟨V, v, rfl⟩ := y.exists_cls
  obtain ⟨B, b, rfl⟩ := r.exists_cls
  obtain ⟨k, h₁, h₂, h₃, h₄⟩ := ((hull_slow b).and ((hull_slow (b.mul v)).and ((hull_slow (b.mul m)).and (hull_slow (m.mul v))))).exists
  simp only [volume_eq_vol (.cls _), Pi.mul_apply, mul_pow] at h₁ h₂ h₃ h₄
  refine gap.not_ge (ge_of_tendsto (x := atTop) (f := fun L : ℝ => 𝓕.vol (𝓕.cls B) * (θ * (𝓕.vol (𝓕.cls B + 𝓕.cls V) / L * Λ)))
    (by simpa using (((tendsto_const_nhds.div_atTop tendsto_id).mul_const Λ).const_mul θ).const_mul (𝓕.vol (𝓕.cls B))) ?_)
  filter_upwards [eventually_gt_atTop (𝓕.vol (𝓕.cls B + 𝓕.cls V))] with L l
  have l0 := v0.trans_lt l
  have := Split.petridis (𝓕 := 𝓕.scale k) (b.over.pows k) (v.over.pows k) (m.over.pows k) t0 l0 b0.le m0 le
  simpa only [Pi.mul_def, e, h₁ _ b0.le, h₂ _ l0.le, h₃ _ m0, h₃ _ (m0.trans le), h₄ _ w0, show 𝓕.cls (fun n => B n * V n) = _ from cls_mul b v,
    show 𝓕.cls (fun n => B n * M n) = _ from cls_mul b m, show 𝓕.cls (fun n => M n * V n) = _ from cls_mul m v,
    min_self, min_eq_left le, min_eq_left l.le, sub_self, zero_add, lt.le, forall_const] using this

end RankTwoForms.Hybrid
