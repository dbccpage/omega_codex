import Gln.GaussianModel.MaassForms.Variety.IntersectionForm.Main
import Gln.GaussianModel.RankTwo.FatPointMass.Volumes.HullMeans

noncomputable section
namespace RankTwoForms.Mass.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology

section
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y V : ∀ n, Sys (Ω n)} {m d Λ Λ' : ℝ}

theorem tendsto_width (x : 𝓕.Over X) (l : 0 ≤ Λ) : Tendsto (fun a : ℝ => 𝓕.hullAt X (fun _ => a) Λ) (𝓝[>] 0) (𝓝 (𝓕.hull X Λ)) :=
  (tendsto_hullAt x l).comp ((continuous_pi fun _ : Fin 2 => continuous_id (X := ℝ)).continuousWithinAt.tendsto_nhdsWithin fun _ p _ => p)

variable (𝓕) in
structure Fills (Y X : ∀ n, Sys (Ω n)) : Prop where
  right : 𝓕.Over X
  sub {σ : ℝ} : σ < 1 → ∀ᶠ n in 𝓕.𝒰, (Y n).IsSub (𝓕.const n) (X n) ∧ σ * (X n).rank ≤ (Y n).rank

namespace Fills
variable (h : Fills 𝓕 Y X)
include h

theorem left : 𝓕.Over Y := h.right.sub one_half_pos (h.sub one_half_lt_one)

theorem mul (v : 𝓕.Over V) : Fills 𝓕 (V * Y) (V * X) := ⟨v.mul h.right, fun s => by
  filter_upwards [h.sub s, v] with n h v
  exact ⟨h.1.mul_left v.1, by simpa [mul_left_comm _ (V n).rank, v.3] using h.2⟩⟩

theorem mono (l : 0 ≤ Λ) (le : Λ ≤ Λ') : 𝓕.hull X Λ - 𝓕.hull Y Λ ≤ 𝓕.hull X Λ' - 𝓕.hull Y Λ' := by
  have t {Z} (z : 𝓕.Over Z) := (tendsto_hullOver .univ z (l.trans le)).sub (tendsto_hullOver .univ z l)
  have : 1 * (𝓕.hullOver .univ Y Λ' - 𝓕.hullOver .univ Y Λ) ≤ 𝓕.hullOver .univ X Λ' - 𝓕.hullOver .univ X Λ := by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _) ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with σ s
    exact le_of_tendsto_of_tendsto' ((t h.left).const_mul σ) (t h.right) fun T =>
      hullIn_sub_le (T.over.mul h.right) s.1 ((h.mul T.over).sub s.2) (T.unit_pos _) l le
  simp only [hullOver_univ, h.left, h.right, l, l.trans le] at this
  linarith

theorem profile (v : 𝓕.Over V) (r : 𝓕.Rational (V * X)) (b : ∀ i, 𝓕.deg (V * X) i ≤ d) (p : 0 < m) (full : ∀ Λ ≥ 0, min m Λ ≤ 𝓕.hull V Λ) :
    Profile m (d ^ 2) (𝓕.hull (V * X)) (𝓕.hull (V * Y)) where
  pos := p
  lower l := (full _ l).trans ((covers_mul v h.left).hull_le (v.mul h.left) v l)
  sub l := by linarith [(h.mul v).mono le_rfl l, hull_nonneg r.over le_rfl, price_hull_le_parameter₂ (v.mul h.left) le_rfl]
  le := price_hull_le_parameter₂ r.over
  mono := (h.mul v).mono
  sq l := by
    have := hull_pow_le r l
    grw [volume_eq_vol (.cls _), Cycles.vol_cls_le r, Fin.prod_univ_two, mul_le_mul (b 0) (b 1) (deg_nonneg ..) ((deg_nonneg ..).trans (b 0))] at this
    simpa [sq] using this

end Fills
end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {u : ℕ → ℕ} {a Λ : ℝ} (t : Tendsto u (hyperfilter ℕ) atTop)
include t

theorem tendsto_term {X} (x : (V.family.scale u).Over X) (p : 0 < a) (l : 0 ≤ Λ) :
    Tendsto (fun n => V.hull (X n) (fun _ => a * u n) (Λ * u n ^ 2) / u n ^ 2) (hyperfilter ℕ) (𝓝 ((V.family.scale u).hullAt X (fun _ => a) Λ)) :=
  (Volume.tendsto_term_hull x (fun _ => p) l).congr' ((t.eventually_ge_atTop 1).mono fun n h => by simp [h])

theorem le_hull_pow {X} {M : ℕ} (x : V.family.Rational fun _ => X) (v : 1 ≤ V.family.vol (V.family.cls fun _ => X)) (p : 0 < M) (l : 0 ≤ Λ) :
    min ((M : ℝ) ^ 2) Λ ≤ (V.family.scale u).hull (fun n => X ^ (M * u n)) Λ := by
  have o : (V.family.scale u).Over fun n => X ^ (M * u n) := x.over.pows _
  have q : (0 : ℝ) < M := by positivity
  refine le_of_forall_sub_le fun ε e => ge_of_tendsto ((tendsto_width o l).comp (Volume.tendsto_mul_nhdsGT q)) ?_
  filter_upwards [hasVolume x (Λ / M ^ 2) (by positivity) (ε / M ^ 2) (by positivity), self_mem_nhdsWithin] with η h (z : 0 < η)
  refine ge_of_tendsto (tendsto_term t o (mul_pos q z) l) ?_
  filter_upwards [(t.const_mul_atTop' p).eventually h, t.eventually_gt_atTop 0] with n h z
  have h := (abs_le.1 h).1
  grw [volume_eq_vol (.cls _), ← v] at h
  rw [hullAt] at h
  simp only [Variety.family_term, Variety.family_unit, Pi.pow_apply, Fintype.card_fin, one_pow, mul_one, div_one, lim_const] at h
  rw [show Λ / M ^ 2 * (M * u n : ℕ) ^ 2 = Λ * u n ^ 2 by push_cast; field_simp, show η * (M * u n : ℕ) = M * η * u n by push_cast; ring,
    ← div_self (pow_pos q 2).ne', min_div_div_right (sq_nonneg _), Nat.cast_mul, mul_pow, div_mul_eq_div_div_swap, ← neg_div, ← sub_div,
    div_le_div_iff_of_pos_right (pow_pos q 2)] at h
  linarith

end RankTwoForms.Mass.Volumes
