import Gln.GaussianModel.MaassForms.Variety.StableHull.Main

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology

theorem General.exists_share {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X T V : Sys Ω} {s P P₀ Λ L : ℝ} (h : k.Rich) (x : X.Over k F)
    (t : T.Over k F) (v : V.Over k F) (s0 : 0 < s) (p0 : 0 ≤ P₀) (p : P₀ ≤ P) (l : 0 ≤ Λ) (l' : 0 < L) : ∃ σ,
      X.hull k Λ ≤ (T * X).hull k L / s + Λ * σ ∧
        σ * ((T * V).hull k (s * P) - s * P₀) ≤ s * ((X * V).hull k P - (X * V).hull k P₀) + s * P * ((T * X).hull k L / L) := by
  have p1 := p0.trans p
  have sp := mul_nonneg s0.le p1
  have x0 := x.pos; have t0 := t.pos; have v0 := v.pos
  obtain ⟨K, sub, eq, -⟩ := Sys.exists_minimiser (x.mul t).source l'.le
  obtain ⟨Y, _, y, -, tame, -, corank⟩ := Petridis.exists_tame h x.top t.top sub (s * T.rank) (s * T.rank)
  have yv := Sys.source_mem_mul y.source v.source
  obtain ⟨Z, z, eq', -⟩ := Sys.exists_minimiser yv p1
  rw [(x.mul t).raw_eq_rank_mul_hull, Sys.rank_mul] at eq
  rw [mul_comm T X]
  refine ⟨Y.rank / X.rank, ?_, ?_⟩
  · have a := y.cost_raw_le_size_sub_add_mul_rank l
    rw [x.raw_eq_rank_mul_hull] at a
    have b : s * (X.size - Y.size) ≤ X.rank * (X * T).hull k L := le_of_mul_le_mul_left (by linarith [mul_nonneg l'.le K.rank_nonneg]) t0
    field_simp; linarith [mul_le_mul_of_nonneg_left a s0.le]
  have a := tame V Z v.top z _ sp
  rw [Sys.rank_mul_hull (Sys.source_mem_mul yv t.source) sp] at a
  grw [Sys.hull_le (X := Z * T) (Sys.source_mem_mul z.source t.source) sp] at a
  swap; exact Sys.rank_nonneg _
  have b := Sys.unnormalizedHull_le_mul h (t.mul v).source y.source sp
  rw [(t.mul v).raw_eq_rank_mul_hull, show T * V * Y = Y * V * T by ac_rfl] at b
  have c := (y.mul_right v.source).unnormalisedHull_sub_le (x.mul v).source p0 p
  grw [(x.mul v).raw_eq_rank_mul_hull, (x.mul v).raw_eq_rank_mul_hull, Sys.raw_le_mul_rank yv p0] at c
  have d : K.rank ≤ X.rank * T.rank * ((X * T).hull k L / L) := by rw [← mul_div_assoc, le_div_iff₀ l']; linarith [sub.size_le]
  simp only [Sys.rank_mul, eq'] at a b c
  rw [div_mul_eq_mul_div, div_le_iff₀ x0]
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left c (mul_pos s0 t0).le, mul_le_mul_of_nonneg_left d (mul_nonneg sp v0.le)]) (mul_pos t0 v0)

namespace Varieties
open Yomdin
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X K : ∀ n, Sys (Ω n)} {κ : I → ℝ} {θ σ Λ L D : ℝ}
  (h : 𝓕.Absorbed X κ) (p : ∀ n, 0 < κ n) (x : 𝓕.Over X)
include h p x

theorem Absorbed.hullIn_le_hull (θ0 : 0 < θ) (θ1 : θ < 1) (l : 0 ≤ Λ) (l' : 0 < L) :
    𝓕.hullIn X κ Λ ≤ 𝓕.hull X L / θ + Λ * (3 * (𝓕.hull X L / L)) / (1 - θ) := by
  have late := tendsto_hullOver .univ x l'.le
  simp only [Pad.unit_univ, hullOver_univ x l'.le] at late
  refine ge_of_tendsto' ((late.div_const θ).add ((((late.div_const L).const_mul 3).const_mul Λ).div_const _)) fun T => ?_
  obtain ⟨V, t, v, flat⟩ := (absorbed_iff x p).1 h
  have w := v.axes .univ
  have c0 : 0 < ∏ i, T.width i := Finset.prod_pos fun i _ => T.width_pos i
  have τ0 (n) : 0 < ∏ i, t n i := Finset.prod_pos fun i _ => v.pos n i
  have two : 2 < 3 / θ := by rw [lt_div_iff₀ θ0]; linarith
  have full := yomdin_at .univ T.over T.κ_pos c0 T.isPad.full (fun i _ => T.width_pos i) (fun i _ => T.even.tilt_le i) (fun n i _ => v.pos n i) v.box
  simp only [Finset.prod_div_distrib, ← mul_div_assoc] at full
  simp only [div_eq_mul_inv] at full
  rw [hullIn_unit (w.mul T.over) (w.unit T.κ_pos) (inv_pos.2 c0) (by positivity), mul_inv_cancel_right₀ c0.ne', div_inv_eq_mul,
    le_mul_iff_one_le_left c0, show (Fintype.card (Fin 2) + 1 : ℝ) = 3 by norm_num] at full
  have bend := (concaveOn_hullIn (w.mul x) (w.unit p)).slope_anti_adjacent (x := 1) (by simp) (two_pos.trans two).le one_lt_two two
  replace bend := (div_le_iff₀ (sub_pos.2 two)).1 (bend.trans (div_nonpos_of_nonpos_of_nonneg flat (by simp)))
  have A := tendsto_hullIn (T.over.mul x) T.κ_pos l'.le
  have B := tendsto_hullIn (w.mul T.over) (w.unit T.κ_pos) three_pos.le
  have C := (tendsto_hullIn (w.mul x) (w.unit p) (two_pos.trans two).le).sub (tendsto_hullIn (w.mul x) (w.unit p) zero_le_one)
  have pos := hullIn_nonneg (T.over.mul x) T.κ_pos l'.le
  refine (le_of_tendsto_of_tendsto (tendsto_hullIn x p l) ((A.div_const θ).add ((((C.const_mul θ).add ((A.div_const L).const_mul 3)).const_mul Λ).div
    (B.sub_const θ) (by linarith))) ?_).trans ?_
  · filter_upwards [x, T.over, w.prod, B.eventually_const_lt (θ1.trans_le full)] with n x pad box big
    have k0 := p n; have k1 := T.κ_pos n; have τ0 := τ0 n
    simp only [Pi.div_apply, Pi.mul_apply]
    generalize ∏ i, t n i = τ at *
    obtain ⟨σ, a, b⟩ := General.exists_share (s := θ * T.κ n / κ n) (P₀ := 1 * (κ n * τ)) (P := 3 / θ * (κ n * τ)) (𝓕.term n).rich x pad box (by positivity)
      (by positivity) (by gcongr; linarith) (mul_nonneg l k0.le) (mul_pos l' k1)
    rw [show θ * T.κ n / κ n * (3 / θ * (κ n * τ)) = 3 * (T.κ n * τ) by field_simp] at b
    refine le_trans (b := (T.sys n * X n).hull (𝓕.const n) (L * T.κ n) / T.κ n / θ + Λ * σ) ((div_le_div_of_nonneg_right a k0.le).trans_eq (by field_simp)) ?_
    rw [mul_div_assoc Λ]
    gcongr
    rw [le_div_iff₀ (sub_pos.2 big)]
    convert div_le_div_of_nonneg_right b (mul_pos k1 τ0).le using 1 <;> field_simp
  · gcongr
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos θ0.le (by rw [Flat] at flat; linarith))

theorem Absorbed.hullIn_le_of_hull (le : ∀ Λ, 0 ≤ Λ → 𝓕.hull X Λ ≤ D) (l : 0 ≤ Λ) : 𝓕.hullIn X κ Λ ≤ D := by
  have : Tendsto (fun θ : ℝ => D / θ) (𝓝[<] 1) (𝓝 (D / 1)) := tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
  refine (ge_of_tendsto this ?_).trans_eq (div_one D)
  filter_upwards [Ioo_mem_nhdsLT (one_pos (α := ℝ))] with θ ⟨θ0, θ1⟩
  refine (ge_of_tendsto (((((tendsto_id.const_div_atTop D).const_mul 3).const_mul Λ).div_const (1 - θ)).const_add (D / θ)) ?_).trans_eq (by simp)
  filter_upwards [eventually_gt_atTop 0] with L l'
  grw [h.hullIn_le_hull p x θ0 θ1 l l', le L l'.le]
  rfl

theorem Absorbed.hullIn_sub_le_of_hull (k : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (X n)) (share : Tendsto (fun n => (K n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ))
    (le : ∀ Λ, 0 ≤ Λ → σ * 𝓕.hull K Λ ≤ D) (l : 0 ≤ Λ) : σ * 𝓕.hullIn K κ Λ ≤ D := by
  obtain rfl | s := (ge_of_tendsto' share fun n => div_nonneg (K n).rank_nonneg (X n).rank_nonneg).eq_or_lt
  · simpa using le Λ l
  have half := k.and (((share.eventually_const_le (half_lt_self s)).and x).mono fun _ h => (le_div_iff₀ h.2.pos).1 h.1)
  simp only [← le_div_iff₀' s] at le ⊢
  exact (h.sub p x (half_pos s) half).hullIn_le_of_hull p (x.sub (half_pos s) half) le l

end Varieties
end Maass
