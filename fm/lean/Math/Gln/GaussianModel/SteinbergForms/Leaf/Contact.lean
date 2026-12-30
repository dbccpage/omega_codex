import Gln.GaussianModel.SteinbergForms.Leaf.Period.BoundedPoints

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset Filter
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} [NeZero n] {S : Type} {𝒰 : Ultrafilter S}

theorem Roots.exists_height_eq (c : K) : ∃ x : Roots K, log x = c ∧ x.height = ‖c‖₊ := by
  obtain ⟨x, rfl⟩ := log_surjective c
  obtain ⟨b, e⟩ := exists_leg_eq unity_ne (up x)
  exact ⟨x - b • unity, by simp, by simpa [leg_unity, height, fn_unity] using e.symm⟩

theorem Tame.not_null_leg_tee {y : S → Roots ℂ_[ℓ]} (t : Tame 𝒰 y) (o : ¬Null 𝒰 fun s => ‖log (y s)‖₊) : ¬Null 𝒰 fun s => (y s).leg elementT := fun h => by
  have u := Tame.const (𝒰 := 𝒰) Roots.unity_ne
  obtain ⟨c, k⟩ := t.exists_smul u.1 h
  have : c ≠ 0 := fun e => u.2 (by simpa [e] using k)
  exact o (Null.mono (Submodule.smul_mem _ c⁻¹ k) fun s => le_trans (by simp [this]) (Roots.nnnorm_log_le _))

namespace Shtuka

theorem exists_small_site {z : S → Shtuka K n} {x : S → Fin n → Roots K} {C} (b : ∀ s i j, ((z s).entry i j).height ≤ C) (B : ∀ s j, (x s j).height ≤ C)
    (o : ¬Null 𝒰 fun s => ‖log (z s).base‖₊) (h : Null 𝒰 fun s => ‖fun j k => (z s).period j * log (x s k) - (z s).period k * log (x s j)‖₊)
    (k : ∀ i, Null 𝒰 fun s => (z s).base.leg ((z s).mat.updateRow i fun j => fn (x s j)).det) : ∃ v, ∀ j, (fun s => x s j - (z s).site v j) ∈ small 𝒰 K := by
  have t : Tame 𝒰 fun s => (z s).base := ⟨⟨_, fun s => height_base_le (b s)⟩, fun h => o (Null.mono h fun _ => Roots.nnnorm_log_le _)⟩
  choose J one using fun s => (z s).period_spec.2.1
  choose w l e using fun s j => Roots.exists_height_eq ((z s).period (J s) * log (x s j) - (z s).period j * log (x s (J s)))
  have W (j) : (w · j) ∈ small 𝒰 K := h.mono fun s => (e s j).trans_le (pi_nnnorm_le_iff.1 (pi_nnnorm_le_iff.1 (le_refl ‖fun j k => (z s).period j * log (x s k) - (z s).period k * log (x s j)‖₊) _) j)
  have X (s j) : (x s j - w s j).height ≤ C := Roots.height_sub_le (B s j) <| by
    have this (j k : Fin n) : ‖(z s).period j * log (x s k)‖₊ ≤ C := by grw [nnnorm_mul, nnnorm_period_le, Roots.nnnorm_log_le, B, one_mul]
    rw [e]; exact norm_sub_le' (r := C) (this ..) (this ..)
  let Z (i s) : Shtuka K n := ⟨Function.update (z s).entry i (x s - w s), by
    have this (k) : ∃ α, ∀ j, log (Function.update (z s).entry i (x s - w s) k j) = α * (z s).period j := by
      obtain rfl | e := eq_or_ne k i; · exact ⟨log (x s (J s)), by simp [l, one, mul_comm]⟩
      obtain ⟨α, h⟩ := (z s).period_spec.2.2; exact ⟨α k, by simpa [e, Shtuka.log] using h k⟩
    choose α h using this; intros; simp only [h]; ring⟩
  have M (i s) : elementT ^ (n - 1) * fn (Z i s).base = ((z s).mat.updateRow i fun j => fn (x s j - w s j)).det := by
    rw [← det_eq]; congr 1; ext k j; obtain rfl | e := eq_or_ne k i <;> simp [Z, mat, *]
  choose v V using fun i => t.exists_smul (x := fun s => (Z i s).base)
    ⟨_, fun s => height_base_le (C := fun _ => C) fun k j => by obtain rfl | e := eq_or_ne k i; exacts [by simpa [Z] using X s j, by simpa [Z, e] using b s k j]⟩ <| by
    have D : Null 𝒰 fun s => (z s).base.leg ((z s).mat.updateRow i fun j => fn (w s j)).det := by
      have (M : Matrix (Fin n) (Fin n) Curve) := M.det_transpose.symm.trans (det_apply _)
      simp only [this]; refine .sum fun σ => ?_
      choose D d using fun k j => t.leg_bdd (x := fun s => Roots.up ((z s).entry k j)) ⟨C, by simpa using (b · k j)⟩
      simp only [val_sign, map_prod, ← mul_prod_erase _ _ (mem_univ i), map_mul]
      refine Null.mul (by simpa using t.leg_null (x := fun s => Roots.up (w s (σ i))) (Null.mono (W (σ i)) (by simp)))
        ⟨∏ k ∈ univ.erase i, D k (σ k), (eventually_all.2 fun k => d k (σ k)).mono fun s h => prod_le_prod fun k m => by simpa [ne_of_mem_erase m, mat] using h k⟩
    obtain ⟨c, p, T⟩ := not_null.1 (t.not_null_leg_tee o)
    refine Null.cancel (((k i).max D).mono fun s => ?_) (not_null.2 ⟨_, pow_pos p _, T.mono fun s T => pow_le_pow_left' T (n - 1)⟩)
    rw [← map_pow, ← map_mul, M]; simp only [map_sub, ← cramer_transpose_apply, ← Pi.sub_def]; exact Valuation.map_sub ..
  refine ⟨v, fun j => ?_⟩
  suffices (fun s => x s j - w s j - (z s).site v j) ∈ small 𝒰 K by convert add_mem this (W j) using 1; ext1; simp only [Pi.add_apply]; abel
  have N (i) := Null.mul (V i) ⟨C, .of_forall (b · i j)⟩
  simp only [Roots.height, ← Valuation.map_mul] at N
  refine Null.cancel ((Null.sum (t := univ) N).mono fun s => (Valuation.map_mul ..).ge.trans (congrArg _ ?_).le) t.2
  have : fn (z s).base * fn (x s j - w s j) = ∑ i, fn (Z i s).base * fn ((z s).entry i j) := by
    refine mul_left_cancel₀ (pow_ne_zero (n - 1) elementT_ne_zero) ?_
    simp only [mul_sum, ← mul_assoc, M]; rw [← det_eq]
    simpa [mulVec, dotProduct, cramer_transpose_apply, mul_comm, mat_apply] using (congrFun ((z s).mat.transpose.mulVec_cramer fun j => fn (x s j - w s j)) j).symm
  rw [map_sub, mul_sub, this]; simp [site_apply, mul_sum, sub_mul]

variable (K n) in
theorem exists_near_site {r c ε : ℝ} (l : r < 1) (p : 0 < c) (e : 0 < ε) : ∃ δ > (0 : ℝ≥0), ∀ (z : Shtuka K n) (x : Fin n → Roots K),
    ‖z.entry‖ ≤ r → ‖x‖ ≤ r → c ≤ ‖log z.base‖ → (∀ j k, ‖z.period j * log (x k) - z.period k * log (x j)‖₊ ≤ δ) →
      (∀ i, z.base.leg (z.mat.updateRow i fun j => fn (x j)).det ≤ δ) → ∃ v, ‖x - z.site v‖ ≤ ε := by
  by_contra! H
  obtain ⟨δ, -, q, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose z x a b o h k H using fun s => H _ (q s)
  obtain ⟨⟨C, -, l⟩, d, q, e⟩ := And.intro (Roots.exists_height_le K l) (Roots.exists_le_height K e)
  have N : Null (.of atTop) δ := t.mono_left (Ultrafilter.of_le _)
  obtain ⟨v, V⟩ := exists_small_site (fun s i j => l _ (((z s).norm_entry_le i j).trans (a s))) (fun s j => l _ ((norm_le_pi_norm _ j).trans (b s)))
    (not_null.2 ⟨⟨c, p.le⟩, p, .of_forall o⟩) (N.mono fun s => by simpa only [pi_nnnorm_le_iff] using h s) fun i => N.mono (k · i)
  obtain ⟨s, m⟩ := (eventually_all.2 fun j => null_iff.1 (V j) d q).exists
  exact (H s v).not_ge ((pi_norm_le_iff_of_nonempty _).2 fun j => le_of_not_ge fun h => (m j).not_ge (e _ h))

end Shtuka
end SteinbergForms.Leaf
