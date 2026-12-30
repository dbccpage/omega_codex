import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Pencil

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Abelian Pair MvPowerSeries Matrix
open Abelian.Germ (ofMatrix)
open scoped NNReal Pointwise

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {ι : Type} [Fintype ι] [DecidableEq ι] {G χ : Germ ι ι Cl} {f : MvPowerSeries ι Cl} {r B : ℝ≥0} {b J : ℕ}

theorem gaussLe_pull (h : ∀ i, GaussLe 1 r (χ i)) (a : GaussLe r B f) : GaussLe 1 B (χ.pull f) := fun e => by
  have k (d : ι →₀ ℕ) : GaussLe 1 (r ^ d.degree) (χ.mono d) := by
    induction d using exponent_induction with
    | zero => simpa using GaussLe.const (ι := ι) (r := 1) 1
    | step d i a => simpa [pow_succ] using a.mul (h i)
  rw [Germ.coeff_pull]; refine nnnorm_sum_mul_le fun d _ => le_trans ?_ (a d)
  rw [nnnorm_mul, mul_assoc]; gcongr; exact k d e

theorem mem_smul_integralSeries (o : f ∈ Over ι 𝕜) (h : GaussLe 1 ((ℓ : ℝ≥0)⁻¹ ^ J) f) : f ∈ (ℓ : 𝕜.int) ^ J • (integralSeries₃ ι 𝕜).toSubmodule :=
  mem_ell_smul.2 fun d => ⟨mul_mem (inv_mem (pow_mem (natCast_mem ..) _)) (o d), by simpa [(Fact.out : ℓ.Prime).ne_zero] using h.smul ((ℓ : Cl) ^ J)⁻¹ d⟩

theorem exists_gauss_polys (a : f ∈ analytic ι) (o : f ∈ Over ι 𝕜) (l : r < 1) (p : 0 < B) : ∃ D, ∃ g ∈ polys ι 𝕜 D, GaussLe r B (g - f) := by
  obtain ⟨D, h⟩ := ((eventually_all_finite (eventually_coeff_le a l p)).2 fun d _ => eventually_ge_atTop d.degree).exists
  let g : MvPowerSeries ι Cl := fun d => if d.degree ≤ D then coeff d f else 0
  have e (d) : coeff d g = if d.degree ≤ D then coeff d f else 0 := rfl
  refine ⟨D, g, ⟨fun d => by rw [e]; split; exacts [o d, zero_mem _], fun d l => by simp [e, l.not_ge]⟩, fun d => ?_⟩
  rw [map_sub, e]; split_ifs with n; exacts [by simp, by simpa using mt (h d) n]

theorem small_lt_one (p : 0 < b) : (ℓ : ℝ≥0)⁻¹ ^ b < 1 := pow_lt_one₀ zero_le (inv_lt_one_of_one_lt₀ one_lt_ell) p.ne'

structure Expands (G : Germ ι ι Cl) (b : ℕ) : Prop where
  pos : 0 < b
  analytic (i : ι) : G i ∈ analytic ι
  inv : ∃ B : Matrix ι ι Cl, jacobian G * ((ℓ : Cl) ^ (b + 1) • B) = 1 ∧ ∀ i j, ‖B i j‖₊ ≤ 1
  near (i : ι) : GaussLe ((ℓ : ℝ≥0)⁻¹ ^ b) ((ℓ : ℝ≥0)⁻¹ ^ 1) (ofMatrix (jacobian G) i - G i)

theorem scalar_comp (c : Cl) (i) : (ofMatrix (c • 1 : Matrix ι ι Cl)).comp G i = c • G i := by simp [-Germ.comp_apply, Germ.ofMatrix_comp_apply, one_apply]

theorem eventually_expands (h : ∀ i, G i ∈ analytic ι) (u : IsUnit (jacobian G)) :
    ∀ᶠ a in atTop, ∀ᶠ b in atTop, Expands ((ofMatrix (((ℓ : Cl) ^ (a + b))⁻¹ • 1)).comp G) b := by
  obtain ⟨B, e⟩ := u.exists_right_inv
  choose K k using fun i => (h i).2 _ (inv_lt_one_of_one_lt₀ one_lt_ell)
  have p := inv_pos.2 ell_pos; have := ell_ne
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_mul_le ‖(ℓ : Cl)⁻¹ * B i j‖₊ one_pos] with a A
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i => eventually_mul_le (K i) (pow_pos p (a + 3))] with b pos l
  refine ⟨pos, fun i => scalar_comp (G := G) _ i ▸ Subalgebra.smul_mem _ (h i) _, ⟨(ℓ : Cl) ^ a • (ℓ : Cl)⁻¹ • B, ?_, by simpa using A⟩, fun i => ?_⟩
  · simp only [Germ.jacobian_comp, Germ.jacobian_ofMatrix, Matrix.smul_mul, Matrix.mul_smul, one_mul, e, smul_smul]
    convert one_smul Cl _; field_simp; ring
  rw [Germ.jacobian_comp, ← Germ.ofMatrix_comp, Germ.jacobian_ofMatrix, scalar_comp, scalar_comp, ← smul_sub]; intro d
  obtain n | n := lt_or_ge d.degree 2
  · rw [map_smul, ← neg_sub, map_neg, mem_deep.1 (G.sub_linear_mem i) d n]; simp
  obtain ⟨b, rfl⟩ := Nat.exists_add_one_eq.2 pos
  have z : coeff d (ofMatrix (jacobian G) i) = 0 := by
    rw [Germ.ofMatrix_apply, map_sum]; exact Finset.sum_eq_zero fun j _ => by simp [(X_mem_polys (𝕜 := ⊥) j).2 d n]
  rw [map_smul, map_sub, z, zero_sub, nnnorm_smul, nnnorm_neg, nnnorm_inv, nnnorm_pow, nnnorm_ell, mul_assoc, inv_mul_le_iff₀ (pow_pos p _), pow_succ', mul_pow, ← mul_assoc]
  grw [k i d, ← pow_mul, small_anti (Nat.mul_le_mul_left b n)]
  refine le_of_mul_le_mul_left ?_ p
  convert mul_le_mul_left (l i) ((ℓ : ℝ≥0)⁻¹ ^ b) using 1 <;> ring

structure Straight (τ : Tub 𝕜 ι) (χ : Germ ι ι Cl) (J : ℕ) : Prop where
  mem : ∀ f ∈ τ.E, χ.pull f ∈ integralSeries₃ ι 𝕜
  near (i : ι) : χ.pull (τ.T i) - X i ∈ (ℓ : 𝕜.int) ^ J • (integralSeries₃ ι 𝕜).toSubmodule

def polydisc (G : Germ ι ι Cl) (b : ℕ) : Set (ι → Cl) := {x | ‖x‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ b ∧ ∀ i, ‖G.ev x i‖₊ ≤ 1}

namespace Expands

variable (h : Expands G b)

include h

theorem exists_inv : ∃ χ : Germ ι ι Cl, χ.IsInt ∧ (∀ i, GaussLe 1 ((ℓ : ℝ≥0)⁻¹ ^ b) (χ i)) ∧ G.comp χ = .id := by
  obtain ⟨B, e, l⟩ := h.inv
  let L := ofMatrix ((ℓ : Cl) ^ (b + 1) • B)
  have s (i) : GaussLe 1 ((ℓ : ℝ≥0)⁻¹ ^ b) (L i) := (Germ.ofMatrix_apply ((ℓ : Cl) ^ (b + 1) • B) i).symm ▸ .sum fun j _ =>
    ((gaussLe_of_mem_integralSeries (X_mem_integralSeries (𝕜 := ⊥) j)).smul _).mono le_rfl (by grw [Matrix.smul_apply, nnnorm_smul, l]; simpa using small_anti b.le_succ)
  have int {ψ : Germ ι ι Cl} (a : ∀ i, ψ i ∈ Deform.analytic ι) (g : ∀ i, GaussLe 1 1 (ψ i)) : ψ.IsInt :=
    (eventually_all.2 fun i => eventually_over (a i).1).exists.imp fun _ o i d => ⟨o i d, by simpa using g i d⟩
  have I : L.IsInt := int (fun i => by rw [Germ.ofMatrix_apply]; exact sum_mem fun j _ => Subalgebra.smul_mem _ (X_mem_analytic j) _)
    fun i => (s i).mono le_rfl (small_anti b.zero_le)
  obtain ⟨𝕜, m⟩ : (G.comp L).IsInt := int (fun i => I.pull_mem (h.analytic i)) fun i => by
    have := (gaussLe_of_mem_integralSeries (X_mem_integralSeries (𝕜 := ⊥) i)).sub ((gaussLe_pull s (h.near i)).mono le_rfl (small_anti zero_le_one))
    rwa [map_sub, ← Germ.comp_apply, Germ.ofMatrix_comp, e, Germ.ofMatrix_one, Germ.proj_apply, id, sub_sub_cancel] at this
  let H : Germ ι ι 𝕜.int := ⟨fun i d => ⟨_, m i d⟩, fun i => Subtype.ext ((G.comp L).const i)⟩
  have E : H.map 𝕜.int.subtype = G.comp L := rfl
  have j : jacobian H = 1 := map_injective (f := 𝕜.int.subtype) Subtype.val_injective (by
    dsimp only; rw [← Germ.jacobian_map, E, Germ.jacobian_comp, Germ.jacobian_ofMatrix, e]; simp)
  have K : (H.inv.map 𝕜.int.subtype).IsInt := ⟨𝕜, fun i d => (coeff d (H.inv i)).2⟩
  exact ⟨_, K.comp I, fun i => K.gaussLe_pull le_rfl (s i), by rw [← Germ.comp_assoc, ← E, ← Germ.map_comp, Germ.comp_inv (j ▸ isUnit_one), Germ.map_proj]⟩

theorem exists_tube {T : ι → MvPowerSeries ι Cl} (p : 0 < J) (m : ∀ i, T i ∈ bdd ι 𝕜) (n : ∀ i, GaussLe ((ℓ : ℝ≥0)⁻¹ ^ b) ((ℓ : ℝ≥0)⁻¹ ^ J) (T i - G i)) :
    ∃ E : Subalgebra 𝕜.int _, Describes ⟨E, T⟩ (polydisc G b) G.ev J ∧ ∀ χ : Germ ι ι Cl, (∀ f ∈ Over ι 𝕜, χ.pull f ∈ Over ι 𝕜) →
      (∀ i, GaussLe 1 ((ℓ : ℝ≥0)⁻¹ ^ b) (χ i)) → G.comp χ = .id → Straight ⟨E, T⟩ χ J := by
  let u (j : Fin (b + 1) × ι) : MvPowerSeries ι Cl := ((ℓ : Cl) ^ j.1.1)⁻¹ • X j.2
  have bd : ∀ f ∈ Set.range T ∪ .range u, f ∈ bdd ι 𝕜 := by
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩); exacts [m i, smul_mem_frac (inv_mem (pow_mem (natCast_mem ..) _)) (le_frac (X_mem_integralSeries _))]
  have lt := small_lt_one h.pos
  have U (j x r) : ‖ev (u j) x‖₊ ≤ r ↔ ‖x j.2‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ j.1.1 * r := by
    rw [ev_smul, ev_X, nnnorm_mul, nnnorm_inv, nnnorm_pow, nnnorm_ell, inv_mul_le_iff₀ (pow_pos (inv_pos.2 ell_pos) _)]
  have N {x} (l : ‖x‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ b) (i) := ev_sub (analytic_of_bdd (m i)) (h.analytic i) (l.trans_lt lt) ▸ (n i).ev_le l
  have P : (join (ring 𝕜 (.range u)) T).points = polydisc G b := by
    rw [show (join (ring 𝕜 (.range u)) T).points = pts (.range T ∪ .range u) by rw [← pts_ring bd, ring_union]]
    refine Set.ext fun x => ⟨fun m => ?_, fun m => ⟨m.1.trans_lt lt, ?_⟩⟩
    · have l : ‖x‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ b := pi_nnnorm_le_iff.2 fun i => ((U (.last b, i) ..).1 (m.2 _ (.inr ⟨_, rfl⟩))).trans_eq (mul_one _)
      exact ⟨l, fun i => nnnorm_le_of_sub (near_symm ((N l i).trans (small_anti J.zero_le))) (m.2 _ (.inl ⟨i, rfl⟩))⟩
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact nnnorm_le_of_sub ((N m.1 i).trans (small_anti J.zero_le)) (m.2 i)
    · grw [U, nnnorm_le_pi_nnnorm x, m.1, mul_one, small_anti j.1.is_le]
  refine ⟨_, ⟨isTube_join (u := u) (M := 1) (fun i => ⟨(0, i), by simp [u]⟩) ⟨⟨_, (Set.finite_range _).union (Set.finite_range _), ring_union ..⟩,
    (ring_union ..).ge.trans (ring_le bd le_frac), 1, fun i => Algebra.mem_sup_right (subset_ring ⟨(⟨1, Nat.succ_lt_succ h.pos⟩, i), by simp [u]⟩)⟩ fun j x m => ?_,
    P, fun x m => N m.1⟩, fun χ o s e => ?_⟩
  · rw [P] at m
    obtain ⟨B, e, l⟩ := h.inv
    have (i : ι) : ‖(jacobian G *ᵥ x) i‖₊ ≤ 1 := by
      have := ((h.near i).ev_le m.1).trans (small_anti zero_le_one)
      rw [Germ.ofMatrix_apply, ev_sub (sum_mem fun j _ => Subalgebra.smul_mem _ (X_mem_analytic j) _) (h.analytic i) (m.1.trans_lt lt), ← mix, ev_mix X_mem_analytic (m.1.trans_lt lt)] at this
      simpa using nnnorm_le_of_sub this (m.2 i)
    rw [pow_one, U, ← pow_succ, ← one_mulVec x, ← mul_eq_one_comm.1 e, ← mulVec_mulVec, smul_mulVec, Pi.smul_apply, nnnorm_smul]
    grw [nnnorm_mulVec_le (l _) this]; simpa using small_anti j.1.2
  have x (i : ι) : χ i ∈ Over ι 𝕜 := χ.pull_X i ▸ o _ (X_mem_polys i).1
  have near (i) : χ.pull (T i) - X i ∈ (ℓ : 𝕜.int) ^ J • (integralSeries₃ ι 𝕜).toSubmodule := mem_smul_integralSeries (sub_mem (o _ (exists_gaussLe (m i)).1) (X_mem_polys i).1)
    (by simpa only [map_sub, ← Germ.comp_apply, e] using! gaussLe_pull s (n i))
  refine ⟨(ring_union ..).ge.trans (ring_le (E := (integralSeries₃ ι 𝕜).comap (χ.pull.restrictScalars _)) ?_ fun _ =>
    pull_mem_integralSeries fun i => Submodule.smul_le_self_of_tower _ _ (mem_smul_integralSeries (x i) (s i))), near⟩
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · simpa using (integralSeries₃ ι 𝕜).add_mem (Submodule.smul_le_self_of_tower _ _ (near i)) (X_mem_integralSeries i)
  · simpa [u] using mem_ell_smul.1 (mem_smul_integralSeries (x j.2) ((s _).mono le_rfl (small_anti j.1.is_le)))

theorem exists_straight : ∃ χ : Germ ι ι Cl, χ.IsInt ∧ G.comp χ = .id ∧
    ∀ᶠ 𝕜 in atTop, ∀ J > 0, ∃ τ : Tub 𝕜 ι, Describes τ (polydisc G b) G.ev J ∧ Straight τ χ J ∧ τ.degree ≤ 1 := by
  obtain ⟨χ, int, s, e⟩ := h.exists_inv
  refine ⟨χ, int, e, ?_⟩
  filter_upwards [int.eventually_pull, eventually_all.2 fun i => eventually_over (h.analytic i).1,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_mem (jacobian G i j)] with 𝕜 o g k J p
  choose δ T m n using fun i => exists_gauss_polys (h.analytic i) (g i) (small_lt_one h.pos) (pow_pos (inv_pos.2 ell_pos) J)
  obtain ⟨E, d, S⟩ := h.exists_tube p (fun i => bdd_of_polys (m i)) n
  have l (i) : ofMatrix (jacobian G) i ∈ polys ι 𝕜 1 := by rw [Germ.ofMatrix_apply]; exact sum_mem fun j _ => smul_mem_polys (k i j) (X_mem_polys j)
  obtain ⟨E', d', -⟩ := h.exists_tube one_pos (fun i => bdd_of_polys (l i)) h.near
  exact ⟨_, d, S χ o s e, (((d.mono p).same_of_near (w := 1) d' zero_le_one (by simp) fun _ => ⟨1, by simp⟩).degree fun _ => one_pos).trans_le
    (by simpa using d'.tube.degree_le one_pos l)⟩

end Expands

end SteinbergForms.Deform.Tube
