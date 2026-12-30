import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Volume.MinkowskiShortVector
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Volume.ModulusCharacter

noncomputable section
namespace AutomorphicGLn.Family.Volume
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {b : Prop}

def pad : G k n →* G k (n + 1) := .mk' (fun g => block (s := 1) rfl g 0 1) fun g h => by simp [block_mul]

@[simp] theorem pad_castSucc (g : G k n) (i j : Fin n) : pad g i.castSucc j.castSucc = g i j :=
  block_apply (s := 1) rfl g 0 1 (.inl i) (.inl j)
@[simp] theorem pad_last_left (g : G k n) (j : Fin n) : pad g (.last n) j.castSucc = 0 :=
  block_apply (s := 1) rfl g 0 1 (.inr 0) (.inl j)
@[simp] theorem pad_last_right (g : G k n) (i : Fin n) : pad g i.castSucc (.last n) = 0 :=
  block_apply (s := 1) rfl g 0 1 (.inl i) (.inr 0)
@[simp] theorem pad_last (g : G k n) : pad g (.last n) (.last n) = 1 :=
  block_apply (s := 1) rfl g 0 1 (.inr 0) (.inr 0)

theorem pad_torus (t : Fin n → (Adele k)ˣ) : pad (torus t) = torus (Fin.snoc t 1) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [torus_apply, (Fin.castSucc_ne_last _).symm]

theorem pad_mem_Mir (g : G k n) : pad g ∈ MirabolicSubgroup₄ k (n + 1) :=
  (block_mem_Mir (s := 1) rfl g 0 1 one_pos).2 ⟨fun _ _ _ => rfl, one_mem _⟩

theorem pad_mem_Uni {g : G k n} (h : g ∈ Uni k n) : pad g ∈ Uni k (n + 1) :=
  (block_mem_Uni (s := 1) rfl g 0 1).2 ⟨h, rfl, one_mem _⟩

variable [IsImaginaryQuadratic k]

theorem pad_mem_Pts {g : G k n} : pad g ∈ Pts k (n + 1) b ↔ g ∈ Pts k n b :=
  imp_congr_right fun _ => (block_mem_real (s := 1) rfl g 0 1).trans (by simp)

theorem exists_corner {u : G k (n + 1)} (hu : u ∈ Uni k (n + 1) ⊓ Pts k (n + 1) b) :
    ∃ u' ∈ Uni k n ⊓ Pts k n b, ∀ a, pad a * u * (pad (a * u'))⁻¹ ∈ Uni k (n + 1) := by
  obtain ⟨tri, diag⟩ := mem_Uni.1 hu.1
  have tri' : (u.1.submatrix Fin.castSucc Fin.castSucc).BlockTriangular id := fun i j h => tri (Fin.castSucc_lt_castSucc_iff.2 h)
  let u' : G k n := .mk'' (u.1.submatrix Fin.castSucc Fin.castSucc) (by simp [Matrix.det_of_isUpperTriangular tri', diag])
  refine ⟨u', ⟨mem_Uni.2 ⟨tri', fun i => diag _⟩, fun hb => mem_real_iff.2 fun i j => mem_real_iff.1 (hu.2 hb) _ _⟩, fun a i j le => ?_⟩
  have mir := inv_mem (pad_mem_Mir (a * u'))
  have col (i) (j : Fin n) : (pad a * u : G k (n + 1)) i j.castSucc = pad (a * u') i j.castSucc := by
    rw [map_mul, Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
    cases l using Fin.lastCases
    exacts [(tri j.castSucc_lt_last).trans (pad_last_left u' j).symm, (pad_castSucc u' _ j).symm]
  cases j using Fin.lastCases with
  | last => exact mul_mem (mul_mem (pad_mem_Mir a) (Uni_le_Mir hu.1)) mir i _ (by simp [Fin.last_le_iff.1 le])
  | cast j =>
    rw [← mul_inv_cancel (pad (a * u')), Units.val_mul _ _⁻¹, Units.val_mul _ _⁻¹, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    beta_reduce
    cases l using Fin.lastCases
    · rw [mir (.last n) _ rfl, Units.val_one, Matrix.one_apply_ne' j.castSucc_ne_last, mul_zero, mul_zero]
    · rw [col]

variable (k n b) in
theorem exists_reduced : ∃ B, ∀ g ∈ Pts k n b, ∃ γ ∈ global k n ⊓ Pts k n b, ∃ u ∈ Uni k n ⊓ Pts k n b,
    ∃ t, torus t ∈ Pts k n b ∧ ∃ κ ∈ Kmax k n, γ * g = u * torus t * κ ∧ Reduced B fun i => logNorm (t i) := by
  induction n with
  | zero => exact ⟨0, fun g _ => ⟨1, one_mem _, 1, one_mem _, 1, by simp, 1, one_mem _, Subsingleton.elim _ _, by simp [Reduced, weight]⟩⟩
  | succ n ih =>
    obtain ⟨B, ih⟩ := ih
    obtain ⟨B', h⟩ := exists_last_le k n b
    refine ⟨B + 2 * |B'|, fun g hg => ?_⟩
    obtain ⟨γ, hγ, le⟩ := h g hg
    obtain ⟨u, hu, t, ht, κ, hκ, e⟩ := iwasawa_Pts (mul_mem hγ.2 hg)
    replace le := le u hu.1 t κ hκ e
    obtain ⟨s, z, rfl⟩ : ∃ (s : Fin n → (Adele k)ˣ) (z : (Adele k)ˣ), t = (Fin.snoc s 1 : Fin (n + 1) → (Adele k)ˣ) * fun _ => z :=
      ⟨fun i => t i.castSucc / t (.last n), t (.last n), funext fun i => by cases i using Fin.lastCases <;> simp⟩
    have hz : (torus fun _ => z) ∈ Pts k (n + 1) b := fun hb =>
      torus_mem_real.2 fun _ => by simpa using torus_mem_real.1 (ht hb) (.last n)
    rw [← logDet_global hγ.1, e, logDet_iwasawa hu.1 _ hκ] at le
    simp [Fin.sum_univ_castSucc, logNorm_mul, Finset.sum_add_distrib, logNorm_one] at le
    rw [map_mul, ← pad_torus] at e ht
    obtain ⟨u', hu', conj⟩ := exists_corner hu
    obtain ⟨γ', hγ', v, hv, s', hs', κ', hκ', e', red⟩ :=
      ih (u' * torus s) (mul_mem hu'.2 (pad_mem_Pts.1 ((mul_mem_cancel_right hz).1 ht)))
    have sum : ∑ i, logNorm (s' i) = ∑ i, logNorm (s i) := by
      rw [← logDet_iwasawa hv.1 _ hκ', ← e', logDet_global hγ'.1, ← logDet_iwasawa hu'.1 s (one_mem _), mul_one]
    have glob : pad γ' ∈ global k (n + 1) :=
      (block_mem_global (s := 1) rfl γ' 0 1).2 ⟨hγ'.1, fun _ _ => ⟨0, map_zero _⟩, one_mem _⟩
    refine ⟨pad γ' * γ, mul_mem ⟨glob, pad_mem_Pts.2 hγ'.2⟩ hγ, pad γ' * u * (pad (γ' * u'))⁻¹ * pad v,
      mul_mem ⟨conj γ', mul_mem (mul_mem (pad_mem_Pts.2 hγ'.2) hu.2) ((Pts k _ b).inv_mem (pad_mem_Pts.2 (mul_mem hγ'.2 hu'.2)))⟩
        ⟨pad_mem_Uni hv.1, pad_mem_Pts.2 hv.2⟩, (Fin.snoc s' 1 : Fin (n + 1) → (Adele k)ˣ) * fun _ => z, ?_,
      pad κ' * κ, mul_mem (block_mem_maximalCompact (s := 1) rfl κ' 1 hκ' (one_mem _)) hκ, ?_, ?_⟩
    · rw [map_mul, ← pad_torus]
      exact mul_mem (pad_mem_Pts.2 hs') hz
    · obtain rfl : v = γ' * (u' * torus s) * κ'⁻¹ * (torus s')⁻¹ := by rw [e']; group
      rw [mul_assoc, e]
      simp only [map_mul, map_inv, ← pad_torus, mul_assoc]
      rw [(commute_torus_const z (pad κ')).left_comm]
      group
    · convert red.snoc (abs_nonneg B') (by linarith [le_abs_self B']) (logNorm z) using 2 with i
      cases i using Fin.lastCases <;> simp [logNorm_mul]

variable (k) in
theorem exists_compact_ideles : ∃ C : Set (Adele k)ˣ, IsCompact C ∧ ∀ t : (Adele k)ˣ, ∃ a : (Adele k)ˣ,
    (∃ x, principal k x = a.1) ∧ (t.1 ∈ realAdeles k → a.1 ∈ realAdeles k) ∧ a * t * realUnit k (-(logNorm t / 2)) 1 ∈ C := by
  obtain ⟨q, hq, h⟩ := exists_class_bound k
  have hC : IsCompact ((principal k (q : k)⁻¹ * ·) '' {x : Adele k | IsInt x ∧ ‖x.1‖ ≤ q * q}) :=
    (isCompact_box _).image (by fun_prop)
  have mem (c : (Adele k)ˣ) (h0 : logNorm c = 0) (h1 : IsInt ((q : Adele k) * c.1)) (h2 : IsInt ((q : Adele k) * c⁻¹.1)) :
      c.1 ∈ (principal k (q : k)⁻¹ * ·) '' {x : Adele k | IsInt x ∧ ‖x.1‖ ≤ q * q} := by
    have le := finNorm_le hq h2
    rw [finNorm_inv, ← eq_inv_of_mul_eq_one_left (Real.eq_one_of_pos_of_log_eq_zero (ideleNorm_pos c) h0),
      sq_le_sq₀ (norm_nonneg _) q.cast_nonneg] at le
    refine ⟨_, ⟨h1, ?_⟩, ?_⟩
    · simpa using mul_le_mul_of_nonneg_left le q.cast_nonneg
    · beta_reduce
      rw [← mul_assoc, ← map_natCast (principal k) q, ← map_mul, inv_mul_cancel₀ (by simpa), map_one, one_mul]
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (hC.prod (hC.image MulOpposite.continuous_op)), fun t => ?_⟩
  obtain ⟨a, ne, re, h1, h2⟩ : ∃ a : k, a ≠ 0 ∧ (t.1 ∈ realAdeles k → principal k a ∈ realAdeles k) ∧
      IsInt (principal k a * t.1) ∧ IsInt ((q : Adele k) * (principal k a⁻¹ * t⁻¹.1)) := by
    by_cases ht : t.1 ∈ realAdeles k
    · obtain ⟨d, hd, -⟩ := exists_rat_val_eq ht
      have ne : (d.1 : k) ≠ 0 := by simpa using d.2.ne'
      refine ⟨(d.1 : k)⁻¹, inv_ne_zero ne, fun _ => by simpa using ratCast_mem_realAdeles (k := k) d.1⁻¹, fun v => ?_,
        (isInt_natCast q).mul fun v => ?_⟩
      · rw [Prod.snd_mul, fin_mul_apply, map_mul, hd, ← map_mul, ← fin_mul_apply, ← Prod.snd_mul, ← map_mul, inv_mul_cancel₀ ne]
        simp
      · rw [inv_inv, Prod.snd_mul, fin_mul_apply, map_mul, ← hd, ← map_mul, ← fin_mul_apply, ← Prod.snd_mul, t.mul_inv]
        simp
    · obtain ⟨a, ne, ha⟩ := h t
      exact ⟨a, ne, fun h => (ht h).elim, ha⟩
  let α : (Adele k)ˣ := Units.map (principal k).toMonoidHom (.mk0 a ne)
  have int (c : (Adele k)ˣ) (x : ℝ) (h : IsInt ((q : Adele k) * c.1)) : IsInt ((q : Adele k) * (c * realUnit k x 1).1) := by
    rw [Units.val_mul, ← mul_assoc]
    exact h.mul fun v => by simp [coe_realUnit]
  have i1 := int (α * t) (-(logNorm t / 2)) ((isInt_natCast q).mul h1)
  have i2 := int (α⁻¹ * t⁻¹) (- -(logNorm t / 2)) h2
  rw [realUnit_neg, ← mul_inv, ← mul_inv] at i2
  have h0 : logNorm (α * t * realUnit k (-(logNorm t / 2)) 1) = 0 := by
    have e (x) : logNorm (realUnit k x 1) = 2 * x := by simp [logNorm, ideleNorm_realUnit]
    have : logNorm α = 0 := (congrArg Real.log (ideleNorm_principal ne)).trans Real.log_one
    rw [logNorm_mul, logNorm_mul, e, this]; ring
  refine ⟨α, ⟨a, rfl⟩, re, mem _ h0 i1 i2, _, mem _ ?_ i2 (by rwa [inv_inv]), rfl⟩
  rw [← add_zero (logNorm _⁻¹)]
  conv_lhs => rw [← h0, ← logNorm_mul, inv_mul_cancel, logNorm_one]

variable (k n b) in
theorem exists_cover : ∃ (B : ℝ) (C : Set (G k n)), IsCompact C ∧ ∀ g ∈ Pts k n b, |logDet g| ≤ 1 →
    ∃ γ ∈ global k n ⊓ Pts k n b, ∃ m ∈ cone n B, ∃ u ∈ Uni k n ⊓ Pts k n b, ∃ c ∈ C,
      γ * g = u * torus (fun i => realUnit k (m i) 1) * c := by
  obtain ⟨B, h⟩ := exists_reduced k n b
  obtain ⟨B', hB⟩ := exists_floor_mem_cone n B
  obtain ⟨C, hC, cls⟩ := exists_compact_ideles k
  refine ⟨B', _, ((isCompact_univ_pi fun _ : Fin n => ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image continuous_realUnit).mul hC).image
    continuous_torus).mul isCompact_maximalCompact₃, fun g hg le => ?_⟩
  obtain ⟨γ, hγ, u, hu, t, ht, κ, hκ, e, red⟩ := h g hg
  rw [← logDet_global hγ.1, e, logDet_iwasawa hu.1 _ hκ] at le
  choose a glob re mem using fun i => cls (t i)
  have ha : torus a ∈ global k n ⊓ Pts k n b := ⟨mem_global_iff.2 fun i j => by
    rw [torus_apply]
    split_ifs
    exacts [glob i, ⟨0, map_zero _⟩], fun hb => torus_mem_real.2 fun i => re i (torus_mem_real.1 (ht hb) i)⟩
  refine ⟨torus a * γ, mul_mem ha hγ, _, hB _ red le, torus a * u * (torus a)⁻¹,
    ⟨torus_conj_mem_Uni a hu.1, mul_mem (mul_mem ha.2 hu.2) ((Pts k n b).inv_mem ha.2)⟩,
    torus ((fun i => realUnit k ⌊logNorm (t i) / 2⌋ 1)⁻¹ * (a * t)) * κ, Set.mul_mem_mul (Set.mem_image_of_mem _ fun i _ => ?_) hκ, ?_⟩
  · refine ⟨_, ⟨Int.fract (logNorm (t i) / 2), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, _, mem i, ?_⟩
    simp only [Int.fract, sub_eq_neg_add, realUnit_add, realUnit_neg, Pi.mul_apply, Pi.inv_apply]
    rw [mul_assoc, mul_inv_cancel_comm_assoc]
  · rw [mul_assoc, e, map_mul, map_mul, map_inv]
    simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

end AutomorphicGLn.Family.Volume
