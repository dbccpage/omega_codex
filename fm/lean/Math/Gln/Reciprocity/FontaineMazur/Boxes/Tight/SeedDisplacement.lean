import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Flat

noncomputable section

open Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Boxes.Tight

variable {V G 𝒮 Ω : Type} [AddCommGroup V] [Finite V] [AddCommGroup G] [Finite 𝒮] [Nonempty 𝒮] [Finite Ω]
  [Nonempty Ω]

@[simps] def translate (k : 𝒮 → V) : Equiv.Perm (V × 𝒮) :=
  ⟨fun x => (x.1 + k x.2, x.2), fun x => (x.1 - k x.2, x.2), fun _ => by simp, fun _ => by simp⟩

section

variable (P : Points) (l : V →+ G) (k : 𝒮 → V)

def shifted : P.Point (V × 𝒮) := P.info fun x => l (x.1 + k x.2)

theorem shifted_eq : shifted P l k = P.relabel (translate k).symm (P.sum (P.info l) 0) := by
  rw [← P.info_comp_fst, P.relabel_info]; rfl

theorem shifted_coneAdd : shifted P l k ∔ P.sum 0 (P.whole 𝒮) = P.sum (P.info l) (P.whole 𝒮) := by
  have seed : P.relabel (translate k).symm (P.sum 0 (P.whole 𝒮)) = P.sum 0 (P.whole 𝒮) := by
    rw [← P.info_snd, P.relabel_info]; rfl
  rw [shifted_eq, ← seed, ← P.relabel_coneAdd, P.sum_coneAdd_sum, coneAdd_zero, zero_coneAdd, ← P.info_id,
    ← P.info_prodMap (isUniform_addMonoidHom l) isUniform_id]
  exact P.relabel_info_eq _ fun x y => by simp +contextual

end

variable {M : Model} {s : Finset ℕ} {B X ε : ℝ} {a : ∀ p, M.Place p → ℝ≥0} {l : ∀ p, M.Place p → V →+ G}
  {η₀ : M.Point V}

theorem pair_shifted_le {p} (v : M.Place p) (δ : ℝ) (l : V →+ G) (k : 𝒮 → V) (y) :
    (M.atDepth v δ).pair y (shifted M.toPoints l k) + ⟪y, M.sum 0 (M.whole 𝒮)⟫ ≤
      (M.atDepth v δ).pair y (M.sum (M.info l) (M.whole 𝒮)) := by
  rw [← shifted_coneAdd _ l k, ← M.info_snd]
  exact M.le_pair_coneAdd v δ (M.height_info _) (M.height_info _) y

theorem opposes_shifted (h : M.IsBarycentre s B (fun p v => a p v • M.info (l p v)) η₀) {w : ℝ≥0}
    (near : dist η₀ (w • M.whole V) ≤ ε) (k : ∀ p, M.Place p → 𝒮 → V) :
    M.Opposes s B (fun p v => a p v • shifted M.toPoints (l p v) (k p v)) (w • M.sum (M.neg V) 0) ε := by
  intro y c hy
  have test := (h.sum ((M.isBarycentre_zero h.prime h.pos).coneAdd_smul (M.height_whole 𝒮) (M.height_neg _)
    (M.isOpposite _) (fun _ _ _ => M.splits _) a)).gain_le hy
  simp only [zero_coneAdd, ← Points.smul_sum] at test
  set total := (M.integral s fun p v => a p v).toNNReal
  have gain : M.gain s B (fun p v => a p v • shifted M.toPoints (l p v) (k p v)) y +
      ⟪y, total • M.sum 0 (M.whole 𝒮)⟫ ≤
        M.gain s B (fun p v => a p v • M.sum (M.info (l p v)) (M.whole 𝒮)) y := by
    rw [EuclideanCone.inner_smul_right, coe_toNNReal _ (M.integral_nonneg fun p _ v => (a p v).coe_nonneg),
      ← M.integral_mul_const, Model.gain, ← M.integral_add]
    refine M.integral_mono fun p _ v => ?_
    rw [M.pair_smul, M.pair_smul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (pair_shifted_le ..) (a p v).2
  have move := inner_sub_inner_le y (M.sum η₀ (total • M.whole 𝒮)) (M.sum (w • M.whole V) (total • M.whole 𝒮))
  have add := inner_add_inner_le y (M.sum (w • M.whole V) (total • M.whole 𝒮)) (w • M.sum (M.neg V) 0)
  rw [show M.sum (w • M.whole V) (total • M.whole 𝒮) ∔ w • M.sum (M.neg V) 0 = total • M.sum 0 (M.whole 𝒮) by
    simp [Points.smul_sum, Points.sum_coneAdd_sum, ← smul_coneAdd]] at add
  rw [M.dist_sum_left] at move
  linarith [mul_le_mul_of_nonneg_left near (EuclideanCone.norm_nonneg y)]

theorem pair_le_of_shifted (h₀ : M.IsBarycentre s B (fun p v => a p v • M.info (l p v)) η₀)
    {k : ∀ p, M.Place p → 𝒮 → V} {η}
    (h : M.IsBarycentre s B (fun p v => a p v • shifted M.toPoints (l p v) (k p v)) η) (p v δ) :
    (M.atDepth v δ).pair η (a p v • shifted M.toPoints (l p v) (k p v)) ≤
      (M.atDepth v δ).pair η₀ (a p v • M.info (l p v)) := by
  let σ : Equiv.Perm (V × V × 𝒮) := ⟨fun x => (x.1, x.2.1 - x.1, x.2.2), fun x => (x.1, x.1 + x.2.1, x.2.2),
    fun _ => by simp, fun _ => by simp⟩
  have symm (x) : σ.symm x = (x.1, x.1 + x.2.1, x.2.2) := rfl
  have fixed : M.relabel σ (M.sum η₀ η) = M.sum η₀ η := by
    refine (((h₀.sum h).relabel σ).congr fun p _ v => ?_).unique (h₀.sum h)
    have uniform := isUniform_addMonoidHom (l p v)
    rw [← M.smul_sum, M.relabel_smul, shifted, ← M.info_prodMap uniform
      (by exact uniform.comp_fst.comp_equiv (translate (k p v))), M.relabel_info]
    exact congrArg _ (M.info_congr fun x y => by simp +contextual [symm, add_assoc])
  have moved : shifted M.toPoints (l p v) (fun x : V × 𝒮 => x.1 + k p v x.2) =
      M.relabel σ (M.sum 0 (shifted M.toPoints (l p v) (k p v))) := by
    simp only [shifted, ← M.info_comp_snd, M.relabel_info, symm, add_assoc]
  have key := pair_shifted_le v (a p v * δ) (l p v) (fun x : V × 𝒮 => x.1 + k p v x.2) (M.sum η₀ η)
  nth_rw 1 [← fixed, moved] at key
  rw [M.pair_smul, M.pair_smul]
  exact mul_le_mul_of_nonneg_left (by simpa using key) (a p v).2

theorem isBoxData_of_shifted (e : V × 𝒮 ≃ Ω) {z : ∀ p, M.Place p → M.Point Ω} {C ρ : ℝ} (hX : 0 < X)
    (hC : 0 ≤ C) (hρ : 1 ≤ ρ) (stable : ∀ {w : ℝ≥0} {B η}, w ≤ 1 →
      M.IsBarycentre (window w X) B (fun p v => a p v • M.info (l p v)) η → dist η (w • M.whole V) ≤ C)
    (near : ∀ p v, ∃ k, dist (z p v) (M.relabel e (a p v • shifted M.toPoints (l p v) k)) ≤ C)
    (size : ∀ p v, ‖a p v • M.info (l p v)‖ ≤ C * ρ) (whole : ‖M.whole V‖ ≤ C * ρ) :
    M.IsBoxData z (M.relabel e (M.sum (M.neg V) 0)) (5 * C) (5 * C * ρ) X := by
  choose k near using near
  have prime (w) (p) (h : p ∈ window w X) := (mem_window.1 h).1
  have norm : ‖M.relabel e (M.sum (M.neg V) 0)‖ = ‖M.whole V‖ := by simpa using (M.isOpposite V).norm_eq
  have total {w} (hw : w ≤ 1) := (M.integral_le (s := window w X) fun p _ => near p).trans
    (mul_le_mul_of_nonneg_right (Window.weight_le_four hw hX) hC)
  have opposes {w : ℝ≥0} {B} (hw : w ≤ 1) (pos : 0 < B) :
      M.Opposes (window w X) B z (w • M.relabel e (M.sum (M.neg V) 0)) (5 * C) := by
    obtain ⟨η₀, h₀⟩ := M.exists_isBarycentre (prime w) pos fun p v => a p v • M.info (l p v)
    refine ((opposes_shifted h₀ (stable hw h₀) k).relabel e).of_dist ?_
    rw [M.relabel_smul e w, dist_self]
    linarith [total (w := w) hw]
  have le := le_mul_of_one_le_right hC hρ
  have nonneg := hC.trans le
  refine ⟨hX, by linarith, by linarith, by linarith, opposes, fun p v => M.mass (a p v • M.info (l p v)),
    fun w lo hi => ?_, fun {B η} h p _ v => ?_⟩
  · lift w to ℝ≥0 using lo
    obtain ⟨η₀, h₀⟩ := M.exists_isBarycentre (prime w) one_pos fun p v => a p v • M.info (l p v)
    rw [← h₀.mass_eq, norm, M.norm_whole_sq, ← M.mass_whole, ← M.mass_smul]
    linarith [M.abs_mass_sub_le η₀ (w • M.whole V), mul_le_mul whole (stable hi h₀) dist_nonneg nonneg,
      mul_nonneg hC nonneg]
  obtain ⟨η₀, h₀⟩ := M.exists_isBarycentre h.prime h.pos fun p v => a p v • M.info (l p v)
  obtain ⟨η₁, h₁⟩ := M.exists_isBarycentre h.prime h.pos fun p v => a p v • shifted M.toPoints (l p v) (k p v)
  have length := (opposes le_rfl h.pos).norm_le (by linarith) h
  have flat := stable le_rfl h₀
  rw [one_smul] at length flat
  have key := pair_le_of_shifted h₀ h₁ p v (B / p)
  set x := a p v • shifted M.toPoints (l p v) (k p v)
  have size' : ‖M.relabel e x‖ ≤ C * ρ := by simpa [x, shifted_eq, EuclideanCone.norm_smul] using size p v
  have e₁ := (le_abs_self _).trans ((M.atDepth v (B / p)).abs_pair_sub_le_right η (z p v) (M.relabel e x))
  have e₂ := (le_abs_self _).trans ((M.atDepth v (B / p)).abs_pair_sub_le_left η (M.relabel e η₁) (M.relabel e x))
  have e₃ := (le_abs_self _).trans
    ((M.atDepth v (B / p)).abs_pair_sub_le_left η₀ (M.whole V) (a p v • M.info (l p v)))
  rw [Points.Pairing.pair_relabel] at e₂
  rw [Points.Pairing.whole_pair] at e₃
  linarith [mul_le_mul (show ‖η‖ ≤ 6 * (C * ρ) by linarith) (near p v) dist_nonneg (by linarith),
    mul_le_mul size' ((h.dist_le (h₁.relabel e)).trans (total le_rfl)) dist_nonneg nonneg,
    mul_le_mul (size p v) flat dist_nonneg nonneg, mul_nonneg hC nonneg,
    mul_nonneg nonneg (EuclideanCone.norm_nonneg (η ∔ M.relabel e (M.sum (M.neg V) 0)))]

end FontaineMazurTheory.Boxes.Tight
