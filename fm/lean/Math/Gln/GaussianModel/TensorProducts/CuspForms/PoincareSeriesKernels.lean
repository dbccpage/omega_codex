import Gln.GaussianModel.TensorProducts.CuspForms.PoincareTail
import Gln.GaussianModel.TensorProducts.CuspForms.Theta
import Gln.GaussianModel.TensorProducts.CuspForms.PoincareSeries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸 Grand.Limit
open Matrix hiding vec
open scoped SchwartzMap ContDiff

variable {n N : ℕ} {S : Submonoid ℕ} {W F : GL (Fin (n + 1)) 𝔸 → ℂ} {χ : ℝ → ℂ} {Ψ : 𝓢(Euc (Fin (n + 1)), ℂ)} {A r : ℝ} {u : Euc (Fin (n + 1))}

structure IsMask (S : Submonoid ℕ) (A : ℝ) (b : GL (Fin n) 𝔸 → ℂ) : Prop where
  le (h) : ‖b h‖ ≤ A
  left (g k h) : b (Chain.join g k * h) = b h
  right (h) {u} : u ∈ unipotents n 𝔸 → b (h * u) = b h
  den {h} : b h ≠ 0 → ∃ d ∈ S, d * h.1.det.2 ∈ Zhat

theorem isMask_one : IsMask (n := n) (nonZeroDivisors ℕ) 1 fun _ => 1 := ⟨by simp, by simp, by simp, fun _ => exists_den _⟩

def seed (W : GL (Fin (n + 1)) 𝔸 → ℂ) (χ : ℝ → ℂ) (Ψ : Euc (Fin (n + 1)) → ℂ) (b : GL (Fin (n + 1)) 𝔸 → ℂ) (a : ℝ) (u : Euc (Fin (n + 1))) (r : ℝ)
    (h : GL (Fin (n + 1)) 𝔸) : ℂ := χ (position h - a) * b h * bump Ψ u r (last h) * W h

theorem position_rational (h : GL (Fin n) 𝔸) (γ) : position (h * ratGL γ) = position h := by simp [position]

theorem poincare_seed (b a h) : poincare (seed W χ Ψ b a u r) h = χ (position h - a) * poincare (fun h => b h * (bump Ψ u r (last h) * W h)) h := by
  simp only [poincare, seed, position_rational, mul_assoc (G := ℂ), tsum_mul_left]

theorem norm_bump_le (x) : ‖bump Ψ u r x‖ ≤ Ψ.seminorm ℝ 0 0 := by unfold bump; split_ifs; exacts [Ψ.norm_le_seminorm ℝ _, by simp]

theorem last_join (g k) (h : GL (Fin (n + 1)) 𝔸) : last (Chain.join g k * h) = (Chain.join (Grand.Cusp.dual g) (Grand.Cusp.dual k)).1 *ᵥ last h := by
  rw [last, _root_.mul_inv_rev, Smooth.join_inv, ← vecMul_transpose]; rfl

open Classical in
theorem bump_level (k) (h : GL (Fin (n + 1)) 𝔸) : bump Ψ u r (last (Chain.join 1 k * h)) = bump Ψ u r (last h) := by
  rw [last_join]
  generalize last h = x
  rw [Chain.join, joinGL_mulVec]
  exact if_congr (integralGL_mem_iff ⟨Grand.Cusp.dual k, rfl⟩) (by simp) rfl

variable (two : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 2)
include two

theorem mem_of_bump (p : 0 < r) {x} (ne : bump Ψ u r x ≠ 0) : x ∈ covectors u (2 * r) := by
  classical
  obtain ⟨m, ne⟩ := ite_ne_right_iff.1 ne
  exact ⟨by simpa [norm_smul, abs_of_pos p, inv_mul_le_iff₀' p] using two _ ne, m⟩

theorem IsSmoothWhittaker.summable_bump (w : IsSmoothWhittaker N W) (p : 0 < r) (h) : Summable fun c : Flags (n + 1) => bump Ψ u r (last (h * ratGL c.out)) * W (h * ratGL c.out) :=
  w.summable (f := fun h => bump Ψ u r (last h)) (fun _ => norm_bump_le _) (fun _ z => (mem_of_bump two p z).imp_left (norm_le_of_mem_closedBall ∘ mem_closedBall_iff_norm.2)) h

theorem IsSmoothWhittaker.series (w : IsSmoothWhittaker N W) (sat : Saturated S) (m : N ∈ S) (smooth : ContDiff ℝ ∞ χ) (short : ∀ t, χ t ≠ 0 → |t| ≤ 1 / 4) {b} (mask : IsMask S A b)
    {ι : Type} {R a K : ι → ℝ} (ba : Bounded R fun i => Real.exp |a i|) (bk : Bounded R K) :
    ∃ H, Bounded R H ∧ ∀ {κ : Type} (e : κ → ι) (u : κ → Euc (Fin (n + 1))) (r : κ → ℝ), (∀ k, 0 < r k) → (∀ k, ‖u k‖ + 2 * r k ≤ K (e k)) →
      Bounded (fun k => R (e k)) (fun k => (r k)⁻¹) →
      Series (fun k => R (e k)) (fun _ => N) (fun _ => S) (fun k => H (e k)) (fun k => a (e k)) fun k => seed W χ Ψ b (a (e k)) (u k) (r k) := by
  classical
  have cpt : HasCompactSupport χ := .intro isCompact_Icc fun t => not_imp_comm.1 fun z => abs_le.1 (short t z)
  obtain ⟨C, le⟩ := cpt.exists_bound_of_continuous smooth.continuous
  let B i := max (C * A * Ψ.seminorm ℝ 0 0) (max (K i) (Real.exp |a i| * Real.exp (1 / 4)))
  have pos (i) : 0 ≤ B i := by positivity
  obtain ⟨H, δ, bh, neg, tail⟩ := w.tail sat m (B := B) ((Bounded.const _).max (bk.max (ba.mul (.const _))))
    (f := fun i g => if Low (B i) g ∧ ∃ d ∈ S, d * g.1.det.2 ∈ Zhat then B i else 0) (fun i g => by split_ifs <;> simp [abs_of_nonneg, pos])
    fun i g z => (ite_ne_right_iff.1 z).1
  refine ⟨H, bh, fun e u r p l inv => ⟨fun k h y m => ?_, fun k y m h => ?_, ?_, fun z => short _ fun o => z (by simp [seed, o]), _, neg.comp e, fun k h s no => ?_⟩⟩
  · have : absDet y = 1 := (congrArg inorm (Units.ext ((det_of_isUpperTriangular m.1).trans (by simp [m.2])))).trans inorm.map_one
    simp only [seed, last_mul h m, w.twists h m, mask.right h m, position, map_mul, this, mul_one]; ring
  · simp [seed, w.level y m, bump_level, mask.left, Smooth.position_join]
  · have one := mildSmooth_finite (R := fun k => R (e k)) (fun _ k => if k⁻¹.1 (.last n) ∈ lattice _ 1 then b (joinGL 1 k) else 0) (.const A)
      fun _ k => le_trans (by split_ifs <;> simp) (mask.le (joinGL 1 k))
    have cov := mildSmooth_covector Ψ (.intro (isCompact_closedBall 0 2) fun x => not_imp_comm.1 fun z => by simpa using two x z) (.last n) (u := u)
      ((bk.comp e).of_le fun k => by linarith [p k, l k]) p inv
    refine (congrArg _ (funext₂ fun k h => ?_)).mp (((mildSmooth_position smooth cpt (a <| e ·)).mul (one.mul cov)).mul w.smooth.mild)
    have : b (joinGL 1 (finiteGL h)) = b h := (mask.left (realGL h) 1 _).symm.trans (by simp [Chain.join, joinGL_mul])
    rw [this, ite_zero_mul, seed, bump, mul_assoc _ (b h), mul_ite_zero _ (b h)]; rfl
  refine (Finset.sum_le_sum fun c _ => ?_).trans (tail _ h s no)
  generalize h * ratGL c.out = g
  rw [seed, norm_mul, norm_mul _ (W g)]
  gcongr
  by_cases z : χ (position g - a (e k)) * b g * bump Ψ (u k) (r k) (last g) = 0
  · simp only [z, norm_zero, norm_nonneg]
  simp only [mul_eq_zero, not_or] at z
  have mem := mem_of_bump two (p k) z.2
  suffices low : Low (B (e k)) g by
    rw [ite_eq_left ⟨low, mask.den z.1.2⟩, Complex.norm_of_nonneg (pos _)]
    exact le_max_of_le_left (norm_mul_le_of_le (norm_mul_le_of_le (le _) (mask.le _)) (norm_bump_le _))
  refine ⟨le_max_of_le_right (le_max_of_le_left ?_), mem.2, le_max_of_le_right (le_max_of_le_right ?_)⟩
  · exact (norm_le_of_mem_closedBall (mem_closedBall_iff_norm.2 mem.1)).trans (l k)
  have := (abs_le.1 (short _ z.1.1)).1
  rw [← Real.exp_add, ← Real.log_le_iff_le_exp (absDet_pos g)]
  rw [position] at this
  linarith [neg_abs_le (a (e k))]

end GaussianTensorProducts.Cusp
