import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Small
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic

variable {k : Type} [Field k] [NumberField k] {n r s m d p₀ : ℕ} {A : ℝ} {W : G k n → ℂ} {ψ : AddChar (Adele k) Circle}

def diagLie (e : r + s = n) (X : Lie r) (Y : Lie s) : Lie n :=
  (Matrix.fromBlocks X 0 0 Y).submatrix (split e).symm (split e).symm

theorem flow_zero_left (t : ℝ) : (flow 0 t : G k n) = 1 := by simpa using flow_smul (k := k) (0 : Lie n) 0 t

theorem block_flow (e : r + s = n) (X Y t) : (block e (flow X t) 0 (flow Y t) : G k n) = flow (diagLie e X Y) t := by
  refine congrFun (eq_flow (p := fun t => block e (flow X t) 0 (flow Y t)) (by simp [block_mul, flow_add])
    (fun t i j => ?_) fun i j => ?_) t
  all_goals obtain ⟨i | i, rfl⟩ := (split e).surjective i <;> obtain ⟨j | j, rfl⟩ := (split e).surjective j
  iterate 4 simp [flow_apply, Matrix.one_apply]
  all_goals simp [diagLie, hasDerivAt_flow, hasDerivAt_const]

theorem tame_frame (e : r + (m + 1) = n) (H : Tame d A W) (h z) : Tame d A fun g => W (frame e h z g) := by
  intro L hL g
  rw [derivs_comp (θ := diagLie e 0) fun g X t => by simp [← block_flow, frame_mul_block, flow_zero_left]]
  refine H _ ⟨by simpa using hL.1, List.forall_mem_map.2 fun X hX i j => ?_⟩ _
  obtain ⟨i | i, rfl⟩ := (split e).surjective i <;> obtain ⟨j | j, rfl⟩ := (split e).surjective j <;> simp [diagLie, hL.2 X hX]

theorem block_mul_flow (e : r + s = n) (x g) (h : G k r) (X t) :
    block e (h * flow X t) x g = block e h x g * flow (conjLie (block e 1 x g) (diagLie e X 0)) t := by
  rw [show block e h x g = block e h 0 1 * block e 1 x g by simp [block_mul], mul_assoc, ← flow_mul, ← block_flow]
  simp [block_mul, flow_zero_left]

theorem tame_block (e : r + s = n) (H : Tame d A W) {c : Matrix (Fin s) (Fin r) (Adele k)} {R : ℝ} (hr : 1 ≤ r) (hR : 1 ≤ R)
    (hc : ∀ i j, ‖(c i j).1‖ ≤ R) (g : G k s) : Tame d ((r * R) ^ d * A) fun h => W (block e h (g.1 * c) g) := by
  intro L hL h
  have one : 1 ≤ r * R := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hr) hR
  have A0 := H.nonneg
  rw [derivs_comp (block_mul_flow e _ g)]
  refine (H.norm_derivs_le (by simpa using hL.1) (zero_le_one.trans one) (List.forall_mem_map.2 fun X hX i j => ?_) _).trans
    (by gcongr; simpa using hL.1)
  have eq : diagLie e X 0 * (infPart (block e 1 (g.1 * c) g)).1 = diagLie e X 0 := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (split e).surjective i <;> obtain ⟨j | j, rfl⟩ := (split e).surjective j <;>
      simp [Matrix.mul_apply, sum_split e, diagLie, Matrix.one_apply, apply_ite Prod.fst]
  rw [conjLie, mul_assoc, eq, ← map_inv, block_inv, ← Matrix.mul_assoc, Units.inv_mul, Matrix.mul_apply, sum_split e]
  obtain ⟨j | j, rfl⟩ := (split e).surjective j
  · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin s))) (by simp [diagLie]), add_zero]
    refine (norm_sum_le_of_le _ (n := fun _ => R * 1) fun l _ => norm_mul_le_of_le ?_ (by simp [diagLie, hL.2 X hX])).trans (by simp)
    obtain ⟨i | i, rfl⟩ := (split e).surjective i
    · by_cases h : i = l <;> simp [h] <;> linarith
    · simpa using hc i l
  · simpa [diagLie] using zero_le_one.trans one

theorem norm_conjLie_single {κ : G k n} (hκ : κ ∈ Kmax k n) (i j a b) : ‖conjLie κ (.single i j .I) a b‖ ≤ 1 := by
  have : conjLie κ (.single i j .I) a b = infPart κ⁻¹ a i * .I * infPart κ j b := by
    rw [conjLie, ← map_inv]
    simp only [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul, zero_mul]
  rw [this, norm_mul, norm_mul, Complex.norm_I, mul_one]
  exact (mul_le_mul (norm_le_of_mem_maximalCompact (inv_mem hκ) a i) (norm_le_of_mem_maximalCompact hκ j b) (norm_nonneg _) zero_le_one).trans (by simp)

theorem whittaker_decay (hψ : IsChar p₀ ψ) : ∃ C > (0 : ℝ), ∀ (d : ℕ) (A : ℝ) (W : G k n → ℂ), IsWhittaker ψ W → Tame d A W →
    ∀ u ∈ Uni k n, ∀ t : Fin n → (Adele k)ˣ, (∀ i, (t i).1.1 = ‖(t i).1.1‖) → ∀ κ ∈ Kmax k n, ∀ i j : Fin n, i.1 + 1 = j.1 →
    ‖W (u * torus t * κ)‖ ≤ (C * (‖(t j).1.1‖ / ‖(t i).1.1‖)) ^ d * A := by
  obtain ⟨c, c0, hc⟩ := hψ.infinite
  refine ⟨|c|⁻¹, by positivity, fun d A W hW tame u hu t ht κ hκ i j ij => ?_⟩
  have ne : i ≠ j := by rintro rfl; omega
  have inv (i) : (t i).1.1 * (t i)⁻¹.1.1 = 1 := congrArg Prod.fst (t i).mul_inv
  have pos (i) : 0 < ‖(t i).1.1‖ := norm_pos_iff.2 (left_ne_zero_of_mul_eq_one (inv i))
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖(t i).1.1‖ / ‖(t j).1.1‖ := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := hρ ▸ div_pos (pos i) (pos j)
  rw [mul_assoc, hW u hu, norm_mul, norm_generic, one_mul, ← inv_div, ← hρ]
  induction d generalizing W with
  | zero => simpa using tame.norm_le _
  | succ d ih =>
    let Y := conjLie κ (.single i j .I)
    have := ih _ (hW.derivs [Y]) (tame.derivs ⟨le_rfl, by simpa using norm_conjLie_single hκ i j⟩)
    have eq (s : ℝ) : W (torus t * κ * flow Y s) = Complex.exp (s * (c * ρ * .I)) * W (torus t * κ) := by
      have fl : (flow (.single i j .I) s : G k n) = elem ne (s * .I, 0) := Units.ext <| Matrix.ext fun a b => by
        rw [flow_apply_of_sq (by simp [ne.symm]), coe_elem]
        simp only [Matrix.add_apply, Matrix.single_apply]
        split_ifs <;> simp
      have x : (t i).1 * ((s * .I, 0) : Adele k) * (t j)⁻¹.1 = (((s * ρ : ℝ) * .I, 0) : Adele k) := Prod.ext (by
        simp only [Prod.fst_mul, hρ, Complex.ofReal_mul, Complex.ofReal_div, ← ht, eq_inv_of_mul_eq_one_right (inv j)]; ring) (by simp)
      rw [mul_assoc, ← flow_mul, fl, ← mul_assoc, torus_mul_elem, mul_assoc, hW _ (elem_mem_Uni ne (Fin.lt_def.2 (by omega)) _),
        generic_elem, ite_eq_left ij, x, hc, Circle.coe_exp]
      congr 2; simp; ring
    have der := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (c * ρ * .I : ℂ)).cexp.mul_const (W (torus t * κ))).deriv
    simp only [id] at der
    simp only [derivs, eq, der] at this
    rw [pow_succ', mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity), mul_inv]
    simpa [abs_of_pos ρ0] using this

end AutomorphicGLn.Family.Small
