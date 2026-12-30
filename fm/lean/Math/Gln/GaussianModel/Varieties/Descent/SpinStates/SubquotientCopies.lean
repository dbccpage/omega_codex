import Gln.GaussianModel.Varieties.Descent.SpinStates.Summands
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
variable {F U : Type} [OpField F] [OpField U]

structure Corner (A B : Submodule F F) (N : ℕ) where
  q : F
  (σ τ : Fin N → F)
  le : B ≤ A
  mem : q ∈ A
  rest : img A (1 - q) ≤ B
  kills : img B q ≤ ⊥
  mul (k l) : σ k * τ l = if k = l then q else 0
  absorb (k) : τ k * q = τ k ∧ q * σ k = σ k

namespace Corner
variable {A B Z : Submodule F F} {N : ℕ} (h : Corner A B N) {x y z : F}

def map : F →+ F := .mk' (fun x => ∑ k, h.τ k * x * h.σ k) (by simp [mul_add, add_mul, Finset.sum_add_distrib])

theorem map_apply : h.map x = ∑ k, h.τ k * x * h.σ k := rfl

@[simps] def along (φ : F →+* U) : Corner (along φ A) (along φ B) N := ⟨φ h.q, (φ <| h.σ ·), (φ <| h.τ ·), along_mono h.le, Ideal.mem_map_of_mem _ h.mem,
  by simpa [along_img] using along_mono (j := φ) h.rest, along_img.ge.trans ((along_mono h.kills).trans along_bot.le), by simp [← map_mul, h.mul, apply_ite φ], by simp [← map_mul, h.absorb]⟩

theorem sub_mem (m : x ∈ A) : x - x * h.q ∈ B := mul_one_sub x _ ▸ h.rest (mul_mem_img m)
theorem mul_eq_zero (m : x ∈ B) : x * h.q = 0 := h.kills (mul_mem_img m)

theorem excess_eq_realDim_img (l : Z ≤ A) : exc Z B = rdim F (img Z h.q) := by
  rw [← relDim_bot, relDim_img_eq_relDim_pre, ← relDim_inf_self, ← relDim_inf_self (C := pre ..)]
  exact congrArg _ (Submodule.ext fun x => and_congr_right fun m => ⟨h.mul_eq_zero, fun (e : x * h.q = 0) => by simpa [e] using h.sub_mem (l m)⟩)

theorem map_eq : h.map x = h.map (h.q * x * h.q) := by simp only [map_apply, ← mul_assoc, h.absorb]; simp only [mul_assoc, h.absorb]
theorem map_mul_map : h.map x * h.map y = h.map (x * h.q * y) := by simp [map_apply, Finset.sum_mul_sum, mul_assoc, ← mul_assoc (h.σ _), h.mul]
theorem map_eq_zero (m : h.q * x ∈ B) : h.map x = 0 := by rw [h.map_eq, h.mul_eq_zero m, map_zero]

theorem map_mul (a : h.q * x ∈ A) (b : y ∈ keeping B) : h.map (x * y) = h.map x * h.map y := by
  rw [map_mul_map, ← sub_eq_zero, ← map_sub]
  exact h.map_eq_zero (by simpa only [mul_sub, sub_mul, mul_assoc] using b _ (h.sub_mem a))

theorem norm_map : ‖h.map x‖ = N * ‖h.q * x * h.q‖ := by
  have a : Matrix.replicateRow Unit h.τ * Matrix.diagonal (fun _ : Fin N => h.q * x * h.q) * Matrix.replicateCol Unit h.σ = .diagonal fun _ => h.map x := by
    ext; rw [h.map_eq, Matrix.mul_apply]; simp [map_apply]
  have b : Matrix.replicateCol Unit h.σ * Matrix.diagonal (fun _ : Unit => h.map x) * Matrix.replicateRow Unit h.τ = .diagonal fun _ => h.q * x * h.q := by
    ext; simp [Matrix.mul_apply, map_apply, Finset.mul_sum, ← mul_assoc, h.mul, mul_assoc _ (h.σ _), Matrix.diagonal_apply]
  exact le_antisymm (by simpa using (congrArg mrank a).ge.trans ((mrank_mul_le_left ..).trans (mrank_mul_le_right ..)))
    (by simpa using (congrArg mrank b).ge.trans ((mrank_mul_le_left ..).trans (mrank_mul_le_right ..)))

theorem norm_eq (a : x ∈ keeping A) (b : x ∈ keeping B) : ‖h.map x‖ = N * exc (img A x) B := by
  rw [norm_map, h.excess_eq_realDim_img (mem_keeping.1 a), le_antisymm (b := F ∙ (h.q * x * h.q)) (img_img.trans_le (img_le.2 fun v m => Ideal.mem_span_singleton'.2 ⟨v, ?_⟩))
    ((Submodule.span_singleton_le_iff_mem ..).2 (mul_mem_img (mul_mem_img h.mem))), realDim_span_singleton]
  exact .symm (by simpa [sub_mul, sub_eq_zero, mul_assoc] using h.mul_eq_zero (b _ (h.sub_mem m)))

def Generates (z : F) (Z : Submodule F F) : Prop := z ∈ Z ∧ Projects (z * h.q) (img Z h.q)

theorem exists_generates [Module.Finite F Z] : ∃ z, h.Generates z Z := let ⟨_, p⟩ := exists_projects (img Z h.q); let ⟨z, m, e⟩ := mem_img.1 p.mem; ⟨z, m, e ▸ p⟩

namespace Generates
variable {h} (g : h.Generates z Z)
include g

theorem along (φ : F →+* U) : (h.along φ).Generates (φ z) (Formula.along φ Z) := ⟨Ideal.mem_map_of_mem _ g.1, by simpa [along_img] using g.2.along φ⟩

theorem mul (m : h.q * x ∈ Z) : h.map x * h.map z = h.map x := by
  rw [map_mul_map, h.map_eq, h.map_eq (x := x), ← g.2.mul (mul_mem_img m)]; simp only [mul_assoc]

theorem norm_eq (l : Z ≤ A) : ‖h.map z‖ = N * exc Z B := by
  rw [norm_map, h.excess_eq_realDim_img l, g.2.dim, mul_assoc]
  exact congrArg _ ((rank_mul_le_right ..).antisymm (le_of_eq_of_le (by rw [← mul_assoc, g.2.idem]) (rank_mul_le_right z _)))
end Generates
end Corner

theorem exists_corner {A B : Submodule F F} [Module.Finite F A] [Module.Finite F B] (le : B ≤ A) {N : ℕ} (small : N * exc A B ≤ 1) {T : Set Site} (c : T.Countable)
    (lA : Lies T A) (lB : Lies T B) {e : Frame} (d : Disjoint T (.range e)) : ∃ h : Corner A B N, Lies (T ∪ .range e) (h.σ, h.τ) := by
  obtain ⟨a, p⟩ := exists_projects A
  obtain ⟨b, r⟩ := exists_projects B
  have mem : a * (1 - b) ∈ A := mul_one_sub a b ▸ sub_mem p.mem (le (B.smul_mem a r.mem))
  have i : a * (1 - b) * (a * (1 - b)) = a * (1 - b) := by rw [← mul_assoc, p.mul mem, mul_assoc, IsIdempotentElem.one_sub r.idem]
  let h : Corner A B 0 := ⟨_, 0, 0, le, mem, img_le.2 fun x m => by simpa [mul_sub, ← mul_assoc, p.mul m] using B.smul_mem x r.mem,
    img_le.2 fun x m => by simp [mul_sub, ← mul_assoc, p.mul (le m), r.mul m], by simp, by simp⟩
  have dim : ‖h.q‖ ≤ exc A B := h.excess_eq_realDim_img le_rfl ▸ norm_le_realDim (img A h.q).subtype ⟨_, mem_img.2 ⟨_, mem, i⟩⟩
  change h.q * h.q = h.q at i
  clear_value h
  obtain ⟨P, Q, eq⟩ := exists_factor_of_mrank_le (A := .diagonal fun _ : Fin N => h.q) (D := (1 : Matrix Unit Unit F)) (by grw [← dim] at small; simpa)
  let k : Corner A B N := { h with
    σ k := h.q * P k (), τ k := Q () k * h.q, absorb := by simp [mul_assoc _ h.q h.q, ← mul_assoc, i]
    mul k l := by simpa [Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc, i] using congr(h.q * $eq k l * h.q) }
  obtain ⟨g, fix, l⟩ := exists_moved (k.σ, k.τ) c d
  rw [← lA.fixed fix, ← lB.fixed fix]
  exact ⟨k.along (MulSemiringAction.toRingHom _ F g), l⟩
end GaussianVarieties.Descent
