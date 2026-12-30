import Gln.GaussianModel.RankTwo.Planes.FarLineRegularity
import Gln.GaussianModel.RankTwo.Planes.LegScaling

noncomputable section
namespace RankTwoForms.Integers.Orbits.Apart
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology
open scoped MatrixGroups

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) {ξ ξ' ε c c' h : ℝ} {s w : Leg} {P P' : Problem}

structure Pair (ξ c : ℝ) (P P' : Problem) : Prop where
  left : Y.ex P ≤ ξ
  right : Y.ex P' ≤ ξ
  le : c ≤ dist (Y.val P) (Y.val P')

def Differs (b : G) : Prop := ∃ c > 0, ∀ ξ > 0, ∃ (B : G) (s w : Leg), (w : ℝ) ≤ s ∧ Pair Y ξ c ⟨B, s, w, 0⟩ ⟨B * b, s, w, 0⟩

variable {Y} in
theorem Pair.congr {Q Q'} (h : Pair Y ξ c P P') (m : Near 0 Q P) (n : Near 0 Q' P') : Pair Y ξ c Q Q' :=
  ⟨Y.ex_eq m ▸ h.1, Y.ex_eq n ▸ h.2, Y.val_eq m ▸ Y.val_eq n ▸ h.3⟩

theorem exists_small {f g : ℝ → ℝ} (a : f 0 < ξ) (b : g 0 < ε) (c : Continuous f := by fun_prop) (d : Continuous g := by fun_prop) :
    ∃ x > 0, f x < ξ ∧ g x < ε := ((c.continuousAt.eventually_lt_const a).and (d.continuousAt.eventually_lt_const b)).exists_gt

theorem exists_near (x : 0 < ξ) (e : 0 < ε) : ∃ h > 0, ∀ {c P P' Q Q'}, Pair Y h (c + ε) P P' → Near h P Q → Near h P' Q' → Pair Y ξ c Q Q' := by
  obtain ⟨h, p, a, b⟩ := exists_small (f := fun h => h + Y.C * h) (g := fun h => 2 * √(Y.C * h)) (ξ := ξ) (ε := ε) (by simpa) (by simpa)
  refine ⟨h, p, fun {c P P' Q Q'} k m n => ⟨?_, ?_, ?_⟩⟩
  · linarith [(abs_le.1 (Y.ex_near m)).1, k.1]
  · linarith [(abs_le.1 (Y.ex_near n)).1, k.2]
  · linarith [Real.le_sqrt_of_sq_le (Y.dist_near m), Real.le_sqrt_of_sq_le (Y.dist_near n.symm), k.3, dist_triangle4 (Y.val P) (Y.val Q) (Y.val Q') (Y.val P')]

theorem exists_up (x : 0 < ξ) (e : 0 < ε) : ∃ h > 0, ∀ {c B B' s w α α'}, Pair Y h (c + ε) ⟨B, s, w, α⟩ ⟨B', s, w, α'⟩ → ∀ θ > 0, ∀ᶠ p in cofinite, ∀ {Q Q'},
    Congruent W (power W p θ) h ⟨B, s, w, α⟩ Q → Congruent W (power W p θ) h ⟨B', s, w, α'⟩ Q' → Pair Y ξ c Q Q' := by
  obtain ⟨h, z, a, b⟩ := exists_small (f := fun h => h + h + Y.C * h) (g := fun h => h + 2 * √(2 * (h + h + Y.C * h))) (ξ := ξ) (ε := ε) (by simpa) (by simpa)
  refine ⟨h, z, fun {c B B' s w α α'} k θ o => ?_⟩
  set P : Problem := ⟨B, s, w, α⟩
  set P' : Problem := ⟨B', s, w, α'⟩
  have one {P} (l : Y.ex P ≤ h) (_ : P.sheet = 0) : ∀ᶠ p in cofinite, ∀ {Q}, Congruent W (power W p θ) h P Q →
      Y.ex Q ≤ ξ ∧ distAt (power W p θ) (Y.val P) (Y.val Q) ≤ √(2 * (h + h + Y.C * h)) := (Y.eventually_defect (P := P) o z).mono fun p d Q u => by
    replace d : Y.defect (power W p θ) P ≤ h := by simpa using d 1
    exact ⟨by linarith [Y.local_le (modulus_power o) u, Y.defect_nonneg (power W p θ) Q],
      Real.le_sqrt_of_sq_le ((Y.distAt_le (modulus_power o) u).trans (by linarith))⟩
  filter_upwards [one k.1 rfl, one k.2 rfl, ((tendsto_divisorDegree_power W o).const_mul_atTop z).eventually_ge_atTop (2 * ht (Y.val P) + 2 * ht (Y.val P'))]
    with p u v big Q Q' m n
  have V := modulus_power (W := W) (p := p) o
  have l := le_of_mul_le_mul_left (c := h) ((distAt_liouville V.nonneg (Y.bdl P) (Y.bdl P')).trans (by linarith)) V.pos
  have s := (u m).2; have t := (v n).2; have d := distAt_le_dist V.toPosDiv (Y.val Q) (Y.val Q')
  simp only [distAt_eq V.toPosDiv] at l s t d
  rw [dist_comm] at t
  exact ⟨(u m).1, (v n).1, by linarith [k.3, dist_triangle4 (red (power W p θ) (Y.val P)) (red _ (Y.val Q)) (red _ (Y.val Q')) (red _ (Y.val P'))]⟩

variable (W) in
theorem congruent_angle (l : (w : ℝ) ≤ s) (k : 0 ≤ h) (B : G) {p : RayPrime} [p.Principal] {i : ℕ} {φ ψ : Adele} (e : p.gen ^ i • (φ : Angle) = ψ) :
    Congruent W (power W p (h * s)) h ⟨B * dil (p.leg ^ i) * slide ψ, s, w, 0⟩ ⟨B * slide φ, p.leg ^ i * s, w, 0⟩ := by
  obtain ⟨n, e⟩ := Angle.coe_eq_coe_iff.1 ((Angle.coe_mul ..).trans e).symm
  have v (i : ℕ) : (p.leg ^ i).val = (p.gen ^ i : FldInt) := by induction i <;> simp_all [pow_succ, Leg.val_mul]
  refine (Congruent.first' W (B * slide φ) p k i).congr ?_ .refl
  simpa only [mul_assoc, slide_mul_dil, v, ← e, slide_add] using (Near.lower (B := B * dil (p.leg ^ i) * slide ψ) l n).symm

theorem eventually_near (s w) (k : 0 < h) (B : G) : ∀ᶠ B' in 𝓝 B, Near h ⟨B, s, w, 0⟩ ⟨B', s, w, 0⟩ :=
  (Tendsto.eventually_le_const k (Continuous.tendsto' (f := fun g => move (g * B⁻¹)) (continuous_move.comp (continuous_mul_const _)) B 0 (by simp))).mono fun g m => by
    simpa using (Near.of_move (P := ⟨B, s, w, 0⟩) (g * B⁻¹)).mono m

end RankTwoForms.Integers.Orbits.Apart
