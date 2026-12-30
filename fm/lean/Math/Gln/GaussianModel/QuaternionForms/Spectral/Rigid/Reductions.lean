import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Lattice

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped NNReal

variable {R E : Type} [NRing R] [HasConst R] [Powers R] [VField E] {ρ σ τ υ : R →ₙ+* 𝒪 E} {n m u w : 𝒪 E} {t : ℝ≥0 → R → ℝ}
  {Φ : Formula R}

theorem IsDissection.lift (d : IsDissection σ τ υ) (r : IsRigid t) (h : Good t σ) (m : Φ.Mem υ w) : ∃ y, Φ.Mem σ y ∧ υ 1 * y = w := by
  obtain ⟨g, f, D⟩ := Φ.exists_kernel
  obtain ⟨e, -, o, -, z⟩ := exists_coimage (υ g)
  have k : σ g * (1 - e) * τ 1 = τ g := by
    simp [mul_assoc, sub_mul, z (τ 1) (by rw [← mul_unit (σ := υ), assoc d.quot_sub, mul_zero]), d.sub]
  obtain ⟨c, q⟩ := dvd_of_vol (x := σ g * (1 - e)) (y := τ 1) fun s => by
    have := vol_triangular (s := s) (x := σ g) (y := 1 - e) (unit_mul (σ := υ)) (by simp [d.quot, mul_sub, o])
    rw [d.quot, h.vol, (r.good h d).2.vol, ← d.rank] at this
    rw [k, (r.good h d).1.vol]; linarith
  obtain ⟨y, p, rfl⟩ := (D υ w).1 m
  refine ⟨_, (D σ _).2 ⟨fun i => y i - τ 1 * c * y i, fun i => ?_, rfl⟩, ?_⟩
  · rw [mul_sub, ← mul_assoc, ← mul_assoc, d.sub, ← k, ← q, mul_assoc, one_sub_mul, z _ (p i)]; simp
  · simp [Finset.mul_sum, mul_sub, ← mul_assoc, d.sub, d.quot, d.zero]

namespace IsRigid
variable (r : IsRigid t)
include r

theorem exists_row (g : Good t σ) (g' : Good t τ) (l : ‖(σ 1 : E)‖ + ‖(τ 1 : E)‖ ≤ 1) (h : Hom σ ρ n) (k : Hom τ ρ m) :
    ∃ υ d a b, Good t υ ∧ Hom υ ρ d ∧ Hom σ υ a ∧ Hom τ υ b ∧ d * a = n ∧ d * b = m ∧ ‖(υ 1 : E)‖ ≤ ‖(ρ 1 : E)‖ ∧ (∃ x y, d = n * x + m * y) ∧
      (∀ y, d * y = 0 → υ 1 * y = 0) ∧ ∀ (Φ : Formula R) w, Φ.Mem υ w → ∃ x y, Φ.Mem σ x ∧ d * w = n * x + m * y := by
  obtain ⟨χ, i, p, j, q, G, hi, hp, hj, hq, -, -, pi, qj, pj, qi⟩ := g.exists_sum g' l
  have H := (h.mul hp).add (k.mul hq)
  obtain ⟨_, υ, d, o, N, z⟩ := exists_dissection_invariant_kernel H.right fun a => ⟨_, H.eq a⟩
  refine ⟨υ, _, _, _, (r.good G d).2, ⟨fun a => by rw [← d.quot, ← mul_assoc, o, H.eq], o⟩, d.hom_quot.mul hi, d.hom_quot.mul hj, ?_, ?_, ?_, ⟨p, q, rfl⟩, z,
    fun Φ w M => ?_⟩
  · rw [← mul_assoc, o]; simp [add_mul, mul_assoc, pi, qi, h.right]
  · rw [← mul_assoc, o]; simp [add_mul, mul_assoc, pj, qj, k.right]
  · rw [N, ← H.left]; exact rank_mul_le_left (ρ 1 : E) _
  · obtain ⟨y, Y, rfl⟩ := d.lift r G M
    exact ⟨p * y, q * y, Y.left fun a _ => hp.eq a, by rw [← mul_assoc, o, add_mul, mul_assoc, mul_assoc]⟩

theorem exists_generator (g : Good t σ) (l : ‖(σ 1 : E)‖ ≤ 1 / 2) (f : Frame) (Φ : Formula R) :
    ∃ τ u, Good t τ ∧ ‖(τ 1 : E)‖ ≤ 1 / 2 ∧ Hom τ (shift f 1 σ) u ∧ Φ.Mem (shift f 0 σ) u ∧ ∀ w, Φ.Mem (shift f 0 σ) w → u ∣ w := by
  classical
  obtain ⟨a, b, D⟩ := Φ.exists_kernel
  have H (a : R) : Hom (shift f 1 σ) (shift f 1 σ) (shift f 0 σ a) :=
    ⟨fun b => ((fresh_apart_fresh f one_ne_zero b a).comm.map σ).eq, by simp⟩
  obtain ⟨κ, χ, d, o, -, z⟩ := exists_dissection_invariant_kernel (H a).right fun _ => ⟨_, (H a).eq _⟩
  have S (S : Finset Φ.κ) : ∃ τ u, Good t τ ∧ ‖(τ 1 : E)‖ ≤ 1 / 2 ∧ Hom τ (shift f 1 σ) u ∧ Φ.Mem (shift f 0 σ) u ∧
      ∀ k ∈ S, u ∣ shift f 0 σ (b k) * κ 1 := by
    induction S using Finset.induction with
    | empty => exact ⟨0, 0, .zero, by simp, ⟨by simp, by simp⟩, .zero, by simp⟩
    | insert k S _ i =>
      obtain ⟨τ, u, G, L, h, M, i⟩ := i
      have := d.rank
      simp only [shift_apply, fresh_one] at this
      obtain ⟨υ, _, _, _, G, h, -, -, p, q, L, ⟨x, y, rfl⟩, -⟩ :=
        r.exists_row G (r.good (g.shift f 1) d).1 (by linarith [norm_nonneg (χ 1 : E)]) h ((H (b k)).mul d.hom_sub)
      refine ⟨υ, _, G, L.trans (by simpa using l), h, (M.mul x).add (.mul ((D _ _).2 ⟨Pi.single k (κ 1), fun j => ?_, by simp [Pi.single_apply]⟩) y),
        (Finset.forall_mem_insert ..).2 ⟨⟨_, q.symm⟩, fun j m => (Dvd.intro _ p).trans (i j m)⟩⟩
      rw [← o]; simp [Pi.single_apply, assoc d.quot_sub]
  obtain ⟨τ, u, G, L, h, M, i⟩ := S .univ
  refine ⟨τ, u, G, L, h, M, fun w m => ?_⟩
  obtain ⟨y, p, rfl⟩ := (D _ _).1 m
  refine Finset.dvd_sum fun k m => (i k m).trans ⟨y k, ?_⟩
  rw [mul_assoc, eq_sub_of_add_eq d.add, sub_mul, z _ (p k), sub_zero, ← mul_assoc, (H _).right]

theorem red_dvd (g : Good t τ) (g' : Good t σ) (l : ‖(τ 1 : E)‖ + ‖(σ 1 : E)‖ ≤ 1) (h : Hom τ σ n) (gen : ∀ w, Φ.Mem τ w → u ∣ w)
    (M : Φ.Mem σ w) (D : red n ∣ red w) : red (n * u) ∣ red w := by
  have exact s b c (M : Φ.Mem σ (n * b + σ (pw s) * c)) : ∃ x y, Φ.Mem τ (τ (pw s) * x) ∧ n * b + σ (pw s) * c = n * x + σ (pw s) * y := by
    obtain ⟨υ, d, i, j, G, hd, hi, hj, di, dj, -, -, z, L⟩ := r.exists_row g g' l h (m := σ (pw s)) ⟨fun a => by simp only [← map_mul, power_mul_comm], mul_unit⟩
    have e : d * (i * b + j * c) = n * b + σ (pw s) * c := by simp only [mul_add, ← mul_assoc, di, dj]
    have := z (υ (pw s) * (i * b + j * c) - j * (n * b + σ (pw s) * c)) (by rw [mul_sub, ← mul_assoc, ← hd.eq, assoc e, ← mul_assoc, dj, sub_self])
    rw [mul_sub, sub_eq_zero, ← mul_assoc, unit_mul, ← mul_assoc _ j, hj.left] at this
    obtain ⟨x, y, X, q⟩ := L (Φ.comp (.one 0 (pw s) 1)) _ (Formula.mem_comp_one.2 ⟨_, by simp, this ▸ M.left fun a _ => hj.eq a, rfl⟩)
    obtain ⟨x, -, Y, rfl⟩ := Formula.mem_comp_one.1 X
    exact ⟨x, y, Y, by rwa [← mul_assoc, hd.right, e, ← mul_assoc, h.right] at q⟩
  obtain ⟨q, k⟩ := OpField.regular (red (n * u))
  obtain ⟨p, e⟩ := red_surjective (1 - red (n * u) * q)
  suffices red (p * w) = 0 from ⟨q * red w, by rwa [map_mul, e, one_sub_mul, sub_eq_zero, mul_assoc] at this⟩
  obtain ⟨b, D⟩ := D
  obtain ⟨b, rfl⟩ := red_surjective b
  refine norm_le_zero_iff.1 (le_of_forall_gt fun ε pos => ?_)
  have near {a : 𝒪 E} (h : red a = 0) := eventually_rks_lt ((red_eq_zero.1 h).trans_lt (half_pos pos))
  obtain ⟨s, A, B, S⟩ := ((near (a := p * (n * u)) (by rw [map_mul, e, one_sub_mul, k, sub_self])).and
    ((near (a := w - n * b) (by simp [D])).and self_mem_nhdsWithin)).exists
  obtain ⟨f, F, V⟩ := exists_cut s ((w - n * b : 𝒪 E) : E)
  replace S : (0 : ℝ) < s := S
  obtain ⟨c, C⟩ : ∃ c, w * f = n * (b * f) + σ (pw (s / 2)) * c := by
    obtain ⟨y, l, Y, -⟩ := g'.exists_inv r.pure (s / 2)
    have : σ 1 * (w - n * b) = w - n * b := by rw [mul_sub, M.unit, ← mul_assoc, h.left]
    refine ⟨.mk _ (mul_int l V (by simp)), 𝒪.ext ?_⟩
    rw [𝒪.coe_add, 𝒪.coe_mul (σ _), 𝒪.coe_mk, ← mul_assoc _ y, Y, ← mul_assoc (σ 1 : E), ← 𝒪.coe_mul, this]; push_cast; noncomm_ring
  obtain ⟨x, y, Z, X⟩ := exact _ _ _ (C ▸ M.mul f)
  rw [show p * w = p * w * (1 - f) + p * (w * f) by noncomm_ring, C, X, map_add, ← add_halves ε]
  refine (norm_add_le ..).trans_lt (add_lt_add (lt_of_le_of_lt ?_ B) (lt_of_le_of_lt ?_ A))
  · grw [rank_red, rks_le_rank, ← F]; exact rank_mul_le_right (p * w : E) _
  · rw [map_mul, map_add, map_mul _ (σ _), red_eq_zero_of_pos (lt_of_lt_of_le (EReal.coe_pos.2 (half_pos S)) (g'.pure r.pure (s / 2)).1), zero_mul,
      add_zero, ← map_mul, rank_red]
    obtain ⟨y, l, Y, K⟩ := g.exists_inv r.pure (s / 2)
    obtain ⟨π, W, P⟩ := exists_within_apart E (half_lt_self S) ((τ 1 * x : E), fun a : Φ.coeffs => (τ a : E))
    rw [apart_prod] at P
    obtain ⟨z, Z⟩ := gen _ (Z.left (n := .mk _ (mul_int W.le l (by simp))) fun a m =>
      by exact 𝒪.ext ((P.2.symm.apply ⟨a, m⟩).comm.mul_right (K a)))
    replace Z : π * y * (τ (pw (s / 2)) * x) = u * z := congrArg 𝒪.val Z
    rw [mul_assoc, ← mul_assoc y, ← K, Y, P.1.comm] at Z
    grw [← rks_mul_left s _ z, ← sub_self (s : ℝ), W.le_rks_mul_right]
    nth_rw 1 [← h.right]; simp [mul_assoc, ← Z]

end IsRigid
end QuaternionForms.Rigid
