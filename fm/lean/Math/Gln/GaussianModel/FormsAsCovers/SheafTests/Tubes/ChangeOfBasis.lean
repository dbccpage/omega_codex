import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.SmallerLattices

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
variable {n N : ℕ} {c : Chain n} {t : ℝ} {x : Fin n → 𝔸} {g : GL (Fin n) ℝ} {u : GL (Fin n) Zhat} {γ : GL (Fin n) ℤ} {A : Matrix (Fin n) (Fin n) ℤ}

theorem join_inv : (join g u)⁻¹ = join g⁻¹ u⁻¹ := by simp [Chain.join, joinGL_inv]

theorem mem_group_inv : x ∈ ((join g u)⁻¹ • c).group 1 t ↔ (join g u).1 *ᵥ x ∈ c.group 1 (t + c.G (join g u • origin n)) := by
  simpa only [← join_inv, inv_mulVec_mulVec, inv_inv] using c.mem_group_smul (x := (join g u).1 *ᵥ x) (t := t) 1 g⁻¹ u⁻¹

theorem mem_points_inv {v : Euc (Fin n)} : v ∈ points ((join g u)⁻¹ • c) t ↔ WithLp.toLp 2 (g.1 *ᵥ v) ∈ points c (t + c.G (join g u • origin n)) := by
  simpa only [← join_inv, mulVec_mulVec, Units.inv_mul, one_mulVec, inv_inv] using points_smul (c := c) (u := .toLp 2 (g.1 *ᵥ v)) (t := t) g⁻¹ u⁻¹

theorem mulVec_ι (e : g.1 = A.map Int.cast) (v) : WithLp.toLp 2 (g.1 *ᵥ ι v) = ι (A *ᵥ v) := by rw [e]; ext; simp [mulVec, dotProduct]

theorem real_join (e : g.1 = A.map Int.cast) {v} (r : real x = ι v) : real ((join g u).1 *ᵥ x) = ι (A *ᵥ v) := by
  rw [Chain.join, joinGL_mulVec, real_vec, r, mulVec_ι e]

theorem finite_join (v) : finite ((join g u).1 *ᵥ x - diag (A *ᵥ v)) =
    (GeneralLinearGroup.map Zhat.subtype u).1 *ᵥ finite (x - diag v) + of (fun i j => (u.1 i j).1 - A i j) *ᵥ finite (diag v) := by
  rw [map_sub, Chain.join, joinGL_mulVec, finite_vec]; ext1; simp [mulVec, dotProduct, mul_sub, sub_mul, Prod.snd_sum]

theorem exists_intMatrix (m : ∀ v, WithLp.toLp 2 (g.1 *ᵥ ι v) ∈ grid n) : ∃ A : Matrix (Fin n) (Fin n) ℤ, g.1 = A.map Int.cast ∧ 1 ≤ |g.1.det| := by
  choose A e using fun j => m (Pi.single j 1)
  replace e : g.1 = (of A)ᵀ.map Int.cast := Matrix.ext fun i j => by simpa [mulVec, dotProduct, Pi.single_apply] using congr($(e j) i).symm
  refine ⟨_, e, ?_⟩
  have z := g.det_ne_zero
  rw [e, ← Int.cast_det] at z ⊢
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.1 z)

namespace Stays
variable (s : Stays c)
include s

theorem change (e : g.1 = γ.1.map Int.cast) (u) : Stays ((join g u)⁻¹ • c) ∧ start ((join g u)⁻¹ • c) + c.G (join g u • origin n) = start c ∧
    duration ((join g u)⁻¹ • c) = duration c ∧ (∀ v, age ((join g u)⁻¹ • c) v = age c (γ.1 *ᵥ v)) ∧
    ∀ v, age ((join g u)⁻¹ • c).mirror v = age c.mirror (v ᵥ* γ⁻¹.1) := by
  let γ' := GeneralLinearGroup.map (Int.castRingHom Zhat) γ
  have z : c.zp 1 = 0 := by simp [zp]
  have a : Accurate c 1 := fun v => (s.start_mem.2.ge (ι_mem v)).imp fun x k => ⟨k.1, k.2.1, by simpa using sub_mem k.2.2 (finite_diag_mem v)⟩
  obtain ⟨s', -, p, q, l, r⟩ := a.sub (g := join g γ') (M := 1) (d := 1) s one_ne_zero (z ▸ s.duration_pos) (γ.mul_inv.trans Nat.cast_one.symm) rfl
    (Matrix.ext fun i j => Prod.ext (congrFun₂ e i j) rfl)
  have f : join g u = join g γ' * (join 1 (u⁻¹ * γ'))⁻¹ := by simp [Chain.join, joinGL_inv, joinGL_mul]
  obtain ⟨d₁, -, -, d₂, -, d₃, d₄, d₅⟩ := unit_data (c := (join g γ')⁻¹ • c) (u⁻¹ * γ')
  simp only [z, sub_zero, Icc_self, mem_singleton_iff] at p q r
  rw [f, _root_.mul_inv_rev, inv_inv, mul_smul, mul_smul, unit_origin, d₁, d₂, d₃, d₄, d₅]
  refine ⟨s', p, by unfold duration; linarith, fun v => ?_, fun v => ?_⟩ <;> obtain rfl | o := eq_or_ne v 0
  exacts [by simp, by linarith [l v o], by simp, by linarith [r v o]]

theorem accurate_change (a : Accurate c N) (e : g.1 = γ.1.map Int.cast) (k : ∀ i j, (u.1 i j).1 - γ.1 i j ∈ multiples N) : Accurate ((join g u)⁻¹ • c) N := fun v => by
  obtain ⟨x, m, r, i⟩ := a (γ.1 *ᵥ v)
  obtain ⟨x, rfl⟩ : ∃ y, (join g u).1 *ᵥ y = x := ⟨_, mulVec_inv ..⟩
  rw [finite_join, add_mem_cancel_right (mul_one (N : ℚ) ▸ mulVec_mem_lattice (A := of _) k (finite_diag_mem v)), integralGL_mem_iff ⟨u, rfl⟩] at i
  rw [← real_join (u := u) e real_diag, real_inj, real_diag] at r
  exact ⟨x, by rwa [mem_group_inv, (s.change e u).2.1], r, i⟩

theorem start_le_of_int (s' : Stays ((join g u)⁻¹ • c)) (e : g.1 = A.map Int.cast) : start ((join g u)⁻¹ • c) + c.G (join g u • origin n) ≤ start c :=
  le_sub_iff_add_le.1 <| s'.grid_le_iff.1 fun _ ⟨v, o⟩ => by rw [← o, mem_points_inv, sub_add_cancel, mulVec_ι e, s.start_mem.2]; exact ι_mem _

theorem congruent (s' : Stays ((join g u)⁻¹ • c)) (a : Accurate c N) (a' : Accurate ((join g u)⁻¹ • c) N) (z : N ≠ 0) (l : c.zp N < duration c)
    (e : g.1 = A.map Int.cast) (i j) : (u.1 i j).1 - A i j ∈ multiples N := by
  obtain ⟨x, m, r, k⟩ := a' (Pi.single j 1)
  rw [mem_group_inv] at m
  have := a.address s z l ((s.start_le_of_int s' e).trans_lt (lt_sub_comm.1 l)) m (real_join e r)
    (by rw [Chain.join, joinGL_mulVec, finite_vec, integralGL_mem_iff ⟨u, rfl⟩]; exact integral_of_sub k)
  rw [finite_join, add_mem_cancel_left ((integralGL_mem_iff ⟨u, rfl⟩).2 k)] at this
  simpa [mulVec, dotProduct, Pi.single_apply, apply_ite Prod.snd] using 𝔸.mem_lattice.1 this i

theorem accurate_iff (s' : Stays ((join g u)⁻¹ • c)) (a : Accurate c N) (z : N ≠ 0) (l : c.zp N < duration c) (e : g.1 = A.map Int.cast) :
    Accurate ((join g u)⁻¹ • c) N ↔ ∀ i j, (u.1 i j).1 - A i j ∈ multiples N := by
  refine ⟨(s.congruent s' a · z l e), fun k v => ?_⟩
  obtain ⟨x, m, r, i⟩ := s'.start_mem.2.ge (ι_mem v)
  have := a.address s z l ((s.start_le_of_int s' e).trans_lt (lt_sub_comm.1 l)) (mem_group_inv.1 m) (real_join e r)
    (by rwa [Chain.join, joinGL_mulVec, finite_vec, integralGL_mem_iff ⟨u, rfl⟩])
  rw [finite_join, add_mem_cancel_right (mul_one (N : ℚ) ▸ mulVec_mem_lattice (A := of _) k (finite_diag_mem v)), integralGL_mem_iff ⟨u, rfl⟩] at this
  exact ⟨x, m, r, this⟩

theorem exists_change (s' : Stays ((join g u)⁻¹ • c)) (l : 1 / 2 < |g.1.det|) (k : |g.1.det| < 2) : ∃ γ : GL (Fin n) ℤ, g.1 = γ.1.map Int.cast := by
  have key (g : GL (Fin n) ℝ) (k : |g.1.det| < 2) (m : ∀ v, WithLp.toLp 2 (g.1 *ᵥ ι v) ∈ grid n) : ∃ γ, g = GeneralLinearGroup.map (Int.castRingHom ℝ) γ := by
    obtain ⟨A, e, -⟩ := exists_intMatrix m
    have z := g.det_ne_zero
    rw [e, ← Int.cast_det] at k z
    norm_cast at k z
    exact ⟨((isUnit_iff_isUnit_det A).2 (Int.isUnit_iff.2 (by rw [abs_lt] at k; omega))).unit, Units.ext e⟩
  obtain i | i := le_total (start ((join g u)⁻¹ • c) + c.G (join g u • origin n)) (start c)
  · obtain ⟨γ, e⟩ := key g k fun v => s.start_mem.2.le (points_mono c i (mem_points_inv.1 (s'.start_mem.2.ge (ι_mem v))))
    exact ⟨γ, congrArg Units.val e⟩
  obtain ⟨γ, e⟩ := key g⁻¹ (by simpa using inv_lt_of_inv_lt₀ two_pos (one_div (2 : ℝ) ▸ l)) fun v => s'.start_mem.2.le <| mem_points_inv.2 <| by
    simpa only [mulVec_mulVec, Units.mul_inv, one_mulVec] using s.grid_le_iff.2 i (ι_mem v)
  exact ⟨γ⁻¹, congrArg Units.val (inv_eq_iff_eq_inv.1 e)⟩

end Stays
end FormsAsCovers.Tube
