import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaTuplesWeilPairing

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open ShtukaTheory.Abelian Matrix Complex FrameAux
open AppellHumbert₂ (E Period lat Theta Principal fac)
open AppellHumbert₂.CountAux (fac_eq)
open SiegelFamily (Frame)
open SiegelFamily.Lift (same_symm same_trans)
open scoped Real

variable {g n d : ℕ}

namespace TraceAux
variable {F : Frame g n d} {v w : E g} {U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

variable (F) in
def Gives (v : E g) (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop := ∀ z, Same (F.θ (z + v)) (U *ᵥ F.θ z)

theorem Gives.mul (h : Gives F v U) (h' : Gives F w V) : Gives F (v + w) (U * V) := fun z => by
  rw [← mulVec_mulVec, add_comm v, ← add_assoc]
  exact same_mulVec (h _) (h' z)

theorem gives_lat (a) : Gives F (lat F.Ω a) 1 := fun z => by
  rw [one_mulVec]
  exact same_lat F a z

theorem Gives.pow (h : Gives F v U) (k : ℕ) : Gives F (k • v) (U ^ k) := by
  induction k with
  | zero => rw [zero_nsmul, pow_zero, ← lat_zero (Ω := F.Ω)]; exact gives_lat 0
  | succ k ih => rw [succ_nsmul, pow_succ]; exact ih.mul h

theorem Gives.unique (h : Gives F v U) (h' : Gives F v V) : ∃ c : ℂ, c ≠ 0 ∧ U = c • V := by
  obtain ⟨c, hc, e⟩ := (((auto F).mulVec U).proportional ((auto F).mulVec V) fun z => same_trans (same_symm (h z)) (h' z)).1
  exact ⟨c, hc, Indep.ext F.indep fun z => by rw [smul_mulVec]; exact e z⟩

theorem Gives.exact (h : Gives F v U) : ∃ c : ℂ, ∀ z, U *ᵥ F.θ z = (c * (fac ((d : ℂ) • 1) v z)⁻¹) • F.θ (z + v) := by
  obtain ⟨c, -, e⟩ := (((auto F).mulVec U).proportional ((auto F).translate v) fun z =>
    same_symm (same_trans (same_translate F v z) (h z))).1
  exact ⟨c, fun z => by rw [mul_smul]; exact e z⟩

theorem Gives.comm (h : Gives F v U) (h' : Gives F w V) : U * V = ep w v ^ d • (V * U) := by
  obtain ⟨c, e⟩ := h.exact
  obtain ⟨c', e'⟩ := h'.exact
  refine Indep.ext F.indep fun z => ?_
  rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, e', mulVec_smul, mulVec_smul, e, e', smul_smul, smul_smul, smul_smul,
    add_right_comm]
  have : (fac ((d : ℂ) • 1) w z)⁻¹ * (fac ((d : ℂ) • 1) v (z + w))⁻¹ =
      ep w v ^ d * ((fac ((d : ℂ) • 1) v z)⁻¹ * (fac ((d : ℂ) • 1) w (z + v))⁻¹) := by
    simp only [fac_eq, expRiemannForm_pow, ← exp_neg, ← exp_add, inner_add_right]
    congr 1
    ring
  congr 1
  linear_combination c * c' * this

theorem Gives.scalar {a} (h : Gives F v U) (hv : d • v = lat F.Ω a) : ∃ c : ℂ, c ≠ 0 ∧ U ^ d = c • 1 :=
  (h.pow d).unique (hv ▸ gives_lat a)

theorem exists_gives (hd : 0 < d) (hn : n + 1 = d ^ g) {a} (hv : d • v = lat F.Ω a) : ∃ U, Gives F v U := by
  have B := (auto F).translate v
  simp only [← expRiemannForm_nsmul_right, hv, expRiemannForm_lattice_eq_one F.principal, mul_one] at B
  obtain ⟨γ, hγ⟩ := (auto F).exists_matrix B F.principal hd hn F.indep
  refine ⟨γ, fun z => ?_⟩
  rw [← hγ]
  exact same_symm (same_translate F v z)

theorem nsmul_rat (Ω : Period g) (hd : 0 < d) (a : HomologyBasisIndex g → ℤ) : d • rat Ω (fun i => a i / d) = lat Ω a := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [rat, lat, ← map_nsmul]
  congr 1
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  push_cast
  field_simp

theorem Gives.mem_lat (hd : 0 < d) (hn : n + 1 = d ^ g) (h : Gives F v U) (ht : U.trace ≠ 0) : ∃ a, v = lat F.Ω a := by
  refine FrameAux.mem_lat F.principal fun b => ?_
  have hb := nsmul_rat F.Ω hd b
  obtain ⟨W, hW⟩ := exists_gives hd hn hb
  obtain ⟨c, hc, e⟩ := hW.scalar hb
  have h1 := congrArg (fun A => (A * W ^ (d - 1)).trace) (h.comm hW)
  simp only [smul_mul_assoc, trace_smul] at h1
  rw [mul_assoc, mul_assoc, trace_mul_comm W, mul_assoc, ← pow_succ, ← pow_succ', Nat.sub_add_cancel hd, e, mul_smul_comm,
    mul_one, trace_smul, ← expRiemannForm_nsmul_left, hb, smul_eq_mul, smul_eq_mul] at h1
  exact mul_right_cancel₀ (mul_ne_zero hc ht) (by rw [← h1, one_mul])

theorem rat_eq_iff (Ω : Period g) (hd : 0 < d) (a a' s : HomologyBasisIndex g → ℤ) :
    rat Ω (fun i => a i / d) = rat Ω (fun i => a' i / d) + lat Ω s ↔ a - a' = d • s := by
  have : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [rat, rat, lat, ← map_add, Ω.injective.eq_iff, funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [← Int.cast_inj (α := ℝ), Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
  push_cast
  rw [← sub_eq_iff_eq_add', ← sub_div, div_eq_iff this, mul_comm]

end TraceAux
open TraceAux

theorem lTrace : LTrace := by
  intro g n d F hd hn
  refine ⟨fun a U h => ?_, fun a a' U U' h h' => ⟨fun ⟨s, hs⟩ => ?_, fun hs => ?_⟩⟩
  · obtain ⟨c, -, e⟩ := Gives.scalar h (nsmul_rat F.Ω hd a)
    exact ⟨c, e⟩
  · have h1 := Gives.mul h'.2 (gives_lat s)
    rw [mul_one, ← (rat_eq_iff F.Ω hd a a' s).2 hs] at h1
    obtain ⟨c, -, e⟩ := h1.unique h.2
    refine ⟨c, ?_, e⟩
    have h2 := h'.1
    rw [e, smul_pow, h.1] at h2
    simpa using congrFun (congrFun h2 0) 0
  · by_contra ht
    obtain ⟨s, e⟩ := ((Gives.pow h.2 (d - 1)).mul h'.2).mem_lat hd hn ht
    refine hs ⟨a + -s, (rat_eq_iff F.Ω hd a a' _).1 ?_⟩
    have h1 := succ_nsmul (rat F.Ω fun i => a i / d) (d - 1)
    rw [Nat.sub_add_cancel hd, nsmul_rat F.Ω hd] at h1
    rw [lat_add, lat_neg, h1, ← e]
    abel

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
