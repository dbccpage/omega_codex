import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Congruence

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places
open GaussianFoundations.Ideles (Place pnorm)
open Complex (I)

variable {F : Type} [Field F] [NumberField F] {α : Place F → Fin 3 → ℂ}

theorem CongruenceIn.twist {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {div} (h : CongruenceIn Θ div α) (t : ℝ) :
    CongruenceIn Θ div fun v i => (pnorm v : ℂ) ^ (t * I) * α v i := by
  obtain ⟨Z, N, P, d, ρ, pos, h⟩ := h
  let c (s : P.S) : unitary ℂ := ⟨Circle.exp (Z.pos s * t), by simp [Unitary.mem_iff_star_mul_self, Complex.conj_mul', -Circle.coe_exp]⟩
  have mul s u : c (s * u) = c s * c u := Subtype.ext (by simp [c, Z.pos_mul, add_mul, Complex.exp_add])
  have := Z.continuous_pos
  refine ⟨Z, N, P, d, ⟨.mk' (fun s => c s • ρ s) fun s u => Subtype.ext ?_, continuous_induced_rng.2 ?_⟩, pos, fun ε p => (h ε p).mono fun v h z m => ?_⟩
  · rw [mul, map_mul]; exact mul_smul_mul_comm (c s).1 (c u).1 (ρ s).1 (ρ u).1
  · change Continuous fun s : P.S => (Circle.exp (Z.pos s * t)).1 • (ρ s).1; fun_prop
  obtain ⟨z, k, rfl⟩ := (spectrum.unit_smul_eq_smul (ρ (P.Fr v)).1 (Unitary.toUnits (c (P.Fr v)))).subset m
  have e : (pnorm v.1 : ℂ) ^ (t * I) = c (P.Fr v) := by
    simp [c, P.pos_Fr, Complex.cpow_def, (Ideles.one_lt_pnorm v.1).ne_zero, mul_assoc]
  exact (h z k).imp fun i l => by simpa [e, Units.smul_def, ← mul_sub]

theorem Full.Congruence.twist (h : Full.Congruence α) (t : ℝ) : Full.Congruence fun v i => (pnorm v : ℂ) ^ (t * I) * α v i :=
  have ⟨L, _, _, _, large, readings, Θ, div, fields, codes, h⟩ := h
  ⟨L, _, _, _, large, readings, Θ, div, fields, codes, h.twist t⟩

end SteinbergRankThree
