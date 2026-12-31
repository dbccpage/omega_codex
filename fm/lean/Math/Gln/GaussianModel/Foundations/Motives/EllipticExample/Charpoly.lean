import Gln.GaussianModel.Foundations.Motives.EllipticExample.KernelSize
import Gln.GaussianModel.Foundations.Motives.EllipticExample.TateModule

noncomputable section
namespace GaussianFoundations.Motives.Example
open Polynomial WeierstrassCurve Affine Matrix PadicInt

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] {W : Affine k} [W.IsElliptic] {φ : Module.End ℤ W.Point} {a b : ℤ}
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {q : ℕ → (Fin 2 → ℤ_[ℓ]) →+ W.Point}

theorem HasDeg.le_of_kills (h : HasDeg φ b) (hb : 0 < b) (h2 : (2 : k) ≠ 0) (hq : Embeds q) {n} (e : ∀ v, φ (q n v) = 0) :
    ((ℓ : ℤ) ^ n) ^ 2 ≤ b := by
  lift b to ℕ using hb.le
  let f (z : Fin 2 → ZMod (ℓ ^ n)) := q n fun i => ((z i).val : ℕ)
  have : f.Injective := fun z w e => funext fun i => by
    simpa only [pow_dvd_iff, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] using hq.eq_iff.1 e i
  have := (Set.encard_le_encard_of_injOn (s := .univ) (f := f) (t := {P | φ P = 0}) (fun z _ => e _) this.injOn).trans (h.encard_le (mod_cast hb) h2)
  simp at this
  exact_mod_cast this

theorem HasDeg.charpoly (hφ : HasDeg φ b) (h : HasDeg (φ - 1) (b - a + 1)) (ne : a ^ 2 ≠ 4 * b) (h2 : (2 : k) ≠ 0) (hq : Embeds q)
    {M : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hM : ∀ n v, φ (q n v) = q n (M *ᵥ v)) : M.trace = a ∧ M.det = b := by
  obtain ⟨j, j0, hj⟩ := hφ.quadratic h
  have e : j • (M * M - a • M + b • 1) = 0 := mulVec_injective <| funext fun v => hq.ext fun n => by
    simpa only [smul_mulVec, add_mulVec, sub_mulVec, ← mulVec_mulVec, one_mulVec, zero_mulVec, map_zsmul, map_add, map_sub, map_zero, ← hM,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, LinearMap.zero_apply]
      using LinearMap.congr_fun hj (q n v)
  replace e (i j) := congrFun₂ ((smul_eq_zero_iff_right j0).1 e) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply] at e
  simp [Matrix.mul_apply] at e
  rw [trace_fin_two, det_fin_two]
  by_contra H
  obtain ⟨e₁, e₂, e₃⟩ : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
    have : M 0 0 + M 1 1 - a ≠ 0 := by clear * - e H; grind
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ this <;> clear * - e <;> grind
  have lt := (hφ.sq_le h).lt_of_ne ne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * b) (mod_cast hℓ.out.one_lt : (1 : ℤ) < ℓ)
  have big (m : ℤ) (hm : (ℓ : ℤ_[ℓ]) ^ n ∣ M 0 0 - m) := (hφ.affine h 1 m).le_of_kills (n := n) (by nlinarith [sq_nonneg (2 * m - a)]) h2 hq
    fun v => by
      change (1 : ℤ) • φ (q n v) - m • q n v = 0
      rw [one_smul, hM, ← map_zsmul, sub_eq_zero, hq.eq_iff]
      refine fun i => (hm.mul_right (v i)).trans (dvd_of_eq ?_)
      fin_cases i <;> simp [e₁, e₂, e₃, sub_mul]
  have hm := Ideal.mem_span_singleton.1 (appr_spec n (M 0 0))
  have l : ((M 0 0).appr n : ℤ) < ℓ ^ n := mod_cast appr_lt _ n
  generalize (M 0 0).appr n = m at hm l
  have b₁ := big m (by simpa)
  have b₂ := big (m - ℓ ^ n) (by simpa [← sub_add] using hm)
  generalize (ℓ : ℤ) ^ n = N at b₁ b₂ l hn
  have : N ^ 2 ≤ m * (N - m) + b := le_of_mul_le_mul_left (a := N)
    (by linarith [mul_le_mul_of_nonneg_left b₁ (sub_pos.2 l).le, mul_le_mul_of_nonneg_left b₂ m.cast_nonneg]) (by omega)
  linarith [sq_nonneg (2 * m - N), Int.le_self_sq N, sq_nonneg a]

end GaussianFoundations.Motives.Example
