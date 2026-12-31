import Gln.GaussianModel.TensorProducts.WeilInequality.Defs
import Gln.GaussianModel.TensorProducts.Hodge.Comparison

noncomputable section
namespace GaussianTensorProducts.WeilInequalityCycles
open Grand Grand.Limit Real Theory Finset Filter Number ComplexConjugate

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ} {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ : ℝ}
  {M : ℕ} {R α c C : ι → ℝ} {a b : ι → ℝ → ℝ}

variable (n) in
def lifted (a : ℝ → ℝ) (s : ℝ) : ℂ := (exp (half n / 2 * s) * a s : ℝ)

theorem shaped_eq (α a) (X : Loc P) : shaped ρ α a X = Hodge.cycleAt ρ α (lifted n a) X := rfl

theorem five_le : placesOver (P := P) {p | ¬p ∣ 6 * M} ⊆ placesOver {p | 5 ≤ p} := fun _ ⟨p, o, pr, z⟩ =>
  ⟨p, pr.five_le_of_ne_two_of_ne_three (by rintro rfl; exact o (.mul_right (by simp) _)) (by rintro rfl; exact o (.mul_right (by simp) _)), pr, z⟩

namespace Rough

theorem shift (α : ι → ℝ) : Rough R a → Rough R fun i s => a i (s - α i)
  | ⟨K, k, h⟩ => ⟨K, k, fun i σ => ⟨(h i _).1, fun s => by simpa using (h i (σ - α i)).2 (s - α i)⟩⟩

theorem profile {χ : ι → ℝ → ℂ} (e : ∀ i s, |s - α i| ≤ 1 → χ i s = (b i s * a i s : ℝ)) : Rough R a → Lip R b → IsProfile R α χ
  | ⟨K, k, h⟩, ⟨L, l, g⟩ => ⟨fun i => |K i| + 2 * L i, by bounded, fun i σ m => by
    have z := (abs_nonneg _).trans (g i σ).1
    rw [e i σ (by linarith), Complex.norm_real]
    refine ⟨(norm_mul_le_of_le (α := ℝ) (g i σ).1 (h i σ).1).trans (by linarith [abs_nonneg (K i)]), fun s m => ?_⟩
    rw [e i s (by linarith), ← Complex.ofReal_sub, Complex.norm_real, show ∀ a b c d : ℝ, a * b - c * d = a * (b - d) + (a - c) * d by intros; ring]
    refine (norm_add_le_of_le (E := ℝ) (norm_mul_le_of_le (g i s).1 ((h i σ).2 s)) (norm_mul_le_of_le ((g i σ).2 s) (h i σ).1)).trans ?_
    have : L i * exp (K i) + L i ≤ exp (|K i| + 2 * L i) := by
      rw [exp_add]; nlinarith [add_one_le_exp (2 * L i), exp_le_exp.2 (le_abs_self (K i)), one_le_exp (abs_nonneg (K i))]
    nlinarith [abs_nonneg (s - σ)]⟩

variable (n) (h : Rough R a) (k : Bounded R fun i => exp |α i|)
include h k

protected theorem lifted : IsProfile R α fun i => lifted n (a i) :=
  let ⟨_, l, e⟩ := Lip.exists_exp k (half n / 2); h.profile (fun i s m => by rw [e i s m, lifted]) l

theorem tilted (bc : Bounded R c) : IsProfile R α fun i => lifted n fun s => -2 * c i * (1 + exp (-s)) * a i s := by
  obtain ⟨b, l, e⟩ := Lip.exists_exp k (half n / 2)
  obtain ⟨b', l', e'⟩ := Lip.exists_exp k (-1)
  refine h.profile (fun i s m => ?_) (l.mul ((Lip.const ((Bounded.const (-2)).mul bc)).mul ((Lip.const (.const 1)).add l')))
  simp only [e i s m, e' i s m, lifted, neg_one_mul, mul_assoc]

end Rough

variable (P) in
theorem exists_turn (vec : ∀ k, IsVector M (A k) (F k)) (r : 0 < ρ) (r' : ρ ≤ 1 / 8) : ∃ κ : ℝ → ℂ, (∀ t, ‖κ t‖ = exp (half n / 2 * t)) ∧
    ∀ {ι : Type} {R α β t : ι → ℝ} {𝒮 : Theory R P} {X Y a}, (∀ i, α i + t i = β i) → (Bounded R fun i => exp |t i|) → (Bounded R fun i => exp |β i|) →
      (∀ i, ∀ p ∈ 𝒮.good i, flow (t i) p ∈ 𝒮.good i) → (∀ i, 𝒮.good i ⊆ placesOver {q | ¬q ∣ 6 * M}) → Rough R a → 𝒮.full.IsProduct F ρ α X →
      𝒮.full.IsProduct F ρ β Y → 𝒮.full.Null fun i => cut (fun p => strip ρ (β i) p / 2) *
        (κ (t i) • Loc.pull (flow (t i)) (shaped ρ (α i) (fun s => a i (s - α i)) (X i)) - shaped ρ (β i) (fun s => a i (s - β i)) (Y i)) := by
  obtain ⟨τ, h⟩ := exists_phase P vec r r'
  refine ⟨fun t => exp (half n / 2 * t) * (Complex.exp (τ * t * .I))⁻¹, fun t => by simp [Complex.norm_exp], @fun ι R α β t 𝒮 X Y a e bt bβ inv legs ro x y => ?_⟩
  have l := (label_full (𝒯 := 𝒮) bβ (fun i => (legs i).trans five_le) r r' ((ro.shift β).lifted n bβ))
  refine ((h bt inv x (by simpa only [e] using y) legs).mul (((Tame.cut (Hodge.under r r' l.slim).slim).mul l.tame).mul
    (.const (c := fun i => (Complex.exp (τ * t i * .I))⁻¹) (.of_le_const 1 fun _ => by simp [Complex.norm_exp])))).congr fun i => ?_
  have p : Loc.pull (flow (t i)) (shaped ρ (α i) (fun s => a i (s - α i)) (X i)) =
      ((exp (half n / 2 * t i) : ℝ) : ℂ)⁻¹ • shaped ρ (β i) (fun s => a i (s - β i)) (Loc.pull (flow (t i)) (X i)) := by
    simp only [shaped, map_mul, Loc.pull_cut, Loc.pull_label₂, strip_flow, profile, spot_flow, e, sub_sub, add_comm (t i), mul_sub, exp_sub]
    rw [← mul_smul_comm, ← smul_mul_assoc, Algebra.smul_def, ← label_const₂, ← label_mul₃]
    congr 3; ext; simp only [profile]; push_cast; ring
  beta_reduce
  rw [p, smul_smul, mul_right_comm _ (_⁻¹) (_⁻¹), mul_inv_cancel₀ (by simp), one_mul, ← mul_assoc (cut _), cut_mul_of_le fun _ => half_le_self (strip_nonneg r _)]
  simp only [shaped_eq, Hodge.cycleAt, mul_sub, mul_smul_comm, ← mul_assoc (cut _) (cut _), cut_mul_self, ← Algebra.commutes, ← Algebra.smul_def, sub_mul,
    smul_mul_assoc, smul_sub, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_inv_cancel₀ (Complex.exp_ne_zero _), one_smul]
  simp only [Algebra.smul_def]; ring

theorem cauchy {l : Filter ι} {x y : ι → Cls P} {ε : ℝ} (pos : 0 < ε) (h : ∀ u : ι → ℂ, (∀ i, ‖u i‖ = 1) →
    ∀ᶠ i in l, -C i ≤ (-1) ^ half n * (deg ((ε : ℂ) • (x i + u i • y i) * star ((ε : ℂ) • (x i + u i • y i)))).re) :
    ∀ᶠ i in l, ‖deg (star (x i) * y i)‖ ≤ |C i| / ε ^ 2 + ‖deg (star (x i) * x i)‖ + ‖deg (star (y i) * y i)‖ := by
  choose u one e using fun i => Complex.exists_norm_eq_mul_self (-(-1) ^ half n * deg (star (x i) * y i))
  filter_upwards [h u one] with i h
  have k : conj (deg (star (x i) * y i)) = deg (star (y i) * x i) := by simpa [mul_comm] using (deg_star (star (x i) * y i)).symm
  have o : conj (u i) * u i = 1 := by simp [Complex.conj_mul', one]
  rw [mul_comm (_ • _), show deg _ = (ε ^ 2 : ℝ) * (deg (star (x i) * x i) + deg (star (y i) * y i) + u i * deg (star (x i) * y i) + conj (u i * deg (star (x i) * y i))) by
    simp only [star_smul, star_add, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, map_smul, map_add, map_mul, k, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast; linear_combination ε ^ 2 * deg (star (y i) * y i) * o] at h
  simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re] at h
  have a := abs_le.1 (Complex.abs_re_le_norm (deg (star (x i) * x i)))
  have b := abs_le.1 (Complex.abs_re_le_norm (deg (star (y i) * y i)))
  rw [mul_left_comm, ← div_le_iff₀' (by positivity), neg_div] at h
  have : C i / ε ^ 2 ≤ |C i| / ε ^ 2 := by gcongr; exact le_abs_self _
  have e := congrArg Complex.re (e i)
  obtain p | p := (half n).even_or_odd <;> simp only [p.neg_one_pow, neg_neg, neg_mul, one_mul, mul_neg, norm_neg, Complex.neg_re, Complex.ofReal_re] at e h <;>
    linarith [norm_nonneg (deg (star (x i) * y i))]

end GaussianTensorProducts.WeilInequalityCycles
