import Gln.GaussianModel.RationalPoints.Construction.Plane.PositiveMatrices
import Gln.GaussianModel.RationalPoints.Construction.Instability.BogomolovInequality

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane
open Matrix Zeros Zeros.Spectrum SlopeInstability Mixture
open scoped NNReal ENNReal
variable {Z : Flow} {S : Spectrum Z} {π : S.Zero} {e : S.N}

namespace Limit
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (L : Matrix I J ℝ) (g : Forms e I)

omit [DecidableEq I] [DecidableEq J] in
theorem dotProduct_conj (A : Matrix I I ℝ) (s t) : s ⬝ᵥ (Lᵀ * A * L) *ᵥ t = L *ᵥ s ⬝ᵥ A *ᵥ L *ᵥ t := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem mat_pull : ∀ σ, mat σ (pull L g) = Lᵀ * mat σ g * L
  | .A => g.1.matrix_comap L
  | .M => by
    rw [← IntForm.matrix_quad (A := Lᵀ * mat .M g * L) (by simp [Matrix.IsSymm, (isSymm_mat g .M).eq, Matrix.mul_assoc])]
    simp only [quad, dotProduct_conj]; rfl

theorem entry_pull (σ s t) : entry σ s t (pull L g) = entry σ (L *ᵥ s) (L *ᵥ t) g := by rw [entry_apply, mat_pull, dotProduct_conj, entry_apply]

theorem isReal_pull {g : Forms e I} (h : IsReal g) : IsReal (pull L g) :=
  (congrArg (Form.ofMatrix e) (g.1.matrix_comap L)).trans ((Form.comap_ofMatrix _ L).symm.trans (congrArg _ h))

theorem snd_apply (t : I → ℤ) : g.2.1 t = entry .M (t ·) (t ·) g := (IntForm.quad_matrix g.2.2 t).symm

theorem polar_snd (t v : I → ℤ) : polar t v g.2 = entry .M (t ·) (v ·) g := by
  have a : (fun j => ((t + v) j : ℝ)) = (fun j => (t j : ℝ)) + fun j => (v j : ℝ) := by ext; simp
  have := LinearMap.congr_fun (entry_comm .M (t ·) (v ·)) g
  simp only [polar_apply, snd_apply, a, entry_apply, mulVec_add, dotProduct_add, add_dotProduct] at this ⊢; linarith

theorem entry_smul_smul (σ) (q r : ℝ) (s t) : entry σ (q • s) (r • t) g = q * r * entry σ s t g := by simp [entry_apply, mulVec_smul]; ring

theorem entry_single (σ i j) : entry σ (Pi.single i 1) (Pi.single j 1) g = mat σ g i j := by simp [entry_apply]

def unit (i : Option (Fin 2)) : Fin 2 → ℝ := i.elim ![3 / 5, 4 / 5] (Pi.single · 1)

@[simp] theorem unit_dot (i) : unit i ⬝ᵥ unit i = 1 := by cases i <;> norm_num [unit]

abbrev Tests := Side × Option (Fin 2)

def test (a : Tests) : Module.Dual ℝ (Forms e (Fin 2)) := entry a.1 (unit a.2) (unit a.2)

variable (e) in
def axis (σ : Side) (i : Fin 2) : Dir e (Fin 2) := match σ with
  | .A => .inl (realVectorEmbedding e (Pi.single i 1))
  | .M => .inr (Pi.single i 1)

theorem ev_axis : ∀ σ i, (dirs e _).ev (axis e σ i) = test (σ, some i)
  | .A, _ => LinearMap.ext fun g => g.1.apply_realVectorEmbedding _
  | .M, i => LinearMap.ext fun g => (snd_apply g _).trans (by simp only [test]; congr <;> ext <;> simp [unit, Pi.single_apply])

theorem exists_dir : ∀ a, ∃ (x : _) (c : ℝ≥0), test a = (c : ℝ) • (dirs e _).ev x
  | (σ, some i) => ⟨axis e σ i, 1, by simp [ev_axis]⟩
  | (σ, none) => ⟨intDir e (σ, ![3, 4]), 5⁻¹ * 5⁻¹, LinearMap.ext fun g => by
    rw [ev_intDir, intDyad, dual_outerProduct]; simp [test, unit, entry_apply, dotProduct, mulVec]; ring⟩

end Limit

variable {Ω : Type*} {I α : Ω → Type*} [∀ ω, Fintype (I ω)] [∀ ω, DecidableEq (I ω)] [∀ ω, Lattice (α ω)] [∀ ω, BoundedOrder (α ω)]
  [∀ ω, RankLattice (α ω)] {M : ∀ ω, Member e (I ω) (α ω)}

namespace View
open Limit
variable (p : View M) (ℓ : Module.Dual ℝ (Forms e (Fin 2)))

def instabilityAt : ℝ := (M p.ω).V.instability p.chain (ℓ ∘ₗ pull p.L)
def errorAt : ℝ := ∑ b, ℓ (pull p.L ((M p.ω).size b)) ^ 2

def extra (f : Forms e (Fin 2) → ℝ) : ℝ := p.mean f - p.split.mean f

def upper (x v : Dir e (Fin 2)) : ℝ := p.disc x v + 2⁻¹ * (p.error x x + p.error v v)

def Rational : Prop := ∀ i j, ∃ q : ℚ, p.L i j = q

theorem extra_add (f g) : (p.extra fun x => f x + g x) = p.extra f + p.extra g := by simp only [extra, mean, DegreeData.mean_add]; ring
theorem extra_sub (f g) : (p.extra fun x => f x - g x) = p.extra f - p.extra g := by simp only [extra, mean, DegreeData.mean_sub]; ring
theorem extra_mul (c f) : (p.extra fun x => c * f x) = c * p.extra f := by simp only [extra, mean, DegreeData.mean_const_mul]; ring

theorem extra_sum {ι : Type*} (s : Finset ι) (f : ι → Forms e (Fin 2) → ℝ) : (p.extra fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, p.extra (f i) := by
  simp only [extra, mean, DegreeData.mean_sum, Finset.sum_sub_distrib]

theorem split_mean (f) : p.split.mean f = ∑ a, rk ((M p.ω).H a) * f (pull p.L ((M p.ω).γ a)) := (M p.ω).mean_split _

theorem error_self (x) : p.error x x = p.errorAt ((dirs e _).ev x) := by simp only [error, errorAt, sq]

theorem disc_comm (x v) : p.disc x v = p.disc v x := congrArg p.extra <| funext fun g => by
  obtain x | x := x <;> obtain v | v := v <;> simp [Directions.ch, mul_comm, polar_snd]
  exacts [g.1.norm_kappa_comm x v, by rw [entry_comm]]

theorem mean_linear : p.mean ℓ = p.split.mean ℓ :=
  ((M p.ω).V.mean_linear _ (ℓ ∘ₗ pull p.L)).trans ((M p.ω).V.mean_linear _ (ℓ ∘ₗ pull p.L)).symm

variable {p} {q r : ℝ} {x v : Dir e (Fin 2)} {x' v' : Dir e (I p.ω)}

theorem Lifts.ev (h : p.Lifts q x x') (g) : (dirs e _).ev x' g = q ^ 2 * (dirs e _).ev x (pull p.L g) := by
  cases h with
  | probe x => exact g.1.apply_smul ..
  | vector h => simp [snd_apply, h, entry_smul_smul, entry_pull, sq]

theorem Lifts.ch (h : p.Lifts q x x') (k : p.Lifts r v v') (g) : (dirs e _).ch x' v' g = q ^ 2 * r ^ 2 * (dirs e _).ch x v (pull p.L g) := by
  suffices (dirs e _).mixed x' v' g g = q ^ 2 * r ^ 2 * (dirs e _).mixed x v (pull p.L g) (pull p.L g) by
    simp only [Directions.ch, this, h.ev, k.ev]; ring
  obtain x | h := h <;> obtain v | k := k
  · simp only [Directions.sum_mixed_inl, probeDirections_mixed, show (pull p.L g).1 = Form.comap (.ofMatrix _ p.L) g.1 from rfl, Form.kappa_comap, map_smul,
      LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    ring
  · simp
  · simp
  · simp [polar_snd, h, k, entry_smul_smul, entry_pull]; ring

theorem abs_disc_sub_le (p : View M) {q r : ℝ} {x v x' v'} (h : p.Lifts q x x') (k : p.Lifts r v v') :
    |(M p.ω).V.disc p.chain (M p.ω).χ x' v' - q ^ 2 * r ^ 2 * p.disc x v| ≤ q ^ 2 * r ^ 2 * ((p.error x x + p.error v v) / 2) := by
  refine le_of_eq_of_le (congrArg abs ?_) (((M p.ω).disc_split x' v').trans ?_)
  · rw [disc, split_mean, ← (M p.ω).mean_split fun g => (dirs e _).ch x v (pull p.L g)]
    simp only [DegreeData.disc, funext (h.ch k), DegreeData.mean_const_mul, mean]; ring
  · simp only [error, h.ev, k.ev, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by
      linarith [sq_nonneg (q * r * ((dirs e _).ev x (pull p.L ((M p.ω).size b)) - (dirs e _).ev v (pull p.L ((M p.ω).size b))))]

namespace Rational
variable (h : p.Rational) (P P' : Mixture (Dir e (Fin 2)))
include h

theorem exists_lift : ∃ q : ℤ, q ≠ 0 ∧ ∀ x, ∃ x', p.Lifts q x x' := by
  choose a k using h
  obtain ⟨q, m⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (Function.uncurry a)
  choose n m using m
  have H i j : (n (i, j) : ℝ) = q.1 * a i j := by simpa using congrArg (Rat.cast (K := ℝ)) (m (i, j))
  refine ⟨q, by simp, Sum.rec (fun x => ⟨_, .probe x⟩) fun t => ⟨.inr fun i => ∑ j, n (i, j) * t j, .vector ?_⟩⟩
  ext; simp [H, k, mulVec, dotProduct]; ring

theorem exists_map : ∃ f : Mixture (Dir e (Fin 2)) → Mixture (Dir e (I p.ω)), (∀ P, (dirs e _).mix (f P) = (dirs e _).mix P ∘ₗ pull p.L) ∧
    ∀ P' P, ((f P').eval fun x => (f P).eval ((M p.ω).V.disc p.chain (M p.ω).χ x)) ≤ P'.eval fun x => P.eval (p.upper x) := by
  choose q n f k using h.exists_lift
  refine ⟨fun P => (‖(q : ℝ)‖₊ ^ 2)⁻¹ • Mixture.map f P, fun P => LinearMap.ext fun g => ?_, fun P' P => ?_⟩
  · simp [Directions.mix_apply, (k _).ev, eval_const_mul, n]
  simp only [Mixture.eval_smul, eval_map, ← eval_const_mul, NNReal.coe_inv, NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs]
  refine P'.eval_mono fun x => P.eval_mono fun v => ?_
  rw [inv_mul_le_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), upper]
  linarith [(abs_le.1 (p.abs_disc_sub_le (k x) (k v))).2]

theorem exists_mix : ∃ R, (dirs e _).mix R = (dirs e _).mix P ∘ₗ pull p.L := let ⟨_, k, _⟩ := h.exists_map; ⟨_, k P⟩

theorem finite : p.chain.heat ((M p.ω).V.along ((dirs e _).mix P ∘ₗ pull p.L)) ≠ ∞ := let ⟨R, k⟩ := h.exists_mix P; k ▸ p.finite.mix R

theorem size_nonneg (b) : 0 ≤ (dirs e _).mix P (pull p.L ((M p.ω).size b)) :=
  let ⟨R, k⟩ := h.exists_mix P; (R.eval_nonneg ((M p.ω).size_nonneg b)).trans_eq (LinearMap.congr_fun k _)

theorem exists_test (a) : ∃ R, (dirs e _).mix R = test a ∘ₗ pull p.L := by
  obtain ⟨x, c, k⟩ := exists_dir (e := e) a
  simpa only [k, Directions.mix_smul, Directions.mix_dirac] using h.exists_mix (c • dirac x)

theorem instability_le [∀ ω, CompleteSpace (α ω)] : p.instabilityAt ((dirs e _).mix P) ≤
    p.instabilityAt ((dirs e _).mix (P + P')) + 2 * (P'.eval fun x => P.eval (p.upper x)) + P'.eval fun x => P'.eval (p.upper x) := by
  obtain ⟨f, k, l⟩ := h.exists_map
  grw [← l, ← l]
  simpa only [instabilityAt, Directions.mix_add, k, LinearMap.add_comp] using (M p.ω).cools.instability_le (f P) (f P') p.finite

theorem instability_split (a) : p.split.instabilityAt (test a) ≤ p.errorAt (test a) := by
  obtain ⟨x, c, k⟩ := exists_dir (e := e) a
  choose q n f l using h.exists_lift
  have E : test a ∘ₗ pull p.L = (c / q ^ 2 : ℝ) • (dirs e _).ev (f x) := LinearMap.ext fun g => by simp [k, (l x).ev]; field_simp
  change (M p.ω).V.instability (M p.ω).split (test a ∘ₗ pull p.L) ≤ ∑ b, (test a ∘ₗ pull p.L) ((M p.ω).size b) ^ 2
  grw [E, DegreeData.instability_smul _ _ _ (by positivity), (M p.ω).instability_split]
  simp [Finset.mul_sum, mul_pow]

end Rational
end View
end GaussianFoundations.Points.Construction.Plane
