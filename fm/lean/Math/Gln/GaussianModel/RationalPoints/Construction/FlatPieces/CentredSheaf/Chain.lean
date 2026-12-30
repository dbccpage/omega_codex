import Gln.GaussianModel.RationalPoints.Construction.Plane.Defs
import Gln.GaussianModel.RationalPoints.Construction.Instability.BogomolovInequality
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.OrbitCentres

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset MeasureTheory Matrix Zeros SlopeInstability Plane Mixture
open GaussianFoundations.Flag hiding Chain
open scoped NNReal ENNReal
variable {Z : Flow} {S : Spectrum Z} {e : S.N} {I α : Type*} [Fintype I] [DecidableEq I] [Lattice α] [BoundedOrder α] [RankLattice α]

theorem exists_step_chain {C : α → Prop} {G : Flag α} {l h δ : ℝ} (L : Levels G l h) (m : G.In C) (pos : 0 < δ) :
    ∃ (c : Chain C) (F : Flag α), Set.range c ⊆ Set.range G ∧ Set.range F ⊆ Set.range c ∧ d2 F G ^ 2 ≤ δ ^ 2 * rk (⊤ : α) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((h - l) / δ)
  rw [div_le_iff₀ pos] at hn
  have s : Score fun x => δ * ⌊δ⁻¹ * (x + -h)⌋ + h :=
    (Score.add h).comp ((Score.mul pos.le).comp (Score.floor.comp ((Score.mul (inv_pos.2 pos).le).comp (.add _))))
  refine ⟨⟨n, fun j => G (h - j * δ), fun _ _ _ => G.antitone (by gcongr), by simp [L.bot], L.eq_top (by linarith), fun _ => m _⟩, G.comp _ s,
    Set.range_comp_subset_range _ G, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [G.comp_apply s (a := δ * ⌈δ⁻¹ * (t - h)⌉ + h) fun x => by
      rw [← sub_le_iff_le_add, ← inv_mul_le_iff₀ pos, ← Int.ceil_le, Int.le_floor, le_inv_mul_iff₀ pos, le_add_neg_iff_add_le]]
    obtain ⟨k, e | e⟩ := Int.eq_nat_or_neg ⌈δ⁻¹ * (t - h)⌉ <;> rw [e]
    · exact ⟨0, (L.eq_bot (by simp)).trans (L.eq_bot (le_add_of_nonneg_left (by positivity))).symm⟩
    · exact ⟨k, congrArg G (by push_cast; ring)⟩
  · rw [d2_comp_sq]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const (δ ^ 2)) (.of_forall fun x => ?_)).trans (by simp [mul_comm])
    have a := (le_inv_mul_iff₀ pos).1 (Int.floor_le (δ⁻¹ * (x + -h)))
    have b := (inv_mul_lt_iff₀ pos).1 (Int.lt_floor_add_one (δ⁻¹ * (x + -h)))
    exact sq_le_sq' (by linarith) (by linarith)

variable (e) in
def dir : Side → (I → ℤ) → Dir e I
  | .A, t => .inl (realVectorEmbedding e (t ·))
  | .M, t => .inr t

@[simp] theorem ev_dir (σ) (t : I → ℤ) : (dirs e I).ev (dir e σ t) = entry σ (t ·) (t ·) := by
  refine LinearMap.ext fun g => ?_
  cases σ
  exacts [g.1.apply_realVectorEmbedding _, (IntForm.quad_matrix g.2.2 t).symm]

omit [Fintype I] in
theorem cast_single (i : I) : (fun j => ((Pi.single i 1 : I → ℤ) j : ℝ)) = Pi.single i 1 := by ext; simp [Pi.single_apply]

variable (e I) in
def basis (σ : Side) (r : ℝ) : Mixture (Dir e I) := ‖r‖₊ ^ 2 • ∑ i, dirac (dir e σ (Pi.single i 1))

theorem mix_basis (σ r) : (dirs e I).mix (basis e I σ r) = r ^ 2 • ∑ i, entry σ (Pi.single i 1) (Pi.single i 1) := by simp [basis, cast_single]

theorem positive_basis {r : ℝ} (h : r ≠ 0) : (basis e I .A r + basis e I .M r).Positive (dirs e I).forms := by
  rw [basis, basis, ← _root_.smul_add]
  refine .smul ?_ (pow_pos (nnnorm_pos.2 h) 2)
  simpa [dir, cast_single] using (positive_real (I := I) (e := e)).sum (Mixture.positive_basis (J := I))

theorem sum_side {M : Type*} [AddCommMonoid M] (f : Side → M) : ∑ σ, f σ = f .A + f .M := sum_pair (by decide)

theorem sum_signs (σ) : ∑ t : I → ℤˣ, entry (e := e) σ (fun i => ((t i : ℤ) : ℝ)) (fun i => ((t i : ℤ) : ℝ)) =
    (Fintype.card (I → ℤˣ) : ℝ) • ∑ i, entry σ (Pi.single i 1) (Pi.single i 1) := by
  have k (i j : I) : ∑ t : I → ℤˣ, ((t i : ℤ) : ℝ) * ((t j : ℤ) : ℝ) = if i = j then (Fintype.card (I → ℤˣ) : ℝ) else 0 := by
    split_ifs with h
    · simp only [h, ← Int.cast_mul, Int.units_coe_mul_self]; simp
    · have := Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle i (-1) : I → ℤˣ)) fun t => ((t i : ℤ) : ℝ) * ((t j : ℤ) : ℝ)
      simp [Ne.symm h] at this; linarith
  refine LinearMap.ext fun g => ?_
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, entry, LinearMap.coe_mk, AddHom.coe_mk, single_one_dotProduct, mulVec_single_one]
  simp only [dotProduct, mulVec, mul_sum, smul_eq_mul]
  rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]; simp only [mul_left_comm _ (mat σ g _ _), ← mul_sum, k]; simp [mul_comm]

variable (M : Member e I α) {r E : ℝ}

structure Mild (r E : ℝ) : Prop where
  ne : r ≠ 0
  diag (σ a i) : entry σ (Pi.single i 1) (Pi.single i 1) (M.γ a) = 0
  size (σ) (ξ : I → ℝ) : (∀ i, ξ i ^ 2 = 1) → r ^ 4 * ∑ b, entry σ ξ ξ (M.size b) ^ 2 ≤ E

theorem sqrt_instability_sum_le {J : Type*} (s : Finset J) (x : J → Dir e I) :
    √(M.V.heat M.split (∑ j ∈ s, (dirs e I).ev (x j))) ≤ ∑ j ∈ s, √(M.V.heat M.split ((dirs e I).ev (x j))) ∧
    √(M.V.instability M.split (∑ j ∈ s, (dirs e I).ev (x j))) ≤ ∑ j ∈ s, √(M.V.instability M.split ((dirs e I).ev (x j))) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ h =>
    have f := M.finite_split.mix (∑ j ∈ s, dirac (x j))
    simp only [Directions.mix_sum, Directions.mix_dirac, sum_cons] at f ⊢
    exact ⟨by grw [DegreeData.sqrt_chainInstability_add_le (M.finite_split _) f, h.1], by grw [DegreeData.sqrt_instability_add (M.finite_split _) f, h.2]⟩

namespace Mild
variable {M} (h : Mild M r E)
include h

theorem mix_γ (σ a) : (dirs e I).mix (basis e I σ r) (M.γ a) = 0 := by simp [mix_basis, h.diag]

theorem signs_le (σ) (t : I → ℤˣ) : ∑ b, entry σ (fun i => ((t i : ℤ) : ℝ)) (fun i => ((t i : ℤ) : ℝ)) (M.size b) ^ 2 ≤ E / r ^ 4 :=
  (le_div_iff₀' (by have := h.ne; positivity)).2 (h.size σ _ fun i => by rcases Int.units_eq_one_or (t i) with e | e <;> simp [e])

theorem size_le (σ) : ∑ b, (dirs e I).mix (basis e I σ r) (M.size b) ^ 2 ≤ E := by
  have n := h.ne
  have p : (0 : ℝ) < Fintype.card (I → ℤˣ) := by positivity
  have := sum_le_sum (s := univ) fun b _ => sq_sum_le_card_mul_sum_sq (s := univ)
    (f := fun t : I → ℤˣ => entry σ (fun i => ((t i : ℤ) : ℝ)) (fun i => ((t i : ℤ) : ℝ)) (M.size b))
  rw [← mul_sum, sum_comm] at this
  grw [sum_le_sum fun t _ => h.signs_le σ t] at this
  simp only [← LinearMap.sum_apply, sum_signs, mix_basis, LinearMap.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this ⊢
  rw [← mul_assoc, ← sq, mul_le_mul_iff_right₀ (by positivity), le_div_iff₀' (by positivity)] at this
  rwa [← pow_mul]

theorem nonneg : 0 ≤ E := le_trans (by positivity) (h.size_le .A)

theorem chainInstability_split_basis_le (σ) : M.V.heat M.split ((dirs e I).mix (basis e I σ r)) ≤ E := by
  have n := h.ne
  have := h.nonneg
  have p : (0 : ℝ) < Fintype.card (I → ℤˣ) := by positivity
  have k := (sqrt_instability_sum_le M univ fun t : I → ℤˣ => dir e σ (t ·)).2.trans <| sum_le_sum fun t _ =>
    Real.sqrt_le_sqrt ((M.instability_split _).trans (by simpa only [ev_dir] using h.signs_le σ t))
  simp only [ev_dir, sum_signs, sum_const, card_univ, nsmul_eq_mul] at k
  rw [M.V.instability_smul _ _ p.le, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.le, mul_le_mul_iff_right₀ p, Real.sqrt_le_sqrt_iff (by positivity),
    le_div_iff₀' (by positivity), show r ^ 4 = (r ^ 2) ^ 2 by ring, ← M.V.instability_smul _ _ (sq_nonneg r), ← mix_basis] at k
  simpa [DegreeData.instability, M.mean_split, h.mix_γ] using k

theorem le_rise (c) {σ τ : Side} (n : σ ≠ τ) : -E ≤ M.V.rise c M.χ (basis e I σ r) (basis e I τ r) := by
  have e₁ : M.V.rise c M.χ (basis e I σ r) (basis e I τ r) = M.V.rise M.split M.χ (basis e I σ r) (basis e I τ r) := by
    cases σ <;> cases τ <;> first | exact (n rfl).elim | simp [DegreeData.rise, basis, dir]
  rw [e₁, DegreeData.rise_eq, M.mean_split]
  simp only [h.mix_γ, mul_zero, sum_const_zero, zero_sub, neg_le_neg_iff]
  refine (eval_mono _ fun x => eval_mono _ fun v => (le_abs_self _).trans (M.disc_split x v)).trans ?_
  simp only [eval_fun_sum, eval_const_mul, eval_mul_const, ← Directions.mix_apply]
  have := sum_le_sum (s := univ) fun b _ => two_mul_le_add_sq ((dirs e I).mix (basis e I σ r) (M.size b)) ((dirs e I).mix (basis e I τ r) (M.size b))
  simp only [mul_assoc, ← mul_sum, sum_add_distrib] at this
  linarith [h.size_le σ, h.size_le τ]

theorem flagDeg_le {G : Flag α} (m : G.In M.V.Fin) {t : ℝ} (p : 0 ≤ t) :
    2 * t * flagDeg (M.V.along ((dirs e I).mix (basis e I .A r + basis e I .M r))) G ≤ ‖G‖ ^ 2 + t ^ 2 * (4 * E) := by
  have n := h.nonneg
  have a := DegreeData.sqrt_chainInstability_add_le (M.finite_split.mix (basis e I .A r)) (M.finite_split.mix (basis e I .M r))
  grw [h.chainInstability_split_basis_le, h.chainInstability_split_basis_le, Real.sqrt_le_left (by positivity), ← Directions.mix_add] at a
  have k := M.split.flagDeg_le (M.V.isDegree_mix (t.toNNReal • (basis e I .A r + basis e I .M r))) m
  rw [← DegreeData.ofReal_chainInstability (M.finite_split.mix _), ENNReal.ofReal_le_ofReal_iff (by simp), Directions.mix_smul, Real.coe_toNNReal _ p, M.V.finiteSecondMoment_smul _ _ p] at k
  generalize (dirs e I).mix (basis e I .A r + basis e I .M r) = P at a k ⊢
  have : flagDeg (M.V.along (t • P)) G = t * flagDeg (M.V.along P) G := by simp [flagDeg, ← integral_const_mul, mul_sub]
  grw [this, a] at k
  rw [← two_mul, mul_pow, Real.sq_sqrt n] at k; linarith

theorem exists_chain [CompleteSpace α] {F₁ : Flag α} (fin : F₁.IsFinite) (mem : F₁.In M.V.Fin) {δ t : ℝ} (pos : 0 < δ) (large : 4 ≤ t) :
    ∃ (c : Chain M.V.Fin) (F : Flag α) (d : ℝ), M.V.FiniteMeanSquareSlope c ∧ Set.range F ⊆ Set.range c ∧
      d ≤ 8 * t * E + 4 / t * ‖F₁‖ ^ 2 - 4 * r ^ 2 * ∑ σ, ∑ i, flagDeg (M.V.along (entry σ (Pi.single i 1) (Pi.single i 1))) F₁ ∧
      d2 F F₁ ^ 2 ≤ 2 * d + 2 * δ ^ 2 * rk (⊤ : α) ∧ (∀ σ, M.V.heat c ((dirs e I).mix (basis e I σ r)) ≤ d + 2 * E) ∧
      ∀ φ : Flag.Map α α, φ.IsEmb → Function.Surjective φ → (∀ a, M.V.Fin (φ a) ↔ M.V.Fin a) → (∀ a, M.V.Fin a → M.V.deg (φ a) = M.V.deg a) →
        d2 (F.map φ) F ^ 2 ≤ 17 / 16 * d2 (F₁.map φ) F₁ ^ 2 + 68 * δ ^ 2 * rk (⊤ : α) := by
  have P := positive_basis (e := e) (I := I) h.ne
  have can := M.cools.bounded.canCool P
  obtain ⟨a, b, L⟩ := exists_levels fin
  obtain ⟨G, g, a', b', L'⟩ := can.exists_meanPreservingPlacing L
  obtain ⟨c, F, s₁, s₂, near⟩ := exists_step_chain L' g.mem pos
  have heat := g.secondMoment_le_dist_sq can L c s₁
  have f := M.cools.finiteHeat P (ne_top_of_le_ne_top ENNReal.ofReal_ne_top heat)
  replace heat : M.V.heat c _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) heat
  refine ⟨c, F, d2 G F₁ ^ 2, f, s₂, ?_, ?_, ?_, fun φ emb onto k₁ k₂ => ?_⟩
  · have k₁ := g.maximises can L mem (hasDeg_of_finite fin (by simp))
    have k₂ := h.flagDeg_le g.mem (t := t) (by linarith)
    have k₃ : ‖G‖ ^ 2 ≤ 2 * ‖F₁‖ ^ 2 + 2 * d2 G F₁ ^ 2 := by
      nlinarith [sq_le_sq' (abs_le.1 (abs_norm_sub_le G F₁)).1 (abs_le.1 (abs_norm_sub_le G F₁)).2, sq_nonneg (‖G‖ - 2 * ‖F₁‖)]
    rw [DegreeData.flagDeg_mix fun _ => hasDeg_of_finite fin (by simp)] at k₁
    generalize flagDeg _ G = x at k₁ k₂
    simp [basis, cast_single] at k₁
    rw [sum_side]
    have p : 0 < t := by linarith
    refine le_of_mul_le_mul_left ?_ p
    rw [mul_sub, mul_add t, ← mul_assoc t (4 / t), mul_div_cancel₀ _ p.ne']
    nlinarith [mul_le_mul_of_nonneg_left k₁ p.le, mul_le_mul_of_nonneg_right large (sq_nonneg (d2 G F₁))]
  · grw [d2_triangle F G F₁]
    exacts [by nlinarith [sq_nonneg (d2 F G - d2 G F₁)], d2_nonneg ..]
  · rintro ⟨⟩
    · linarith [M.cools.finiteSecondMoment_add_rise_le f (P := basis e I .A r) (P' := basis e I .M r), h.le_rise c (σ := .M) (τ := .A) (by decide)]
    · rw [add_comm] at heat
      linarith [M.cools.finiteSecondMoment_add_rise_le f (P := basis e I .M r) (P' := basis e I .A r), h.le_rise c (σ := .A) (τ := .M) (by decide)]
  · have k := (g.map (d' := M.V.along ((dirs e I).mix (basis e I .A r + basis e I .M r))) emb onto k₁ fun a m => by
      simp only [DegreeData.along_apply, k₂ a m]).d2_le can (l := a) (h := b) ⟨L.le, by simp [L.top], by simp [L.bot]⟩ g L
    have : d2 (F.map φ) F ≤ d2 (F₁.map φ) F₁ + 2 * d2 F G := by
      linarith [d2_triangle (F.map φ) (G.map φ) F, d2_triangle (G.map φ) G F, emb.d2 F G, d2_comm F G]
    grw [this]
    exacts [by nlinarith [sq_nonneg (d2 (F₁.map φ) F₁ - 32 * d2 F G)], d2_nonneg ..]

end Mild
end GaussianFoundations.Points.Construction.GaussianMixingBounds
