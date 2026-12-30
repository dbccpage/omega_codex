import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ArchimedeanWeights.LaplaceEigenvalueBounds
import Gln.Results.AllFields.ArchimedeanWeights.LoweringOperator

set_option autoImplicit false

open NumberField Matrix Complex NumberField.InfinitePlace.Completion
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie infinitePlaceEmbedding InfAt SmoothAt blockScalarDiagonal emb)
open AutomorphicRepresentation (Rep UnitaryMatrices rt InfiniteAdeleSpace jArch)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open Eigen (casimirValue)
open AutomorphicRepComparison.Z.P (iR realPlaceInclusion_apply₂)

namespace Place
variable {F : Type} [Field F] [NumberField F] {π : Rep F 2} {ψ : G F 2 → ℂ}

theorem exp_scalar (t : ℝ) : (AutomorphicRepresentationsGL.matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t).val = !![Real.exp t, 0; 0, Real.exp t] := by
  rw [one_fin_two, AutomorphicRepresentationsGL.CM.exp_D, mul_one]

theorem principalSeries_centre {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {f} (h : f ∈ ArchimedeanLanglandsParameter.principalSeries fun a => ArchimedeanLanglandsParameter.realQuasiCharacter (e a) (u a)) : lie (.id _) 1 f = (u 0 + u 1) • f :=
  lie_of_exp _ fun t => funext fun g => by
    have k : g * AutomorphicRepresentationsGL.matrixExpGL 1 t = AutomorphicRepresentationsGL.matrixExpGL 1 t * g := Units.ext (by
      rw [Units.val_mul, Units.val_mul, exp_scalar]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two, mul_comm])
    have d (e u x) : ArchimedeanLanglandsParameter.realQuasiCharacter e u (Real.exp x) = exp (x * u) := AutomorphicRepresentationsGL.CM.realChar_exp e u x
    have c (x : ℝ) (w : ℂ) : ((‖Real.exp x‖ : ℝ) : ℂ) ^ w = exp (x * w) := by simpa [ArchimedeanLanglandsParameter.realQuasiCharacter] using d 0 w x
    show f (g * AutomorphicRepresentationsGL.matrixExpGL 1 t) = exp (t * (u 0 + u 1)) * f g
    rw [k, h.2.2 _ _ (by intro i j; rw [exp_scalar]; fin_cases i <;> fin_cases j <;> simp), exp_scalar]
    simp only [Fin.prod_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, d, c, ← exp_add]
    congr 2
    simp
    ring

theorem lie_centre (h : ∀ z : (InfiniteAdeleSpace F)ˣ, (∀ w, 0 < z.val.1 w) → rt (jArch (blockScalarDiagonal 2 z)) ψ = ψ) (w : RealPlace F) : lie (realPlaceEmbedding₂ w) 1 ψ = 0 := by
  refine (lie_of_exp _ fun t => ?_).trans (zero_smul ..)
  have k (s s' : ℝ) (e : s + s' = 0) : (1 + iR w (Real.exp s - 1)) * (1 + iR w (Real.exp s' - 1)) = 1 := by
    have : Real.exp s' - 1 + (Real.exp s - 1 + (Real.exp s - 1) * (Real.exp s' - 1)) = 0 := by
      have := Real.exp_add s s'
      rw [e, Real.exp_zero] at this
      linarith
    rw [add_mul, one_mul, mul_add, mul_one, ← map_mul, ← map_add, add_assoc, ← map_add, this, map_zero, add_zero]
  have e : emb (iR w) (AutomorphicRepresentationsGL.matrixExpGL 1 t) = (blockScalarDiagonal 2 ⟨_, _, k t (-t) (add_neg_cancel t), k (-t) t (neg_add_cancel t)⟩ : GL (Fin 2) (InfiniteAdeleSpace F)) := Units.ext (by
    show (1 + ((AutomorphicRepresentationsGL.matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t).val - 1).map (iR w) : Matrix (Fin 2) (Fin 2) (InfiniteAdeleSpace F)) =
      diagonal fun a => if a.val < 2 then 1 + iR w (Real.exp t - 1) else 1
    rw [exp_scalar]
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp)
  rw [FlathDecomposition.Groups.jRe_eq, e, h, mul_zero, exp_zero, one_smul]
  intro w'
  show 0 < (1 + iR w (Real.exp t - 1)).1 w'
  by_cases c : w' = w
  · subst c
    simp [realPlaceInclusion_apply₂, Real.exp_pos]
  · simp [realPlaceInclusion_apply₂, c]

theorem stableRe {n : ℕ} {π : Rep F n} {ψ : G F n → ℂ} (B : Basic F n) (m : ψ ∈ π.V) (w : RealPlace F) :
    SmoothAt (realPlaceEmbedding₂ w) ψ ∧ (∀ X, lie (realPlaceEmbedding₂ w) X ψ ∈ π.V) ∧ ∀ κ ∈ UnitaryMatrices n ℝ, rt (realPlaceEmbedding₂ w κ) ψ ∈ π.V := by
  have s := π.irr.2.1 ψ m
  have p := (B.place w.1).1 (ringEquivRealOfIsReal w.2)
  refine ⟨(smoothAt B m w.1).1 _, (s.1 w.1).1 _, fun κ k => ?_⟩
  rw [p.1 κ]
  exact s.2.1 _ (p.2.1 κ k)

theorem value_pair (p q : ℂ) : casimirValue 2 {p, q} = p ^ 2 + q ^ 2 - 1 / 2 := by
  simp [casimirValue]
  norm_num

omit [NumberField F] in
theorem quarterRe (w : RealPlace F) : quarter w.1 = 1 / 4 := by simp [quarter]
omit [NumberField F] in
theorem quarterCo (w : ComplexPlace F) : quarter w.1 = 1 := by
  simp [quarter]
  norm_num

theorem zeroRe (B : Basic F 2) (u : AuxiliaryRepCondition π) (m : ψ ∈ π.V) (ne : ψ ≠ 0) (w : RealPlace F) (z : lie (realPlaceEmbedding₂ w) 1 ψ = 0) (e : laplacian (realPlaceEmbedding₂ w) ψ = (1 / 4 : ℂ) • ψ) :
    RamanujanSelberg.HasInfinitesimalCharacter w.1.embedding ψ {0, 0} := by
  obtain ⟨a, r⟩ := (pure u w.1.embedding).1
  obtain ⟨b, l, s, ε, -, -, wt, -, mo⟩ := atRe u w a r
  obtain ⟨T, hT, t⟩ := mo.back ψ m ne
  have i : RamanujanSelberg.HasInfinitesimalCharacter w.1.embedding ψ {s 0 + l 0 / 2, s 1 + l 1 / 2} := inf_of B u r wt m
  have p := (principalSeries_centre (hT ψ m).1.1).symm.trans ((hT ψ m).2.2 1).symm
  rw [z, map_zero, smul_eq_zero] at p
  have p := p.resolve_right t
  have q := smul_left_injective ℂ ne ((laplacian_real ((infRe w).1 i)).symm.trans e)
  rw [value_pair] at q
  generalize s 0 + l 0 / 2 = x, s 1 + l 1 / 2 = y at i p q
  obtain rfl : x = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination (-1 : ℂ) * q + (x - y) / 2 * p)
  obtain rfl : y = 0 := (zero_add y).symm.trans p
  exact i

theorem zeroCo (B : Basic F 2) (u : AuxiliaryRepCondition π) (m : ψ ∈ π.V) (cu : RamanujanSelberg.IsCuspForm ψ) (w : ComplexPlace F) (f : FixedCo ψ w) (e : laplacian (complexPlaceAdelicEmbedding w) ψ = (1 : ℂ) • ψ) :
    RamanujanSelberg.HasInfinitesimalCharacter w.1.embedding ψ {0, 0} ∧ RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.1.embedding) ψ {0, 0} := by
  obtain ⟨L, i, -⟩ := exponents B u w.1.embedding
  obtain ⟨L', i', -⟩ := exponents B u (ComplexEmbedding.conjugate w.1.embedding)
  have i := i ψ m
  have i' := i' ψ m
  have d := conjugate_data w
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 ((infCo w).1 i).1
  obtain ⟨x', y', rfl⟩ := Multiset.card_eq_two.1 ((inf_complex d.1 _ d.2.1 d.2.2).1 i').1
  have r := (selbergCo two_pos cu w f).1 i
  have r' := (selbergCo two_pos cu w f).2 i'
  have q := smul_left_injective ℂ cu.ne ((laplacianCo w i i').symm.trans e)
  rw [value_pair, value_pair] at q
  have q := congrArg Complex.re (by linear_combination (-1 : ℂ) * q : x * x + y * y + x' * x' + y' * y' = 0)
  have a := r x (by simp)
  have b := r y (by simp)
  have a' := r' x' (by simp)
  have b' := r' y' (by simp)
  simp only [add_re, mul_re, a, b, a', b', zero_re] at q
  have n1 := mul_self_nonneg x.im
  have n2 := mul_self_nonneg y.im
  have n3 := mul_self_nonneg x'.im
  have n4 := mul_self_nonneg y'.im
  obtain rfl : x = 0 := Complex.ext a (mul_self_eq_zero.1 (by linarith))
  obtain rfl : y = 0 := Complex.ext b (mul_self_eq_zero.1 (by linarith))
  obtain rfl : x' = 0 := Complex.ext a' (mul_self_eq_zero.1 (by linarith))
  obtain rfl : y' = 0 := Complex.ext b' (mul_self_eq_zero.1 (by linarith))
  exact ⟨i, i'⟩

end Place
open Place

theorem s_weights (b : St_basic) (s : St_spectral) (o : St_bounds) : St_weights := by
  intro F _ _ π u ψ m ne k μ wt ei
  have B := b F 2 two_pos
  obtain ⟨η, -, me⟩ := (s F 2 two_pos).member π u
  obtain ⟨⟨ν, all⟩, fl, bd⟩ := o F 2 two_pos π u
  refine ⟨⟨fun f => funext fun w => ?_, ?_⟩, fun w => ?_⟩
  · have i (τ) : RamanujanSelberg.HasInfinitesimalCharacter τ ψ {0, 0} := fl.1 f τ ψ m
    rcases w.isReal_or_isComplex with h | h
    · rw [quarterRe ⟨w, h⟩, smul_left_injective ℂ ne ((ei.1 ⟨w, h⟩).symm.trans (laplacian_real ((infRe ⟨w, h⟩).1 (i _)))), value_pair]
      norm_num
    · rw [quarterCo ⟨w, h⟩, smul_left_injective ℂ ne ((ei.2 ⟨w, h⟩).symm.trans (laplacianCo ⟨w, h⟩ (i _) (i _))), value_pair]
      norm_num
  · rintro rfl
    refine flat_of B u m ne fun τ => ?_
    rcases (InfinitePlace.mk τ).isReal_or_isComplex with h | h
    · exact InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 h) ▸ zeroRe B u m ne ⟨_, h⟩ (lie_centre wt.2.2 _) (quarterRe ⟨_, h⟩ ▸ ei.1 ⟨_, h⟩)
    · obtain ⟨p, q⟩ := zeroCo B u m ((me ψ m).2.2 ne).1 ⟨_, h⟩ (wt.2.1 _) (quarterCo ⟨_, h⟩ ▸ ei.2 ⟨_, h⟩)
      rcases InfinitePlace.embedding_mk_eq τ with e | e
      · exact e ▸ p
      · exact ((congrArg ComplexEmbedding.conjugate e).trans (star_star τ)) ▸ q
  · obtain ⟨R, i, U⟩ := (unitarised u w.1).1 (ringEquivRealOfIsReal w.2)
    have e : ν w.1 = μ w.1 := smul_left_injective ℂ ne (((all ψ m).1 w).symm.trans (ei.1 w))
    have hV (φ) (a : φ ∈ π.V) : SmoothAt (realPlaceEmbedding₂ w) φ ∧ (∀ X, lie (realPlaceEmbedding₂ w) X φ ∈ π.V) ∧ (∀ κ ∈ UnitaryMatrices 2 ℝ, rt (realPlaceEmbedding₂ w κ) φ ∈ π.V) ∧ laplacian (realPlaceEmbedding₂ w) φ = μ w.1 • φ :=
      have t := stableRe B a w
      ⟨t.1, t.2.1, t.2.2, e ▸ (all φ a).1 w⟩
    refine ⟨spectrum U hV (fun φ a n r => ?_) m ne (wt.1 w) (lie_centre wt.2.2 w), (low_eq_zero U hV m ne (wt.1 w) (lie_centre wt.2.2 w)).2⟩
    have := ((bd φ a n).2.2.1 w r).2 _ (hV φ a).2.2.2
    exact ⟨this.1, le_of_eq_of_le (by norm_num) this.2⟩

end MainClauses.ArithmeticGeometry.Congruence
