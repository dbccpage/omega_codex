import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.RootOperators
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.IwasawaCoordinates
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Casimir

noncomputable section
namespace AutomorphicGLn.Family.Ground
open AutomorphicGLn.Statement.Adelic
open Complex (I)
open Matrix (single unitaryGroup)
open scoped ContDiff

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {c : ℝ} {f : G k n → ℂ} {g : G k n} {b κ u : Mat n} {x : Fin n → ℝ}
  {a : (Fin n → ℝ) → ℂ} {p : Pol n} {i j : Fin n}

def mat (g : G k n) : Mat n := (infPart g).1

theorem mat_mul (g h : G k n) : mat (g * h) = mat g * mat h := by simp [mat]

@[simp] theorem mat_atInfinity (a : GL (Fin n) ℂ) : mat (atInfinity a : G k n) = a.1 := by simp [mat]

theorem det_mat (g : G k n) : (mat g).det ≠ 0 := (Matrix.isUnits_det_units _).ne_zero

theorem iwasawa_mat (g : G k n) : IsIwasawaDecomposition (mat g) (height (mat g)) (borel₂ (mat g)) (kap (mat g)) := isIwasawaDecomposition_of_det_ne_zero (det_mat g)

theorem mat_flow (X : Mat n) (t : ℝ) : mat (flow X t : G k n) = NormedSpace.exp (t • X) := by simp [flow]

theorem SmoothOnGL.isSmooth {Φ : Mat n → ℂ} (h : SmoothOnGL Φ) : IsSmooth fun g : G k n => Φ (mat g) := isSmooth_of_contDiffOn h

def archWhittaker (c : ℝ) (a : (Fin n → ℝ) → ℂ) (p : Pol n) (g : G k n) : ℂ :=
  additiveChar c (phase (borel₂ (mat g))) * a (height (mat g)) * ev (kap (mat g)) p

theorem IsIwasawaDecomposition.archWhittaker_eq_of_iwasawa (h : IsIwasawaDecomposition (mat g) x b κ) : archWhittaker c a p g = additiveChar c (phase b) * a x * ev κ p := by
  rw [Ground.archWhittaker, h.borelPart_eq, h.kap_eq, h.height_eq]

theorem smoothOnGL_eval_compactPart (p : Pol n) : SmoothOnGL fun g => ev (kap g) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.algHom_C]; exact contDiffOn_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p x hp => simp only [map_mul, ev_X]; exact hp.mul (smoothOnGL_compactPart _ _)

theorem onGL_factor (c : ℝ) (ha : ContDiff ℝ ∞ a) : SmoothOnGL fun g => additiveChar c (phase (borel₂ g)) * a (height g) :=
  (onGL_wave_phase_borelPart c).mul (ha.comp_contDiffOn smoothOnGL_height)

theorem isSmooth_whittaker (ha : ContDiff ℝ ∞ a) : IsSmooth (archWhittaker c a p : G k n → ℂ) :=
  SmoothOnGL.isSmooth (Φ := fun g => additiveChar c (phase (borel₂ g)) * a (height g) * ev (kap g) p) ((onGL_factor c ha).mul (smoothOnGL_eval_compactPart p))

def IsArchWhittakerEquivariant (c : ℝ) (f : G k n → ℂ) : Prop :=
  ∀ (g g') (u : Mat n), u.BlockTriangular id → (∀ i, u i i = 1) → mat g' = u * mat g → f g' = additiveChar c (phase u) * f g

theorem IsIwasawaDecomposition.phase_left {g} (h : IsIwasawaDecomposition g x b κ) (tri : u.BlockTriangular id) (one : ∀ i, u i i = 1) :
    phase (u * b) = phase u + phase b := by
  rw [phase_mul tri h.tri h.ne]; simp [one, phase]

theorem equi_whittaker : IsArchWhittakerEquivariant c (archWhittaker c a p : G k n → ℂ) := fun g g' u tri one e => by
  have h := iwasawa_mat g
  have h' : IsIwasawaDecomposition (mat g') (height (mat g)) (u * borel₂ (mat g)) (kap (mat g)) :=
    ⟨by rw [e, Matrix.mul_assoc, ← h.eq], tri.mul h.tri, fun i => by rw [diag_mul tri h.tri, one, one_mul, h.diag], h.uni⟩
  rw [h.archWhittaker_eq_of_iwasawa, h'.archWhittaker_eq_of_iwasawa, h.phase_left tri one, additiveChar_add₂]; ring

theorem IsArchWhittakerEquivariant.derivs (h : IsArchWhittakerEquivariant c f) (L) : IsArchWhittakerEquivariant c (derivs L f) := by
  induction L with
  | nil => exact h
  | cons X L ih =>
    intro g g' u tri one e
    have (t : ℝ) := ih (g * flow X t) (g' * flow X t) u tri one (by rw [mat_mul, mat_mul, e, Matrix.mul_assoc])
    simp only [Statement.Adelic.derivs, this, deriv_const_mul_field]

theorem IsArchWhittakerEquivariant.right (h : IsArchWhittakerEquivariant c f) (a) : IsArchWhittakerEquivariant c (right a f) := fun g g' u tri one e =>
  h _ _ u tri one (by rw [mat_mul, mat_mul, e, Matrix.mul_assoc])

def simpleRootCoefficient (c : ℝ) (i j : Fin n) (x : Fin n → ℝ) : ℂ := (if i.1 + 1 = j.1 then (c : ℂ) else 0) * Real.exp (x i - x j)

theorem IsArchWhittakerEquivariant.root (h : IsArchWhittakerEquivariant c f) (hg : IsIwasawaDecomposition (mat g) x b 1) (lt : i < j) (z : ℂ) :
    Statement.Adelic.derivs [single i j z] f g = I * z.im * simpleRootCoefficient c i j x * f g := by
  have e : mat g = b := by simpa using hg.eq
  have _ := Matrix.invertibleOfIsUnitDet b (e ▸ det_mat g).isUnit
  have key (t : ℝ) : f (g * flow (single i j z) t) = Complex.exp (t * (I * z.im * simpleRootCoefficient c i j x)) * f g := by
    set v : Mat n := 1 + single i j (t * z) with hv
    have tv : v.BlockTriangular id := Matrix.blockTriangular_one.add (Matrix.blockTriangular_single (b := id) lt.le _)
    have dv (l) : v l l = 1 := by simp [hv, Matrix.single_apply]; omega
    have mv : mat (flow (single i j z) t : G k n) = v := by
      ext i' j'
      rw [mat, infPart_apply, flow_apply_of_sq (Matrix.single_mul_single_of_ne _ _ _ _ lt.ne' _)]
      simp [hv, Matrix.one_apply, Matrix.single_apply, apply_ite Prod.fst]
    have tri := (hg.tri.mul tv).mul (Matrix.blockTriangular_inv_of_blockTriangular hg.tri)
    have ub : b * v * b⁻¹ * b = b * v := by simp
    have one (l) : (b * v * b⁻¹) l l = 1 :=
      mul_right_cancel₀ (hg.ne l) (by rw [← diag_mul tri hg.tri, ub, diag_mul hg.tri tv, dv, mul_comm])
    have ph := hg.phase_left tri one
    rw [ub, phase_mul hg.tri tv (by simp [dv]), add_comm, add_left_inj] at ph
    rw [h g _ _ tri one (by rw [mat_mul, mv, e, ub]), ← ph]
    have off (i' j' : Fin n) (hh : i'.1 + 1 = j'.1) : v i' j' = single i j (t * z) i' j' := by
      simp [hv, show i' ≠ j' by omega]
    simp +contextual only [Finset.sum_filter, off, dv]
    rw [Finset.sum_eq_single i (fun l _ ne => by simp [ne.symm]) (by simp),
      Finset.sum_eq_single j (fun l _ ne => by simp [ne.symm]) (by simp), additiveChar, simpleRootCoefficient, hg.diag, hg.diag,
      ← Complex.ofReal_div, ← Real.exp_sub]
    generalize Real.exp (x i - x j) = y
    congr 2
    split_ifs <;> simp; ring
  simp only [Statement.Adelic.derivs, key]
  exact (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const _).cexp.mul_const _).deriv.trans (by simp)

theorem derivs_of_flow (sm : IsSmooth f) {X : Mat n} {u u' u'' : ℝ → ℂ} (h : ∀ s, f (g * flow X s) = u s)
    (d : ∀ s, HasDerivAt u (u' s) s) (d' : HasDerivAt u' (u'' 0) 0) : derivs [X] f g = u' 0 ∧ derivs [X, X] f g = u'' 0 := by
  have h' (s) : derivs [X] f (g * flow X s) = u' s := (sm.hasDerivAt X g s).unique (by simpa only [h] using d s)
  refine ⟨by simpa using h' 0, ?_⟩
  rw [derivs]; simp only [h']; exact d'.deriv

def pd (i : Fin n) (a : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ := fderiv ℝ a x (Pi.single i 1)

theorem contDiff_partialDeriv₃ (ha : ContDiff ℝ ∞ a) (i) : ContDiff ℝ ∞ (pd i a) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def casimirFirstCoefficient (c : ℝ) (a : (Fin n → ℝ) → ℂ) (i j : Fin n) (x : Fin n → ℝ) : ℂ :=
  (if i = j then 1 else 0) * pd i (pd i a) x - (simpleRootCoefficient c i j x + simpleRootCoefficient c j i x) ^ 2 * a x +
    (if j < i then 2 else 0) * (pd i a x - pd j a x)

def casimirSecondCoefficient (c : ℝ) (a : (Fin n → ℝ) → ℂ) (i j : Fin n) (x : Fin n → ℝ) : ℂ := (simpleRootCoefficient c i j x + simpleRootCoefficient c j i x) * a x

theorem contDiff_simpleRootCoefficient : ContDiff ℝ ∞ (simpleRootCoefficient c i j) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (f := fun x : Fin n → ℝ => Real.exp (x i - x j)) (by fun_prop))

theorem contDiff_casimirFirstCoefficient (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (casimirFirstCoefficient c a i j) :=
  ((contDiff_const.mul (contDiff_partialDeriv₃ (contDiff_partialDeriv₃ ha i) i)).sub (((contDiff_simpleRootCoefficient.add contDiff_simpleRootCoefficient).pow 2).mul ha)).add
    (contDiff_const.mul ((contDiff_partialDeriv₃ ha i).sub (contDiff_partialDeriv₃ ha j)))

theorem contDiff_casimirSecondCoefficient (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (casimirSecondCoefficient c a i j) := (contDiff_simpleRootCoefficient.add contDiff_simpleRootCoefficient).mul ha

theorem casimir_term (ha : ContDiff ℝ ∞ a) (sm : IsSmooth f) (eq : IsArchWhittakerEquivariant c f)
    (hf : ∀ {g x b κ'}, IsIwasawaDecomposition (mat g) x b κ' → f g = additiveChar c (phase b) * a x * ev (κ' * κ) p) (hg : IsIwasawaDecomposition (mat g) x b 1) (i j) :
    derivs [single i j 1, single j i 1] f g - derivs [single i j I, single j i I] f g = additiveChar c (phase b) *
      (casimirFirstCoefficient c a i j x * ev κ p + casimirSecondCoefficient c a i j x * (ev κ (lie (single i j 1) p) + ev κ (lie (single j i 1) p)) +
        if i = j then a x * ev κ (lie (single i i 1) (lie (single i i 1) p)) else 0) := by
  have e : mat g = b := by simpa using hg.eq
  have hI (i j : Fin n) : lie (single i j I) = I • lie (single i j 1) := by rw [← map_smul]; simp
  have skew {Y : Mat n} (h : star Y = -Y) : derivs [Y] f g = additiveChar c (phase b) * a x * ev κ (lie Y p) ∧
      derivs [Y, Y] f g = additiveChar c (phase b) * a x * ev κ (lie Y (lie Y p)) := by
    have d (p t) := (hasDerivAt_ev (hasDerivAt_exp_smul_mul_apply Y κ t) p).const_mul (additiveChar c (phase b) * a x)
    simpa using derivs_of_flow (g := g) (X := Y) (u'' := fun _ => _) sm
      (fun s => hf ⟨by rw [mat_mul, mat_flow, e], hg.tri, hg.diag, exp_smul_mem_unitaryGroup h s⟩) (d p) (d _ 0)
  have dg (i) : derivs [single i i 1] f g = additiveChar c (phase b) * pd i a x * ev κ p ∧
      derivs [single i i 1, single i i 1] f g = additiveChar c (phase b) * pd i (pd i a) x * ev κ p := by
    have d {a} (ha : ContDiff ℝ ∞ a) (t : ℝ) : HasDerivAt (fun s : ℝ => additiveChar c (phase b) * a (x + s • Pi.single i 1) * ev κ p)
        (additiveChar c (phase b) * pd i a (x + t • Pi.single i 1) * ev κ p) t := by
      refine (HasDerivAt.const_mul _ ((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ?_)).mul_const _
      simpa using (hasDerivAt_id t).smul_const (Pi.single i 1 : Fin n → ℝ)
    simpa using derivs_of_flow (g := g) (X := single i i 1) (u'' := fun _ => _) sm (fun s => by
      rw [hf (x := x + s • Pi.single i 1) (κ' := 1)
        (b := b * .diagonal fun l => Complex.exp (s * (Pi.single i 1 : Fin n → ℂ) l))
        ⟨?_, hg.tri.mul (Matrix.blockTriangular_diagonal _), fun l => ?_, one_mem _⟩,
        phase_mul hg.tri (Matrix.blockTriangular_diagonal _) (by simp), Finset.sum_eq_zero, add_zero, one_mul]
      · exact fun l _ => Finset.sum_eq_zero fun l' h => by
          have := (Finset.mem_filter.1 h).2
          simp [show l ≠ l' by omega]
      · rw [mat_mul, mat_flow, e, ← Matrix.diagonal_single, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
        simp [Complex.exp_eq_exp_ℂ]
      · by_cases h : l = i <;> simp [h, hg.diag, Complex.exp_add]) (d ha) (d (contDiff_partialDeriv₃ ha i) 0)
  have up {i j : Fin n} (lt : i < j) : derivs [single i j 1, single j i 1] f g - derivs [single i j I, single j i I] f g =
      additiveChar c (phase b) * a x * (simpleRootCoefficient c i j x * (ev κ (lie (single i j 1) p) + ev κ (lie (single j i 1) p)) -
        simpleRootCoefficient c i j x ^ 2 * ev κ p) := by
    have h := (skew (Y := single i j I + single j i I) (by
      ext; simp [Matrix.single_apply, apply_ite (starRingEnd ℂ), neg_ite, and_comm])).1
    rw [derivs_add_cons sm, Pi.add_apply, eq.root hg lt, hf hg, ← eq_sub_iff_add_eq'] at h
    rw [derivs_cons, derivs_cons (single i j I), (eq.derivs _).root hg lt, (eq.derivs _).root hg lt, h]
    simp [hI]; ring_nf; simp; ring
  have zero {i j : Fin n} (le : j ≤ i) : simpleRootCoefficient c i j x = 0 := by simp [simpleRootCoefficient, show i.1 + 1 ≠ j.1 by omega]
  rcases lt_trichotomy i j with lt | rfl | lt
  · rw [up lt]; simp [casimirFirstCoefficient, casimirSecondCoefficient, zero lt.le, lt.ne, lt.not_gt]; ring
  · rw [(dg i).2, (skew (Y := single i i I) (by
      ext; simp [Matrix.single_apply, apply_ite (starRingEnd ℂ), neg_ite, and_comm])).2]
    simp [casimirFirstCoefficient, casimirSecondCoefficient, zero le_rfl, hI]; ring_nf; simp
  · have h1 := congrFun (derivs_comm sm (single i j 1) (single j i 1)) g
    have h2 := congrFun (derivs_comm sm (single j i I) (single i j I)) g
    have h3 := congrFun (derivs_add_cons sm (single i i 1 - single j j 1) (single j j 1) []) g
    simp only [Matrix.single_mul_single_same, mul_one, Complex.I_mul_I, ← Matrix.single_neg, neg_sub_neg, Pi.sub_apply,
      sub_add_cancel, Pi.add_apply, (dg _).1] at h1 h2 h3
    simp only [casimirFirstCoefficient, casimirSecondCoefficient, zero lt.le, lt.ne', lt, ite_true, ite_false]
    linear_combination h1 + h2 - 2 * h3 + up lt

theorem casimir_archWhittaker (ha : ContDiff ℝ ∞ a) (g : G k n) : casimir (archWhittaker c a p) g =
    ∑ i, ∑ j, (archWhittaker c (casimirFirstCoefficient c a i j) p g + archWhittaker c (casimirSecondCoefficient c a i j) (lie (single i j 1) p) g +
      archWhittaker c (casimirSecondCoefficient c a i j) (lie (single j i 1) p) g) + ∑ i, archWhittaker c a (lie (single i i 1) (lie (single i i 1) p)) g +
    (∑ i : Fin n, (n - 1 - 2 * i.1 : ℂ) ^ 2) * archWhittaker c a p g := by
  obtain ⟨x, b, κ, h⟩ := exists_isIwasawaDecomposition (det_mat g)
  let o : G k n := atInfinity ⟨κ, star κ, h.uni.2, h.uni.1⟩
  have ho : mat o = κ := mat_atInfinity _
  have h' : IsIwasawaDecomposition (mat (g * o⁻¹)) x b 1 :=
    ⟨by rw [mat_mul, ← map_inv, mat_atInfinity, Matrix.mul_one]; exact h.b_eq.symm, h.tri, h.diag, one_mem _⟩
  have key := casimir_term (κ := κ) (p := p) ha ((isSmooth_whittaker (c := c) (p := p) ha).right o) (equi_whittaker.right o)
    (fun hg => IsIwasawaDecomposition.archWhittaker_eq_of_iwasawa ⟨by rw [mat_mul, ho, hg.eq, Matrix.mul_assoc], hg.tri, hg.diag, mul_mem hg.uni h.uni⟩) h'
  have e := congrFun (casimir_right (isSmooth_whittaker (c := c) (p := p) ha) o) (g * o⁻¹)
  rw [right, inv_mul_cancel_right] at e
  rw [← e, casimir]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, key, Pi.smul_apply, smul_eq_mul]
  rw [right, inv_mul_cancel_right, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [h.archWhittaker_eq_of_iwasawa, mul_add, Finset.sum_add_distrib, mul_assoc, add_assoc]

end AutomorphicGLn.Family.Ground
