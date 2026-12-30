import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Defs

set_option linter.unusedSectionVars false
noncomputable section
namespace SteinbergRankThree.Separation.Sections
open Maass Maass.Adic Coordinates Filter MvPolynomial Matrix

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {z : Fin 3 → F} {B w r : ℝ}
  {d : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]} {f : Pol F}

theorem site_mul (ζ : Fin 3 → F) (a b) : site ζ (a * b) = site (site ζ b) a := by
  ext j; simp only [site_apply, dot_apply, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

theorem add_site (ζ ζ' : Fin 3 → F) (a) : site (ζ + ζ') a = site ζ a + site ζ' a := by
  ext j; simp [site_apply, dot_apply, Finset.sum_add_distrib]

theorem mul_mem_of_norm_le_one (h : ∀ j k, ‖d j k‖ ≤ 1) {m a} (c : a ∈ matricesWithRowsInSubgroup m) : d * a ∈ matricesWithRowsInSubgroup m := fun j =>
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    rw [mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
    grw [norm_mul, h, one_mul, norm_le_pi_norm]; exact c t

variable (d) in
def subst : Pol F →ₐ[F] Pol F := aeval fun j => ∑ k, C (algebraMap _ F (d j k)) * X k

theorem eval_subst (ζ : Fin 3 → F) : eval ζ (subst d f) = eval (site ζ d) f := by
  induction f using MvPolynomial.induction_on with
  | C => simp [subst]
  | add _ _ a b => simp [a, b]
  | mul_X _ _ a => simp only [map_mul, a]; simp [subst, site_apply, dot_apply, Algebra.smul_def]

theorem norm_coeff_subst (h : ∀ j k, ‖d j k‖ ≤ 1) (p : 0 ≤ r) {n : Fin 3 →₀ ℕ} (l : ∀ e : Fin 3 →₀ ℕ, e.degree = n.degree → ‖f.coeff e‖ ≤ r) :
    ‖(subst d f).coeff n‖ ≤ r := by
  rw [f.as_sum, map_sum, coeff_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun e _ => ?_
  by_cases k : e.degree = n.degree
  · have a := le_gauss 1 (subst d (monomial e (f.coeff e))) n
    have b : gauss 1 (subst d (monomial e (f.coeff e))) ≤ gauss 1 _ := gauss_aeval_le (fun j => gauss_sum_le zero_le_one fun t _ =>
      (gauss_mul_le ..).trans (by simpa using h j t)) _
    exact le_trans (by simpa [gauss_monomial] using a.trans b) (l e k)
  · have : (subst d (monomial e (f.coeff e))).IsHomogeneous (1 * e.degree) :=
      (isHomogeneous_monomial _ rfl).aeval _ fun j => .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X ..
    rwa [this.coeff_eq_zero (by omega), norm_zero]

theorem subst_mem_below (h : ∀ j k, ‖d j k‖ ≤ 1) (b : f ∈ below F r) : subst d f ∈ below F (3 * r) := by
  rw [mem_below] at *
  intro n c j
  contrapose! c
  refine norm_le_zero_iff.1 (norm_coeff_subst h le_rfl fun e k => ?_)
  rw [norm_le_zero_iff]; by_contra x
  have : (n j : ℝ) ≤ e.degree := mod_cast k ▸ Finsupp.le_degree j n
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at this
  push_cast at this
  linarith [b e x 0, b e x 1, b e x 2]

variable (z d w) in
def slide (i : σ) : Matrix (Idx (stdLevel σ) w i) (Idx (stdLevel σ) w i) (Pol F) := .of fun k k' =>
  ∑ t ∈ Fintype.piFinset fun j => Finset.range (k j + 1), (∏ j, newton z (stdLevel σ i) (k j) (t j)) •
    subst d (shifted (fun j => dot z (node (stdLevel σ i) (t j))) (poly z i (Pi.single k' 1)))

theorem eval_slide (i : σ) (ζ k k') :
    eval ζ (slide z w d i k k') = polyInverse z (stdLevel σ) w i (shifted (site ζ d) (poly z i (Pi.single k' 1))) k := by
  simp only [slide, of_apply, map_sum, smul_eval, eval_subst, eval_shifted, polyInverse, LinearMap.pi_apply, coef₃_apply, add_comm]

theorem slide_mulVec (i : σ) (ζ x) : (slide z w d i).map (eval ζ) *ᵥ x = polyInverse z (stdLevel σ) w i (shifted (site ζ d) (poly z i x)) := by
  refine Eq.trans ?_ (LinearMap.toMatrix'_mulVec (polyInverse z (stdLevel σ) w i ∘ₗ (shifted (site ζ d)).toLinearMap ∘ₗ poly z i) x)
  congr 1; ext k k'; simp [eval_slide]

theorem poly_slide (hz : HasBoundedDistortion z B) (i : σ) (ζ x) : poly z i ((slide z w d i).map (eval ζ) *ᵥ x) = shifted (site ζ d) (poly z i x) := by
  rw [slide_mulVec, hz.poly_polyInverse (shifted_mem_below (poly_mem_below _) _)]

theorem slide_mul_neg (hz : HasBoundedDistortion z B) (i : σ) : slide z w d i * slide z w (-d) i = 1 := by
  have (ζ : Fin 3 → F) : (slide z w d i * slide z w (-d) i).map (eval ζ) = Matrix.map 1 (eval ζ) := by
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    refine Matrix.ext_iff_mulVec.2 fun x => ?_
    rw [← mulVec_mulVec, slide_mulVec, poly_slide hz, shifted_shifted]
    simp [hz.polyInverse_poly]
  exact Matrix.ext fun k k' => MvPolynomial.funext fun ζ => congrFun₂ (this ζ) k k'

theorem isPolyMatrix_slide (hz : HasBoundedDistortion z B) (h : ∀ j k, ‖d j k‖ ≤ 1) (w) : IsPolyMatrix z (3 * w) (slide (σ := σ) z w d) where
  degree := .of_forall fun i u v => sum_mem fun _ _ => Submodule.smul_mem _ _ <|
    mul_assoc 3 w _ ▸ subst_mem_below h (shifted_mem_below (poly_mem_below _) _)
  values := by
    have P := (isLevel_stdLevel σ).poly
    use 1 + 1
    filter_upwards [eventually_norm_polyInverse_le F P B w one_pos, eventually_size_poly_le F (w := w) (B := B) (δ := 1) P le_rfl (by simp)]
      with i a b u v c m
    grw [eval_slide, norm_le_pi_norm, a z hz, ← site_mul, size_shifted_site (mul_mem_of_norm_le_one h m), add_mul, Real.exp_add]
    gcongr
    exact (b z hz _).trans (by simp [Pi.norm_single])

theorem vanishes_slide (hz : HasBoundedDistortion z B) {d : D} (h : ∀ j k, ‖matL d j k‖ ≤ 1) {A A' : Addr → ℝ} {x : ∀ i, Idx (stdLevel σ) w i → F}
    (v : Vanishes z (stdLevel σ) 0 A fun i => poly z i (x i)) {a : σ → D} {n : σ → Fin 3 →₀ ℕ} (c : ∀ i, matL (a i) ∈ matricesWithRowsInSubgroup (stdLevel σ i))
    (l : ∀ᶠ i in σ.𝒰, ∀ u, 0 < A' u → A' u * σ.N i + (n i).degree ≤ A (u + addr (d * a i)) * σ.N i) :
    Vanishes z (stdLevel σ) 0 A' fun i => poly z i ((slide z w (matL d) i).map (fun f => (shifted (site z (matL (a i))) f).coeff (n i)) *ᵥ x i) := by
  rw [vanishes_iff] at *
  intro C
  filter_upwards [v C, l] with i v l b m e k
  let φ := lcoeff F e ∘ₗ (shifted (site z (matL b))).toLinearMap ∘ₗ poly (m := stdLevel σ) (w := w) z i
  obtain ⟨P, p⟩ : ∃ P : Pol F, ∀ L : Pol F →ₗ[F] F, L P = φ ((slide z w (matL d) i).map L *ᵥ x i) :=
    ⟨∑ k, ∑ k', (x i k' * φ fun j => if k = j then 1 else 0) • slide z w (matL d) i k k', fun L => by
      rw [φ.pi_apply_eq_sum_univ (_ *ᵥ _)]
      simp only [map_sum, map_smul, mulVec, dotProduct, map_apply, smul_eq_mul, Finset.sum_mul]
      congr! 2; ring⟩
  have q : shifted (site z (matL (a i))) P = subst (matL d) (hasse e (shifted (site z (matL (b + d * a i))) (poly z i (x i)))) :=
    MvPolynomial.funext fun ζ => by
      have : eval (ζ + site z (matL (a i))) P = (shifted (site z (matL b)) (poly z i (Matrix.map _ (eval (ζ + site z (matL (a i)))) *ᵥ x i))).coeff e :=
        p (aeval _).toLinearMap
      rw [eval_shifted, this, poly_slide hz, eval_subst, eval_hasse]
      simp only [shifted_shifted, map_add, map_mul, site_mul, add_site]
      abel_nf
  have r := p (lcoeff F (n i) ∘ₗ (shifted (site z (matL (a i)))).toLinearMap)
  rw [add_zero]
  refine (congrArg norm r).ge.trans ?_
  change ‖(shifted _ P).coeff _‖ ≤ _
  rw [q]
  refine norm_coeff_subst h (Real.exp_nonneg _) fun e' k' => ?_
  grw [coeff_hasse, norm_mul, IsUltrametricDist.norm_natCast_le_one, one_mul]
  simp only [add_zero] at v
  refine v _ (by simpa using add_mem m (mul_mem_of_norm_le_one h (c i))) _ ?_
  have := l (addr b) (pos_of_mul_pos_left (k.trans_le' (by positivity)) (by positivity))
  rw [map_add, map_add, k']; push_cast; linarith

end SteinbergRankThree.Separation.Sections
