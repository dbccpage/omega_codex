import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.EulerPolynomialDivision

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric Quadratic RamanujanBound.Lat
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_lt_iff Valued.toNormedField.norm_le_one_iff
variable {n d : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {v : Place E} {w : Place L} {ψ : AddChar (Loc v) ℂ} {c : Loc v}
  {h : Hecke n} {X : Mat n (Loc v)} (u : Unramified ψ c) (I : Inert c w)

def normOf : (Loc w)ˣ →* (Loc v)ˣ := Units.map (QuadraticAlgebra.norm.comp I.equiv.toMonoidHom)

theorem coe_normOf (x) : (normOf I x).1 = (I.equiv x).norm := rfl

include u in
theorem val_normOf (x) : val (normOf I x) = 2 * val x := by
  have onto {z : Quad c} (ne : z ≠ 0) : ∃ x, (normOf I x).1 = z.norm := ⟨.mk0 (I.equiv.symm z) (by simpa), by simp [coe_normOf]⟩
  have no (r) : r * r ≠ c + r := fun e => (onto (z := ⟨-r, 1⟩) (by simp [QuadraticAlgebra.ext_iff])).elim fun x k =>
    Units.ne_zero _ (k.trans (by simp [QuadraticAlgebra.norm_def, e]))
  have norm (x) : ‖(normOf I x).1‖ = max ‖(I.equiv x).re‖ ‖(I.equiv x).im‖ ^ 2 :=
    .trans (congrArg _ (by simp [coe_normOf, QuadraticAlgebra.norm_def, form]; ring)) (norm_form u.2 u.3 no ![(I.equiv x).re, (I.equiv x).im])
  have le (x) : 0 ≤ val (normOf I x) ↔ 0 ≤ val x := by
    rw [← norm_le_one_iff, ← norm_le_one_iff, I.integral, ← norm_first_le, norm_quad_le, norm, sq_le_one_iff₀ (by positivity), max_le_iff]
  obtain ⟨π, one⟩ := exists_val w 1
  have linear (x) : val (normOf I x) = val x * val (normOf I π) := by
    have := And.intro (le (x * (π ^ val x)⁻¹)) (le (x⁻¹ * π ^ val x))
    simp [one] at this; omega
  obtain ⟨y, e⟩ : ∃ y : Loc v, ‖(normOf I π).1‖ = ‖y‖ ^ 2 := by rw [norm, max_def]; split <;> exact ⟨_, rfl⟩
  lift y to (Loc v)ˣ using Ne.isUnit (by rintro rfl; simp at e)
  replace e : val (normOf I π) = val (y * y) := by rw [val_eq_iff, ← norm_val, e]; simp [sq]
  obtain ⟨p, a⟩ := exists_val v 1
  obtain ⟨z, b⟩ := onto (z := algebraMap _ _ p.1) (by simp)
  have two : val (normOf I z) = 2 := by rw [show normOf I z = p * p from Units.ext (by simp [b, sq])]; simp [a]
  have := Int.le_of_dvd two_pos (Dvd.intro_left _ ((linear z).symm.trans two))
  have pos := le π⁻¹
  simp [one] at pos e
  rw [linear, mul_comm]; congr; omega

variable (n) in
def inert : Side n 2 w c where
  hom := (I.equiv.toRingHom.mapMatrix (m := Fin n)).toMonoidHom
  norm := normOf I
  val_norm := val_normOf u I
  det g := by simp [coe_normOf, RingEquiv.map_det]
  scalar x X := by simpa [coe_normOf] using move_scalar X (I.equiv x)
  integral := by simp [Whole, norm_first_le, I.integral]
  le := u.2

theorem inert_hom (g : Mat n (Loc w)) : (inert n u I).hom g = g.map I.equiv := by simp [inert]

theorem exists_kernel_notMem {M : Mat n (Loc w)} (z : M.det = 0) (A : LocalLattices₂ n w) : ∃ x, x ∉ A.sub ∧ M *ᵥ x = 0 := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) (Loc w)) (base n w) A
  obtain ⟨x, ne, k⟩ := (exists_mulVec_eq_zero_iff (M := M * g.1)).2 (by simp [z])
  obtain ⟨i, ne : x i ≠ 0⟩ := Function.ne_iff.1 ne
  obtain ⟨r, -, l⟩ := exists_large w 1
  refine ⟨g • (r / x i) • x, fun m => l.not_ge ?_, by simp [gl_smul, mulVec_smul, k]⟩
  rw [Lat.mem_smul, inv_smul_smul, mem_std] at m
  simpa [ne] using mem_range_iff.1 (m i)

theorem exists_along {M : Mat n (Loc w)} (z : M.det = 0) (A : LocalLattices₂ n w) :
    ∃ D, ¬D ≤ A ∧ ∀ B, A ≤ B → ∃ k, Whole k ∧ M * (B ⊔ D).rep.1 = M * (B.rep.1 * k) := by
  obtain ⟨x, out, k⟩ := exists_kernel_notMem z A
  obtain ⟨D, e⟩ : ∃ D : LocalLattices₂ n w, D.sub = A.sub ⊔ .span _ {x} :=
    have := Submodule.IsLattice.of_le_of_isLattice_of_fg (Loc w) le_sup_left (A.isLattice.fg.sup (Submodule.fg_span_singleton x))
    ⟨⟨A.sub ⊔ .span _ {x}⟩, rfl⟩
  refine ⟨D, by simpa [Lat.le_def, e], fun B l => ?_⟩
  have (j : Fin n) : ∃ b : Fin n → Loc w, (∀ i, ‖b i‖ ≤ 1) ∧ M *ᵥ (B ⊔ D).rep.1.col j = M *ᵥ B.rep.1 *ᵥ b := by
    have := Submodule.subset_span (R := CompletionIntegers₄ w) (Set.mem_range_self (f := (B ⊔ D).rep.1.col) j)
    rw [← sub_smul_std, rep_smul, Lat.sub_sup, e, ← sup_assoc, sup_eq_left.2 (le_def.1 l)] at this
    obtain ⟨b, m, y, a, s⟩ := Submodule.mem_sup.1 this
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [← B.rep_smul, Lat.mem_smul, mem_std] at m
    refine ⟨B.rep⁻¹ • b, fun i => mem_range_iff.1 (m i), ?_⟩
    rw [← s, ← gl_smul (g := B.rep), smul_inv_smul, mulVec_add, mulVec_smul, k]; simp
  choose b m s using this
  exact ⟨(of b)ᵀ, fun i j => m j i, Matrix.ext fun i j => by simpa only [mulVec, dotProduct, mul_apply, col_apply, transpose_apply, of_apply] using congrFun (s j) i⟩

theorem exists_larger (z : disc c X = 0) (A : LocalLattices₂ n w) : ∃ D, ¬D ≤ A ∧ ∀ B, A ≤ B → (inert n u I).IsIntegralOnLattice X B → (inert n u I).IsIntegralOnLattice X (B ⊔ D) := by
  obtain ⟨M, e⟩ := I.equiv.mapMatrix.surjective (herm c X)
  obtain ⟨D, out, k⟩ := exists_along (M := M) (I.equiv.injective (by simp only [RingEquiv.map_det, e, det_herm, z, map_zero])) A
  refine ⟨D, out, fun B l on => ?_⟩
  obtain ⟨k, m, a⟩ := k B l
  rw [Side.IsIntegralOnLattice, move_congr X (g' := (inert n u I).hom (B.rep.1 * k)), map_mul, move_mul]
  · exact Whole.move on u.2 ((inert n u I).integral m)
  simp only [inert_hom, ← RingEquiv.mapMatrix_apply, ← e, ← map_mul, a]

theorem inert_factor (e : HasDegree d h) : ∃ N : ℕ, ∀ t : Fin n → (Loc v)ˣ, N ≤ ∑ i, val (t i) → (inert n u I).mean ψ t (h * factor n w) = 0 := by
  have s := (inert n u I).step_sum (h := h * factor n w)
  have k : IsCompact ((inert n u I).sum (h * factor n w)).support := s.2.of_isClosed_subset (s.1.isOpen_fiber 0).isClosed_compl subset_closure
  obtain ⟨ε, pos, l⟩ := k.exists_forall_le' (f := (‖disc c ·‖)) (a := 0) (by unfold disc; fun_prop) fun X ne =>
    norm_pos_iff.2 fun z => ne ((inert n u I).sum_factor e fun A _ => exists_larger u I z A)
  obtain ⟨N, lt⟩ := GaussianFoundations.Ideles.exists_pow_lt v pos
  refine ⟨N, fun t le => by_contra fun ne => lt.not_ge ?_⟩
  obtain ⟨y, ne⟩ := exists_of_orb ((inert n u I).mean_eq u.1 ▸ ne)
  grw [l _ ne]
  rw [disc_orbit, norm_val, ← zpow_natCast, _root_.inv_zpow', pnorm_le, val_prod]; omega

def Lifts (h B : Hecke n) : Prop := ∀ t, (inert n u I).mean ψ t h = sign c (minors t).1 * (split n v).mean ψ t B

theorem exists_lifts (e : HasDegree d h) : ∃ B, HasDegree (2 * d) B ∧ Lifts u I h B := by
  obtain ⟨B, k, z⟩ := exists_mean u.1 (2 * d) fun m => sign c (minors (corner v m)).1 * (inert n u I).mean ψ (corner v m) h
  refine ⟨B, k, ?_⟩
  simp only [Lifts, Side.mean_eq _ u.1] at z ⊢
  refine ((inert n u I).sharp u e).matches u (by simpa using (split n v).sharp u.zero k) fun l mono pos sum => ?_
  obtain ⟨m, rfl⟩ := exists_shape mono pos
  exact ⟨_, val_corner, by rw [Match, z m sum, ← mul_assoc, ← sq, sign_sq, one_mul]⟩

include I in
theorem factor_eq : ∃ x ≠ 0, factor n v = euler n x ∧ factor n w = euler n (x ^ 2) := by
  refine ⟨(√(residues (CompletionIntegers₄ v) : ℝ) : ℝ) ^ (n - 1), pow_ne_zero _ (by simpa using (one_lt_residues (CompletionIntegers₄ v)).ne_bot), rfl, ?_⟩
  rw [factor, pow_right_comm, ← Complex.ofReal_pow _ 2]; simp [-Complex.ofReal_pow, Cusp.residues_eq, I.absNorm]

theorem sign_ne_zero (x : Loc v) : sign c x ≠ 0 := fun z => by simpa [z] using sign_sq (c := c) (x := x)

theorem Lifts.dvd {B : Hecke n} (l : Lifts u I (h * factor n w) B) (e : HasDegree d h) : factor n v ∣ B := by
  obtain ⟨N, z⟩ := inert_factor u I e
  exact factor_dvd (N := N) u.zero fun t le => (mul_eq_zero.1 ((l t).symm.trans (z t le))).resolve_left (sign_ne_zero _)

theorem Lifts.unique {B B' : Hecke n} (l : Lifts u I h B) (k : Lifts u I h B') : B - B' = 0 := eq_zero_of_mean u.1 fun m _ => by
  rw [map_sub, mul_left_cancel₀ (sign_ne_zero _) ((l (corner v m)).symm.trans (k _)), sub_self]

theorem lifts_euler {B : ℕ → Hecke n} (k : ∀ j, Lifts u I (h * gen n j) (B j)) (x : ℂ) :
    Lifts u I (h * euler n x) (∑ j ∈ .range (n + 1), (-x) ^ j • B j) := fun t => by
  simp only [euler, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, k _ t]

theorem lifts_step (e : HasDegree d h) (l : Lifts u I h (square h)) (j : Fin n) : Lifts u I (h * gen n (j + 1)) (square (h * gen n (j + 1))) := by
  choose B deg k using fun j => exists_lifts u I (e.mul (degree_gen (j := j)))
  obtain ⟨x, pos, p, q⟩ := factor_eq (n := n) I
  have dvd := lifts_euler u I k (x ^ 2)
  rw [← q] at dvd
  replace dvd := dvd.dvd u I e
  suffices square (h * gen n (j + 1)) = B (j + 1) by rw [this]; exact k _
  refine sub_eq_zero.1 (eq_zero_of_roots (d := d) (B := fun j => square (h * gen n j) - B j)
    (fun j => (MvPolynomial.weightedHomogeneousSubmodule ℂ _ _).sub_mem (degree_square (e.mul degree_gen)) (deg j))
    (Lifts.unique u I (by rwa [gen, mul_one]) (k 0)) pos (fun α i one => ?_) j)
  have a := map_dvd (value α) dvd
  have b : value α (square (h * euler n (x ^ 2))) = 0 := by
    rw [value_square, map_mul, value_euler, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← mul_pow, one]), mul_zero]
  rw [p, value_euler, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [one]), zero_dvd_iff] at a
  simp only [euler, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul] at a b
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, a, b, sub_self]

theorem lifts_square (h : Hecke n) : Lifts u I h (square h) := by
  induction h using MvPolynomial.induction_on' with
  | add _ _ p q => exact fun t => by simp only [map_add, p t, q t, mul_add]
  | monomial m r =>
    induction m using monomial_induction with
    | zero =>
      intro t
      rw [← MvPolynomial.C_apply, MvPolynomial.C_eq_smul_one]
      simp only [map_smul, map_one, Side.mean_eq (h := 1) _ u.1, Side.sum_one, mul_smul_comm]
      exact congrArg _ (match_whole u t)
    | step j m ih =>
      rw [MvPolynomial.monomial_single_add, pow_one, ← gen_succ, mul_comm]
      exact lifts_step u I (MvPolynomial.isWeightedHomogeneous_monomial _ m r rfl) ih j

theorem match_hecke (h : Hecke n) (m t) : Match ψ c ((inert n u I).test h m) ((split n v).test (square h) (2 * m)) t := by
  unfold Match
  induction h using MvPolynomial.induction_on' with
  | add _ _ p q => simp only [Side.orb_test _ u.1, atOne_apply] at p q ⊢; simp only [map_add, LinearMap.add_apply, Pi.add_apply, p, q, mul_add]
  | monomial a r =>
    obtain ⟨d, e⟩ : ∃ d, HasDegree d (.monomial a r) := ⟨_, MvPolynomial.isWeightedHomogeneous_monomial _ a r rfl⟩
    obtain ⟨x, k⟩ := exists_val w (-m + d)
    rw [Side.orb_atOne _ u.1 e k, Side.orb_atOne _ u.1 (degree_square e) (x := (inert n u I).norm x) (by rw [Side.val_norm]; omega),
      lifts_square u I _ _, turn_square, mul_left_comm]
    congr 1
    · have : sign c ((inert n u I).norm x).1 = 1 := (exists_val v (val x)).elim fun y e => ite_eq_left (.inr ⟨y, by
        rw [sq, ← norm_mul, ← Units.val_mul, norm_val, norm_val, Side.val_norm, val_mul, e]; ring_nf⟩)
      let σ : (Loc v)ˣ →* ℂ := ⟨⟨(sign c ·.1), sign_unit norm_one⟩, fun x y => Quadratic.sign_mul x.ne_zero y.ne_zero⟩
      change σ _ = σ _; simp [minors, show σ _ = 1 from this]
    simp [mul_left_comm]

end RamanujanBound.Change.Lemma
