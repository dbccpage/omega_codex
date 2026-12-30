import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.OrbitalIntegrals

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric Quadratic RamanujanBound.Lat
open scoped ComplexOrder
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_lt_iff Valued.toNormedField.norm_le_one_iff
variable {n d k : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {t : Fin n → (Loc v)ˣ} {X Y : Mat n (Loc v)}
  {l l' : Fin n → ℤ} {m : Fin n →₀ ℕ} {h : Hecke n}

def onRight : Mat n (Loc v) →* Mat n (Quad (0 : Loc v)) where
  toFun g := pair (0 : Loc v) 1 0 • g.map (algebraMap _ _) + pair (0 : Loc v) 0 1 • 1
  map_one' := by simp [← add_smul, show pair (0 : Loc v) 1 0 + pair 0 0 1 = 1 by ext <;> simp [pair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]]
  map_mul' _ _ := by simp [add_mul, mul_add, smul_smul, pair, show (⟨0, 0⟩ : Quad (0 : Loc v)) = 0 from rfl]

theorem onRight_apply (i j) : onRight Y i j = pair 0 (Y i j) ((1 : Mat n (Loc v)) i j) := by
  obtain rfl | e := eq_or_ne i j <;> ext : 1 <;> simp [onRight, pair, *, sub_eq_add_neg]

@[simp] theorem move_onRight : move (onRight Y) X = X * Y := by
  rw [move_zero, show (onRight Y).map (·.re) = 1 by ext; simp [onRight_apply], transpose_one, one_mul]
  congr; ext; simp [onRight_apply]

variable (n v) in
@[simps] def split : Side n 1 v (0 : Loc v) where
  hom := onRight
  norm := id
  val_norm := by simp
  det g := by simpa [disc_zero] using (disc_move (X := 1) (onRight g.1)).symm
  scalar x X := by ext : 1; simp [mul_comm]
  integral w i j := by rw [onRight_apply, norm_first_le, one_apply]; split <;> simp [w i j]
  le := by simp

@[simp] theorem part_zero : part l 0 = 0 := by simp [part]

theorem part_succ (i : Fin n) : part l (i + 1) = part l i + l i := by rw [part_eq i.2, part_eq i.2.le, Fin.sum_univ_castSucc]; rfl

theorem part_injective (e : ∀ i : Fin n, part l (i + 1) = part l' (i + 1)) : l = l' := funext fun i => by
  have (i : Fin (n + 1)) : part l i = part l' i := i.cases (by simp) e
  simpa [part_succ, show part l i = _ from this i.castSucc] using e i

def shape (m : Fin n →₀ ℕ) (i : Fin n) : ℤ := part (fun j => m j.rev) (i + 1)

def stair (j i : Fin n) : ℤ := if j.rev ≤ i then 1 else 0

@[simp] theorem shape_zero : shape (n := n) 0 = 0 := by ext; simp [shape, part]

theorem shape_add (j) : shape (.single j 1 + m) = stair j + shape m := by
  ext; simp [shape, part, stair, Finset.sum_add_distrib, Finsupp.single_apply, ← Fin.rev_eq_iff (i := j), -Fin.val_rev, Nat.lt_succ_iff]

theorem sum_stair (j : Fin n) : ∑ i, stair j i = j + 1 := by simp [stair, Finset.filter_le_eq_Ici]

@[elab_as_elim] theorem monomial_induction {P : (Fin n →₀ ℕ) → Prop} (zero : P 0) (step : ∀ j m, P m → P (.single j 1 + m)) (m) : P m := by
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective m
  induction s using Multiset.induction with
  | empty => exact zero
  | cons j s ih => rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]; exact step _ _ ih

theorem sum_shape : ∑ i, shape m i = (m.weight fun j => j.1 + 1 : ℕ) := by
  induction m using monomial_induction with
  | zero => simp
  | step j m ih => simp [shape_add, Finset.sum_add_distrib, sum_stair, ih, Finsupp.weight_single]

theorem exists_shape (mono : Monotone l) (pos : 0 ≤ l) : ∃ m, shape m = l := by
  let L : Fin (n + 1) → ℤ := Fin.cons 0 l
  have (k : Fin (n + 1)) : part (fun i => ((L i.succ - L i.castSucc).toNat : ℤ)) k = L k := by
    induction k using Fin.induction with
    | zero => simp [L]
    | succ i ih =>
      have : L _ ≤ L _ := monotone_cons.2 ⟨pos, mono⟩ i.castSucc_le_succ
      rw [Fin.val_succ, part_succ, ← Fin.val_castSucc, ih]; omega
  exact ⟨Finsupp.equivFunOnFinite.symm fun j => (L j.rev.succ - L j.rev.castSucc).toNat, funext fun i => by simpa [shape, L] using this i.succ⟩

def Bounded (l : Fin n → ℤ) (X : Mat n (Loc v)) : Prop := ∀ k (r s : Fin k → Fin n), ‖(X.submatrix r s).det‖ ≤ (pnorm v : ℝ) ^ (-part l k)

theorem Bounded.transpose (b : Bounded l X) : Bounded l Xᵀ := fun k r s => by rw [← transpose_submatrix, det_transpose]; exact b k s r

theorem Bounded.mul (b : Bounded l X) (w : Whole Y) : Bounded l (X * Y) := fun k r s => by
  have : ((X * Y).submatrix r s)ᵀ = fun i => ∑ j, Y j (s i) • fun a => X (r a) j := by ext; simp [mul_apply, mul_comm]
  rw [← det_transpose, this]
  change ‖detRowAlternating.toMultilinearMap _‖ ≤ _
  rw [MultilinearMap.map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact norm_mul_le_of (Finset.prod_induction _ (‖·‖ ≤ 1) (fun _ _ => norm_mul_le_of) (by simp) fun _ _ => w ..) (b.transpose k f r)

theorem Bounded.torus (b : Bounded l X) (j : Fin n) (pos : ∀ i, 0 ≤ val (t i)) (le : ∀ i, val (t i) ≤ 1) (e : ∑ i, val (t i) = j + 1) :
    Bounded (stair j + l) (X * unitDiagonal t) := fun k r s => by
  rw [show (X * unitDiagonal t).submatrix r s = X.submatrix r s * unitDiagonal (t ∘ s) by ext; simp, det_mul, norm_mul, det_diagonal, ← Units.coe_prod, norm_val, val_prod]
  by_cases i : s.Injective
  swap
  · obtain ⟨x, y, e, ne⟩ := Function.not_injective_iff.1 i
    rw [det_zero_of_column_eq ne (by simp [e]), norm_zero, zero_mul]; positivity
  grw [b k r s, ← zpow_add₀ (pnorm_pos v).ne', pnorm_le]
  have p := Finset.sum_le_univ_sum_of_nonneg (s := .map ⟨s, i⟩ .univ) fun i => sub_nonneg.2 (le i)
  have q := Finset.sum_nonneg (s := .univ) fun i _ => pos (s i)
  have z : Finset.card {i ∈ {i : Fin n | i.1 < k} | j.rev ≤ i} ≤ (Finset.Ico j.rev.1 k).card :=
    Finset.card_le_card_of_injOn Fin.val (by simp +contextual [Set.MapsTo, -Fin.val_rev]) Fin.val_injective.injOn
  simp [part, Finset.sum_add_distrib, e, stair] at p z ⊢; omega

theorem monomial_step (j : Fin n) : MvPolynomial.monomial (.single j 1 + m) 1 = gen n (j + 1) * .monomial m 1 := by
  rw [MvPolynomial.monomial_single_add, pow_one, gen_succ]

theorem bounded_of_sum (ne : (split n v).sum (.monomial m 1) X ≠ 0) : Bounded (shape m) X := by
  suffices ∀ g : GL (Fin n) (Loc v), rise (.monomial m 1) (fun A : LocalLattices₂ n v => whole (move (onRight A.rep.1) X)) (g • base n v) ≠ 0 →
    Bounded (shape m) (X * g.1) by simpa using this 1 (by rwa [one_smul])
  clear ne
  induction m using monomial_induction with
  | zero =>
    intro g ne k r s
    have := (split n v).on_smul.1 (show Whole (move (onRight (g • base n v).rep.1) X) by simpa using ne)
    simpa [part, disc_zero] using Whole.disc (X := (move (onRight g.1) X).submatrix r s) (c := 0) (fun _ _ => this ..)
  | step j m ih =>
    intro g ne
    rw [monomial_step, map_mul, Module.End.mul_apply, rise_smul, rise_gen] at ne
    obtain ⟨B, a, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ne)
    obtain ⟨x, μ, rfl, e⟩ := exists_adapted B (base n v)
    rw [← e, smul_mem_up, mem_up, ← Lat.diag_zero, scale_diag, diag_le_diag, diag_le_diag, level_diag, level_diag] at a
    have := ((ih (g * x) (by rwa [mul_smul])).torus (t := fun i => unifUnit (CompletionIntegers₄ v) _ ^ μ i) j (by simpa using! a.1) (by simpa using! a.2.1)
      (by simp at a ⊢; omega)).mul (smul_base_le.1 (inv_smul_eq_iff.2 ((mul_smul ..).trans e).symm).le)
    rw [unitDiagonal, ← torus_val] at this
    simpa only [shape_add, mul_assoc, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, mul_inv_cancel, mul_one] using this

theorem sum_pos : 0 ≤ (split n v).sum (.monomial m 1) ∧ (val ∘ t = shape m → 0 < (split n v).sum (.monomial m 1) (unitDiagonal t)) := by
  have q (k : ℕ) : 0 < ((√(residues (CompletionIntegers₄ v) : ℝ) : ℝ) ^ k : ℂ)⁻¹ := by have := one_lt_residues (CompletionIntegers₄ v); positivity
  have nonneg (m) (X : Mat n (Loc v)) (A) : 0 ≤ rise (.monomial m 1) (fun A : LocalLattices₂ n v => whole (move (onRight A.rep.1) X)) A := by
    induction m using monomial_induction generalizing A with
    | zero => simp [whole]; positivity
    | step j m ih => rw [monomial_step, map_mul, Module.End.mul_apply, rise_gen]; exact mul_nonneg (q _).le (Finset.sum_nonneg fun _ _ => ih _)
  suffices ∀ μ, (∀ i, val (t i) + μ i = shape m i) → 0 < rise (.monomial m 1) (fun A : LocalLattices₂ n v => whole (move (onRight A.rep.1) (unitDiagonal t))) (.diag _ _ μ) from
    ⟨fun _ => nonneg .., fun e => by simpa only [Lat.diag_zero] using! this 0 (by simp [← e])⟩
  induction m using monomial_induction with
  | zero =>
    intro μ e
    have : Whole (move (onRight (Lat.diag (CompletionIntegers₄ v) _ μ).rep.1) (unitDiagonal t)) := (split n v).on_smul.2 fun i j => by
      rw [split_hom, move_onRight, torus_val, diagonal_mul_diagonal, diagonal_apply, ← Units.val_mul]
      split; exacts [norm_le_one_iff.2 (by simp [e]), by simp]
    simp [whole, -move_onRight, this]
  | step j m ih =>
    intro μ e
    rw [monomial_step, map_mul, Module.End.mul_apply, rise_gen]
    refine mul_pos (q _) (Finset.sum_pos' (fun _ _ => nonneg ..) ⟨_, ?_, ih (μ - stair j) fun i => by simp [← add_sub_assoc, e, shape_add]⟩)
    simp only [mem_up, scale_diag, diag_le_diag, level_diag, Pi.le_def, Pi.sub_apply, Finset.sum_sub_distrib, sum_stair]
    unfold stair; grind

theorem Bounded.entry {y z : Above n → Loc v} (b : Bounded (val ∘ t) ((lower y).1 * unitDiagonal t * (upper z).1)) (p) : ‖y p‖ ≤ 1 := by
  obtain ⟨⟨i, j⟩, lt : i < j⟩ := p
  let r : Fin (i + 1) → Fin n := Fin.snoc (Fin.castLE i.2.le) j
  have := b _ r (Fin.castLE i.2)
  rw [Compare.lead_mul, show ((lower y).1 * unitDiagonal t).submatrix r (Fin.castLE i.2) = ((upper y).1.submatrix (Fin.castLE i.2) r)ᵀ * unitDiagonal (t ∘ Fin.castLE i.2) by
    ext; simp [coe_lower], det_mul, det_mul, det_transpose, det_diagonal, det_of_isUpperTriangular, det_of_isUpperTriangular, ← Units.coe_prod,
    norm_mul, norm_mul, norm_val, val_prod, part_eq i.2, Fin.prod_univ_castSucc] at this
  · replace : ‖upper y i j‖ ≤ 1 := by simpa [r, -_root_.zpow_neg, zpow_pos (pnorm_pos v)] using! this
    simpa [upper_apply, lt] using this
  · exact fun _ _ k => upper_of_lt z k
  · intro a e k
    cases e using Fin.lastCases
    exacts [absurd k a.le_last.not_gt, upper_of_lt y (by simpa [r] using! k)]

variable (s : SelfDual ψ)
include s

theorem part_le_of_mean (ne : (split n v).mean ψ t (.monomial m 1) ≠ 0) (le : k ≤ n) : part (shape m) k ≤ part (val ∘ t) k := by
  obtain ⟨y, ne⟩ := exists_of_orb ((split n v).mean_eq s ▸ ne)
  simpa only [← disc_zero, norm_minor, pnorm_le, neg_le_neg_iff] using bounded_of_sum ne k (Fin.castLE le) (Fin.castLE le)

theorem mean_ne_zero (e : val ∘ t = shape m) : (split n v).mean ψ t (.monomial m 1) ≠ 0 := by
  let F (y : Above n → Quad (0 : Loc v)) := (split n v).sum (.monomial m 1) (move (upper y).1 (unitDiagonal t))
  have step : Step F := (split n v).step_sum.comp (proper_orb t)
  have (y : Above n → Quad (0 : Loc v)) : F y * ψ (-(simple y).trace) = ‖F y‖ := by
    by_cases z : F y = 0
    · simp [z]
    rw [s.eq_one, mul_one, Complex.norm_of_nonneg' ((sum_pos (t := t)).1 _)]
    have b := bounded_of_sum z
    obtain ⟨y, rfl⟩ := (Compare.pairs 0).surjective y
    rw [← e, unitDiagonal, ← Compare.form, Compare.form_zero] at b
    have b' := b.transpose
    rw [transpose_mul, transpose_mul, coe_lower, transpose_transpose, diagonal_transpose, ← mul_assoc, ← coe_lower] at b'
    rw [norm_neg, simple, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
    convert norm_add_le_of (b.entry p) (b'.entry p) using 2; simp [Compare.pairs_apply, pair, QuadraticAlgebra.trace_def]; ring
  rw [Side.mean_eq _ s, orb, funext this, integral_complex_ofReal]
  exact mod_cast (step.1.continuous.norm.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) step.2.norm (fun _ => norm_nonneg _)
    (by simpa [F] using (sum_pos.2 e).ne')).ne'

variable (v) in
def corner (m : Fin n →₀ ℕ) (i : Fin n) : (Loc v)ˣ := unifUnit (CompletionIntegers₄ v) _ ^ shape m i

omit s in
theorem val_corner : val ∘ corner v m = shape m := funext fun _ => val_unif _

theorem eq_zero_of_mean (z : ∀ m ∈ h.support, (split n v).mean ψ (corner v m) h = 0) : h = 0 := by
  by_contra ne
  obtain ⟨m, a, least⟩ := h.support.exists_minimalFor (fun m (i : Fin n) => part (shape m) (i + 1)) (by simpa)
  have e (m) (r : ℂ) : MvPolynomial.monomial m r = r • (.monomial m 1 : Hecke n) := by simp [MvPolynomial.smul_monomial]
  replace z := z m a
  rw [h.as_sum, map_sum, Finset.sum_eq_single_of_mem m a, e, map_smul] at z
  · exact mul_ne_zero (by simpa using a) (mean_ne_zero s val_corner) z
  intro m' a' ne
  rw [e, map_smul]; contrapose! ne
  have le (i : Fin n) := val_corner (v := v) ▸ part_le_of_mean s (right_ne_zero_of_mul ne) i.2
  ext j
  simpa using congrFun (part_injective (congrFun (part_injective fun i => (le i).antisymm (least a' le i)))) j.rev

theorem exists_mean (d : ℕ) (z : (Fin n →₀ ℕ) → ℂ) :
    ∃ h : Hecke n, HasDegree d h ∧ ∀ m, ∑ i, shape m i = d → (split n v).mean ψ (corner v m) h = z m := by
  let M := {m : Fin n →₀ ℕ | m.weight (fun j => j.1 + 1) = d}
  have : Finite M := Finsupp.finite_of_nat_weight_eq _ (by simp) d
  let b := MvPolynomial.basisRestrictSupport ℂ M
  let T := (LinearMap.pi fun m : M => (split n v).mean ψ (corner v m)).domRestrict (MvPolynomial.restrictSupport ℂ M)
  have i : Function.Injective T := (injective_iff_map_eq_zero _).2 fun h e => Subtype.ext (eq_zero_of_mean s fun m a => congrFun e ⟨m, h.2 a⟩)
  obtain ⟨a, e⟩ := LinearMap.surjective_of_injective (f := T ∘ₗ b.equivFun.symm.1) (i.comp b.equivFun.symm.injective) (z ·)
  exact ⟨b.equivFun.symm a, fun _ ne => (b.equivFun.symm a).2 (MvPolynomial.mem_support_iff.2 ne), fun m k => congrFun e ⟨m, Nat.cast_injective (sum_shape.symm.trans k)⟩⟩

end RamanujanBound.Change.Lemma
