import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Presentation
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SolutionJets
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.FiniteDegree
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Flag
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Main

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Half Real
open scoped Pointwise

variable [Datum] {σ : Scale} {K K' : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction σ K] [Tensor K'] [Complete K'] [IsRich K'] {P' J : Type}
  [MulAction 𝔾 P'] {S : Surface K 𝔾 Lam.Point} {S' : Surface K' 𝔾 P'} {e : S.Ext S'} {v : S'.Var}

theorem indep_coefOf (z : Hs) (ζ) : LinearIndependent ℚ_[ℓ] (lower (coefOf z.vec ζ) z.vec) := by
  have h (j) : z.vec j ∈ (coefOf z.vec ζ).field := by
    unfold coefOf; exact (Coef.exists_subset ((Set.finite_range z.vec).union (Set.finite_range ζ))).choose_spec (.inl ⟨j, rfl⟩)
  exact .of_comp (coefOf z.vec ζ).field.val.toLinearMap (by simpa [Function.comp_def, lower, h] using z.indep)

theorem conditionsAt_perm (g z w) (A : J → Addr → ℝ) (Y : J → K.Sub Unit) (p) : conditionsAt g z w A (fun a => perm p (Y a)) = conditionsAt g z w A Y := by
  rw [conditionsAt, conditionsAt, ← count_perm _ p (M := .range fun a => ⟨0, _, Y a⟩), ← Set.range_comp]; rfl

namespace Reader
variable (q : Reader K)

def atPoint : Lam.Point → K.Sub Unit := Quotient.lift (fun p : Gt × Hs => q.coord p.1.1⁻¹ p.2) fun _ _ ⟨δ, a, b⟩ => by
  rw [← q.coord_units δ, b, a]; simp

theorem atPoint_smul_point (u : Gt) (z) : q.atPoint (u • Lam.point z) = q.coord u.1⁻¹ z := congr(q.coord $(mul_one u).1⁻¹ z)

@[simp] theorem atPoint_place (g z) : q.atPoint (Lam.place g z) = q.coord g z := by simp [Lam.place, atPoint_smul_point]

theorem atPoint_smul (u : Gt) (x) : q.atPoint (u • x) = (q.translate u.1⁻¹).atPoint x := by
  obtain ⟨g, z, rfl⟩ := Lam.exists_smul_point x
  simp [smul_smul, atPoint_smul_point, coord_mul]

def thicks (a : Option (Fin q.n)) : Addr → ℝ := a.elim q.scaledThicknessAt (q.thickAt 0)

theorem isThickness_thicks : ∀ a, IsThickness (q.thicks a)
  | none => q.isThickness_scaledThicknessAt
  | some a => q.isThickness_thickAt 0 a

def weight : ℝ := ∑ a, (2 * (mass (q.thicks a) / mass q.scaledThicknessAt) + 1)

theorem thicks_translate (g a) : (q.translate g).thicks a = fun u => q.thicks a (u * g) := by
  obtain _ | a := a
  · simp [thicks, translate, Option.elim]
  · exact ((q.toPattern.pull g 0).thickAt_scale _ 0 0 a).trans (funext fun x => (congrArg _ (congrArg (q.thickAt 0 a) (add_zero _))).trans (by rw [exp_zero, one_mul]; rfl))

theorem weight_translate (g) : (q.translate g).weight = q.weight := Finset.sum_congr rfl fun a _ => by
  rw [show (q.translate g).scaledThicknessAt = _ from q.thicks_translate g none, thicks_translate, mass_comp_mul, mass_comp_mul,
    div_div_div_cancel_right₀ (pow_pos (modulus_pos g) 3).ne']; rfl

theorem conditionsAt_sub (s : ℝ) (g : G) (z Z) : letI r := (q.scale s s).pull g 0
    conditionsAt g z (exp s * q.degreeAt 0) (exp s • q.thicks) (·.elim Z q.sub) - conditionsAt g z (exp s * q.degreeAt 0) (exp s • q.thicks) (·.elim ⊤ q.sub) =
      exp s ^ 3 * mass q.scaledThicknessAt * r.readingAtParameter (adic K (coefOf z.vec 0)) (lower _ z.vec) 0 0 r.scaledThicknessAt Z := by
  set r := (q.scale s s).pull g 0
  have m : exp s ^ 3 * mass q.scaledThicknessAt = mass r.scaledThicknessAt := by simp [r, mass_const_mul _ (exp_pos s).le, mass_comp_mul]
  have k (Z) : conditionsAt g z (exp s * q.degreeAt 0) (exp s • q.thicks) (·.elim Z q.sub) =
      r.degreeAt 0 ^ 3 - count (adic K (coefOf z.vec 0)) (lower _ z.vec) (r.degreeAt 0) (insert ⟨0, r.scaledThicknessAt, Z⟩ (r.problem 0 0)) := by
    rw [conditionsAt, Option.range_eq, show exp s * q.degreeAt 0 = r.degreeAt 0 by simp [r]]
    refine congrArg (fun M => _ - count _ _ _ M) (congrArg₂ insert ?_ ?_)
    · simp [r, thicks]
    · exact congrArg Set.range (funext fun a => Mark.ext rfl (funext fun u =>
        ((congrFun (q.thickAt_scale s s 0 a) _).trans congr(_ * q.thickAt 0 a $(add_zero (u * g.1.1)))).symm) rfl)
  have i := indep_coefOf z 0; have p := r.degreeAt_pos 0
  have a := count_insert_le (adic K _) i p (r.isProblem 0 0) (μ := ⟨0, r.scaledThicknessAt, ⊤⟩) r.isThickness_scaledThicknessAt
  have b := count_sub_insert_le_mass (adic K _) i p (r.isProblem 0 0) (μ := ⟨0, r.scaledThicknessAt, ⊤⟩) r.isThickness_scaledThicknessAt
  rw [show rk (⊤ : K.Sub Unit) = 1 by simp] at b
  rw [k, k, m, Pattern.readingAtParameter, reading, mul_div_cancel₀ _ r.mass_scaledThicknessAt.ne']; linarith

end Reader

theorem Presents.eventually_built (h : Presents S) {V : Set Addr} (c : IsCompact V) (H : ℝ) : ∃ w > 0, ∀ q : Reader K,
    (∀ a u, 0 < q.thicks a u → q.thicks a u ≤ H ∧ u ∈ V) → q.degreeAt 0 ≤ H → ∀ R : Set Site, R.Countable → (∀ a, On R (q.sub a)) → (∀ I, q.Stacks R I) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ α : Profile 𝔾, (1 - ε ^ 3) * α.area ≤ (α.lower (ε ^ 12)).area ∧ 0 < α.area ∧
        ∀ s, ∃ I, S.Built (exp s * w) (exp s • α) I q.weight ∧ ∀ᶠ x in S.generic, dist (q.stack R 1 (I x)) ((q.scale s s).atPoint x) ≤ ε := by
  obtain ⟨w, pw, h⟩ := h c H
  refine ⟨w, pw, fun q b d R r o st => ?_⟩
  have m := q.mass_scaledThicknessAt
  filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT (div_pos m (by norm_num : (0 : ℝ) < 16)),
    (tendsto_pow_nhdsGT three_ne_zero).eventually (h _ _ q.isThickness_thicks b _ ⟨q.degreeAt_pos 0, d⟩)] with ε ⟨pe, e₁⟩ ⟨_, em⟩ ⟨α, thick, h⟩
  rw [← pow_mul] at thick
  obtain ⟨δ, pd, de, eq⟩ : ∃ δ > (0 : ℝ), δ ≤ ε ^ 2 / 16 ∧ ε ^ 3 = δ * mass q.scaledThicknessAt :=
    ⟨ε ^ 3 / mass q.scaledThicknessAt, by positivity, by field_simp; linarith, by field_simp⟩
  have dl : δ ≤ 1 / 2 := by nlinarith
  rw [eq] at h
  suffices ∀ s, 0 < (exp s • α).area ∧ _ from ⟨α, thick, by simpa using (this 0).1, fun s => (this s).2⟩
  clear thick eq e₁ em
  intro s
  obtain ⟨T, f, tw, C, X, U, ν, pn, u, oc, l, rc, h⟩ := h _ (exp_pos s)
  obtain ⟨W, cw, ow, uw, sw⟩ := Site.exists_large <| (eventually_all.2 fun a => eventually_on (C a)).and <|
    (Site.eventually_subset u).and (Site.eventually_subset T.countable)
  obtain ⟨p, -, dp⟩ := exists_perm_disjoint Set.countable_empty r cw (by simp)
  have M : 0 < exp s ^ 3 * mass q.scaledThicknessAt := by positivity
  have r₀ := abs_le.1 (rc none)
  rw [show q.thicks none = q.scaledThicknessAt from rfl] at r₀
  have lo : exp s ^ 3 * mass q.scaledThicknessAt / 2 ≤ T.unit * (exp s • α).area * rk (C none) / ν := by nlinarith
  have n := (div_pos_iff_of_pos_right pn).1 ((half_pos M).trans_le lo)
  have n' := pos_of_mul_pos_left n (rk_nonneg _)
  obtain ⟨I, i, k⟩ := S.exists_excess_difference_approx f (r.image p) (dp.mono_left sw) (fun a => On.mono (On.inter (oc a) (ow a)) (by grind)) n l
    (fun a => On.image (o a) p) (mul_pos (mul_pos pd M) pn)
  rw [tw] at i
  refine ⟨pos_of_mul_pos_right n' T.unit_pos.le, _, (i.copy p⁻¹).mono ?_, ?_⟩
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_div_mul_left _ _ n'.ne', ← div_div_div_cancel_right₀ pn.ne']
    have := mass_nonneg (q.thicks a)
    exact (div_le_div₀ (c := exp s ^ 3 * (mass (q.thicks a) + mass q.scaledThicknessAt / 2)) (by positivity) (by nlinarith only [(abs_le.1 (rc a)).2, M, dl])
      (half_pos M) lo).trans_eq (by field_simp)
  filter_upwards [h, k] with x ⟨g, z, e, h⟩ k
  have t (Z) (j : On R Z) := abs_le.1 <| h (fun a => perm p (a.elim Z q.sub)) fun a =>
    On.mono (On.image (S := R) (by cases a; exacts [j, o _]) p) (dp.mono_left uw).subset_compl_left
  have y (Z : K.Sub Unit) (a : Option _) : perm p (a.elim Z q.sub) = a.elim (perm p Z) fun a => perm p (q.sub a) := by cases a <;> rfl
  simp only [conditionsAt_perm] at t; simp only [y] at t
  nth_rw 2 [← e]
  rw [Reader.atPoint_place, Reader.coord_eq_pull _ (G.modulus g), Reader.value, show lower (coefOf z.vec 0) 0 = 0 by ext; simp [lower]]
  refine (((q.scale s s).pull g 0).dist_stack_valueOver_le_sqrt_of_readings _ (indep_coefOf z 0) 0 (δ := 4 * δ) o (st _) (by simp) fun Z j => ?_).trans
    (sqrt_le_iff.2 ⟨pe.le, by linarith⟩)
  have a := t Z j; have b := t ⊤ (Class.top _); have c := q.conditionsAt_sub s g z Z
  have k := k _ (On.image j p)
  rw [← div_le_iff₀ pn, ← abs_of_pos pn, ← abs_div, abs_le, sub_div, sub_div, mul_div_right_comm] at k
  rw [show perm p (⊤ : K.Sub Unit) = ⊤ by simp] at b
  have x₀ := exc_nonneg (I x) (perm p Z)
  have x₁ : exc (I x) (perm p Z) ≤ 1 := (excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp))
  have f₁ := mul_le_mul_of_nonneg_right r₀.1 x₀; have f₂ := mul_le_mul_of_nonneg_right r₀.2 x₀; have f₃ := mul_le_of_le_one_right (mul_pos pd M).le x₁
  rw [one_mul, show exc (perm p⁻¹ (I x)) Z = exc (I x) (perm p Z) from
    ((by simp : ∀ A : K.Sub Unit, exc (perm p A) (perm p Z) = exc A Z) _).symm.trans (by simp), abs_le]
  constructor <;> exact le_of_mul_le_mul_left (by linarith only [a.1, a.2, b.1, b.2, c, k.1, k.2, f₁, f₂, f₃]) M

theorem Presents.exists_built (h : Presents S) {V : Set Addr} (c : IsCompact V) (H : ℝ) : ∃ w > 0, ∀ q : Reader K,
    (∀ a u, 0 < q.thicks a u → q.thicks a u ≤ H ∧ u ∈ V) → q.degreeAt 0 ≤ H → ∀ R : Set Site, R.Countable → (∀ a, On R (q.sub a)) → (∀ I, q.Stacks R I) →
      ∀ ε > 0, ∃ α : Profile 𝔾, 0 < α.area ∧ ∀ s, ∃ I, S.Built (exp s * w) (exp s • α) I q.weight ∧
        ∀ᶠ x in S.generic, dist (q.stack R 1 (I x)) ((q.scale s s).atPoint x) ≤ ε := by
  refine (h.eventually_built c H).imp fun w h => ⟨h.1, fun q b d R r o st ε p => ?_⟩
  obtain ⟨δ, ⟨α, -, a, h⟩, -, l⟩ := ((h.2 q b d R r o st).and (Ioc_mem_nhdsGT p)).exists
  exact ⟨α, a, fun s => (h s).imp fun I h => ⟨h.1, h.2.mono fun _ k => k.trans l⟩⟩

theorem Presents.tame (h : Presents S) (u : e.Under v) (q : Reader K) {𝒦 : Set Addrˣ} (c : IsCompact 𝒦) :
    ∃ C, ∀ g ∈ 𝒦, e.Tame v C fun s => ((q.translate g).scale s s).atPoint := by
  choose V k n using fun a => (q.isThickness_thicks a).compact
  obtain ⟨B, b⟩ := c.bddAbove_image (f := fun g => exp (-log (modulus g)) * q.degreeAt 0) (by fun_prop (disch := exact fun _ _ => (modulus_pos _).ne'))
  obtain ⟨H, l, t⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun a => eventually_ge_atTop (q.isThickness_thicks a).exists_le.choose)).exists
  obtain ⟨w, p, h⟩ := h.exists_built ((isCompact_iUnion k).mul (c.image Units.continuous_coe_inv)) H
  obtain ⟨Z, R, z, r, d, o, i⟩ := q.apart
  refine ⟨_, fun g m => u.tame q.toPattern z r d i p (μ := q.weight) (Finset.sum_nonneg fun a _ => ?_) ?_⟩
  · have := mass_nonneg (q.thicks a); have := q.mass_scaledThicknessAt; positivity
  have h := h (q.translate g) (fun a x j => ?_) (le_trans (by simpa [Reader.translate] using b ⟨g, m, rfl⟩) l) Z z o (Reader.stacks_of_sites i d)
  · have (y : GaussianFoundations.Flag (K.Sub Unit)) : (1 : ℝ) • y = y := DFunLike.ext _ _ fun t => by simp [GaussianFoundations.Flag.smul_apply]
    simpa only [Reader.stack, this, q.weight_translate] using! h
  rw [q.thicks_translate] at j ⊢
  exact ⟨((q.isThickness_thicks a).exists_le.choose_spec.2 _).trans (t a), x * g, Set.mem_iUnion.2 ⟨a, by_contra fun h => (n _ _ h).not_gt j⟩, _, ⟨g, m, rfl⟩, by simp⟩

theorem Presents.hasValue (h : Presents S) (u : e.Under v) (q : Reader K) : e.HasValue v q.atPoint (e.value v q.atPoint) := by
  obtain ⟨C, t⟩ := h.tame u q (isCompact_singleton (x := 1))
  simpa using (t 1 rfl).hasValue 0

theorem Presents.act_value (h : Presents S) (u : e.Under v) (q : Reader K) (g : 𝔾) :
    v.act g (e.value v q.atPoint) = e.value v (q.translate g.1⁻¹).atPoint := by
  rw [← ((h.hasValue u q).act g).value_eq]; exact congrArg _ (funext (q.atPoint_smul g))

end SteinbergRankThree.Coordinates
