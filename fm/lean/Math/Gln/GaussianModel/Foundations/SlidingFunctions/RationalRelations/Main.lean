import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Conjugates
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.CoefficientModule
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.SixExponentials

namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Systems Filter Matrix Function Set Module

theorem exists_int_eq {α : ℂ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (h : ∃ᶠ p : ℕ in atTop, p.Prime ∧ (α * Real.log p).exp ∈ E) :
    ∃ j : ℤ, α = j := by
  obtain ⟨p, mono, h⟩ := extraction_of_frequently_atTop h
  choose prime mem using h
  have int {z} (m : z ∈ E) : IsIntegral ℚ z := (IsIntegral.of_finite ℚ (⟨z, m⟩ : E)).map E.val
  have exp (i) : (Real.log (p i) : ℂ).exp = p i := mod_cast Real.exp_log (Nat.cast_pos.2 (prime i).pos)
  obtain ⟨q, rfl⟩ : ∃ q : ℚ, q = α := by
    by_contra! n
    exact Classic.six_exponentials (((LinearIndependent.pair_iff' (K := ℚ) (y := α) one_ne_zero).2 (by simpa)).restrict_scalars' ℕ)
      (Classic.independent_log (mono.injective.comp Fin.val_injective) fun _ => prime _)
      (Fin.forall_fin_two.2 ⟨fun j => by simpa only [cons_val_zero, one_mul, Function.comp, exp] using isAlgebraic_natCast _, fun j => (int (mem j)).isAlgebraic⟩)
  let w (i) : E := ⟨_, mem i⟩
  have w0 (i) : (w i).1 ≠ 0 := Complex.exp_ne_zero _
  have pow (i) : (w i).1 ^ q.den = p i ^ q.num := by
    rw [← exp, ← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← mul_assoc]; congr; exact mod_cast q.den_mul_eq_num
  have : NumberField E := {}
  obtain ⟨i, j, n, e⟩ := (Finite.pi' fun _ : E →+* ℂ => (Polynomial.nthRoots q.den (1 : ℂ)).finite_toSet).exists_lt_map_eq_of_forall_mem
    (f := fun i (φ : E →+* ℂ) => φ (w i) / w i) fun i => by
      refine fun φ => (Polynomial.mem_nthRoots q.pos).2 ?_
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (w0 i)), ← map_pow, pow, show w i ^ q.den = p i ^ q.num from (algebraMap E ℂ).injective (by
        rw [map_zpow₀]; exact pow i), map_zpow₀, map_natCast]
  obtain ⟨r, hr : (r : ℂ) = (w i).1 / (w j).1⟩ := mem_bot_of_fixed (int (div_mem (w i).2 (w j).2)) fun τ => by
    have e : τ (w i) / w i = τ (w j) / w j := congrFun e (τ.toRingHom.comp (algebraMap E ℂ))
    rw [map_div₀, div_eq_div_iff (by simpa using w0 j) (w0 j), (div_eq_div_iff (w0 i) (w0 j)).1 e, mul_comm]
  have e : r ^ q.den = (p i / p j) ^ q.num := Rat.cast_injective (α := ℂ) (by push_cast; rw [hr, div_pow, pow, pow, div_zpow])
  have _ (i : ℕ) := Fact.mk (prime i)
  replace e := congrArg (padicValRat (p i)) e
  rw [padicValRat.pow, padicValRat.zpow, padicValRat.div (NeZero.ne _) (NeZero.ne _), padicValRat.self (prime i).one_lt, padicValRat.of_nat,
    padicValNat_primes (mono n).ne] at e
  refine ⟨padicValRat (p i) r, ?_⟩
  rw [Rat.cast_def, div_eq_iff (by simp)]; norm_cast; push_cast at e; linarith

variable [Calculus] [IntegerFacts] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι : ℚ_[ℓ] →+* ℂ}
  {M : Coefs ℓ}

omit [IntegerFacts] in
theorem exists_orbit_repr (o : M.IsModuleOfSystem S) (j) : ∃ b : Orbit M, b.i = 0 ∧ ∀ a, (basis S ι).repr a j = a ⬝ᵥ tr S ι b.σ :=
  have ⟨p, σ, g, f, r⟩ := basis_spec j; ⟨⟨⟨p, g.prime⟩, σ, (Links.coefs_good o).2 g, f, 0, 1⟩, rfl, by simpa [Orbit.σ]⟩

theorem finrank_forms [Rationality ℓ] {𝔠} (t : Typed M 𝔠) (one : 𝔠 0 = 1) :
    Module.rank ℚ (Submodule.span ℚ (range fun b : Orbit M => 𝔠 b.i * tr S ι b.σ)) = Fintype.card (MotiveIndex S ι) := by
  classical
  choose o z r using exists_orbit_repr (ι := ι) t.of
  have i : LinearIndependent ℚ fun j => tr S ι (o j).σ := Fintype.linearIndependent_iff.2 fun q e j => by
    have := congr(basis S ι j ⬝ᵥ $e)
    simp only [dotProduct_sum, dotProduct_smul, ← r] at this
    simpa [Finsupp.single_apply] using this
  refine .trans (congrArg (fun V : Submodule ℚ _ => Module.rank ℚ V) (Submodule.span_eq_span (range_subset_iff.2 fun b => ?_)
    (range_subset_iff.2 fun j => Submodule.subset_span ⟨o j, by simp [z, one]⟩))) (rank_eq_card_basis (.span i))
  choose q e using fun j => t.mul_mem (repr_mem (basis_mem j)) b.i _ (b.frobPow t.of)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨q, (dotProductEquiv ℂ _).injective ((basis S ι).ext fun j => ?_)⟩
  simp only [dotProductEquiv_apply_apply, dotProduct_comm _ (basis S ι j), dotProduct_sum, dotProduct_smul, ← r]
  simpa [Finsupp.single_apply, dotProduct, mul_left_comm, mul_assoc] using e j

variable {L : Lin} [World L] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) (c : Lead R)
  [Averaging L]

section
variable (box : ∀ M : Coefs ℓ, M.Integral → ∀ B : Frame M, Box T c B)
include box

omit [IntegerFacts] in
theorem rationality : Rationality ℓ := ⟨fun {M} _ i => have ⟨B⟩ := Frame.nonempty M; have := box M i B; rational_class T c B⟩

variable {S : System ⊥ ℓ} {α : ℂ} (ι) (o : M.IsModuleOfSystem S) (t : M.t = 0) (re : T.Slide c M fun _ ζ => (α * Z.pos ζ).exp.re)
  (im : T.Slide c M fun _ ζ => (α * Z.pos ζ).exp.im)

include o t re im in
theorem exists_class : ∃ (a : MotiveIndex S ι → ℂ) (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E ∧ ∀ b : Orbit M, a ⬝ᵥ tr S ι b.σ = b.pow α ∧ b.pow α ∈ E := by
  have := rationality T c box
  obtain ⟨B⟩ := Frame.nonempty M
  have := box M (IntegerFacts.integral o t) B
  obtain ⟨alg, lin⟩ := rational_pow T c B re im
  choose b _ r using exists_orbit_repr (ι := ι) o
  have key (b' : Orbit M) : ∑ j, (b j).pow α * basis S ι j ⬝ᵥ tr S ι b'.σ = b'.pow α := eval_apply_injective ℚ <| LinearMap.ext fun φ => by
    obtain ⟨y, h⟩ := lin φ
    replace h (b : Orbit M) : fn M 0 y b.σ = φ (b.pow α) := h {b with i := 0}
    obtain ⟨a, is⟩ := exists_central_of_orbits (ι := ι) (x := y) o fun b _ =>
      ⟨by simp, fun g _ => by rw [h, Orbit.σ, ← conj_pow]; exact h {b with F := _, frob := b.frob.conj g}⟩
    have e (b : Orbit M) : φ (b.pow α) = a ⬝ᵥ tr S ι b.σ := by rw [← is, h, map_ratCast]
    refine Rat.cast_injective (.trans ?_ (e b').symm)
    rw [Dual.eval_apply, map_sum, Rat.cast_sum, ← (basis S ι).sum_repr a, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨q, hq : (q : ℂ) = _⟩ := basis_mem j _ (b'.frobPow o)
    rw [smul_dotProduct, ← hq, r, ← e, mul_comm, ← Rat.smul_def, map_smul]; simp [mul_comm]
  refine ⟨∑ j, (b j).pow α • basis S ι j, .adjoin ℚ (range fun j => (b j).pow α),
    IntermediateField.finiteDimensional_adjoin (forall_mem_range.2 fun _ => (alg _).isIntegral), fun b' => ?_⟩
  rw [← key]
  exact ⟨by simp [sum_dotProduct], sum_mem fun j _ => mul_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
    (bot_le (α := IntermediateField ℚ ℂ) (basis_mem j _ (b'.frobPow o)))⟩

include o t re im in
theorem finrank_vectors : Module.rank ℚ (Submodule.span ℚ (range fun b : Orbit M => (tr S ι b.σ, b.pow α))) = Fintype.card (MotiveIndex S ι) := by
  have := rationality T c box
  obtain ⟨a, _, _, h⟩ := exists_class ι T c box o t re im
  refine .trans ?_ ((rank_map_eq (f := LinearMap.id.prod (dotProductBilin ℚ ℚ a)) (fun _ _ => congrArg Prod.fst) _).trans
    (finrank_forms (typed_one o t) rfl))
  rw [Submodule.map_span, ← range_comp]
  exact congrArg (fun f => Module.rank ℚ (Submodule.span ℚ (range f))) (funext fun b => by simp [(h b).1])

theorem tate : Tate T c := ⟨fun {S M α} ι o t re im => by
  obtain ⟨a, E, _, h⟩ := exists_class ι T c box o t re im
  replace h {p σ} (g : S.Good p) (f : IsFrobenius p σ) := h ⟨⟨p, g.prime⟩, σ, (Links.coefs_good o).2 g, f.mod, 0, 1⟩
  simp only [Orbit.pow, Orbit.σ, pow_one] at h
  have good := Links.eventually_good (S := S)
  obtain ⟨j, rfl⟩ := exists_int_eq (((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually good).mono fun p ⟨prime, g⟩ =>
    ⟨prime, (h (g prime) (exists_isFrobenius prime).choose_spec).2⟩)
  have χ := (Operations.cyclo (ι := ι)).mem_adic
  have split {z : ℂ} (n : z ≠ 0) : z ^ j.toNat = z ^ j * z ^ (-j).toNat := by simp only [← zpow_natCast, ← zpow_add₀ n]; congr 1; omega
  have e := eq_of_adic (pow_mem χ j.toNat) (mul_mem (tr_adic a) (pow_mem χ (-j).toNat)) <| (usual_of_eventually good).mono fun p g σ f => by
    simp only [Pi.mul_apply, Pi.pow_apply, split cyclo_ne_zero, (h g f).1, Complex.exp_int_mul]
    simp [Operations.cyclo_frob g.prime g.ne f.mod, Complex.exp_log, g.prime.ne_zero]
  refine ⟨j, rfl, IntermediateField.fixingSubgroup_bot (F := ℚ) (E := Qbar) ▸ (Characters.mem_pieces_iff (S.isChar ι) le_top).2 ⟨?_, ?_⟩⟩
  · convert isIrr_hom (cycloPow ι j); ext; simp
  · suffices cyclo ι ^ j = (a ⬝ᵥ tr S ι ·) from this ▸ (mem_inf a).1
    ext σ
    exact mul_right_cancel₀ (pow_ne_zero _ cyclo_ne_zero) ((split cyclo_ne_zero).symm.trans (congrFun e σ))⟩

end

theorem main (box : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ (R : Digits L ℓ) (c : Lead R), ∀ M : Coefs ℓ, M.Integral → ∀ B : Frame M, Box T c B) : Relations :=
  ⟨fun {_ _ ℓ _} S ι => have ⟨_, c, b⟩ := box ℓ; have := rationality T c b; hasRelations S ι⟩

end GaussianFoundations.SlidingFunctions.Relations
