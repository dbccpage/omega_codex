import Gln.Results.Clauses.AutomorphicForms.MaassForms.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.MaassForms.HeckeOperators
import Gln.Results.Clauses.AutomorphicForms.Newforms.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.ClassicalForms (IsInverseEulerSeries)
open GeneralLinearForms.MainStatements₂.Least2 (Eigenspace Space Tied)
open Quarter (maassHecke)

theorem exists_smul (z : ℍ) : ∃ g : GL (Fin 2) ℝ, g • UpperHalfPlane.I = z :=
  (MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z).elim fun g h => ⟨Matrix.SpecialLinearGroup.mapGL ℝ g, h⟩

theorem lift_injective : Function.Injective lift := fun _ _ h => funext fun z => (exists_smul z).elim fun g e => e ▸ congrFun h g

theorem ser_one {c β} (h : IsInverseEulerSeries c β) : c 1 = β.sum := by
  have key : PowerSeries.constantCoeff (β.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod = 1 ∧
      PowerSeries.coeff 1 (β.map fun z => 1 - PowerSeries.C z * PowerSeries.X).prod = -β.sum := by
    clear h
    induction β using Multiset.induction_on with
    | empty => simp [PowerSeries.coeff_one]
    | cons z β ih => simp [PowerSeries.coeff_one_mul, PowerSeries.coeff_one, ih.1, ih.2, add_comm]
  have a := congrArg PowerSeries.constantCoeff h
  have b := congrArg (PowerSeries.coeff 1) h
  rw [map_mul, key.1, mul_one, map_one] at a
  rw [PowerSeries.coeff_one_mul, key.1, key.2, a] at b
  simpa [PowerSeries.coeff_one, add_neg_eq_zero] using b

theorem two_sum (t d : ℂ) : (two t d).sum = t ∧ (two t d).prod = d ∧ (two t d).card = 2 := by
  obtain ⟨x, y, rfl, rfl, e⟩ := Newform.two_eq t d
  simp [e]

theorem exists_place {p : ℕ} (hp : p.Prime) : ∃ v : RamanujanSelberg.Pl ℚ, nm v = p :=
  have h := Newform.span_prime (.refl ℚ) hp
  ⟨⟨_, h.1.isPrime, h.2.1⟩, h.2.2⟩

theorem mem_cyclotomic {M : ℕ} (pos : 0 < M) {z : ℂ} (h : z ^ M = 1) : z ∈ cyclotomicIntegers M := by
  have := NeZero.of_pos pos
  obtain ⟨i, -, rfl⟩ := (isPrimitiveRoot_exp M pos.ne').eq_pow_of_pow_eq_one h
  exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ _) i

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ}

theorem apply_ne_zero {p : ℕ} (hp : p.Prime) : χ p ≠ 0 ↔ ¬p ∣ N := by
  rw [← hp.coprime_iff_not_dvd, ← Nat.isCoprime_iff_coprime, ← χ.apply_ne_zero_iff, Int.cast_natCast]

theorem roots_eq (b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (h : ¬p ∣ N) : roots χ b p = two (b p) (χ p) :=
  Multiset.filter_eq_self.2 fun _ m e => (apply_ne_zero hp).2 h ((two_sum (b p) _).2.1.symm.trans (Multiset.prod_eq_zero (e ▸ m)))

theorem hecke_one : maassHecke χ 1 f = f := funext fun z => by simp [maassHecke]

theorem hecke_smul (n : ℕ) (c : ℂ) : maassHecke χ n (c • f) = c • maassHecke χ n f := funext fun z => by
  simp only [maassHecke, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem hecke_div {p : ℕ} (hp : p.Prime) (t : ℝ) (z : ℍ) :
    hecke (.maass t) χ f p z = (χ p * f (ofComplex (p * z)) + ∑ b ∈ .range p, f (ofComplex ((z + b) / p))) / √p := by
  rw [hecke_eq χ f hp, maassHecke, Nat.sum_divisorsAntidiagonal fun a d => χ a * ∑ b ∈ Finset.range d, f (ofComplex ((a * (z : ℂ) + b) / d)), hp.sum_divisors,
    Nat.div_self hp.pos, Nat.div_one, div_eq_inv_mul]
  simp

theorem tied_roots (O : Foundations ℚ) {l ρ} (h : Tied χ l (lift f) ρ) (v : RamanujanSelberg.Pl ℚ) (no : ¬nm v ∣ N) {c : ℂ} (e : maassHecke χ (nm v) f = c • f) :
    ρ.conductor v = 0 ∧ ρ.roots v = two c (χ (nm v)) := by
  have hp := (Newform.nm_prime_and_mem_asIdeal (.refl ℚ) v).1
  have z : ρ.conductor v = 0 := Nat.le_zero.1 ((h.conductor (nm v) v rfl).trans_eq (Nat.factorization_eq_zero_of_not_dvd no))
  obtain ⟨_, -, card, -⟩ := ((O.invariants ρ).satake v _).2 ⟨z, rfl⟩
  obtain ⟨prod, u, ser, hu⟩ := h.hecke (nm v) v rfl no
  have sum := (hu 1 c (by
    rw [pow_one]
    exact ⟨hp.ne_zero, hp.coprime_iff_not_dvd.2 no, fun g => by rw [heckeOperator_lift, e]; rfl⟩)).trans (ser_one ser)
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 (card.trans h.rank)
  refine ⟨z, ?_⟩
  rw [sum, ← prod, hxy, two, ← Polynomial.roots_multiset_prod_X_sub_C {x, y}]
  congr 1
  rw [Polynomial.roots_multiset_prod_X_sub_C]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, map_add, map_mul]
  ring

theorem quarter_eq : 1 / 4 + ((0 : ℝ) : ℂ) ^ 2 = 1 / 4 := by simp

variable (R : GeneralLinearForms.MainStatements₂.Result) (F : UnconditionalComplements)
include R F

theorem wordings (l : St_laplacian) (s : St_spaces) (x : St_expansion) (r : St_relation) (pos : 0 < N) : DefinitionsAgree χ := by
  obtain ⟨up, down⟩ := s l F.classical N pos χ
  have alg (μ f) : FiniteCoverTheory.Statement.IsMaassForm χ μ f ↔ IsMaassForm χ μ f := ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩
  have bot : ((Least2.bottom 1 : ℝ) : ℂ) = 1 / 4 := by norm_num [Least2.bottom]
  have space : Eigenspace 1 χ (1 / 4) = Space 1 χ {0, 0} := bot ▸ (F.least.least 1 one_pos).space N χ
  have up0 (f) (h : IsMaassForm χ (1 / 4) f) : lift f ∈ Eigenspace 1 χ (1 / 4) := quarter_eq ▸ up 0 f (quarter_eq.symm ▸ h)
  have ne {f} (h : f ≠ 0) : lift f ≠ 0 := fun z => h (lift_injective z)
  have ex (t f) := (x t).2 F.classical.newforms.atkinLehner N pos χ f
  refine ⟨alg, fun f => ⟨fun h => ⟨h.1, fun z => (h.5 z).trans (by ring), h.2, fun γ => ⟨0, ?_⟩, h.4⟩, fun h => ⟨h.1, h.3, ?_, h.5, fun z => (h.2 z).trans (by ring)⟩⟩, up, down,
    fun f => ⟨⟨fun h => (down _ _ (space.ge h)).2 f rfl, fun h => space.le (up0 f h)⟩, fun l => ⟨fun h => ?_, ?_⟩⟩,
    fun f n => ⟨heckeOperator_lift χ f n, hecke_eq χ f, fun _ => heckeAction_lift χ f n⟩, fun f a => ⟨fun μ => ⟨fun h => ?_, ?_⟩, fun t => ?_⟩,
    fun t f h f0 => (ex t f h).imp fun c hc => ⟨hc, fun c' hc' => ((x t).1 f c hc).1 f0 f _ _ hc' hc⟩,
    fun t f p n h hp => (ex t f h).elim fun c hc => (r x t N χ f).1 c p n hc hp⟩
  · obtain ⟨C, hC⟩ := h.3
    exact Asymptotics.IsBigO.of_bound C (.of_forall fun z => by simpa using hC _)
  · rcases up0 f h with z | ⟨⟨-, -, c, -⟩, -⟩
    · exact ⟨0, fun w => by simp [show f = 0 from lift_injective z]⟩
    · exact c.bdd.imp fun C hC z => (exists_smul z).elim fun g e => e ▸ hC g
  · obtain rfl := ((F.least.least 1 one_pos).attached N χ l _ h.1 (bot.symm ▸ h.2)).1
    exact ⟨rfl, fun z => h.1.2.1.2.2.1.ne (z ▸ rfl), (down _ _ (space.ge (.inr h.1))).2 f rfl⟩
  · rintro ⟨rfl, f0, h⟩
    exact ⟨(space.le (up0 f h)).resolve_left (ne f0), ((up0 f h).resolve_left (ne f0)).1.2.2.2⟩
  · have eig (t p) (hp : p.Prime) (no) : hecke (.maass t) χ f p = a p • f := funext fun z => (hecke_div hp t z).trans (h.hecke p hp no z)
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self (1 / 4 - μ)
    obtain rfl : μ = 1 / 4 - u ^ 2 := by linear_combination -hu
    obtain ⟨y, e, le⟩ := (R.maass.2 2 N _).2 _ (F.classical.dictionary.maass N pos χ u f a ((alg _ _).1 h.1) h.2 (eig 0)).2.2.1
    have : 1 / 4 - u ^ 2 = 1 / 4 + (√(y - 1 / 4) : ℂ) ^ 2 := by
      rw [e, ← ofReal_pow, Real.sq_sqrt (by norm_num at le; linarith)]
      push_cast
      ring
    exact ⟨_, this, pos, show IsMaassForm _ _ _ from this ▸ (alg _ _).1 h.1, h.2, eig _⟩
  · rintro ⟨t, rfl, h⟩
    exact ⟨(alg _ _).2 h.form, h.ne, fun p hp no z => (hecke_div hp t z).symm.trans (congrFun (h.eigen p hp no) z)⟩
  · have e : 1 / 4 - (t * I) ^ 2 = 1 / 4 + (t : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
    refine ⟨fun h => (F.classical.dictionary.maass N pos χ _ f a (e.symm ▸ (h.form : IsMaassForm _ _ _)) h.ne h.eigen).2,
      fun h => ⟨pos, (down _ _ (.inr ⟨e ▸ h.2.1, h.1.2.2⟩)).2 f rfl, fun z => h.2.1.2.2.1.ne (z ▸ rfl), fun p hp no => ?_⟩⟩
    obtain ⟨c, eig, ser⟩ := h.2.2 p hp no
    have := (eig 1).2.2
    rw [pow_one, heckeOperator_lift, ser_one ser, (two_sum _ _).1] at this
    rw [hecke_eq χ f hp]
    exact lift_injective (funext this)

theorem eigenvalues (w : DefinitionsAgree χ) : Eigenvalues χ := fun f h f0 => by
  obtain ⟨a, b⟩ := ((w.zero f).2 _).2 ⟨rfl, f0, h⟩
  obtain ⟨ρ, r, tied, att, -⟩ := F.least.quarter N χ _ _ a b
  obtain ⟨M, pos, hM⟩ := att.roots
  have mem (v) : ∀ z ∈ ρ.roots v, z ∈ cyclotomicIntegers M := fun z m => mem_cyclotomic pos (hM v z m).1
  have prime (p : ℕ) (c : ℂ) (hp : p.Prime) (e : maassHecke χ p f = c • f) :
      (c ∈ cyclotomicIntegers M ∧ (p ∣ N → c = 0 ∨ c ^ M = 1)) ∧ χ p ∈ cyclotomicIntegers M := by
    obtain ⟨v, rfl⟩ := exists_place hp
    by_cases d : nm v ∣ N
    · have := (tied.level (nm v) v c rfl d fun g => by rw [heckeOperator_lift, e]; rfl).imp_right fun m => (hM v c m).1
      exact ⟨⟨this.elim (fun z => z ▸ zero_mem _) (mem_cyclotomic pos), fun _ => this⟩, (not_not.1 fun z => (apply_ne_zero hp).1 z d : χ (nm v) = 0).symm ▸ zero_mem _⟩
    · have := mem v
      rw [(tied_roots (R.fields ℚ).foundations tied v d e).2] at this
      exact ⟨⟨(two_sum c _).1 ▸ multiset_sum_mem _ this, fun z => (d z).elim⟩, (two_sum c (χ (nm v))).2.1 ▸ multiset_prod_mem _ this⟩
  refine ⟨M, pos, fun p c hp e => (prime p c hp e).1, fun a ha n => ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro n0
  rcases eq_or_ne n 1 with rfl | n1
  · rw [smul_left_injective ℂ f0 ((ha 1 n0).symm.trans (hecke_one.trans (one_smul ℂ f).symm))]
    exact one_mem _
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd n1
  have m0 := Nat.pos_of_mul_pos_left n0
  have lt : m < p * m := lt_mul_of_one_lt_left m0 hp.one_lt
  have P := prime p _ hp (ha p hp.pos)
  have rel := w.relation 0 f p m (quarter_eq.symm ▸ h) hp
  rw [ha m m0, hecke_smul, ha p hp.pos, ha _ n0, smul_smul] at rel
  split_ifs at rel with d
  · have q0 := Nat.div_pos (Nat.le_of_dvd m0 d) hp.pos
    rw [ha _ q0, smul_smul, ← add_smul] at rel
    rw [eq_sub_of_add_eq (smul_left_injective ℂ f0 rel).symm]
    exact sub_mem (mul_mem (ih m lt m0) P.1.1) (mul_mem P.2 (ih _ ((Nat.div_le_self _ _).trans_lt lt) q0))
  · rw [← smul_left_injective ℂ f0 (rel.trans (add_zero _))]
    exact mul_mem (ih m lt m0) P.1.1

theorem coefficients (x : St_expansion) (r : St_relation) (s : St_series) (w : DefinitionsAgree χ) {t b e η} (h : Normal (.maass t) χ f b e η) : Coefficients χ t f b e := by
  obtain ⟨eig, four, prod⟩ := (r x t N χ f).2 b e η h fun p hp => hecke_eq χ f hp t ▸ h.all p hp
  have b0 : b 0 = 0 := h.coeff.2.elim fun c hc => by simp [hc.2 0]
  obtain ⟨bound, euler⟩ := s N χ b b0 h.coeff.1 prod fun p hp => by
    obtain ⟨ρ, att, -⟩ := F.classical.correspondence.forth _ N χ f b e η h
    obtain ⟨v, rfl⟩ := exists_place hp
    have le (z) (m : z ∈ two (b (nm v)) (χ (nm v))) : ‖z‖ ≤ 1 := by
      by_cases z0 : z = 0
      · simp [z0]
      obtain ⟨k, hk⟩ := ((R.fields ℚ).ramanujan.1 ρ).finite v z ((att.finite v).1.symm ▸ Multiset.mem_filter.2 ⟨m, z0⟩)
      exact hk.trans_le (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hp.pos) (by rw [neg_div, neg_nonpos]; positivity))
    obtain ⟨x, y, a, b, c⟩ := Newform.two_eq (b (nm v)) (χ (nm v))
    exact ⟨x, y, le x (by simp [c]), le y (by simp [c]), a, b⟩
  refine ⟨eig, four, prod, bound, euler, ?_⟩
  rintro rfl
  obtain ⟨M, pos, -, all⟩ := eigenvalues R F w f (quarter_eq ▸ (h.form : IsMaassForm _ _ _)) h.ne
  exact ⟨M, pos, fun n => n.eq_zero_or_pos.elim (fun z => by rw [z, b0]; exact zero_mem _) (all b (fun n _ => eig n) n)⟩

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
