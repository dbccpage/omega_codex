import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.AdelicLift
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.HeckeOperators

noncomputable section
namespace Automorphic.Example
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Function Rat.HeightOneSpectrum
open GaussianFoundations.Ideles hiding real level continuous_real
open Maass.Automorphic.Lift (heckeSum)
open scoped AdeleRing MatrixGroups UpperHalfPlane

section
variable {k : Type} [Field k]

def row (x : Option k) : Matrix (Fin 2) (Fin 2) k := x.elim !![0, 0; 0, 1] fun b => !![1, b; 0, 0]

def column (y : Option k) : Matrix (Fin 2) (Fin 2) k := y.elim !![1, 0; 0, 0] fun b => !![0, b; 0, 1]

theorem exists_pairing {M : Matrix (Fin 2) (Fin 2) k} (h : M.det ≠ 0) : ∃ e : Option k → Option k, Injective e ∧ ∀ y, row (e y) * M * column y = 0 := by
  let r (x : Option k) (s t : k) := x.elim t (s + · * t)
  let c (y : Option k) (i) := y.elim (M i 0) (M i 0 * · + M i 1)
  have (s t : k) : ∃ x, r x s t = 0 := by
    by_cases z : t = 0
    exacts [⟨none, z⟩, ⟨some (-s / t), by simp [r, z]⟩]
  choose e z using fun y => this (c y 0) (c y 1)
  rw [Matrix.det_fin_two] at h
  refine ⟨e, fun y y' q => ?_, fun y => ?_⟩ <;> have a := z y
  · have b := z y'
    rw [q] at a; clear q z
    generalize e y' = x at a b
    cases x <;> cases y <;> cases y' <;> simp only [r, c, Option.elim] at a b <;> grind
  · clear z; generalize e y = x at a
    rw [M.eta_fin_two]
    cases x <;> cases y <;> simp [r, c, row, column, ← Matrix.ext_iff] at a ⊢ <;> linear_combination a

end

def digit {F : Type} [Field F] [NumberField F] (v : Place F) : 𝓞 F →+* v.adicCompletion F := algebraMap ..

theorem tower {F : Type} [Field F] [NumberField F] (v : Place F) (x : 𝓞 F) : digit v x = algebraMap F _ x := IsScalarTower.algebraMap_apply ..

variable (v : Place ℚ)

theorem pnorm_rat : pnorm v = primesEquiv v := by
  rw [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr ((Ideal.quotientEquiv _ _ (Rat.IsIntegralClosure.intEquiv _) (span_natGenerator v)).trans
    (Int.quotientSpanNatEquivZMod _)).toEquiv).trans (Nat.card_zmod _)

theorem prime_pnorm : (pnorm v).Prime := pnorm_rat v ▸ (primesEquiv v).2

scoped instance instFactPrimePnormRat : Fact (pnorm v).Prime := ⟨prime_pnorm v⟩

theorem eq_span : v.asIdeal = .span {(pnorm v : 𝓞 ℚ)} := by
  have := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm, Ideal.comap_map_of_bijective _ (RingEquiv.bijective _)] at this
  rw [pnorm_rat]; exact this.symm

variable {v} {ϖ : (v.adicCompletion ℚ)ˣ}

theorem ev_self : ev v (atFin v ϖ).1 = ϖ := congrArg Units.val (fin_self ϖ)

theorem ev_other {w} (h : w ≠ v) : ev w (atFin v ϖ).1 = 1 := congrArg Units.val (fin_ne h ϖ)

theorem norm_self (h : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) : ‖ev v (atFin v ϖ).1‖ = (pnorm v : ℝ)⁻¹ := by rw [ev_self, norm_eq_zpow h, zpow_neg_one]

theorem norm_prime (h : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (w) : ‖ev w (rat (pnorm v))‖ = ‖ev w (atFin v ϖ).1‖ := by
  rw [rat, ev_algebraMap, ← map_natCast (algebraMap (𝓞 ℚ) ℚ)]
  obtain rfl | n := eq_or_ne w v
  · rw [ev_self, norm_eq_zpow h]; apply norm_eq_zpow
    rw [valued_algebraMap, w.valuation_of_algebraMap, w.intValuation_singleton (Nat.cast_ne_zero.2 (prime_pnorm w).ne_zero) (eq_span w)]
  · rw [ev_other n, norm_one]
    refine (norm_int_le w _).eq_of_not_lt fun l => n ?_
    rw [norm_int_lt_iff, ← Ideal.span_singleton_le_iff_mem, ← eq_span] at l
    exact IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top l).symm

open Classical in
theorem ev_adeleAt (x) : ev v (adeleAt v x) = x := Pi.single_eq_same (M := fun w : Place ℚ => w.adicCompletion ℚ) v x

open Classical in
theorem adeleAt_mem {x} (h : ‖x‖ ≤ 1) : adeleAt v x ∈ integral ℚ := fun w => by
  obtain rfl | n := eq_or_ne w v
  · rwa [ev_adeleAt]
  · rw [show ev w (adeleAt v x) = 0 from Pi.single_eq_of_ne (M := fun w : Place ℚ => w.adicCompletion ℚ) n x]; simp

variable (v)

theorem exists_graph : ∃ R : Subring (𝔸[ℚ] × ZMod (pnorm v)), (∀ x, x ∈ integral ℚ ↔ ∃ n, (x, n) ∈ R) ∧ ∀ x n, (x, n) ∈ R → (n = 0 ↔ ‖ev v x‖ < 1) := by
  have := Fact.mk (primesEquiv v).2
  have e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (pnorm v) :=
    ((IsLocalRing.ResidueField.mapEquiv (adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField).trans
      (ZMod.ringEquivCongr (pnorm_rat v).symm)
  let r : integral ℚ →+* v.adicCompletionIntegers ℚ := (ev v).restrict _ _ fun _ h => mem_integers.2 (h v)
  refine ⟨((integral ℚ).subtype.prod (e.toRingHom.comp ((IsLocalRing.residue _).comp r))).range, fun x => ⟨fun h => ⟨_, ⟨x, h⟩, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨n, y, k⟩; obtain ⟨rfl, -⟩ := Prod.mk.inj k; exact y.2
  · rintro x n ⟨y, k⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
    exact e.map_eq_zero_iff.trans ((IsLocalRing.residue_eq_zero_iff _).trans ((Valuation.mem_maximalIdeal_iff _ _).trans Valued.toNormedField.norm_lt_one_iff.symm))

def classical (x : Option (ZMod (pnorm v))) : GL (Fin 2) ℚ :=
  mkOfDetNeZero (x.elim !![pnorm v, 0; 0, 1] fun b => !![1, b.val; 0, pnorm v]) (by cases x <;> simp [(prime_pnorm v).ne_zero])

theorem det_classical (x) : (classical v x).1.det = pnorm v := by cases x <;> simp [classical]

theorem sum_classical (f : ℍ → ℂ) (z) : ∑ x, f (map real (map rat (classical v x)) • z) = heckeSum (pnorm v) f z := by
  have p := pnorm_pos v
  have := z.im_pos
  have e (x) := UpperHalfPlane.coe_smul_of_det_pos (g := map real (map rat (classical v x))) (by
    rw [val_det_apply, det_map, det_map, det_classical, real_rat]; exact_mod_cast p) z
  rw [Fintype.sum_option, heckeSum]
  refine congrArg₂ _ ?_ (Finset.sum_nbij' ZMod.val Nat.cast (by simp [ZMod.val_lt]) (by simp) (by simp)
    (fun _ m => ZMod.val_cast_of_lt (Finset.mem_range.1 m)) fun b _ => ?_) <;> refine congrArg f (UpperHalfPlane.ext ?_) <;>
    rw [e, Maass.Automorphic.Series.coe_pt (by positivity), ← z.re_add_im] <;>
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, classical, -ZMod.natCast_val] <;> ring

variable {v} {f : ℍ → ℂ} (modular : ∀ (s : SL(2, ℤ)) z, f (s • z) = f z) (unif : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
include modular unif

theorem lift_step {u k} (h : u ∈ reduced) {δ : GL (Fin 2) ℚ} (a : δ.1.det = pnorm v) (w : (map rat δ * u * k).1 ∈ whole) (b : k.1.det = (atFin v ϖ).1)
    (s : ∀ i j, ‖ev v ((map rat δ * u * k).1 i j)‖ < 1) : lift f (u * k) = f (map real (map rat δ) • point (u * k)) := by
  have p := pnorm_pos v
  let c : ℚˣ := .mk0 (pnorm v)⁻¹ (by simp [(prime_pnorm v).ne_zero])
  have n (w) : ‖ev w (rat c)‖ = ‖ev w (atFin v ϖ).1‖⁻¹ := by rw [← norm_prime unif, ← norm_inv]; exact congrArg _ (map_inv₀ ((ev w).comp rat) _)
  have m : map rat (scalar _ c) * (map rat δ * u * k) ∈ reduced := by
    have d : (map rat (scalar _ c) * (map rat δ * u * k)).1.det = rat c ^ 2 * (rat (pnorm v) * u.1.det * (atFin v ϖ).1) := by
      simp only [Units.val_mul, Matrix.det_mul, det_map, a, b]; congr 1; simp
    refine reduced_of_det (mem_whole.2 fun i j x => ?_) (fun x => ?_) ?_
    · rw [map_scalar, Units.val_mul, coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul, map_mul, norm_mul]
      refine (congrArg (· * _) (n x)).trans_le ((inv_mul_le_one₀ (norm_ev_pos ..)).2 ?_)
      obtain rfl | e := eq_or_ne x v
      · rw [norm_self unif]; exact norm_lt_one_iff.1 (s i j)
      · rw [ev_other e, norm_one]; exact w i j x
    · have := norm_ev_pos x (atFin v ϖ)
      rw [d]; simp only [map_mul, map_pow, norm_mul, norm_pow, n, norm_prime unif, norm_det h]; field_simp
    · have := (mem_reduced.1 h).2.2
      rw [d]; simp only [map_mul, map_pow, real_rat, real_congr (x := (atFin v ϖ).1) (y := 1) rfl, map_one, c, Units.val_mk0]
      push_cast; positivity
  rw [← lift_left modular δ, ← lift_left modular (scalar _ c), ← mul_assoc _ u, lift_reduced modular m, point_mul, map_scalar, map_scalar,
    UpperHalfPlane.glScalar_smul, mul_assoc, point_mul]

theorem lift_hecke {u} (h : u ∈ reduced) :
    ∑ᶠ b : 𝓞 ℚ ⧸ v.asIdeal, lift f (u * upperRightHom (adeleAt v (digit v b.out)) * diagonalGL (atFin v ϖ) 1) +
      lift f (u * diagonalGL 1 (atFin v ϖ)) = heckeSum (pnorm v) f (point u) := by
  obtain ⟨R, dom, zero⟩ := exists_graph v
  have := Fintype.ofFinite (𝓞 ℚ ⧸ v.asIdeal)
  obtain ⟨B, hB⟩ : ∃ B : 𝓞 ℚ ⧸ v.asIdeal → 𝔸[ℚ], ∀ b, adeleAt v (digit v b.out) = B b := ⟨_, fun _ => rfl⟩
  have small : ‖ev v (atFin v ϖ).1‖ < 1 := norm_lt_one_iff.2 (norm_self unif).le
  obtain ⟨n, π0⟩ := (dom (atFin v ϖ).1).1 fun w => (eq_or_ne w v).elim (by rintro rfl; exact small.le) fun n => by rw [ev_other n, norm_one]
  obtain rfl := (zero _ _ π0).2 small
  choose M m using fun i j => (dom _).1 ((mem_reduced.1 h).1 i j)
  choose ρ r using fun b => (dom (B b)).1 (hB b ▸ adeleAt_mem (by rw [tower]; exact norm_int_le v b.out))
  have inj : Injective ρ := fun a b e => by
    have := (zero (B a - B b) _ (sub_mem (r a) (r b))).1 (sub_eq_zero.2 e)
    rw [map_sub, ← hB, ← hB, ev_adeleAt, ev_adeleAt, ← map_sub, tower] at this
    simpa using Ideal.Quotient.eq.2 ((norm_int_lt_iff v _).1 this)
  obtain ⟨e, i, z⟩ := exists_pairing (M := .of M) fun e => (norm_det h v).not_lt (by
    rw [Matrix.det_fin_two] at e ⊢; exact (zero _ _ (sub_mem (mul_mem (m 0 0) (m 1 1)) (mul_mem (m 0 1) (m 1 0)))).1 e)
  have mul {a b : GL (Fin 2) 𝔸[ℚ]} {A B : Matrix _ _ _} (p : ∀ i j, (a i j, A i j) ∈ R) (q : ∀ i j, (b i j, B i j) ∈ R) (i j) : ((a * b) i j, (A * B) i j) ∈ R := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; exact add_mem (mul_mem (p i 0) (q 0 j)) (mul_mem (p i 1) (q 1 j))
  have step {k δ} := lift_step modular unif (k := k) (δ := δ) h
  have π1 : real (atFin v ϖ).1 = 1 := (real_congr (by rfl)).trans (map_one _)
  have B0 (b) : real (B b) = 0 := (real_congr (by rw [← hB]; rfl)).trans (map_zero _)
  generalize atFin v ϖ = π at π0 π1 step ⊢
  let H (y : Option (𝓞 ℚ ⧸ v.asIdeal)) := y.elim (diagonalGL 1 π) fun b => upperRightHom (B b) * diagonalGL π 1
  rw [← sum_classical, ← Fintype.sum_bijective _ ((i.comp (Option.map_injective inj)).bijective_of_nat_card_le (by
    rw [Finite.card_option, Finite.card_option, Nat.card_zmod]; rfl)) (fun y => lift f (u * H y)) _ fun y => ?_]
  · simp only [Fintype.sum_option, finsum_eq_sum_of_fintype, hB, H, Option.elim, mul_assoc, add_comm]
  have nat (n : ℕ) : ((n : 𝔸[ℚ]), (n : ZMod (pnorm v))) ∈ R := natCast_mem R n
  obtain ⟨n0, n1, np⟩ : (0, 0) ∈ R ∧ (1, 1) ∈ R ∧ ((pnorm v : 𝔸[ℚ]), 0) ∈ R := ⟨zero_mem R, one_mem R, by simpa using nat (pnorm v)⟩
  have a (x) : ∀ i j, (map rat (classical v x) i j, row x i j) ∈ R := by
    cases x <;> simp [classical, row, n0, n1, np, -ZMod.natCast_val]
    next b => simpa only [ZMod.natCast_zmod_val] using nat b.val
  have k := mul (mul (a (e (y.map ρ))) (B := .of M) m) (b := H y) (B := column (y.map ρ)) (by cases y <;> simp [H, column, diagonalGL, n0, n1, π0, r])
  rw [z] at k
  rw [step (det_classical ..) (mem_whole.2 fun i j => (dom _).2 ⟨_, k i j⟩) (by cases y <;> simp [H, diagonalGL]) fun i j => (zero _ _ (k i j)).1 rfl,
    point, map_mul, show map real (H y) = 1 by ext i j; cases y <;> fin_cases i <;> fin_cases j <;> simp [H, diagonalGL, Matrix.mul_apply, π1, B0], mul_one]
  rfl

end Automorphic.Example
