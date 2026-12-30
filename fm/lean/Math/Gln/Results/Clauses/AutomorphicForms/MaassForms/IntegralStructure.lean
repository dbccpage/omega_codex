import Gln.Results.Clauses.AutomorphicForms.MaassForms.ComplementsStatement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Newforms
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Spaces
import Gln.Results.Clauses.AutomorphicForms.MaassForms.FourierExpansion

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Complex Filter
open UpperHalfPlane hiding I

noncomputable section
namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.MainStatements₂.Least2 (Eigenspace Space Part IsSystem Data Det)
open Quarter (maassHecke)
open Expansion

namespace Integral

theorem root_mem {M : ℕ} (pos : 0 < M) {z : ℂ} (h : z ^ M = 1) : z ∈ cyclotomicIntegers M := by
  have := NeZero.of_pos pos
  obtain ⟨i, -, rfl⟩ := (isPrimitiveRoot_exp M pos.ne').eq_pow_of_pow_eq_one h
  exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ _) i

theorem mono {M L : ℕ} (pos : 0 < L) (h : M ∣ L) : cyclotomicIntegers M ≤ cyclotomicIntegers L :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (root_mem pos (((isPrimitiveRoot_exp M (Nat.pos_of_dvd_of_pos h pos).ne').pow_eq_one_iff_dvd L).2 h)))

theorem sqrtNat_mul (m n : ℕ) : rt (m * n) = rt m * rt n := by
  rw [← ofReal_mul, ← Real.sqrt_mul m.cast_nonneg, ← Nat.cast_mul]

theorem rt_mul_self (n : ℕ) : rt n * rt n = n := by rw [← ofReal_mul, Real.mul_self_sqrt n.cast_nonneg, ofReal_natCast]

theorem rt_ne_zero₂ {n : ℕ} (h : n ≠ 0) : rt n ≠ 0 := left_ne_zero_of_mul ((rt_mul_self n).trans_ne (Nat.cast_ne_zero.2 h))

theorem rt_natAbs_mul_inv_mul {a d : ℕ} (ha : a ≠ 0) (hd : d ≠ 0) {k : ℤ} (h : (a : ℤ) ∣ k) : rt k.natAbs * (rt (a * d))⁻¹ * d = rt (d * (k / a)).natAbs := by
  obtain ⟨j, rfl⟩ := h
  rw [Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.2 ha), Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, sqrtNat_mul, sqrtNat_mul, sqrtNat_mul]
  have s := rt_mul_self d
  have x := rt_ne_zero₂ ha
  have y := rt_ne_zero₂ hd
  generalize rt a = u at *
  generalize rt d = v at *
  generalize rt j.natAbs = w
  rw [← s]
  field_simp

def up : (ℍ → ℂ) →ₗ[ℂ] GL (Fin 2) ℝ → ℂ := LinearMap.funLeft ℂ ℂ (· • UpperHalfPlane.I)

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

def forms (M : ℕ) : Set (ℍ → ℂ) := {g | IsMaassForm χ (1 / 4) g ∧ ∃ c, Expands (.maass 0) g c ∧ ∀ n, rt n.natAbs * c n ∈ cyclotomicIntegers M}

theorem isIntegral {M : ℕ} (pos : 0 < M) (val : ∀ a, χ a ∈ cyclotomicIntegers M) {f : ℍ → ℂ} (h : f ∈ Submodule.span ℂ (forms χ M))
    (n : ℕ) (x : ℂ) (ne : f ≠ 0) (e : maassHecke χ n f = x • f) : IsIntegral ℤ x := by
  have int : IsIntegral ℤ _ := (isPrimitiveRoot_exp M pos.ne').isIntegral pos
  have : Module.Finite ℤ (cyclotomicIntegers M) := Algebra.finite_adjoin_simple_of_isIntegral int
  have : IsNoetherianRing (cyclotomicIntegers M) := Algebra.FiniteType.isNoetherianRing ℤ _
  obtain ⟨c, hc, L, fg, hL⟩ : ∃ c, HasWeightZeroExpansion (Kind.maass 0).W f c ∧ ∃ L : Submodule (cyclotomicIntegers M) ℂ, L.FG ∧ ∀ k, rt k.natAbs * c k ∈ L := by
    clear ne e
    induction h using Submodule.span_induction with
    | mem g m =>
      obtain ⟨-, c, hc, m⟩ := m
      exact ⟨c, (expands_iff ..).1 hc, .span _ {1}, Submodule.fg_span_singleton _, fun k => Submodule.mem_span_singleton.2 ⟨⟨_, m k⟩, mul_one _⟩⟩
    | zero => exact ⟨0, HasWeightZeroExpansion.zero, ⊥, Submodule.fg_bot, fun k => by simp⟩
    | add u v _ _ a b =>
      obtain ⟨c, hc, L, fg, m⟩ := a
      obtain ⟨c', hc', L', fg', m'⟩ := b
      exact ⟨_, hc.add hc', L ⊔ L', fg.sup fg', fun k => by
        rw [Pi.add_apply, mul_add]
        exact Submodule.add_mem_sup (m k) (m' k)⟩
    | smul y u _ a =>
      obtain ⟨c, hc, L, fg, m⟩ := a
      exact ⟨_, hc.smul y, L.map (LinearMap.mulLeft _ y), fg.map _, fun k => ⟨_, m k, mul_left_comm ..⟩⟩
  have eq : act χ n c = x • c := hc.unique ne (hc.hecke χ n) (e.symm ▸ hc.smul x)
  let P := Submodule.span (cyclotomicIntegers M) (Set.range fun k : ℤ => rt k.natAbs * c k)
  have mem (k : ℤ) : rt k.natAbs * c k ∈ P := Submodule.subset_span ⟨k, rfl⟩
  refine isIntegral_trans (A := cyclotomicIntegers M) x (isIntegral_of_smul_mem_submodule P (fun z => ne ?_)
    (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 hL))) x fun y m => ?_)
  · obtain rfl : c = 0 := funext fun k => by
      rcases eq_or_ne k 0 with rfl | k0
      · exact hc.1
      · exact (mul_eq_zero.1 (z.le (mem k))).resolve_left (rt_ne_zero₂ (Int.natAbs_ne_zero.2 k0))
    exact funext fun w => (hc.2.2 w).unique ((HasWeightZeroExpansion.zero.2.2) w)
  · refine (Submodule.span_le (p := P.comap (LinearMap.mulLeft _ x))).2 (Set.range_subset_iff.2 fun k => ?_) m
    show x * (rt k.natAbs * c k) ∈ P
    rw [mul_left_comm, show x * c k = act χ n c k from (congrFun eq k).symm, act, ← mul_assoc, Finset.mul_sum]
    refine sum_mem fun y m => ?_
    split_ifs with d
    · obtain ⟨a, b⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal m
      have := P.smul_mem ⟨_, val y.1⟩ (mem (y.2 * (k / y.1)))
      rw [← rt_natAbs_mul_inv_mul a b d, (Nat.mem_divisorsAntidiagonal.1 m).1] at this
      convert this using 1
      show _ = χ y.1 * _
      ring
    · simp

theorem part (A : Result) (pos : 0 < N) {U : Submodule ℂ (GL (Fin 2) ℝ → ℂ)} (hU : (U : Set _) = Space 1 χ {0, 0})
    (space : Eigenspace 1 χ (1 / 4) = Space 1 χ {0, 0}) {x : Data} (sys : IsSystem 1 {0, 0} x) (dvd : x.f ∣ N) (det : Det χ x.β) :
    ∃ M > 0, Part 1 χ {0, 0} x.β ⊆ (Submodule.span ℂ (forms χ M)).map up := by
  classical
  have w := (A.forms N pos χ).1
  obtain ⟨ψ, g, b, η, nor, same, -⟩ := (A.systems 0 x).1 (by simpa using sys)
  have co := A.coefficients 0 _ ψ g b _ η nor
  obtain ⟨M, M0, hM⟩ := co.algebraic rfl
  have q0 := Nat.div_pos (Nat.le_of_dvd pos dvd) x.pos
  let s : Finset (GL (Fin 2) ℝ → ℂ) := (N / x.f).divisors.image fun d => up (dil g d)
  have sub : Part 1 χ {0, 0} x.β ⊆ Submodule.span ℂ (s : Set (GL (Fin 2) ℝ → ℂ)) := fun φ m => by
    obtain ⟨⟨f, rfl, -⟩, form⟩ := w.down _ φ (space.ge m.1)
    rcases eq_or_ne f 0 with rfl | ne
    · exact (Submodule.span ℂ _).zero_mem
    obtain ⟨L, ω, g', b', e', η', src⟩ := A.oldforms (.maass 0) N χ f (fun p => (x.β p).esymm 1) ⟨pos, by simpa [IsForm] using form f rfl, ne, fun p hp no => by
      rw [hecke_eq χ f hp]
      exact Spaces.lift_injective ((heckeOperator_lift χ f p).symm.trans
        ((sys.eigen N pos.ne' χ _ m).2 p hp fun d => no (d.trans (Nat.div_dvd_of_dvd dvd))).2)⟩
    obtain ⟨rfl, rfl⟩ := src.unique _ _ ψ g b _ η nor ((det.and (Systems.away x.pos)).mono fun p m hp => by
      obtain ⟨u, v, a, c, e⟩ := Newform.two_eq (b p) (ψ p)
      beta_reduce
      rw [← m.1 hp, same p hp, Systems.roots_eq ψ x.pos b hp m.2, e, ← a, ← c]
      simp [Multiset.esymm, Multiset.powersetCard_one, add_comm])
    refine (Submodule.span_le (p := (Submodule.span ℂ (s : Set (GL (Fin 2) ℝ → ℂ))).comap up)).2 ?_ src.span
    rintro _ ⟨d, hd, rfl⟩
    exact Submodule.subset_span (Finset.mem_image_of_mem _ (Nat.mem_divisors.2 ⟨Nat.dvd_div_of_mul_dvd hd, q0.ne'⟩))
  have eq : Submodule.span ℂ (Part 1 χ {0, 0} x.β) = Submodule.span ℂ (s : Set (GL (Fin 2) ℝ → ℂ)) :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 sub) (((finrank_span_finset_le_card s).trans Finset.card_image_le).trans_eq
      (((sys.dim N pos.ne' χ).trans (ite_eq_left ⟨dvd, det⟩)).trans (by
        rw [GeneralLinearForms.ClassicalForms.dn, pow_succ, pow_one, ArithmeticFunction.zeta_mul_apply, Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun d m => ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors m).ne')).symm)
  have le : Submodule.span ℂ (s : Set (GL (Fin 2) ℝ → ℂ)) ≤ U := eq.ge.trans (Submodule.span_le.2 fun φ m => hU.ge m.1)
  refine ⟨M, M0, sub.trans (Submodule.span_le.2 fun φ m => ?_)⟩
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 m
  have d0 := Nat.pos_of_mem_divisors hd
  refine ⟨_, ?_, rfl⟩
  rw [← smul_inv_smul₀ (rt_ne_zero₂ d0.ne') (dil g d)]
  have ex := (((expands_iff ..).1 co.fourier).step d 1 d0 one_pos).smul (rt d)⁻¹
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, Nat.cast_one, div_one, one_mul] at ex
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(w.zero _).1.1 (hU.le (U.smul_mem (rt d)⁻¹ (le (Submodule.subset_span m)))), _, (expands_iff ..).2 ex, fun k => ?_⟩)
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases h : (d : ℤ) ∣ k
  · have := rt_natAbs_mul_inv_mul d0.ne' one_ne_zero h
    rw [mul_one, Nat.cast_one, Nat.cast_one, mul_one, one_mul] at this
    rw [ite_eq_left h, ← mul_assoc, this]
    by_cases z : rt (k / d).natAbs = 0
    · rw [z, zero_mul]
      exact zero_mem _
    · rw [mul_div_cancel₀ _ z]
      refine mul_mem ?_ (hM _)
      split_ifs
      exacts [pow_mem (neg_mem (one_mem _)) _, one_mem _]
  · rw [ite_eq_right h, mul_zero, mul_zero]
    exact zero_mem _

end Integral
open Integral

theorem s_integral (A : Result) (_ : GeneralLinearForms.MainStatements₂.Result) (F : GeneralLinearForms.MainStatements₂.AllFieldsComplements) : IntegralStructure := fun N pos χ => by
  have bot : ((GeneralLinearForms.MainStatements₂.Least2.bottom 1 : ℝ) : ℂ) = 1 / 4 := by norm_num [GeneralLinearForms.MainStatements₂.Least2.bottom]
  obtain ⟨U, S, hU, -, hS, span, -⟩ := (F.free.least.newforms 1 one_pos).atkinLehner N pos.ne' χ {0, 0}
  choose M M0 hM using fun x : S => part χ A pos hU (bot ▸ (F.free.least.least 1 one_pos).space N χ) ((hS x).1 x.2).1 ((hS x).1 x.2).2.1 ((hS x).1 x.2).2.2
  have L0 : 0 < N.totient * ∏ x, M x := mul_pos (Nat.totient_pos.2 pos) (Finset.prod_pos fun x _ => M0 x)
  refine ⟨_, L0, fun f h => ?_⟩
  have le : U ≤ (Submodule.span ℂ (forms χ (N.totient * ∏ x, M x))).map up := span.le.trans (Submodule.span_le.2 (Set.iUnion₂_subset fun x m =>
    (hM ⟨x, m⟩).trans (Submodule.map_mono (Submodule.span_mono fun g c => ⟨c.1, c.2.imp fun _ c => ⟨c.1, fun k =>
      mono L0 ((Finset.dvd_prod_of_mem M (Finset.mem_univ _)).mul_left _) (c.2 k)⟩⟩))))
  obtain ⟨g, m, e⟩ := le (hU.ge (((A.forms N pos χ).1.zero f).1.2 h))
  obtain rfl : g = f := Spaces.lift_injective e
  refine ⟨m, isIntegral χ L0 (fun a => ?_) m⟩
  by_cases u : IsUnit a
  · obtain ⟨u, rfl⟩ := u
    refine root_mem L0 ?_
    rw [pow_mul, ← map_pow χ _ N.totient, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one, one_pow]
  · rw [χ.map_nonunit u]
    exact zero_mem _

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
