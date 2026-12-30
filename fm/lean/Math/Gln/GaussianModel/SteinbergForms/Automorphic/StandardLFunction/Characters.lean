import Gln.GaussianModel.SteinbergRankThree.Automorphic.Twists
import Gln.GaussianModel.Foundations.Ideles.Main
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.StandardCharacter
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.NormTrace
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter
open GaussianFoundations.HeckeCharacters₂ (pull coprime_iff finite_pow)
open GaussianFoundations.Statement (Hecke)
open SteinbergRankThree.Statement (charAt)
open SteinbergRankThree.Analysis (charAt_eq)
open Automorphic.Tate (psi)
open scoped FourierTransform

variable {F : Type} [Field F] [NumberField F] {v : Place F} {χ χ' : Class F →ₜ* Circle} {M : ℕ}

theorem charAt_spec (h : charAt v χ ≠ 0) (ϖ : (v.adicCompletion F)ˣ) (u : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) : pull χ (atFin v ϖ) = charAt v χ := by
  unfold charAt at h ⊢; split_ifs at h ⊢ with k
  exacts [k.choose_spec ϖ u, (h rfl).elim]

theorem norm_charAt (h : charAt v χ ≠ 0) : ‖charAt v χ‖ = 1 :=
  have ⟨ϖ, u⟩ := GaussianFoundations.HeckeCharacters₂.exists_uniformizer v
  charAt_spec h ϖ u ▸ Circle.norm_coe _

theorem pull_mul (z) : (pull (χ * χ') z : ℂ) = pull χ z * pull χ' z := rfl

theorem charAt_mul (h : charAt v χ ≠ 0) (k : charAt v χ' ≠ 0) : charAt v (χ * χ') = charAt v χ * charAt v χ' :=
  charAt_eq fun ϖ u => by rw [pull_mul, charAt_spec h ϖ u, charAt_spec k ϖ u]

variable (χ) in
theorem eventually_charAt : ∀ᶠ v in cofinite, charAt v χ ≠ 0 :=
  have ⟨ψ, _, e⟩ := SteinbergRankThree.Analysis.exists_primitive χ
  (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem.mono fun v h => e v ▸ norm_ne_zero_iff.1 (ne_zero_of_eq_one (ψ.norm_eq _ v.ne_bot (coprime_iff.2 h)))

theorem norm_one_add (b : 𝓞 F) : ∃ r : ℤ, Algebra.norm ℤ (1 + M * b) = 1 + Algebra.trace ℤ _ b * M + r * M ^ 2 := by
  simpa using Algebra.norm_one_add_smul (M : ℤ) b

theorem norm_congr {a : 𝓞 F} (h : a - 1 ∈ Ideal.span {(M : 𝓞 F)}) : (Algebra.norm ℤ a : ZMod M) = 1 := by
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 h
  obtain ⟨r, k⟩ := norm_one_add (M := M) b
  simp [eq_add_of_sub_eq' e, k]

theorem isCoprime_nat {𝔞 : Ideal (𝓞 F)} : IsCoprime 𝔞 (.span {(M : 𝓞 F)}) ↔ 𝔞.absNorm.Coprime M := by
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨fun ⟨a, p, b, q, e⟩ => ?_, fun c => ?_⟩
  · have := map_dvd (Int.castRingHom (ZMod M)) (Ideal.absNorm_dvd_norm_of_mem p)
    rw [eq_intCast, eq_intCast, norm_congr (by simpa [← e] using q), Int.cast_natCast] at this
    exact (ZMod.isUnit_iff_coprime ..).1 (isUnit_of_dvd_one this)
  · obtain ⟨a, b, e⟩ := c.cast (R := 𝓞 F)
    exact ⟨_, 𝔞.mul_mem_left a 𝔞.absNorm_mem, _, Ideal.mem_span_singleton'.2 ⟨b, rfl⟩, e⟩

theorem norm_nat_eq_one : ‖(M : v.adicCompletion F)‖ = 1 ↔ (pnorm v).Coprime M := by
  rw [← isCoprime_nat, coprime_iff, Ideal.dvd_span_singleton, ← norm_int_lt_iff, not_lt, ← (norm_nat_le v M).ge_iff_eq]
  simp only [map_natCast]

theorem exists_nat_mul (ne : M ≠ 0) {a : 𝓞 F} (h : algebraMap F (Adele F) a ∈ multiples F M) : ∃ b : 𝓞 F, a = M * b :=
  (exists_int_eq (a := (a / M : F)) fun v => by
    rw [map_div₀, norm_div, map_natCast]; exact div_le_one_of_le₀ (by simpa only [ev_algebraMap] using h v) (norm_nonneg _)).imp fun b e =>
      RingOfIntegers.ext (show (a : F) = M * (b : F) by rw [e, mul_div_cancel₀ _ (by simpa)])

structure IsNorm (M : ℕ) (η : ℕ →* ℂ) (χ : Class F →ₜ* Circle) : Prop where
  eq {v : Place F} : (pnorm v).Coprime M → charAt v χ = η (pnorm v)
  ne {q : ℕ} : q.Coprime M → η q ≠ 0

theorem IsNorm.ne_zero {η} (h : IsNorm M η χ) (c : (pnorm v).Coprime M) : charAt v χ ≠ 0 := (h.eq c).trans_ne (h.ne c)

def square (η : DirichletCharacter ℂ M) : ℕ →* ℂ := ⟨⟨fun q => η q ^ 2, by simp⟩, by simp [mul_pow]⟩

def IsShallow (M : ℕ) (χ : Class F →ₜ* Circle) : Prop := ∀ z : Idele F, (∀ v, ‖ev v z.1‖ = 1) → z.1 - 1 ∈ multiples F M → (pull χ z : ℂ) = 1

def IsDeep (M : ℕ) (χ : Class F →ₜ* Circle) : Prop := ∀ (z : Idele F) t, (∀ v, ‖ev v z.1‖ = 1) → z.1 - 1 ∈ multiples F M →
  z.1 - 1 - t ∈ multiples F (M ^ 2) → (pull χ z : ℂ) = psi (t * withArch 0 (algebraMap F _ (2 / M ^ 2)))

variable (F)

theorem exists_normChar (ne : M ≠ 0) (η : DirichletCharacter ℂ M) : ∃ χ, IsNorm M (square η) χ ∧ ∀ z : Idele F, (∀ v, ‖ev v z.1‖ = 1) →
    ∃ a : 𝓞 F, z.1 - algebraMap F _ a ∈ multiples F M ∧ pull χ z * η (Algebra.norm ℤ a) ^ 2 = 1 := by
  have one {q : ℕ} (c : q.Coprime M) : ‖η q ^ 2‖ = 1 := by rw [norm_pow, ← ZMod.coe_unitOfCoprime q c, η.unit_norm_eq_one, one_pow]
  have span {a : 𝓞 F} (z : a ≠ 0) : (1 : Hecke F).χ (.span {a}) * η (Ideal.span {a}).absNorm ^ 2 = η (Algebra.norm ℤ a) ^ 2 := by
    rw [Hecke.one_χ (by simpa), one_mul, Ideal.absNorm_span_singleton, ← map_pow, ← map_pow, ← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
  let ψ : Hecke F :=
    { χ := ⟨⟨fun 𝔞 => (1 : Hecke F).χ 𝔞 * η 𝔞.absNorm ^ 2, by simp⟩, by simp, fun _ _ => by simp only [map_mul, Nat.cast_mul]; ring⟩
      𝔪 := .span {(M : 𝓞 F)}, ne_bot := by simpa, t := 0, n := 0
      norm_eq 𝔞 n c := (norm_mul ..).trans (by rw [one (isCoprime_nat.1 c), Hecke.one_χ n]; simp)
      eq_zero 𝔞 c := mul_eq_zero_of_right _ (sq_eq_zero_iff.2 (η.map_nonunit (by rwa [ZMod.isUnit_iff_coprime, ← isCoprime_nat])))
      principal a z h := (span z).trans (by simp [norm_congr h]) }
  obtain ⟨χ, triv, f, i⟩ := GaussianFoundations.HeckeCharacters₂.exists_idelic ψ
  obtain ⟨θ, same⟩ : ∃ θ, pull θ = χ := ⟨⟨QuotientGroup.lift _ χ.toMonoidHom fun _ ⟨a, e⟩ => e ▸ triv a, χ.continuous.quotient_lift _⟩, rfl⟩
  refine ⟨θ, ⟨fun {v} c => charAt_eq fun ϖ u => ?_, fun c => norm_ne_zero_iff.1 (ne_zero_of_eq_one (one c))⟩, fun z u => ?_⟩ <;> rw [same]
  · simp [f v ϖ (isCoprime_nat.2 c), GaussianFoundations.HeckeCharacters₂.ord, u, ψ, square, Hecke.one_χ v.ne_bot]
  choose r p k using exists_radius χ
  obtain ⟨N, n, s⟩ := exists_nat_small (eventually_cofinite.1 (eventually_norm_nat F ne)).toFinset p
  obtain ⟨a, n, c⟩ : ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ v, ‖ev v z.1 - algebraMap F _ a‖ ≤ ‖((N * M : ℕ) : v.adicCompletion F)‖ := by
    obtain ⟨a, c⟩ := exists_int_congr (fun v => (u v).le) (mul_ne_zero n ne)
    obtain rfl | z := eq_or_ne a 0
    exacts [⟨(N * M : ℕ), by simp [n, ne], fun v => (norm_sub_le_max ..).trans (max_le (by simpa using c v) (by simp only [map_natCast, le_rfl]))⟩, ⟨a, z, c⟩]
  have d (v) := (c v).trans (norm_nat_le_of_dvd v (dvd_mul_left ..))
  refine ⟨a, fun v => by simpa only [map_sub, ev_algebraMap] using d v, ?_⟩
  let x : Fˣ := .mk0 a (by simpa)
  have b : Ideal.span {a} ≠ ⊥ := by simpa
  have e := eq_prod χ (diag x / z)
  rw [Finset.prod_eq_one fun w _ => (i w _).trans (inv_eq_one.2 (Circle.ext (by generalize inf w _ = y; simp [ψ, GaussianFoundations.HeckeCharacters₂.archimedeanCharacter₂]; rfl))), one_mul, map_div, triv] at e
  suffices ψ.χ (.span {a}) = (1 / χ z : Circle) by rw [← span n]; exact (congrArg ((χ z : ℂ) * ·) this).trans (by simp)
  rw [e, ← Ideal.finprod_heightOneSpectrum_pow_multiplicity b, map_finprod _ (finite_pow _ b)]
  refine .trans (finprod_congr fun v => ?_) (Circle.coeHom.map_finprod_of_injective Circle.coe_injective _).symm
  have q : (fin v (diag x / z)).1 = algebraMap F _ a / ev v z.1 := by rw [map_div, Units.val_div_eq_div_val, fin_diag]; rfl
  have val : Valued.v (ev v z.1) = 1 := (GaussianFoundations.HeckeCharacters₂.valued_eq (fin v z)).trans (by rw [GaussianFoundations.HeckeCharacters₂.ord_eq_zero (u := fin v z) (u v)]; rfl)
  have o : GaussianFoundations.HeckeCharacters₂.ord (fin v (diag x / z)) = multiplicity v.asIdeal (.span {a}) := by
    rw [GaussianFoundations.HeckeCharacters₂.ord, q, map_div₀, valued_algebraMap, v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity n, val]
    simp
  rw [map_pow, ← zpow_natCast, ← o]
  by_cases m : ‖(M : v.adicCompletion F)‖ = 1
  · exact (f v _ (isCoprime_nat.2 (norm_nat_eq_one.1 m))).symm
  obtain ⟨p, q⟩ := k v (fin v (diag x / z)) <| by
    rw [q, div_sub_one (norm_pos_iff.1 (norm_ev_pos v z)), norm_div, u, div_one, norm_sub_rev]
    exact ((c v).trans (norm_nat_le_of_dvd v (dvd_mul_right ..))).trans_lt (s v ((Set.Finite.mem_toFinset _).2 m))
  rw [p, GaussianFoundations.HeckeCharacters₂.ord_eq_zero q]; simp

theorem exists_shallow {q : ℕ} (a : 1 < q) (b : q ^ 2 < M) : ∃ η χ, IsNorm M η χ ∧ η q ≠ 1 ∧ IsShallow (F := F) M χ := by
  have := NeZero.mk b.ne_bot
  obtain ⟨η, ne⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (a := ((q ^ 2 : ℕ) : ZMod M)) <| by
    have : 1 < q ^ 2 := by nlinarith
    rw [← Nat.cast_one, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt (this.trans b)]; exact this.ne'
  obtain ⟨χ, h, k⟩ := exists_normChar F b.ne_bot η
  refine ⟨_, χ, h, by rwa [Nat.cast_pow, map_pow] at ne, fun z u m => ?_⟩
  obtain ⟨a, c, e⟩ := k z u
  simpa [norm_congr (Ideal.mem_span_singleton.2 (exists_nat_mul (a := a - 1) b.ne_bot (by simpa using sub_mem m c)))] using e

theorem exists_dirichlet (ne : M ≠ 0) : ∃ η : DirichletCharacter ℂ (M ^ 2), ∀ y : ℤ, η (1 + y * M) = 𝐞 (y / M) := by
  have := NeZero.mk ne
  have z : (M : ZMod (M ^ 2)) ^ 2 = 0 := mod_cast ZMod.natCast_self (M ^ 2)
  let u (y : ℤ) : (ZMod (M ^ 2))ˣ := .mkOfMulEqOne (1 + y * M) (1 - y * M) (by linear_combination -y ^ 2 * z)
  have p (y : ℤ) : u y = u 1 ^ y := MonoidHom.apply_mint _ (.mk' (u ·.toAdd) fun a b => Units.ext <| by
    simp only [u, Units.val_mul, Units.val_mkOfMulEqOne, toAdd_mul, Int.cast_add]; linear_combination -(a.toAdd * b.toAdd : ZMod (M ^ 2)) * z) (.ofAdd y)
  have e (y : ℤ) : 𝐞 (y / M) = 𝐞 (1 / M) ^ y := by rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, mul_one_div]
  let g : Subgroup.zpowers (u 1) := ⟨_, Subgroup.mem_zpowers _⟩
  have all (x) : x ∈ Subgroup.zpowers g := x.2.imp fun _ => Subtype.ext (a1 := g ^ _)
  have d : orderOf (Circle.toUnits (𝐞 (1 / M))) ∣ orderOf g := by
    have := congrArg Units.val (p (orderOf (u 1)))
    rw [zpow_natCast, pow_orderOf_eq_one, Units.val_mkOfMulEqOne, Units.val_one, add_eq_left, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at this
    refine dvd_trans (b := M) (orderOf_dvd_of_pow_eq_one ?_) (Nat.dvd_of_mul_dvd_mul_right ne.bot_lt (by rwa [← sq, Subgroup.orderOf_mk]))
    rw [← map_pow, ← zpow_natCast, ← e, Automorphic.Tate.fourierChar_eq_one.2 ⟨1, by simp [ne]⟩, map_one]
  obtain ⟨η, k⟩ := MonoidHom.domRestrict_surjective ℂ _ (monoidHomOfForallMemZpowers all d)
  have k : η (u 1) = _ := congr($k g).trans (monoidHomOfForallMemZpowers_apply_gen all d)
  exact ⟨.ofUnitHom η, fun y => (MulChar.ofUnitHom_coe η (u y)).trans (by rw [p, map_zpow, k, ← map_zpow, e]; rfl)⟩

theorem exists_deep (ne : M ≠ 0) : ∃ η χ, IsNorm M η χ ∧ IsDeep (F := F) M χ := by
  obtain ⟨η, d⟩ := exists_dirichlet ne
  obtain ⟨χ, h, k⟩ := exists_normChar F (pow_ne_zero 2 ne) η
  refine ⟨_, χ, ⟨fun c => h.eq (c.pow_right 2), fun c => h.ne (c.pow_right 2)⟩, fun z t u p q => ?_⟩
  obtain ⟨a, c, e⟩ := k z u
  obtain ⟨b, s⟩ := exists_nat_mul (a := a - 1) ne (by simpa only [sub_sub_sub_cancel_left, map_sub, map_one] using sub_mem p (multiples_le (dvd_pow_self M two_ne_zero) c))
  obtain rfl := eq_add_of_sub_eq' s
  obtain ⟨r, n⟩ := norm_one_add (M := M) b
  generalize tr : Algebra.trace ℤ _ b = y at n
  rw [n, Int.cast_add, Int.cast_mul, ← Nat.cast_pow, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero, Int.cast_add, Int.cast_mul, Int.cast_one,
    Int.cast_natCast, d y] at e
  have := Automorphic.Tate.psi_integral (z := t * withArch 0 (algebraMap F _ (2 / M ^ 2)) + algebraMap F _ ((-2 / M : ℚ) • (b : F))) fun v => by
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (sub_mem c q v) (norm_nonneg _))).trans (norm_nat_le v 2))
    rw [← norm_div, ← norm_mul]; congr 1
    simp only [Rat.smul_def, map_add, map_sub, map_mul, ev_withArch, ev_algebraMap, map_div₀, map_pow, map_natCast, map_ofNat, map_one, map_ratCast]
    push_cast; field_simp; ring
  rw [AddChar.map_add_eq_mul, Automorphic.Tate.psi_algebraMap, mul_one, map_add, map_mul arch, arch_withArch, mul_zero, zero_add, arch_algebraMap,
    Automorphic.Tate.tr_embedding, map_smul, ← Algebra.coe_trace_int, tr] at this
  rw [this, eq_inv_of_mul_eq_one_left e, ← Circle.coe_pow, ← Circle.coe_inv, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_neg_eq_inv]
  congr 2; simp; ring

end SteinbergForms.Analysis.Standard
