import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.HeckeOperators
import Gln.Results.Clauses.AutomorphicForms.Newforms.Assembly

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open GeneralLinearForms.MainStatements₂.Least2 (Data)
open MainClauses.ArithmeticGeometry.Newform (span_prime nm_prime_and_mem_asIdeal nm_injective₂ two_eq)

namespace Systems

theorem exists_place {p : ℕ} (hp : p.Prime) : ∃ v : RamanujanSelberg.Pl ℚ, nm v = p :=
  have h := span_prime (.refl ℚ) hp
  ⟨⟨_, h.1.isPrime, h.2.1⟩, h.2.2⟩

theorem shifts (t : ℝ) {e : ℕ} (h : e ≤ 1) : (Kind.maass t).shifts e 1 = ({t * I, -(t * I)} : Multiset ℂ).map ((e : ℂ) + ·) := by
  have : Multiset.range (1 + 1) = {0, 1} := by decide
  rw [Kind.shifts, this, mul_one, Nat.mod_eq_of_lt (by omega)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  congr 2 <;> push_cast <;> ring

theorem level_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : ∀ v : RamanujanSelberg.Pl ℚ, a.factorization (nm v) = b.factorization (nm v)) : a = b :=
  Nat.eq_of_factorization_eq ha.ne' hb.ne' fun p => by
    by_cases hp : p.Prime
    · obtain ⟨v, rfl⟩ := exists_place hp
      exact h v
    · simp [Nat.factorization_eq_zero_iff, hp, (Nat.factorization_eq_zero_iff _ p).2 (.inl hp)]

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

theorem pow_totient {p : ℕ} (hp : p.Prime) (no : ¬p ∣ N) : χ p ^ N.totient = 1 := by
  rw [← map_pow, ← Nat.cast_pow, (ZMod.natCast_eq_natCast_iff ..).2 (Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp).2 no)), Nat.cast_one, map_one]

theorem roots_eq (pos : 0 < N) (b : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (no : ¬p ∣ N) : roots χ b p = two (b p) (χ p) := by
  have ne : χ p ≠ 0 := fun z => by
    have := pow_totient χ hp no
    rw [z, zero_pow (Nat.totient_pos.2 pos).ne'] at this
    exact zero_ne_one this
  obtain ⟨x, y, -, m, e⟩ := two_eq (b p) (χ p)
  refine Multiset.filter_eq_self.2 fun z hz => ?_
  rw [e, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact left_ne_zero_of_mul (m.trans_ne ne)
  · exact right_ne_zero_of_mul (m.trans_ne ne)

theorem away (pos : 0 < N) : ∀ᶠ p : ℕ in atTop, ¬p ∣ N := (eventually_gt_atTop N).mono fun _ h => Nat.not_dvd_of_pos_of_lt pos h

end Systems
open Systems

theorem systems_of (C : Classical2.Free) (L : Least2.Newforms 1) : MaassFormsAdelic.Systems := fun t x => by
  constructor
  · intro h
    obtain ⟨π, n, -, names, Λ, c⟩ := L.toCusp _ x h
    obtain ⟨ψ, det⟩ := h.char
    have fin : FiniteOrder π := ⟨_, Nat.totient_pos.2 x.pos, by
      have := det.and (away x.pos)
      rw [← Nat.cofinite_eq_atTop] at this
      filter_upwards [(nm_injective₂ (.refl ℚ)).tendsto_cofinite.eventually this] with v m
      have hp := (nm_prime_and_mem_asIdeal (.refl ℚ) v).1
      rw [(names (nm v) v rfl).2, m.1 hp, pow_totient ψ hp m.2]⟩
    rw [← shifts t x.le] at c
    obtain ⟨N, χ, f, b, η, nor, att⟩ := C.correspondence.back π (.maass t) x.e 0 Λ n fin
      ((Nat.le_one_iff_eq_zero_or_eq_one.1 x.le).imp_right fun e => ⟨e, rfl⟩) c
    obtain rfl : N = x.f := level_eq nor.pos x.pos fun v => (att.finite v).2.symm.trans (names (nm v) v rfl).1
    have same (p : ℕ) (hp : p.Prime) : x.β p = roots χ b p := by
      obtain ⟨v, rfl⟩ := exists_place hp
      exact (names (nm v) v rfl).2.symm.trans (att.finite v).1
    have form : IsMaassForm χ (1 / 4 + (t : ℂ) ^ 2) f := nor.form
    obtain ⟨-, m0, -, eig⟩ := C.dictionary.maass _ x.pos χ (t * I) f b (by rwa [mul_pow, I_sq, mul_neg_one, sub_neg_eq_add]) nor.ne fun p hp _ => by
      rw [hecke_eq χ f hp, ← hecke_eq χ f hp t, nor.all p hp]
    refine ⟨χ, f, b, η, nor, same, .inr m0, (away x.pos).mono fun p no hp => ?_⟩
    obtain ⟨a, ha, ser⟩ := eig p hp no
    refine ⟨a, by rwa [same p hp, roots_eq χ x.pos b hp no], fun j => ?_⟩
    rw [heckeAction_lift χ f _ form, ← heckeOperator_lift]
    exact funext (ha j).2.2
  · rintro ⟨χ, f, b, η, nor, same, -⟩
    obtain ⟨π, att, -⟩ := C.correspondence.forth _ _ χ f b _ η nor
    obtain ⟨⟨Λ, c, -⟩, -⟩ := att.completion
    rw [shifts t x.le] at c
    obtain ⟨y, sys, e, names⟩ := L.ofCusp π _ x.e 0 Λ att.vector.1 x.le (by simp) (by simp) c
    have lev : y.f = x.f := level_eq y.pos x.pos fun v => (names (nm v) v rfl).1.symm.trans (att.finite v).2
    have eul : y.β = x.β := funext fun p => by
      by_cases hp : p.Prime
      · obtain ⟨v, rfl⟩ := exists_place hp
        rw [same _ hp, ← (att.finite v).1, (names (nm v) v rfl).2]
      · rw [x.off p hp, y.off p hp]
    obtain rfl : y = x := by
      clear * - e lev eul
      cases x
      cases y
      congr
    exact sys

theorem s_systems (_ : GeneralLinearForms.MainStatements₂.Result) (F : GeneralLinearForms.MainStatements₂.UnconditionalComplements) : MaassFormsAdelic.Systems := systems_of F.classical (F.least.newforms 1 one_pos)

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
