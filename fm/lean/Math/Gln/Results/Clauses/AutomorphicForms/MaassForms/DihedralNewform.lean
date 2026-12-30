import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.ComplementsStatement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.Inflation
import Gln.Results.Clauses.AutomorphicForms.MaassForms.DihedralCubic
import Gln.Results.Clauses.AutomorphicForms.Newforms.Assembly

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Equiv
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open MainClauses.ArithmeticGeometry.Newform (two_eq)

namespace Cubic
variable {E : Type} [Field E] [NumberField E]

section
variable {d : ℕ} {r : Gal(E/ℚ) →* GL (Fin d) ℂ} {P : Ideal (𝓞 E)}

theorem fixed_top {i : ℕ} (h : ∀ σ ∈ ramification P i, r σ = 1) : fixed r P i = ⊤ :=
  iInf₂_eq_top.2 fun σ m => by rw [h σ m, Units.val_one, sub_self, map_zero, LinearMap.ker_zero]

theorem ramification_le {i j : ℕ} (le : i ≤ j) : ramification P j ≤ ramification P i :=
  fun _ m z => Ideal.pow_le_pow_right (Nat.succ_le_succ le) (m z)

theorem exponent_eq (h : ∀ σ ∈ ramification P 1, r σ = 1) : exponent r P = d - Module.finrank ℂ (fixed r P 0) := by
  rw [exponent, finsum_eq_single _ 0 fun i n => ?_, div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_mul]
  rw [fixed_top fun σ m => h σ (ramification_le (Nat.pos_of_ne_zero n) m)]
  simp

theorem mem_zero {σ} (m : σ ∈ ramification P 0) (z) : σ • z - z ∈ P := Ideal.pow_le_self (Nat.succ_ne_zero 0) (m z)
end

theorem two_inj {t d t' d' : ℂ} (e : two t d = (two t' d').filter (· ≠ 0)) : t' = t ∧ d' = d := by
  obtain ⟨a, b, rfl, rfl, u⟩ := two_eq t d
  obtain ⟨a', b', rfl, rfl, u'⟩ := two_eq t' d'
  rw [u, u'] at e
  have := Multiset.eq_of_le_of_card_le (e.trans_le (Multiset.filter_le ..)) le_rfl
  exact ⟨by simpa using (congrArg Multiset.sum this).symm, by simpa using (congrArg Multiset.prod this).symm⟩

theorem roots_top {F : Matrix (Fin 2) (Fin 2) ℂ} {U : Submodule ℂ (Fin 2 → ℂ)} (e : U = ⊤) (h : ∀ w ∈ U, F.toLin' w ∈ U) :
    (F.toLin'.restrict h).charpoly.roots = two F.trace F.det := by
  subst e
  rw [two, ← Matrix.charpoly_fin_two, ← LinearEquiv.charpoly_conj Submodule.topEquiv, ← Matrix.charpoly_toLin']
  exact congrArg (fun g => (LinearMap.charpoly g).roots) (LinearMap.ext fun x => rfl)

variable [IsGalois ℚ E] {x : Fin 3 → 𝓞 E} (h : Roots x) {π : Gal(E/ℚ) →* Perm (Fin 3)} (act : ∀ σ i, σ • x i = x (π σ i))
include h act

theorem away {p : ℕ} (hp : p.Prime) (n : p ≠ 229) : ∃ (P : Ideal (𝓞 E)) (σ : Gal(E/ℚ)), P.IsPrime ∧ (p : 𝓞 E) ∈ P ∧ (∀ z, σ • z - z ^ p ∈ P) ∧
    (∀ s ∈ ramification P 0, π s = 1) ∧ fix (π σ) = Nat.card {a : ZMod p // a ^ 3 - 4 * a - 1 = 0} - 1 ∧ (p ≠ 2 → (Perm.sign (π σ) : ℤ) = jacobiSym p 229) := by
  have := Fact.mk hp
  obtain ⟨P, pr, mem⟩ := exists_prime E hp
  obtain ⟨σ, fr⟩ := Inflation.exists_frobenius hp P mem
  obtain ⟨k, _, _, φ, red⟩ := residue P hp mem
  have e (i) : φ (x (π σ i)) = φ (x i) ^ p := by rw [← act, ← map_pow, red _ _ (fr _)]
  refine ⟨P, σ, pr, mem, fr, fun s m => Perm.ext fun i => (h.map φ).inj (ne_zero (h.map φ) n) ?_, count (h.map φ) n e, fun o => sign_eq (h.map φ) n o e⟩
  exact (congrArg φ (act s i)).symm.trans (red _ _ (mem_zero m _))

theorem onto (g : Perm (Fin 3)) : g ∈ π.range := by
  obtain ⟨-, t, -, -, -, -, a, -⟩ := away h act Nat.prime_two (by norm_num)
  obtain ⟨-, c, -, -, -, -, b, -⟩ := away h act Nat.prime_three (by norm_num)
  rw [counts.1] at a
  rw [counts.2.1] at b
  rcases generate _ _ g a b with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [one_mem _, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, map_mul ..⟩, ⟨_, map_mul ..⟩, ⟨_, map_mul ..⟩]

theorem conjugation {u : ℂ} (c : Conjugation (standardRepS3.comp π) u) : u = 2 := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨σ, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) τ (ComplexEmbedding.conjugate τ) (Subsingleton.elim _ _)
  have e' (y) : τ (σ.symm y) = conj (τ y) := RingHom.congr_fun e y
  have h' := h.map (τ.comp (algebraMap (𝓞 E) E))
  have one : π σ.symm = 1 := Perm.ext fun i => h'.inj (by norm_num) (by
    beta_reduce
    rw [← act]
    exact (e' (x i)).trans (real (h'.root i)))
  rw [← c τ _ e', MonoidHom.comp_apply, one, map_one]
  simp

variable {β a} (art : IsArtin (standardRepS3.comp π) β a)
include art

theorem unram {p : ℕ} (hp : p.Prime) (n : p ≠ 229) : a p = 0 ∧ ∃ s : ℂ,
    two ((Nat.card {a : ZMod p // a ^ 3 - 4 * a - 1 = 0} : ℂ) - 1) s = β p ∧ (p ≠ 2 → s = jacobiSym p 229) := by
  obtain ⟨P, σ, pr, mem, fr, un, f, s⟩ := away h act hp n
  have un' : ∀ s ∈ ramification P 0, standardRepS3.comp π s = 1 := fun s m => (congrArg standardRepS3 (un s m)).trans standardRepS3.map_one
  obtain ⟨ex, eu⟩ := art p P hp pr mem
  obtain ⟨keep, e⟩ := eu σ fr
  rw [exponent_eq fun s m => un' s (ramification_le zero_le_one m), fixed_top un'] at ex
  rw [roots_top (fixed_top un'), MonoidHom.comp_apply, std_trace, std_det, f] at e
  exact ⟨by simpa using ex.symm, _, by exact_mod_cast e, fun o => by rw [s o]⟩

theorem ram : a 229 = 0 ∨ a 229 = 1 ∧ β 229 = {1} := by
  have hp : Nat.Prime 229 := by norm_num
  obtain ⟨P, pr, mem⟩ := exists_prime E hp
  obtain ⟨σ, fr⟩ := Inflation.exists_frobenius hp P mem
  obtain ⟨k, _, _, φ, red⟩ := residue P hp mem
  obtain ⟨pw, col⟩ := ramified (h.map φ)
  have e (i) : φ (x (π σ i)) = φ (x i) := by rw [← act, red _ _ (fr _), map_pow, pw]
  have ine (s) (m : s ∈ ramification P 0) (i) : φ (x (π s i)) = φ (x i) := by rw [← act, red _ _ (mem_zero m _)]
  have wild : ∀ s ∈ ramification P 1, standardRepS3.comp π s = 1 := fun s m => by
    refine (congrArg standardRepS3 (by_contra fun n => ?_ : π s = 1)).trans standardRepS3.map_one
    have i := ine s (ramification_le zero_le_one m)
    refine h.diff_ne (by norm_num) (tame (MulSemiringAction.toRingHom _ _ s) P pr.ne_top (by exact_mod_cast mem) m ?_)
    have := diff_perm x (π s)
    rw [(col _ _ i i n).2.2] at this
    simpa [diff, act, smul_sub] using this
  obtain ⟨ex, eu⟩ := art 229 P hp pr mem
  obtain ⟨keep, eq⟩ := eu σ fr
  rw [exponent_eq wild] at ex
  by_cases un : ∀ s ∈ ramification P 0, π s = 1
  · rw [fixed_top fun s m => (congrArg standardRepS3 (un s m)).trans standardRepS3.map_one] at ex
    exact .inl (by simpa using ex.symm)
  push Not at un
  obtain ⟨t, m, n⟩ := un
  have le (s) (u : ∀ i, φ (x (π s i)) = φ (x i)) : LinearMap.ker ((standardRepS3 (π t)).val - 1).toLin' ≤ LinearMap.ker ((standardRepS3 (π s)).val - 1).toLin' := by
    rcases (col _ _ (ine t m) u n).1 with w | w <;> simp [w]
  have fx : fixed (standardRepS3.comp π) P 0 = LinearMap.ker ((standardRepS3 (π t)).val - 1).toLin' := le_antisymm (iInf₂_le t m) (le_iInf₂ fun s w => le s (ine s w))
  have rk : Module.finrank ℂ (fixed (standardRepS3.comp π) P 0) = 1 := by
    rw [fx]
    exact finrank_swap (col _ _ (ine t m) e n).2.1 (col _ _ (ine t m) e n).2.2
  have id : (standardRepS3.comp π σ).val.toLin'.restrict keep = 1 := LinearMap.ext fun w => Subtype.ext (by
    have := le σ e (fx.le w.2)
    rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero, Matrix.toLin'_one] at this
    exact this)
  rw [id, LinearMap.charpoly_one, rk, pow_one, ← Polynomial.C_1, Polynomial.roots_X_sub_C] at eq
  refine .inr ⟨?_, eq.symm⟩
  rw [← ex, rk]
  norm_num

end Cubic
open MaassFormsAdelic.Cubic

theorem dihedral_of (C : Classical2.Newforms) : Dihedral := by
  have hq : Nat.Prime 229 := by norm_num
  obtain ⟨E, _, _, _, x, h⟩ := exists_field
  obtain ⟨π, act⟩ := h.exists_perm (by norm_num) Gal(E/ℚ)
  obtain ⟨κ, N, χ, f, b, e, η, nor, ⟨art, kind⟩, -⟩ := C.ofArtin E (standardRepS3.comp π) ⟨two_pos, fun V st => std_simple V fun g => by
    obtain ⟨σ, rfl⟩ := onto h act g
    exact st σ⟩
  obtain ⟨rfl, c⟩ := kind.resolve_left fun c => two_ne_zero (conjugation h act c.2).symm
  obtain rfl : e = 0 := (Nat.le_one_iff_eq_zero_or_eq_one.1 nor.parity.1).resolve_right fun z => by
    have := conjugation h act c
    norm_num [z] at this
  have good {p : ℕ} (hp : p.Prime) (n : p ≠ 229) : b p = Nat.card {x : ZMod p // x ^ 3 - 4 * x - 1 = 0} - 1 ∧ (p ≠ 2 → χ p = jacobiSym p 229) := by
    obtain ⟨-, s, u, w⟩ := unram h act art hp n
    exact ⟨(two_inj u).1, fun o => (two_inj u).2.trans (w o)⟩
  have lev : N = 229 ^ N.factorization 229 := Nat.eq_pow_of_factorization_eq_single nor.pos.ne' (Finsupp.ext fun p => by
    by_cases n : p = 229
    · rw [n, Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne n]
    by_cases hp : p.Prime
    · exact_mod_cast (unram h act art hp n).1
    · exact Nat.factorization_eq_zero_of_not_prime _ hp)
  obtain ⟨one, bad⟩ := (ram h act art).resolve_left fun z => by
    rw [Nat.cast_eq_zero.1 z, pow_zero] at lev
    subst lev
    have := (good (p := 7) (by norm_num) (by norm_num)).2 (by norm_num)
    rw [Subsingleton.elim ((7 : ℕ) : ZMod 1) 1, map_one] at this
    norm_num at this
  rw [Nat.cast_eq_one.1 one, pow_one] at lev
  subst lev
  refine ⟨χ, f, b, η, nor, fun p hp => ?_⟩
  by_cases n : p = 229
  · subst n
    have := Fact.mk hq
    have z : χ (229 : ℕ) = 0 := by rw [ZMod.natCast_self, χ.map_zero]
    refine ⟨?_, z.trans (by norm_num)⟩
    have m : (1 : ℂ) ∈ two (b 229) (χ (229 : ℕ)) := Multiset.mem_of_mem_filter (Multiset.mem_of_le bad.ge (Multiset.mem_singleton_self _))
    have := (Polynomial.mem_roots'.1 m).2
    rw [z] at this
    rw [counts.2.2]
    simp at this
    linear_combination -this
  refine ⟨(good hp n).1, ?_⟩
  by_cases o : p = 2
  · subst o
    have := (good (p := 2063) (by norm_num) (by norm_num)).2 (by norm_num)
    rwa [(ZMod.natCast_eq_natCast_iff' 2063 2 229).2 (by norm_num), jacobiSym.mod_left' (a₂ := (2 : ℕ)) (by norm_num)] at this
  · exact (good hp n).2 o

theorem s_dihedral (_ : MainClauses.ArithmeticGeometry.MaassFormsAdelic.Result) (_ : GeneralLinearForms.MainStatements₂.Result) (F : GeneralLinearForms.MainStatements₂.AllFieldsComplements) : Dihedral := dihedral_of F.free.classical.newforms

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
