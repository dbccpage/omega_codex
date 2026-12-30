import Gln.Results.Clauses.AutomorphicForms.MaassForms.EigenvaluesAndCoefficients
import Gln.Results.Clauses.AutomorphicForms.MaassForms.AdelicEigenforms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex Polynomial
open UpperHalfPlane hiding I
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open Quarter (maassHecke)
open FiniteCoverTheory.Statement (heckePolynomial)

theorem prime_norm_place_rat (v : RamanujanSelberg.Pl ℚ) : (nm v).Prime := (Newform.nm_prime_and_mem_asIdeal (.refl ℚ) v).1

theorem eventually_cofinite_norm_of_eventually_prime {K : Type} [Field K] [NumberField K] (σ : K ≃+* ℚ) {Q : ℕ → Prop} (h : ∀ᶠ p : ℕ in atTop, p.Prime → Q p) : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, Q (nm v) :=
  ((Newform.nm_injective₂ σ).tendsto_cofinite.eventually (Nat.cofinite_eq_atTop.symm ▸ h)).mono fun v m => m (Newform.nm_prime_and_mem_asIdeal σ v).1

theorem eventually_prime {Q : ℕ → Prop} (h : ∀ᶠ v : RamanujanSelberg.Pl ℚ in cofinite, Q (nm v)) : ∀ᶠ p : ℕ in atTop, p.Prime → Q p := by
  rw [← Nat.cofinite_eq_atTop]
  refine ((eventually_cofinite.1 h).image nm).subset fun p m => ?_
  obtain ⟨hp, no⟩ := Classical.not_imp.1 m
  obtain ⟨v, rfl⟩ := exists_place hp
  exact ⟨v, no, rfl⟩

theorem eventually_away {N : ℕ} (pos : 0 < N) : ∀ᶠ v : RamanujanSelberg.Pl ℚ in cofinite, ¬nm v ∣ N :=
  eventually_cofinite_norm_of_eventually_prime (.refl ℚ) (Q := fun p => ¬p ∣ N) ((eventually_gt_atTop N).mono fun _ lt _ => Nat.not_dvd_of_pos_of_lt pos lt)

theorem two_inj {t d t' d' : ℂ} (h : two t d = two t' d') : t = t' ∧ d = d' :=
  ⟨(two_sum t d).1.symm.trans (h ▸ (two_sum t' d').1), (two_sum t d).2.1.symm.trans (h ▸ (two_sum t' d').2.1)⟩

variable {N M : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M} {κ κ' : Kind} {f g : ℍ → ℂ} {a b : ℕ → ℂ} {e e' : ℕ} {η η' : ℂ}

theorem monic_two (v : RamanujanSelberg.Pl ℚ) : monic (two (a (nm v)) (χ (nm v))) = heckePolynomial χ a 0 v := by
  show _ = X ^ 2 - C (a (nm v)) * X + C (χ (nm v) * (nm v : ℂ) ^ (0 : ℤ))
  obtain ⟨x, y, s, p, h⟩ := Newform.two_eq (a (nm v)) (χ (nm v))
  rw [h, zpow_zero, mul_one, ← s, ← p]
  simp only [monic, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton, Multiset.prod_singleton, map_add, map_mul]
  ring

theorem normal_neg {t : ℝ} (h : Normal (.maass (-t)) χ f b e η) : Normal (.maass t) χ f b e η := by
  have form (L) (ω : DirichletCharacter ℂ L) (u) : IsForm (.maass (-t)) ω u ↔ IsForm (.maass t) ω u := by simp [IsForm]
  have w : (Kind.maass (-t)).W = (Kind.maass t).W := funext fun y => by simp [Kind.W]
  exact ⟨⟨⟨h.pos, (form ..).1 h.form, h.ne, h.eigen⟩, fun u ⟨L, d, ω, v, a, b, c, e⟩ => h.new u ⟨L, d, ω, v, a, b, (form ..).2 c, e⟩⟩,
    ⟨h.coeff.1, h.coeff.2.imp fun c m => ⟨⟨m.1.1, m.1.2.1, w ▸ m.1.2.2⟩, m.2⟩⟩, h.all, h.parity, h.fricke⟩

theorem refl_dil (κ : Kind) {d : ℕ} (pos : 0 < d) : κ.refl (dil g d) = dil (κ.refl g) d := by
  cases κ with
  | hol => rfl
  | maass t =>
    funext z
    show g (ofComplex (d * (J • z : ℍ))) = g (J • ofComplex (d * z))
    rw [coe_J_smul, J_smul, ofComplex_apply_of_im_pos (z := d * z) (by simpa using mul_pos (Nat.cast_pos.2 pos) z.im_pos)]
    simp

variable (R : GeneralLinearForms.MainStatements₂.Result) (F : GeneralLinearForms.MainStatements₂.AllFieldsComplements)
include R F

theorem unique (h : Normal κ χ f b e η) (h' : Normal κ' ψ g a e' η') (s : Alike χ b ψ a) : N = M ∧ f = g := by
  obtain ⟨ρ, A, -⟩ := F.free.classical.correspondence.forth _ _ _ _ _ _ _ h
  obtain ⟨ρ', A', -⟩ := F.free.classical.correspondence.forth _ _ _ _ _ _ _ h'
  obtain rfl : ρ = ρ' := Multiset.singleton_inj.1 ((R.fields ℚ).foundations.unique _ _ ((eventually_cofinite_norm_of_eventually_prime (.refl ℚ) s).mono fun v m => by
    rw [Isobaric.roots, Isobaric.roots, Multiset.singleton_bind, Multiset.singleton_bind, (A.finite v).1, (A'.finite v).1, Classical2.roots, Classical2.roots, m.1, m.2]))
  have sq : κ.s ^ 2 = κ'.s ^ 2 := by
    simpa [sq] using congrArg Multiset.prod ((A.exponents (algebraMap ℚ ℂ)).symm.trans (A'.exponents _))
  have sh : κ.shifts e 1 = κ'.shifts e' 1 := A.completion.1.elim fun _ c => A'.completion.2 _ _ _ c.1
  have mixed (w t i j) (x : (Kind.hol w).s ^ 2 = (Kind.maass t).s ^ 2) (y : (Kind.hol w).shifts i 1 = (Kind.maass t).shifts j 1) : False := by
    have x' : ((w : ℝ) / 2) ^ 2 = -t ^ 2 := by
      simp only [Kind.s, mul_pow, I_sq, mul_neg, mul_one] at x
      exact ofReal_injective (by push_cast; exact x)
    obtain rfl : w = 0 := by
      have : (w : ℝ) = 0 := by nlinarith [sq_nonneg t, sq_nonneg (w : ℝ)]
      exact_mod_cast this
    obtain rfl : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg (((0 : ℕ) : ℝ) / 2)]
    have : (1 : ℂ) = 2 * (j % 2 : ℕ) := by simpa [Kind.shifts, two_mul] using congrArg Multiset.sum y
    have : 1 = 2 * (j % 2) := by exact_mod_cast this
    omega
  refine F.free.classical.newforms.atkinLehner.unique h ?_ s (e' := e') (η' := η')
  rcases κ with w | t <;> rcases κ' with w' | t'
  · have : ((w : ℝ) / 2) ^ 2 = ((w' : ℝ) / 2) ^ 2 := by
      simp only [Kind.s] at sq
      exact ofReal_injective (by push_cast; exact sq)
    obtain rfl : w = w' := by simpa using (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 this
    exact h'
  · exact (mixed _ _ _ _ sq sh).elim
  · exact (mixed _ _ _ _ sq.symm sh.symm).elim
  · have : t' ^ 2 = t ^ 2 := by
      simp only [Kind.s, mul_pow, I_sq, mul_neg, mul_one, neg_inj] at sq
      exact_mod_cast sq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with rfl | rfl
    exacts [h', normal_neg h']

variable (inf : St_inflation) (fin : St_finite) (w : DefinitionsAgree χ)
include inf fin w

theorem isArtinOf (h : IsEigenform (.maass 0) χ f a) (same : ∀ p : ℕ, p.Prime → ¬p ∣ N → Classical2.roots ψ b p = two (a p) (χ p)) {r : GaloisRep ℚ ℂ 2}
    (irr : Simple fun σ => (r σ).val) (B : BelongsTo ψ b e r) : IsArtinOf χ a ψ b e r := by
  have finite (r : GaloisRep ℚ ℂ 2) : (Set.range r).Finite := by
    obtain ⟨E, _, _, _, S, i⟩ := (fin 2 r).1
    exact ((inf.2 2 E S).2 r i).1.symm ▸ Set.finite_range _
  obtain ⟨E, _, _, _, S, i, art, cj⟩ := id B
  obtain ⟨-, poly, cc⟩ := (inf.2 2 E S).2 r i
  have unr (v : RamanujanSelberg.Pl ℚ) (no : ¬nm v ∣ N) : HasPolynomial r v (heckePolynomial χ a 0 v) := by
    rw [← monic_two, ← same _ (prime_norm_place_rat v) no]
    exact poly _ _ art v (by rw [same _ (prime_norm_place_rat v) no, (two_sum _ _).2.2])
  obtain ⟨x, y⟩ := ((w.zero f).2 _).2 ⟨rfl, h.ne, quarter_eq ▸ (h.form : IsMaassForm _ _ _)⟩
  obtain ⟨ρ, r₀, tied, att, det, sgn⟩ := F.free.least.quarter N χ _ _ x y
  have rt (v : RamanujanSelberg.Pl ℚ) (no) := tied_roots (R.fields ℚ).foundations tied v no (hecke_eq χ f (prime_norm_place_rat v) 0 ▸ h.eigen _ (prime_norm_place_rat v) no)
  have uniq (r' : GaloisRep ℚ ℂ 2) (m : ∀ᶠ v in cofinite, HasPolynomial r' v (heckePolynomial χ a 0 v)) : ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹ := by
    obtain ⟨L, -, laws⟩ := F.group
    refine (fin 2 r).2 r' fun σ => ?_
    obtain ⟨z, rfl⟩ := L.onto σ
    have key (u : GaloisRep ℚ ℂ 2) (m : ∀ᶠ v in cofinite, HasPolynomial u v (heckePolynomial χ a 0 v)) :=
      (laws ℚ).2.1.least.parameter 2 u {ρ} (.id _) z (L.gal z) (finite u) ((m.and (eventually_away h.pos)).mono fun v m => by
        rw [Isobaric.roots, Multiset.singleton_bind, (rt v m.2).2, monic_two]
        exact m.1) fun _ => rfl
    exact (key r' m).symm.trans (key r ((eventually_away h.pos).mono unr))
  obtain ⟨A, hA⟩ := uniq r₀ ((eventually_away h.pos).mono fun v no => by
    rw [← monic_two, ← (rt v no).2]
    exact att.unramified v (rt v no).1)
  refine ⟨finite r, irr, B, unr, fun σ ζ c p q => ?_, fun σ m => ?_, fun r' => ⟨uniq r', fun ⟨A, hA⟩ => (eventually_away h.pos).mono fun v no P p q σ => ?_⟩⟩
  · rw [← det σ ζ c p q, hA, Units.val_mul, Units.val_mul, Matrix.det_units_conj]
  · obtain ⟨τ, s, c, eq⟩ := cc σ m
    have tr := (cj.resolve_left fun z => nomatch z.1).2 τ s c
    have pm : r σ = 1 ∨ r σ = -1 := (m.elim (sgn σ)).imp (fun z => by simpa [hA, mul_inv_eq_iff_eq_mul] using z) fun z => by
      rw [hA, mul_inv_eq_iff_eq_mul, neg_one_mul, ← mul_neg_one] at z
      exact mul_left_cancel z
    rw [← eq] at tr
    rcases pm with z | z <;> rcases e.even_or_odd with p | p <;> simp only [z, p.neg_one_pow] at tr ⊢ <;> first | rfl | (norm_num at tr)
  · rw [hA]
    exact ⟨fun m => by simp [(unr v no P p q σ).1 m], fun m => by
      rw [Units.val_mul, Units.val_mul, ← (unr v no P p q σ).2 m]
      simpa using Matrix.charpoly_units_conj A (r σ).val⟩

omit R F inf fin w in
theorem simple_iff {E : Type} [Field E] [NumberField E] {r : GaloisRep ℚ ℂ 2} {S : Gal(E/ℚ) →* GL (Fin 2) ℂ} (h : Set.range r = Set.range S) :
    (Simple fun σ => (r σ).val) ↔ Simple fun σ => (S σ).val :=
  and_congr_right' (forall_congr' fun _ => imp_congr_left
    ⟨fun m s => (h.ge ⟨s, rfl⟩).elim fun σ e => show ∀ x ∈ _, (S s).val.mulVec x ∈ _ from e ▸ m σ,
     fun m s => (h.le ⟨s, rfl⟩).elim fun σ e => show ∀ x ∈ _, (r s).val.mulVec x ∈ _ from e ▸ m σ⟩)

theorem source (G : Newform.LocalGlobal) (co : ∀ t M (ψ : DirichletCharacter ℂ M) g b e η, Normal (.maass t) ψ g b e η → Coefficients ψ t g b e)
    (h : IsEigenform κ χ f a) : ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, IsSource χ κ f a ψ g b e η := by
  have O := (R.fields ℚ).foundations
  obtain ⟨M, ψ, g, b, e, η, new, like, dvd, span⟩ := F.free.classical.newforms.atkinLehner.source h
  obtain ⟨ρ, att, only⟩ := F.free.classical.correspondence.forth _ _ _ _ _ _ _ new
  obtain ⟨φ₀, ad₀, lev₀⟩ := F.free.classical.dictionary.eigenforms κ N χ f a h
  have sat {φ} (ad : IsAdelisation₂ χ a κ.s κ.k f φ) := (eventually_away h.pos).mono fun v no => (ad.sat v _ no).2 rfl
  have ae : ρ.roots =ᶠ[cofinite] fun v => two (a (nm v)) (χ (nm v)) := ((eventually_cofinite_norm_of_eventually_prime (.refl ℚ) like).and (eventually_away new.pos)).mono fun v m => by
    rw [(att.finite v).1, roots_eq b (prime_norm_place_rat v) m.2, m.1.1, m.1.2]
  obtain ⟨_, _, mem₀, one₀⟩ := exists_cusp O two_pos ad₀.cusp lev₀.1 (sat ad₀)
  have same (p : ℕ) (hp : p.Prime) (no : ¬p ∣ N) : Classical2.roots ψ b p = two (a p) (χ p) := by
    obtain ⟨v, rfl⟩ := exists_place hp
    rw [← (att.finite v).1, (one₀ ρ).1 ae]
    exact (((O.invariants _).satake v _).1 ⟨φ₀, mem₀, (ad₀.sat v _ no).2 rfl⟩).2
  have eq (p : ℕ) (hp : p.Prime) (no : ¬p ∣ N) := two_inj ((roots_eq b hp fun d => no (d.trans dvd)).symm.trans (same p hp no))
  refine ⟨M, ψ, g, b, e, η, new, ⟨dvd, ?_⟩, fun p hp no => (eq p hp no).1.symm, ?_, span, ?_, fun κ' M' ψ' g' b' e' η' new' like' => unique R F new' new
    ((like.and like').mono fun p m hp => ⟨(m.1 hp).1.trans (m.2 hp).1.symm, (m.1 hp).2.trans (m.2 hp).2.symm⟩),
    ⟨⟨φ₀, ad₀, lev₀⟩, ρ, fun ρ' => ⟨only ρ', fun z => z ▸ att⟩, ?_, fun φ ad lev => ?_⟩, fun k _ σ => ?_, ?_⟩
  · have := NeZero.of_pos h.pos
    have all (n : ℕ) (c : n.Coprime N) : n ≠ 0 → ψ n = χ n := by
      induction n using Nat.recOnMul with
      | zero => exact fun z => (z rfl).elim
      | one => simp
      | prime p hp => exact fun _ => (eq p hp (hp.coprime_iff_not_dvd.1 c)).2
      | mul x y hx hy =>
        intro z
        rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, hx c.coprime_mul_right (left_ne_zero_of_mul z), hy c.coprime_mul_left (right_ne_zero_of_mul z)]
    refine MulChar.ext fun u => ?_
    have := all (u.val.val + N) (by simpa using ZMod.val_coe_unit_coprime u) (by have := h.pos; omega)
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.cast_eq_val]
    simpa [(ZMod.natCast_eq_zero_iff N M).2 dvd] using this
  · rintro t n rfl c
    have prod := (co t M ψ g b e η new).product
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    rcases eq_or_ne n 0 with rfl | n0
    · rw [show b 0 = 0 from new.coeff.2.elim fun c hc => by simp [hc.2 0]]
      exact funext fun z => by simp [maassHecke]
    rcases eq_or_ne n 1 with rfl | n1
    · rw [hecke_one, new.coeff.1, one_smul]
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd n1
    have lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left n0.bot_lt) hp.one_lt
    have no := hp.coprime_iff_not_dvd.1 c.coprime_mul_right
    have rel := w.relation t f p m h.form hp
    have P := prod p m
    rw [ih m lt c.coprime_mul_left, hecke_smul, ← hecke_eq χ f hp t, h.eigen p hp no, smul_smul, ← (eq p hp no).1, mul_comm, P] at rel
    split_ifs at rel with d
    · rw [ih _ ((Nat.div_le_self _ _).trans_lt lt) (c.coprime_mul_left.coprime_div_left d), Nat.gcd_eq_left d, hp.sum_divisors, smul_smul, sq,
        Nat.mul_div_mul_left _ _ hp.pos, (eq p hp no).2, add_smul, add_comm] at rel
      simpa using (add_right_cancel rel).symm
    · rw [hp.coprime_iff_not_dvd.2 d] at rel
      simpa using rel.symm
  · refine Submodule.span_induction (p := fun u _ => κ.refl u = (-1 : ℂ) ^ e • u) ?_ ?_ (fun u v _ _ a b => ?_) (fun c u _ a => ?_) span
    · rintro _ ⟨d, hd, rfl⟩
      rw [refl_dil κ (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd h.pos)), new.parity.2]
      rfl
    · rw [smul_zero]
      cases κ <;> rfl
    · rw [smul_add, ← a, ← b]
      cases κ <;> rfl
    · rw [smul_comm, ← a]
      cases κ <;> rfl
  · rintro t rfl
    have into (ρ') (m : Least2.Tied χ {(Kind.maass t).s, -(Kind.maass t).s} (lift f) ρ') : ρ' = ρ := ((one₀ ρ').1 ((eventually_away h.pos).mono fun v no =>
      (tied_roots O m v no (hecke_eq χ f (prime_norm_place_rat v) t ▸ h.eigen _ (prime_norm_place_rat v) no)).2)).trans ((one₀ ρ).1 ae).symm
    obtain ⟨ρ₁, m⟩ := F.free.least.maass N χ _ _ (((w.eigenforms f a).2 t).1 h).1
    exact fun ρ' => ⟨into ρ', fun z => z ▸ into ρ₁ m ▸ m⟩
  · obtain ⟨_, _, mem, one⟩ := exists_cusp O two_pos ad.cusp lev.1 (sat ad)
    rw [(one ρ).1 ae]
    exact ⟨φ, mem, .rfl⟩
  · obtain ⟨P, i, c, hi, hc, eig, vec⟩ := exists_vector O ad₀.cusp (sat ad₀) k σ
    obtain ⟨P', iff, lg⟩ := G.2.2 k ⟨σ⟩ κ M ψ g b e η new
    have swap (A : AutomorphicTensorProduct.Isob k) : Newform.HasEigenvalues χ a A ↔ Newform.HasEigenvalues ψ b A :=
      and_congr_right' (eventually_congr ((eventually_cofinite_norm_of_eventually_prime σ like).mono fun v m => by rw [m.1, m.2]))
    obtain rfl := Multiset.singleton_inj.1 ((iff _).1 ((swap _).1 eig))
    exact ⟨P, i, c, hi, hc, fun A => (swap A).trans (iff A), lg, fun φ ad lev => vec φ ad.cusp lev.1 (sat ad)⟩
  · rintro rfl
    obtain ⟨E, _, _, _, S, -, irr, B⟩ := F.free.classical.newforms.toArtin _ _ _ _ _ _ _ new (.inr rfl)
    obtain ⟨⟨r, i⟩, all⟩ := inf.2 2 E S
    exact ⟨r, isArtinOf R F inf fin w h same ((simple_iff (all r i).1).2 irr) ⟨E, _, _, ‹_›, S, i, B⟩⟩

omit w in
theorem converse (fr : FiniteCoverTheory.Statement.FrobeniusExists) (w : ∀ N > 0, ∀ χ : DirichletCharacter ℂ N, DefinitionsAgree χ) : Converse := fun r irr even => by
  obtain ⟨E, _, _, _, S, i⟩ := (fin 2 r).1
  obtain ⟨rg, -, cc⟩ := (inf.2 2 E S).2 r i
  obtain ⟨κ, N, χ, f, b, e, η, new, B, -⟩ := F.free.classical.newforms.ofArtin E S ((simple_iff rg).1 irr)
  obtain rfl : κ = .maass 0 := (B.2.resolve_left fun z => by
    obtain ⟨σ, m⟩ := inf.1
    obtain ⟨τ, s, c, eq⟩ := cc σ m
    have tr := z.2 τ s c
    have det := even σ m
    have sq : (S s).val * (S s).val = 1 := by
      rw [← Units.val_mul, ← map_mul, show s * s = 1 from AlgEquiv.ext fun y => τ.injective (by simp [c]), map_one, Units.val_one]
    have := congrFun₂ sq 0 0
    rw [eq, Matrix.det_fin_two] at det
    rw [Matrix.trace_fin_two] at tr
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at this
    exact two_ne_zero (α := ℂ) (by linear_combination (S s).val 0 0 * tr - this - det)).1
  have A := isArtinOf R F inf fin (w N new.pos χ) new.toIsEigenform (fun _ => roots_eq b) irr ⟨E, _, _, ‹_›, S, i, B⟩
  refine ⟨N, χ, f, b, e, η, new, A, fun κ M ψ g a e' η' new' m => unique R F new' new
    (eventually_prime (Q := fun p => b p = a p ∧ χ p = ψ p) ((m.and (eventually_away new.pos)).mono fun v m => two_inj ?_))⟩
  obtain ⟨P, p, q, σ, fro⟩ := fr ℚ v
  have := ((A.unramified v m.2 P p q σ).2 fro).symm.trans ((m.1 P p q σ).2 fro)
  rw [← monic_two, ← monic_two] at this
  simpa only [monic, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots this

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
