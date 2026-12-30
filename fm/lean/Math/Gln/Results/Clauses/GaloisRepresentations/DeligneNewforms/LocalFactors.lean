import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.Statement
import Gln.Results.Clauses.AutomorphicForms.Newforms.Assembly
import Gln.Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Gln.Results.Clauses.LFunctions.Varieties.EulerFactors
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.SatakeParametersWeights
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.IsobaricSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex Polynomial FontaineMazurTheory.Automorphy.CMFields

noncomputable section
namespace MainClauses.ArithmeticGeometry.Deligne
open GeneralLinearForms.MainStatements₂.Classical2 ReciprocityAllWeights.GaloisAwayFromEll ReciprocityAllWeights.LocalGlobalCompatibility
open CharactersWithLocalConditions (Fld Qb)

theorem coefficients {Z : Multiset ℂ} {q : ℕ} (lt : 1 < q) (card : Z.card ≤ 2) {a d : ℂ}
    (h : ∀ s : ℂ, (Z.map fun α => 1 - α * (q : ℂ) ^ (-s)).prod = 1 - a * (q : ℂ) ^ (-s) + d * ((q : ℂ) ^ (-s)) ^ 2) :
    Z.sum = a ∧ (Z.card = 2 ∧ Z.prod = d ∨ Z.card < 2 ∧ d = 0) := by
  have q0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q1 : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast lt.ne')
  have key (x y : ℂ) (e : ∀ X : ℂ, (Z.map fun α => 1 - α * X).prod = 1 - x * X + y * X ^ 2) : x = a ∧ y = d := by
    have h0 := h 0
    have h1 := h (-1)
    rw [e, neg_zero, cpow_zero] at h0
    rw [e, neg_neg, cpow_one] at h1
    have : y = d := mul_left_cancel₀ (mul_ne_zero q0 q1) (by linear_combination h1 - q * h0)
    exact ⟨by linear_combination this - h0, this⟩
  obtain z | z | z : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 := by omega
  · obtain rfl := Multiset.card_eq_zero.1 z
    have := key 0 0 (by simp)
    exact ⟨by simpa using this.1, .inr ⟨by simp, this.2.symm⟩⟩
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 z
    have := key x 0 (by simp)
    exact ⟨by simpa using this.1, .inr ⟨by simp, this.2.symm⟩⟩
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 z
    have := key (x + y) (x * y) fun X => by simp; ring
    exact ⟨by simpa using this.1, .inl ⟨rfl, by simpa using this.2⟩⟩

theorem pol_two {Z : Multiset ℂ} (card : Z.card = 2) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol Z = X ^ 2 - C Z.sum * X + C Z.prod := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 card
  simp [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol]
  ring

theorem chi_ne_zero {N p : ℕ} (χ : DirichletCharacter ℂ N) (hp : p.Prime) : χ p ≠ 0 ↔ ¬p ∣ N := by
  rw [← hp.coprime_iff_not_dvd, ← ZMod.isUnit_iff_coprime]
  exact ⟨fun h => by_contra fun n => h (χ.map_nonunit n), fun h => (h.map χ).ne_zero⟩

theorem sqrtNat_pow {p : ℕ} (_pos : 0 < p) (w : ℕ) : rt p ^ w = (p : ℂ) ^ ((w : ℂ) / 2) ∧ (rt p ^ w) ^ 2 = p ^ w := by
  have sq : rt p ^ 2 = p := by rw [rt, ← ofReal_pow, Real.sq_sqrt p.cast_nonneg, ofReal_natCast]
  refine ⟨?_, by rw [pow_right_comm, sq]⟩
  rw [rt, Real.sqrt_eq_rpow, ofReal_cpow p.cast_nonneg, ofReal_natCast, ← cpow_nat_mul]
  congr 1
  push_cast
  ring

def traceOfConj (e : ℕ) : Kind → ℂ | .hol _ => 0 | .maass _ => 2 * (-1) ^ e

theorem shifts_hol (w e : ℕ) : (Kind.hol w).shifts e 1 = {(w : ℂ) / 2, (w : ℂ) / 2 + 1} := by simp [Kind.shifts]
theorem shifts_maass {e : ℕ} (le : e ≤ 1) : (Kind.maass 0).shifts e 1 = {(e : ℂ), (e : ℂ)} := by
  simp [Kind.shifts, Multiset.range_succ, Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)]

theorem kind_eq {κ κ' : Kind} {w e e' : ℕ} (a : IsAlgebraic κ w) (a' : IsAlgebraic κ' w) (le : e ≤ 1) (le' : e' ≤ 1) (h : κ.shifts e 1 = κ'.shifts e' 1) :
    traceOfConj e κ = traceOfConj e' κ' := by
  have no {e : ℕ} (le : e ≤ 1) : (Kind.hol 0).shifts 0 1 ≠ (Kind.maass 0).shifts e 1 := fun h => by
    have := congrArg Multiset.sum h
    rw [shifts_hol, shifts_maass le] at this
    have : ((1 : ℕ) : ℂ) = (e + e : ℕ) := by simpa using this
    have := Nat.cast_injective this
    omega
  obtain rfl | ⟨rfl, rfl⟩ := a
  · obtain rfl | ⟨rfl, rfl⟩ := a'
    · rfl
    · exact (no le' h).elim
  · obtain rfl | ⟨rfl, -⟩ := a'
    · exact (no le h.symm).elim
    · have := congrArg Multiset.sum h
      rw [shifts_maass le, shifts_maass le'] at this
      have : ((e + e : ℕ) : ℂ) = (e' + e' : ℕ) := by simpa using this
      have := Nat.cast_injective this
      rw [show e = e' by omega]

theorem res_cons (a φ) : AutomorphicRepresentationsGL.restrictRealParameterToComplex (a ::ₘ φ) = AutomorphicRepresentationsGL.restrictRealParameterToComplex {a} + AutomorphicRepresentationsGL.restrictRealParameterToComplex φ := by
  rw [← Multiset.singleton_add]; exact Multiset.add_bind ..

theorem res_eq_zero {φ} (h : (AutomorphicRepresentationsGL.restrictRealParameterToComplex φ).card = 0) : φ = 0 := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ _ => rcases a with ⟨a | a, x⟩ <;> simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex] at h

theorem real {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {w : ℕ} (h : AutomorphicRepresentationsGL.restrictRealParameterToComplex φ = {((w : ℤ), 0), (-(w : ℤ), 0)}) : ∃ κ e, IsAlgebraic κ w ∧ (e = 0 ∨ e = 1 ∧ κ.k = 0) ∧
    φ.bind LocalLanglandsTheory.Arch.shR = κ.shifts e 1 ∧ (φ.map traceOfJ).sum = traceOfConj e κ := by
  have card : (AutomorphicRepresentationsGL.restrictRealParameterToComplex φ).card = 2 := congrArg Multiset.card h
  have mem (a) (m : a ∈ AutomorphicRepresentationsGL.restrictRealParameterToComplex φ) : a.1.natAbs = w ∧ a.2 = 0 := by
    rw [h] at m
    rcases Multiset.mem_cons.1 m with rfl | m
    · simp
    · rw [Multiset.mem_singleton.1 m]
      simp
  clear h
  induction φ using Multiset.induction_on with
  | empty => simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex] at card
  | cons a φ _ =>
  rw [res_cons, Multiset.card_add] at card
  rcases a with ⟨⟨b, t⟩ | ⟨n, t⟩, x⟩
  · have z := mem (0, x + t * I) (by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex])
    obtain rfl : 0 = w := z.1
    replace z : (x : ℂ) + t * I = 0 := z.2
    induction φ using Multiset.induction_on with
    | empty => simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex] at card
    | cons a φ _ =>
    rw [res_cons, Multiset.card_add] at card
    rcases a with ⟨⟨b', t'⟩ | ⟨n, t'⟩, x'⟩
    · have z' : (x' : ℂ) + t' * I = 0 := (mem (0, x' + t' * I) (by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex])).2
      obtain rfl : φ = 0 := res_eq_zero (by
        have one (c x) : (AutomorphicRepresentationsGL.restrictRealParameterToComplex {(.inl c, x)}).card = 1 := by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
        rw [one, one] at card
        omega)
      cases b <;> cases b'
      · exact ⟨.maass 0, 0, .inr ⟨rfl, rfl⟩, .inl rfl, by simp [shifts_maass, LocalLanglandsTheory.Arch.shR, z, z'], by simp [traceOfJ, traceOfConj]; norm_num⟩
      · exact ⟨.hol 0, 0, .inl rfl, .inl rfl, by simp [shifts_hol, LocalLanglandsTheory.Arch.shR, z, z'], by simp [traceOfJ, traceOfConj]⟩
      · exact ⟨.hol 0, 0, .inl rfl, .inl rfl, by simp [shifts_hol, LocalLanglandsTheory.Arch.shR, z, z']; exact Multiset.cons_swap .., by simp [traceOfJ, traceOfConj]⟩
      · exact ⟨.maass 0, 1, .inr ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩, by simp [shifts_maass, LocalLanglandsTheory.Arch.shR, z, z'], by simp [traceOfJ, traceOfConj]; norm_num⟩
    · exact absurd (mem (((n : ℕ) : ℤ), x' + t' * I) (by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex])).1 n.pos.ne'
  · have z := mem (((n : ℕ) : ℤ), x + t * I) (by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex])
    obtain rfl : (n : ℕ) = w := z.1
    replace z : (x : ℂ) + t * I = 0 := z.2
    obtain rfl : φ = 0 := res_eq_zero (by
      have two : (AutomorphicRepresentationsGL.restrictRealParameterToComplex {(.inr (n, t), x)}).card = 2 := by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
      omega)
    exact ⟨.hol n, 0, .inl rfl, .inl rfl, by simp [shifts_hol, LocalLanglandsTheory.Arch.shR, z], by simp [traceOfJ, traceOfConj]⟩

theorem involution {E : Type} [Field E] [CharZero E] {M : Matrix (Fin 2) (Fin 2) E} (sq : M * M = 1) :
    (M.det = -1 ↔ M.trace = 0) ∧ ∀ e : ℕ, M.trace = 2 * (-1) ^ e → M = (-1) ^ e := by
  have h (i j) := congrFun (congrFun sq i) j
  have a := h 0 0
  have b := h 0 1
  have c := h 1 0
  have d := h 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a b c d
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  refine ⟨⟨fun k => pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination a + d + 2 * k), fun k => by linear_combination M 0 0 * k - a⟩, fun e k => ?_⟩
  have u : ((-1 : E) ^ e) ^ 2 = 1 := by rw [pow_right_comm]; simp
  rw [show (-1 : Matrix (Fin 2) (Fin 2) E) ^ e = ((-1 : E) ^ e) • 1 by
    rw [← neg_one_smul E (1 : Matrix (Fin 2) (Fin 2) E), _root_.smul_pow, one_pow]]
  generalize (-1 : E) ^ e = x at k u ⊢
  have b0 : M 0 1 = 0 := by linear_combination x / 2 * b - x / 2 * M 0 1 * k - M 0 1 * u
  have c0 : M 1 0 = 0 := by linear_combination x / 2 * c - x / 2 * M 1 0 * k - M 1 0 * u
  have ad : M 0 0 = M 1 1 := by linear_combination x / 2 * (a - d) - x / 2 * (M 0 0 - M 1 1) * k - (M 0 0 - M 1 1) * u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b0, c0]
  · linear_combination k / 2 + ad / 2
  · linear_combination k / 2 - ad / 2

variable {k : Fld} [NumberField k] {κ : Kind} {w N : ℕ} {χ : DirichletCharacter ℂ N} {b : ℕ → ℂ} {e : ℕ} {η : ℂ} {D : LocalFactors k}
  {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ)} {R : Gal(Qb/k) →* GL (Fin 2) (PadicAlgCl ℓ)}

theorem exists_frobenius (v : AutomorphicTensorProduct.Pl k) {𝔓 : Ideal (𝓞 Qb)} (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver v.asIdeal) :
    ∃ g : Gal(Qb/k), ∀ x : 𝓞 Qb, g • x - x ^ nm v ∈ 𝔓 := by
  have q : (WeilDeligneTheory.ptP k inferInstance 𝔓 max).q = Ideal.absNorm (WeilDeligneTheory.ptP k inferInstance 𝔓 max).v.asIdeal := (WeilDeligneTheory.weil.phi _).2.2.2
  rw [← (WeilDeligneTheory.ptP k inferInstance 𝔓 max).ov] at q
  replace q : GaloisComparison.qq k 𝔓 = nm v := q.trans (congrArg Ideal.absNorm lies.over.symm)
  obtain ⟨φ, fix, frob⟩ := WeilDeligneTheory.ex_frob k 𝔓
  obtain ⟨s, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict fix
  exact ⟨s, fun x => by rw [← q]; exact frob x⟩

theorem away (H : IsHeckeFactors κ w χ b e η D) (S : IsSerreFactors σ R D w) {v : AutomorphicTensorProduct.Pl k} (hp : (nm v).Prime) (no : (ℓ : 𝓞 k) ∉ v.asIdeal)
    {𝔓 : Ideal (𝓞 Qb)} (max : 𝔓.IsMaximal) (lies : 𝔓.LiesOver v.asIdeal) {g : Gal(Qb/k)} (frob : ∀ x : 𝓞 Qb, g • x - x ^ nm v ∈ 𝔓) :
    (∃ Q, FontaineMazurTheory.HasCharpolyOn (R g⁻¹).val (FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(Qb/k))) Q ∧ (Q.map σ.toRingHom).roots.sum = coefficient w b (nm v)) ∧
    (¬nm v ∣ N ↔ ∀ g ∈ 𝔓.inertia Gal(Qb/k), R g = 1) ∧ (¬nm v ∣ N → (R g⁻¹).val.charpoly.map σ.toRingHom = heckePolynomial w χ b (nm v)) := by
  obtain ⟨Q, hQ, eq⟩ := S.away v no
  replace hQ := hQ 𝔓 max lies g frob
  have card : (Q.map σ.toRingHom).roots.card = Module.finrank (PadicAlgCl ℓ) (FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(Qb/k))) := by
    obtain ⟨_, rfl⟩ := hQ
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, LinearMap.charpoly_natDegree]
  have two : Module.finrank (PadicAlgCl ℓ) (Fin 2 → PadicAlgCl ℓ) = 2 := by simp
  obtain ⟨sum, prod⟩ := coefficients hp.one_lt (card.trans_le ((Submodule.finrank_le _).trans_eq two)) fun s => (eq s).symm.trans (H.euler v s)
  have d0 : χ (nm v) * (nm v : ℂ) ^ w ≠ 0 ↔ ¬nm v ∣ N := by
    rw [← chi_ne_zero χ hp, mul_ne_zero_iff, and_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))]
  have top (n : ¬nm v ∣ N) (x) : x ∈ FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(Qb/k)) := by
    rw [Submodule.eq_top_of_finrank_eq (card.symm.trans ((prod.resolve_right fun z => d0.2 n z.2).1.trans two.symm))]
    trivial
  refine ⟨⟨Q, hQ, sum⟩, ⟨fun n g m => Units.ext (Matrix.toLin'.injective (LinearMap.ext fun x => ?_)), fun u => d0.1 ?_⟩, fun n => ?_⟩
  · simpa using top n x g m
  · have all (x) : x ∈ FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(Qb/k)) := fun g m => by simp [u g m]
    rw [show FontaineMazurTheory.fixedVectors R (𝔓.inertia Gal(Qb/k)) = ⊤ from eq_top_iff.2 fun x _ => all x, finrank_top, two] at card
    rw [← (prod.resolve_right fun z => z.1.ne card).2, Variety.eq_charpoly hQ all, ← Matrix.charpoly_map, ← Matrix.det_eq_prod_roots_charpoly]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 ((R g⁻¹).isUnit.map σ.toRingHom.mapMatrix)).ne_zero
  · obtain ⟨c, d⟩ := prod.resolve_right fun z => d0.2 n z.2
    rw [Variety.eq_charpoly hQ (top n)] at sum c d
    rw [heckePolynomial, ← sum, ← d, ← pol_two c]
    exact (System.pol_iff ((Matrix.charpoly_monic _).map _)).2 rfl

theorem matches_iff (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {P : AutomorphicRepresentationsGL.Cusp k (Fin 2)} (h : Newform.HasEigenvalues χ b (Factor.twist {AutomorphicTensorProduct.cf P two_pos} w)) :
    HasEigenvalues w χ b σ ρ ↔ ReciprocityAllWeights.GaloisAwayFromEll.Matches σ ρ P := by
  rw [Factor.twist, Multiset.map_singleton] at h
  refine eventually_congr (h.2.mono fun v ⟨s, e⟩ => ?_)
  have par := par_twAbs (P := P) S two_pos (((w : ℤ) : ℝ) / 2) v
  rw [Factor.half] at par
  have u := (LocalCoefficients.Det.parOps S 2 (WeilDeligneTheory.ptV k v) (P.twAbs (((w : ℤ) : ℂ) / 2))).2.2.2.2.2.1.1 (s _ (Multiset.mem_singleton_self _))
  obtain ⟨β, -, b1, b2⟩ := PureGeometricRepresentations.hecke_of_unr (π := AutomorphicTensorProduct.cf (P.twAbs (((w : ℤ) : ℂ) / 2)) two_pos) (v := v) S u
  obtain ⟨α, a, -, a2⟩ := PureGeometricRepresentations.hecke_of_unr (π := AutomorphicTensorProduct.cf P two_pos) (v := v) S fun x m =>
    u (x.1, x.2 + ((w : ℤ) : ℝ) / 2) (Multiset.mem_of_le par.ge (Multiset.mem_map_of_mem _ m))
  have pos : 0 < nm v := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  have q : (WeilDeligneTheory.ptV k v).q = nm v := (WeilDeligneTheory.weil.phi _).2.2.2
  have sat : AutomorphicRepresentationsGL.ms α = (two (b (nm v)) (χ (nm v))).map (· * rt (nm v) ^ w) := by
    have e' := (congrArg (SymmetricPowerDeduction.Loc.sat (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV k v))) par.symm).trans (b2.trans (b1.symm.trans ((Multiset.singleton_bind _ _).symm.trans e)))
    rw [← e', ← a2]
    refine .symm ((Multiset.map_map ..).trans ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun x _ => ?_)))
    show _ * (((WeilDeligneTheory.ptV k v).q : ℝ) : ℂ) ^ (-((x.2 + ((w : ℤ) : ℝ) / 2 : ℝ) : ℂ)) * _ = _ * (((WeilDeligneTheory.ptV k v).q : ℝ) : ℂ) ^ (-(x.2 : ℂ))
    rw [q, (sqrtNat_pow pos w).1, mul_assoc, ofReal_natCast, ← cpow_add _ _ (Nat.cast_ne_zero.2 pos.ne')]
    congr 2
    push_cast
    ring
  have pol : heckePolynomial w χ b (nm v) = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (AutomorphicRepresentationsGL.ms α) := by
    obtain ⟨x, y, e1, e2, e3⟩ := Newform.two_eq (b (nm v)) (χ (nm v))
    rw [sat, e3, heckePolynomial, coefficient, ← e1, ← e2, ← (sqrtNat_pow pos w).2]
    refine .trans ?_ (pol_two (by simp)).symm
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.prod_cons,
      Multiset.prod_singleton]
    rw [add_mul, sq (rt (nm v) ^ w), mul_mul_mul_comm]
  rw [pol]
  refine ⟨fun m => ⟨α, a, fun 𝔓 x y g z => (System.pol_iff ((Matrix.charpoly_monic _).map _)).1 (m 𝔓 x y g z)⟩, fun ⟨α', a', m⟩ 𝔓 x y g z => ?_⟩
  exact (System.pol_iff ((Matrix.charpoly_monic _).map _)).2 ((m 𝔓 x y g z).trans (RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM a' a))

end MainClauses.ArithmeticGeometry.Deligne
