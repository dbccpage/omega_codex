import Gln.GaussianModel.RankTwo.Planes.PascalLattice.PolynomialBases

noncomputable section
namespace RankTwoForms.Planes.Pascal
open Finset NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
local notation:10000 n "!" => Nat.factorial n
variable {K : Subfield Qbar} {α x : Qbar} {S W : ℝ} {m : ℕ × ℕ} {f : Pt → Qbar}

theorem one_of_local {A : Type*} [CommRing A] (Q : A → Prop) (zero : Q 0) (add : ∀ a b, Q a → Q b → Q (a + b)) (mul : ∀ a b, Q b → Q (a * b))
    (h : ∀ 𝔪 : Ideal A, 𝔪.IsMaximal → ∃ u ∉ 𝔪, Q u) : Q 1 := by_contra fun n =>
  let ⟨𝔪, a, l⟩ := Ideal.exists_le_maximal ⟨⟨⟨{a | Q a}, add _ _⟩, zero⟩, mul⟩ ((Ideal.ne_top_iff_one _).2 n)
  let ⟨_, b, c⟩ := h 𝔪 a
  b (l c)

theorem one_of_primes (Q : FldInt → Prop) (zero : Q 0) (add : ∀ a b, Q a → Q b → Q (a + b)) (mul : ∀ a b, Q b → Q (a * b))
    (h : ∀ 𝔭 : HeightOneSpectrum FldInt, ∃ u ∉ 𝔭.asIdeal, Q u) : Q 1 :=
  one_of_local Q zero add mul fun 𝔪 a => h ⟨𝔪, a.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField a (RingOfIntegers.not_isField _)⟩

theorem integral_of_integersAtPrime₂ (h : ∀ 𝔭, x ∈ integersAtPrime₂ 𝔭) : IsIntegral ℤ x := by
  simpa using one_of_primes (fun a => IsIntegral ℤ (intEmb a * x)) (by simp [isIntegral_zero]) (fun _ _ a b => by simpa [add_mul] using a.add b)
    (fun a _ b => by simpa [mul_assoc] using (integral_map intEmb a).mul b) h

theorem injective_intEmb : Function.Injective intEmb := datum.emb.injective.comp RingOfIntegers.coe_injective

theorem exists_intEmb : x ∈ subfieldIntegers₃ fldRange → ∃ a, intEmb a = x := by
  rintro ⟨⟨a, rfl⟩, h⟩
  exact ⟨⟨a, (isIntegral_algHom_iff datum.emb.toIntAlgHom datum.emb.injective).1 h⟩, rfl⟩

theorem choose_mem_field (h : x ∈ K) (i : ℕ) : Ring.choose x i ∈ K := by
  have : ((Ring.choose (⟨x, h⟩ : K) i : K) : Qbar) = Ring.choose x i := Ring.map_choose K.subtype _ i
  exact this ▸ SetLike.coe_mem _

theorem exists_cofactor {I : Ideal FldInt} {n : FldInt} (i : I ≠ ⊥) (z : n ≠ 0) : ∃ d ≠ 0, d - 1 ∈ I ∧ ∃ M : ℕ, ∀ u ∈ I ^ M, n ∣ d * u := by
  have (J : Ideal FldInt) (j : J ≠ 0) : ∃ A ≠ 0, IsCoprime A I ∧ ∃ M : ℕ, J ∣ A * I ^ M := by
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => cases j rfl
    | h₂ J u => exact ⟨1, one_ne_zero, isCoprime_one_left, 0, u.dvd⟩
    | h₃ J q a p ih =>
      obtain ⟨A, a, c, M, d⟩ := ih a
      obtain h | h := p.irreducible.dvd_or_isRelPrime (n := I)
      · exact ⟨A, a, c, M + 1, (mul_dvd_mul h d).trans (dvd_of_eq (by ring))⟩
      · exact ⟨q * A, mul_ne_zero p.ne_zero a, .mul_left (Ideal.isCoprime_iff_sup_eq.2 (Ideal.isUnit_iff.1
          (@h (q ⊔ I) (Ideal.dvd_iff_le.2 le_sup_left) (Ideal.dvd_iff_le.2 le_sup_right)))) c, M, by rw [mul_assoc]; exact mul_dvd_mul_left q d⟩
  obtain ⟨A, a, c, M, D⟩ := this (.span {n}) (by simpa)
  suffices ∃ d ∈ A, d ≠ 0 ∧ d - 1 ∈ I from
    this.imp fun d ⟨a, b, c⟩ => ⟨b, c, M, fun u k => Ideal.mem_span_singleton.1 (Ideal.le_of_dvd D (Ideal.mul_mem_mul a k))⟩
  obtain ⟨d, h, e, k, E⟩ := c.exists
  obtain rfl | n := eq_or_ne d 0
  · exact (Submodule.exists_mem_ne_zero_of_ne_bot a).imp fun d h => ⟨h.1, h.2, by simp_all [← Ideal.eq_top_iff_one]⟩
  · exact ⟨d, h, n, by simpa [← E]⟩

theorem map_falling {B : Type*} [CommRing B] [BinomialRing B] (φ : FldInt →+* B) (a : FldInt) (i : ℕ) :
    φ ((descPochhammer _ i).eval a) = i ! * Ring.choose (φ a) i := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose, ← Polynomial.aeval_eq_smeval, ← Polynomial.eval_map_algebraMap, descPochhammer_map]
  simp [descPochhammer_eval_eq_prod_range]

theorem choose_mem_integersAtPrime₂ (p : SplitPrime) (a : FldInt) (i : ℕ) : Ring.choose (intEmb a) i ∈ integersAtPrime₂ p.ideal := by
  obtain ⟨d, -, o, M, D⟩ := exists_cofactor (n := i !) p.ideal.ne_bot (mod_cast i.factorial_ne_zero)
  obtain ⟨j, J⟩ := ZMod.natCast_zmod_surjective (p.residuePow M a)
  obtain ⟨z, E⟩ := D _ (Ideal.mem_of_dvd _ ((descPochhammer _ i).sub_dvd_eval_sub a j) (p.mem_ideal_pow.2 (by simp [J])))
  refine ⟨d, fun k => p.ideal.isPrime.one_notMem (by simpa using sub_mem k o), ?_⟩
  convert integral_map intEmb (z + d * j.choose i) using 1
  replace E := congrArg intEmb E
  simp only [map_mul, map_add, map_sub, map_falling, map_natCast, Ring.choose_natCast] at E ⊢
  exact mul_left_cancel₀ (a := (i ! : Qbar)) (mod_cast i.factorial_ne_zero) (by linear_combination E)

theorem exists_approx (P : Finset SplitPrime) (k : ℕ) (T : Finset (ℕ × ℕ)) : ∃ (d : FldInt) (b : ℕ × ℕ → Pt → FldInt), d ≠ 0 ∧
    (∀ p ∈ P, ∀ l ≤ k, p.residuePow l d = 1) ∧ ∀ m ∈ T, (∀ t, intEmb (b m t) = intEmb d * binom m t) ∧
      (∀ p ∈ P, ∀ l ≤ k, ∀ t, p.residuePow l (b m t) = binomMod p l m t) ∧
      ∀ K S W, fldRange ≤ K → 0 < S → 0 < W → m ∈ triangle S W → IsInt K 0 S W fun t => intEmb (b m t) := by
  obtain ⟨d, z, o, M, D⟩ := exists_cofactor (I := ∏ p ∈ P, p.ideal.asIdeal ^ k) (n := ∏ m ∈ T, (m.1 ! * m.2 ! : FldInt))
    (prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ p.ideal.ne_bot) (by simp [prod_ne_zero_iff, Nat.factorial_ne_zero])
  have one (p) (h : p ∈ P) (l) (L : l ≤ k) : p.residuePow l d = 1 := by
    simpa [sub_eq_zero] using p.mem_ideal_pow.1 (Ideal.pow_le_pow_right L (Ideal.le_of_dvd (dvd_prod_of_mem _ h) o))
  let F (m : ℕ × ℕ) (t : Pt) := (descPochhammer _ m.1).eval (t 0) * (descPochhammer _ m.2).eval (t 1)
  have E (m t) : intEmb d * binom m t = intEmb d / (m.1 ! * m.2 !) * intEmb (F m t) := by
    have (i : ℕ) : (i ! : Qbar) ≠ 0 := mod_cast i.factorial_ne_zero
    simp only [F, map_mul, map_falling, binom]; field_simp [this]
  have C (m) (h : m ∈ T) (𝔭) (n : 𝔭 ∉ Set.range SplitPrime.ideal) : intEmb d / (m.1 ! * m.2 !) ∈ integersAtPrime₂ 𝔭 := by
    obtain ⟨u, a, b⟩ := SetLike.not_le_iff_exists.1 fun l : (∏ p ∈ P, p.ideal.asIdeal ^ k) ^ M ≤ 𝔭.asIdeal =>
      n ((𝔭.isPrime.prod_le.1 (𝔭.isPrime.le_of_pow_le l)).imp fun p l =>
        HeightOneSpectrum.ext (p.ideal.isMaximal.eq_of_le 𝔭.isPrime.ne_top (𝔭.isPrime.le_of_pow_le l.2)))
    obtain ⟨c, e⟩ := (dvd_prod_of_mem _ h).trans (D u a)
    exact ⟨u, b, by rw [← mul_div_assoc, mul_comm, ← map_mul, e]; simpa [Nat.factorial_ne_zero] using integral_map intEmb c⟩
  have B (m) (h : m ∈ T) (t) : ∃ b, intEmb b = intEmb d * binom m t := by
    have I (a) : intEmb a ∈ fldRange := (intEmb_mem le_rfl a).1
    refine exists_intEmb ⟨fldRange.mul_mem (I d) (mul_mem (choose_mem_field (I _) _) (choose_mem_field (I _) _)), integral_of_integersAtPrime₂ fun 𝔭 => ?_⟩
    obtain ⟨p, rfl⟩ | n := em (𝔭 ∈ Set.range SplitPrime.ideal)
    · exact mul_mem (mem_fractions (integral_map ..)) (mul_mem (choose_mem_integersAtPrime₂ ..) (choose_mem_integersAtPrime₂ ..))
    · exact E m t ▸ mul_mem (C m h 𝔭 n) (mem_fractions (integral_map ..))
  choose! b B using B
  refine ⟨d, b, z, one, fun m h => ⟨B m h, fun p a l L t => ?_, fun K S W l s w a => ⟨?_, fun _ => intEmb_mem l _, mem_mixed.2 fun 𝔭 n => ?_⟩⟩⟩
  · have e : m.1 ! * m.2 ! * b m t = d * F m t := injective_intEmb (by simp only [F, map_mul, map_falling, B m h, binom, map_natCast]; ring)
    replace e := congrArg p.toPadicInt e
    simp only [F, map_mul, map_falling, map_natCast] at e
    have : p.toPadicInt (b m t) = p.toPadicInt d * (Ring.choose (p.toPadicInt (t 0)) m.1 * Ring.choose (p.toPadicInt (t 1)) m.2) :=
      mul_left_cancel₀ (a := (m.1 ! * m.2 ! : ℤ_[p.1])) (by simp [Nat.factorial_ne_zero]) (by linear_combination e)
    rw [← one_mul (binomMod ..), ← one p a l L]; simp [SplitPrime.residuePow, this, binomMod, chooseMod]
  · simp only [B m h]; exact Submodule.smul_mem _ (intEmb d) (binom_mem s w a)
  · have Q (j i) : (fun t : Pt => intEmb ((descPochhammer _ i).eval (t j))) ∈ polyRing (integersAtPrime₂ 𝔭) := by
      convert prod_mem (t := range i) fun (l : ℕ) _ => sub_mem (polyRing.var (R := integersAtPrime₂ 𝔭) j) (natCast_mem _ l) using 2
      simp [descPochhammer_eval_eq_prod_range]
    simp only [B m h, E, F, map_mul]
    exact mul_mem (polyRing.const (C m h 𝔭 n)) (mul_mem (Q 0 m.1) (Q 1 m.2))

theorem polys_le_zero (s : 0 < S) (w : 0 < W) : polys α S W ≤ polys 0 (S + W) (S + W) := fun f h => by
  replace h := polys_mono s w (le_add_of_nonneg_right w.le) (le_add_of_nonneg_left s.le) h
  rw [polys_eq (add_pos s w) (add_pos s w)] at h ⊢
  refine graded.comp id ?_ graded.snd h
  convert sub_mem graded.fst (Submodule.smul_mem _ α (graded.snd (α := 0) (S := S + W) (W := S + W))) using 2; simp

theorem exists_isInt_map {A : Type} [CommRing A] [Algebra.IsIntegral ℤ A] {φ : A →+* Qbar} {M : Submonoid A} (p : SplitPrime)
    (k : ∀ u, φ u ∈ K) (o : ∀ d ∉ p.ideal.asIdeal, ∃ u ∈ M, φ u = intEmb d) (l : fldRange ≤ K) (s : 0 < S) (w : 0 < W) (h : f ∈ polys α S W)
    (v : ∀ a b : ℕ, f ![a, b] ∈ K.toSubring ⊓ fractions φ M) : ∃ u ∈ M, IsInt K α S W (φ u • f) := by
  have q := add_pos s w
  obtain ⟨c, C, E⟩ := exists_sum_binom q q _ (polys_le_zero s w h) v
  obtain ⟨d, b, -, one, B⟩ := exists_approx {p} 1 (triangle (S + W) (S + W))
  obtain ⟨e, a, D⟩ := o d fun n => p.ideal.isPrime.one_notMem (by
    have := (p.mem_ideal_pow (k := 1) (a := 1 - d)).2 (by rw [map_sub, one p (by simp) 1 le_rfl, map_one, sub_self])
    rw [pow_one] at this; simpa using add_mem this n)
  choose! u U I using fun m h => (C m h).2.out
  refine ⟨(∏ m ∈ triangle (S + W) (S + W), u m) * e, mul_mem (prod_mem U) a, .of_poly (α := 0) (S := S + W) (W := S + W) ?_ (Submodule.smul_mem _ _ h)⟩
  rw [← E, smul_sum]
  refine .sum fun m h => ?_
  obtain ⟨z, Z⟩ := dvd_prod_of_mem u h
  convert (((B m h).2.2 K _ _ l q q h).smul (x := φ (u m) * c m) ⟨K.mul_mem (k _) (C m h).1, I m h⟩).smul (mem_subfieldIntegers.2 ⟨k z, integral_map φ z⟩) using 1
  ext t; simp only [Z, (B m h).1, D, map_mul, Pi.smul_apply, smul_eq_mul]; ring

theorem exists_isInt_smul (p : SplitPrime) (l : fldRange ≤ K) (s : 0 < S) (w : 0 < W) (h : f ∈ polys α S W)
    (v : ∀ a b : ℕ, f ![a, b] ∈ K.toSubring ⊓ integersAtPrime₂ p.ideal) : ∃ d ∉ p.ideal.asIdeal, IsInt K α S W (intEmb d • f) :=
  exists_isInt_map p (fun u => (intEmb_mem l u).1) (fun d h => ⟨d, h, rfl⟩) l s w h v

theorem monom_mem_field (l : fldRange ≤ K) (a : α ∈ K) (m t) : monom α m t ∈ K :=
  mul_mem (pow_mem (K.sub_mem (intEmb_mem l _).1 (K.mul_mem a (intEmb_mem l _).1)) _) (K.pow_mem (intEmb_mem l _).1 _)

theorem descend {T : Set (ℕ × ℕ)} (l : fldRange ≤ K) (hα : α ∈ K) (h : f ∈ Submodule.span Qbar (monom α '' T)) (hf : ∀ t, f t ∈ K) :
    f ∈ Submodule.span K (monom α '' T) := by
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := Qbar))
  have mul (a : Qbar) {x} (hx : x ∈ K) : (π (a * x) : Qbar) = π a * x := by
    rw [mul_comm a, mul_comm _ x]
    exact congrArg Subtype.val (π.map_smul ⟨x, hx⟩ a)
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 h
  refine Submodule.mem_span_set'.2 ⟨n, fun i => π (c i), g, funext fun t => ?_⟩
  have := mul 1 (hf t)
  rw [hπ, K.coe_one, one_mul] at this
  rw [← this, Finset.sum_apply, Finset.sum_apply, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine sum_congr rfl fun i _ => (mul (c i) ?_).symm
  obtain ⟨m, -, e⟩ := (g i).2
  rw [← e]
  exact monom_mem_field l hα ..

theorem independent_monom (α : Qbar) : LinearIndependent Qbar (monom α) := by
  classical
  have P (x : Qbar) (s : Finset (ℕ × ℕ)) (e : ℕ × ℕ → ℕ) (c : ℕ × ℕ → Qbar) (h : ∀ a : ℕ, ∑ m ∈ s, c m * (a - x) ^ e m = 0) (i) :
      ∑ m ∈ s with e m = i, c m = 0 := by
    have := (∑ m ∈ s, Polynomial.monomial (e m) (c m)).eq_zero_of_infinite_isRoot
      (Set.infinite_of_injective_forall_mem (f := fun a : ℕ => a - x) (sub_left_injective.comp Nat.cast_injective) (by simpa [Polynomial.eval_finsetSum]))
    simpa [Polynomial.coeff_monomial, sum_filter] using congr(($this).coeff i)
  refine linearIndependent_iff'.2 fun s c h m k => ?_
  have := P 0 _ (·.2) c (fun b => P (α * b) s (·.1) _ (fun a => by simpa [monom, mul_assoc, mul_comm ((_ - _) ^ _)] using congrFun h ![a, b]) m.1) m.2
  simpa [filter_filter, ← Prod.ext_iff, filter_eq', k] using this

theorem exists_sum_monom {R : Subring Qbar} (l : fldRange ≤ K) (a : α ∈ K.toSubring ⊓ R) (h : f ∈ polys α S W) (v : ∀ t, f t ∈ K) (r : f ∈ polyRing R) :
    ∃ c : ℕ × ℕ → Qbar, (∀ m, c m ∈ K.toSubring ⊓ R) ∧ ∑ m ∈ triangle S W, c m • monom α m = f := by
  obtain ⟨c, s, C⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 (descend l a.1 h v)
  let A := Algebra.adjoin R {fun t : Pt => intEmb (t 0) - α * intEmb (t 1), fun t => intEmb (t 1)}
  have y : (fun t => intEmb (t 1)) ∈ A := Algebra.subset_adjoin (.inr rfl)
  have : f ∈ A.toSubmodule := polyRing.le (A := A.toSubring) (fun x h => A.algebraMap_mem ⟨x, h⟩) (Fin.forall_fin_two.2 ⟨show _ ∈ A by
    convert A.add_mem (Algebra.subset_adjoin (.inl rfl)) (A.smul_mem y ⟨α, a.2⟩) using 2; simp [Subring.smul_def], y⟩) r
  rw [Algebra.adjoin_eq_span] at this
  obtain ⟨d, D⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Submodule.span_mono (t := .range (monom α))
    (fun g h => let ⟨i, j, e⟩ := (Submonoid.mem_closure_pair ..).1 h; ⟨(i, j), e⟩) this)
  have e : c.mapRange ((↑) : K → Qbar) rfl = d.mapRange (↑) rfl := independent_monom α (by
    simp only [Finsupp.linearCombination_apply]
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]; exact C.trans D.symm)
  refine ⟨fun m => c m, fun m => ⟨(c m).2, ?_⟩, (Finsupp.linearCombination_apply_of_mem_supported K s).symm.trans C⟩
  exact (show (c m : Qbar) = d m from congr($e m)).symm.subst (d m).2

end RankTwoForms.Planes.Pascal
