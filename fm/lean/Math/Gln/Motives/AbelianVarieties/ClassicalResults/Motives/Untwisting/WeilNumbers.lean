import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open ShtukaTheory.Abelian ShtukaTheory.Abelian.Twist Matrix Polynomial NumberField

variable {p : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem isPrimeOver_comp (hv : IsPrimeOver p v) (c : GalQ) :
    IsPrimeOver p (v.comp (f := (c : Qbar →+* Qbar)) c.injective) where
  prime := hv.prime
  ultra x y := by
    change v (c (x + y)) ≤ max (v (c x)) (v (c y))
    rw [map_add]; exact hv.ultra _ _
  apply_eq := by
    change v (c p) = _
    rw [map_natCast, hv.apply_eq]

theorem exists_zpow_of_not_dvd (N : IntermediateField ℚ Qbar) [NumberField N] (hv : IsPrimeOver p v)
    (hd : ¬ (p : ℤ) ∣ discr N) {a : Qbar} (ha : a ∈ N) (ne : a ≠ 0) : ∃ k : ℤ, v a = (p : ℝ) ^ (-k) := by
  let f : 𝓞 N →+* Qbar := (algebraMap N Qbar).comp (algebraMap (𝓞 N) N)
  have le (x : 𝓞 N) : v (f x) ≤ 1 := hv.abs_le_one (map_isIntegral_int (algebraMap N Qbar) x.isIntegral_coe)
  let P : Ideal (𝓞 N) :=
    { carrier := {x | v (f x) < 1}
      zero_mem' := by simp
      add_mem' := fun {x y} a b => by
        change v (f (x + y)) < 1
        rw [map_add]; exact (hv.ultra _ _).trans_lt (max_lt a b)
      smul_mem' := fun c x a => by
        change v (f (c * x)) < 1
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (le c)).trans_lt a }
  have mem {x : 𝓞 N} : x ∈ P ↔ v (f x) < 1 := Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨by simp [Ideal.ne_top_iff_one, mem], fun {x y} e => ?_⟩
    simp only [mem, map_mul] at e ⊢
    by_contra! n
    exact (one_le_mul_of_one_le_of_one_le n.1 n.2).not_gt e
  have one : (1 : ℝ) < p := by exact_mod_cast hv.prime.one_lt
  have pr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hv.prime
  have pm : ((p : ℤ) : 𝓞 N) ∈ P := mem.2 <| by simpa [hv.apply_eq] using inv_lt_one_of_one_lt₀ one
  have un := (not_dvd_discr_iff_forall_mem N (𝓞 N) pr).1 hd P hP pm
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime pr.ne_zero).2 pr
  have : P.LiesOver (Ideal.span {(p : ℤ)}) := (Ideal.liesOver_span_iff hP.ne_top pr).2 pm
  let := Localization.AtPrime.algebraOfLiesOver (Ideal.span {(p : ℤ)}) P
  have mx := ((Algebra.isUnramifiedAt_iff_map_eq ℤ (Ideal.span {(p : ℤ)}) P).1 un).2
  have step (x : 𝓞 N) (h : v (f x) < 1) : ∃ y : 𝓞 N, v (f y) = p * v (f x) := by
    have m := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x).2 h
    rw [← mx, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at m
    obtain ⟨c, hc⟩ := m
    obtain ⟨⟨y, s⟩, e⟩ := IsLocalization.surj P.primeCompl c
    have e' : x * s = y * p := by
      apply IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
      rw [map_mul, map_mul, ← hc, ← e]
      simp only [map_natCast]
      ring
    have hs : v (f s) = 1 := (le _).antisymm (not_lt.1 s.2)
    have := congrArg (fun z => v (f z)) e'
    simp only [map_mul, hs, mul_one, map_natCast, hv.apply_eq] at this
    exact ⟨y, by rw [this]; field_simp⟩
  have key (n : ℕ) : ∀ x : 𝓞 N, (p : ℝ)⁻¹ ^ n ≤ v (f x) → ∃ k : ℤ, v (f x) = (p : ℝ) ^ (-k) := by
    induction n with
    | zero => exact fun x h => ⟨0, by simpa using (le x).antisymm (by simpa using h)⟩
    | succ n ih =>
      intro x h
      rcases (le x).eq_or_lt with e | l
      · exact ⟨0, by simpa using e⟩
      obtain ⟨y, e⟩ := step x l
      obtain ⟨k, hk⟩ := ih y (by
        rw [e, ← inv_mul_le_iff₀ (by positivity), ← pow_succ']; exact h)
      refine ⟨k + 1, ?_⟩
      rw [neg_add, zpow_add₀ (by positivity), ← hk, e, _root_.zpow_neg_one]
      field_simp
  have all (x : 𝓞 N) (h : f x ≠ 0) : ∃ k : ℤ, v (f x) = (p : ℝ) ^ (-k) := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (v.pos h) (inv_lt_one_of_one_lt₀ one)
    exact key n x hn.le
  obtain ⟨x, y, -, e⟩ := IsFractionRing.div_surjective (A := 𝓞 N) (⟨a, ha⟩ : N)
  have e : f x / f y = a := (map_div₀ (algebraMap N Qbar) _ _).symm.trans (congrArg Subtype.val e)
  rw [← e, div_ne_zero_iff] at ne
  obtain ⟨k, hk⟩ := all x ne.1
  obtain ⟨l, hl⟩ := all y ne.2
  exact ⟨k - l, by rw [← e, map_div₀, hk, hl, ← zpow_sub₀ (by positivity)]; congr 1; ring⟩

theorem exists_zpow (N : IntermediateField ℚ Qbar) [FiniteDimensional ℚ N] : ∃ p₀ : ℕ, ∀ p v, IsPrimeOver p v → p₀ ≤ p →
    ∀ a ∈ N, a ≠ 0 → ∃ k : GalQ → ℤ, ∀ c : GalQ, v (c a) = (p : ℝ) ^ (-k c) := by
  have : NumberField N := {}
  refine ⟨(discr N).natAbs + 1, fun p v hv le a ha ne => ?_⟩
  have hd : ¬ (p : ℤ) ∣ discr N := fun d =>
    (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero N)) (Int.natCast_dvd.1 d)).not_gt le
  choose k hk using fun c : GalQ => exists_zpow_of_not_dvd N (isPrimeOver_comp hv c) hd ha ne
  exact ⟨k, hk⟩

def WeilNumber (q : ℝ) (a : Qbar) : Prop := IsIntegral ℤ a ∧ ∀ e : Qbar →+* ℂ, ‖e a‖ ^ 2 = q

theorem WeilNumber.gal {q : ℝ} {a : Qbar} (h : WeilNumber q a) (c : GalQ) : WeilNumber q (c a) :=
  ⟨map_isIntegral_int c h.1, fun e => h.2 (e.comp c)⟩

theorem nonempty_emb (M : Type) [Field M] [CharZero M] [IsAlgClosed M] : Nonempty (Qbar →+* M) :=
  ⟨(IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := M)).toRingHom⟩

theorem WeilNumber.ne_zero {q : ℝ} {a : Qbar} (h : WeilNumber q a) (hq : q ≠ 0) : a ≠ 0 := by
  obtain ⟨e⟩ := nonempty_emb ℂ
  rintro rfl
  exact hq (by simpa using (h.2 e).symm)

theorem WeilNumber.div {q : ℕ} {a : Qbar} (h : WeilNumber q a) (hq : q ≠ 0) : IsIntegral ℤ (q / a) := by
  obtain ⟨e⟩ := nonempty_emb ℂ
  have ne := h.ne_zero (by exact_mod_cast hq)
  refine (isIntegral_algHom_iff e.toIntAlgHom e.injective).1 ?_
  have : e (q / a) = starRingEnd ℂ (e a) := by
    rw [map_div₀, div_eq_iff (by simpa using ne), map_natCast, Complex.conj_mul']
    exact_mod_cast (h.2 e).symm
  change IsIntegral ℤ (e (q / a))
  rw [this]
  exact map_isIntegral_int _ (map_isIntegral_int e h.1)

theorem WeilNumber.slope {n : ℕ} {a : Qbar} (h : WeilNumber ((p : ℝ) ^ n) a) (hv : IsPrimeOver p v) {t : ℤ}
    (ht : v a = (p : ℝ) ^ (-t)) : 0 ≤ t ∧ t ≤ n := by
  have lt : (1 : ℝ) < p := mod_cast hv.prime.one_lt
  have k := hv.abs_le_one h.1
  have l := hv.abs_le_one (WeilNumber.div (q := p ^ n) (a := a) (by exact_mod_cast h) (pow_ne_zero _ hv.prime.ne_zero))
  rw [map_div₀, ht, div_le_one (by positivity), Nat.cast_pow, map_pow, hv.apply_eq, inv_pow, ← zpow_natCast, ← _root_.zpow_neg,
    zpow_le_zpow_iff_right₀ lt] at l
  rw [ht, zpow_le_one_iff_right₀ lt] at k
  omega

theorem weilNumber_det {L κ : Type} [Field L] [IsAlgClosed L] [Fintype κ] [DecidableEq κ] (j : Qbar →+* L) {D : ℕ} {q : ℝ}
    {A : Matrix κ κ L} (h : IsWeil D q A) {a : Qbar} (ha : j a = A.det) : WeilNumber (q ^ Fintype.card κ) a := by
  obtain ⟨P, m, -, e, w⟩ := h
  suffices ∃ a, j a = A.det ∧ WeilNumber (q ^ Fintype.card κ) a by
    obtain ⟨b, hb, k⟩ := this
    rwa [j.injective (ha.trans hb.symm)]
  rw [det_eq_prod_roots_charpoly, ← charpoly_natDegree_eq_dim A, (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots]
  have : ∀ z ∈ A.charpoly.roots, aeval z P = 0 := fun _ => aeval_root e
  generalize A.charpoly.roots = s at this
  induction s using Multiset.induction with
  | empty => exact ⟨1, by simp, isIntegral_one, by simp⟩
  | cons z s ih =>
    obtain ⟨b, hb, i, n⟩ := ih fun z h => this z (by simp [h])
    have k := this z (by simp)
    let := j.toAlgebra
    have iz : IsIntegral ℤ z := ⟨P, m, k⟩
    obtain ⟨y, rfl⟩ : ∃ y, j y = z :=
      minpoly.mem_range_of_degree_eq_one Qbar z
        (IsAlgClosed.degree_eq_one_of_irreducible Qbar (minpoly.irreducible iz.tower_top))
    have k : aeval y P = 0 := j.injective (((aeval_algHom_apply j.toIntAlgHom y P).symm.trans k).trans j.map_zero.symm)
    refine ⟨y * b, by simp [hb], IsIntegral.mul ⟨P, m, k⟩ i, fun e => ?_⟩
    rw [map_mul, norm_mul, mul_pow, n, w (e y) ((aeval_algHom_apply e.toIntAlgHom y P).trans (by rw [k, map_zero])),
      Multiset.card_cons, pow_succ']

theorem isIntegral_of_forall_le (hv : IsPrimeOver p v) {u : Qbar} {n : ℕ} (h : IsIntegral ℤ ((p : Qbar) ^ n * u))
    (le : ∀ c : GalQ, v (c u) ≤ 1) : IsIntegral ℤ u := by
  have ip (n : ℕ) : IsIntegral ℤ ((p : Qbar) ^ n) := (isIntegral_natCast p).pow n
  let R : Subring Qbar :=
    { carrier := {x | (∃ n : ℕ, IsIntegral ℤ ((p : Qbar) ^ n * x)) ∧ v x ≤ 1}
      zero_mem' := ⟨⟨0, by simpa using isIntegral_zero⟩, by simp⟩
      one_mem' := ⟨⟨0, by simpa using isIntegral_one⟩, by simp⟩
      add_mem' := fun ⟨⟨m, a⟩, a'⟩ ⟨⟨n, b⟩, b'⟩ =>
        ⟨⟨m + n, by convert ((ip n).mul a).add ((ip m).mul b) using 1; ring⟩, (hv.ultra _ _).trans (max_le a' b')⟩
      mul_mem' := fun ⟨⟨m, a⟩, a'⟩ ⟨⟨n, b⟩, b'⟩ =>
        ⟨⟨m + n, by convert a.mul b using 1; ring⟩, by
          rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) a').trans b'⟩
      neg_mem' := fun ⟨⟨m, a⟩, a'⟩ => ⟨⟨m, by simpa using a.neg⟩, by simpa using a'⟩ }
  have iu : IsIntegral ℚ u := Algebra.IsIntegral.isIntegral u
  have lift := (IsAlgClosed.splits ((minpoly ℚ u).map (algebraMap ℚ Qbar))).mem_lift_of_roots_mem_range
    ((minpoly.monic iu).map _) R.subtype fun a ha => by
      obtain ⟨c, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := ℚ) (x := a) (y := u) iu.isAlgebraic
        (by simpa using isRoot_of_mem_roots ha)
      exact ⟨⟨c u, ⟨n, by simpa using ShtukaTheory.isIntegral_gal c h⟩, le c⟩, rfl⟩
  obtain ⟨w, rfl, rfl⟩ := hv.exists_algebraicPrime
  have rat (n : ℕ) (x : ℚ) (l : w.abs x ≤ 1) : (∃ z : ℤ, (z : ℚ) = w.p ^ n * x) → ∃ z : ℤ, (z : ℚ) = x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rintro ⟨z, e⟩
      have lt : (1 : ℝ) < w.p := mod_cast hv.prime.one_lt
      obtain ⟨y, rfl⟩ := (ShtukaTheory.AlgebraicPrime.abs_intCast_lt_iff hv.prime z).1 <| by
        have : (z : Qbar) = w.p ^ (n + 1) * x := by exact_mod_cast e
        rw [this, map_mul, map_pow, hv.apply_eq]
        exact (mul_le_of_le_one_right (by positivity) l).trans_lt
          (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ lt) n.succ_ne_zero)
      refine ih ⟨y, mul_left_cancel₀ (a := (w.p : ℚ)) (mod_cast hv.prime.ne_zero) ?_⟩
      push_cast at e
      rw [e]; ring
  have lz : minpoly ℚ u ∈ lifts (algebraMap ℤ ℚ) := (lifts_iff_coeff_lifts _).2 fun i => by
    obtain ⟨⟨x, ⟨n, a⟩, b⟩, e⟩ := (lifts_iff_coeff_lifts _).1 lift i
    rw [coeff_map] at e
    obtain rfl : x = ((minpoly ℚ u).coeff i : ℚ) := e
    refine rat n _ b (IsIntegrallyClosed.algebraMap_eq_of_integral (R := ℤ) (K := ℚ) ?_)
    refine (isIntegral_algHom_iff (algebraMap ℚ Qbar).toIntAlgHom (algebraMap ℚ Qbar).injective).1 ?_
    change IsIntegral ℤ (algebraMap ℚ Qbar _)
    rw [map_mul, map_pow, map_natCast]
    exact a
  obtain ⟨Q, e, -, m⟩ := lifts_and_degree_eq_and_monic lz (minpoly.monic iu)
  refine ⟨Q, m, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap ℚ, e, minpoly.aeval]

theorem exists_exponent (N : IntermediateField ℚ Qbar) [FiniteDimensional ℚ N] :
    ∃ T : ℕ, T ≠ 0 ∧ ∀ u ∈ N, WeilNumber 1 u → u ^ T = 1 := by
  have : NumberField N := {}
  let S := {x : N | IsIntegral ℤ x ∧ ∀ φ : N →+* ℂ, ‖φ x‖ = 1}
  have : Finite S := (Embeddings.finite_of_norm_le N ℂ 1).subset fun x h => ⟨h.1, fun φ => (h.2 φ).le⟩
  have := Fintype.ofFinite S
  choose n pos hn using fun x : S => Embeddings.pow_eq_one_of_norm_eq_one N ℂ x.2.1 x.2.2
  refine ⟨∏ x, n x, Finset.prod_ne_zero_iff.2 fun x _ => (pos x).ne', fun u hu w => ?_⟩
  have m : (⟨u, hu⟩ : N) ∈ S := ⟨(isIntegral_algHom_iff (algebraMap N Qbar).toIntAlgHom (algebraMap N Qbar).injective).1 w.1, fun φ => by
    rw [← ComplexEmbedding.lift_algebraMap_apply Qbar φ]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (w.2 _)⟩
  obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ ⟨_, m⟩)
  have : u ^ n ⟨_, m⟩ = 1 := by simpa using congrArg (algebraMap N Qbar) (hn ⟨_, m⟩)
  rw [hd, pow_mul, this, one_pow]

theorem WeilNumber.div_of_eq {n : ℕ} {a b : Qbar} (h : WeilNumber ((p : ℝ) ^ n) a) (k : WeilNumber ((p : ℝ) ^ n) b)
    (hv : IsPrimeOver p v) (e : ∀ c : GalQ, v (c a) = v (c b)) : WeilNumber 1 (a / b) := by
  have pos : (0 : ℝ) < p := mod_cast hv.prime.pos
  refine ⟨isIntegral_of_forall_le hv (n := n) ?_ fun c => ?_, fun φ => ?_⟩
  · convert h.1.mul (WeilNumber.div (q := p ^ n) (a := b) (by exact_mod_cast k) (pow_ne_zero _ hv.prime.ne_zero)) using 1
    push_cast; ring
  · rw [map_div₀, map_div₀, e]; exact div_self_le_one _
  · rw [map_div₀, norm_div, div_pow, h.2, k.2, div_self (by positivity)]

end AbelianMotives.ClassicalResults₂.Hodge
