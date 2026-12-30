import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Separable
import Gln.ForMathlib.Compatibility.MemLp

open NumberField Polynomial IsDedekindDomain

namespace FontaineMazurTheory.Local.Groups

theorem artinSchreier_eq {R : Type*} [CommRing R] [IsDomain R] {I : Ideal R} [I.IsPrime] {q d : ℕ} (mem : (q : R) ∈ I)
    (pos : 0 < d) {x y : R} (eq : y ^ q ^ d - y = x ^ q ^ d - x) (h : y - x ∈ I) : y = x := by
  generalize he : x ^ q ^ d - x = e at eq
  refine root_eq_of_sub_mem (P := X ^ q ^ d - X - C e) (by simp [he]) (by simp [eq]) (fun bad => I.one_notMem ?_) h
  simpa [derivative_X_pow] using I.sub_mem (I.mul_mem_right (x ^ (q ^ d - 1)) (I.pow_mem_of_mem mem d pos)) bad

variable {Ω : Type} [Field Ω] [CharZero Ω] {q i j d : ℕ} {σ τ : Gal(Ω/ℚ)} {𝔔 𝔔' : Ideal (𝓞 Ω)} {x e : 𝓞 Ω}

theorem exists_artinSchreier_root [IsAlgClosed Ω] {n : ℕ} (lt : 1 < n) (e : 𝓞 Ω) : ∃ x, x ^ n - x = e := by
  have deg : (X + C e : (𝓞 Ω)[X]).degree < n := by rw [degree_X_add_C]; exact_mod_cast lt
  obtain ⟨x, h⟩ := (splits_of_monic (monic_X_pow_sub deg)).exists_eval_eq_zero <| by
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    exact_mod_cast (one_pos.trans lt).ne'
  exact ⟨x, by simpa [← sub_sub, sub_eq_zero] using h⟩

theorem exists_root_congruent [IsAlgClosed Ω] [prime : 𝔔.IsPrime] {P : (𝓞 Ω)[X]} (monic : P.Monic) (h : P.eval x ∈ 𝔔) :
    ∃ y, P.eval y = 0 ∧ x - y ∈ 𝔔 := by
  rw [(splits_of_monic monic).eval_eq_prod_roots_of_monic monic, prime.multiset_prod_mem_iff_exists_mem] at h
  obtain ⟨_, m, h⟩ := h
  obtain ⟨y, root, rfl⟩ := Multiset.mem_map.1 m
  exact ⟨y, isRoot_of_mem_roots root, h⟩

theorem pow_sub_mem_of_fixed (h : IsFrobeniusPow 𝔔 q d σ) (fixed : σ • x = x) : x ^ q ^ d - x ∈ 𝔔 := by
  simpa only [inv_smul_eq_iff.2 fixed.symm, neg_sub] using 𝔔.neg_mem (h x)

theorem fixed_of_pow_sub_mem [𝔔.IsPrime] (mem : (q : 𝓞 Ω) ∈ 𝔔) (pos : 0 < d) (h : IsFrobeniusPow 𝔔 q j σ) (dvd : d ∣ j)
    (root : x ^ q ^ d - x = e) (fixed : σ • e = e) (zero : e ∈ 𝔔) : σ • x = x := by
  obtain ⟨k, rfl⟩ := dvd
  refine (inv_smul_eq_iff.1 (artinSchreier_eq mem pos ?_ ?_)).symm
  · rw [← smul_pow', ← smul_sub, root, inv_smul_eq_iff, fixed]
  · rw [← root, ← Ideal.Quotient.eq, map_pow] at zero
    rw [← Ideal.Quotient.eq, isFrobeniusPow_iff.1 h]
    clear h
    induction k with
    | zero => simp
    | succ k ih => rw [mul_add_one, pow_add, pow_mul _ (q ^ (d * k)), ih, zero]

variable [IsGalois ℚ Ω] {N : Level Ω}

theorem level_index_pos (N : Level Ω) : 0 < N.toSubgroup.index := N.finrank_eq ▸ Module.finrank_pos

theorem pow_index_sub_mem (hq : q.Prime) [𝔔.IsMaximal] (mem : (q : 𝓞 Ω) ∈ 𝔔) (fixed : ∀ g ∈ N, g • x = x) :
    x ^ q ^ N.toSubgroup.index - x ∈ 𝔔 := by
  obtain ⟨σ, h⟩ := Primes.exists_inv_smul_sub_pow_mem hq 𝔔 mem
  have h : IsFrobeniusPow 𝔔 q 1 σ := by simpa [IsFrobeniusPow]
  simpa only [one_mul] using pow_sub_mem_of_fixed (h.pow _) (fixed _ (N.toSubgroup.pow_index_mem σ))

theorem exists_ideal_of_actsAsPow {n : ℕ} {Q : HeightOneSpectrum (𝓞 N.Fixed)} (char : Q.residueChar = q)
    (h : ActsAsPow (N.res σ)⁻¹ n Q) :
    ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔔 ∧ ∀ x, (∀ g ∈ N, g • x = x) → σ⁻¹ • x - x ^ n ∈ 𝔔 := by
  have : Algebra.IsIntegral (𝓞 N.Fixed) (𝓞 Ω) := .tower_top ℤ
  obtain ⟨𝔔, max, lies⟩ := Q.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 Ω)
  have up {y} := (Ideal.mem_of_liesOver 𝔔 Q.asIdeal y).1
  refine ⟨𝔔, max, by simpa using up ((Q.residueChar_eq_iff (char ▸ Q.residueChar_prime)).1 char), fun x fixed => ?_⟩
  obtain ⟨y, hy⟩ := (N.mem_range (x := x)).2 fun g hg => congrArg RingOfIntegers.val (fixed g hg)
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 N.Fixed, algebraMap _ _ y = x :=
    ⟨⟨y, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap N.Fixed Ω).injective).1 (hy ▸ x.isIntegral_coe)⟩, RingOfIntegers.ext hy⟩
  rw [← Traces.Galois.algebraMap_restrict_smul, ← map_pow, ← map_sub, map_inv]
  exact up (h y)

theorem exists_actsAsPow_of_ne_zero {L : Type} [Field L] [NumberField L] {g : Gal(L/ℚ)} (hq : q.Prime)
    (ne : frobeniusVonMangoldt L g (q ^ j) ≠ 0) : ∃ Q : HeightOneSpectrum (𝓞 L), Q.residueChar = q ∧ ActsAsPow g (q ^ j) Q := by
  obtain ⟨Q, ⟨⟨i, pos, eq⟩, h⟩, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero ne
  exact ⟨Q, Nat.prime_eq_prime_of_dvd_pow Q.residueChar_prime hq (eq ▸ dvd_pow_self _ pos.ne'), h⟩

variable [IsAlgClosed Ω]

theorem exists_isFrobeniusPow (hq : q.Prime)
    (every : ∀ N : Level Ω, ∃ (i : ℕ) (Q : HeightOneSpectrum (𝓞 N.Fixed)), Q.residueChar = q ∧ ActsAsPow (N.res σ)⁻¹ (q ^ i) Q)
    (good : ∀ N : Level Ω, q ∉ Primes.ramified N.Fixed → frobeniusVonMangoldt N.Fixed (N.res σ)⁻¹ (q ^ j) ≠ 0) :
    ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔔 ∧ IsFrobeniusPow 𝔔 q j σ := by
  have finite (s : Finset (𝓞 Ω)) : ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔔 ∧ ∀ x ∈ s, σ⁻¹ • x - x ^ q ^ j ∈ 𝔔 := by
    obtain ⟨N, fixed⟩ := exists_level_fixing s.finite_toSet
    have pos := level_index_pos N
    have monic (R : Type) [CommRing R] [Nontrivial R] : (X ^ q ^ N.toSubgroup.index - X : R[X]).Monic :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast Nat.one_lt_pow pos.ne' hq.one_lt)
    obtain ⟨M, roots, inert⟩ := exists_level_roots Ω hq (monic ℤ)
      (by simpa using galois_poly_separable (K := ZMod q) q _ (dvd_pow_self q pos.ne'))
    obtain ⟨Q, char, h⟩ := exists_actsAsPow_of_ne_zero hq (good M ((notMem_ramified_iff hq M).2 inert))
    obtain ⟨𝔓, _, mem', right⟩ := exists_ideal_of_actsAsPow char h
    obtain ⟨i, Q, char, h⟩ := every (N ⊓ M)
    obtain ⟨𝔔, max, mem, acts⟩ := exists_ideal_of_actsAsPow char h
    refine ⟨𝔔, max, mem, fun x hx => ?_⟩
    obtain ⟨y, root, near⟩ := exists_root_congruent (𝔔 := 𝔔) (x := x) (monic _)
      (by simpa using pow_index_sub_mem hq mem fun g hg => fixed g hg x hx)
    have root : y ^ q ^ N.toSubgroup.index = y := by simpa [sub_eq_zero] using root
    have still (g) (hg : g ∈ M) := (roots g).1 hg y (by simp [root])
    have eq : σ⁻¹ • y = y ^ q ^ j := artinSchreier_eq mem' pos
      (by rw [← smul_pow', pow_right_comm, root, sub_self, sub_self]) (right y still)
    have first := acts x fun g hg => fixed g hg.1 x hx
    have second := acts y fun g hg => still g hg.2
    simp only [← Ideal.Quotient.eq, eq, map_pow] at first second near ⊢
    rw [first, near, second]
  obtain ⟨𝔔, max, le⟩ := Ideal.exists_le_maximal (⨆ x : 𝓞 Ω, Ideal.span {(q : 𝓞 Ω), σ⁻¹ • x - x ^ q ^ j}) fun top => by
    obtain ⟨s, one⟩ := Submodule.mem_iSup_iff_exists_finset.1 ((Ideal.eq_top_iff_one _).1 top)
    obtain ⟨𝔔, max, mem, h⟩ := finite s
    exact 𝔔.one_notMem (SetLike.le_def.1 (iSup₂_le fun x hx => Ideal.span_le.2 (Set.pair_subset mem (h x hx))) one)
  simp only [iSup_le_iff, Ideal.span_le, Set.pair_subset_iff] at le
  exact ⟨𝔔, max, (le 0).1, fun x => (le x).2⟩

theorem prime_eq_of_products (hq : q.Prime) (max : 𝔔.IsMaximal) (max' : 𝔔'.IsMaximal) (mem : (q : 𝓞 Ω) ∈ 𝔔)
    (mem' : (q : 𝓞 Ω) ∈ 𝔔') (hi : 0 < i) (hj : 0 < j) (h : IsFrobeniusPow 𝔔 q i σ) (h' : IsFrobeniusPow 𝔔' q j τ)
    (products : ∀ a b, 0 < a → ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔓 ∧
      IsFrobeniusPow 𝔓 q (i * a + j * b) (σ ^ a * τ ^ b)) : 𝔔' = 𝔔 := by
  refine max'.eq_of_le max.ne_top fun e inside => by_contra fun outside => ?_
  obtain ⟨N, fixed⟩ := exists_level_fixing (Set.finite_singleton e)
  have fixed (g hg) := fixed g hg e rfl
  have hf := level_index_pos N
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_pow hf.ne' hq.one_lt)
  have fixed' (g) (hg : g ∈ N) : g • (e ^ (n + 1) - 1) = e ^ (n + 1) - 1 := by rw [smul_sub, smul_pow', smul_one, fixed g hg]
  have either {𝔓 : Ideal (𝓞 Ω)} (max : 𝔓.IsMaximal) (mem : (q : 𝓞 Ω) ∈ 𝔓) : e ∈ 𝔓 ∨ e ^ (n + 1) - 1 ∈ 𝔓 :=
    max.isPrime.mem_or_mem (by rw [mul_sub_one, ← pow_succ']; exact hn ▸ pow_index_sub_mem hq mem fixed)
  have level (g : Gal(Ω/ℚ)) (a : ℕ) : g ^ (a * N.toSubgroup.index) ∈ N := pow_mul g .. ▸ N.toSubgroup.pow_index_mem _
  generalize N.toSubgroup.index = f at hf level
  have pos : 0 < i * (j * f) := by positivity
  obtain ⟨x, hx⟩ := exists_artinSchreier_root (Nat.one_lt_pow pos.ne' hq.one_lt) e
  obtain ⟨y, hy⟩ := exists_artinSchreier_root (Nat.one_lt_pow pos.ne' hq.one_lt) (e ^ (n + 1) - 1)
  obtain ⟨𝔓, top, above, both⟩ := products (j * f) (i * f) (by positivity)
  have h := h.pow (j * f)
  have h' := h'.pow (i * f)
  rw [mul_left_comm j] at h' both
  have product := mul_mem (level σ j) (level τ i)
  obtain zero | zero := either top above
  · have := fixed_of_pow_sub_mem above pos both (by simp) hx (fixed _ product) zero
    rw [mul_smul, fixed_of_pow_sub_mem mem' pos h' dvd_rfl hx (fixed _ (level ..)) inside] at this
    exact outside (hx ▸ pow_sub_mem_of_fixed h this)
  · have := (fixed_of_pow_sub_mem above pos both (by simp) hy (fixed' _ product) zero).trans
      (fixed_of_pow_sub_mem mem pos h dvd_rfl hy (fixed' _ (level ..)) ((either max mem).resolve_left outside)).symm
    rw [mul_smul, smul_left_cancel_iff] at this
    exact 𝔔'.one_notMem (by
      simpa only [hy, sub_sub_cancel] using 𝔔'.sub_mem (𝔔'.pow_mem_of_mem inside (n + 1) n.succ_pos) (pow_sub_mem_of_fixed h' this))

end FontaineMazurTheory.Local.Groups
