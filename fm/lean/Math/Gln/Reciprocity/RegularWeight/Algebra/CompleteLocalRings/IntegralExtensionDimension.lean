import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Basic
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.IntegralLocalization
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.PointHeight
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EndPoint
section

namespace ChangeOfWeight.KrullDimension₂

theorem dim_le_of_int {U V : Type} [CommRing U] [CommRing V] [Algebra U V] [Algebra.IsIntegral U V]
    (hinj : Function.Injective (algebraMap U V)) : ringKrullDim U ≤ ringKrullDim V := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  have hk : (⊥ : Ideal V).comap (algebraMap U V) ≤ p.head.asIdeal := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.head.asIdeal ⊥ hk
  have : Q.LiesOver p.head.asIdeal := ⟨hQc.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp p Q
  exact le_iSup_of_le L (by rw [hL])

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace ChangeOfWeight.KrullDimension₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

noncomputable def psXzero (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) : (mvPowerSeriesCompleteLocal fd (Fin (n + 1))).R :=
  MvPowerSeries.X 0

theorem ps_dom (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) : IsDomain (mvPowerSeriesCompleteLocal fd (Fin n)).R :=
  (NoZeroDivisors.to_isDomain (PS E n) : IsDomain (PS E n))

theorem prime_mvPowerSeries_X_zero (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    Prime (MvPowerSeries.X 0 : (mvPowerSeriesCompleteLocal fd (Fin (n + 1))).R) := by
  have : IsDomain (PS E n) := NoZeroDivisors.to_isDomain _
  have h : Prime (MvPowerSeries.finSuccEquiv (OE E) n (MvPowerSeries.X 0)) := by
    rw [MvPowerSeries.finSuccEquiv_X_zero]; exact PowerSeries.X_prime
  exact (MulEquiv.prime_iff (MvPowerSeries.finSuccEquiv (OE E) n).toRingEquiv.toMulEquiv).1 h

theorem mvPowerSeries_X_zero_ne_zero (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    (MvPowerSeries.X 0 : (mvPowerSeriesCompleteLocal fd (Fin (n + 1))).R) ≠ 0 := (prime_mvPowerSeries_X_zero fd n).ne_zero

theorem isPrime_span_mvPowerSeries_X_zero (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    (Ideal.span {(MvPowerSeries.X 0 : (mvPowerSeriesCompleteLocal fd (Fin (n + 1))).R)}).IsPrime :=
  (Ideal.span_singleton_prime (mvPowerSeries_X_zero_ne_zero fd n)).2 (prime_mvPowerSeries_X_zero fd n)

theorem dim_mvPowerSeriesCompleteLocal (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    ringKrullDim (mvPowerSeriesCompleteLocal fd (Fin n)).R = (n + 1 : ℕ) := ringKrullDim_powerSeries_eq fd n

theorem krullDim_quotient_span_X_zero (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    quotientKrullDim (mvPowerSeriesCompleteLocal fd (Fin (n + 1))) (Ideal.span {psXzero fd n}) = (n + 1 : ℕ) := by
  have := ps_dom fd (n + 1)
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (R := (mvPowerSeriesCompleteLocal fd (Fin (n + 1))).R) (x := psXzero fd n)
    (mem_nonZeroDivisors_of_ne_zero (mvPowerSeries_X_zero_ne_zero fd n)) (X_mem fd 0)
  rw [dim_mvPowerSeriesCompleteLocal fd] at h
  obtain ⟨k, hk⟩ := exists_nat_eq_kd_of_ne_top (A := mvPowerSeriesCompleteLocal fd (Fin (n + 1))) (I := Ideal.span {psXzero fd n})
    (isPrime_span_mvPowerSeries_X_zero fd n).ne_top
  change quotientKrullDim _ _ + 1 = _ at h
  rw [hk] at h ⊢
  have : k + 1 = n + 1 + 1 := by exact_mod_cast h
  exact_mod_cast (by omega : k = n + 1)

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace ChangeOfWeight.KrullDimension₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem avoid (B : CompleteNoetherianLocalAlgebra E) {q : Ideal B.R} (hq : q.IsPrime) (hl : (l : B.R) ∉ q) (k : ℕ)
    (hqd : quotientKrullDim B q ≤ (k + 1 : ℕ)) :
    ∃ a ∈ q, ∀ P ∈ (⊥ ⊔ lam B).minimalPrimes, ((k + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B P → a ∉ P := by
  classical
  let Z : Set (Ideal B.R) :=
    {P | P ∈ (⊥ ⊔ lam B).minimalPrimes ∧ ((k + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B P}
  have hZ : Z.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing B.R _).subset fun P h => h.1
  have hnot : ¬ (q : Set B.R) ⊆ ⋃ P ∈ Z, (P : Set B.R) := by
    rw [Ideal.subset_union_prime_finite hZ ⊥ ⊥ fun P hP _ _ => hP.1.1.1]
    rintro ⟨P, hP, hqP⟩
    have hlP : (l : B.R) ∈ P := hP.1.1.2 ((le_sup_right : lam B ≤ ⊥ ⊔ lam B) l_lam)
    have hlt : q < P := lt_of_le_of_ne hqP fun e => hl (e ▸ hlP)
    have h1 := kd_add_one_le_of_prime_lt hq hlt
    obtain ⟨n, hn⟩ := exists_nat_eq_kd_of_ne_top (A := B) (I := P) hP.1.1.1.ne_top
    obtain ⟨c, hc⟩ := exists_nat_eq_kd_of_ne_top (A := B) (I := q) hq.ne_top
    have h2 := hP.2
    rw [hn] at h1 h2
    rw [hc] at h1 hqd
    have a1 : n + 1 ≤ c := by exact_mod_cast h1
    have a2 : c ≤ k + 1 := by exact_mod_cast hqd
    have a3 : k + 1 ≤ n := by exact_mod_cast h2
    omega
  obtain ⟨a, haq, ha⟩ := Set.not_subset.1 hnot
  refine ⟨a, haq, fun P hP hkP haP => ha ?_⟩
  exact Set.mem_biUnion (x := P) ⟨hP, hkP⟩ haP

theorem avoid_dim (B : CompleteNoetherianLocalAlgebra E) {k : ℕ} (hm : quotientKrullDim B (⊥ ⊔ lam B) = (k + 1 : ℕ)) {a : B.R}
    (ha : a ∈ maximalIdeal B.R)
    (hav : ∀ P ∈ (⊥ ⊔ lam B).minimalPrimes, ((k + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B P → a ∉ P) :
    quotientKrullDim B (Ideal.span {a} ⊔ lam B) ≤ k := by
  have hne : Ideal.span {a} ⊔ lam B ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (sup_le ((Ideal.span_singleton_le_iff_mem _).2 ha) lam_le)
  obtain ⟨n, hn⟩ := exists_nat_eq_kd_of_ne_top (A := B) hne
  rw [hn]
  by_contra hcon
  have hkn : k + 1 ≤ n := by
    have : ¬ n ≤ k := fun h => hcon (by exact_mod_cast h)
    omega
  obtain ⟨P, hP, hIP, hkP⟩ := ex_prime (A := B) (n := k + 1) (by rw [hn]; exact_mod_cast hkn)
  obtain ⟨P0, hP0, hP0P⟩ := Ideal.exists_minimalPrimes_le (I := ⊥ ⊔ lam B) (J := P)
    (sup_le bot_le (le_sup_right.trans hIP))
  have hkP0 : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B P0 := hkP.trans (quotientKrullDim_antitone hP0P)
  have haP : a ∈ P := hIP ((le_sup_left : Ideal.span {a} ≤ Ideal.span {a} ⊔ lam B) (Ideal.mem_span_singleton_self a))
  have hlt : P0 < P := lt_of_le_of_ne hP0P fun e => hav P0 hP0 hkP0 (e ▸ haP)
  have h3 := kd_add_one_le_of_prime_lt hP0.1.1 hlt
  have h4 : quotientKrullDim B P0 ≤ (k + 1 : ℕ) := by rw [← hm]; exact quotientKrullDim_antitone hP0.1.2
  obtain ⟨r, hr⟩ := exists_nat_eq_kd_of_ne_top (A := B) (I := P) hP.ne_top
  obtain ⟨r0, hr0⟩ := exists_nat_eq_kd_of_ne_top (A := B) (I := P0) hP0.1.1.ne_top
  rw [hr, hr0] at h3
  rw [hr] at hkP
  rw [hr0] at h4
  have b1 : r + 1 ≤ r0 := by exact_mod_cast h3
  have b2 : r0 ≤ k + 1 := by exact_mod_cast h4
  have b3 : k + 1 ≤ r := by exact_mod_cast hkP
  omega

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace ChangeOfWeight.KrullDimension₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem cat_ge (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) [IsDomain B.R] {q : Ideal B.R}
    (hq : q.IsPrime) (hl : (l : B.R) ∉ q)
    (hmin : ∀ q' : Ideal B.R, q'.IsPrime → q' ≠ ⊥ → q' ≤ q → q' = q) {k : ℕ}
    (hm : quotientKrullDim B (⊥ ⊔ lam B) = (k + 1 : ℕ)) (hd : quotientKrullDim B ⊥ = (k + 1 + 1 : ℕ))
    (hqd : quotientKrullDim B q ≤ (k + 1 : ℕ)) : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim B q := by
  obtain ⟨a, haq, hav⟩ := avoid B hq hl k hqd
  have ha : a ∈ maximalIdeal B.R := le_maximalIdeal hq.ne_top haq
  obtain ⟨e', he', s, hs, hrad⟩ := sop (avoid_dim B hm ha hav)
  let v : Fin (e' + 1) → B.R := Fin.cons a s
  have hv : ∀ i, v i ∈ maximalIdeal B.R := Fin.cases ha hs
  obtain ⟨φ, hφ⟩ := ca2.ps_ex B v hv
  have h0 : φ (MvPowerSeries.X 0) = a := hφ 0
  have hsu : ∀ i, φ (MvPowerSeries.X i.succ) = s i := fun i => hφ i.succ
  have fin : (φ : PS E (e' + 1) →+* B.R).Finite :=
    fin_hom (A := mvPowerSeriesCompleteLocal fd (Fin (e' + 1))) φ fun Q hQ h => by
      refine hrad.trans ((hQ.radical_le_iff).2 (sup_le (sup_le ?_ ?_) ?_))
      · rw [Ideal.span_singleton_le_iff_mem, ← h0]
        exact h (Ideal.mem_map_of_mem _ (X_mem fd 0))
      · rw [← lam_map (A := mvPowerSeriesCompleteLocal fd (Fin (e' + 1))) φ]
        exact (Ideal.map_mono lam_le).trans h
      · exact Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
          rw [SetLike.mem_coe, ← hsu i]
          exact h (Ideal.mem_map_of_mem _ (X_mem fd i.succ)))
  have : IsDomain (PS E (e' + 1)) := NoZeroDivisors.to_isDomain _
  have hdB : ringKrullDim B.R = (k + 1 + 1 : ℕ) :=
    (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot B.R)).symm.trans hd
  have : Algebra.IsIntegral φ.range B.R := ⟨RingHom.IsIntegral.tower_top
    (φ.rangeRestrict : PS E (e' + 1) →+* φ.range) (algebraMap _ _) fin.to_isIntegral⟩
  have hdr := dim_int (S := φ.range) (B := B.R)
  have hinj : Function.Injective φ := fun x y h => by
    have := ImprimitiveImage.inj_of_dim (φ.rangeRestrict : PS E (e' + 1) →+* φ.range) φ.rangeRestrict_surjective
      (e' + 1 + 1) (ringKrullDim_powerSeries_eq fd _) (le_trans (by rw [hdB]; exact_mod_cast (by omega : e' + 1 + 1 ≤ k + 1 + 1)) hdr)
    exact this (Subtype.ext h)
  let := (φ : PS E (e' + 1) →+* B.R).toAlgebra
  have : FaithfulSMul (PS E (e' + 1)) B.R := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite (PS E (e' + 1)) B.R := fin
  have : IsIntegrallyClosed (PS E (e' + 1)) := (isCompletelyIntegrallyClosed_powerSeries (e' + 1)).closed
  have hke : k ≤ e' := by
    have h5 := dim_int (S := PS E (e' + 1)) (B := B.R)
    rw [hdB, ringKrullDim_powerSeries_eq fd] at h5
    have : k + 1 + 1 ≤ e' + 1 + 1 := by exact_mod_cast h5
    omega
  set t := q.comap (algebraMap (PS E (e' + 1)) B.R) with ht
  have htp : t.IsPrime := Ideal.comap_isPrime _ _
  have : q.LiesOver t := ⟨rfl⟩
  have hxp : (Ideal.span {(MvPowerSeries.X 0 : PS E (e' + 1))}).IsPrime := isPrime_span_mvPowerSeries_X_zero fd e'
  have hxs : Ideal.span {(MvPowerSeries.X 0 : PS E (e' + 1))} ≤ t :=
    (Ideal.span_singleton_le_iff_mem _).2 (show φ (MvPowerSeries.X 0) ∈ q by rw [h0]; exact haq)
  have hteq : t = Ideal.span {(MvPowerSeries.X 0 : PS E (e' + 1))} := by
    by_contra hne
    have hlt : Ideal.span {(MvPowerSeries.X 0 : PS E (e' + 1))} < t := lt_of_le_of_ne hxs (Ne.symm hne)
    obtain ⟨P, hPq, hP, hPo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (R := PS E (e' + 1)) (S := B.R) q hlt
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      have h6 := hPo.over
      have hx : (MvPowerSeries.X 0 : PS E (e' + 1)) ∈ (⊥ : Ideal B.R).under (PS E (e' + 1)) := by
        rw [← h6]; exact Ideal.mem_span_singleton_self _
      rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_bot] at hx
      exact mvPowerSeries_X_zero_ne_zero fd e' (hinj (hx.trans (map_zero φ).symm))
    have := hmin P hP hP0 hPq.le
    rw [this] at hPq
    exact lt_irrefl _ hPq
  have h7 : quotientKrullDim (mvPowerSeriesCompleteLocal fd (Fin (e' + 1))) t = (e' + 1 : ℕ) := by rw [hteq]; exact krullDim_quotient_span_X_zero fd e'
  have h8 := dim_le_of_int (U := PS E (e' + 1) ⧸ t) (V := B.R ⧸ q) Ideal.algebraMap_quotient_injective
  change quotientKrullDim (mvPowerSeriesCompleteLocal fd (Fin (e' + 1))) t ≤ quotientKrullDim B q at h8
  rw [h7] at h8
  exact le_trans (by exact_mod_cast (by omega : k + 1 ≤ e' + 1)) h8

theorem cat_min (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) [IsDomain B.R] {q : Ideal B.R}
    (hq : q.IsPrime) (hl : (l : B.R) ∉ q) (hq0 : q ≠ ⊥)
    (hmin : ∀ q' : Ideal B.R, q'.IsPrime → q' ≠ ⊥ → q' ≤ q → q' = q) :
    quotientKrullDim B q + 1 = quotientKrullDim B ⊥ := by
  have hb : (⊥ : Ideal B.R).IsPrime := Ideal.isPrime_bot
  have hlb : (l : B.R) ∉ (⊥ : Ideal B.R) := fun h => hl (by rw [Ideal.mem_bot.1 h]; exact q.zero_mem)
  obtain ⟨m, hm⟩ := exists_nat_eq_kd_of_ne_top (A := B) (I := ⊥ ⊔ lam B)
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (sup_le bot_le lam_le))
  obtain ⟨d, hd⟩ := exists_nat_eq_kd_of_ne_top (A := B) (I := ⊥) hb.ne_top
  obtain ⟨c, hc⟩ := exists_nat_eq_kd_of_ne_top (A := B) (I := q) hq.ne_top
  have h1 := kd_le_kd_sup_lam_add_one (A := B) (I := ⊥) fd
  have h2 := kd_sup_lam_add_one_le hb hlb
  have h3 := kd_add_one_le_of_prime_lt hb (bot_lt_iff_ne_bot.2 hq0)
  rw [hm, hd] at h1 h2
  rw [hc, hd] at h3
  have a1 : d ≤ m + 1 := by exact_mod_cast h1
  have a2 : m + 1 ≤ d := by exact_mod_cast h2
  have a3 : c + 1 ≤ d := by exact_mod_cast h3
  rw [hc, hd]
  suffices hmc : m ≤ c by
    have : c + 1 = d := by omega
    exact_mod_cast this
  rcases m with _ | k
  · exact Nat.zero_le _
  have h4 := cat_ge fd B hq hl hmin hm (by rw [hd]; exact_mod_cast (by omega : d = k + 1 + 1))
    (by rw [hc]; exact_mod_cast (by omega : c ≤ k + 1))
  rw [hc] at h4
  exact_mod_cast h4

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace ChangeOfWeight.KrullDimension₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem dim_loc_le (B : CompleteNoetherianLocalAlgebra E) {n : ℕ} (hB : ringKrullDim B.R = (n + 1 : ℕ)) :
    ringKrullDim (Localization.Away (l : B.R)) ≤ n := by
  rw [ringKrullDim_le_iff_height_le]
  intro P hP
  rw [← IsLocalization.height_under (Submonoid.powers (l : B.R)) P]
  have hu : (P.under B.R).IsPrime := Ideal.comap_isPrime _ _
  have hd := (IsLocalization.disjoint_under_iff (Submonoid.powers (l : B.R)) _ P).2 hP.ne_top
  have hlP : (l : B.R) ∉ P.under B.R := (Ideal.disjoint_powers_iff_notMem_of_isPrime _).1 hd
  have hlt : P.under B.R < maximalIdeal B.R :=
    lt_of_le_of_ne (le_maximalIdeal hu.ne_top) fun e => hlP (e ▸ lam_le l_lam)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hm : (maximalIdeal B.R).height = (n + 1 : ℕ) := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B.R)
    rw [hB] at this
    exact_mod_cast this
  rw [hm] at h1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (P.under B.R).height = k := by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (show (P.under B.R).height ≠ ⊤ from fun e => by
      rw [e] at h1
      simp at h1)
    exact ⟨k, hk.symm⟩
  rw [hk] at h1 ⊢
  have : k + 1 ≤ n + 1 := by exact_mod_cast h1
  exact_mod_cast (by omega : k ≤ n)

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace ChangeOfWeight.KrullDimension₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem chain_loc (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) {t : Ideal B.R} (ht : t.IsPrime)
    (hl : (l : B.R) ∉ t) {n : ℕ} (hkd : quotientKrullDim B t = (n + 1 : ℕ)) :
    ∃ p : LTSeries (PrimeSpectrum (Localization.Away (l : B.R))), p.length = n ∧
      t.map (algebraMap B.R _) ≤ p.head.asIdeal := by
  have h1 := kd_sup_lam_add_one_le ht hl
  obtain ⟨m, hm⟩ := exists_nat_eq_kd_of_ne_top (A := B) (I := t ⊔ lam B)
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (sup_le (le_maximalIdeal ht.ne_top) lam_le))
  rw [hm, hkd] at h1
  have hmn : m ≤ n := by
    have : m + 1 ≤ n + 1 := by exact_mod_cast h1
    omega
  obtain ⟨e', he', a, ha, hrad⟩ := sop (A := B) (I := t ⊔ lam B) (d := n) (by rw [hm]; exact_mod_cast hmn)
  have hfin : Module.Finite (OE E) (B.R ⧸ (t ⊔ Ideal.span (Set.range a))) := fin_quot fd fun q hq hle => by
    refine hrad.trans (hq.radical_le_iff.2 ?_)
    simp only [sup_le_iff] at hle ⊢
    exact ⟨⟨hle.1.1, hle.2⟩, hle.1.2⟩
  obtain ⟨y, hy⟩ := PolarisedDeformation.C.ptEx l E B t e' a fd ha
    (by rw [hkd]; exact_mod_cast (by omega : e' + 1 ≤ n + 1)) hfin
  have hty : t ≤ RingHom.ker y := le_sup_left.trans hy
  have hh := (FramedDeformation.htPt_holds l E B t y n fd ht hty).1 (by rw [hkd])
  have := RingHom.ker_isPrime y
  have hPb : ((RingHom.ker y).map (Ideal.Quotient.mk t)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hty)
  obtain ⟨p, hlast, hlen⟩ := Order.exists_series_of_le_height
    (⟨(RingHom.ker y).map (Ideal.Quotient.mk t), hPb⟩ : PrimeSpectrum (B.R ⧸ t)) (n := n)
    (by rw [← PrimeSpectrum.height_eq_orderHeight]; exact hh)
  obtain ⟨p1, hl1, hh1, hla1⟩ := series_quot t p
  have hlast1 : p1.last.asIdeal = RingHom.ker y := by
    rw [hla1, hlast]
    change Ideal.comap _ (Ideal.map _ _) = _
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hty]
  have hd : ∀ i, (l : B.R) ∉ (p1 i).asIdeal := fun i h => by
    have hi : p1 i ≤ p1.last := p1.monotone (Fin.le_last i)
    have h2 : (l : B.R) ∈ RingHom.ker y := hlast1 ▸ hi h
    rw [RingHom.mem_ker, map_natCast] at h2
    exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h2
  obtain ⟨p2, hl2, hh2⟩ := series_loc (l : B.R) p1 hd
  refine ⟨p2, hl2.trans (hl1.trans hlen), ?_⟩
  rw [hh2]
  refine Ideal.map_mono ?_
  rw [hh1]
  intro r hr
  rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hr]
  exact Ideal.zero_mem _

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace ChangeOfWeight.KrullDimension₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem setup (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (R : Type) [CommRing R] [IsDomain R]
    [Algebra (Localization.Away (l : A.R)) R] [Module.Finite (Localization.Away (l : A.R)) R] :
    ∃ (e : ℕ) (g : (mvPowerSeriesCompleteLocal fd (Fin e)).R →+* R) (hu : IsUnit (g (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R))),
      Function.Injective g ∧
      @Algebra.IsIntegral (Localization.Away (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R)) R _ _
        (liftAwayOfUnit _ g hu).toAlgebra := by
  let T := Localization.Away (l : A.R)
  let ι : A.R →+* R := (algebraMap T R).comp (algebraMap A.R T)
  have hp : (RingHom.ker ι).IsPrime := RingHom.ker_isPrime ι
  have hlR : IsUnit (ι (l : A.R)) := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (l : A.R)) (l : A.R)).map
    (algebraMap T R)
  have hlp : (l : A.R) ∉ RingHom.ker ι := fun h => by
    rw [RingHom.mem_ker] at h
    rw [h] at hlR
    exact not_isUnit_zero hlR
  obtain ⟨e, φ, hφi, hφf, -, -⟩ := PolarisedDeformation.C.norm l E A (RingHom.ker ι) fd hp hlp
  let ιb : A.R ⧸ RingHom.ker ι →+* R := Ideal.Quotient.lift _ ι fun a ha => ha
  have hιb : Function.Injective ιb := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ha
  let g : (mvPowerSeriesCompleteLocal fd (Fin e)).R →+* R := ιb.comp (φ : PS E e →+* A.R ⧸ RingHom.ker ι)
  have hgl : g (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R) = ι (l : A.R) := by simp only [map_natCast]
  have hu : IsUnit (g (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R)) := hgl ▸ hlR
  refine ⟨e, g, hu, hιb.comp hφi, ?_⟩
  refine isIntegral_liftAwayOfUnit (l : A.R) (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R) g hu (by rw [hgl]; rfl) fun a => ?_
  obtain ⟨f, hf, hev⟩ := hφf.to_isIntegral (Ideal.Quotient.mk _ a)
  refine ⟨f, hf, ?_⟩
  have h1 : algebraMap T R (algebraMap A.R T a) = ιb (Ideal.Quotient.mk _ a) := rfl
  rw [h1]
  have h2 := congrArg ιb hev
  rw [Polynomial.hom_eval₂, map_zero] at h2
  exact h2

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace ChangeOfWeight.KrullDimension₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem liftAwayOfUnit_inj {S R : Type} [CommRing S] [CommRing R] (d : S) (g : S →+* R) (hu : IsUnit (g d))
    (hg : Function.Injective g) : Function.Injective (liftAwayOfUnit d g hu) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨a, m⟩, hzm⟩ := IsLocalization.surj (Submonoid.powers d) z
  have hc := RingHom.congr_fun (liftAwayOfUnit_comp d g hu)
  have h1 : g a = 0 := by
    rw [← hc, RingHom.comp_apply]
    rw [← hzm, map_mul, hz, zero_mul]
  have ha : a = 0 := hg (h1.trans (map_zero g).symm)
  rw [ha, map_zero] at hzm
  exact (IsLocalization.map_units (Localization.Away d) m).mul_left_eq_zero.1 hzm

theorem t_min (fd : FiniteDimensional ℚ_[l] E) {e : ℕ} {R : Type} [CommRing R] [IsDomain R]
    (g : (mvPowerSeriesCompleteLocal fd (Fin e)).R →+* R) (hu : IsUnit (g (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R)))
    (hg : Function.Injective g)
    (hint : @Algebra.IsIntegral (Localization.Away (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R)) R _ _
      (liftAwayOfUnit _ g hu).toAlgebra)
    (Q : Ideal R) [hQ : Q.IsPrime] (hQh : Q.height ≤ 1) (t1 : Ideal (mvPowerSeriesCompleteLocal fd (Fin e)).R)
    (ht1 : t1.IsPrime) (ht10 : t1 ≠ ⊥)
    (ht1t : t1 ≤ (Q.comap (liftAwayOfUnit _ g hu)).comap (algebraMap _ (Localization.Away (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R)))) :
    t1 = (Q.comap (liftAwayOfUnit _ g hu)).comap (algebraMap _ (Localization.Away (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R))) := by
  have := ps_dom fd e
  have : IsDomain (PS E e) := NoZeroDivisors.to_isDomain _
  let S := mvPowerSeriesCompleteLocal fd (Fin e)
  let SL := Localization.Away (l : S.R)
  let ψ := liftAwayOfUnit (l : S.R) g hu
  let := ψ.toAlgebra
  have hl0 : (l : S.R) ≠ 0 := fun h => by rw [h, map_zero] at hu; exact not_isUnit_zero hu
  have hψ : Function.Injective ψ := liftAwayOfUnit_inj _ g hu hg
  have : FaithfulSMul SL R := (faithfulSMul_iff_algebraMap_injective SL R).2 hψ
  have : IsIntegrallyClosed S.R := (isCompletelyIntegrallyClosed_powerSeries e).closed
  have : IsIntegrallyClosed SL := isIntegrallyClosed_of_isLocalization (S := SL)
    (Submonoid.powers (l : S.R)) (powers_le_nonZeroDivisors_of_noZeroDivisors hl0)
  let s' := Q.comap (algebraMap SL R)
  have hs' : s'.IsPrime := Ideal.comap_isPrime _ _
  have hl1 : (l : S.R) ∉ t1 := fun h => by
    have h2 := ht1t h
    rw [Ideal.mem_comap, Ideal.mem_comap] at h2
    have h3 : ψ (algebraMap S.R SL (l : S.R)) = g (l : S.R) := RingHom.congr_fun (liftAwayOfUnit_comp _ g hu) _
    rw [h3] at h2
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 hu)
  have hdis := (Ideal.disjoint_powers_iff_notMem_of_isPrime (I := t1) (l : S.R)).2 hl1
  let t1' := t1.map (algebraMap S.R SL)
  have ht1' : t1'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) SL t1 ht1 hdis
  have hle : t1' ≤ s' := Ideal.map_le_iff_le_comap.2 ht1t
  have : Q.LiesOver s' := ⟨rfl⟩
  obtain ⟨P, hPQ, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := t1') (q := s') Q hle
  have hu1 : t1'.under S.R = t1 :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers _) SL ht1 hdis
  have hP0 : P ≠ ⊥ := by
    rintro rfl
    apply ht10
    rw [← hu1, hPo.over]
    simp only [Ideal.under_def]
    rw [Ideal.comap_bot_of_injective (algebraMap SL R) hψ, Ideal.comap_bot_of_injective _
      (IsLocalization.injective SL (powers_le_nonZeroDivisors_of_noZeroDivisors hl0))]
  have hPQ' : P = Q := by
    by_contra hne
    have hlt' : P < Q := lt_of_le_of_ne hPQ hne
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt'
    have h2 : P.height ≠ 0 := fun h => hP0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
    have h3 : (1 : ℕ∞) + 1 ≤ P.height + 1 := by gcongr; exact Order.one_le_iff_ne_zero.2 h2
    have h4 := (h3.trans h1).trans hQh
    norm_num at h4
  calc t1 = t1'.under S.R := hu1.symm
    _ = _ := by rw [hPo.over, hPQ']; rfl

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 IsLocalRing

namespace ChangeOfWeight.KrullDimension₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ge_main (fd : FiniteDimensional ℚ_[l] E) {e : ℕ} {R : Type} [CommRing R] [IsDomain R]
    (g : (mvPowerSeriesCompleteLocal fd (Fin e)).R →+* R) (hu : IsUnit (g (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R)))
    (hg : Function.Injective g)
    (hint : @Algebra.IsIntegral (Localization.Away (l : (mvPowerSeriesCompleteLocal fd (Fin e)).R)) R _ _
      (liftAwayOfUnit _ g hu).toAlgebra)
    (Q : Ideal R) [hQ : Q.IsPrime] (hQ0 : Q ≠ ⊥) (hQh : Q.height ≤ 1) :
    ringKrullDim R ≤ ringKrullDim (R ⧸ Q) + 1 := by
  have := ps_dom fd e
  let S := mvPowerSeriesCompleteLocal fd (Fin e)
  let SL := Localization.Away (l : S.R)
  let ψ := liftAwayOfUnit (l : S.R) g hu
  let := ψ.toAlgebra
  have hψ : Function.Injective ψ := liftAwayOfUnit_inj _ g hu hg
  let s' := Q.comap (algebraMap SL R)
  let t := s'.comap (algebraMap S.R SL)
  have ht : t.IsPrime := Ideal.comap_isPrime _ _
  have hlt : (l : S.R) ∉ t := fun h => by
    rw [Ideal.mem_comap, Ideal.mem_comap] at h
    have h3 : ψ (algebraMap S.R SL (l : S.R)) = g (l : S.R) := RingHom.congr_fun (liftAwayOfUnit_comp _ g hu) _
    change ψ _ ∈ Q at h
    rw [h3] at h
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  have hl0 : (l : S.R) ≠ 0 := fun h => by rw [h, map_zero] at hu; exact not_isUnit_zero hu
  have : IsDomain SL := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hl0)
  have hs'0 : s' ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot SL hQ0
  have ht0 : t ≠ ⊥ := fun h => hs'0 (by
    rw [← IsLocalization.map_under (Submonoid.powers (l : S.R)) SL s']
    change Ideal.map _ t = ⊥
    rw [h, Ideal.map_bot])
  have hcat := cat_min fd S ht hlt ht0 fun t1 ht1 ht10 ht1t => t_min fd g hu hg hint Q hQh t1 ht1 ht10 ht1t
  have hS : quotientKrullDim S ⊥ = (e + 1 : ℕ) :=
    (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S.R)).trans (dim_mvPowerSeriesCompleteLocal fd e)
  obtain ⟨c, hc⟩ := exists_nat_eq_kd_of_ne_top (A := S) (I := t) ht.ne_top
  rw [hS, hc] at hcat
  have hce : c = e := by
    have : c + 1 = e + 1 := by exact_mod_cast hcat
    omega
  have hmx := kd_add_one_le_of_prime_lt ht (lt_of_le_of_ne (le_maximalIdeal ht.ne_top) fun h => hlt (h ▸ lam_le l_lam))
  have hm0 : (0 : WithBot ℕ∞) ≤ quotientKrullDim S (maximalIdeal S.R) :=
    ringKrullDim_nonneg_of_nontrivial (R := S.R ⧸ maximalIdeal S.R)
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := by
    obtain ⟨k, hk⟩ := exists_nat_eq_kd_of_ne_top (A := S) (I := maximalIdeal S.R) (maximalIdeal.isMaximal _).ne_top
    rw [hk, hc] at hmx
    have : k + 1 ≤ c := by exact_mod_cast hmx
    exact ⟨e - 1, by omega⟩
  obtain ⟨p, hpl, hph⟩ := chain_loc fd S ht hlt (n := n) (by rw [hc, hce])
  have hlow := len_le_dim (U := SL) (V := R) Q p
    (le_trans (IsLocalization.map_under (Submonoid.powers (l : S.R)) SL s').ge hph)
  rw [hpl] at hlow
  have hup : ringKrullDim R ≤ (n + 1 : ℕ) := (dim_int (S := SL) (B := R)).trans
    (dim_loc_le S (n := n + 1) (dim_mvPowerSeriesCompleteLocal fd (n + 1)))
  refine hup.trans ?_
  push_cast
  gcongr

end ChangeOfWeight.KrullDimension₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A PolarisedDeformation IsLocalRing

theorem ChangeOfWeight.dimCatCHolds : ChangeOfWeight.T.DimCatC := by
  intro l _ E A R _ _ _ _ fd _ _ x Q hx hQ hxQ hmin
  have hle1 : ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim R :=
    calc ringKrullDim (R ⧸ Q) + 1 ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
          gcongr
          exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hxQ)
      _ ≤ ringKrullDim R :=
          ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx)
  obtain ⟨e, g, hu, hg, hint⟩ := ChangeOfWeight.KrullDimension₂.setup fd A R
  have : IsNoetherian (Localization.Away (l : A.R)) R := inferInstance
  have : IsNoetherianRing R := isNoetherian_of_tower (Localization.Away (l : A.R)) this
  have hQmin : Q ∈ (Ideal.span {x}).minimalPrimes :=
    ⟨⟨hQ, hxQ⟩, fun Q' hQ' hle => (hmin Q' hQ'.1 hQ'.2 hle).ge⟩
  have hQh := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x}) Q hQmin
  have hQ0 : Q ≠ ⊥ := fun h => hx (by
    rw [h, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot] at hxQ
    exact hxQ)
  exact le_antisymm hle1 (ChangeOfWeight.KrullDimension₂.ge_main fd g hu hg hint Q hQ0 hQh)

end
