import Mathlib
open NumberField IsDedekindDomain Module Polynomial
namespace ReciprocityAllWeights
variable {F : Type} [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K]

noncomputable def splitCount (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 F) = v ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1}.ncard

variable {K} in
omit [NumberField F] [NumberField K] in
theorem under_eq_iff_mem {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 K)} :
    w.under (𝓞 F) = v ↔ w.asIdeal ∈ v.asIdeal.primesOver (𝓞 K) :=
  ⟨fun h => ⟨w.isPrime, ⟨h ▸ rfl⟩⟩, fun h => HeightOneSpectrum.ext h.2.over.symm⟩

theorem finite_over (v : HeightOneSpectrum (𝓞 F)) : {w : HeightOneSpectrum (𝓞 K) | w.under (𝓞 F) = v}.Finite := by
  have := v.isMaximal
  refine .of_finite_image (f := HeightOneSpectrum.asIdeal) ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).subset ?_)
    fun _ _ _ _ => HeightOneSpectrum.ext
  rintro _ ⟨w, hw, rfl⟩
  exact under_eq_iff_mem.1 hw

theorem sum_over (v : HeightOneSpectrum (𝓞 F)) :
    ∑ w ∈ (finite_over K v).toFinset, w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = finrank F K := by
  have := v.isMaximal
  have := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).fintype
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 K)]
  refine Finset.sum_bij (fun w hw => ⟨w.asIdeal, under_eq_iff_mem.1 ((finite_over K v).mem_toFinset.1 hw)⟩) (by simp)
    (fun _ _ _ _ h => HeightOneSpectrum.ext (congrArg Subtype.val h)) (fun q _ => ?_) fun _ _ => rfl
  have := q.2.2
  exact ⟨⟨q.1, q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot q.1⟩, (finite_over K v).mem_toFinset.2 (under_eq_iff_mem.2 q.2), rfl⟩

variable {K} in
theorem inertiaDeg_pos (w : HeightOneSpectrum (𝓞 K)) : 0 < w.asIdeal.inertiaDeg (𝓞 F) :=
  have := w.isPrime
  Ideal.inertiaDeg_pos _ _

variable {K} in
theorem ramificationIdx_pos (w : HeightOneSpectrum (𝓞 K)) : 0 < w.asIdeal.ramificationIdx (𝓞 F) :=
  have := w.isPrime
  Ideal.ramificationIdx_pos _ _

theorem splitCount_le (v : HeightOneSpectrum (𝓞 F)) : splitCount K v ≤ finrank F K := by
  refine (Set.ncard_le_ncard (fun w hw => hw.1) (finite_over K v)).trans ?_
  rw [Set.ncard_eq_toFinset_card _ (finite_over K v), ← sum_over K v, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w _ => Nat.mul_pos (ramificationIdx_pos w) (inertiaDeg_pos w)

variable {K} in
theorem exhaust {v : HeightOneSpectrum (𝓞 F)} (A : Finset (HeightOneSpectrum (𝓞 K))) (d : HeightOneSpectrum (𝓞 K) → ℕ)
    (above : ∀ w ∈ A, w.under (𝓞 F) = v) (le : ∀ w ∈ A, d w ≤ w.asIdeal.inertiaDeg (𝓞 F)) (sum : ∑ w ∈ A, d w = finrank F K) :
    ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v →
      w ∈ A ∧ w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = d w := by
  classical
  have sub : A ⊆ (finite_over K v).toFinset := fun w hw => (finite_over K v).mem_toFinset.2 (above w hw)
  have all : ∑ w ∈ (finite_over K v).toFinset, (if w ∈ A then d w else 0) =
      ∑ w ∈ (finite_over K v).toFinset, w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) := by
    rw [sum_over, ← sum, Finset.sum_ite_mem, Finset.inter_eq_right.2 sub]
  intro w hw
  have eq := (Finset.sum_eq_sum_iff_of_le fun u _ => ?_).1 all w ((finite_over K v).mem_toFinset.2 hw)
  · have e := ramificationIdx_pos (F := F) w
    have f := inertiaDeg_pos (F := F) w
    split_ifs at eq with mem
    · have := le w mem
      have one : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by nlinarith
      exact ⟨mem, one, by rw [eq, one, one_mul]⟩
    · exact absurd eq (Nat.mul_pos e f).ne
  · split_ifs with mem
    · exact (le u mem).trans (Nat.le_mul_of_pos_left _ (ramificationIdx_pos u))
    · exact Nat.zero_le _


theorem quadratic_cases (two : finrank F K = 2) (v : HeightOneSpectrum (𝓞 F))
    (unr : ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    (∃ w₀ : HeightOneSpectrum (𝓞 K), (∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v ↔ w = w₀) ∧ w₀.asIdeal.inertiaDeg (𝓞 F) = 2 ∧ splitCount K v = 0) ∨
    ∃ w₁ w₂ : HeightOneSpectrum (𝓞 K), w₁ ≠ w₂ ∧ (∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v ↔ w = w₁ ∨ w = w₂) ∧
      w₁.asIdeal.inertiaDeg (𝓞 F) = 1 ∧ w₂.asIdeal.inertiaDeg (𝓞 F) = 1 ∧ splitCount K v = 2 := by
  classical
  have sum := sum_over K v
  rw [two] at sum
  obtain ⟨w₁, mem⟩ := Finset.nonempty_of_sum_ne_zero (sum.trans_ne two_ne_zero)
  have h₁ : w₁.under (𝓞 F) = v := (finite_over K v).mem_toFinset.1 mem
  by_cases other : ∃ w₂ : HeightOneSpectrum (𝓞 K), w₂.under (𝓞 F) = v ∧ w₁ ≠ w₂
  · obtain ⟨w₂, h₂, ne⟩ := other
    have all := exhaust (v := v) {w₁, w₂} (fun _ => 1) (by simp [h₁, h₂]) (fun w _ => inertiaDeg_pos w) (by simp [two, ne])
    have iff (w : HeightOneSpectrum (𝓞 K)) : w.under (𝓞 F) = v ↔ w = w₁ ∨ w = w₂ :=
      ⟨fun h => by simpa using (all w h).1, by rintro (rfl | rfl) <;> assumption⟩
    refine .inr ⟨w₁, w₂, ne, iff, (all w₁ h₁).2.2, (all w₂ h₂).2.2, ?_⟩
    rw [splitCount, ← Set.ncard_pair ne]
    congr 1
    ext w
    exact ⟨fun h => (iff w).1 h.1, fun h => ⟨(iff w).2 h, (all w ((iff w).2 h)).2.2⟩⟩
  · have iff (w : HeightOneSpectrum (𝓞 K)) : w.under (𝓞 F) = v ↔ w = w₁ :=
      ⟨fun h => by_contra fun ne => other ⟨w, h, Ne.symm ne⟩, fun h => h ▸ h₁⟩
    rw [show (finite_over K v).toFinset = {w₁} by ext w; simp [iff], Finset.sum_singleton, unr w₁ h₁, one_mul] at sum
    refine .inl ⟨w₁, iff, sum, ?_⟩
    rw [splitCount, ← Set.ncard_empty (HeightOneSpectrum (𝓞 K))]
    congr 1
    refine Set.eq_empty_of_forall_notMem fun w h => ?_
    have := h.2
    rw [(iff w).1 h.1] at this
    omega

variable {K} in
theorem exists_place_of_factor (θ : 𝓞 K) (v : HeightOneSpectrum (𝓞 F)) {h : (𝓞 F ⧸ v.asIdeal)[X]} (monic : h.Monic) (irr : Irreducible h)
    (dvd : h ∣ (minpoly (𝓞 F) θ).map (Ideal.Quotient.mk v.asIdeal)) :
    ∃ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v ∧ h.natDegree ≤ w.asIdeal.inertiaDeg (𝓞 F) ∧ (θ ∈ w.asIdeal ↔ h ∣ X) := by
  have := v.isMaximal
  let := Ideal.Quotient.field v.asIdeal
  have prime : (Ideal.span {h}).IsPrime := (Ideal.span_singleton_prime irr.ne_zero).2 irr.prime
  obtain ⟨Q, hQ, mem⟩ : ∃ Q : Ideal (𝓞 K), Q.IsPrime ∧ ∀ p : (𝓞 F)[X], aeval θ p ∈ Q ↔ h ∣ p.map (Ideal.Quotient.mk v.asIdeal) := by
    let : Algebra (𝓞 F)[X] (𝓞 K) := (aeval θ : (𝓞 F)[X] →ₐ[𝓞 F] 𝓞 K).toRingHom.toAlgebra
    have : IsScalarTower (𝓞 F) (𝓞 F)[X] (𝓞 K) := .of_algebraMap_eq fun a => ((aeval θ : (𝓞 F)[X] →ₐ[𝓞 F] 𝓞 K).commutes a).symm
    have : Algebra.IsIntegral (𝓞 F)[X] (𝓞 K) := .tower_top (𝓞 F)
    obtain ⟨Q, hQ, eq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K)
      ((Ideal.span {h}).comap (mapRingHom (Ideal.Quotient.mk v.asIdeal))) fun p hp =>
        Ideal.mem_span_singleton.2 (dvd.trans (Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral θ) hp)))
    exact ⟨Q, hQ, fun p => (SetLike.ext_iff.1 eq p).trans Ideal.mem_span_singleton⟩
  have lies : Q.LiesOver v.asIdeal := ⟨Ideal.ext fun a => by
    rw [Ideal.under, Ideal.mem_comap, ← aeval_C θ, mem, map_C, ← Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun zero => by simp [zero], fun d => by_contra fun ne => irr.not_isUnit (isUnit_of_dvd_unit d (isUnit_C.2 (Ne.isUnit ne)))⟩⟩
  let w : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : Q.IsMaximal := w.isMaximal
  let := Ideal.Quotient.field Q
  refine ⟨w, under_eq_iff_mem.2 ⟨hQ, lies⟩, ?_, by simpa using mem X⟩
  obtain ⟨p, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective h
  have root : aeval (Ideal.Quotient.mk Q θ) (p.map (Ideal.Quotient.mk v.asIdeal)) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 ((mem p).2 dvd_rfl)
    rw [← this, ← Ideal.Quotient.algebraMap_eq, ← Ideal.Quotient.algebraMap_eq, aeval_map_algebraMap, aeval_algebraMap_apply]
  rw [minpoly.eq_of_irreducible_of_monic irr root monic, show w.asIdeal = Q from rfl, Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal Q]
  exact minpoly.natDegree_le _

theorem exists_irreducible (k : Type) [Field k] [Finite k] {n : ℕ} (hn : 0 < n) :
    ∃ h : k[X], h.Monic ∧ Irreducible h ∧ h.natDegree = n ∧ ¬h ∣ X := by
  obtain rfl | lt := (Nat.succ_le_of_lt hn).eq_or_lt
  · exact ⟨X - C 1, monic_X_sub_C 1, irreducible_X_sub_C 1, natDegree_X_sub_C 1, by rw [dvd_iff_isRoot]; simp⟩
  obtain ⟨p, _⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨α, top⟩ := Field.exists_primitive_element k (FiniteField.Extension k p n)
  have int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have deg : (minpoly k α).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank int, top, IntermediateField.finrank_top', FiniteField.finrank_extension]
  refine ⟨_, minpoly.monic int, minpoly.irreducible int, deg, fun d => ?_⟩
  have := natDegree_le_of_dvd d X_ne_zero
  rw [deg, natDegree_X] at this
  omega

theorem exists_place_notMem (T : Finset (HeightOneSpectrum (𝓞 F))) : ∃ u, u ∉ T := by
  obtain ⟨n, pos, dvd⟩ : ∃ n ≠ 0, ∀ v ∈ T, Ideal.absNorm v.asIdeal ∣ n :=
    ⟨∏ v ∈ T, Ideal.absNorm v.asIdeal, Finset.prod_ne_zero_iff.2 fun v _ => Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot,
      fun v h => Finset.dvd_prod_of_mem _ h⟩
  have nonunit : Ideal.span {((n + 1 : ℕ) : 𝓞 F)} ≠ ⊤ := fun top => by
    have h : Ideal.absNorm (Ideal.span {((n + 1 : ℕ) : 𝓞 F)}) = 1 := by rw [top, Ideal.absNorm_top]
    rw [Ideal.absNorm_span_natCast, Nat.pow_eq_one] at h
    exact h.elim (fun h => pos (Nat.succ_injective h)) (finrank_pos (R := ℤ) (M := 𝓞 F)).ne'
  obtain ⟨M, max, le⟩ := Ideal.exists_le_maximal _ nonunit
  have mem : ((n + 1 : ℕ) : 𝓞 F) ∈ M := le (Ideal.mem_span_singleton_self _)
  have ne : M ≠ ⊥ := fun bot => by
    rw [bot, Ideal.mem_bot, Nat.cast_eq_zero] at mem
    exact Nat.succ_ne_zero n mem
  refine ⟨⟨M, max.isPrime, ne⟩, fun h => max.ne_top ?_⟩
  obtain ⟨c, hc⟩ := dvd _ h
  have inM : (n : 𝓞 F) ∈ M := by
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem M)
  rw [Ideal.eq_top_iff_one]
  simpa using M.sub_mem mem inM

theorem exists_monic (N : ℕ) (T : Finset (HeightOneSpectrum (𝓞 F))) (G : ∀ v : HeightOneSpectrum (𝓞 F), (𝓞 F ⧸ v.asIdeal)[X])
    (monic : ∀ v, (G v).Monic) (deg : ∀ v, (G v).natDegree = N) :
    ∃ g : (𝓞 F)[X], g.Monic ∧ ∀ v ∈ T, g.map (Ideal.Quotient.mk v.asIdeal) = G v := by
  have lift (i : ℕ) : ∃ a : 𝓞 F, ∀ v ∈ T, Ideal.Quotient.mk v.asIdeal a = (G v).coeff i :=
    (Ideal.pi_quotient_surjective (I := fun v : T => v.1.asIdeal)
      (fun v w ne => v.1.isCoprime_of_ne w.1 fun eq => ne (Subtype.ext eq)) fun v => (G v).coeff i).imp fun a h v mem => h ⟨v, mem⟩
  choose a ha using lift
  refine ⟨X ^ N + ∑ i : Fin N, C (a i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), fun v mem => ?_⟩
  rw [(monic v).as_sum, deg, Finset.sum_range]
  simp [Polynomial.map_sum, ha _ v mem]


theorem exists_field (F : Type) [Field F] [NumberField F] (N : ℕ) (hN : 2 ≤ N) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (s : HeightOneSpectrum (𝓞 F) → Prop) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), finrank F K = N ∧ ∀ v ∈ T,
      (∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1) ∧
      (¬ s v → ∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v → w.asIdeal.inertiaDeg (𝓞 F) = N) ∧
      (s v → ∃ w₁ w₂ : HeightOneSpectrum (𝓞 K), w₁ ≠ w₂ ∧ (∀ w : HeightOneSpectrum (𝓞 K), w.under (𝓞 F) = v ↔ w = w₁ ∨ w = w₂) ∧
        w₁.asIdeal.inertiaDeg (𝓞 F) = 1 ∧ w₂.asIdeal.inertiaDeg (𝓞 F) = N - 1) := by
  classical
  obtain ⟨u, out⟩ := exists_place_notMem T
  have each (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (hn : 0 < n) :
      ∃ h : (𝓞 F ⧸ v.asIdeal)[X], h.Monic ∧ Irreducible h ∧ h.natDegree = n ∧ ¬h ∣ X := by
    have := v.isMaximal
    let := Ideal.Quotient.field v.asIdeal
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    exact exists_irreducible _ hn
  choose A monicA irrA degA _ using fun v => each v (show 0 < N by omega)
  choose B monicB irrB degB notB using fun v => each v (show 0 < N - 1 by omega)
  have dom (v : HeightOneSpectrum (𝓞 F)) : IsDomain (𝓞 F ⧸ v.asIdeal) := have := v.isPrime; inferInstance
  obtain ⟨g, monic, eq⟩ := exists_monic N (insert u T) (fun v => if v ∈ T ∧ s v then X * B v else A v)
    (fun v => by split_ifs; exacts [monic_X.mul (monicB v), monicA v])
    fun v => by
      split_ifs
      · rw [natDegree_X_mul (monicB v).ne_zero, degB]; omega
      · exact degA v
  have atU : g.map (Ideal.Quotient.mk u.asIdeal) = A u := (eq u (Finset.mem_insert_self ..)).trans (if_neg fun h => out h.1)
  have deg : g.natDegree = N := by rw [← monic.natDegree_map (Ideal.Quotient.mk u.asIdeal), atU, degA]
  have irr : Irreducible g := monic.irreducible_of_irreducible_map _ _ (atU ▸ irrA u)
  have irrF : Fact (Irreducible (g.map (algebraMap (𝓞 F) F))) := ⟨(monic.irreducible_iff_irreducible_map_fraction_map (K := F)).1 irr⟩
  obtain ⟨K, _, _, rank, x, root⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra F K), finrank F K = N ∧
      ∃ x : K, aeval x (g.map (algebraMap (𝓞 F) F)) = 0 :=
    ⟨AdjoinRoot (g.map (algebraMap (𝓞 F) F)), inferInstance, inferInstance,
      by rw [(AdjoinRoot.powerBasis irrF.out.ne_zero).finrank, AdjoinRoot.powerBasis_dim, monic.natDegree_map, deg],
      AdjoinRoot.root _, by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]⟩
  have : Module.Finite F K := finite_of_finrank_pos (by omega)
  have : NumberField K := .of_module_finite F K
  rw [aeval_map_algebraMap] at root
  obtain ⟨θ, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K) (R := 𝓞 F)).1 (⟨g, monic, root⟩ : IsIntegral (𝓞 F) x)
  rw [aeval_algebraMap_apply, FaithfulSMul.algebraMap_eq_zero_iff] at root
  have int : IsIntegral (𝓞 F) θ := Algebra.IsIntegral.isIntegral θ
  have min : minpoly (𝓞 F) θ = g := eq_of_monic_of_associated (minpoly.monic int) monic
    ((minpoly.irreducible int).associated_of_dvd irr (minpoly.isIntegrallyClosed_dvd int root))
  refine ⟨K, inferInstance, inferInstance, inferInstance, rank, fun v mem => ?_⟩
  have atV := eq v (Finset.mem_insert_of_mem mem)
  rw [← min] at atV
  by_cases hs : s v
  · rw [if_pos ⟨mem, hs⟩] at atV
    obtain ⟨w₁, h₁, -, in₁⟩ := exists_place_of_factor θ v monic_X irreducible_X (atV ▸ dvd_mul_right ..)
    obtain ⟨w₂, h₂, le₂, in₂⟩ := exists_place_of_factor θ v (monicB v) (irrB v) (atV ▸ dvd_mul_left ..)
    have ne : w₁ ≠ w₂ := fun e => notB v (in₂.1 (e ▸ in₁.2 dvd_rfl))
    have all := exhaust (v := v) {w₁, w₂} (fun w => if w = w₂ then N - 1 else 1) (by simp [h₁, h₂])
      (fun w _ => by
        split_ifs with e
        · rw [e, ← degB v]; exact le₂
        · exact inertiaDeg_pos w)
      (by rw [Finset.sum_pair ne, if_neg ne, if_pos rfl]; omega)
    exact ⟨fun w h => (all w h).2.1, fun no => absurd hs no, fun _ => ⟨w₁, w₂, ne,
      fun w => ⟨fun h => by simpa using (all w h).1, by rintro (rfl | rfl) <;> assumption⟩,
      (all w₁ h₁).2.2.trans (if_neg ne), (all w₂ h₂).2.2.trans (if_pos rfl)⟩⟩
  · rw [if_neg fun h => hs h.2] at atV
    obtain ⟨w₀, h₀, le, -⟩ := exists_place_of_factor θ v (monicA v) (irrA v) (atV ▸ dvd_rfl)
    have all := exhaust (v := v) {w₀} (fun _ => N) (by simp [h₀]) (by simpa [degA] using le) (by simp [rank])
    exact ⟨fun w h => (all w h).2.1, fun _ w h => (all w h).2.2, fun yes => absurd yes hs⟩

end ReciprocityAllWeights
