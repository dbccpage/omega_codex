import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms.IArtinian
open IsLocalRing

lemma adjoin_eq_top {k R ι : Type} [Field k] [CommRing R] [Algebra k R] [Fintype ι] (x : ι → R)
    (hk : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ Ideal.span (Set.range x)) (hn : IsNilpotent (Ideal.span (Set.range x))) :
    Algebra.adjoin k (Set.range x) = ⊤ := by
  have key : ∀ (j : ℕ) (r : R), ∃ a ∈ Algebra.adjoin k (Set.range x), r - a ∈ Ideal.span (Set.range x) ^ j := by
    intro j
    induction j with
    | zero => intro r; exact ⟨0, zero_mem _, by simp⟩
    | succ j ih =>
      intro r
      obtain ⟨c, hc⟩ := hk r
      obtain ⟨f, hf⟩ := Ideal.mem_span_range_iff_exists_fun.mp hc
      choose a ha ht using fun i => ih (f i)
      refine ⟨algebraMap k R c + ∑ i, a i * x i, add_mem (Subalgebra.algebraMap_mem _ c)
        (sum_mem fun i _ => mul_mem (ha i) (Algebra.subset_adjoin ⟨i, rfl⟩)), ?_⟩
      have e : r - (algebraMap k R c + ∑ i, a i * x i) = ∑ i, (f i - a i) * x i := by
        simp only [sub_mul, Finset.sum_sub_distrib, hf]; ring
      rw [e, pow_succ]
      exact sum_mem fun i _ => Ideal.mul_mem_mul (ht i) (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨N, hN⟩ := hn
  refine eq_top_iff.mpr fun r _ => ?_
  obtain ⟨a, ha, h⟩ := key N r
  rw [hN, Submodule.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at h
  exact h ▸ ha

lemma finrank_le {k R ι : Type} [Field k] [CommRing R] [Algebra k R] [Fintype ι] (x : ι → R) (p : ℕ)
    (hx : ∀ i, x i ^ p = 0) (h : Algebra.adjoin k (Set.range x) = ⊤) : Module.finrank k R ≤ p ^ Fintype.card ι := by
  classical
  have hs : Submodule.span k (Set.range fun e : ι → Fin p => ∏ i, x i ^ (e i : ℕ)) = ⊤ := by
    refine eq_top_iff.mpr fun r _ => ?_
    have hr : r ∈ (MvPolynomial.aeval (R := k) x).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, h]; trivial
    obtain ⟨f, rfl⟩ := hr
    change MvPolynomial.aeval x f ∈ _
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact add_mem (hf trivial) (hg trivial)
    | monomial u c =>
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ ?_
      by_cases hu : ∀ i, u i < p
      · exact Submodule.subset_span ⟨fun i => ⟨u i, hu i⟩, rfl⟩
      · obtain ⟨i, hi⟩ := not_forall.mp hu
        rw [Finset.prod_eq_zero (f := fun i => x i ^ u i) (Finset.mem_univ i) (pow_eq_zero_of_le (not_lt.mp hi) (hx i))]
        exact zero_mem _
  have := finrank_range_le_card (R := k) (fun e : ι → Fin p => ∏ i, x i ^ (e i : ℕ))
  rw [Set.finrank, hs, finrank_top] at this
  simpa using this

lemma isMaximal_of_mem {R : Type} [CommRing R] [Module.Finite ℤ R] {p : ℕ} (hp : p.Prime) (q : Ideal R) [hq : q.IsPrime]
    (h : (p : R) ∈ q) : q.IsMaximal := by
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap ℤ R) (fun r => Algebra.IsIntegral.isIntegral r) q ?_
  refine IsPrime.to_maximal_ideal fun h0 => ?_
  have : (p : ℤ) ∈ q.comap (algebraMap ℤ R) := by simpa using h
  rw [h0, Ideal.mem_bot] at this
  exact hp.ne_zero (by exact_mod_cast this)

end MainClauses.AbelianCuspForms.IArtinian

namespace MainClauses.AbelianCuspForms
open IsLocalRing IArtinian

theorem height_one : St_height_one := by
  intro k R _ _ _ _ _ p hp hk hx
  have : IsNoetherianRing R := isNoetherian_of_tower k inferInstance
  have fg : (maximalIdeal R).FG := IsNoetherian.noetherian _
  obtain ⟨s, hc, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank fg
  have hs' : Ideal.span (Set.range fun i : s => (i : R)) = maximalIdeal R := by
    rw [Subtype.range_coe_subtype]; exact hs
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, ← hc, ← Fintype.card_coe]
  refine finrank_le (fun i : s => (i : R)) p (fun i => hx _ (hs' ▸ Ideal.subset_span ⟨i, rfl⟩)) (adjoin_eq_top _ (fun r => ?_) ?_)
  · obtain ⟨c, h⟩ := hk (residue R r)
    refine ⟨c, ?_⟩
    rw [hs', ← residue_eq_zero_iff, map_sub, ← h, sub_eq_zero]
    rfl
  · rw [hs']
    exact fg.isNilpotent_iff_le_nilradical.mpr fun y hy => ⟨p, hx y hy⟩

theorem idempotent : St_idempotent := by
  intro R _ _ p M w hp hw hpw
  have : IsNoetherianRing R := isNoetherian_of_tower ℤ inferInstance
  have hfin : {w' : Ideal R | w'.IsMaximal ∧ (p : R) ∈ w' ∧ w' ≠ w}.Finite := by
    refine (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {(p : R)})).subset ?_
    rintro w' ⟨h₁, h₂, -⟩
    refine ⟨⟨h₁.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr h₂⟩, fun q hq hle => ?_⟩
    have := hq.1
    exact ((isMaximal_of_mem hp q ((Ideal.span_singleton_le_iff_mem _).mp hq.2)).eq_of_le h₁.ne_top hle).ge
  have hsup : (w ⊔ ⨅ i ∈ hfin.toFinset, i) = ⊤ := Ideal.sup_iInf_eq_top fun i hi => by
    have hi := hfin.mem_toFinset.mp hi
    exact hw.coprime_of_ne hi.1 hi.2.2.symm
  obtain ⟨b, hb, a, ha, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hsup)
  have ha' : ∀ w' : Ideal R, w'.IsMaximal → (p : R) ∈ w' → w' ≠ w → a ∈ w' := fun w' h₁ h₂ h₃ =>
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp ha w') (hfin.mem_toFinset.mpr ⟨h₁, h₂, h₃⟩)
  have hrad : a * b ∈ (Ideal.span {(p : R)}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro q ⟨hle, hq⟩
    have hpq := (Ideal.span_singleton_le_iff_mem _).mp hle
    by_cases e : q = w
    · exact e ▸ Ideal.mul_mem_left _ _ hb
    · exact Ideal.mul_mem_right _ _ (ha' q (isMaximal_of_mem hp q hpq) hpq e)
  obtain ⟨N, hN⟩ := hrad
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hN
  have hcop : IsCoprime a b := ⟨1, 1, by rw [one_mul, one_mul, add_comm, hab]⟩
  obtain ⟨u, v, huv⟩ := hcop.pow (m := N * M + 1) (n := N * M + 1)
  have e : 1 - u * a ^ (N * M + 1) = v * b ^ (N * M + 1) := by rw [← huv]; ring
  refine ⟨u * a ^ (N * M + 1), c ^ M * (u * v * (a * b)), ?_, ?_, fun w' h₁ h₂ h₃ => ?_⟩
  · rw [e, ← mul_assoc ((p : R) ^ M), ← mul_pow, ← hc, ← pow_mul]; ring
  · rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hb _ (Nat.succ_pos _))
  · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (ha' w' h₁ h₂ h₃) _ (Nat.succ_pos _))

end MainClauses.AbelianCuspForms
