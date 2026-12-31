import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.RegularSequences

namespace RamanujanBound.Variety
open Function MvPolynomial
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

variable (R M) in
def GenericFree : Prop := ∃ (r : R) (σ : Type) (v : σ → M), r ≠ 0 ∧ LinearIndependent R v ∧ ∀ m, ∃ n : ℕ, r ^ n • m ∈ Submodule.span R (.range v)

theorem GenericFree.of_equiv (h : GenericFree R M) (e : M ≃ₗ[R] N) : GenericFree R N := by
  obtain ⟨r, σ, v, hr, i, s⟩ := h
  refine ⟨r, σ, e.1 ∘ v, hr, i.map' _ e.ker, e.surjective.forall.2 fun m => (s m).imp fun n h => ?_⟩
  rw [Set.range_comp, Submodule.span_image]
  exact ⟨_, h, map_smul ..⟩

theorem GenericFree.regAt (h : GenericFree R M) :
    ∃ r : R, r ≠ 0 ∧ ∀ (I : Ideal R) (a : R), (∀ b, a * b ∈ I → b ∈ I) → RegAt (.powers r) M I a := by
  obtain ⟨r, σ, v, hr, i, s⟩ := h
  refine ⟨r, hr, fun I a h => (regAt_congr (Finsupp.linearCombination R v) (fun m e => ⟨1, Submonoid.one_mem _, ?_⟩) fun m => ?_).1 fun m hm => ?_⟩
  · rwa [one_smul, ← map_eq_zero_iff _ i]
  · obtain ⟨n, hn⟩ := s m
    rw [← Finsupp.range_linearCombination] at hn
    exact ⟨_, ⟨n, rfl⟩, hn⟩
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    rw [one_smul, ← m.sum_single]
    refine sum_mem fun j _ => ?_
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem_smul (h _ (by simpa using Submodule.smul_top_le_comap_smul_top I (Finsupp.lapply j) hm)) trivial

variable [IsDomain R]

theorem GenericFree.of_quot {S : Submodule R M} (h : GenericFree R S) (h' : GenericFree R (M ⧸ S)) : GenericFree R M := by
  obtain ⟨r, σ, v, hr, i, s⟩ := h
  obtain ⟨r', σ', w, hr', i', s'⟩ := h'
  obtain ⟨w, rfl⟩ := S.mkQ_surjective.comp_left w
  refine ⟨r * r', σ ⊕ σ', _, mul_ne_zero hr hr', i.sumElim_of_quotient w i', fun m => ?_⟩
  obtain ⟨n, hn⟩ := s' (S.mkQ m)
  rw [Set.range_comp, Submodule.span_image] at hn
  obtain ⟨u, hu, e⟩ := hn
  obtain ⟨l, hl⟩ := s ⟨r' ^ n • m - u, (Submodule.Quotient.eq S).1 e.symm⟩
  have hl := Submodule.mem_map_of_mem (f := S.subtype) hl
  rw [← Submodule.span_image, ← Set.range_comp] at hl
  rw [Set.Sum.elim_range, Submodule.span_union]
  refine ⟨l + n, ?_⟩
  convert Submodule.smul_mem _ (r ^ n * r' ^ l) (Submodule.add_mem_sup hl (Submodule.smul_mem _ (r ^ l) hu)) using 1
  · rfl
  simp only [map_smul, Submodule.subtype_apply]
  module

theorem genericFree_quot {σ : Type} [Finite σ] (o : MonomialOrder σ) (I : Ideal (MvPolynomial σ R)) : GenericFree R (MvPolynomial σ R ⧸ I) := by
  classical
  let L : Set (σ →₀ ℕ) := {d | ∃ g ∈ I, g ≠ 0 ∧ o.degree g = d}
  have pwo := Set.isPWO_of_wellQuasiOrderedLE L
  have fin : {d | Minimal (· ∈ L) d}.Finite := (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn (pwo.mono fun _ h => h.1)
  choose! g hI hg hd using fun d (h : d ∈ L) => h
  let r := ∏ d ∈ fin.toFinset, o.leadingCoeff (g d)
  let π := (Ideal.Quotient.mkₐ R I).toLinearMap
  have ker (p) : π p = 0 ↔ p ∈ I := Ideal.Quotient.eq_zero_iff_mem
  let v (d : ↥Lᶜ) : MvPolynomial σ R := monomial d 1
  refine ⟨r, _, π ∘ v, Finset.prod_ne_zero_iff.2 fun d h => o.leadingCoeff_ne_zero_iff.2 (hg d (fin.mem_toFinset.1 h).1), ?_, ?_⟩
  · refine LinearIndependent.map (v := v) ((basisMonomials σ R).linearIndependent.comp _ Subtype.val_injective)
      (Submodule.disjoint_def.2 fun p hp h => by_contra fun n => o.leadingCoeff_ne_zero_iff.2 n ?_)
    refine (Submodule.span_le (p := (lcoeff R (o.degree p)).ker)).2 (Set.range_subset_iff.2 fun d => ?_) hp
    have : d.1 ≠ o.degree p := fun e => d.2 ⟨p, (ker p).1 h, n, e.symm⟩
    simp [v, this]
  let V := (Submodule.span R (.range (π ∘ v))).comap π
  let W := (Submodule.torsion' R _ (Submonoid.powers r)).comap V.mkQ
  have mem (p) : p ∈ W ↔ ∃ n : ℕ, r ^ n • p ∈ V :=
    ⟨fun ⟨⟨_, n, e⟩, h⟩ => ⟨n, (Submodule.Quotient.mk_eq_zero V).1 (by subst e; exact h)⟩, fun ⟨n, h⟩ => ⟨⟨_, n, rfl⟩, (Submodule.Quotient.mk_eq_zero V).2 h⟩⟩
  have sum (p : MvPolynomial σ R) (h : ∀ d ∈ p.support, monomial d 1 ∈ W) : p ∈ W :=
    p.as_sum ▸ sum_mem fun d hd => by simpa [smul_monomial] using W.smul_mem (p.coeff d) (h d hd)
  suffices ∀ d, monomial d 1 ∈ W by
    rintro ⟨p⟩
    exact (mem p).1 (sum p fun d _ => this d)
  intro d
  induction d using (InvImage.wf o.toSyn wellFounded_lt).induction with | _ d ih
  by_cases h : d ∉ L
  · exact (mem _).2 ⟨0, by rw [pow_zero, one_smul]; exact Submodule.subset_span ⟨⟨d, h⟩, rfl⟩⟩
  obtain ⟨e, l, he⟩ := pwo.exists_le_minimal (not_not.1 h)
  obtain ⟨c, hc⟩ : o.leadingCoeff (g e) ∣ r := Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 he)
  obtain ⟨t, rfl⟩ := exists_add_of_le l
  let q := g e * monomial t c
  have hq : q ∈ W := (mem _).2 ⟨0, by simp [V, (ker q).2 (I.mul_mem_right _ (hI e he.1))]⟩
  have top : q.coeff (e + t) = r := by rw [coeff_mul_monomial, hc, MonomialOrder.leadingCoeff, hd e he.1]
  have : r • monomial (e + t) 1 - q ∈ W := sum _ fun b hb => ih b <| by
    have n : e + t ≠ b := by rintro rfl; simp [top] at hb
    refine lt_of_le_of_ne ((o.le_degree (f := q) (by simpa [n] using hb)).trans (o.degree_mul_le.trans ?_)) (o.toSyn.injective.ne n.symm)
    simpa [hd e he.1] using o.degree_monomial_le (d := t) c
  obtain ⟨n, hn⟩ := (mem _).1 ((W.sub_mem_iff_left hq).1 this)
  exact (mem _).2 ⟨n + 1, by rwa [pow_succ, mul_smul]⟩

variable (R M) in
theorem genericFree (A : Type) [CommRing A] [Algebra R A] [Algebra.FiniteType R A] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    GenericFree R M := by
  obtain ⟨n, v, h⟩ := Module.Finite.exists_fin (R := A) (M := M)
  induction n generalizing M with
  | zero =>
    refine ⟨1, _, v, one_ne_zero, linearIndependent_empty_type, fun m => ⟨0, ?_⟩⟩
    simpa using h.ge (Submodule.mem_top (x := m))
  | succ n ih =>
    let S := (LinearMap.toSpanSingleton A M (v 0)).range
    refine .of_quot (S := S.restrictScalars R) ?_ ((ih (M ⧸ S) (fun i => S.mkQ (v i.succ)) ?_).of_equiv (Submodule.Quotient.restrictScalarsEquiv R S).symm)
    · obtain ⟨l, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A ⧸ (LinearMap.toSpanSingleton A M (v 0)).ker)).1 inferInstance
      have e := LinearEquiv.restrictScalars R (S := A) (LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton A M (v 0)))
      have := ((genericFree_quot .lex _).of_equiv (Ideal.quotientKerAlgEquivOfSurjective hf).toLinearEquiv).of_equiv e
      exact this
    · refine eq_top_iff.2 (S.mkQ_surjective.forall.2 fun m _ => ?_)
      refine (Submodule.span_le (p := .comap S.mkQ (.span A _))).2 (Set.range_subset_iff.2 (Fin.cases ?_ fun i => ?_))
        (h.ge (Submodule.mem_top (x := m)))
      exacts [Submodule.le_comap_mkQ S _ ⟨1, one_smul ..⟩, Submodule.subset_span ⟨i, rfl⟩]

end RamanujanBound.Variety
