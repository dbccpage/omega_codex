import Gln.GaussianModel.Varieties.Jets.ThickGraph
import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety RamanujanBound.Stable Function IsLocalRing MvPolynomial

theorem bounded_cut {ι A L B L' : Type} [CommRing A] [IsNoetherianRing A] [CommRing L] [Algebra A L] (T : Submonoid A) [IsLocalization T L]
    [IsRegularLocalRing L] [CommRing B] [CommRing L'] [Nontrivial L'] {ψ : B →+* L'} (h : Stable.Bounded (algebraMap A L)) {β : A →+* B} (γ : L →+* L')
    (onto : Surjective β) (w : ∀ a, ψ (β a) = γ (algebraMap A L a)) (s : Finset ι) (F : ι → A) (zero : ∀ i, β (F i) = 0)
    (der : ∀ i ∈ s, ∃ D : A →+ A, (∀ a b, D (a * b) = a * D b + b * D a) ∧ IsUnit (algebraMap A L (D (F i))) ∧ ∀ j ≠ i, D (F j) = 0)
    (span : ∀ a, β a = 0 → ∃ t ∈ T, t * a ∈ Ideal.span (F '' s)) : Stable.Bounded ψ := by
  classical
  induction s using Finset.induction generalizing A L with
  | empty =>
    let := β.toAlgebra
    exact h.cut T onto γ w (divides_zero (L := L) T fun a z => (IsLocalization.map_eq_zero_iff T L a).2 (by simpa using span a z)) 0 (u := 1) (by simp) (by simp)
  | insert i s n ih =>
    obtain ⟨D, leibniz, unit, -⟩ := der i (by simp)
    have z : γ (algebraMap A L (F i)) = 0 := by rw [← w, zero, map_zero]
    have m : algebraMap A L (F i) ∈ maximalIdeal L := fun u => (u.map γ).ne_zero z
    have k : algebraMap A L (F i) ∉ maximalIdeal L ^ 2 := by
      let P := (maximalIdeal L).comap (algebraMap A L)
      rw [← IsLocalization.map_under T L (maximalIdeal L), ← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff T, sq]
      rintro ⟨t, ht, k⟩
      have : D (t * F i) ∈ P := Submodule.mul_induction_on k (fun a x b y => leibniz a b ▸ add_mem (P.mul_mem_right _ x) (P.mul_mem_right _ y))
        fun _ _ x y => D.map_add .. ▸ add_mem x y
      rw [leibniz, P.add_mem_iff_left (P.mul_mem_right _ m), Ideal.mem_comap, map_mul] at this
      exact this ((IsLocalization.map_units L ⟨t, ht⟩).mul unit)
    let I := Ideal.span {F i}
    have e : I.map (algebraMap A L) = .span {algebraMap A L (F i)} := by rw [Ideal.map_span, Set.image_singleton]
    have r : IsRegularLocalRing (L ⧸ I.map (algebraMap A L)) := by rw [e]; exact RegularLocal.quotient_singleton m k
    refine ih (A := A ⧸ I) (L := L ⧸ I.map (algebraMap A L)) (Algebra.algebraMapSubmonoid _ T)
      (h.cut T Ideal.Quotient.mk_surjective (Ideal.Quotient.mk _) (fun _ => rfl) (divides_span (L := L) T fun e => k (e ▸ zero_mem _))
        (.mk' D.toIntLinearMap leibniz) rfl unit)
      (Ideal.Quotient.lift _ γ (e.trans_le ((Ideal.span_singleton_le_iff_mem (RingHom.ker γ)).2 z)))
      (Ideal.Quotient.lift_surjective_of_surjective _ ((Ideal.span_singleton_le_iff_mem (RingHom.ker β)).2 (zero i)) onto)
      (Ideal.Quotient.mk_surjective.forall.2 w) (fun j => Ideal.Quotient.mk I (F j)) zero (fun j m => ?_) (Ideal.Quotient.mk_surjective.forall.2 fun a z => ?_)
    · obtain ⟨D, leibniz, unit, other⟩ := der j (by simp [m])
      obtain ⟨D', h⟩ : ∃ D' : A ⧸ I →+ A ⧸ I, ∀ a, D' (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (D a) := by
        refine ⟨(Ideal.Quotient.mk I).toAddMonoidHom.liftOfSurjective Ideal.Quotient.mk_surjective ⟨(Ideal.Quotient.mk I).toAddMonoidHom.comp D, fun a z => ?_⟩,
          AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _⟩
        obtain ⟨a, rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 z
        simp [leibniz, other i (ne_of_mem_of_not_mem m n).symm, I]
      exact ⟨D', Ideal.Quotient.mk_surjective.forall₂.2 fun a b => by rw [← map_mul, h, h, h, leibniz]; rfl,
        h _ ▸ unit.map (Ideal.Quotient.mk _), fun l n => by rw [h, other l n, map_zero]⟩
    · obtain ⟨t, m, h⟩ := span a z
      refine ⟨_, ⟨t, m, rfl⟩, ?_⟩
      simpa [Ideal.map_span, Set.image_image, Set.image_insert_eq, I] using Ideal.mem_map_of_mem (Ideal.Quotient.mk I) h

variable {k : Type} [CommRing k] (X : Variety k) {S : Blocks} [e : Embedded X S] [base : Base X]

theorem exists_kills_at (Q : Ideal X.A) [Q.IsPrime] (χ : Charts S) (h : ∀ i, den e χ i ∉ Q) : ∃ c ∉ Q, ∃ n, ∀ M, Kills c n M := by
  have := base.principal
  have := base.domain
  let P := Q.comap e.reduce.toRingHom
  let ι (i) : MvPolynomial (S.factor i).Var ℤ →ₐ[ℤ] S.Poly k := aeval fun j => .X ⟨i, j⟩
  have red (i f) : e.reduce.toRingHom (ι i f) = aeval (e.system i).val f := (map_aeval_int ..).symm
  have unit (i) : ι i (χ i).f ∈ P.primeCompl := fun m => h i (Set.mem_of_eq_of_mem (red ..).symm m)
  have same (i j f) : pderiv ⟨i, j⟩ (ι i f) = ι i (pderiv j f) := by
    induction f using MvPolynomial.induction_on <;> simp_all [ι, Pi.single_apply, apply_ite (aeval _)]
  have other (i l j f) (n : l ≠ i) : pderiv ⟨i, j⟩ (ι l f) = 0 := by induction f using MvPolynomial.induction_on <;> simp_all [ι]
  obtain ⟨c, n, u, h⟩ := bounded_cut P.primeCompl (ψ := algebraMap _ (Localization.AtPrime Q))
    (bounded_of_regular (n := 1 + Nat.card S.Var) (by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.cast_add]
      exact add_le_add (Ring.krullDimLE_iff.1 inferInstance) (by simp)) (algebraMap _ (Localization.AtPrime P)))
    (β := e.reduce.toRingHom) (Localization.localRingHom P Q _ rfl) e.surjective (fun a => (Localization.localRingHom_to_map _ _ _ _ a).symm)
    .univ (fun r : Σ i, Fin (S.factor i).c => ι r.1 ((χ _).eq r.2)) (fun r => (red ..).trans (e.aeval_system _ _ ((χ _).mem _))) (fun ⟨i, r⟩ _ => by
      obtain ⟨N, h⟩ := (χ i).exists_inverse
      let D : S.Poly k →+ S.Poly k := .mk' (fun a => ∑ q, pderiv ⟨i, (χ i).var (.inr q)⟩ a * ι i (N q r)) (by simp [add_mul, Finset.sum_add_distrib])
      have d (q) : D (ι i ((χ i).eq q)) = ι i (if q = r then (χ i).f else 0) := by simp only [← (h q r).2, D, AddMonoidHom.mk'_apply, same, map_sum, map_mul]
      refine ⟨D, by simp [D, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc], ?_, fun ⟨l, q⟩ n => ?_⟩
      · rw [d, ite_eq_left rfl]; exact IsLocalization.map_units _ ⟨_, unit i⟩
      obtain rfl | k := eq_or_ne l i
      · rw [d, ite_eq_right (by simpa using n), map_zero]
      · simp [D, other i l _ _ k]) fun a z => by
      refine ⟨_, prod_mem (t := .univ) fun i _ => unit i, ?_⟩
      refine (Submodule.mem_comap (f := LinearMap.mulLeft (S.Poly k) (∏ i, ι i (χ i).f))).1 (Ideal.span_le.2 ?_ (e.reduce_eq_zero.1 z))
      rintro _ ⟨_, ⟨i, rfl⟩, f, m, rfl⟩
      refine Ideal.mem_of_dvd (Ideal.span _) (mul_dvd_mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (ι i f)) ?_
      rw [← map_mul]
      exact Ideal.span_le (I := Ideal.comap (ι i) _) |>.2 (Set.range_subset_iff.2 fun r => Ideal.mem_comap.2 (Ideal.subset_span (Set.mem_image_of_mem (fun r : Σ i, Fin (S.factor i).c => ι r.1 ((χ _).eq r.2)) (Finset.mem_coe.2 (Finset.mem_univ ⟨i, r⟩)))))
        ((χ i).span f m)
  exact ⟨c, (IsLocalization.AtPrime.isUnit_to_map_iff _ Q c).1 u, _, h⟩

theorem exists_kills : ∃ n c, ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → ∀ j M, Kills ((e.axes u).val j ^ c) n M := by
  let K (n) : Ideal X.A := ⨅ (M : ModuleCat.{0} X.A) (N), Module.annihilator X.A (CategoryTheory.Abelian.Ext.{0} M N (n + 1))
  have mem (c n) : c ∈ K n ↔ ∀ M, Kills c n M := by simp [K, Module.mem_annihilator, Kills]
  have mono : Monotone K := monotone_nat_of_le_succ fun n c h => (mem ..).2 fun M =>
    (kills_ker (Finsupp.linearCombination_id_surjective X.A M)).2 ((mem ..).1 h _)
  have this (j) : ∀ᶠ n in Filter.atTop, mon e j 1 ^ n ∈ K n := by
    obtain ⟨c, h⟩ : mon e j 1 ∈ (⨆ n, K n).radical := (Ideal.radical_eq_sInf _).ge <| Ideal.mem_sInf.2 fun Q ⟨l, _⟩ => by_contra fun n => by
      choose χ h using fun i => exists_den (Q := Q) (j := j i) fun m => n (Q.prod_mem (Finset.mem_univ i) (by simpa))
      obtain ⟨c, m, n, h⟩ := exists_kills_at X Q χ h
      exact m (l (Ideal.mem_iSup_of_mem n ((mem ..).2 h)))
    obtain ⟨n, h⟩ := (Submodule.mem_iSup_of_directed K mono.directed_le).1 h
    exact Filter.eventually_atTop.2 ⟨n + c, fun m l => Ideal.pow_mem_of_pow_mem _ (mono (by omega) h) (by omega)⟩
  obtain ⟨n, h⟩ := (Filter.eventually_all.2 this).exists
  refine ⟨n, n, fun u p j => (mem ..).1 ?_⟩
  obtain ⟨u, rfl⟩ := exists_add_of_le (show 1 ≤ u from p)
  rw [axes_val, mon_add, mul_pow]
  exact Ideal.mul_mem_right _ _ (h _)

end GaussianVarieties.Jets
