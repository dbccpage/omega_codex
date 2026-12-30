import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs

noncomputable section

open MvPolynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Noether

variable {O : Type} [CommRing O]

theorem trdeg_le {d : ℕ} (L : Type) [Field L] [Algebra O L] [Algebra (MvPolynomial (Fin d) O) L]
    [IsScalarTower O (MvPolynomial (Fin d) O) L] [Algebra.QuasiFinite (MvPolynomial (Fin d) O) L] :
    Algebra.trdeg O L ≤ d := by
  let x : Fin d → L := fun i => algebraMap (MvPolynomial (Fin d) O) L (X i)
  let B := Algebra.adjoin O (Set.range x)
  let φ : MvPolynomial (Fin d) O →ₐ[O] B := aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let _ : Algebra (MvPolynomial (Fin d) O) B := φ.toRingHom.toAlgebra
  have hφ : B.val.comp φ = IsScalarTower.toAlgHom O (MvPolynomial (Fin d) O) L :=
    MvPolynomial.algHom_ext fun i => by simp [φ, x]
  have : IsScalarTower (MvPolynomial (Fin d) O) B L :=
    IsScalarTower.of_algebraMap_eq fun f => (DFunLike.congr_fun hφ f).symm
  have : Algebra.QuasiFinite B L := .of_restrictScalars (MvPolynomial (Fin d) O) _ _
  let _ : Algebra (FractionRing B) L := FractionRing.liftAlgebra B L
  have : IsScalarTower B (FractionRing B) L := FractionRing.isScalarTower_liftAlgebra B L
  have : Algebra.QuasiFinite (FractionRing B) L := .of_restrictScalars B _ _
  have : Module.Finite (FractionRing B) L := .of_quasiFinite
  have : Algebra.IsAlgebraic B L :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing B)).2 inferInstance
  refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk O (Set.range x)).trans ?_
  simpa using Cardinal.mk_range_le (f := x)

theorem le_of_etale [IsDomain O] {S : Type} [CommRing S] [Algebra O S] {s d : ℕ} {z : Fin s → S}
    (hz : AlgebraicIndependent O z) {x : Fin d → S} (hx : (aeval (R := O) x).toRingHom.Etale) : s ≤ d := by
  obtain ⟨Q, hQ, hc⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := (aeval (R := O) z).toRingHom) hz ⊥ (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  let _ : Algebra (MvPolynomial (Fin d) O) S := (aeval (R := O) x).toRingHom.toAlgebra
  have : IsScalarTower O (MvPolynomial (Fin d) O) S :=
    IsScalarTower.of_algebraMap_eq fun c => ((aeval (R := O) x).commutes c).symm
  have : Algebra.Etale (MvPolynomial (Fin d) O) S := hx
  have h1 := trdeg_le (O := O) (d := d) Q.ResidueField
  have h2 : AlgebraicIndependent O (algebraMap S Q.ResidueField ∘ z) := by
    rw [algebraicIndependent_iff]
    intro f hf
    rw [MvPolynomial.aeval_algebraMap_apply, Ideal.algebraMap_residueField_eq_zero] at hf
    have : f ∈ Q.comap (aeval (R := O) z).toRingHom := hf
    rwa [hc, Ideal.mem_bot] at this
  simpa using h2.cardinalMk_le_trdeg.trans h1

theorem algebraicIndependent_of_dvd [IsDomain O] [IsNoetherianRing O] {R : Type} [CommRing R] [Algebra O R]
    {s : ℕ} {y : Fin s → R} {π : O} (hπ : ¬ IsUnit π) (tf : ∀ x : R, algebraMap O R π * x = 0 → x = 0)
    (h : ∀ f : MvPolynomial (Fin s) O, aeval y f = 0 → C π ∣ f) : AlgebraicIndependent O y := by
  rw [algebraicIndependent_iff]
  intro f hf
  by_contra h0
  have hu : ¬ IsUnit (C π : MvPolynomial (Fin s) O) := fun hu => hπ (by simpa using hu.map constantCoeff)
  obtain ⟨n, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor' h0 hu
  refine ha (h a ?_)
  rw [map_mul, map_pow, aeval_C] at hf
  clear h0
  induction n with
  | zero => simpa using hf
  | succ n ih => exact ih (tf _ (by rw [← hf]; ring))

theorem finite_pad {R T : Type} [CommRing R] [CommRing T] [Algebra O R] (q : R →+* T) {s d : ℕ} (hs : s ≤ d)
    {y : Fin s → R} (hy : (q.comp (aeval (R := O) y).toRingHom).Finite) :
    ∃ y : Fin d → R, (q.comp (aeval (R := O) y).toRingHom).Finite := by
  refine ⟨Function.extend (Fin.castLE hs) y 0,
    RingHom.Finite.of_comp_finite (f := (rename (R := O) (Fin.castLE hs)).toRingHom) ?_⟩
  convert hy using 1
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  simp [(Fin.castLE_injective hs).extend_apply]

end Noether

theorem Framed.exists_finite {d : ℕ} {R : Type} [CommRing R] [Algebra ℤ_[p] R] (h : Framed p d R) (tf : ∀ x : R, (p : R) * x = 0 → x = 0) :
    ∃ y : Fin d → R, ((Ideal.Quotient.mk (Ideal.span {(p : R)})).comp (aeval (R := ℤ_[p]) y).toRingHom).Finite := by
  obtain ⟨ft, x, hx⟩ := h
  rcases subsingleton_or_nontrivial (R ⧸ Ideal.span {(p : R)}) with h0 | h0
  · exact ⟨0, RingHom.Finite.of_surjective _ fun t => ⟨0, Subsingleton.elim _ _⟩⟩
  let k := IsLocalRing.ResidueField ℤ_[p]
  let T := R ⧸ Ideal.span {(p : R)}
  have hk : ∀ c : ℤ_[p], algebraMap ℤ_[p] k c = 0 ↔ (p : ℤ_[p]) ∣ c := fun c => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
    exact IsLocalRing.residue_eq_zero_iff c
  let _ : Algebra k T := (Ideal.Quotient.lift (IsLocalRing.maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] T) fun c hc => by
    obtain ⟨c, rfl⟩ := (hk c).1 ((IsLocalRing.residue_eq_zero_iff c).2 hc)
    have : (p : T) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)})), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [map_mul, map_natCast, this, zero_mul]).toAlgebra
  have : IsScalarTower ℤ_[p] k T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k T := .of_restrictScalars_finiteType ℤ_[p] k T
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k T
  choose y hy using fun i => Ideal.Quotient.mk_surjective (g (X i))
  have e : (Ideal.Quotient.mk (Ideal.span {(p : R)})).comp (aeval (R := ℤ_[p]) y).toRingHom =
      g.toRingHom.comp (MvPolynomial.map (algebraMap ℤ_[p] k)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => by simpa using hy i
    change Ideal.Quotient.mk _ (aeval y (C c)) = g (MvPolynomial.map _ (C c))
    rw [map_C, aeval_C, algHom_C]
    rfl
  have hi : AlgebraicIndependent ℤ_[p] y := by
    refine Noether.algebraicIndependent_of_dvd (π := (p : ℤ_[p])) PadicInt.irreducible_p.not_isUnit
      (fun x hx => tf x (by simpa using hx)) fun f hf => ?_
    rw [C_dvd_iff_map_hom_eq_zero _ _ hk]
    refine hg ?_
    rw [map_zero]
    refine (DFunLike.congr_fun e f).symm.trans ?_
    change Ideal.Quotient.mk _ (aeval y f) = 0
    rw [hf, map_zero]
  have hinj : Function.Injective (algebraMap R (Localization.Away (p : R))) :=
    IsLocalization.injective _ (M := Submonoid.powers (p : R))
      (Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_left.2 tf))
  have hs : s ≤ d := Noether.le_of_etale
    (hi.map' (f := IsScalarTower.toAlgHom ℤ_[p] R (Localization.Away (p : R))) hinj) hx
  refine Noether.finite_pad _ hs (y := y) ?_
  rw [e]
  exact RingHom.Finite.comp hfin
    (RingHom.Finite.of_surjective _ (map_surjective _ IsLocalRing.residue_surjective))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
