import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.BaseChangeArcs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.LocalRings

noncomputable section
namespace RamanujanBound.Variety.Family
open MvPolynomial
variable {k : Type} [Field k] {P : Variety k} {ι K : Type} [Fintype ι] (F : P.Family ι) {x : P.Point} [Field K] [Algebra k K] {a : ι → K}

section
variable [DecidableEq ι]

private def affine : MvPolynomial (ι × Fin 2) k →ₐ[k] MvPolynomial ι k := aeval fun p => ![1, X p.1] p.2

private theorem aeval_affine {q : MvPolynomial (ι × Fin 2) k} {d : ι → ℤ} (h : q.IsWeightedHomogeneous (fun s => Pi.single s.1 1) d) {v : ι × Fin 2 → K}
    (n : ∀ i, v (i, 0) ≠ 0) : aeval v q = 0 ↔ aeval (fun i => v (i, 1) / v (i, 0)) (affine q) = 0 := by
  suffices aeval v q = (∏ i, v (i, 0) ^ d i) * aeval (fun i => v (i, 1) / v (i, 0)) (affine q) by
    rw [this, mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (n i))]
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add, a, b, mul_add]
  | monomial m c h =>
    have e (i) : d i = (m (i, 0) + m (i, 1) : ℕ) := by
      simp [← h, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type, Pi.single_apply, Finset.sum_add_distrib]
    simp only [affine, aeval_monomial, map_mul, AlgHom.commutes, Finsupp.prod_pow, map_prod, Fintype.prod_prod_type, Fin.prod_univ_two, e, zpow_natCast]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr! 2 with i
    simp [pow_add, mul_assoc, ← mul_pow, mul_div_cancel₀ _ (n i)]

theorem horizontal_lines (S : ι → P.System (Fin 2)) : (lines S).Horizontal x ↔
    ∀ q : (spaces k (Prod.fst : ι × Fin 2 → ι)).Form, MvPolynomial.aeval (fun p => (S p.1).val p.2) q.val ∈ x.ideal → q.val = 0 := by
  have mem (n : ∀ i, (S i).val 0 ∉ x.ideal) {q : MvPolynomial (ι × Fin 2) k} {d : ι → ℤ} (h : q.IsWeightedHomogeneous (fun s => Pi.single s.1 1) d) :
      aeval (fun p => (S p.1).val p.2) q ∈ x.ideal ↔ aeval ((lines S).coord x) (affine q) = 0 := by
    rw [← Ideal.algebraMap_residueField_eq_zero, ← aeval_algebraMap_apply]
    exact aeval_affine h (by simpa)
  refine ⟨fun h ⟨d, (q : MvPolynomial _ k), hq⟩ m => ?_, fun h => algebraicIndependent_iff.2 fun p hp => ?_⟩
  · have := (aeval_affine hq (v := algebraMap (MvPolynomial (ι × Fin 2) k) (FractionRing (MvPolynomial (ι × Fin 2) k)) ∘ X) (by simp)).2
      (by rw [algebraicIndependent_iff.1 h _ ((mem h.den_notMem hq).1 m), map_zero])
    rwa [aeval_algebraMap_apply, aeval_X_left_apply, IsFractionRing.to_map_eq_zero_iff] at this
  let G : (spaces k (Prod.fst : ι × Fin 2 → ι)).Family ι := lines fun i => ⟨Pi.single i 1, fun j => X (i, j), fun j => isWeightedHomogeneous_X k _ (i, j),
    (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))).trans <|
      (Ideal.span_mono (by rintro _ ⟨⟨_, j⟩, rfl, rfl⟩; exact ⟨j, rfl⟩)).trans Ideal.le_radical⟩
  let φ : (spaces k (Prod.fst : ι × Fin 2 → ι)).A →+* MvPolynomial ι k := affine.toRingHom
  have den (i) : φ (G.den i) = 1 := aeval_X ..
  have o : G.Over φ (.id _) := ⟨fun c => (affine.commutes c).symm, fun i => by rw [den, mul_one]; exact aeval_X ..⟩
  have e : φ (G.homog p).val = p := by simpa [denom_val, den] using o.homog p
  rw [← e, h _ ((mem (fun i m => ?_) (G.homog p).mem).2 ((congrArg _ e).trans hp)), map_zero]
  exact X_ne_zero (R := k) (i, (0 : Fin 2)) (h ⟨_, _, G.den_mem i⟩ ((congrArg (· ∈ x.ideal) (aeval_X _ (i, 0))).mpr m))

end

theorem range_pt_fibre (ha : AlgebraicIndependent k a) : Set.range (F.fibreMap a).pt = {x | F.Horizontal x} := by
  refine subset_antisymm (Set.range_subset_iff.2 fun y => F.horizontal_iff_homog.2 ⟨F.den_notMem_pt y, fun p h => by_contra fun n => ?_⟩) fun x h => ?_
  · exact Ideal.notMem_of_isUnit _ (((map_ne_zero_iff _ ha).2 n).isUnit.map _) ((F.homog_mem_pt y).1 h)
  obtain ⟨E, _, u, v, -, -, e⟩ := exists_amalgam (aeval (R := k) (F.coord x)).toRingHom (aeval a).toRingHom
    fun p => (map_eq_zero_iff _ h).trans (map_eq_zero_iff _ ha).symm
  have o := (F.over_coord (Horizontal.den_notMem h)).comp u
  rw [show u.comp (aeval (F.coord x)).toRingHom = v.comp (aeval a).toRingHom from RingHom.ext e] at o
  obtain ⟨y, -, e, -⟩ := o.exists_point (x := x) (by simp)
  exact ⟨y, e⟩

private theorem flat_of_field {R : Type} [CommRing R] [IsDomain R] {f : R →+* K} (h : Function.Injective f) : f.Flat := by
  convert (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat (FractionRing R) (nonZeroDivisors R))).comp
    (.of_isField (Field.toIsField _) (IsFractionRing.lift h))
  ext; simp

theorem flatOn_fibre (ha : AlgebraicIndependent k a) {S : Set (F.fibre a).Point} : (F.fibreMap a).FlatOn S := by
  rw [← F.fibreMap_comp_change (aeval a) (aeval_X a)]
  refine .comp (S := .univ) (Map.flatOn_of_stalks fun y _ => ?_) (Map.flatOn_of_ring (F.flat_change _ _ (flat_of_field ha))) (Set.mapsTo_univ ..)
  convert (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ ((F.fibreMap X).pt y).ideal.primeCompl)).comp
    (.of_bijective (F.bijective_localMap y (algebraicIndependent_X ..) fun z => ⟨z, 1, by simp⟩)) using 1
  exact RingHom.ext fun s => (F.localMap_algebraMap y s).symm

variable (k) in
structure _root_.RamanujanBound.Variety.IsGeneric (a : ι → K) : Prop where
  independent : AlgebraicIndependent k a
  fraction (z : K) : ∃ p q : MvPolynomial ι k, z = p.aeval a / q.aeval a

variable (k ι) in
abbrev _root_.RamanujanBound.Variety.genericCoord (i : ι) : FractionRing (MvPolynomial ι k) := algebraMap (MvPolynomial ι k) _ (.X i)

omit [Fintype ι] in
theorem _root_.RamanujanBound.Variety.isGeneric : IsGeneric k (genericCoord k ι) := by
  have e (p : MvPolynomial ι k) : p.aeval (genericCoord k ι) = algebraMap _ _ p := (aeval_algebraMap_apply _ X p).trans (by rw [aeval_X_left_apply])
  refine ⟨algebraicIndependent_iff.2 (by simp [e]), fun z => ?_⟩
  obtain ⟨p, q, -, h⟩ := IsFractionRing.div_surjective (MvPolynomial ι k) z
  exact ⟨p, q, by rw [e, e, h]⟩

variable (ha : IsGeneric k a)
include ha

omit [Fintype ι] in
theorem _root_.RamanujanBound.Variety.IsGeneric.exists_mul (z : K) : ∃ p q : MvPolynomial ι k, IsUnit (q.aeval a) ∧ z * q.aeval a = p.aeval a := by
  obtain ⟨p, q, rfl⟩ := ha.fraction z
  by_cases h : q.aeval a = 0
  exacts [⟨0, 1, by simp [h]⟩, ⟨p, q, by simp [h]⟩]

theorem _root_.RamanujanBound.Variety.IsGeneric.trdeg : Algebra.trdeg k K = Fintype.card ι := by
  have : IsTranscendenceBasis k a := ha.1.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => by
    obtain ⟨p, q, u, e⟩ := ha.exists_mul z
    refine .of_smul (y := ha.1.aevalEquiv q) (mem_nonZeroDivisors_of_ne_zero fun e => u.ne_zero (congrArg Subtype.val e)) ?_
    convert isAlgebraic_algebraMap (A := K) (ha.1.aevalEquiv p)
    exact (mul_comm ..).trans e⟩
  simpa using this.cardinalMk_eq_trdeg.symm

theorem exists_fraction (m : (F.fibre a).A) : ∃ (u : P.Form) (s : P.A), (∀ y : (F.fibre a).Point, (F.fibreMap a).ring u.val ∉ y.ideal) ∧
    (F.fibreMap a).ring s = (F.fibreMap a).ring u.val * m := by
  induction m using F.fibre_induction with
  | mul z s =>
    obtain ⟨p, q, u, e⟩ := ha.exists_mul z
    obtain ⟨i, hp⟩ := (F.over_fibre a).homog p
    obtain ⟨j, hq⟩ := (F.over_fibre a).homog q
    refine ⟨F.homog q * F.denom ^ i, (F.homog p).val * F.denom.val ^ j * s, fun y => (F.mem_pt_fibre y).not.1 ?_, ?_⟩
    · exact (Ideal.primeCompl _).mul_mem ((F.homog_mem_pt y).not.2 (Ideal.notMem_of_isUnit _ (u.map _)))
        ((Ideal.primeCompl _).pow_mem (F.denom_notMem.2 (F.den_notMem_pt y)) i)
    · simp only [Form.val_mul, Form.val_pow, map_mul, map_pow, hp, hq, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← e]
      ring
  | add m n hm hn =>
    obtain ⟨u, s, hu, e⟩ := hm
    obtain ⟨v, t, hv, e'⟩ := hn
    refine ⟨u * v, s * v.val + t * u.val, fun y => by rw [Form.val_mul, map_mul]; exact y.isPrime.mul_notMem (hu y) (hv y), ?_⟩
    simp only [Form.val_mul, map_add, map_mul, e, e']
    ring

theorem pt_fibre_le {y z : (F.fibre a).Point} : (F.fibreMap a).pt y ≤ (F.fibreMap a).pt z ↔ y ≤ z := by
  refine ⟨fun h m hm => ?_, Map.pt_mono _⟩
  obtain ⟨u, s, n, e⟩ := F.exists_fraction ha m
  exact (z.isPrime.mem_or_mem (e ▸ (F.mem_pt_fibre z).1 (h ((F.mem_pt_fibre y).2 (e ▸ y.ideal.mul_mem_left _ hm))))).resolve_left (n z)

theorem isLocalization_fibre (y : (F.fibre a).Point) :
    letI := ((algebraMap _ y.Ring).comp (F.fibreMap a).ring).toAlgebra
    IsLocalization.AtPrime y.Ring ((F.fibreMap a).pt y).ideal :=
  letI := ((algebraMap _ y.Ring).comp (F.fibreMap a).ring).toAlgebra
  IsLocalization.isLocalization_of_algEquiv _ (.ofBijective ⟨F.localMap y, F.localMap_algebraMap y⟩ (F.bijective_localMap y ha.1 ha.exists_mul))

theorem nonempty_ringEquiv (y : (F.fibre a).Point) : Nonempty (((F.fibreMap a).pt y).Ring ≃+* y.Ring) :=
  ⟨.ofBijective _ (F.bijective_localMap y ha.1 ha.exists_mul)⟩

theorem integral_fibre [P.Integral] (h : F.Horizontal P.generic) : (F.fibre a).Integral := by
  obtain ⟨y, hy⟩ := (F.range_pt_fibre ha.1).superset h
  refine ⟨y, fun m hm => mem_torsion_iff_forms.2 fun z => ?_⟩
  obtain ⟨u, s, n, e⟩ := F.exists_fraction ha m
  have : s ∈ P.torsion P.A := by rw [← generic_ideal, ← hy, mem_pt_fibre, e]; exact y.ideal.mul_mem_left _ hm
  obtain ⟨t, ht, e'⟩ := mem_torsion_iff_forms.1 this ((F.fibreMap a).pt z)
  refine ⟨(F.fibreMap a).form t * (F.fibreMap a).form u, z.isPrime.mul_notMem ((F.mem_pt_fibre z).not.1 ht) (n z), ?_⟩
  rw [smul_eq_mul] at e' ⊢
  rw [Form.val_mul, Map.form_val, Map.form_val, mul_assoc, ← e, ← map_mul, e', map_zero]

private theorem trdeg_local {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra k A] [Algebra K B] (e : A ≃+* B)
    (h : ∀ c, e (algebraMap k A c) = algebraMap K B (algebraMap k K c)) :
    Algebra.trdeg k (IsLocalRing.ResidueField A) = Fintype.card ι + Algebra.trdeg K (IsLocalRing.ResidueField B) := by
  let := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K B := .of_algebraMap_eq fun _ => rfl
  rw [← ha.trdeg, trdeg_add_eq]
  exact (AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv e) fun c => congrArg (IsLocalRing.residue B) (h c)).trdeg_eq

theorem dim_pt_fibre [P.Projective] (y : (F.fibre a).Point) : ((F.fibreMap a).pt y).dim = y.dim + Fintype.card ι := by
  have := trdeg_local ha (.ofBijective _ (F.bijective_localMap y ha.1 ha.exists_mul))
    fun c => (F.localMap_algebraMap y _).trans (congrArg _ (Map.Linear.commutes c))
  have := (Point.trdeg_residueField _).symm.trans (this.trans (congrArg _ y.trdeg_residueField))
  have e : Module.finrank ℤ (F.fibre a).G = Module.finrank ℤ P.G := rfl
  rw [← Nat.cast_add, Nat.cast_inj, e] at this
  omega

end RamanujanBound.Variety.Family
