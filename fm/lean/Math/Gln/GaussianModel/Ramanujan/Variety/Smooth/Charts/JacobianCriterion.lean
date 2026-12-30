import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.FormalSmoothness

noncomputable section
namespace RamanujanBound.Smoothness
open Algebra TensorProduct IsLocalRing
variable (k : Type) {A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {ι : Type} [Fintype ι]

def Critical (p : Ideal A) [p.IsPrime] (a : A) : Prop := ∀ D : Derivation k A p.ResidueField, D a = 0

def Independent (p : Ideal A) [p.IsPrime] (t : ι → A) : Prop :=
  ∀ c : ι → A, (∀ D : Derivation k A p.ResidueField, ∑ i, c i • D (t i) = 0) → ∀ i, c i ∈ p

variable {k} {p : Ideal A} [p.IsPrime] {q : Ideal B} [q.IsPrime] {t : ι → A}

theorem exists_derivation (B : Type) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [FormallyEtale A B] {M : Type} [AddCommGroup M]
    [Module k M] [Module A M] [Module B M] [IsScalarTower k A M] [IsScalarTower k B M] [IsScalarTower A B M] (D : Derivation k A M) :
    ∃ E : Derivation k B M, ∀ a, E (algebraMap A B a) = D a :=
  ⟨((KaehlerDifferential.isBaseChange_of_formallyEtale k A B).lift D.liftKaehlerDifferential).compDer (KaehlerDifferential.D k B), fun a => by
    simpa using (KaehlerDifferential.isBaseChange_of_formallyEtale k A B).lift_eq D.liftKaehlerDifferential (KaehlerDifferential.D k A a)⟩

theorem sum_eq_zero {K : Type} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] (e : ∀ a, algebraMap A K a = 0 ↔ a ∈ p) {c : ι → A}
    (h : ∀ D : Derivation k A p.ResidueField, ∑ i, c i • D (t i) = 0) (D : Derivation k A K) : ∑ i, c i • D (t i) = 0 := by
  let f := Ideal.ResidueField.liftₐ p (Algebra.ofId A K) (fun a => (e a).2) fun a n => Ne.isUnit (mt (e a).1 n)
  let := f.toAlgebra
  have := IsScalarTower.of_algHom f
  exact (Module.forall_dual_apply_eq_zero_iff p.ResidueField _).1 fun l => by simpa using h ((l.restrictScalars A).compDer D)

theorem Critical.eq_zero {a : A} (h : Critical k p a) {K : Type} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    (e : ∀ a, algebraMap A K a = 0 ↔ a ∈ p) (D : Derivation k A K) : D a = 0 := by
  simpa using sum_eq_zero (t := fun _ : Unit => a) (c := 1) e (fun D => by simpa using h D) D

theorem Critical.map {a : A} (h : Critical k p a) (f : A →ₐ[k] B) (e : ∀ a, f a ∈ q ↔ a ∈ p) : Critical k q (f a) := fun D => by
  let := f.toAlgebra
  have := IsScalarTower.of_algHom f
  exact h.eq_zero (K := q.ResidueField) (fun a => Ideal.algebraMap_residueField_eq_zero.trans (e a)) (D.compAlgebraMap A)

theorem Independent.of_field {K : Type} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] (e : ∀ a, algebraMap A K a = 0 ↔ a ∈ p)
    (h : ∀ c : ι → K, (∀ D : Derivation k A K, ∑ i, c i * D (t i) = 0) → c = 0) : Independent k p t := fun c hc i =>
  (e _).1 (congrFun (h (algebraMap A K <| c ·) fun D => by simpa [Algebra.smul_def] using sum_eq_zero e hc D) i)

theorem Independent.of_det [DecidableEq ι] (D : ι → Derivation k A A) (h : (Matrix.of fun i j => D i (t j)).det ∉ p) : Independent k p t :=
  .of_field (K := p.ResidueField) (fun _ => Ideal.algebraMap_residueField_eq_zero) fun c hc =>
    Matrix.eq_zero_of_mulVec_eq_zero (M := (algebraMap A _).mapMatrix (.of fun i j => D i (t j)))
      (by rwa [← RingHom.map_det, Ne, Ideal.algebraMap_residueField_eq_zero]) <| funext fun i => by
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hc ((Algebra.linearMap A _).compDer (D i))

theorem Independent.of_map (f : A →ₐ[k] B) (e : ∀ a, f a ∈ q ↔ a ∈ p) (h : Independent k q fun i => f (t i)) : Independent k p t := fun c hc i => by
  let := f.toAlgebra
  have := IsScalarTower.of_algHom f
  refine (e _).1 (h (f <| c ·) (fun D => ?_) i)
  rw [← sum_eq_zero (K := q.ResidueField) (fun a : A => Ideal.algebraMap_residueField_eq_zero.trans (e a)) hc (D.compAlgebraMap A)]
  exact Finset.sum_congr rfl fun i _ => algebraMap_smul B (c i) _

theorem smul_eq_zero_of_mem {a : A} (h : a ∈ p) (z : p.ResidueField) : a • z = 0 := by
  rw [Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.2 h, zero_mul]

theorem local_criterion [IsLocalRing A] [IsLocalRing B] [FormallySmooth k A] [EssFiniteType k A] (f : A →ₐ[k] B) (s : Function.Surjective f)
    (fg : (RingHom.ker f).FG) : FormallySmooth k B ↔ ∀ a, f a = 0 → (∀ D : Derivation k A (ResidueField A), D a = 0) → a ∈ maximalIdeal A * RingHom.ker f := by
  let := f.toAlgebra
  have := IsScalarTower.of_algHom f
  let r : B →+* ResidueField A := f.toRingHom.liftOfSurjective s ⟨residue A, by rw [ker_residue]; exact le_maximalIdeal (RingHom.ker_ne_top _)⟩
  have hr (a : A) : r (f a) = residue A a := f.toRingHom.liftOfRightInverse_comp_apply ..
  let := r.toAlgebra
  have : IsScalarTower A B (ResidueField A) := .of_algebraMap_eq fun a => (hr a).symm
  have : Module.Free A Ω[A⁄k] := Module.free_of_flat_of_isLocalRing
  rw [FormallySmooth.iff_injective_cotangentComplexBaseChange A (ResidueField A) s fg (s.forall.2 fun a h =>
    (hr a).trans ((residue_eq_zero_iff a).2 fun u => h (u.map f))), injective_iff_map_eq_zero,
    (TensorProduct.mk_surjective A (RingHom.ker (algebraMap A B)) (ResidueField A) residue_surjective).forall, Subtype.forall]
  refine forall₂_congr fun a ha => imp_congr ?_ ?_
  · simp only [TensorProduct.mk_apply, KaehlerDifferential.cotangentComplexBaseChange_tmul, KaehlerDifferential.kerToTensor_apply, one_smul]
    refine ⟨fun h D => by simpa using congr(D.liftKaehlerDifferential.liftBaseChange (ResidueField A) $h), fun h => ?_⟩
    exact (Module.forall_dual_apply_eq_zero_iff (ResidueField A) _).1 fun l =>
      h ((l.restrictScalars A ∘ₗ TensorProduct.mk A _ _ 1).compDer (KaehlerDifferential.D k A))
  · exact (SetLike.ext_iff.1 (LinearMap.ker_tensorProductMk (RingHom.ker (algebraMap A B)) (I := maximalIdeal A)) ⟨a, ha⟩).trans (Submodule.mem_smul_top_iff ..)

theorem criterion [EssFiniteType k A] (f : A →ₐ[k] B) (s : Function.Surjective f) (fg : (RingHom.ker f).FG) (e : q.comap f = p) (h : IsSmoothAt k p) :
    IsSmoothAt k q ↔ ∀ a, f a = 0 → Critical k p a → ∃ b ∉ p, b * a ∈ p * RingHom.ker f := by
  subst e
  let P := Localization.AtPrime (q.comap f)
  have ker : RingHom.ker (atPrime f q) = (RingHom.ker f).map (algebraMap A P) := by
    refine (IsLocalization.orderEmbedding (q.comap f).primeCompl P).injective (Ideal.ext fun a => ?_)
    change atPrime f q (algebraMap A P a) = 0 ↔ algebraMap A P a ∈ Ideal.map _ _
    rw [atPrime_algebraMap, IsLocalization.map_eq_zero_iff q.primeCompl, IsLocalization.algebraMap_mem_map_algebraMap_iff (q.comap f).primeCompl,
      Subtype.exists, s.exists]
    simp
  have mem (a : A) : algebraMap A P a ∈ maximalIdeal P * RingHom.ker (atPrime f q) ↔ ∃ b ∉ q.comap f, b * a ∈ q.comap f * RingHom.ker f := by
    rw [ker, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_mul, IsLocalization.algebraMap_mem_map_algebraMap_iff (q.comap f).primeCompl]; rfl
  rw [IsSmoothAt, local_criterion (atPrime f q) (atPrime_surjective f q (s.forall.2 fun a => ⟨1, a, by simpa using q.one_notMem, 1, q.one_notMem, by simp⟩))
    (ker ▸ fg.map _)]
  refine ⟨fun H a ha c => (mem a).1 (H (algebraMap A P a) (by rw [atPrime_algebraMap, ha, map_zero]) fun D => c (D.compAlgebraMap A)), fun H z hz c => ?_⟩
  obtain ⟨⟨a, b⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff (q.comap f).primeCompl P).1 (ker.le hz)
  rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units P b), e, mem]
  refine H a a.2 fun D => ?_
  obtain ⟨E, hE⟩ := exists_derivation P D
  have : algebraMap P (q.comap f).ResidueField z = 0 := (residue_eq_zero_iff z).2 (le_maximalIdeal (RingHom.ker_ne_top (atPrime f q)) hz)
  rw [← hE, ← e, E.leibniz, c E, smul_zero, add_zero, Algebra.smul_def, this, zero_mul]

theorem Independent.isSmoothAt [EssFiniteType k A] (i : Independent k p t) (f : A →ₐ[k] B) (s : Function.Surjective f) (fg : (RingHom.ker f).FG)
    (e : q.comap f = p) (h : IsSmoothAt k p) (zero : ∀ i, f (t i) = 0) (span : ∀ a, f a = 0 → ∃ b ∉ p, b * a ∈ Ideal.span (.range t)) : IsSmoothAt k q := by
  refine (criterion f s fg e h).2 fun a ha cr => ?_
  have l {a : A} (h : f a = 0) : a ∈ p := by simp [← e, h]
  obtain ⟨b, hb, m⟩ := span a ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  refine ⟨b, hb, hc ▸ sum_mem fun j _ => Ideal.mul_mem_mul (i c (fun D => ?_) j) (zero j)⟩
  simpa [cr D, smul_eq_zero_of_mem (l ha), fun j => smul_eq_zero_of_mem (l (zero j))] using congr(D $hc)

variable {G : Type} [AddCommGroup G]

theorem mem_map_laurent {I : Ideal A} {z : AddMonoidAlgebra A G} : z ∈ I.map (algebraMap A _) ↔ ∀ g, z.coeff g ∈ I := by
  refine ⟨fun h g => ?_, fun h => z.sum_coeff_single ▸ sum_mem fun g _ => ?_⟩
  · have : AddMonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I) z = 0 :=
      (Ideal.map_le_iff_le_comap (K := RingHom.ker (AddMonoidAlgebra.mapRingHom G (Ideal.Quotient.mk I)))).2
        (fun a m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m]) h
    simpa [Ideal.Quotient.eq_zero_iff_mem] using congr(($this).coeff g)
  · simpa using Ideal.mul_mem_right (.single g 1) _ (Ideal.mem_map_of_mem (algebraMap A (AddMonoidAlgebra A G)) (h g))

theorem algebraMap_mem_laurent {I : Ideal A} {a : A} : algebraMap A (AddMonoidAlgebra A G) a ∈ I.map (algebraMap A _) ↔ a ∈ I :=
  ⟨fun h => by simpa using mem_map_laurent.1 h 0, Ideal.mem_map_of_mem _⟩

instance isPrime_laurent [Module.Free ℤ G] : (p.map (algebraMap A (AddMonoidAlgebra A G))).IsPrime := by
  have : UniqueSums G := (Module.Free.chooseBasis ℤ G).repr.toAddEquiv.uniqueSums_iff.2 inferInstance
  convert RingHom.ker_isPrime (AddMonoidAlgebra.mapRingHom G (Ideal.Quotient.mk p))
  ext z
  simp [mem_map_laurent, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem laurent_iff [Module.Free ℤ G] [AddGroup.FG G] [FinitePresentation k A] (q : Ideal (AddMonoidAlgebra A G)) [q.IsPrime] :
    IsSmoothAt k (q.comap (algebraMap A _)) ↔ IsSmoothAt k q := by
  refine ⟨fun h => comp h inferInstance, fun h => ?_⟩
  replace h := of_le h (Ideal.map_comap_le (f := algebraMap A _))
  have : (q.comap (algebraMap A _)).IsPrime := inferInstance
  suffices ∀ (p : Ideal A) [p.IsPrime], IsSmoothAt k (p.map (algebraMap A (AddMonoidAlgebra A G))) → IsSmoothAt k p from this _ h
  intro p _ h
  obtain ⟨n, f, s, fg⟩ := FinitePresentation.out (R := k) (A := A)
  have e (I : Ideal A) : (I.map (algebraMap A _)).comap (AddMonoidAlgebra.mapAlgHom G f) = (I.comap f).map (algebraMap _ _) := by
    ext; simp [mem_map_laurent]
  have ker : RingHom.ker (AddMonoidAlgebra.mapAlgHom G f) = (RingHom.ker f).map (algebraMap _ _) := by
    simpa only [Ideal.map_bot, RingHom.ker_eq_comap_bot] using e ⊥
  have : AddMonoid.FG G := AddGroup.fg_iff_addMonoid_fg.1 ‹_›
  have := FiniteType.trans (R := k) (S := MvPolynomial (Fin n) k) (A := AddMonoidAlgebra (MvPolynomial (Fin n) k) G) inferInstance inferInstance
  have := FormallySmooth.comp k (MvPolynomial (Fin n) k) (AddMonoidAlgebra (MvPolynomial (Fin n) k) G)
  refine (criterion f s fg rfl inferInstance).2 fun a ha c => ?_
  obtain ⟨b, hb, m⟩ := (criterion (AddMonoidAlgebra.mapAlgHom G f) (AddMonoidAlgebra.map_surjective _ s) (ker ▸ Ideal.FG.map fg _) (e p) inferInstance).1 h
    (algebraMap _ _ a) (by simp [ha]) (c.map (IsScalarTower.toAlgHom ..) fun _ => algebraMap_mem_laurent)
  rw [ker, ← Ideal.map_mul, mem_map_laurent] at m
  obtain ⟨g, hg⟩ := not_forall.1 (mt mem_map_laurent.2 hb)
  exact ⟨_, hg, by simpa using m g⟩

end RamanujanBound.Smoothness
