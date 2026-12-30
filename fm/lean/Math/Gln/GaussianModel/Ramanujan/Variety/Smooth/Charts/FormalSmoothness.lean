import Mathlib

noncomputable section
namespace RamanujanBound.Smoothness
open Algebra TensorProduct
variable (k : Type) {A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

def Lifts (M : Set A) : Prop := ∀ (C : Type) [CommRing C] [Algebra k C] (I : Ideal C), I ^ 2 = ⊥ → ∀ f : A →ₐ[k] C ⧸ I,
  (∀ a ∈ M, IsUnit (f a)) → ∃ g : A →ₐ[k] C, ∀ a, Ideal.Quotient.mk I (g a) = f a

variable {k}

theorem isUnit_of_mk {I : Ideal A} (h : I ^ 2 = ⊥) {a : A} (u : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a :=
  (IsNilpotent.isUnit_quotient_mk_iff ⟨2, h⟩).1 u

theorem Lifts.mono {M N : Set A} (h : Lifts k M) (l : M ⊆ N) : Lifts k N := fun C _ _ I hI f u => h C I hI f fun a m => u a (l m)

theorem formallySmooth_iff_lifts (M : Submonoid A) (S : Type) [CommRing S] [Algebra A S] [Algebra k S] [IsScalarTower k A S] [IsLocalization M S] :
    FormallySmooth k S ↔ Lifts k (M : Set A) := by
  refine ⟨fun _ C _ _ I hI f u => ?_, fun h => .of_comp_surjective fun C _ _ I hI f => ?_⟩
  · obtain ⟨g, e⟩ := FormallySmooth.comp_surjective k S I hI (IsLocalization.liftAlgHom (M := M) (f := f) fun a => u a a.2)
    exact ⟨g.comp (IsScalarTower.toAlgHom ..), fun a => by simpa using congr($e (algebraMap A S a))⟩
  · have u (a) (m : a ∈ M) := (IsLocalization.map_units S ⟨a, m⟩).map f
    obtain ⟨g, e⟩ := h C I hI (f.comp (IsScalarTower.toAlgHom ..)) u
    refine ⟨IsLocalization.liftAlgHom (M := M) (f := g) fun a => isUnit_of_mk hI (e a ▸ u a a.2), ?_⟩
    exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext M (RingHom.ext fun a => by simpa using e a))

theorem iff_lifts (p : Ideal A) [p.IsPrime] : IsSmoothAt k p ↔ Lifts k (p.primeCompl : Set A) := formallySmooth_iff_lifts ..

theorem of_le {p q : Ideal A} [p.IsPrime] [q.IsPrime] (h : IsSmoothAt k q) (l : p ≤ q) : IsSmoothAt k p :=
  (iff_lifts p).2 (((iff_lifts q).1 h).mono fun _ n m => n (l m))

theorem congr {p q : Ideal A} [p.IsPrime] [q.IsPrime] (e : p = q) : IsSmoothAt k p ↔ IsSmoothAt k q := by subst e; rfl

theorem of_away {p : Ideal A} [p.IsPrime] {a : A} (n : a ∉ p) (h : FormallySmooth k (Localization.Away a)) : IsSmoothAt k p :=
  (iff_lifts p).2 (((formallySmooth_iff_lifts (.powers a) _).1 h).mono ((Submonoid.powers_le (P := p.primeCompl)).2 n))

theorem of_retract [FormallySmooth k B] (i : A →ₐ[k] B) (r : B →ₐ[k] A) (h : ∀ a, r (i a) = a) : FormallySmooth k A :=
  .of_comp_surjective fun _ _ _ I hI f =>
    have ⟨g, e⟩ := FormallySmooth.comp_surjective k B I hI (f.comp r)
    ⟨g.comp i, AlgHom.ext fun a => by simpa [h] using congr($e (i a))⟩

theorem comp [Algebra A B] [IsScalarTower k A B] {q : Ideal B} [q.IsPrime] (h : IsSmoothAt k (q.comap (algebraMap A B))) (h' : IsSmoothAt A q) :
    IsSmoothAt k q := (iff_lifts q).2 fun C _ _ I hI f u => by
  obtain ⟨g, e⟩ := (iff_lifts _).1 h C I hI (f.comp (IsScalarTower.toAlgHom ..)) fun _ m => u _ m
  let := g.toAlgebra
  have : IsScalarTower k A C := .of_algHom g
  obtain ⟨g', e'⟩ := (iff_lifts q).1 h' C I hI ⟨f, fun a => (e a).symm⟩ u
  exact ⟨g'.restrictScalars k, e'⟩

theorem baseChange {q : Ideal (B ⊗[k] A)} [q.IsPrime] (h : IsSmoothAt k (q.comap Algebra.TensorProduct.includeRight.toRingHom)) :
    IsSmoothAt B q := (iff_lifts q).2 fun C _ _ I hI f u => by
  let := ((algebraMap B C).comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k B C := .of_algebraMap_eq' rfl
  obtain ⟨g, e⟩ := (iff_lifts _).1 h C I hI ((f.restrictScalars k).comp Algebra.TensorProduct.includeRight) fun _ m => u _ m
  refine ⟨Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B C) g, ?_⟩
  exact DFunLike.congr_fun (show (Ideal.Quotient.mkₐ B I).comp (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B C) g) = f by ext a; simpa using e a)

theorem tensor {q : Ideal (B ⊗[k] A)} [q.IsPrime] (h : IsSmoothAt k (q.comap Algebra.TensorProduct.includeLeftRingHom))
    (h' : IsSmoothAt k (q.comap Algebra.TensorProduct.includeRight.toRingHom)) : IsSmoothAt k q := comp (A := B) h (baseChange h')

def atPrime (f : A →ₐ[k] B) (q : Ideal B) [q.IsPrime] : Localization.AtPrime (q.comap f) →ₐ[k] Localization.AtPrime q :=
  IsLocalization.liftAlgHom (M := (q.comap f).primeCompl) (f := (IsScalarTower.toAlgHom k B _).comp f) fun a =>
    IsLocalization.map_units (M := q.primeCompl) _ ⟨f a, a.2⟩

@[simp] theorem atPrime_algebraMap (f : A →ₐ[k] B) (q : Ideal B) [q.IsPrime] (a : A) : atPrime f q (algebraMap A _ a) = algebraMap B _ (f a) :=
  IsLocalization.lift_eq (M := (q.comap f).primeCompl) _ a

theorem atPrime_surjective (f : A →ₐ[k] B) (q : Ideal B) [q.IsPrime] (h : ∀ b, ∃ u a, f u ∉ q ∧ ∃ c ∉ q, c * (f u * b) = c * f a) :
    Function.Surjective (atPrime f q) := by
  have m (b : B) : ∃ z, atPrime f q z = algebraMap B _ b := by
    obtain ⟨u, a, hu, c, hc, e⟩ := h b
    refine ⟨IsLocalization.mk' (M := (q.comap f).primeCompl) _ a ⟨u, hu⟩, (IsLocalization.map_units (M := q.primeCompl) _ ⟨f u, hu⟩).mul_left_cancel ?_⟩
    rw [← map_mul, (IsLocalization.eq_iff_exists q.primeCompl _).2 ⟨⟨c, hc⟩, e⟩, ← atPrime_algebraMap, ← atPrime_algebraMap, ← map_mul]
    exact congrArg _ (IsLocalization.mk'_spec' (M := (q.comap f).primeCompl) _ a ⟨u, hu⟩)
  intro z
  obtain ⟨⟨b, c⟩, e⟩ := IsLocalization.surj q.primeCompl z
  obtain ⟨v, hv⟩ := m b
  obtain ⟨w, hw⟩ := m c
  obtain ⟨⟨a, d⟩, e'⟩ := IsLocalization.surj (q.comap f).primeCompl w
  have u := ((hw ▸ IsLocalization.map_units _ c : IsUnit (atPrime f q w)).mul ((IsLocalization.map_units _ d).map (atPrime f q)))
  rw [← map_mul, e', atPrime_algebraMap, IsLocalization.AtPrime.isUnit_to_map_iff _ q] at u
  obtain ⟨w', i⟩ := (isUnit_of_mul_isUnit_left (e' ▸ IsLocalization.map_units (M := (q.comap f).primeCompl) _ ⟨a, u⟩)).exists_right_inv
  exact ⟨v * w', by rw [map_mul, hv, ← e, ← hw, mul_assoc, ← map_mul, i, map_one, mul_one]⟩

theorem iff_of_local (f : A →ₐ[k] B) (q : Ideal B) [q.IsPrime] (inj : ∀ a, ∀ c ∉ q, c * f a = 0 → ∃ u, f u ∉ q ∧ u * a = 0)
    (surj : ∀ b, ∃ u a, f u ∉ q ∧ ∃ c ∉ q, c * (f u * b) = c * f a) : IsSmoothAt k (q.comap f) ↔ IsSmoothAt k q := by
  refine FormallySmooth.iff_of_equiv (.ofBijective (atPrime f q) ⟨(injective_iff_map_eq_zero _).2 fun z h => ?_, atPrime_surjective f q surj⟩)
  obtain ⟨⟨a, d⟩, e⟩ := IsLocalization.surj (q.comap f).primeCompl z
  obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q) (f a)).1 (by simpa [h] using congr(atPrime f q $e.symm))
  obtain ⟨u, n, o⟩ := inj a c c.2 hc
  exact (IsLocalization.map_units _ d).mul_left_eq_zero.1 (e.trans ((IsLocalization.map_eq_zero_iff (q.comap f).primeCompl ..).2 ⟨⟨u, n⟩, o⟩))

theorem iff_of_equiv (e : A ≃ₐ[k] B) (q : Ideal B) [q.IsPrime] : IsSmoothAt k (q.comap e) ↔ IsSmoothAt k q :=
  iff_of_local e.toAlgHom q (fun a c n h => ⟨e.symm c, by simpa, e.injective (by simpa)⟩) fun b => ⟨1, e.symm b, by simpa using q.one_notMem, 1, q.one_notMem, by simp⟩

theorem iff_of_isLocalization [Algebra A B] [IsScalarTower k A B] (M : Submonoid A) [IsLocalization M B] (q : Ideal B) [q.IsPrime] :
    IsSmoothAt k (q.comap (algebraMap A B)) ↔ IsSmoothAt k q :=
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime q) q
  (iff_lifts _).trans (formallySmooth_iff_lifts _ (Localization.AtPrime q)).symm

instance laurent (G : Type) [AddCommGroup G] [Module.Free ℤ G] : FormallySmooth k (AddMonoidAlgebra k G) := .of_comp_surjective fun C _ _ I hI f => by
  let χ := ((AddMonoidAlgebra.lift k _ G).symm f).toHomUnits
  obtain ⟨ψ, e⟩ := Module.projective_lifting_property (Units.map (Ideal.Quotient.mk I).toMonoidHom).toAdditive.toIntLinearMap
    χ.toAdditiveRight.toIntLinearMap fun u => by
      obtain ⟨c, e⟩ := Ideal.Quotient.mk_surjective u.toMul.1
      exact ⟨.ofMul (isUnit_of_mk hI (e ▸ u.toMul.isUnit)).unit, Units.ext e⟩
  refine ⟨AddMonoidAlgebra.lift k C G ((Units.coeHom C).comp ψ.toAddMonoidHom.toMultiplicativeLeft), (AddMonoidAlgebra.lift k _ G).symm.injective (MonoidHom.ext fun g => ?_)⟩
  simpa [χ] using congr(($e g.toAdd).toMul.1)

end RamanujanBound.Smoothness
