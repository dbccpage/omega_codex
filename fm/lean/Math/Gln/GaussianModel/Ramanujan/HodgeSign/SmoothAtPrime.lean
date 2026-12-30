import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.Tactic

namespace RamanujanBound.Sign

open Function Algebra TensorProduct

variable (k : Type) {A A' B : Type} [CommRing k] [CommRing A] [CommRing A'] [CommRing B] [Algebra k A] [Algebra k A'] [Algebra k B]

def Lifts (P J : Ideal A) : Prop := ∀ (B : Type) [CommRing B] [Algebra k B] (N : Ideal B), N ^ 2 = ⊥ → ∀ φ : A →ₐ[k] B ⧸ N,
  (∀ a ∉ P, IsUnit (φ a)) → (∀ a ∈ J, φ a = 0) → ∃ ψ : A →ₐ[k] B, (∀ a ∈ J, ψ a = 0) ∧ ∀ a, Ideal.Quotient.mk N (ψ a) = φ a

def Moves (P : Ideal A) (y : A) : Prop := ∀ (B : Type) [CommRing B] [Algebra k B] (ψ : A →ₐ[k] B), (∀ a ∉ P, IsUnit (ψ a)) →
  ∀ n : B, n * n = 0 → ∃ ψ' : A →ₐ[k] B, ψ' y = ψ y + n ∧ ∀ a, n ∣ ψ' a - ψ a

variable {k} {P : Ideal A} [P.IsPrime]

theorem isUnit_of_mk {N : Ideal B} (h : N ^ 2 = ⊥) {b : B} (u : IsUnit (Ideal.Quotient.mk N b)) : IsUnit b :=
  (IsNilpotent.isUnit_quotient_mk_iff ⟨2, h⟩).1 u

theorem Lifts.saturate {I J : Ideal A} (h : Lifts k P I) (le : I ≤ J) (near : ∀ a ∈ J, ∃ b ∉ P, b * a ∈ I) : Lifts k P J := by
  intro B _ _ N hN φ unit kill
  obtain ⟨ψ, z, e⟩ := h B N hN φ unit fun a m => kill a (le m)
  refine ⟨ψ, fun a m => ?_, e⟩
  obtain ⟨b, n, m⟩ := near a m
  exact (isUnit_of_mk hN (e b ▸ unit b n)).mul_right_eq_zero.1 (by simpa using z _ m)

theorem exists_local (ψ : A →ₐ[k] B) (h : ∀ a ∉ P, IsUnit (ψ a)) : ∃ φ : Localization.AtPrime P →ₐ[k] B, ∀ a, φ (algebraMap A _ a) = ψ a :=
  ⟨IsLocalization.liftAlgHom (M := P.primeCompl) (f := ψ) fun a => h a a.2, by simp⟩

theorem isSmoothAt_iff_lifts : IsSmoothAt k P ↔ Lifts k P ⊥ := by
  refine ⟨fun h B _ _ N hN φ u _ => ?_, fun h => .of_comp_surjective fun B _ _ N hN φ => ?_⟩
  · obtain ⟨φ', e⟩ := exists_local φ u
    exact ⟨(FormallySmooth.lift N ⟨2, hN⟩ φ').comp (IsScalarTower.toAlgHom k A _), by simp, fun a => (FormallySmooth.mk_lift N ⟨2, hN⟩ φ' _).trans (e a)⟩
  · have u (a) (n : a ∉ P) := (IsLocalization.map_units (Localization.AtPrime P) (⟨a, n⟩ : P.primeCompl)).map φ
    obtain ⟨ψ, -, e⟩ := h B N hN (φ.comp (IsScalarTower.toAlgHom k A _)) u (by simp)
    obtain ⟨ψ', e'⟩ := exists_local (P := P) ψ fun a n => isUnit_of_mk hN (e a ▸ u a n)
    exact ⟨ψ', IsLocalization.algHom_ext P.primeCompl (AlgHom.ext fun a => (congrArg _ (e' a)).trans (e a))⟩

theorem isSmoothAt_iff_of_surjective (f : A' →ₐ[k] A) (hf : Surjective f) : IsSmoothAt k P ↔ Lifts k (P.comap f) (RingHom.ker f) := by
  have down {B : Type} [CommRing B] [Algebra k B] (ψ : A' →ₐ[k] B) (h : ∀ a ∈ RingHom.ker f, ψ a = 0) : ∃ φ : A →ₐ[k] B, ∀ a, φ (f a) = ψ a :=
    ⟨f.liftOfSurjective hf ψ h, f.liftOfSurjective_apply hf ψ h⟩
  refine isSmoothAt_iff_lifts.trans ⟨fun h B _ _ N hN φ u z => ?_, fun h B _ _ N hN φ u _ => ?_⟩
  · obtain ⟨φ', e⟩ := down φ z
    obtain ⟨ψ, -, e'⟩ := h B N hN φ' (hf.forall.2 fun a n => e a ▸ u a n) (by simp)
    exact ⟨ψ.comp f, by simp +contextual, by simp [e, e']⟩
  · obtain ⟨ψ, z, e⟩ := h B N hN (φ.comp f) (fun a => u _) (by simp +contextual)
    obtain ⟨ψ', e'⟩ := down ψ z
    exact ⟨ψ', by simp, hf.forall.2 (by simp [e, e'])⟩

theorem exists_derivation {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [FormallySmooth k R] [hS : FormallySmooth k S]
    (f : R →ₐ[k] S) (hf : Surjective f) {y : R} (ker : RingHom.ker f = .span {y}) (reg : IsRegular y) :
    ∃ D : Derivation k R R, y ∣ D y - 1 := by
  algebraize [f.toRingHom]
  obtain ⟨l, hl⟩ := (FormallySmooth.iff_split_injection (P := R) hf).1 hS
  let I := RingHom.ker (algebraMap R S)
  have ker : I = .span {y} := ker
  let c : I := ⟨y, ker ▸ Ideal.mem_span_singleton_self y⟩
  obtain ⟨m, hm⟩ := Module.projective_lifting_property (LinearMap.toSpanSingleton R _ (I.toCotangent c))
    (l ∘ₗ TensorProduct.mk R S Ω[R⁄k] 1) fun t => by
      obtain ⟨t, rfl⟩ := I.toCotangent_surjective t
      obtain ⟨a, e⟩ := Ideal.mem_span_singleton'.1 (ker.le t.2)
      exact ⟨a, (map_smul ..).symm.trans (congrArg _ (Subtype.ext e))⟩
  refine ⟨m.compDer (KaehlerDifferential.D k R), ?_⟩
  have e : m (KaehlerDifferential.D k R y) • I.toCotangent c = I.toCotangent c :=
    (LinearMap.congr_fun hm _).trans (LinearMap.congr_fun hl (I.toCotangent c))
  rw [← map_smul, Ideal.toCotangent_eq] at e
  obtain ⟨a, e⟩ := Ideal.mem_span_singleton.1 ((by rw [ker, Ideal.span_singleton_pow] : I ^ 2 = .span {y ^ 2}).le e)
  exact ⟨a, reg.left (by simp [c] at e ⊢; linear_combination e)⟩

theorem moves_of_smooth (f : A →ₐ[k] A') (hf : Surjective f) {Q : Ideal A'} [Q.IsPrime] (e : P = Q.comap f) (hP : IsSmoothAt k P)
    (hQ : IsSmoothAt k Q) {y : A} (ker : (RingHom.ker f).map (algebraMap A (Localization.AtPrime P)) = .span {algebraMap A _ y})
    (reg : IsRegular (algebraMap A (Localization.AtPrime P) y)) : Moves k P y := by
  have m : P.primeCompl.map f.toRingHom = Q.primeCompl := by
    subst e; exact Submonoid.map_comap_eq_of_surjective hf Q.primeCompl
  let g := Localization.localAlgHom P Q f e
  have surj : Surjective g := fun t => by
    obtain ⟨⟨a, b, hb⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl t
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, h, rfl⟩ := m.ge hb
    exact ⟨IsLocalization.mk' _ a ⟨b, h⟩, Localization.localRingHom_mk' P Q f.toRingHom e ..⟩
  have ker : RingHom.ker g = _ := (IsLocalization.ker_map (Localization.AtPrime Q) f.toRingHom m).trans ker
  obtain ⟨D, c, hc⟩ := exists_derivation g surj ker reg
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 <| (IsLocalRing.isUnit_or_isUnit_one_sub_self (D (algebraMap A _ y))).resolve_right fun u =>
    RingHom.ker_ne_top g (Ideal.eq_top_of_isUnit_mem _ (ker.ge (Ideal.mem_span_singleton.2 ⟨-c, by linear_combination -hc⟩)) u)
  intro B _ _ ψ u n hn
  obtain ⟨φ, e⟩ := exists_local ψ u
  let φ' : Localization.AtPrime P →ₐ[k] B := .ofLinearMap (φ.toLinearMap + (n * φ v) • φ.toLinearMap ∘ₗ D.toLinearMap) (by simp) fun a b => by
    simp; linear_combination -(φ v ^ 2 * φ (D a) * φ (D b)) * hn
  refine ⟨φ'.comp (IsScalarTower.toAlgHom k A _), ?_, by simp [φ', e, mul_assoc]⟩
  simp [φ', e, mul_assoc, ← map_mul, mul_comm v, hv]

end RamanujanBound.Sign
