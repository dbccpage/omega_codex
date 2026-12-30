import Gln.GaussianModel.Ramanujan.Variety.Smooth.Charts.AdaptedCoordinates
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings

noncomputable section
namespace RamanujanBound.Blowing
open Function Algebra
variable {P A B C : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing C] {α : P →+* A} {p : Ideal A}

def LiftsAt (α : P →+* A) (p : Ideal A) : Prop := ∀ (C : Type) [CommRing C] (N : Ideal C), N ^ 2 = ⊥ → ∀ (h : P →+* C) (φ : A →+* C ⧸ N),
  (∀ x, Ideal.Quotient.mk N (h x) = φ (α x)) → (∀ a ∉ p, IsUnit (φ a)) →
    ∃ g : A →+* C, (∀ x, g (α x) = h x) ∧ ∀ a, Ideal.Quotient.mk N (g a) = φ a

theorem isSmoothAt_iff [Algebra P A] [p.IsPrime] : IsSmoothAt P p ↔ LiftsAt (algebraMap P A) p := by
  refine (Smoothness.iff_lifts p).trans ⟨fun H C _ N hN h φ e u => ?_, fun H C _ _ N hN φ u => ?_⟩
  · let := h.toAlgebra
    obtain ⟨g, hg⟩ := H C N hN ⟨φ, fun x => (e x).symm⟩ u
    exact ⟨g, g.commutes, hg⟩
  · obtain ⟨g, e, hg⟩ := H C N hN (algebraMap P C) φ (fun x => (φ.commutes x).symm) u
    exact ⟨⟨g, e⟩, hg⟩

namespace LiftsAt

theorem comp {β : A →+* B} {q : Ideal B} (H : LiftsAt α (q.comap β)) (H' : LiftsAt β q) : LiftsAt (β.comp α) q := fun C _ N hN h φ e u => by
  obtain ⟨g, e, hg⟩ := H C N hN h (φ.comp β) e fun _ => u _
  obtain ⟨ψ, e', hψ⟩ := H' C N hN g φ hg u
  exact ⟨ψ, fun x => (e' _).trans (e x), hψ⟩

theorem quotient {I : Ideal P} {q : Ideal (A ⧸ I.map α)} (H : LiftsAt α (q.comap (Ideal.Quotient.mk _))) :
    LiftsAt (Ideal.quotientMap (I := I) _ α Ideal.le_comap_map) q := fun C _ N hN h φ e u => by
  obtain ⟨g, e, hg⟩ := H C N hN (h.comp (Ideal.Quotient.mk _)) (φ.comp (Ideal.Quotient.mk _)) (fun _ => e _) fun _ => u _
  have : I.map α ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.2 fun a m => by simp [e, Ideal.Quotient.eq_zero_iff_mem.2 m]
  exact ⟨Ideal.Quotient.lift _ g this, Ideal.Quotient.mk_surjective.forall.2 e, Ideal.Quotient.mk_surjective.forall.2 hg⟩

theorem flat [p.IsPrime] (H : LiftsAt α p) (fin : α.FinitePresentation) : ((algebraMap A (Localization.AtPrime p)).comp α).Flat := by
  algebraize [α]
  have : IsSmoothAt P p := isSmoothAt_iff.2 H
  obtain ⟨a, n, _⟩ := IsSmoothAt.exists_notMem_smooth P p
  have u := IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p) ⟨a, n⟩
  let : Algebra (Localization.Away a) (Localization.AtPrime p) := (IsLocalization.Away.lift a u).toAlgebra
  have : IsScalarTower A (Localization.Away a) (Localization.AtPrime p) := .of_algebraMap_eq fun b => (IsLocalization.Away.lift_eq a u b).symm
  have : IsScalarTower P (Localization.Away a) (Localization.AtPrime p) := .to₁₃₄ _ A _ _
  have : Module.Flat (Localization.Away a) (Localization.AtPrime p) := (Module.flat_iff_of_isLocalization _ (.powers a) _).2 inferInstance
  exact (RingHom.flat_algebraMap_iff (R := P) (S := Localization.AtPrime p)).2 (.trans _ (Localization.Away a) _)

theorem regular (k : Type) [Field k] [PerfectField k] [IsDomain P] [Algebra k P] [Algebra k A] [FiniteType k P] [FiniteType k A] [p.IsPrime]
    (H : LiftsAt α p) (lin : α.comp (algebraMap k P) = algebraMap k A) (e : p.comap α = ⊥) : IsRegularLocalRing (Localization.AtPrime p) := by
  have : IsLocalization.AtPrime (FractionRing P) (⊥ : Ideal P) := by simpa [IsLocalization.AtPrime, Ideal.primeCompl_bot] using Localization.isLocalization
  have : IsSmoothAt k (⊥ : Ideal P) := (Smoothness.iff_lifts _).2 ((Smoothness.formallySmooth_iff_lifts _ (FractionRing P)).1 inferInstance)
  have : IsSmoothAt k p := isSmoothAt_iff.2 (lin ▸ comp (e ▸ isSmoothAt_iff.1 this) H)
  exact RegularLocal.of_formallySmooth k

end LiftsAt

theorem liftsAt_polynomial {σ : Type} [Fintype σ] [Algebra P A] [p.IsPrime] {s : σ → A} (i : Smoothness.Independent P p s) (h : IsSmoothAt P p) :
    LiftsAt (MvPolynomial.aeval (R := P) s).toRingHom p := by
  let := (MvPolynomial.aeval (R := P) s).toAlgebra
  have := IsScalarTower.of_algHom (MvPolynomial.aeval (R := P) s)
  exact isSmoothAt_iff.1 (i.isSmoothAt_polynomial h (MvPolynomial.aeval_X s))

open TensorProduct in
theorem exists_square (flat : α.Flat) (β : P →+* B) (g : A →+* C) (h : B →+* C) (e : g.comp α = h.comp β) :
    ∃ (D : Type) (_ : CommRing D) (g' : A →+* D) (h' : B →+* D) (θ : D →+* C), h'.Flat ∧ (∀ x, g' (α x) = h' (β x)) ∧
      (∀ a, θ (g' a) = g a) ∧ (∀ b, θ (h' b) = h b) ∧ ∀ b, IsUnit (h b) → IsUnit (h' b) := by
  algebraize [α, β, h.comp β]
  let θ : B ⊗[P] A →ₐ[P] C := Algebra.TensorProduct.productMap ⟨h, fun _ => rfl⟩ ⟨g, DFunLike.congr_fun e⟩
  let M := (IsUnit.submonoid C).comap θ
  refine ⟨Localization M, inferInstance, (algebraMap (B ⊗[P] A) _).comp Algebra.TensorProduct.includeRight.toRingHom,
    (algebraMap (B ⊗[P] A) _).comp (algebraMap B _), IsLocalization.lift (M := M) (g := θ.toRingHom) Subtype.prop,
    .comp (RingHom.flat_algebraMap_iff.2 inferInstance) (RingHom.flat_algebraMap_iff.2 inferInstance),
    fun x => congrArg (algebraMap (B ⊗[P] A) _) (Algebra.TensorProduct.includeRight.commutes x), by simp [θ], by simp [θ],
    fun b u => IsLocalization.map_units (M := M) _ ⟨_, by simpa [M, θ, IsUnit.mem_submonoid_iff]⟩⟩

open RingTheory.Sequence in
theorem dvd_of_flat {σ : Type} {h : MvPolynomial σ P →+* A} (flat : h.Flat) {i l : σ} (n : i ≠ l) {a : A} (d : h (.X i) ∣ h (.X l) * a) : h (.X i) ∣ a := by
  algebraize [h]
  have := (Smoothness.isWeaklyRegular_X (k := P) (l := [i, l]) (by simpa)).of_flat (S := A)
  simp only [List.map_cons, isWeaklyRegular_cons_iff] at this
  obtain ⟨c, e⟩ := d
  obtain ⟨b, -, e⟩ := (isSMulRegular_quotient_iff_mem_of_smul_mem ..).1 this.2.1 a ⟨c, trivial, e.symm⟩
  exact ⟨b, e.symm⟩

theorem regular_of_flat (flat : α.Flat) {x : P} (h : IsRegular x) : IsRegular (α x) := by
  algebraize [α]
  exact isLeftRegular_iff_isRegular.1 (h.left.isSMulRegular.of_flat (S := A))

end RamanujanBound.Blowing
