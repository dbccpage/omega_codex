import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.Hypersurface
import Gln.GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.JacobianCriterion
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings

namespace RamanujanBound

namespace Stable

open IsLocalRing Function CategoryTheory

variable {A B L L' : Type} [CommRing A] [CommRing B] [CommRing L] [CommRing L']

def Bounded (ψ : A →+* L) : Prop := ∃ c n, IsUnit (ψ c) ∧ ∀ M, Kills c (n + 1) M

theorem bounded_of_regular [IsRegularRing A] {n : ℕ} (h : ringKrullDim A ≤ n) (ψ : A →+* L) : Bounded ψ := by
  refine ⟨1, n, by simp, fun M N x => ?_⟩
  have := N.hasInjectiveDimensionLE_of_quotients n fun I => by
    refine ((ModuleCat.hasProjectiveDimensionLE_iff_forall_primeSpectrum n _).2 fun p =>
      RegularLocal.hasProjectiveDimensionLE (le_trans ?_ h) _).subsingleton _ _ _ le_rfl _
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.1]
    exact Ideal.height_le_ringKrullDim_of_ne_top p.2.ne_top
  exact Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT _ (n + 1) (by omega)

theorem injective_of_ker_le [IsRegularLocalRing L] [IsRegularLocalRing L'] {γ : L →+* L'} (hγ : Surjective γ)
    (h : RingHom.ker γ ≤ maximalIdeal L ^ 2) : Injective γ := by
  classical
  refine (injective_iff_map_eq_zero γ).2 fun x hx => by_contra fun z => ?_
  have d := ringKrullDim_succ_le_of_surjective γ hγ (mem_nonZeroDivisors_of_ne_zero z) hx
  rw [← (isRegularLocalRing_iff L).1 ‹_›, ← (isRegularLocalRing_iff L').1 ‹_›] at d
  norm_cast at d
  obtain ⟨s, c, hs⟩ := (IsNoetherian.noetherian (maximalIdeal L')).exists_span_finset_card_eq_spanFinrank
  have := IsLocalHom.of_surjective γ hγ
  let t := s.image (surjInv hγ)
  have e : Ideal.span t ⊔ RingHom.ker γ = maximalIdeal L := by
    rw [← Ideal.comap_map_of_surjective' γ hγ, Ideal.map_span, ← maximalIdeal_comap γ, ← hs]
    simp [t, Set.image_image, surjInv_eq]
  have e : maximalIdeal L = Ideal.span t := le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (maximalIdeal_le_jacobson _) (e.ge.trans (sup_le_sup_left (h.trans (sq _).le) _))) (le_sup_left.trans e.le)
  have : (maximalIdeal L).spanFinrank ≤ t.card := e ▸ (Submodule.spanFinrank_span_le_ncard_of_finite t.finite_toSet).trans (by simp)
  have : t.card ≤ s.card := Finset.card_image_le
  omega

variable [IsNoetherianRing A] [Algebra A L] (T : Submonoid A) [IsLocalization T L]

theorem exists_clear {I J : Ideal A} (h : ∀ a ∈ I, algebraMap A L a ∈ J.map (algebraMap A L)) : ∃ e : T, ∀ a ∈ I, e * a ∈ J := by
  induction I, IsNoetherian.noetherian I using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨e, t, he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff T L J x).1 (h x (Submodule.mem_span_singleton_self x))
    exact ⟨⟨e, t⟩, fun a ha => J.mem_of_dvd (mul_dvd_mul_left e (Ideal.mem_span_singleton.1 ha)) he⟩
  | sup I I' _ _ i i' =>
    obtain ⟨e, he⟩ := i fun a ha => h a (Submodule.mem_sup_left ha)
    obtain ⟨e', he'⟩ := i' fun a ha => h a (Submodule.mem_sup_right ha)
    refine ⟨e * e', (Submodule.forall_mem_sup I I').2 fun a ha b hb => ?_⟩
    convert add_mem (J.mul_mem_left e' (he a ha)) (J.mul_mem_left e (he' b hb)) using 1
    push_cast; ring

theorem divides_zero [Algebra A B] (h : ∀ a, algebraMap A B a = 0 → algebraMap A L a = 0) : ∃ e : T, Divides B 0 e.1 := by
  obtain ⟨e, he⟩ := exists_clear (L := L) T (I := RingHom.ker (algebraMap A B)) (J := ⊥) fun a ha => h a ha ▸ zero_mem _
  exact ⟨e, map_zero _, 0, fun a => (zero_mul _).trans (he a a.2).symm⟩

theorem divides_span [IsDomain L] {f : A} (h : algebraMap A L f ≠ 0) : ∃ e : T, Divides (A ⧸ Ideal.span {f}) f e.1 := by
  obtain ⟨e, he⟩ := exists_clear (L := L) T (I := LinearMap.ker (LinearMap.mulLeft A f)) (J := ⊥) fun a (ha : f * a = 0) => by
    simpa [h] using congr(algebraMap A L $ha)
  choose g hg using fun a : RingHom.ker (algebraMap A (A ⧸ Ideal.span {f})) => (Ideal.Quotient.eq_zero_iff_dvd f a).1 a.2
  refine ⟨e, Ideal.Quotient.mk_singleton_self f, ⟨⟨fun a => e * g a, fun a b => ?_⟩, fun r a => ?_⟩, fun a => ?_⟩
  · have : e * (g (a + b) - g a - g b) = 0 := he _ (show f * _ = 0 by simp [mul_sub, ← hg])
    linear_combination this
  · have : e * (g (r • a) - r * g a) = 0 := he _ (show f * _ = 0 by rw [mul_sub, mul_left_comm, ← hg, ← hg]; exact sub_self _)
    change e * g (r • a) = r * (e * g a)
    linear_combination this
  · change f * (e * g a) = _
    rw [mul_left_comm, ← hg]

theorem Bounded.cut [Algebra A B] (h : Bounded (algebraMap A L)) (hs : Surjective (algebraMap A B)) {ψ : B →+* L'} (γ : L →+* L')
    (w : ∀ a, ψ (algebraMap A B a) = γ (algebraMap A L a)) {f u : A} (d : ∃ e : T, Divides B f e.1) (D : Derivation ℤ A A)
    (hu : f * D f = f * u) (i : IsUnit (algebraMap A L u)) : Bounded ψ := by
  obtain ⟨c, n, hc, h⟩ := h
  obtain ⟨e, d⟩ := d
  refine ⟨algebraMap A B (e ^ (n + 1) * c * u), n, w _ ▸ .map γ ?_, fun M => ?_⟩
  · rw [map_mul, map_mul, map_pow]
    exact (((IsLocalization.map_units L e).pow _).mul hc).mul i
  · let := Module.compHom M (algebraMap A B)
    have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ => rfl
    exact d.kills (M := M) hs D hu (h _)

include T in
theorem Bounded.quotient [IsRegularLocalRing L] [IsRegularLocalRing L'] [Algebra B L'] (T' : Submonoid B) [IsLocalization T' L']
    (h : Bounded (algebraMap A L)) (s : Sees (algebraMap A L)) {β : A →+* B} {γ : L →+* L'} (hβ : Surjective β) (hγ : Surjective γ)
    (w : ∀ a, algebraMap B L' (β a) = γ (algebraMap A L a)) : Bounded (algebraMap B L') := by
  induction hn : (maximalIdeal L).spanFinrank using Nat.strong_induction_on generalizing A L with | _ n ih
  have := IsLocalHom.of_surjective γ hγ
  by_cases! k : ∀ f, β f = 0 → algebraMap A L f ∈ maximalIdeal L ^ 2
  · have i := injective_of_ker_le hγ fun z (hz : γ z = 0) => by
      obtain ⟨⟨a, t⟩, e⟩ := IsLocalization.surj T z
      obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff T' L' (β a)).1 (by rw [w, ← e, map_mul, hz, zero_mul])
      obtain ⟨v, hv⟩ := hβ b
      have := k (v * a) (by rwa [map_mul, hv])
      rwa [map_mul, Ideal.unit_mul_mem_iff_mem _ (.of_map γ _ (by rw [← w, hv]; exact IsLocalization.map_units L' b)), ← e,
        Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units L t)] at this
    let := β.toAlgebra
    exact h.cut T hβ γ w (divides_zero (L := L) T fun a (ha : β a = 0) => i (by simp [← w, ha])) 0 (u := 1) (by simp) (by simp)
  obtain ⟨f, z, k⟩ := k
  have z' : γ (algebraMap A L f) = 0 := by rw [← w, z, map_zero]
  have m : algebraMap A L f ∈ maximalIdeal L := fun u => (u.map γ).ne_zero z'
  obtain ⟨D, hD⟩ : ∃ D : Derivation ℤ A A, IsUnit (algebraMap A L (D f)) := by simpa using mt (s f m) k
  have nz : algebraMap A L f ≠ 0 := fun e => k (e ▸ zero_mem _)
  let I := Ideal.span {f}
  have e : I.map (algebraMap A L) = .span {algebraMap A L f} := by rw [Ideal.map_span, Set.image_singleton]
  have r : IsRegularLocalRing (L ⧸ I.map (algebraMap A L)) := by rw [e]; exact RegularLocal.quotient_singleton m k
  have d := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk (I.map (algebraMap A L))) Ideal.Quotient.mk_surjective
    (mem_nonZeroDivisors_of_ne_zero nz) (Ideal.Quotient.eq_zero_iff_mem.2 (e ▸ Ideal.mem_span_singleton_self _))
  rw [← (isRegularLocalRing_iff L).1 ‹_›, ← (isRegularLocalRing_iff _).1 r, hn] at d
  norm_cast at d
  exact ih _ d (A := A ⧸ I) (L := L ⧸ I.map (algebraMap A L)) (Algebra.algebraMapSubmonoid _ T)
    (h.cut T Ideal.Quotient.mk_surjective (Ideal.Quotient.mk _) (fun _ => rfl) (divides_span T nz) D rfl hD)
    (s.cut Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective (fun _ => rfl) (Ideal.Quotient.eq_zero_iff_dvd f) D hD)
    (Ideal.Quotient.lift_surjective_of_surjective _ ((Ideal.span_singleton_le_iff_mem (RingHom.ker β)).2 z) hβ)
    (Ideal.Quotient.lift_surjective_of_surjective _ (e.trans_le ((Ideal.span_singleton_le_iff_mem (RingHom.ker γ)).2 z')) hγ)
    (Ideal.Quotient.mk_surjective.forall.2 w) rfl

end Stable

theorem Stable.exists_kills (k : Type) {R : Type} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R] (P : Ideal R) [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime P)] : ∃ c ∉ P, ∃ n, ∀ M, Stable.Kills c n M := by
  obtain ⟨d, β, hβ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType k R›
  let Q := P.comap β.toRingHom
  obtain ⟨c, n, hc, h⟩ := (Stable.bounded_of_regular (n := d) (by simp) (algebraMap _ (Localization.AtPrime Q))).quotient
    Q.primeCompl P.primeCompl (Stable.sees_localization k Q) (β := β.toRingHom) (γ := Localization.localRingHom Q P _ rfl) hβ
    (RingHom.surjectiveOnStalks_of_surjective hβ P ‹_›) fun a => (Localization.localRingHom_to_map _ _ _ _ a).symm
  exact ⟨c, (IsLocalization.AtPrime.isUnit_to_map_iff _ P c).1 hc, _, h⟩

end RamanujanBound
