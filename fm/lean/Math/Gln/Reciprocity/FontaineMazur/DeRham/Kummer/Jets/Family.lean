import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Local

noncomputable section

open Polynomial Finset IsDedekindDomain

namespace FontaineMazurTheory.DeRham.Kummer

open Jets

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Type} [CommRing O] [Module.Finite ℤ O]

theorem exists_closure {Z : Type} [CommRing Z] [Algebra ℤ_[ℓ] Z] [Algebra.IsIntegral ℤ_[ℓ] Z] (j : O →+* Z) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra O L) (k : L →+* Z), IsNoetherianRing L ∧ Function.Injective k ∧
      k.IsIntegral ∧ (∀ a, k (algebraMap O L a) = j a) ∧ ∀ a : L, ∃ b, (ℓ : L) ∣ a - algebraMap O L b := by
  let f : TensorProduct ℤ ℤ_[ℓ] O →ₐ[ℤ_[ℓ]] Z :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) j.toIntAlgHom fun _ _ => .all _ _
  let i : O →+* f.range := f.rangeRestrict.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have := Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  refine ⟨f.range, inferInstance, i.toAlgebra, algebraMap _ Z, .of_finite ℤ_[ℓ] _, Subtype.val_injective,
    (Algebra.IsIntegral.tower_top ℤ_[ℓ]).1, fun a => show f (1 ⊗ₜ a) = j a by simp [f],
    f.rangeRestrict_surjective.forall.2 fun a => ?_⟩
  change ∃ b, _ ∣ _ - i b
  induction a with
  | zero => exact ⟨0, by simp⟩
  | add _ _ h h' =>
    obtain ⟨⟨b, h⟩, b', h'⟩ := And.intro h h'
    exact ⟨b + b', by simpa only [map_add, add_sub_add_comm] using h.add h'⟩
  | tmul a b =>
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec 1)
    generalize a.appr 1 = m at e
    refine ⟨m * b, f.rangeRestrict (c ⊗ₜ b), Subtype.ext ?_⟩
    change f (a ⊗ₜ b) - f (1 ⊗ₜ (m * b)) = ℓ * f (c ⊗ₜ b)
    simp [f, sub_eq_iff_eq_add.1 e]
    ring

variable {S : Type} [CommRing S] [Algebra (PadicAlgClosureIntegers₄ ℓ) S] [Algebra (PadicAlgClosureIntegers₄ ℓ)[X] S]
  [IsScalarTower (PadicAlgClosureIntegers₄ ℓ) (PadicAlgClosureIntegers₄ ℓ)[X] S] [Algebra.IsIntegral (PadicAlgClosureIntegers₄ ℓ)[X] S]

theorem exists_centre {B : Type} [CommRing B] (f : B →+* S) (inj : Function.Injective f) (int : f.IsIntegral)
    {I : Ideal B} {x : B} (mem : x ∈ I) (hx : f x = algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S X) (not : ∀ n : ℕ, (ℓ : B) ^ n ∉ I) :
    ∃ s : Centre ℓ S, ∀ g ∈ I, s.1 (f g) = 0 := by
  obtain ⟨p, _, le, disj⟩ := I.exists_le_prime_disjoint (.powers ℓ) (Set.disjoint_right.2 fun _ ⟨n, e⟩ => e ▸ not n)
  obtain ⟨⟨q, _⟩, e⟩ := int.comap_surjective inj ⟨p, ‹_›⟩
  obtain rfl : q.comap f = p := congrArg PrimeSpectrum.asIdeal e
  obtain ⟨s, -⟩ := MonicsSplit.exists_point ((Ideal.Quotient.mkₐ (PadicAlgClosureIntegers₄ ℓ) q).comp (IsScalarTower.toAlgHom _ (PadicAlgClosureIntegers₄ ℓ)[X] S))
      (RingHom.IsIntegral.trans (algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S) (Ideal.Quotient.mk q) Algebra.IsIntegral.isIntegral
        (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)) (aeval 0) fun P h => by
    replace h : algebraMap _ S P ∈ q := Ideal.Quotient.eq_zero_iff_mem.1 h
    rw [← divX_mul_X_add P, map_add, map_mul, ← hx, q.add_mem_iff_right (q.mul_mem_left _ (le mem))] at h
    rw [← coeff_zero_eq_aeval_zero]
    by_contra ne
    obtain ⟨n, hn⟩ := exists_dvd_pow_padicAlgClIntegers not_isUnit_natCast_padicAlgClIntegers ne
    refine Set.disjoint_right.1 disj ⟨n, rfl⟩ (Ideal.mem_comap.2 (q.mem_of_dvd ?_ h))
    simpa only [map_pow, map_natCast] using _root_.map_dvd (algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S) (_root_.map_dvd C hn)
  have zero (g) (h : g ∈ I) : s.comp (Ideal.Quotient.mkₐ (PadicAlgClosureIntegers₄ ℓ) q) (f g) = 0 :=
    (congrArg s (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.1 (le h)))).trans (map_zero s)
  exact ⟨⟨_, hx ▸ zero x mem⟩, zero⟩

variable [IsDomain S] [FaithfulSMul (PadicAlgClosureIntegers₄ ℓ)[X] S] [IsDedekindDomain O]

theorem exists_system_of_finite (𝔭 : HeightOneSpectrum O) {j : O →+* PadicAlgClosureIntegers₄ ℓ} {e : ℕ} (inj : Function.Injective j)
    (unit : ∀ x, IsUnit (j x) ↔ x ∉ 𝔭.asIdeal) (mem : (ℓ : O) ∈ 𝔭.asIdeal ^ e) (notMem : (ℓ : O) ∉ 𝔭.asIdeal ^ (e + 1))
    {t : Set S} (fin : t.Finite) (Δ : ℕ) :
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (c : ℕ) (Y : ℕ → Submodule O (β → O[X])) (s : β → Centre ℓ S),
      Jet.IsSystem 𝔭.asIdeal c Δ Y ∧
      ∀ {Γ : Type} [Fintype Γ] [DecidableEq Γ] {z : Γ → O} {𝔡 b : ℕ}, Jet.HasDifferent 𝔭.asIdeal z 𝔡 → 2 * 𝔡 ≤ Δ →
      ∀ c u : Γ → S, (∀ γ, c γ ∈ t ∧ u γ ∈ t) → (∀ γ, IsCoprime (u γ) ℓ) →
        (∀ γ, ∏ g, (c γ - algebraMap (PadicAlgClosureIntegers₄ ℓ) S (j (z g))) = (ℓ : S) ^ b * algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S X * u γ) →
        (∀ p : Centre ℓ S, Function.Injective fun γ => p.1 (c γ)) →
        ∃ π, CoversDisc 𝔭.asIdeal (e * b) Δ Y z 𝔡 π ∧ ∀ γ a, j (z (π γ a)) = (s a).1 (c γ) := by
  obtain ⟨L, _, _, k, _, injk, int, comm, dense⟩ := exists_closure (ℓ := ℓ) j
  have := injk.isDomain k
  have := int.isLocalHom injk
  have := k.domain_isLocalRing
  have := ((algebraMap (PadicAlgClosureIntegers₄ ℓ) (AlgebraicClosure ℚ_[ℓ])).comp k).charZero
  obtain ⟨_, ϖ, irr, H⟩ := exists_isLocalModel (L := L) 𝔭 (fun a b h => inj (by rw [← comm, h, comm]))
    (fun a => by rw [← unit, ← comm, isUnit_map_iff k]) fun a => (dense a).imp fun _ h => Ideal.mem_of_dvd _ h <|
      map_natCast (algebraMap O L) ℓ ▸ Ideal.mem_map_of_mem _
        ((unit _).not_left.1 (by rw [map_natCast]; exact not_isUnit_natCast_padicAlgClIntegers))
  obtain ⟨Y, f, injf, intf, const, hx, range, descend⟩ : ∃ (Y : Cover L) (f : Y.B →+* S), Function.Injective f ∧
      f.IsIntegral ∧ (∀ a, f (algebraMap L Y.B a) = algebraMap (PadicAlgClosureIntegers₄ ℓ) S (k a)) ∧ f Y.x = algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S X ∧
      (∀ c ∈ t, ∃ g, f g = c) ∧ ∀ a b, IsCoprime (f a) (f b) → IsCoprime a b := by
    have poly : (mapRingHom k).IsIntegral := fun P => by
      let _ := k.toAlgebra
      exact isIntegral_iff_isIntegral_coeff.2 fun _ => int _
    let _ : Algebra L S := ((algebraMap (PadicAlgClosureIntegers₄ ℓ) S).comp k).toAlgebra
    let _ : Algebra L[X] S := ((algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S).comp (mapRingHom k)).toAlgebra
    have : IsScalarTower L L[X] S := .of_algebraMap_eq fun a =>
      (IsScalarTower.algebraMap_apply (PadicAlgClosureIntegers₄ ℓ) (PadicAlgClosureIntegers₄ ℓ)[X] S (k a)).trans
        (congrArg (algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S) (map_C k).symm)
    have : Algebra.IsIntegral L[X] S := ⟨poly.trans _ (algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S) Algebra.IsIntegral.isIntegral⟩
    have : FaithfulSMul L[X] S := (faithfulSMul_iff_algebraMap_injective ..).2
      ((FaithfulSMul.algebraMap_injective (PadicAlgClosureIntegers₄ ℓ)[X] S).comp (Polynomial.map_injective k injk))
    obtain ⟨Y, f, injf, hx, range, descend, intf⟩ := Cover.exists_of_finite (R := L) fin
    exact ⟨Y, f.toRingHom, injf, intf, f.commutes, hx.trans (congrArg (algebraMap (PadicAlgClosureIntegers₄ ℓ)[X] S) (map_X k)), range, descend⟩
  obtain ⟨β, _, _, c, J, I, system, central, proper, covers⟩ := Y.exists_system irr Δ
  choose s hs using fun a => exists_centre (ℓ := ℓ) f injf intf (central a) hx fun n => by
    simpa using proper a ((ℓ : L) ^ n) (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero))
  refine ⟨β, ‹_›, ‹_›, c, _, s, H.isSystem system, ?_⟩
  intro Γ _ _ z 𝔡 b hz large c u sub cop eq sep
  choose c' hc using fun γ => range _ (sub γ).1
  choose u' hu using fun γ => range _ (sub γ).2
  obtain ⟨b₀, le, sum⟩ : ∃ b₀, 𝔡 ≤ b₀ ∧ b₀ + 𝔡 = Δ + e * b := ⟨Δ + e * b - 𝔡, by omega⟩
  obtain ⟨r, hr, hr'⟩ := Ideal.exists_mem_pow_notMem_pow_succ _ 𝔭.ne_bot 𝔭.isPrime.ne_top b₀
  obtain ⟨v, hv⟩ := (H.associated irr mem notMem).pow_pow (n := b)
  rw [← pow_mul, map_natCast] at hv
  have cluster := H.isCluster irr hz hr hr' le
  obtain ⟨π, value, h⟩ := covers cluster sum c' (fun γ => algebraMap L Y.B v * u' γ) (fun γ => injf <| by
      rw [← Algebra.smul_def, mul_smul_comm, smul_smul, hv, Algebra.smul_def]
      simp only [Lagrange.nodal, map_prod, map_sub, aeval_X, aeval_C, map_mul, map_pow, map_natCast, const, comm, hc, hu,
        hx, eq, mul_assoc])
    fun γ => (isCoprime_mul_unit_left_left (v.isUnit.map _) ..).2 <| descend _ _ <| by
      rw [hx, hu]
      exact isCoprime_X_of_isCoprime not_isUnit_natCast_padicAlgClIntegers (by rw [map_natCast, map_natCast]; exact cop γ)
  replace value (γ : Γ) (a : β) : j (z (π γ a)) = (s a).1 (c γ) := by
    have := hs a _ (value γ a)
    rw [map_sub, map_sub, hc, const, comm, AlgHom.commutes, sub_eq_zero] at this
    exact this.symm
  refine ⟨π, ⟨b₀, r, hr, hr', le, sum, H.disc_eq z r ▸ H.covers cluster.isSystem system (h fun a => ?_)⟩, value⟩
  exact Function.Injective.bijective_of_finite fun γ γ' h =>
    sep (s a) ((value γ a).symm.trans ((congrArg (fun g => j (z g)) h).trans (value γ' a)))

end FontaineMazurTheory.DeRham.Kummer
