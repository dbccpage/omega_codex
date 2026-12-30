import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.UltralimitOfQuotients
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.PowerSeriesPresentation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.UnramifiedCharacters
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.JacobianDerivation
section

namespace FramedDeformation

theorem saturatedIdeal_of_smoothPointLift (h1 : FramedDeformation.T.SmoothPointLift) : FramedDeformation.T.LiftingAlongPath :=
  PropagationAssembly.abstract_lifting_theorem_of_chart UltralimitQuotients.serEx_holds (UltralimitQuotients.existsChart_holds UltralimitQuotients.split_holds (UltralimitQuotients.proj_holds UltralimitQuotients.derF_holds) UltralimitQuotients.idem_holds)
    (UltralimitQuotients.fix_holds UltralimitQuotients.tayB_holds)
    (FamilyVanishing.family h1 UltralimitQuotients.serEx_holds UltralimitQuotients.jets_holds (UltralimitQuotients.tanAdd_holds UltralimitQuotients.derF_holds)
      (UltralimitQuotients.relTan_holds UltralimitQuotients.lin_holds UltralimitQuotients.derF_holds) (UltralimitQuotients.rigid_holds UltralimitQuotients.lin_holds UltralimitQuotients.tayC_holds))

theorem primeDimensionBound_holds : FramedDeformation.T.PrimeDimensionBound :=
  PropagationAssembly.primeDimensionBound_of_existsChart UltralimitQuotients.serEx_holds
    (UltralimitQuotients.existsChart_holds UltralimitQuotients.split_holds (UltralimitQuotients.proj_holds UltralimitQuotients.derF_holds) UltralimitQuotients.idem_holds)
    (UltralimitQuotients.tanR_holds (UltralimitQuotients.relTan_holds UltralimitQuotients.lin_holds UltralimitQuotients.derF_holds))

end FramedDeformation

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPolynomial

noncomputable section
namespace FramedDeformation.SaturatedIdeal₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def satIdeal {A : Type} [CommRing A] (P J : Ideal A) (hP : P.IsPrime) : Ideal A where
  carrier := {x | ∃ s ∉ P, s * x ∈ J}
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, fun h => (hP.mem_or_mem h).elim hs ht, ?_⟩
    have e : s * t * (a + b) = t * (s * a) + s * (t * b) := by ring
    rw [e]; exact J.add_mem (J.mul_mem_left _ ha) (J.mul_mem_left _ hb)
  zero_mem' := ⟨1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  smul_mem' := by
    rintro c x ⟨s, hs, hx⟩
    exact ⟨s, hs, by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ hx⟩

theorem le_satIdeal {A : Type} [CommRing A] (P J : Ideal A) (hP : P.IsPrime) : J ≤ satIdeal P J hP :=
  fun x hx => ⟨1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

instance infO : Infinite (OE E) :=
  Infinite.of_injective (fun n : ℕ => (n : OE E)) fun a b h => by
    have := congrArg (fun x : OE E => (x : Ql l)) h
    simpa using this

theorem memQuot {A : Type} [CommRing A] {P 𝔮 : Ideal A} (h : 𝔮 ≤ P) (r : A) :
    Ideal.Quotient.mk 𝔮 r ∈ P.map (Ideal.Quotient.mk 𝔮) ↔ r ∈ P := by
  refine ⟨fun hr => ?_, fun hr => Ideal.mem_map_of_mem _ hr⟩
  obtain ⟨x, hx, hxr⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hr
  have h1 : x - r ∈ 𝔮 := Ideal.Quotient.eq.1 hxr
  have e : r = x - (x - r) := by ring
  rw [e]; exact P.sub_mem hx (h h1)

theorem alg_of (hK : FramedDeformation.SmoothPointStatements.Key) (hG : FramedDeformation.SmoothPointStatements.Gen) (hH : FramedDeformation.SmoothPointStatements.HighDegreeMemIdealPow) (hT : FramedDeformation.SmoothPointStatements.CotangentGeneratorsOfTangentBound)
    (hR : FramedDeformation.SmoothPointStatements.CotangentMapLocallySurjective) : FramedDeformation.SmoothPointStatements.Alg := by
  intro l _ E T R I g ξ 𝔮 𝔞 D n hE hq h𝔞q hI hqξ hht hTan hrel
  have hPp : (RingHom.ker ξ).IsPrime := RingHom.ker_isPrime _
  have hQp : (RingHom.ker (ξ.comp g)).IsPrime := RingHom.ker_isPrime _
  have hQP : ∀ q ∈ RingHom.ker (ξ.comp g), g q ∈ RingHom.ker ξ := fun q hq => by
    simpa [RingHom.mem_ker] using hq
  have nQ : ∀ s, s ∉ RingHom.ker (ξ.comp g) → g s ∉ RingHom.ker ξ := fun s hs h =>
    hs (by simpa [RingHom.mem_ker] using h)
  have hIQ : I ≤ RingHom.ker (ξ.comp g) := fun t ht =>
    by simpa [RingHom.mem_ker] using hqξ (h𝔞q (hI (Ideal.mem_map_of_mem g ht)))
  have hcP : ∀ c : OE E, c ≠ 0 → algebraMap _ R.R c ∉ RingHom.ker ξ := fun c hc h =>
    hc (by simpa [RingHom.mem_ker] using h)
  have hcQ : ∀ c : OE E, c ≠ 0 → algebraMap _ T.R c ∉ RingHom.ker (ξ.comp g) := fun c hc h =>
    hc (by simpa [RingHom.mem_ker] using h)
  have nP : ∀ s s', s ∉ RingHom.ker ξ → s' ∉ RingHom.ker ξ → s * s' ∉ RingHom.ker ξ :=
    fun s s' hs hs' hh => (hPp.mem_or_mem hh).elim hs hs'
  have nQ2 : ∀ s s', s ∉ RingHom.ker (ξ.comp g) → s' ∉ RingHom.ker (ξ.comp g) →
      s * s' ∉ RingHom.ker (ξ.comp g) :=
    fun s s' hs hs' hh => (hQp.mem_or_mem hh).elim hs hs'
  obtain ⟨y, hyQ, hyT⟩ := hT l E T I (ξ.comp g) D hE hIQ hTan
  have hPgen : ∀ p ∈ RingHom.ker ξ, ∃ s ∉ RingHom.ker ξ, s * p ∈
      Ideal.span (Set.range fun i => g (y i)) ⊔ RingHom.ker ξ ^ 2 ⊔ 𝔞 := by
    have hQm : (RingHom.ker (ξ.comp g)).map g ≤ satIdeal (RingHom.ker ξ)
        (Ideal.span (Set.range fun i => g (y i)) ⊔ RingHom.ker ξ ^ 2 ⊔ 𝔞) hPp := by
      refine Ideal.map_le_iff_le_comap.2 fun q hq => ?_
      obtain ⟨s, hs, hsq⟩ := hyT q hq
      refine ⟨g s, nQ s hs, ?_⟩
      rw [← map_mul]
      have h1 := Ideal.mem_map_of_mem g hsq
      suffices hle : (Ideal.span (Set.range y) ⊔ RingHom.ker (ξ.comp g) ^ 2 ⊔ I).map g ≤
          Ideal.span (Set.range fun i => g (y i)) ⊔ RingHom.ker ξ ^ 2 ⊔ 𝔞 from hle h1
      rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_span, Ideal.map_pow, ← Set.range_comp]
      refine sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_rfl)) ?_) ?_
      · exact le_sup_of_le_left (le_sup_of_le_right (Ideal.pow_right_mono
          (Ideal.map_le_iff_le_comap.2 fun q hq => Ideal.mem_comap.2 (hQP q hq)) 2))
      · exact le_sup_of_le_right hI
    intro p hp
    obtain ⟨s, hs, hsp⟩ := hR l E T R g ξ 𝔞 hE (h𝔞q.trans hqξ) hrel p hp
    have h2 : s * p ∈ satIdeal (RingHom.ker ξ)
        (Ideal.span (Set.range fun i => g (y i)) ⊔ RingHom.ker ξ ^ 2 ⊔ 𝔞) hPp := by
      refine (sup_le (sup_le hQm ?_) ?_ : _ ≤ _) hsp
      · exact (le_sup_of_le_left le_sup_right).trans (le_satIdeal _ _ _)
      · exact le_sup_right.trans (le_satIdeal _ _ _)
    obtain ⟨s', hs', h3⟩ := h2
    exact ⟨s' * s, nP _ _ hs' hs, by rw [mul_assoc]; exact h3⟩
  have hQmP : (RingHom.ker (ξ.comp g)).map g ≤ RingHom.ker ξ :=
    Ideal.map_le_iff_le_comap.2 fun q hq => Ideal.mem_comap.2 (hQP q hq)
  have resP : ∀ b : R.R, ∃ c : OE E, b - algebraMap _ R.R c ∈ RingHom.ker ξ := fun b =>
    ⟨ξ b, by simp [RingHom.mem_ker]⟩
  have resQ : ∀ b : T.R, ∃ c : OE E, b - algebraMap _ T.R c ∈ RingHom.ker (ξ.comp g) := fun b =>
    ⟨ξ (g b), by simp [RingHom.mem_ker]⟩
  have GT := hG (OE E) T.R (RingHom.ker (ξ.comp g)) (I ⊔ RingHom.ker (ξ.comp g) ^ n) D n y hQp hcQ hyQ
    le_sup_right resQ (fun p hp => by
      obtain ⟨s, hs, h⟩ := hyT p hp
      exact ⟨s, hs, (sup_le_sup_left (le_sup_left : I ≤ I ⊔ _) _) h⟩)
  have GR := hG (OE E) R.R (RingHom.ker ξ) (𝔞 ⊔ RingHom.ker ξ ^ n) D n (fun i => g (y i)) hPp hcP
    (fun i => hQP _ (hyQ i)) le_sup_right resP (fun p hp => by
      obtain ⟨s, hs, h⟩ := hPgen p hp
      exact ⟨s, hs, (sup_le_sup_left (le_sup_left : 𝔞 ≤ 𝔞 ⊔ _) _) h⟩)
  have hPb : ((RingHom.ker ξ).map (Ideal.Quotient.mk 𝔮)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hqξ)
  have KA : ∀ (F : MvPolynomial (Fin D) (OE E)) (s : R.R), s ∉ RingHom.ker ξ →
      s * aeval (fun i => g (y i)) F ∈ 𝔮 ⊔ RingHom.ker ξ ^ n →
      ∀ d < n, homogeneousComponent d F = 0 := by
    intro F s hs hF
    refine hK (OE E) (R.R ⧸ 𝔮) ((RingHom.ker ξ).map (Ideal.Quotient.mk 𝔮)) D n
      (fun i => Ideal.Quotient.mkₐ (OE E) 𝔮 (g (y i))) hPb ?_ hht ?_ ?_ F (Ideal.Quotient.mk 𝔮 s) ?_ ?_
    · intro c hc h
      rw [← Ideal.Quotient.mk_algebraMap, memQuot hqξ] at h; exact hcP c hc h
    · intro i; exact (memQuot hqξ _).2 (hQP _ (hyQ i))
    · intro pb hpb
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective pb
      have hp := (memQuot hqξ p).1 hpb
      obtain ⟨s', hs', h'⟩ := hPgen p hp
      refine ⟨Ideal.Quotient.mk 𝔮 s', fun h => hs' ((memQuot hqξ s').1 h), ?_⟩
      rw [← map_mul]
      have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk 𝔮) h'
      suffices hle : (Ideal.span (Set.range fun i => g (y i)) ⊔ RingHom.ker ξ ^ 2 ⊔ 𝔞).map
          (Ideal.Quotient.mk 𝔮) ≤ Ideal.span (Set.range fun i => Ideal.Quotient.mkₐ (OE E) 𝔮 (g (y i))) ⊔
          ((RingHom.ker ξ).map (Ideal.Quotient.mk 𝔮)) ^ 2 from hle h1
      rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_span, Ideal.map_pow, ← Set.range_comp]
      refine sup_le (sup_le (le_sup_of_le_left le_rfl) le_sup_right) ?_
      exact ((Ideal.map_eq_bot_iff_le_ker _).2 (by rw [Ideal.mk_ker]; exact h𝔞q)).le.trans bot_le
    · exact fun h => hs ((memQuot hqξ s).1 h)
    · have e : aeval (fun i => Ideal.Quotient.mkₐ (OE E) 𝔮 (g (y i))) F =
          Ideal.Quotient.mkₐ (OE E) 𝔮 (aeval (fun i => g (y i)) F) := (MvPolynomial.comp_aeval_apply _ _ _).symm
      rw [e, Ideal.Quotient.mkₐ_eq_mk, ← map_mul]
      have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk 𝔮) hF
      rw [Ideal.map_sup, Ideal.map_pow] at h1
      refine (sup_le ?_ le_rfl : _ ≤ ((RingHom.ker ξ).map (Ideal.Quotient.mk 𝔮)) ^ n) h1
      exact ((Ideal.map_eq_bot_iff_le_ker _).2 (by rw [Ideal.mk_ker])).le.trans bot_le
  refine ⟨fun r hr => ?_, fun r => ?_, fun t s hs hst => ?_⟩
  · obtain ⟨s, hs, c, hc, F, hF⟩ := GR r
    have hmem : s * aeval (fun i => g (y i)) F ∈ 𝔮 ⊔ RingHom.ker ξ ^ n := by
      have e : s * aeval (fun i => g (y i)) F = s * algebraMap _ R.R c * r -
          s * (algebraMap _ R.R c * r - aeval (fun i => g (y i)) F) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hr)) ((sup_le_sup_right h𝔞q _) hF)
    have hlow := hH (OE E) R.R (RingHom.ker ξ) D n _ F (fun i => hQP _ (hyQ i)) (KA F s hs hmem)
    refine ⟨s * algebraMap _ R.R c, nP _ _ hs (hcP c hc), ?_⟩
    have e : s * algebraMap _ R.R c * r = s * (algebraMap _ R.R c * r - aeval (fun i => g (y i)) F) +
        s * aeval (fun i => g (y i)) F := by ring
    rw [e]; exact Ideal.add_mem _ hF (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hlow))
  · obtain ⟨s, hs, c, hc, F, hF⟩ := GR r
    refine ⟨s, hs, c, hc, aeval y F, ?_⟩
    have e : g (aeval y F) = aeval (fun i => g (y i)) F := MvPolynomial.comp_aeval_apply _ _ _
    rw [e]; exact hF
  · obtain ⟨s1, hs1, c, hc, F, hF⟩ := GT t
    have hF' : g s1 * (algebraMap _ R.R c * g t - aeval (fun i => g (y i)) F) ∈
        𝔞 ⊔ RingHom.ker ξ ^ n := by
      have h1 := Ideal.mem_map_of_mem g hF
      have e : g (s1 * (algebraMap _ T.R c * t - aeval y F)) =
          g s1 * (algebraMap _ R.R c * g t - aeval (fun i => g (y i)) F) := by
        rw [map_mul, map_sub, map_mul, AlgHom.commutes]
        congr 2; exact MvPolynomial.comp_aeval_apply _ _ _
      rw [e] at h1
      exact (show (I ⊔ RingHom.ker (ξ.comp g) ^ n).map g ≤ 𝔞 ⊔ RingHom.ker ξ ^ n by
        rw [Ideal.map_sup, Ideal.map_pow]; exact sup_le_sup hI (Ideal.pow_right_mono hQmP n)) h1
    have hmem : (s * g s1) * aeval (fun i => g (y i)) F ∈ 𝔮 ⊔ RingHom.ker ξ ^ n := by
      have e : (s * g s1) * aeval (fun i => g (y i)) F = g s1 * algebraMap _ R.R c * (s * g t) -
          s * (g s1 * (algebraMap _ R.R c * g t - aeval (fun i => g (y i)) F)) := by ring
      rw [e]
      exact (sup_le_sup_right h𝔞q _) (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hst) (Ideal.mul_mem_left _ _ hF'))
    have hlow := hH (OE E) T.R (RingHom.ker (ξ.comp g)) D n y F hyQ
      (KA F _ (nP _ _ hs (nQ s1 hs1)) hmem)
    refine ⟨s1 * algebraMap _ T.R c, nQ2 _ _ hs1 (hcQ c hc), ?_⟩
    have e : s1 * algebraMap _ T.R c * t = s1 * (algebraMap _ T.R c * t - aeval y F) + s1 * aeval y F := by
      ring
    rw [e]; exact Ideal.add_mem _ hF (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hlow))

end FramedDeformation.SaturatedIdeal₂
end
end
