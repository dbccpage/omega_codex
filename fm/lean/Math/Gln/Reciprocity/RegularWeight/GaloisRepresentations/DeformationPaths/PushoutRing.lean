import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace FramedDeformation
namespace PushoutGaloisRing
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem max_map (A B : CompleteNoetherianLocalAlgebra E) (h : A.R →ₐ[OE E] B.R) {x : A.R} (hx : x ∈ maximalIdeal A.R) :
    h x ∈ maximalIdeal B.R := by
  by_contra hn
  obtain ⟨o, ho⟩ := B.res (h x)
  have hu : IsUnit o := by
    rw [LocalLiftingRing.unit_iff]; intro hlt
    exact hn (by simpa using add_mem ho (B.lam o hlt))
  have hau : IsUnit (algebraMap (OE E) A.R o) := hu.map _
  have hy : IsUnit (x - algebraMap (OE E) A.R o) := by
    by_contra hy
    have h1 : x - algebraMap (OE E) A.R o ∈ maximalIdeal A.R := (mem_maximalIdeal _).2 hy
    have h2 := sub_mem hx h1
    rw [sub_sub_cancel] at h2
    exact (notMem_maximalIdeal.2 hau) h2
  have h3 : h (x - algebraMap (OE E) A.R o) ∈ maximalIdeal B.R := by
    rw [map_sub, AlgHom.commutes]; exact ho
  exact (notMem_maximalIdeal.2 (hy.map h)) h3

theorem algHom_mem_spanAlgebraMapPow₂ {A B : Type} [CommRing A] [Algebra (OE E) A] [CommRing B] [Algebra (OE E) B]
    (h : A →ₐ[OE E] B) {ϖ : OE E} {c : ℕ} {x : A} (hx : x ∈ spanAlgebraMapPow ϖ c A) : h x ∈ spanAlgebraMapPow ϖ c B := by
  unfold spanAlgebraMapPow at *
  rw [Ideal.mem_span_singleton'] at *
  obtain ⟨a, rfl⟩ := hx
  exact ⟨h a, by simp⟩

theorem spanAlgebraMapPow_anti₂ {A : Type} [CommRing A] [Algebra (OE E) A] {ϖ : OE E} {c N : ℕ} (hc : c ≤ N) :
    spanAlgebraMapPow ϖ N A ≤ spanAlgebraMapPow ϖ c A := by
  unfold spanAlgebraMapPow
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ hc

theorem quot_eq {A₀ : CompleteNoetherianLocalAlgebra E} {Λ : Type} [CommRing Λ] [Algebra (OE E) Λ] {ϖ : OE E} {N : ℕ}
    (j : Λ →ₐ[OE E] A₀.R ⧸ spanAlgebraMapPow ϖ N A₀.R) (o : OE E) (a' : A₀.R)
    (h : Ideal.Quotient.mk _ a' = j (algebraMap (OE E) Λ o)) :
    a' - algebraMap (OE E) A₀.R o ∈ spanAlgebraMapPow ϖ N A₀.R := by
  rw [AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq] at h
  exact h

end PushoutGaloisRing
end FramedDeformation

namespace ChangeOfWeight

theorem extOfHolds : ChangeOfWeight.T.ExtOf := by
  intro l _ E m q k D U A' Δ Tp _ _ F r c dT σ yA Rt ιR σR yR J₁ dg d₀ a₀ hfd hcN hΛ hq hA hσR hyR hpath
    hTan hB
  obtain ⟨𝓔, f', g', hc, hu, hqp⟩ := ChangeOfWeight.pushExHolds l E D.R₀ F.Z.R Rt F.Z.f ιR hfd
  obtain ⟨Λ', ⟨eq⟩⟩ := hΛ
  obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := hu Λ' ((eq : F.Λ →ₐ[OE E] Λ'.R).comp F.xΛ) ((Algebra.ofId _ Λ'.R).comp d₀) (by
    rw [AlgHom.comp_assoc, hpath]; ext x; simp)
  let xE : 𝓔.R →ₐ[OE E] F.Λ := (eq.symm : Λ'.R →ₐ[OE E] F.Λ).comp w
  have hxg : xE.comp g' = F.xΛ := by
    ext x
    have := AlgHom.congr_fun hw1 x
    simp only [AlgHom.comp_apply, xE] at this ⊢
    rw [this]; simp
  have hxf : ∀ x, xE (f' x) = algebraMap (OE E) F.Λ (d₀ x) := fun x => by
    have := AlgHom.congr_fun hw2 x
    simp only [AlgHom.comp_apply, xE] at this ⊢
    rw [this]; simp
  have hm : ∀ x ∈ maximalIdeal Rt.R, f' x ∈ maximalIdeal 𝓔.R := fun x hx => FramedDeformation.PushoutGaloisRing.max_map Rt 𝓔 f' hx
  obtain ⟨aE, haE1, haE2, haE3⟩ := hA 𝓔 (g'.comp F.sZ) (fun i => f' (σR i)) (f' yR)
    (fun i => hm _ (hσR i)) (hm _ hyR)
  obtain ⟨B, φ, b, b', hdom, hl, hJ, hφ, hb, hb'⟩ := hB
  have key : ∀ x a', Ideal.Quotient.mk _ a' = F.jΛ (xE (f' x)) →
      a' - algebraMap (OE E) F.A₀.R (d₀ x) ∈ spanAlgebraMapPow F.ϖ c F.A₀.R := fun x a' h =>
    FramedDeformation.PushoutGaloisRing.spanAlgebraMapPow_anti₂ hcN (FramedDeformation.PushoutGaloisRing.quot_eq F.jΛ _ a' (by rw [h, hxf]))
  have hdg : ∀ x, dg 0 x - d₀ x ∈ spanAlgebraMapPow F.ϖ c (OE E) := fun x => by
    have h1 := FramedDeformation.PushoutGaloisRing.algHom_mem_spanAlgebraMapPow₂ b (hφ x)
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, show b (φ x) = dg 0 x by rw [← hb]; rfl] at h1
    exact h1
  refine ⟨𝓔, f', g', aE, xE, hc, hu, hqp F.Λ xE _ F.G₀ (by rw [hxg]; exact hq), fun x => AlgHom.congr_fun haE1 x,
    haE2, haE3, hxg, ?_, ?_⟩
  · intro x a' h
    have h2 := FramedDeformation.PushoutGaloisRing.algHom_mem_spanAlgebraMapPow₂ a₀ (key x a' h)
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] at h2
    have h3 := sub_mem (hdg x) h2
    convert h3 using 1; ring
  · refine Relation.ReflTransGen.single ⟨hTan, B, φ, (Algebra.ofId _ B.R).comp a₀, b, b', hdom, hl, hJ, ?_, hb,
      ?_, hb', ?_⟩
    · intro x a' h
      have h2 := FramedDeformation.PushoutGaloisRing.algHom_mem_spanAlgebraMapPow₂ ((Algebra.ofId _ B.R).comp a₀) (key x a' h)
      rw [map_sub, AlgHom.commutes] at h2
      have h3 := sub_mem (hφ x) h2
      convert h3 using 1; ring
    · ext x; simp
    · ext x; simp

end ChangeOfWeight

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

noncomputable section
namespace ChangeOfWeight

theorem extOf2Holds : ChangeOfWeight.T.ExtOf2 := by
  intro l _ E m q k D U A' Δ Tp _ _ F r c dT σ yA Rt ιR σR yR J₁ dg d₀ a₀ vΛ hfd hcN hΛ hq hA hσR hyR hpath
    hd₀ hTan hB
  obtain ⟨𝓔, f', g', hc, hu, hqp⟩ := ChangeOfWeight.pushExHolds l E D.R₀ F.Z.R Rt F.Z.f ιR hfd
  obtain ⟨Λ', ⟨eq⟩⟩ := hΛ
  obtain ⟨w, ⟨hw1, hw2⟩, -⟩ := hu Λ' ((eq : F.Λ →ₐ[OE E] Λ'.R).comp F.xΛ) ((eq : F.Λ →ₐ[OE E] Λ'.R).comp vΛ) (by
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hpath])
  let xE : 𝓔.R →ₐ[OE E] F.Λ := (eq.symm : Λ'.R →ₐ[OE E] F.Λ).comp w
  have hxg : xE.comp g' = F.xΛ := by
    ext x
    have := AlgHom.congr_fun hw1 x
    simp only [AlgHom.comp_apply, xE] at this ⊢
    rw [this]; simp
  have hxf : ∀ x, xE (f' x) = vΛ x := fun x => by
    have := AlgHom.congr_fun hw2 x
    simp only [AlgHom.comp_apply, xE] at this ⊢
    rw [this]; simp
  have hm : ∀ x ∈ maximalIdeal Rt.R, f' x ∈ maximalIdeal 𝓔.R := fun x hx => FramedDeformation.PushoutGaloisRing.max_map Rt 𝓔 f' hx
  obtain ⟨aE, haE1, haE2, haE3⟩ := hA 𝓔 (g'.comp F.sZ) (fun i => f' (σR i)) (f' yR)
    (fun i => hm _ (hσR i)) (hm _ hyR)
  obtain ⟨B, φ, b, b', hdom, hl, hJ, hφ, hb, hb'⟩ := hB
  have key : ∀ x a', Ideal.Quotient.mk _ a' = F.jΛ (xE (f' x)) → d₀ x - a₀ a' ∈ spanAlgebraMapPow F.ϖ c (OE E) :=
    fun x a' h => hd₀ x a' (by rw [h, hxf])
  have hdg : ∀ x, dg 0 x - d₀ x ∈ spanAlgebraMapPow F.ϖ c (OE E) := fun x => by
    have h1 := FramedDeformation.PushoutGaloisRing.algHom_mem_spanAlgebraMapPow₂ b (hφ x)
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, show b (φ x) = dg 0 x by rw [← hb]; rfl] at h1
    exact h1
  refine ⟨𝓔, f', g', aE, xE, hc, hu, hqp F.Λ xE _ F.G₀ (by rw [hxg]; exact hq), fun x => AlgHom.congr_fun haE1 x,
    haE2, haE3, hxg, ?_, ?_⟩
  · intro x a' h
    have h3 := add_mem (hdg x) (key x a' h)
    convert h3 using 1; ring
  · refine Relation.ReflTransGen.single ⟨hTan, B, φ, (Algebra.ofId _ B.R).comp a₀, b, b', hdom, hl, hJ, ?_, hb,
      ?_, hb', ?_⟩
    · intro x a' h
      have h2 := FramedDeformation.PushoutGaloisRing.algHom_mem_spanAlgebraMapPow₂ (Algebra.ofId (OE E) B.R) (key x a' h)
      rw [map_sub] at h2
      have h3 := add_mem (hφ x) h2
      convert h3 using 1
      simp only [AlgHom.comp_apply, Algebra.ofId_apply]; ring
    · ext x; simp
    · ext x; simp

end ChangeOfWeight

end
end
