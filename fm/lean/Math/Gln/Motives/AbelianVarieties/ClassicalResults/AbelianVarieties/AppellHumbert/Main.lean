import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

theorem appellHumbert_of (h1 : StLine) (h6 : StTrivial) (a7 : StAffine) (a8 : StNormal) : AppellHumbert := by
  intro g X u 𝓛 h
  obtain ⟨τ, e, p, ht, he, hp, hd, hs⟩ := h6 g X u 𝓛 h
  obtain ⟨T, χ, q, hT, hχ, hq, hn⟩ := a8 g u.Ω e he (a7 g u.Ω e p he hp hd)
  refine ⟨T, χ, fun v => exp (q v) • τ v, h, hT, hχ,
    h1.triv_smul ht (hq.cexp.differentiableOn) (fun v _ => exp_ne_zero _), fun a v => ?_⟩
  rw [hs, smul_smul, smul_smul, mul_comm (exp _), hn]

theorem polarised_of (H : AppellHumbert) (h4 : StUnif) (h7 : StFunctor) (h8 : StKernel) (h9 : StSections)
    (a2 : StPositive) (a9 : StPrincipal) : Polarised := by
  intro g X 𝓛 d s h hd hs hK
  obtain ⟨u⟩ := h4.nonempty X
  obtain ⟨T, χ, τ, hA⟩ := H g X u 𝓛 h
  have hθ := h7.theta s hA
  have hne : (fun v => τ v ⊤ s) ≠ 0 := fun h0 => hs <| h9.eq_zero s h fun x => by
    obtain ⟨v, rfl⟩ := u.surj x
    exact ⟨τ v, hA.triv.isEv v trivial, congrFun h0 v⟩
  have hpos := a2 g u.Ω T _ hA.herm hθ.diff hne fun a v => by
    rw [hθ.shift a v, mul_assoc, norm_mul, hA.norm, one_mul]
  obtain ⟨hI, hU⟩ := h8.unimodular d hA hd hK
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hh : Herm ((d : ℂ)⁻¹ • T) := fun x y => by
    simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right, hA.herm x y, map_inv₀, map_natCast]
  obtain ⟨S, Ω', hS, hΩ, hP⟩ := a9 g u.Ω _ hh (fun v => by
    simp only [ContinuousLinearMap.smul_apply, inner_smul_right]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact mul_nonneg (by positivity) (hpos v)) hI hU
  obtain ⟨u', hu, -, hc⟩ := h4.change u S Ω' hΩ
  refine ⟨u', χ, _, hu ▸ hP, hc 𝓛 T _ χ τ (fun x y => ?_) hA⟩
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_right, hS]
  rw [← mul_assoc, mul_inv_cancel₀ hd', one_mul]

theorem IsEv.zero {A : Scheme.{0}} {x : CPt A} {𝓛 : A.Modules} {ε : SectionEvaluation₂ 𝓛} (h : IsEv x 𝓛 ε) (U : A.Opens) : ε U 0 = 0 := by
  have := h.add U 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this

theorem IsEv.sum {A : Scheme.{0}} {x : CPt A} {𝓛 : A.Modules} {ε : SectionEvaluation₂ 𝓛} (h : IsEv x 𝓛 ε) (U : A.Opens) {ι : Type}
    (t : Finset ι) (s : ι → Γ(𝓛, U)) : ε U (∑ i ∈ t, s i) = ∑ i ∈ t, ε U (s i) :=
  map_sum (AddMonoidHom.mk' (ε U) (h.add U)) s t

theorem thetaAlgebraic_of (h4 : StUnif) (h7 : StFunctor) (h9 : StSections) (h10 : StRiemannRoch) (h11 : StKernelIs)
    (a12 : StCount) : ThetaAlgebraic := by
  intro g X u 𝓛 d χ τ s₀ θ hd hs hP hA hθ
  obtain ⟨σ, hσ⟩ := h10 g X 𝓛 d s₀ hA.inv hd hs (h11 g X u 𝓛 d χ τ hd hP hA)
  have hi := h9.indep σ hA.inv hA.triv hσ
  have hm : θ ∈ Submodule.span ℂ (Set.range fun i v => τ v ⊤ (σ i)) := by
    by_contra hn
    have := a12 g u.Ω d (d ^ g + 1) χ (Fin.cons θ fun i v => τ v ⊤ (σ i)) hP hd
      (fun a h0 => by simpa [h0] using hA.norm a) (fun i => Fin.cases hθ (fun j => h7.theta (σ j) hA) i)
      (linearIndependent_finCons.2 ⟨hi, hn⟩)
    omega
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hm
  refine ⟨∑ i, X.const (c i) • σ i, fun v => ?_⟩
  have hv := hA.triv.isEv v trivial
  rw [hv.sum, ← hc, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv.smul, h4.const (u.pt v)]
  rfl

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
