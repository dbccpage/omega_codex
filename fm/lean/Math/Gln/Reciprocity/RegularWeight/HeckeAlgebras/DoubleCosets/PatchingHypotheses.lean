import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalBase
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.MatrixGroupComparison
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open PhiModuleTheory.D

theorem dcOf_holds : T.DoubleCosetHypotheses := by
  classical
  intro A Γ 𝒢 Δ Tp Y _ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ e 𝔇 φ ε t hP h1
  have hc := hP.cls
  have hK : ∀ δ : P.Δ, 𝔇.cls (e δ) = 1 ↔ (δ : 𝒢) ∈ P.K := by
    intro δ; rw [hc, h1]; constructor
    · rintro ⟨k, hk, k', hk', h⟩; rw [h, mul_one]; exact mul_mem hk hk'
    · intro h; exact ⟨δ, h, 1, one_mem _, by simp⟩
  obtain ⟨g, hg1, -, -⟩ := hP.grp
  have hKe : ∀ k : Δ, 𝔇.cls k = 1 → ((e.symm k : P.Δ) : 𝒢) ∈ P.K := fun k hk =>
    (hK _).1 (by rw [e.apply_symm_apply]; exact hk)
  have hfin : ∃ s : Finset Δ, ∀ δ, 𝔇.cls δ = t → ∃ d ∈ s, ∃ k, 𝔇.cls k = 1 ∧ δ = d * k := by
    refine ⟨(P.rep t).image e, fun δ hδ => ?_⟩
    obtain ⟨k, hk, k', hk', h⟩ := (hc (e.symm δ) t).1 (by rw [e.apply_symm_apply]; exact hδ)
    obtain ⟨x, ⟨hx, hx'⟩, -⟩ := P.uniq t k hk
    let y : P.Δ := ⟨(x : 𝒢)⁻¹ * (k * P.t t) * k', P.le _ (mul_mem hx' hk')⟩
    have hy : e.symm δ = x * y := Subtype.ext (by
      show ((e.symm δ : P.Δ) : 𝒢) = (x : 𝒢) * ((x : 𝒢)⁻¹ * (k * P.t t) * k'); rw [h]; group)
    refine ⟨e x, Finset.mem_image_of_mem _ hx, e y, (hK y).2 (mul_mem hx' hk'), ?_⟩
    rw [← map_mul, ← hy, e.apply_symm_apply]
  refine ⟨⟨?_, ?_, hfin⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, hg1, hg1] at hxy
    have := Subtype.ext (g.injective hxy)
    simpa using congrArg e this
  · intro δ; constructor
    · intro hδ
      obtain ⟨k, hk, k', hk', h⟩ := (hc (e.symm δ) t).1 (by rw [e.apply_symm_apply]; exact hδ)
      refine ⟨e ⟨k, P.le k hk⟩, e ⟨k', P.le k' hk'⟩, (hK _).2 hk, (hK _).2 hk', ?_⟩
      rw [← map_mul, ← map_mul, ← e.apply_symm_apply δ]; congr 1; exact Subtype.ext h
    · rintro ⟨k, k', hk, hk', h⟩
      rw [← e.apply_symm_apply δ]; refine (hc _ t).2 ⟨_, hKe k hk, _, hKe k' hk', ?_⟩
      rw [h, map_mul, map_mul]; simp
  · exact hK
  · intro k δ k' hk hk'
    obtain ⟨a, ha, a', ha', h⟩ := (hc (e.symm δ) (𝔇.cls δ)).1 (by rw [e.apply_symm_apply])
    rw [← e.apply_symm_apply (k * δ * k')]
    refine (hc _ _).2 ⟨_, mul_mem (hKe k hk) ha, _, mul_mem ha' (hKe k' hk'), ?_⟩
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, h]; group
  · obtain ⟨s, hs⟩ := hfin
    refine ((s.finite_toSet).image fun d => ((𝔇.emb d : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG)).subset ?_
    rintro x ⟨δ, hδ, rfl⟩
    obtain ⟨d, hd, k, hk, rfl⟩ := hs δ hδ
    refine ⟨d, hd, ?_⟩
    simp only [map_mul]
    exact (QuotientGroup.mk_mul_of_mem _ (𝔇.iwahori_emb_mem k hk)).symm

end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
open PhiModuleTheory.D LocalMatrixDictionary

theorem locPExHolds : T.LocPEx := by
  intro p _ O E _ _ _ _ O' LB LC D Γ _ ι
  refine ⟨iwahoriHeckeDatum D Γ ι, rangeEquivMonoid D, rfl, rfl, phi_eqv D, fun t => ⟨expo D t, goodE_expo D t, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ a h
    show LC.tor (expo D (LB.cls δ)) = _
    rw [expo_cls_eq_of_doubleCoset D δ a (one_mem _) (one_mem _) (by rw [h]; group)]
  · intro δ t; exact cls_eq_t D δ t
  · show LC.tor (expo D (LB.cls 1)) = 1
    rw [expo_cls_eq_of_doubleCoset D 1 0 (one_mem _) (one_mem _) (by rw [tor_zero, map_one]; simp), tor_zero]
  · intro δ
    exact (Iff.of_eq (congrArg (· ∈ LC.SemilocalIwahoriSubgroup LB.m) (phi_eqv D δ).symm)).trans (phi_mem_iwahori_iff D (rangeEquivMonoid D δ))
  · have h := expo_cls_eq_of_doubleCoset D ⟨LB.t0, LB.t0_mem⟩ (fun _ i => ((LB.m - 1 - (i : ℕ) : ℕ) : ℤ)) (one_mem _) (one_mem _)
      (by rw [phi_t0, one_mul, mul_one])
    have e : (iwahoriHeckeDatum D Γ ι).t LB.t0c = (rangeEquivMonoid D).symm ⟨LB.t0, LB.t0_mem⟩ := by
      apply Subtype.ext
      show LC.tor (expo D (LB.cls ⟨LB.t0, LB.t0_mem⟩)) = _
      rw [h, eqv_symm_val, phi_t0]
    rw [e]; exact (rangeEquivMonoid D).apply_symm_apply _
  · intro t t'
    exact ⟨cls_mul D t t', mult_one D t t'⟩

theorem doubleCoset_hypotheses_hold : T.DoubleCosetHypotheses := LocalMatrixDictionary.dcOf_holds

end ChangeOfWeight

end
end
