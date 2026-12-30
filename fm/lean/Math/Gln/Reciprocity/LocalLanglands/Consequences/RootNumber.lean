import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.Consequences.IdentityTheorem

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.Root
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI cf)

variable {D : Datum} {k : Fld} [NumberField k] {A : Isob k} {n : ℕ} {ρ : D.Z → Mat n}

theorem count (ev : St_ev) (B : Base D) (six : (fam D B.weil).Six) (h : IsAttachedParameter A D ρ) {b : AutomorphicTensorProduct.Pl k → Multiset (ℂ × ℕ)} (hb : ∀ v, D.Factor (inc k) ρ v (b v))
    (v : AutomorphicTensorProduct.Pl k) (P : Ideal (𝓞 Qb)) (hP : P.IsMaximal) (ho : P.under (𝓞 k) = v.asIdeal) (s : ℂ) :
    m1 ⟨k, inferInstance, v, P, hP, ho⟩ (chP ⟨k, inferInstance, v, P, hP, ho⟩ (finiteParameter ⟨k, inferInstance, v, P, hP, ho⟩ A) *
      chQ ⟨k, inferInstance, v, P, hP, ho⟩ (nu ⟨k, inferInstance, v, P, hP, ho⟩ s)) = segmentPointCount (RamanujanSelberg.q v) (b v) s := by
  obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
  obtain rfl : v = (PolarisedDeformation.pt k _ hP).v := IsDedekindDomain.HeightOneSpectrum.ext ho.symm
  obtain ⟨M, hM, -⟩ := B.wt B.circle B.bridge D B.weil k n ρ p x hP h.2.1
  obtain ⟨e1, e2, e3⟩ := ev B.circle
  have e : thW _ M = chP (PolarisedDeformation.pt k _ hP) (finiteParameter (PolarisedDeformation.pt k _ hP) A) :=
    (e1 _ _ _ _ (e2 _ _ M hM) (e3 D B k A n ρ (p, x) h)).trans (six k A (p, x) h.1)
  have := (B.factor B.repsAll B.circle B.seg B.bridge B.chars B.prerequisites₃ D B.weil k n ρ _ _ h.2.1 (hb _)).2 p x hP M rfl hM s
  rw [e] at this
  exact this

theorem eqn (loc : St_local) (ev : St_ev) (fac : St_fac) (small : St_small) (B : Base D) (six : (fam D B.weil).Six) (cA : Compatibility D) (hA : AutomorphicTensorProduct.Unit A) :
    TemperedInf A ∧ ∃ b μ T C η Λ, Eqn A b μ T C η Λ ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧ (fun v => euler (RamanujanSelberg.q v) (b v)) = localLFactorInv A ∧
      ∀ v s, ratio (euler (RamanujanSelberg.q v) (b v)) s = localLFactorInv A v s / dualLFactorInv A v (1 - s) := by
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A hA
  have c := cA k A _ ρ h
  obtain ⟨b, μ, T, C, η, Λ, hb, -, hc, hz⟩ := (B.laws k (inc k)).equation _ ρ h.2.1
  have key : ∀ v s, euler (RamanujanSelberg.q v) (b v) s = localLFactorInv A v s ∧ conj (euler (RamanujanSelberg.q v) (b v) (conj s)) = dualLFactorInv A v s := fun v s => by
    have hq := ((B.bridge k).1 v).1
    have := fac B.seg B.bridge B.chars B.prerequisites₃ (ptV k v) (finiteParameter (ptV k v) A) (b v) (((small B.prerequisites₃ k A).2 v).2.2 c.temperedFin) (hb v).1
      (fun s => by rw [← hq]; exact count ev B six h hb v _ (ptV k v).max (ptV k v).ov s) s
    rw [← hq] at this
    exact this
  refine ⟨c.temperedInf, b, μ, T, C, η, Λ, ⟨hc, fun e => ?_, fun v => (hb v).1, fun v hv => ?_⟩, hz, funext₂ fun v s => (key v s).1, fun v s => ?_⟩
  · have := hz 0 (by rw [e]; rfl)
    norm_num at this
  · exact (B.factor B.repsAll B.circle B.seg B.bridge B.chars B.prerequisites₃ D B.weil k _ ρ v _ h.2.1 (hb v)).1 _
      (((((loc B.chars B.bridge B.prerequisites₃ k).2 A hA).2 v).2.2.2.2 hv).1) ((B.lawsA k).good _ ρ A h v hv)
  · rw [← (key v s).1, ← (key v (1 - s)).2, map_sub, map_one, ratio]

end LocalLanglandsTheory.Root

namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI cf)

theorem s_root : St_root := fun two gamma arch loc ev fac small cmp div D B six cA => by
  refine ⟨fun k _ A hA => ?_, fun k _ A hA => ?_⟩
  · obtain ⟨ti, b, μ₀, T₀, C₀, η₀, Λ₀, E₀, -, e, hr⟩ := Root.eqn loc ev fac small B six cA hA
    obtain ⟨ae, hl⟩ := (loc B.chars B.bridge B.prerequisites₃ k).2 A hA
    refine ⟨ae.mono fun v h => h.1, ((arch gamma B.prerequisites₃ k).2 A).2.2.2.2, fun μ T C η Λ hc => ?_⟩
    rw [← e] at hc
    have E : Eqn A b μ T C η Λ := ⟨hc, (two k _ _ _ _ _ _ E₀.1 E₀.2.1).1 _ _ _ _ _ hc, E₀.2.2⟩
    obtain rfl := (div k A b μ T C η Λ hA ti E).1
    refine ⟨rfl, fun s => ?_⟩
    have fin := eventually_cofinite.1 ae
    have hS : ∀ v ∉ fin.toFinset, localEpsilonFactor A v = 1 ∧ SphI A v := fun v hv => by
      by_contra c
      exact hv (fin.mem_toFinset.2 c)
    have h := cmp k A b _ T C η Λ hA ti E fin.toFinset hS
    simp only [hr] at h
    obtain ⟨d, -, hd, -⟩ := gamma.1 (shifts A)
    have hC : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.2.1.ne'
    rw [finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ fun v hv => by
      by_contra c
      exact hv (congrFun (hS v c).1 s)]
    exact Root.cancel (a := fun s => η * (C : ℂ) ^ (1 / 2 - s)) (r := fun v s => localLFactorInv A v s / dualLFactorInv A v (1 - s)) fin.toFinset
      (continuous_const.mul ((continuous_const.sub continuous_id).const_cpow (.inl hC))) (fun v => (hl v).1.2.2.1.continuous)
      (Root.ne_of_div hd) (fun v => Root.ne_of_div (hl v).2.1) h s
  · obtain ⟨ti, b, μ, T, C, η, Λ, E, hz, e, -⟩ := Root.eqn loc ev fac small B six cA hA
    obtain rfl := (div k A b μ T C η Λ hA ti E).1
    exact ⟨T, C, η, Λ, e ▸ E.1, hz⟩

end LocalLanglandsTheory
