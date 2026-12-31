import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf oneI)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem s_bridge : St_bridge := by
  intro k _
  refine ⟨fun v => ?_, fun D => ⟨fun g => ?_, fun p x hP v σ m => ?_⟩⟩
  · obtain ⟨-, -, h1, h2⟩ := LocalCoefficients.wlf.weil.phi (ptV k v)
    have e : RamanujanSelberg.q v = ((ptV k v).q : ℝ) := by rw [h2]; rfl
    exact ⟨e, rfl, by rw [e]; exact_mod_cast h1⟩
  · rw [CharactersWithLocalConditions.mem_Gal]
    exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.1 a.2⟩
  · have hv : (∀ a : 𝓞 k, a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom (inc k) a ∈ D.prime p x) ↔ v = (PolarisedDeformation.pt k _ hP).v := by
      constructor
      · intro h
        exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => h a)
      · rintro rfl a
        exact Iff.rfl
    have hg : (∀ a, σ (inc k a) = inc k a) ↔ σ ∈ Gal k := by
      rw [CharactersWithLocalConditions.mem_Gal]
      exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a.1 a.2⟩
    unfold Datum.Weil
    rw [hv, hg]
    refine and_congr_right fun e => ?_
    have hq : GaloisComparison.qq k (D.prime p x) = Ideal.absNorm v.asIdeal := by
      rw [e]; exact (LocalCoefficients.wlf.weil.phi (PolarisedDeformation.pt k _ hP)).2.2.2
    rw [← hq]
    change IsDeg k (D.prime p x) σ m ↔ _
    constructor
    · intro h
      exact ⟨(LocalCoefficients.wlf.weil.mem (PolarisedDeformation.pt k _ hP) σ).2 ⟨m, h⟩, LocalCoefficients.wlf.weil.uniq (PolarisedDeformation.pt k _ hP) σ m h⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨n, hn⟩ := (LocalCoefficients.wlf.weil.mem (PolarisedDeformation.pt k _ hP) σ).1 h
      have : deg k (D.prime p x) σ = n := LocalCoefficients.wlf.weil.uniq (PolarisedDeformation.pt k _ hP) σ n hn
      rw [this]; exact hn

end LocalLanglandsTheory
