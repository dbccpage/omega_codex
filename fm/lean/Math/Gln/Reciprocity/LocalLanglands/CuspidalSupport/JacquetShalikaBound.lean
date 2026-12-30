import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions

open NumberField Filter Matrix Topology
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsTheory.Small
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf isobaricSupport localComponentClass sat tens)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence (SmP)
theorem rec_P (h : SupercuspidalCorrespondenceExists) (x : Pt) {s : GQ} (hP) (ho) (hs : s ∈ Gal x.k) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι x.v)) (g : ρ.Good) :
    rec' (⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ : Pt) ι ρ = resP x ⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ s (rec' x ι ρ) := by
  have fix : ∀ a : x.k, (a : Qb) = s a := fun a => (CharactersWithLocalConditions.mem_Gal.1 hs a a.2).symm
  have := (LocalCoefficients.recs h).2 x ⟨x.k, x.fd, x.v, s • x.P, hP, ho⟩ s (RingEquiv.refl x.K) rfl continuous_id
    (fun a => ⟨a, fix a, rfl⟩) (fun b => ⟨b, fix b⟩) ι ρ g
  rw [this]
  congr 2
theorem jacquetShalika_bound_finiteParameter (U : LocalLanglandsCorrespondence.UnitaryCuspidalParameters) (Z : SupercuspidalCorrespondenceExists) (x : Pt) {A : Isob x.k} (u : AutomorphicTensorProduct.Unit A) : SmP (finiteParameter x A) := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  haveI : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨a, b⟩ := LocalCoefficients.wlf.weil.mv (ptV k v) ⟨k, fd, v, P, m, ov⟩ le_rfl ov
  generalize mv _ _ = s at a b
  obtain rfl : P = _ := b
  intro c hc
  obtain ⟨π, hπ, h⟩ := Multiset.mem_bind.1 hc
  have e := rec_P Z (ptV k v) m ov a _ (CuspFormLocalComponents₂.loc_good π.f v)
  obtain ⟨d, hd, h'⟩ := Multiset.mem_bind.1 (Multiset.mem_of_le e.le h)
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 h'
  exact (U Z k π v (u π hπ)).1 d hd
theorem at_pt (x : Pt) (A : Isob x.k) : x = PolarisedDeformation.pt x.k x.P x.max ∧ finiteParameterCharacter A x.P = boundedParameterCharacter x (finiteParameter x A) ∧
    (TemperedFin A → ∀ a ∈ finiteParameter x A, a.2 = 0) := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  have e : (WeilDeligneTheory.ptP k fd P m).v = v := IsDedekindDomain.HeightOneSpectrum.ext ov
  subst e
  exact ⟨rfl, funext fun σ => funext fun c => dif_pos m, fun h => h P m⟩
end LocalLanglandsTheory.Small
theorem LocalLanglandsTheory.s_small : LocalLanglandsTheory.St_small := fun K k _ A =>
  ⟨fun u P hP => Small.jacquetShalika_bound_finiteParameter K.uniP K.supercuspidalCorrespondence₅ (PolarisedDeformation.pt k P hP) u, fun v => Small.at_pt (WeilDeligneTheory.ptV k v) A⟩
