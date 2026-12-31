import Gln.GaussianModel.SteinbergForms.Crossing.ModelClasses
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.BasisTerms
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.RationalSpecialPoints
import Gln.GaussianModel.SteinbergForms.Minors.Main
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import Gln.GaussianModel.SteinbergRankThree.Congruence.BaseFields

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {a : Ideles.Place F → ℂ} {φ : (Full D)ˣ → ℂ}

variable (C φ) in
structure Setup where
  E : Lin
  [tensor : Tensor E]
  [complete : Complete E]
  [rich : IsRich E]
  𝔰 : Scope C E
  hasSpecialPoints : 𝔰.HasRationalSpecialPoints
  part : RankTwoForms.IsPart 𝔰.incl.range
  countable : 𝔰.patterns.Countable
  separates : C.Separates 𝔰.patterns
  finitary : ∀ p ∈ 𝔰.patterns, ∃ S : Set Site, S.Finite ∧ p.In (On S)
  𝓜 : Model 𝔰
  {S : O.Stretch}
  {𝔊 : GroundField S (hyperfilter ℕ)}
  {X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point}
  modelCompatible : Model.IsLimitOfLamination 𝓜 𝔊 X
  apt : Minors.IsApt C X
  generates : X.Generates
  [smooth : 𝓜.S.Smooth]
  N : ℕ
  pos : N ≠ 0
  e : Smoothing N φ
  T : Cosets C N
  sees : T.Sees e
  B : Basis 𝓜 e.e
  cut : Fibres.Cut B
  small : ∀ k, ∀ g ∈ (B.y k).cell.supp, (∀ h ∈ steady N, LeafGroup.conj (Full.toAddr h) g ∈ 𝓜.S.nhd) ∧ ∀ s ∈ T.set, LeafGroup.conj (Full.toAddr s.1.2) g ∈ 𝓜.S.nhd

attribute [instance] Setup.tensor Setup.complete Setup.rich Setup.smooth

theorem IsForm.nonempty_setup (f : IsForm a φ) (abs : LanglandsGroupTheory.IsAbsolute C.N) (fin : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) : Nonempty (Setup C φ) := by
  obtain ⟨E, _, _, _, 𝔰, hasSpecialPoints, part, countable, separates, finitary, -⟩ := C.exists_hasSpecialPoints 
    ⟨Empty, inferInstance, fun _ => Unit, inferInstance, nofun, nofun, rfl⟩ Set.countable_empty nofun
  obtain ⟨S⟩ : Nonempty O.Stretch := inferInstance
  obtain ⟨𝔊, X, 𝓜, join, kept, -, generates, apt, ⟨modelCompatible⟩⟩ := 𝔰.exists_model (T := S) part countable separates Nat.hyperfilter_le_atTop (S.countable_stretchRankTests C.N)
    (Q := fun 𝔊 F => ∀ X : SteinbergForms.Variety 𝔊.K 𝔾 Lam.Point, X.toFrames = F → 𝔊.AbsoluteConstantsInExtension → SteinbergRankThree.KeepsRanks (fun A => 𝔊.point A) (S.stretchRankTests C.N) → Minors.IsApt C X)
    (Minors.eventually_isApt (C := C))
  replace apt := apt X rfl join kept
  have := Variety.Smooth.of_scalars apt.scalars
  have := modelCompatible.like.smooth
  obtain ⟨N, pos, level⟩ := f.level
  obtain ⟨T⟩ := nonempty_cosets (C := C) pos
  obtain ⟨e, ⟨_, finite, eq⟩, sees⟩ := f.exists_smoothing pos level ((realFactor.keeps_extend _ modelCompatible.keeps).measurePreserving realFactor.isCompact_rotations _)
    (T.finite.image (·.1.2))
  obtain ⟨B, small, ⟨cut⟩⟩ := Fibres.exists_cut abs fin e.integrable e.symm (eq ▸ apt.finiteRank modelCompatible finite) part ((eventually_conj_mem (N := N) 𝓜.S.nhd_mem).and
    (T.finite.eventually_all.2 fun s _ => (LeafGroup.continuous_conj₂.comp (.prodMk_right (Full.toAddr s.1.2))).tendsto' 1 1 (map_one _) 𝓜.S.nhd_mem))
  exact ⟨{
    E, 𝔰, hasSpecialPoints, part, countable, separates, finitary, 𝓜, modelCompatible, apt, generates, N, pos, e, T, B, cut
    sees := Set.forall_mem_image.1 sees
    small }⟩

theorem eventually_labels : ∀ᶠ C in trueCovers O, ∃ Λ : LanglandsGroupTheory.Labels C.N F, Λ.IsTrue (RayClassTheory.primeDiv O.W CM.baseFieldEmbedding₂) ∧ Λ.group = weil C :=
  (eventually_trueCovers (LanglandsGroupTheory.hasClassFields_ground O.codes CM.baseFieldEmbedding₂).eventually_codes).mono fun C ⟨_, _, t, le⟩ =>
    ⟨_, LanglandsGroupTheory.Labels.isTrue_ofArtin (C.isTrue _) t le, rfl⟩

end SteinbergForms.Crossing
