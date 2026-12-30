import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximation.Strong
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticesCocompact

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

theorem exists_compact_of_denseRange' {Λ A H : Type*} [Group Λ] [Group A] [Group H] [TopologicalSpace A] [TopologicalSpace H] [IsTopologicalGroup A]
    [IsTopologicalGroup H] {f : Λ →* A} {g : Λ →* H} [IsLattice (f.prod g)] (d : DenseRange f) {V} (h : V ∈ 𝓝 (1 : A)) :
    ∃ C, IsCompact C ∧ ∀ a b, ∃ γ, f γ * a ∈ V ∧ g γ * b ∈ C := by
  obtain ⟨_, _, k, k', co⟩ := IsLattice.cocompact₂ f g
  obtain ⟨C, k, co⟩ := exists_compact_of_denseRange (f := g) d k' k (fun s g => (co g s).imp fun _ => .symm) h
  exact ⟨C, k, fun g s => (co s g).imp fun _ => .symm⟩

theorem denseRange_units {B A : Type*} [DivisionRing B] [Ring A] [Nontrivial A] [TopologicalSpace A] [IsOpenUnits A] {φ : B →+* A} (d : DenseRange φ) :
    DenseRange (Units.map φ.toMonoidHom) := (d.preimage IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap).mono <| by
  exact fun u ⟨a, e⟩ => ⟨.mk0 a fun z => u.ne_zero (by rw [← e, z, map_zero]), Units.ext e⟩

namespace SplitPrime

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {p : ℕ} [Fact p.Prime] (P : SplitPrime B p)

theorem denseRange_toG : DenseRange P.toG :=
  (Prod.fst_surjective.denseRange.comp (DirectFactor.snd.denseRange P.diag) continuous_fst).mono <| by rintro _ ⟨p, rfl⟩; exact ⟨p.1, (mul_one _).symm⟩

theorem denseRange_toSL : DenseRange P.toSL := Γ.denseRange_of_mat P.denseRange_mat fun _ => rfl
theorem denseRange_unitMat : DenseRange P.unitMat := denseRange_units P.denseRange_mat

theorem exists_compact_G {V} (h : V ∈ 𝓝 1) : ∃ C, IsCompact C ∧ ∀ g s, ∃ γ, P.toG γ * g ∈ C ∧ P.toSL γ * s ∈ V :=
  have ⟨_, _, k, k', co⟩ := P.cocompact
  exists_compact_of_denseRange P.denseRange_toSL k k' co h

theorem exists_compact_SL {V} (h : V ∈ 𝓝 1) : ∃ C, IsCompact C ∧ ∀ g s, ∃ γ, P.toG γ * g ∈ V ∧ P.toSL γ * s ∈ C :=
  exists_compact_of_denseRange' P.denseRange_toG h

end SplitPrime

variable [Datum]

def lamFactor (i : Fin 2) : DirectFactor AllPlacesGroup SL(n, ℚ_[ℓ]) := .trans .snd (.eval i)

theorem Γ.denseRange_toG_toSL (i) : DenseRange fun γ => (toG γ, toSL γ i) := by
  obtain ⟨j, h⟩ := exists_ne i
  have s : Surjective fun x : AllPlacesGroup => (x.1, x.2 i) := fun x => ⟨(x.1, fun _ => x.2), rfl⟩
  refine (s.denseRange.comp ((lamFactor j).denseRange diag) (by fun_prop)).mono ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨p.1, by simp [lamFactor, DirectFactor.trans, DirectFactor.snd, DirectFactor.eval, h.symm]⟩

theorem Γ.denseRange_toG : DenseRange toG := Prod.fst_surjective.denseRange.comp (denseRange_toG_toSL 0) continuous_fst

theorem Split.denseRange {K : Type} [NontriviallyNormedField K] (s : Split D' Scal K) :
    DenseRange fun p : Γ × SL(n, K) => (Γ.toG p.1 * s.sl p.2, Γ.toSL p.1) := by
  simpa [directFactor, DirectFactor.trans, DirectFactor.fst] using (DirectFactor.fst.trans s.directFactor).denseRange Γ.diag

theorem Γ.denseRange_toSL : DenseRange toSL :=
  (Prod.snd_surjective.denseRange.comp (realSplit D' lams (Classical.arbitrary _)).denseRange continuous_snd).mono <| by
    rintro _ ⟨p, rfl⟩; exact ⟨p.1, rfl⟩

theorem denseRange_unitMat : DenseRange unitMat :=
  have := SteinbergRankThree.isOpenUnits_pi fun _ : Fin 2 => Mat ℚ_[ℓ]
  flipGL_involutive.surjective.denseRange.comp (ContinuousMulEquiv.piUnits.surjective.denseRange.comp
    (denseRange_units (φ := RingHom.pi matL) denseRange_matL) (map_continuous ContinuousMulEquiv.piUnits)) continuous_flipGL

theorem Γ.exists_compact_G {V : Set LocalSL} (h : V ∈ 𝓝 1) : ∃ C : Set G, IsCompact C ∧ ∀ g s, ∃ γ, toG γ * g ∈ C ∧ toSL γ * s ∈ V :=
  have ⟨_, _, k, k', co⟩ := Γ.cocompact
  exists_compact_of_denseRange denseRange_toSL k k' co h

theorem Γ.exists_compact_SL {V : Set G} (h : V ∈ 𝓝 1) : ∃ C : Set LocalSL, IsCompact C ∧ ∀ g s, ∃ γ, toG γ * g ∈ V ∧ toSL γ * s ∈ C :=
  exists_compact_of_denseRange' denseRange_toG h

end SteinbergForms
