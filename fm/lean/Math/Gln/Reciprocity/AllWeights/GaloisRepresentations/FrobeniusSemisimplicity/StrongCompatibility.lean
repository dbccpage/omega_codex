import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Statement
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.SemisimpleMatrices
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main

open NumberField IsDedekindDomain FontaineMazurTheory.Automorphy.CMFields

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

theorem frobeniusSemisimple_map_complex {x : WeilDeligneTheory.Pt} {E : Type} [Field E] [CharZero E] {r : ℕ} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r} (h : V.IsFrobeniusSemisimple) (σ : E →+* ℂ) : (V.map σ).IsFrobeniusSemisimple :=
  fun g no => IsSemisimple.map (h g no) σ

def Exactness : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), GaloisAwayFromEll.IsCompatible i σ ρ P →
    ∃ w, LocalGlobalCompatibility.IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w

theorem strongCompatibility_of (one : FrobeniusSemisimplicity) (exact : Exactness) : StrongCompatibility := by
  intro F _ i ℓ _ σ r ρ P g c v
  obtain ⟨w, e⟩ := exact F i ℓ σ r ρ P c
  obtain ⟨-, -, -, -, ⟨pos, -⟩, -⟩ := c
  have par V (hV : IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V) : WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) P :=
    hV.elim (fun k => (e.away v k.1).2 V k.2) fun k => (e.above v k.1).2 V k.2
  have fss V (hV : IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V) := frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV F v) (one F i ℓ r ρ pos g v V hV) σ.toRingHom
  obtain ⟨V, hV⟩ : ∃ V, IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V :=
    (em _).elim (fun k => (e.above v k).1.imp fun _ h => .inr ⟨k, h⟩) fun k => (e.away v k).1.imp fun _ h => .inl ⟨k, h⟩
  exact ⟨⟨V, hV⟩, ⟨_, fss V hV, par V hV⟩, fun V U hV hU eq =>
    (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.inj (WeilDeligneTheory.ptV F v) r _ _).2 (fss V hV) hU ((par V hV).trans eq.symm)⟩

theorem strongIndependence_of (one : FrobeniusSemisimplicity) (exact : Exactness) : StrongIndependence := by
  intro F _ i ℓ ℓ₁ _ _ σ σ₁ r ρ ρ₁ P g g₁ c c₁ v V V₁ hV hV₁
  obtain ⟨w, e⟩ := exact F i ℓ₁ σ₁ r ρ₁ P c₁
  obtain ⟨-, -, -, -, ⟨pos, -⟩, -⟩ := c₁
  exact (strongCompatibility_of one exact F i ℓ σ r ρ P g c v).2.2 V _ hV (frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV F v) (one F i ℓ₁ r ρ₁ pos g₁ v V₁ hV₁) _)
    (hV₁.elim (fun k => (e.away v k.1).2 V₁ k.2) fun k => (e.above v k.1).2 V₁ k.2)

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
