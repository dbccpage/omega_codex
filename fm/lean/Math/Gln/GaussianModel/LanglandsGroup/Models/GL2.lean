import Gln.GaussianModel.LanglandsGroup.Models.NumberFieldDatum
import Gln.GaussianModel.LanglandsGroup.Models.MatrixModel
import Gln.GaussianModel.RankTwo.Main

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Maass Maass.HardSubspace₂ RayClassTheory Automorphic

theorem _root_.LanglandsGroupTheory.Worlds.settlesOver : ∀ D, SettlesOver D := forall_settlesOver settles fun τ L₀ _ W G B swaps readings sep => by
  obtain ⟨Θ, gives⟩ := B.exists_gives
  obtain ⟨L₁, _, φ, keeps, _⟩ := GaussianFoundations.Large.exists_large G.Θ.primes swaps
  obtain ⟨O, old, div⟩ := (gives.map φ).exists_over (G.map φ)
  obtain ⟨L, _, ψ, k, large, Q, q, e⟩ := O.exists_square
  let χ := ψ.comp φ
  obtain ⟨i, -⟩ := (constants L).incl.exists_lift (χ.toFieldEmbedding.comp (constants L₀).incl) (by
    simp only [Galois.SubField.range_incl]; exact fun _ _ X => χ.neutral_iff.2 ((constants L₀).incl_mem X))
  have hard : HardSubspaces (constants L₀) := Separating.hardSubspaces sep (hasPackings le_rfl) (halves W.rat)
  have strong : Hybrid.Strong (constants L₀).lin := Hybrid.strong_of_separating sep (hasPackings le_rfl) (halves W.rat)
  have := Motives.ChargedBitReadingsExist.emb χ.toEmb χ.map_perm χ.neutral_iff.2 readings
  have : Nonempty ((Θ.map φ.weak).map ψ.weak).Over := ⟨Q.O⟩
  refine ⟨L, _, large, χ, k.comp keeps, fun f n d => ?_⟩
  obtain ⟨F, θ, c, same⟩ := Forms.exists_form n d
  obtain ⟨Z, N, P, _, h, e⟩ := (correlates_traces ((G.map φ).map ψ) Q.O (e ▸ congr(($old).map ψ.weak)) (e ▸ congr(fun 𝔭 => ψ.div ($div 𝔭))) c same
    (fun tight _ phase => geometry ((W.map φ).map ψ) Q q (fun p => by rw [((gives.map φ).map ψ).primes_eq (W := (W.map φ).map ψ)])
      (fun A => (hard A).map (·.map i)) (strong.map i) tight phase) (tight_eigenvalue f)).rep
  obtain ⟨ρ, c, t⟩ := isChar_iff.1 h
  exact ⟨Z, N, P, ⟨ρ, c⟩, e.mono fun _ => (t _).trans⟩

end RankTwoForms

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Integers Maass Automorphic RayClassTheory

variable {L : Lin} [World L] {F : Type} [Field F] [NumberField F]

def HasTraces (Θ : Integers.Theta L) (f : RankTwoForms.Statement.Eigenform F) : Prop :=
  ∃ (τ : Scale) (W : AllFields τ L) (Γ : Ground W) (emb : F →+* Motives.Qbar), Γ.Θ = Θ ∧ IsTrace Γ.Θ (primeDiv W emb) 2 (f.α + f.β)

theorem Equipped.reaches_traces [large : Integers.Large L] (h : Equipped L) (f : RankTwoForms.Statement.Eigenform F) : Reaches L fun _ _ Θ => HasTraces Θ f := by
  obtain ⟨O, copy⟩ := h.exists_origin large.swaps
  obtain ⟨g, normal, same⟩ := Forms.exists_normalised f
  obtain ⟨M, le, -, k⟩ := Worlds.datum_induction O.codes
    (P := fun F _ _ _ N => ∀ g : RankTwoForms.Statement.Eigenform F, Normalised g → g.level ∣ N → Reaches O.L fun _ _ Θ => HasTraces Θ g)
    (fun D B g normal d => by
      obtain ⟨L', _, _, φ, -, k⟩ := Worlds.settlesOver D O.codes B O.swaps O.readings O.separating
      obtain ⟨Z, N, P, ρ, e⟩ := k g normal d
      exact (hasCopy_ext φ).inherits.reaches (reaches_self (Θ := (O.codes.map φ).Θ)
        ⟨_, _, O.codes.map φ, D.emb, rfl, Z, N, P, fun u => (ρ u).1.trace, isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩, e⟩))
    F (Classical.arbitrary _) g.level_ne_bot
  simpa only [HasTraces, same] using copy.inherits.reaches (k g normal (Ideal.dvd_iff_le.2 le))

end LanglandsGroupTheory
