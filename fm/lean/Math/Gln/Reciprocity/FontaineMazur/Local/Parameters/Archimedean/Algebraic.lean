import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.ArchimedeanAction
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Irreducible.Main
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Sign.Main

open MeasureTheory Filter FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters

open Arch

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {w r n : ℕ}
  {Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ} {bad : Finset ℕ} {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔}
  {U : K → Matrix (Fin 1) (Fin 1) ℂ} {V : K → Matrix (Fin n) (Fin n) ℂ} {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)}

theorem IsComplete.isAlgebraic_of_tower (sys : IsComplete σ 𝒮) (hT : T.CarriesInfinity) (M : T.Members σ) (conductor : T.LogConductor)
    (hΨ : IsGaussian bad Ψ) (sub : bad ⊆ T.bad) (hU : T.Realises σ (gaussian Ω) 1 Ψ U) (hρ : IsIrreducibleArithmetic ρ w)
    (hV : T.Realises σ ⊤ w (fun g => (ρ g).val.trace) V) (b : Belongs σ 𝒮 w (fun g => (ρ g).val.trace) P) : P.IsAlgebraic σ ρ w := by
  obtain ⟨_, ar⟩ := hρ.isArithmetic
  have places := (frequently_ae_iff.2 hT.volume_ne_zero).mp (sys.ae_exists_chart hT M hΨ hU)
  have key a (ha : a ∈ P.real) k (hk : k ∈ a.1.angles) : -a.2.im = 0 ∧ ∃ a b : ℕ, a + b = w ∧ k = a - b :=
    Infinity.parameter_algebraic conductor (Infinity.isLine (hΨ.toIsArithmetic.mono sub) hU) (ψ' := (U · 0 0)) (by simp) ar
      hρ.isIrreducibleTrace hV (places.mono fun v ⟨real, h, chart, traces⟩ => ⟨real, h, chart, (traces (hV.hasCharacter ar) b).1⟩)
      (k, -a.2.im) (Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map_of_mem _ hk⟩)
  have shift a (ha : a ∈ P.real) : a.2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, k ∈ a.1.angles := by rcases a.1 with _ | _ <;> simp [RealType.angles]
    exact Complex.ext (sys.tempered hΨ ar b a ha) (neg_eq_zero.1 (key a ha k hk).1)
  refine ⟨shift, fun k m => let ⟨a, ha, hk⟩ := Multiset.mem_bind.1 m; (key a ha k hk).2, fun e c hc => ?_⟩
  obtain ⟨t, eq, parity⟩ : ∃ t : ℤ, (P.real.map (·.1.sign)).sum = t ∧ (Odd w → t = 0) := by
    refine Multiset.sum_induction (fun z : ℂ => ∃ t : ℤ, z = t ∧ (Odd w → t = 0)) _
      (fun _ _ ⟨s, a, k⟩ ⟨t, b, l⟩ => ⟨s + t, by simp [a, b], by grind⟩) ⟨0, by simp⟩ (Multiset.forall_mem_map_iff.2 ?_)
    rintro ⟨odd | k, s⟩ m
    · obtain ⟨-, a, b, sum, zero⟩ := key _ m 0 (by simp [RealType.angles])
      exact ⟨if odd then -1 else 1, by simp [RealType.sign], fun ⟨_, _⟩ => by omega⟩
    · exact ⟨0, by simp [RealType.sign]⟩
  rw [eq]
  exact hV.trace_conjugation conductor ar hρ.isIrreducibleTrace parity
    (places.mono fun v ⟨real, _, _, traces⟩ => ⟨real, eq ▸ (traces (hV.hasCharacter ar) b).2 shift⟩) hc

end FontaineMazurTheory.Local.Parameters
