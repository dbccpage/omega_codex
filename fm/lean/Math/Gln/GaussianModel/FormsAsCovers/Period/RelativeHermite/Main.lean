import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.Main

namespace FormsAsCovers.Period.Relative

open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory FormsAsCovers.Close FormsAsCovers.Close.Span FormsAsCovers.Close.Hermite
open GaussianFoundations.Ideles (Place DegOne)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Y₀ Z : Flow} {N : Integers.Cover Θ Z}
  {Λ : Labels N F} {Fr : DegOne F → flow Λ} (eq : Equipped L) (abs : IsAbsolute N) (c : IsChebotarev Fr) (R : Recurrence F) (S : Finset (Place F))
  (π₀ : (flow Λ).Hom Y₀) (lie : Y₀.Lie) {H : Subgroup (flow Λ)} (le : Hermite.ker π₀ ≤ H)

include eq abs c lie le

theorem exists_flow (d : ℕ) : ∃ (Y : Flow) (π : (flow Λ).Hom Y), Y.Lie ∧ Hermite.ker π ≤ Hermite.ker π₀ ∧
    ∀ (ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ) f, R.Holds Fr f → (∀ h, ρ h = 1 → ∀ σ, f (h * σ) = f σ) →
      (∀ 𝔭 ∉ S, Unramified 𝔭 (kernel f)) → ∃ g, f = g ∘ π := by
  obtain ⟨_, q, l, h⟩ := exists_ker_le_on eq abs c R S ((Hermite.eventually_le π₀ lie).mono fun _ h => h.trans le) d
  obtain ⟨Y, π, l, a, b⟩ := Hermite.exists_lie ((Hermite.eventually_le π₀ lie).and (Hermite.eventually_le q l))
  refine ⟨Y, π, l, a, fun ρ f m rank un => exists_comp (b.trans ?_)⟩
  have e : kernel f = kernel fun z => (f z : ℂ) := by ext; simp [mem_kernel]
  rw [e] at un ⊢
  exact h _ (holds_iff.1 m) ⟨ρ, fun g e σ => congrArg _ (rank g e σ)⟩ un

theorem exists_flow_of_lie (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Lie.IsLie G] :
    ∃ (Y : Flow) (π : (flow Λ).Hom Y), Y.Lie ∧ Hermite.ker π ≤ Hermite.ker π₀ ∧
      ∀ (ρ : H →ₜ* G) f, R.Holds Fr f → (∀ h, ρ h = 1 → ∀ σ, f (h * σ) = f σ) → (∀ 𝔭 ∉ S, Unramified 𝔭 (kernel f)) → ∃ g, f = g ∘ π := by
  obtain ⟨d, τ, cont, unit, inj⟩ := Lie.exists_faithful G
  let σ : G →ₜ* Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨τ.codRestrict _ fun g => Matrix.mem_unitaryGroup_iff.2 (by simp [unit, ← map_mul]), cont.subtype_mk _⟩
  obtain ⟨Y, π, l, a, h⟩ := exists_flow eq abs c R S π₀ lie le d
  exact ⟨Y, π, l, a, fun ρ f m rank => h (σ.comp ρ) f m fun g e => rank g (inj ((congrArg Subtype.val e).trans τ.map_one.symm))⟩

end FormsAsCovers.Period.Relative
