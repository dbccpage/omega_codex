import Gln.Motives.Weights.Statement

noncomputable section
namespace Weights.Examples
open Weights.Statement Module

section
variable {k G V U : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

theorem semisimple_iff {ρ : Representation k G V} : ρ.IsSemisimpleRepresentation ↔
    ∀ N : Submodule k V, (∀ σ, ∀ v ∈ N, ρ σ v ∈ N) → ∃ C : Submodule k V, (∀ σ, ∀ v ∈ C, ρ σ v ∈ C) ∧ IsCompl N C := by
  have e (A B : Subrepresentation ρ) : IsCompl A B ↔ IsCompl A.toSubmodule B.toSubmodule := by
    simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff]
    rfl
  refine ⟨fun h N hN => ?_, fun h => ⟨fun A => ?_⟩⟩
  · obtain ⟨C, hC⟩ := h.exists_isCompl ⟨N, hN⟩
    exact ⟨C.1, C.2, (e _ _).1 hC⟩
  · obtain ⟨C, hC, c⟩ := h A.1 A.2
    exact ⟨⟨C, hC⟩, (e _ _).2 c⟩

theorem semisimple_prod {ρ : Representation k G V} {τ : Representation k G U} (h : ρ.IsSemisimpleRepresentation)
    (h' : τ.IsSemisimpleRepresentation) : (ρ.prod τ).IsSemisimpleRepresentation := by
  refine semisimple_iff.2 fun N hN => ?_
  obtain ⟨A, hA, a⟩ := semisimple_iff.1 h (N.comap (.inl k V U)) fun σ v hv => by simpa using hN σ _ hv
  obtain ⟨B, hB, b⟩ := semisimple_iff.1 h' (N.map (.snd k V U)) (by
    rintro σ _ ⟨x, hx, rfl⟩
    exact ⟨_, hN σ x hx, rfl⟩)
  refine ⟨A.prod B, fun σ v hv => ⟨hA σ _ hv.1, hB σ _ hv.2⟩, Submodule.disjoint_def.2 ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 ?_⟩
  · rintro ⟨x, y⟩ n ⟨hx, hy⟩
    obtain rfl := Submodule.disjoint_def.1 b.1 y ⟨_, n, rfl⟩ hy
    rw [Submodule.disjoint_def.1 a.1 x n hx]
    rfl
  · rintro ⟨x, y⟩
    obtain ⟨_, y', ⟨n, hn, rfl⟩, hy, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 b.2 y
    obtain ⟨m, x', hm, hx, e⟩ := Submodule.codisjoint_iff_exists_add_eq.1 a.2 (x - n.1)
    exact ⟨n + (m, 0), (x', y'), N.add_mem hn hm, ⟨hx, hy⟩, by ext <;> simp [add_assoc, e]⟩

variable [TopologicalSpace G] [TopologicalSpace k] [IsTopologicalRing k]

structure Simplifies [FiniteDimensional k V] [FiniteDimensional k U] (τ : Representation k G U)
    (ρ : Representation k G V) : Prop where
  semisimple : τ.IsSemisimpleRepresentation
  continuous : IsContinuous τ
  ker (σ) : ρ σ = 1 → τ σ = 1
  charpoly (σ) : (τ σ).charpoly = (ρ σ).charpoly

omit [IsTopologicalRing k] in
theorem Simplifies.transport [FiniteDimensional k V] [FiniteDimensional k U] {τ : Representation k G U}
    {ρ : Representation k G V} (h : Simplifies τ ρ) : ∃ τ : Representation k G V, Simplifies τ ρ := by
  let e : U ≃ₗ[k] V := .ofFinrankEq _ _ (by
    rw [← (τ 1).charpoly_natDegree, h.charpoly, LinearMap.charpoly_natDegree])
  refine ⟨(e.conjRingEquiv : _ →* _).comp τ, semisimple_iff.2 fun N hN => ?_,
    fun v l => h.continuous (e.symm v) (l ∘ₗ e.toLinearMap), fun σ hσ => ?_,
    fun σ => (e.charpoly_conj (τ σ)).trans (h.charpoly σ)⟩
  · obtain ⟨C, hC, c⟩ := semisimple_iff.1 h.semisimple (N.comap e.toLinearMap) fun σ v hv => by
      simpa using hN σ _ hv
    refine ⟨C.map e.toLinearMap, ?_, ?_⟩
    · rintro σ _ ⟨v, hv, rfl⟩
      exact ⟨_, hC σ v hv, by simp⟩
    · have := (Submodule.orderIsoMapComap e).isCompl c
      rwa [Submodule.orderIsoMapComap_apply, Submodule.map_comap_eq_of_surjective e.surjective] at this
  · rw [MonoidHom.comp_apply, h.ker σ hσ, map_one]

theorem exists_simplifies [Infinite k] [FiniteDimensional k V] (ρ : Representation k G V) (c : IsContinuous ρ) :
    ∃ τ : Representation k G V, Simplifies τ ρ := by
  induction hn : finrank k V using Nat.strong_induction_on generalizing V with | _ n ih =>
  subst hn
  by_cases s : ρ.IsSemisimpleRepresentation
  · exact ⟨ρ, s, c, fun _ => id, fun _ => rfl⟩
  obtain ⟨N, hN, no⟩ := not_forall₂.1 (mt semisimple_iff.2 s)
  have top : N ≠ ⊤ := by rintro rfl; exact no ⟨⊥, by simp, isCompl_top_bot⟩
  have bot : N ≠ ⊥ := by rintro rfl; exact no ⟨⊤, by simp, isCompl_bot_top⟩
  obtain ⟨a, ha⟩ := ih _ (Submodule.finrank_lt top) (ρ.subrepresentation N hN) (fun v l => by
    obtain ⟨l, rfl⟩ := l.exists_extend
    exact c v l) rfl
  obtain ⟨b, hb⟩ := ih (finrank k (V ⧸ N)) (by
      have := N.finrank_quotient_add_finrank
      have := mt Submodule.finrank_eq_zero.1 bot
      omega) (ρ.quotient N hN) (by rintro ⟨v⟩ l; exact c v (l ∘ₗ N.mkQ)) rfl
  refine Simplifies.transport (τ := a.prod b) ⟨semisimple_prod ha.semisimple hb.semisimple, fun v l => ?_,
    fun σ hσ => ?_, fun σ => ?_⟩
  · refine ((ha.continuous v.1 (l ∘ₗ .inl _ _ _)).add (hb.continuous v.2 (l ∘ₗ .inr _ _ _))).congr fun σ => ?_
    simp [← map_add]
  · have h1 := ha.ker σ (by ext; simp [hσ])
    have h2 := hb.ker σ (by ext; simp [hσ])
    exact LinearMap.ext fun v => by simp [h1, h2]
  · refine (LinearMap.charpoly_prodMap (a σ) (b σ)).trans (Polynomial.funext fun t => ?_)
    simp only [ha.charpoly, hb.charpoly, Polynomial.eval_mul, LinearMap.eval_charpoly]
    rw [LinearMap.det_eq_det_mul_det N (algebraMap k _ t - ρ σ) fun v hv => N.sub_mem (N.smul_mem t hv) (hN σ v hv)]
    congr 2
    ext
    rfl
end

theorem exists_semisimple {ℓ d : ℕ} [Fact ℓ.Prime] {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    {Q : Place K → Polynomial M} {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) :
    ∃ τ : Reps ℓ K M d, IsSystem Q τ ∧ ∀ ι, (τ ι).IsSemisimpleRepresentation := by
  choose τ s using fun ι => exists_simplifies (ρ ι) (h.galois ι).continuous
  exact ⟨τ, ⟨fun ι => ⟨(s ι).continuous, (h.galois ι).unramified.mono fun _ u σ hσ => (s ι).ker σ (u σ hσ)⟩,
    fun ι => (h.charpoly ι).mono fun _ c σ hσ => ((s ι).charpoly σ).trans (c σ hσ), h.small⟩,
    fun ι => (s ι).semisimple⟩

end Weights.Examples
