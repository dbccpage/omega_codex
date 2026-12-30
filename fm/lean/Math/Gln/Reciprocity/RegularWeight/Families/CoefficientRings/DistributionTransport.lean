import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs

noncomputable section
namespace Classicality
namespace DistributionModuleTransport
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {B B' : Type} [CommRing B] [CommRing B'] (e : B ≃+* B')

theorem mem_span_pow {c y : B} {k : ℕ} (h : y ∈ Ideal.span {c} ^ k) : e y ∈ Ideal.span {e c} ^ k := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
  rw [← map_pow]; exact map_dvd e h

theorem map_mem_span_singleton_map {c y : B} (h : y ∈ Ideal.span {c}) : e y ∈ Ideal.span {e c} := by
  rw [Ideal.mem_span_singleton] at h ⊢; exact map_dvd e h

theorem limSum {J : Type} {c : B} {g : J → B} {x : B} (h : IsLimSum (Ideal.span {c}) g x) :
    IsLimSum (Ideal.span {e c}) (fun j => e (g j)) (e x) := by
  intro k
  obtain ⟨S, hS, hx⟩ := h k
  refine ⟨S, fun j hj => mem_span_pow e (hS j hj), ?_⟩
  have := mem_span_pow e hx
  rwa [map_sub, map_sum] at this

theorem limSum_symm {J : Type} {c : B} {g : J → B} {x : B'}
    (h : IsLimSum (Ideal.span {e c}) (fun j => e (g j)) x) : IsLimSum (Ideal.span {c}) g (e.symm x) := by
  have := limSum e.symm h
  simpa using this

theorem haus {c : B} (h : IsHausdorff (Ideal.span {c}) B) : IsHausdorff (Ideal.span {e c}) B' := by
  refine ⟨fun x hx => ?_⟩
  have : e.symm x = 0 := by
    refine IsHausdorff.haus h _ fun n => ?_
    have hn := hx n
    rw [SModEq.sub_mem, sub_zero, smul_top_pow] at hn ⊢
    simpa using mem_span_pow e.symm hn
  simpa using congrArg e this

theorem prec {c : B} (h : IsPrecomplete (Ideal.span {c}) B) : IsPrecomplete (Ideal.span {e c}) B' := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨L, hL⟩ := IsPrecomplete.prec h (f := fun n => e.symm (f n)) fun {m n} hmn => by
    have := hf hmn
    rw [SModEq.sub_mem, smul_top_pow] at this ⊢
    simpa [map_sub] using mem_span_pow e.symm this
  refine ⟨e L, fun n => ?_⟩
  have := hL n
  rw [SModEq.sub_mem, smul_top_pow] at this ⊢
  simpa [map_sub] using mem_span_pow e this

theorem adic {c : B} (h : IsAdicComplete (Ideal.span {c}) B) : IsAdicComplete (Ideal.span {e c}) B' :=
  { toIsHausdorff := haus e h.toIsHausdorff, toIsPrecomplete := prec e h.toIsPrecomplete }

theorem nsum_span_map_comm {J : Type} {c : B} [IsHausdorff (Ideal.span {c}) B] (g : J → B) :
    adicSum₂ (Ideal.span {e c}) (fun j => e (g j)) = e (adicSum₂ (Ideal.span {c}) g) := by
  by_cases hx : ∃ x, IsLimSum (Ideal.span {c}) g x
  · obtain ⟨x, hx⟩ := hx
    have h1 : ∃ y, IsLimSum (Ideal.span {e c}) (fun j => e (g j)) y := ⟨_, limSum e hx⟩
    unfold adicSum₂
    rw [dif_pos h1, dif_pos ⟨x, hx⟩]
    have a1 := limSum_symm e h1.choose_spec
    have a2 := Exists.choose_spec (⟨x, hx⟩ : ∃ x, IsLimSum (Ideal.span {c}) g x)
    exact e.symm_apply_eq.mp (a1.unique a2)
  · have h1 : ¬ ∃ y, IsLimSum (Ideal.span {e c}) (fun j => e (g j)) y :=
      fun ⟨y, hy⟩ => hx ⟨_, limSum_symm e hy⟩
    unfold adicSum₂
    rw [dif_neg h1, dif_neg hx, map_zero]

theorem mem_map_iff {I : Ideal B} {y : B} : e y ∈ I.map (e : B →+* B') ↔ y ∈ I := by
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap]; simp
end

section
variable {B B' : Type} [CommRing B] [CommRing B'] (e : B ≃+* B') {A : Type} [CommRing A] [Algebra A B]
  [Algebra A B'] (hA : ∀ a, e (algebraMap A B a) = algebraMap A B' a)
include hA

theorem ker {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {J : Type} {deg : J → ℕ} {K : Δ → J → J → B}
    (h : Ker A Δ ϖ 𝔪 B J deg K) : Ker A Δ ϖ 𝔪 B' J deg (fun δ j l => e (K δ j l)) := by
  have hc : algebraMap A B' ϖ = e (algebraMap A B ϖ) := (hA ϖ).symm
  refine ⟨h.lev, ?_, h.mem, fun i => ?_, fun δ j l => ?_, fun j l => ?_, fun δ δ' j l => ?_⟩
  · rw [hc]; exact adic e h.cpl
  · have := h.fin i
    have heq : (𝔪 ^ i).map (algebraMap A B') = ((𝔪 ^ i).map (algebraMap A B)).map (e : B →+* B') := by
      rw [Ideal.map_map]; congr 1; ext a; simp [hA]
    exact Finite.of_equiv _ (Ideal.quotientEquiv _ _ e heq).toEquiv
  · rw [hc, ← map_pow]; exact map_mem_span_singleton_map e (h.wt δ j l)
  · obtain ⟨h1, h2⟩ := h.one j l
    exact ⟨fun hjl => by rw [h1 hjl, map_one], fun hjl => by rw [h2 hjl, map_zero]⟩
  · rw [hc]; simpa [map_mul] using limSum e (h.mul δ δ' j l)

def lin : B ≃ₗ[A] B' := (AlgEquiv.ofRingEquiv (f := e) hA).toLinearEquiv

theorem lin_apply (y : B) : lin e hA y = e y := rfl

theorem isDistributionModule_transport {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {J : Type} {deg : J → ℕ} {K : Δ → J → J → B}
    {M : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)} (hK : Ker A Δ ϖ 𝔪 B J deg K) (h : IsDistributionModule ϖ 𝔪 deg K M ε) :
    IsDistributionModule ϖ 𝔪 deg (fun δ j l => e (K δ j l)) M (ε.trans (LinearEquiv.piCongrRight fun _ => lin e hA)) := by
  have hc : algebraMap A B' ϖ = e (algebraMap A B ϖ) := (hA ϖ).symm
  have : IsHausdorff (Ideal.span {algebraMap A B ϖ}) B := hK.cpl.toIsHausdorff
  refine ⟨fun δ x j => ?_, fun i x => ?_⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, lin_apply, pair, hc]
    rw [h.act δ x j, pair, ← nsum_span_map_comm e]
    simp only [map_mul]
  · rw [h.fil i x]
    refine forall_congr' fun j => ?_
    simp only [LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply, lin_apply]
    have heq : Ideal.span {algebraMap A B' ϖ ^ (i - deg j)} ⊔ (𝔪 ^ i).map (algebraMap A B') =
        (Ideal.span {algebraMap A B ϖ ^ (i - deg j)} ⊔ (𝔪 ^ i).map (algebraMap A B)).map (e : B →+* B') := by
      rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_map]
      congr 2
      · simp [hA]
      · ext a; simp [hA]
    rw [heq, mem_map_iff]
end

theorem repr {B B' : Type} [CommRing B] [CommRing B'] (e : B ≃+* B') {J P β : Type} {c : B} {ev : J → P → B}
    {ev' : J → P → B'} {a : P → P} {W : P → β → β → B} {W' : P → β → β → B'} {K : J × β → J × β → B}
    (hev : ∀ j p, ev' j p = e (ev j p)) (hW : ∀ p b b', W' p b b' = e (W p b b')) (h : Repr c ev a W K) :
    Repr (e c) ev' a W' (fun x y => e (K x y)) := by
  intro p j b b'
  simpa [hev, hW, map_mul] using limSum e (h p j b b')

end DistributionModuleTransport
end Classicality
