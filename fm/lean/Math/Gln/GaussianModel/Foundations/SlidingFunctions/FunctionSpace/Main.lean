import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Continuous
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Dimension
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.AdmissibleMarks
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Shift
import Gln.GaussianModel.Foundations.Statement.SlidingFunctions

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) (M : Coefs ℓ) [Averaging L] [Values T] [Ladder T c M]

instance Tower.space : Space T c M where
  near B := (T.abs_atLevel_sub_coh c M B).imp fun _ h => ⟨h.1, (h.2.and M.eventually_slack).mono fun _ h N p l A f =>
    ⟨_, h.1 N p l A f, (T.atLevel_spec c A p (h.2 N l)).2⟩⟩
  push B h := T.push_integral c B h
  zero := (T.sliding c M).zero_mem
  add := (T.sliding c M).add_mem
  smul a _ := (T.sliding c M).smul_mem a
  translate z _ h := h.translate z
  congr h := h.congr
  exists_continuous {φ} h := by
    suffices ∀ i, ∃ ψ : C(Z, ℝ), φ i =ᵐ[volume] ψ by choose ψ e using this; exact ⟨ψ, e⟩
    refine fun i => exists_continuous_of_translates ((T.sliding c M).map (.proj i)) M.s ?_ ?_ (fun ψ m => ?_) ⟨φ, h, rfl⟩
    · rintro _ ⟨φ, h, rfl⟩; exact ⟨h.1 i, h.2 i⟩
    · rintro _ ⟨φ, h, rfl⟩ z; exact ⟨_, Slide.translate h z, rfl⟩
    · choose φ h e using m
      by_contra n
      exact M.s.not_succ_le_self (T.card_le_of_slide c h fun a z => by_contra fun k => n ⟨a, k, by simpa [← e] using z i⟩)
  finrank_le := by
    let 𝒮 := (T.sliding c M).comap ((ContinuousMap.coeFnLinearMap ℝ).compLeft M.TypeIndex)
    have : Module.rank ℝ 𝒮 ≤ M.s := by
      refine le_of_not_gt fun l => ?_
      obtain ⟨ψ, i⟩ := exists_linearIndependent_of_le_rank (n := M.s + 1) (R := ℝ) (M := 𝒮) (by simpa using l)
      refine M.s.not_succ_le_self (T.card_le_of_slide c (fun k => (ψ k).2) fun a z => funext (Fintype.linearIndependent_iff.1 i a ?_))
      exact Subtype.ext (funext fun τ => DFunLike.coe_injective (volume.eq_of_ae_eq ((z τ).mono fun ζ e => by simpa using e) (map_continuous _) (map_continuous _)))
    have _ := Module.Free.of_divisionRing ℝ 𝒮
    exact ⟨𝒮, Module.rank_lt_aleph0_iff.1 (this.trans_lt Cardinal.natCast_lt_aleph0), Module.finrank_le_of_rank_le this, fun _ => Iff.rfl⟩

theorem Tower.hasCoherence {N : ℕ} (p : 0 < N) : T.HasCoherence c (fun ζ => M.form 0 (T.galois ζ)) N := by
  let A {κ δ} (h : IsNarrow κ δ) : Style M Z := ⟨κ, fun _ => 0, δ, h, measurable_const⟩
  have coh {κ δ} (h : IsNarrow κ δ) : T.coherence c (fun ζ => M.form 0 (T.galois ζ)) N κ δ = T.coh c N (A h) := by simp only [coh, A]
  refine { limits := fun h => ⟨_, coh h ▸ T.tendsto_atLevel c (A h) p, (eventually_ge_atTop _).mono fun n l => (T.atLevel_spec c (A h) p l).1⟩
           pointwise := fun h k => ⟨_, coh h ▸ T.tendsto_atLevel c (A h) p, (eventually_ge_atTop _).mono fun n l =>
             T.tendsto_sq_narrow c (A h) p l (k.mono fun _ k => ⟨k.1, continuousAt_const, k.2⟩) 0⟩
           continuous := fun B h h' b t => ?_
           dense := IsNarrow.dense }
  simp only [coh h, coh (h' _)]
  exact T.tendsto_coh c p ⟨⟨B, b⟩, t.mono fun _ t => ⟨t.1, t.2, .of_forall fun _ => rfl⟩⟩

end GaussianFoundations.SlidingFunctions
