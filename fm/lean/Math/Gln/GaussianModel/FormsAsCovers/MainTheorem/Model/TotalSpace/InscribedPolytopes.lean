import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare

namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph Filter

namespace Counted
variable {P : Type} {d : ℕ} [Meets d P] (W : Counted P)
  (dense : ∃ s : Set W.E, s.Countable ∧ ∀ ψ, ∀ ε > 0, ∃ χ ∈ s, ∀ p, |W.val p χ - W.val p ψ| ≤ ε * majorant p)
include dense

theorem eventually_dense : ∀ᶠ A in W.models, ∀ {Δ}, IsPolytope Δ → ∀ ε > 0, ∃ n Q, IsPolytope Q ∧ ∀ p, |Q (A.model.val n p) - Δ (W.val p)| ≤ ε * majorant p := by
  obtain ⟨t, count, dense⟩ := dense
  filter_upwards [(eventually_countable_ball count).2 fun ψ _ => W.eventually_mem ψ] with A has
  rintro _ ⟨s, ne, rfl⟩ ε pos
  choose χ m near using (dense · ε pos)
  obtain ⟨n, mem⟩ := (s.eventually_all.2 fun ψ _ => has _ (m ψ)).exists
  refine ⟨n, fun G => s.attach.sup' ne.attach fun ψ => G ⟨_, mem _ ψ.2⟩, .fun_finsetSup' _ fun _ _ => by fun_prop, fun p => ?_⟩
  change |s.attach.sup' ne.attach (W.val p <| χ ·.1) - s.sup' ne (W.val p)| ≤ _
  simp only [abs_sub_le_iff, sub_le_iff_le_add, Finset.sup'_le_iff]
  exact ⟨fun ψ _ => by linarith [(abs_le.1 (near ψ p)).2, Finset.le_sup' (W.val p) ψ.2],
    fun ψ i => by linarith [(abs_le.1 (near ψ p)).1, Finset.le_sup' (fun ψ : s => W.val p (χ ψ.1)) (s.mem_attach ⟨ψ, i⟩)]⟩

theorem eventually_inscribes (h : ∀ {D : P → ℝ}, IsConvex D → ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, Δ (W.val p) - ε * majorant p ≤ D p ∧ D p ≤ Δ (W.val p) + ε * weak p) :
    ∀ᶠ A in W.models, A.model.NearlyContainsPolytopes := (W.eventually_dense dense).mono fun A k D c ε pos => by
  obtain ⟨Δ, q, l⟩ := h c _ (half_pos pos)
  refine (k q _ (half_pos pos)).imp fun n => .imp fun Q => .imp_right fun near p => ?_
  have := abs_le.1 (near p)
  exact ⟨by linarith [l p], show _ ≤ _ + ε * weak p by nlinarith [l p, le_weak p]⟩

end Counted

open NumberField in
theorem Total.eventually_inscribes {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
    {𝓖 : Grand.Setting L n} {𝓗 S} (T : Total 𝓖 𝓗 S) : ∀ᶠ A in T.counted.models, A.model.NearlyContainsPolytopes :=
  T.counted.eventually_inscribes T.exists_dense fun c ε p => let ⟨_, q, l⟩ := T.places.inscribes c ε p
    ⟨_, q.comp (Total.exponent 𝓖 𝓗 S), fun x => by simpa only [show (T.val x).comp (Total.exponent 𝓖 𝓗 S) = _ from AddMonoidHom.ext (T.val_exponent x)] using l x⟩

end FormsAsCovers.Summit
