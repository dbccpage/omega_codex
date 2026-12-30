import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.WideRingSubstitution

noncomputable section
namespace FormsAsCovers.Summit.Prime.StrongRankDescent
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Robustness.Link Summit.Model Summit.Model.Over

variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀}

set_option maxHeartbeats 800000 in
theorem exists_wheel_self (j : UltraPower X₀.k late →ₒ X.k) (𝕋 : Summit.Near.EvenSiteBaseChange X.self) : ∃ T : ShiftRepresentation 𝕋.base.flat, Nonempty (Wheel T) := by
  obtain ⟨S, op, lim⟩ := exists_shifts X₀.k
  have key {P : Type} [Divisors P] {d} {X : Summit.Model P d} (i : X₀.k →ₒ X.k) (Y : X.Over) : ∃ T : ShiftRepresentation Y.power, ∀ q, Y.power.change.j (i (op q)) = T.op q := by
    obtain ⟨T, e⟩ := exists_of_shifts Y ⟨S.Φ, S.nonempty, ((Y.change.j.comp i).toRingHom.comp <| S.κ ·), S.folner⟩
    refine ⟨T, fun q => e ▸ .symm ((UltraPower.mk_eq_mk late).2 ?_)⟩
    exact (tendsto_iff_norm_sub_tendsto_zero.1 (lim q)).congr fun _ => (norm_map (Y.change.j.comp i) _).symm.trans (congrArg norm (map_sub (Y.change.j.comp i) ..))
  obtain ⟨⟨A, first⟩, ⟨B, second⟩, T, third⟩ := And.intro (key (.id _) X₀.self) (And.intro (key (j.comp (UltraPower.diag late)) X.self) (key (j.comp (UltraPower.diag late)) 𝕋.base.full))
  replace first (q) : j (UltraPower.diag late (op q)) = j (A.op q) := congrArg j (first q)
  obtain ⟨ψ, eq, iso, old, -⟩ := B.exists_ground fun q => ⟨_, second q⟩
  refine exists_wheel_of (T₁ := T) (T₀ := ⟨j.toRingHom.toMonoidHom.compAddChar A.op, j.toRingHom.comp A.diag, fun t f => (map_mul j ..).symm.trans ((congrArg j (A.shift t f)).trans (map_mul j ..)),
    ψ, iso.norm_map_of_map_zero (map_zero ψ), old, fun t => X.self.power.change.hom.injective ((eq _).trans ?_)⟩) first third
  change _ = X.self.power.change.hom (od (emb X.k X.F (j (A.op t))))
  rw [map_oddEmbedding, X.self.power.change.const, ← first]
  exact .trans (congrArg B.ψ ((Line.rational X.k X.F ℚ).lift_x _ X.self.power.change t)) ((B.new t).trans (congrArg (od <| emb _ _ ·) (second t).symm))

end FormsAsCovers.Summit.Prime.StrongRankDescent
