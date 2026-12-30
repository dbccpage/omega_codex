import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.WideRingSubstitution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.StrongRankDescent
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Robustness.Link Summit.Model Summit.Model.Over
open Diagonal.PartialClassEmbedding (groundFn ground_mem fn_ground)
open Weak (termwise termwise_mem spread_mem)
variable {P P₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {Y : X.Over} {𝕋 : Summit.Near.EvenSiteBaseChange Y}
local notation "root" => Diagonal.PartialClassEmbedding.ground

set_option maxHeartbeats 800000 in
theorem exists_grounded_of {op : ℚ → X.k} {T₀ : ShiftRepresentation Y} {T₁ : ShiftRepresentation 𝕋.base.flat} (old : ∀ q, Y.change.j (op q) = T₀.op q) (new : ∀ q, 𝕋.base.flat.change.j (op q) = T₁.op q) :
    ∃ T : ShiftRepresentation 𝕋.base.flat, (∀ q, T.op q ∈ range 𝕋.base.flat.change.j) ∧ Nonempty (Wheel T) := by
  obtain ⟨c, eq⟩ : ∃ c, Robustness.Compare.extend 𝕋 = c := ⟨_, rfl⟩
  have over' s : c.hom (Y.change.hom s) = 𝕋.base.flat.change.hom s := eq ▸ Robustness.Compare.extend_eq s
  have same q : T₁.op q = c.j (T₀.op q) := (emb _ 𝕋.base.flat.F).injective (by rw [← old, ← new, ← c.const, ← Y.change.const, over', Summit.Change.const])
  obtain ⟨T, ground, cut⟩ : ∃ T : ShiftRepresentation 𝕋.base.flat, (∀ q, T.op q ∈ range 𝕋.base.flat.change.j) ∧ ∀ A, T.cut A = c.j (T₀.cut A) :=
    ⟨{ T₁ with diag := c.j.toRingHom.comp T₀.diag, shift := fun t f => by simpa only [same, map_mul] using! congrArg c.j (T₀.shift t f) }, fun q => ⟨_, new q⟩, fun _ => rfl⟩
  obtain ⟨Ψ, agree, mem⟩ := exists_subst T ground
  let w := twice (Z := Y.flat) (Weak.Conversion.toFlat Y)
  have true s : twice c (groundFn Y (Ψ s)) = _ := (twice_ground c over' _).trans (agree s)
  have fn (Z : X.Over) k : Z.fn (Z.const (oddConst Z k)) = Z.embed (od (emb Z.K Z.F k)) := congrArg Z.fn (funext fun _ => (emb_mk fun _ => od k).trans (by simp only [map_oddEmbedding]; rfl))
  refine ⟨T, ground, ⟨⟨T₀, ev.comp (w.toRingHom.comp ((groundFn Y).toRingHom.comp Ψ)), ev.comp ((termwise Y).comp (Y.const.comp (oddConst Y))),
    fun _ => Weak.ev_mem_wide (termwise_mem (Y.const_mem_sec _)), fun a A => ?_, fun {H _ a b D s} m e => ?_, fun {D s u} L m k v => ?_, fun s => congrArg ev ?_, fun k f => .map ?_ ev⟩⟩⟩
  · rw [cut, ← spread_odd, ← eq]; exact twins_spread_ev_termwise (const_mem_sub _ a)
  · obtain ⟨t, k, q : X.self.fn t = _⟩ := mem m
    have := twins_spread_ev_termwise (𝕋 := 𝕋) (a := a) (b := b) (ground_mem Y (e ▸ k))
    rw [termwise, RingHom.comp_apply, fn_spread, fn_ground, q, eq] at this
    exact ⟨_, this, by rw [fn_spread, fn_ground, q, true]⟩
  · simp only [RingHom.comp_apply, termwise, fn_spread]
    suffices Y.fn (Y.const (oddConst Y (T₀.cut (arc L (v + u))))) * groundFn Y (Ψ s) * Y.fn (Y.const (oddConst Y (T₀.cut (arc L v)))) =
      groundFn Y (Ψ s) * Y.fn (Y.const (oddConst Y (T₀.cut (arc L v)))) by simpa only [map_mul] using! congrArg (ev <| w ·) this
    refine (twice c).injective ?_
    simp only [map_mul, true, ← fn_spread, spread_odd, ← cut]
    simpa only [fn] using! T.fn_moves L (ground_mem _ m) k v
  · rw [fn_ground, ← twice_ground (Weak.Conversion.toFlat Y) fun _ => rfl, ← map_ev]
    refine congrArg w ((twice c).injective ((true _).trans ?_))
    rw [root_line, T.fn_ultraPower_map_emb, map_ev, twice_ground c over', fn_ground]
  simp only [RingHom.comp_apply, termwise, spread_odd, fn, map_oddEmbedding]; exact commute_evenEmbedding_oddEmbedding ..

set_option maxHeartbeats 800000 in
theorem exists_grounded (j : UltraPower X₀.k late →ₒ X.k) (𝕋 : Summit.Near.EvenSiteBaseChange X.self) : ∃ T : ShiftRepresentation 𝕋.base.flat,
    (∀ q, T.op q ∈ range 𝕋.base.flat.change.j) ∧ Nonempty (Wheel T) := by
  obtain ⟨S, op, lim⟩ := exists_shifts X₀.k
  have key {P : Type} [Divisors P] {d} {X : Summit.Model P d} (i : X₀.k →ₒ X.k) (Y : X.Over) : ∃ T : ShiftRepresentation Y.power, ∀ q, Y.power.change.j (i (op q)) = T.op q := by
    obtain ⟨T, e⟩ := exists_of_shifts Y ⟨S.Φ, S.nonempty, ((Y.change.j.comp i).toRingHom.comp <| S.κ ·), S.folner⟩
    refine ⟨T, fun q => e ▸ .symm ((UltraPower.mk_eq_mk late).2 ?_)⟩
    exact (tendsto_iff_norm_sub_tendsto_zero.1 (lim q)).congr fun _ => (norm_map (Y.change.j.comp i) _).symm.trans (congrArg norm (map_sub (Y.change.j.comp i) ..))
  obtain ⟨⟨A, first⟩, ⟨B, second⟩, T, third⟩ := And.intro (key (.id _) X₀.self) (And.intro (key (j.comp (UltraPower.diag late)) X.self) (key (j.comp (UltraPower.diag late)) 𝕋.base.full))
  replace first (q) : j (UltraPower.diag late (op q)) = j (A.op q) := congrArg j (first q)
  obtain ⟨ψ, eq, iso, old, -⟩ := B.exists_ground fun q => ⟨_, second q⟩
  refine exists_grounded_of (T₁ := T) (T₀ := ⟨j.toRingHom.toMonoidHom.compAddChar A.op, j.toRingHom.comp A.diag, fun t f => (map_mul j ..).symm.trans ((congrArg j (A.shift t f)).trans (map_mul j ..)),
    ψ, iso.norm_map_of_map_zero (map_zero ψ), old, fun t => X.self.power.change.hom.injective ((eq _).trans ?_)⟩) first third
  change _ = X.self.power.change.hom (od (emb X.k X.F (j (A.op t))))
  rw [map_oddEmbedding, X.self.power.change.const, ← first]
  exact .trans (congrArg B.ψ ((Line.rational X.k X.F ℚ).lift_x _ X.self.power.change t)) ((B.new t).trans (congrArg (od <| emb _ _ ·) (second t).symm))

end FormsAsCovers.Summit.Prime.StrongRankDescent
