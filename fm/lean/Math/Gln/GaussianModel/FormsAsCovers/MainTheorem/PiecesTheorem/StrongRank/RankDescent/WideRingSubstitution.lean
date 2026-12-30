import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostIsomorphicModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.GroundSectionSubstitution
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.NearlyFixed

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Robustness.Link Summit.Model Summit.Model.Over
open Diagonal.PartialClassEmbedding (groundFn ground_mem fn_ground)
open Weak (termwise termwise_mem spread_mem)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {𝕋 : Summit.Near.EvenSiteBaseChange Y} {H : (convex P).Convex}

local notation "root" => Diagonal.PartialClassEmbedding.ground

variable (X) in
noncomputable abbrev onLines : Proper X.self X.line.self Prod.fst := .ground (ρ := Prod.fst) X.toLine _

theorem twins_spread_ev_termwise [Fact (X.IsBig H)] {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : ActsAsWideSection a b 𝕋 (Weak.spread (Robustness.Compare.extend 𝕋) s) (ev (termwise Y s)) :=
  ⟨spread_mem _ Robustness.Compare.extend_eq m, Weak.ev_mem_wide (termwise_mem m), fun A => Robustness.Compare.act_spread A m⟩

structure Wheel (T : ShiftRepresentation 𝕋.base.flat) where
  old : ShiftRepresentation Y
  ring : X.line.self.Ring →+* Y.flat.Fn
  part : Y.K →+* Y.flat.Fn
  part_mem (c) : part c ∈ Y.wideSec 0
  share {H : (convex P).Convex} [Fact (X.IsBig H.1)] (a : Deg H) (A) : ActsAsWideSection a a 𝕋 (𝕋.base.flat.const (oddConst _ (T.cut A))) (part (old.cut A))
  twin {H : (convex P).Convex} [Fact (X.IsBig H.1)] {a b : Deg H} {D s} : s ∈ X.line.self.all.sec D → (D ⟨·, 0⟩) = (b - a).1 →
    ∃ t, ActsAsWideSection a b 𝕋 t (ring s) ∧ 𝕋.base.flat.fn t = T.fn (𝕋.base.flat.line.fn (root _ s))
  moves {D s w} (L) : s ∈ X.line.self.all.sec D → HasSlopes D w → ∀ v, part (old.cut (arc L (v + w))) * ring s * part (old.cut (arc L v)) = ring s * part (old.cut (arc L v))
  raise (s) : ring ((onLines X).ring s) = ev (ev (Y.flat.fn (root Y.flat s)))
  commute (c) (f : Y.flat.Fn) : Commute (ev (ev f)) (part c)

theorem exists_op (X : Summit.Model P d) : ∃ op : ℚ → X.k, ∀ Y : X.Over, ∃ T : ShiftRepresentation Y.power, ∀ q, Y.power.change.j (op q) = T.op q := by
  obtain ⟨S, op, lim⟩ := exists_shifts X.k
  refine ⟨op, fun Y => ?_⟩
  obtain ⟨T, e⟩ := exists_of_shifts Y ⟨S.Φ, S.nonempty, (Y.change.j.toRingHom.comp <| S.κ ·), S.folner⟩
  refine ⟨T, fun q => e ▸ .symm ((UltraPower.mk_eq_mk late).2 ?_)⟩
  exact (tendsto_iff_norm_sub_tendsto_zero.1 (lim q)).congr fun _ => (norm_map Y.change.j _).symm.trans (congrArg norm (map_sub Y.change.j ..))

section

variable {Z : X.Over} (c : Summit.Change Y.K Y.F Z.K Z.F)

noncomputable def twice : Y.Fn →ₒ Z.Fn := UltraPower.map late (UltraPower.map late c.hom)

theorem fn_spread (s) : Z.fn (Weak.spread c s) = twice c (Y.fn s) := (UltraPower.map_mk ..).symm

theorem twice_mk (a) : twice c (mk₂ a) = mk₂ (c.hom <| a ·) := by simp only [twice, mk₂_apply, UltraPower.map_mk]

theorem spread_odd (k) : Weak.spread c (Y.const (oddConst Y k)) = Z.const (oddConst Z (c.j k)) := funext fun _ => by
  change UltraPower.map late c.hom (emb (UltraPower Y.K late) _ (.mk late fun _ => od k)) = emb (UltraPower Z.K late) (UltraPower Z.F late) (.mk late fun _ => od (c.j k))
  simp only [emb_mk, UltraPower.map_mk, c.const, map_oddEmbedding c.j]

theorem twice_ground (e : ∀ s, c.hom (Y.change.hom s) = Z.change.hom s) : ∀ f, twice c (groundFn Y f) = groundFn Z f :=
  Robustness.Link.mk₂_surjective.forall.2 fun _ => by simp only [twice, groundFn, mk₂_apply, UltraPower.map_mk, e]

end

theorem root_line (s) : root Y.line ((onLines X).ring s) = fun n => UltraPower.map late (emb Y.F (Line.rational Y.K Y.F ℚ).G) (root Y s n) := funext fun n => by
  obtain ⟨a, e⟩ := UltraPower.mk_surjective late (s n)
  change UltraPower.map _ _ (UltraPower.map _ _ (UltraPower.map _ _ (s n))) = UltraPower.map _ _ (UltraPower.map _ _ (s n))
  simp only [← e, UltraPower.map_mk]
  exact congrArg _ (funext fun k => (Line.rational X.k X.F ℚ).lift_hom_emb _ Y.change (a k))

set_option maxHeartbeats 800000 in
theorem exists_wheel_of {op : ℚ → X.k} {T₀ : ShiftRepresentation Y} {T₁ : ShiftRepresentation 𝕋.base.flat} (old : ∀ q, Y.change.j (op q) = T₀.op q) (new : ∀ q, 𝕋.base.flat.change.j (op q) = T₁.op q) :
    ∃ T : ShiftRepresentation 𝕋.base.flat, Nonempty (Wheel T) := by
  obtain ⟨c, eq⟩ : ∃ c, Robustness.Compare.extend 𝕋 = c := ⟨_, rfl⟩
  have over' s : c.hom (Y.change.hom s) = 𝕋.base.flat.change.hom s := eq ▸ Robustness.Compare.extend_eq s
  have same q : T₁.op q = c.j (T₀.op q) := (emb _ 𝕋.base.flat.F).injective (by rw [← old, ← new, ← c.const, ← Y.change.const, over', Summit.Change.const])
  obtain ⟨T, ground, cut⟩ : ∃ T : ShiftRepresentation 𝕋.base.flat, (∀ q, T.op q ∈ range 𝕋.base.flat.change.j) ∧ ∀ A, T.cut A = c.j (T₀.cut A) :=
    ⟨{ T₁ with diag := c.j.toRingHom.comp T₀.diag, shift := fun t f => by simpa only [same, map_mul] using! congrArg c.j (T₀.shift t f) }, fun q => ⟨_, new q⟩, fun _ => rfl⟩
  obtain ⟨Ψ, agree, mem⟩ := exists_subst T ground
  let w := twice (Z := Y.flat) (Weak.Conversion.toFlat Y)
  have true s : twice c (groundFn Y (Ψ s)) = _ := (twice_ground c over' _).trans (agree s)
  have fn (Z : X.Over) k : Z.fn (Z.const (oddConst Z k)) = Z.embed (od (emb Z.K Z.F k)) := congrArg Z.fn (funext fun _ => (emb_mk fun _ => od k).trans (by simp only [map_oddEmbedding]; rfl))
  refine ⟨T, ⟨⟨T₀, ev.comp (w.toRingHom.comp ((groundFn Y).toRingHom.comp Ψ)), ev.comp ((termwise Y).comp (Y.const.comp (oddConst Y))),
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

theorem exists_wheel (𝕋 : Summit.Near.EvenSiteBaseChange Y.power) : ∃ T : ShiftRepresentation 𝕋.base.flat, Nonempty (Wheel T) :=
  let ⟨_, h⟩ := exists_op X; exists_wheel_of (h Y).choose_spec (h 𝕋.base.full).choose_spec

end FormsAsCovers.Summit.Prime.StrongRankDescent
