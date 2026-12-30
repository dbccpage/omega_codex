import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.TwoFrames
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.SingleSiteAutomorphism
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.BoundedValues
import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Defs

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Gauss Function ValuedField Orbits Cells HugePrime
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] Acts.op

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} (Φ : HugePrime Q W)
  {M : Width τ} (Y : Frame W (.N τ)) (C : Frame W M) {ι κ : Type} [Finite ι] [Finite κ] {A : Set Site}

structure Rig where
  both : Frame W ((Width.N τ).mul M)
  kron : Kron Y.toActs C.toActs both.toActs
  sites_both : both.sites = Y.sites ∪ C.sites
  disjoint : Disjoint Y.chart.sites C.chart.sites
  rat {a : ∀ i, Matrix (Fin (Width.N τ i) × Fin (M i)) (Fin (Width.N τ i) × Fin (M i)) Fld} : Adic.Admissible a →
    (both.act fun i => ((a i).map datum.emb).reindex finProdFinEquiv finProdFinEquiv) = (W.wide datum.emb).act ((Y.chart.tens C.chart disjoint).kernel a)
  b : Φ.Star.Map Unit Unit
  (sites room : Set Site)
  finite : sites.Finite
  countable : room.Countable
  le : Y.sites ⊆ sites
  on_b : (On sites).HasMap b
  bounded : Φ.bounded b.graph
  stairs : Stairs (fun s => Φ.baseUltrapowerEmb (Y.deep Unit (1 - s))) (b.act (ball 0))
  ball_le : ball 1 ≤ b.act (ball 0)
  divisor {S : Set Site} {p : RayPrime} : S.Countable → room ⊆ S → 5 ≤ Real.log (p : ℕ) → Φ.Divisor S p b

theorem exists_rig [Q.Saturated] [Q.Interpolation] [HasCopies L] [Φ.Bounds] (c : A.Countable) (l : C.sites ⊆ A) (d : Disjoint A Y.sites) :
    ∃ r : Rig Φ Y C, Disjoint A r.sites := by
  have d' : Disjoint Y.chart.sites C.chart.sites := Finset.disjoint_coe.1 (d.mono_left l).symm
  obtain ⟨B, s, rat, k⟩ := Far.exists_tens Y C d'
  have lies (s) : On Y.sites (Y.deep Unit s) := (Y.on_op _ _ (IsOper.jet .zero _).block).preimage (Class.bot _)
  have neutral (s) : Neutral (Y.deep Unit s) := by
    rw [Acts.deep, Acts.cut_eq]
    exact (Y.neutral_op _ _ ((IsOper.cut _).entries ((Width.Linear.short (Q := .N τ)).mul _))).preimage (Class.bot _)
  have bot (t : ℝ) (h : t < 0) : Y.deep Unit (1 - t) = ⊥ := bot_unique ((deep_anti (by linarith)).trans deep_one.le)
  have top : Y.deep Unit (1 - 1) = ⊤ := by rw [sub_self, deep_zero]
  obtain ⟨S, cS, -, ⟨β⟩⟩ := Bounds.generator (Φ := Φ) (C := fun s => Y.deep Unit (1 - s)) 0 (fun _ _ l => deep_anti (by linarith))
    (fun _ => ⟨neutral _, lies _⟩) bot top c Y.finite.countable d
  obtain ⟨V, -, i, o⟩ := exists_infinite_off (c.union Y.finite.countable)
  obtain ⟨t, m⟩ := i.nonempty
  have off := Set.disjoint_right.1 o m
  obtain ⟨Ξ, n, o, p, h⟩ := Φ.exists_merge (X := fun _ : Unit => (β.map 0).graph) (fun _ => β.bounded 0) Y.finite.countable fun m => off (.inr m)
  obtain ⟨T, -, cT, oT⟩ := On.exists_countable o
  obtain ⟨ξ, rfl⟩ := exists_unit_of_isPacking p
  let u := mapUnit Φ.baseUltrapowerEmb.toHom ξ
  have g : Φ.diag (Φ.old ξ.1.graph) = u.1.graph := Hom.map_graph Φ.baseUltrapowerEmb.toHom
  have e : turn (Φ.diag (Φ.old ξ.1.graph)) (β.map 0).graph = (u.1 * (β.map 0 * u⁻¹.1)).graph := by rw [g, turn_graph, each_unit, each_unit]; rfl
  have ball (ξ t) : (mapUnit Φ.baseUltrapowerEmb.toHom ξ).1.act (ball t) = ball t := by
    rw [act_ball, show (mapUnit Φ.baseUltrapowerEmb.toHom ξ).1.act _ = _ from (act_baseUltrapowerEmb _).antisymm <| by
      simpa [← act_mul, ← Hom.onMap_mul] using act_mono (Φ.baseUltrapowerEmb.onMap ξ.1) (act_baseUltrapowerEmb ξ⁻¹.1)]; simp
  have st : Stairs (fun s => Φ.baseUltrapowerEmb (Y.deep Unit (1 - s))) ((u.1 * (β.map 0 * u⁻¹.1)).act (ValuedField.ball 0)) := fun t => by
    have fix := image_each (S := Y.sitesᶜ) (show On _ _ from g ▸ Φ.baseUltrapowerEmb.on o) (bijective_unit u) (X := Φ.baseUltrapowerEmb (Y.deep Unit (1 - t)))
      (by rw [compl_compl]; exact Φ.baseUltrapowerEmb.on (lies _))
    rw [each_unit] at fix
    have := (β.staircase (u := 0) t (by simp)).imp (act_mono u.1) (act_mono u.1)
    rw [act_inf (bijective_unit u).1, act_sup, act_sub, ← baseUltrapowerEmb_apply, fix, ball] at this
    rwa [act_mul, act_mul, show u⁻¹.1.act _ = _ from ball ξ⁻¹ 0]
  have bd : Φ.bounded.HasMap u.1 := show Φ.bounded _ from g ▸ Φ.bounded_diag_baseSubspace _
  exact ⟨⟨B, ⟨k⟩, s, d', rat, _, insert t Y.sites, S ∪ Y.sites ∪ T, Y.finite.insert t, (cS.union Y.finite.countable).union cT, by simp, show On _ _ from e ▸ h (),
    bd.comp (Class.HasMap.comp (β.bounded 0) (hasMap_inv bd)), st, by simpa [deep_zero] using (st 1).1, fun c l p' =>
      (turn_integral n p (On.mono oT (by grind)) c e).2 (β.divisor c (by grind) (fun _ => On.mono (lies _) (by grind)) bot top (by simp) (by simpa [β.least_eq]))⟩,
    Set.disjoint_insert_right.2 ⟨fun m => off (.inl m), d⟩⟩

variable {Φ Y C} (x : Scene Φ)

structure Copies (a : Φ.Star.Map ι κ) (g : x.F.K.Map ι κ) : Prop where
  mem : x.σ.field.HasMap a
  eq : x.σ.emb.onMap a = g

variable {x}

theorem Copies.graph {a : Φ.Star.Map ι κ} {g} (h : Copies x a g) : g.graph = x.σ.emb a.graph := h.eq ▸ x.σ.emb.graph_onMap h.mem

theorem Copies.on {a : Φ.Star.Map ι κ} {g} (h : Copies x a g) (o : (On A).HasMap a) : (On A).HasMap g := show On _ _ from h.graph ▸ x.σ.emb.on h.mem o

theorem Copies.act {a : Φ.Star.Map ι ι} {g} (h : Copies x a g) : SameBallImagePresentation x.σ.emb.toPartialRankEmbedding (a.act (ball 0)) (g.act (ball 0)) := h.eq ▸ mod_act h.mem

theorem copies_of_graph_eq_value {X} {a : Φ.Star.Map ι κ} {g : x.F.K.Map ι κ} (h : x.σ.IsLimitRepresentation X) (e : a.graph = Φ.named X) (k : g.graph = value x.F X) : Copies x a g :=
  have m : x.σ.field a.graph := e ▸ h.mem; ⟨m, Lin.Map.graph_injective (by rw [x.σ.emb.graph_onMap m, e, k]; exact h.eq)⟩

theorem copies_baseUltrapowerEmb_onMap {f : L.Map ι κ} {g : x.F.K.Map ι κ} (h : x.σ.IsLimitRepresentation fun _ => f.graph) (k : g.graph = value x.F fun _ => f.graph) :
    Copies x (Φ.baseUltrapowerEmb.onMap f) g := copies_of_graph_eq_value h (Hom.map_graph _).symm k

namespace Rig
variable (r : Rig Φ Y C)

variable (x) in
structure AuxiliaryBasisMemField : Prop where
  b : x.σ.field r.b.graph
  cut (s : ℚ) : x.σ.IsLimitRepresentation fun _ => (Y.cut Unit s).graph

theorem eventually_auxiliaryBasisMemField : ∀ᶠ x in scenes Φ, r.AuxiliaryBasisMemField x := by
  filter_upwards [eventually_field ⟨_, r.finite, r.on_b⟩, eventually_countable_forall.2 fun s : ℚ =>
    eventually_names_of_finite_support (A := fun _ => (Y.cut Unit s).graph) Y.finite fun _ => Y.on_op _ _ (IsOper.jet .zero _).block] with x a b using ⟨a, b⟩

variable {r} (n : r.AuxiliaryBasisMemField x) {𝒴 : Ordinary x.F.low x.F.Integral x.F.K} (y : x.F.IsLimit (fun _ => Y) 𝒴)
include n y

theorem AuxiliaryBasisMemField.copies_cut (s : ℚ) : Copies x (Φ.baseUltrapowerEmb.onMap (Y.cut Unit s)) (𝒴.cut Unit s) := copies_baseUltrapowerEmb_onMap (n.cut s) (y.oper (.jet .zero _))

theorem AuxiliaryBasisMemField.exists_basis : ∃ b : (x.F.K.Map Unit Unit)ˣ, Copies x r.b b.1 ∧ Stairs (fun s => 𝒴.deep Unit (1 - s)) (b.1.act (ball 0)) := by
  obtain ⟨b, e⟩ := exists_unit (x.σ.emb.onMap_bijective n.b (bijective_of_act r.ball_le))
  have c : Copies x r.b b.1 := ⟨n.b, e.symm⟩
  refine ⟨b, c, fun t => ?_⟩
  have k := n.copies_cut y (1 - t)
  have s : SameBallImagePresentation x.σ.emb.toPartialRankEmbedding (sub (Φ.baseUltrapowerEmb (Y.deep Unit (1 - t)))) (sub (𝒴.deep Unit (1 - t))) := by
    have := SameBallImagePresentation.sub (σ := x.σ.emb.toPartialRankEmbedding) (k.mem.preimage (Class.bot _))
    rw [x.σ.emb.map_preimage k.mem (Class.bot _), k.eq] at this
    simpa [Acts.deep] using this
  exact (r.stairs t).imp ((s.inf (.ball _)).mono c.act x.σ.valued) (c.act.mono (s.sup (.ball _)) x.σ.valued)

end Rig
end RankTwoForms.Integers.Series.Smooth
