import Gln.GaussianModel.Foundations.Moduli.Invariant.Types
import Gln.GaussianModel.Foundations.Moduli.Tripod.SameLimit

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Invariants Tripod
open Nullstellensatz (Supermodular)
variable {Ω Ω' : Lin} {α β β' ι κ : Type} [Finite α] [Finite β] [Finite β'] [Finite ι] [Finite κ] {q t δ ε : ℝ}

namespace Rough
variable {V : Rough Ω β} {V' : Rough Ω β'} {k : Class Ω}

theorem Valid.zero_le_A (h : V.Valid) (t) : V.zero ≤ V.A t := (h.zero_le t).trans (inf_le_of_left_le inf_le_left)

theorem Valid.top_tens (h : V.Valid) : tens ⊤ (V.A t) ⊔ V.zero.right α = (V.A t).right α := by
  rw [show tens ⊤ (V.A t) = (V.A t).right α by ext; simp, sup_eq_left]; gcongr; exact h.zero_le_A t

theorem exists_built_steps (p : Pattern α) : ∃ n, ∀ {Ω : Lin} {β β' : Type} [Finite β] [Finite β'] {V : Rough Ω β} {V' : Rough Ω β'} (k),
    V.Valid → V'.Valid → V.Built₂ V' k p.t n α (V.steps p) (V'.steps p) := by
  classical
  let Y (s : Finset α) {Ω : Lin} {β : Type} [Finite β] (V : Rough Ω β) : Ω.Sub (α × β) :=
    (V.A p.t).right α ⊓ s.inf fun a => (V.step (p.step a)).comap (.pull (a, ·))
  have (s : Finset α) : ∃ n, ∀ {Ω : Lin} {β β' : Type} [Finite β] [Finite β'] {V : Rough Ω β} {V' : Rough Ω β'} (k),
      V.Valid → V'.Valid → V.Built₂ V' k p.t n α (Y s V) (Y s V') := by
    induction s using Finset.induction with
    | empty => exact ⟨Nat.card α, fun {_ _ _ _ _ V V'} k h h' => by
        simpa only [Y, h.top_tens, h'.top_tens, Finset.inf_empty, inf_top_eq] using Built₂.const (V := V) (V' := V') (t := p.t) (ι := α) k.top⟩
    | insert a s _ ih =>
      obtain ⟨n, ih⟩ := ih
      refine ⟨n + (1 + 1 + 1 + Nat.card α), fun {_ _ _ _ _ V V'} k h h' => ?_⟩
      convert (ih k h h').inf (.comap (.pull fun _ : Unit => a) (((Built₂.step (a := (p.step a).1) (.head _)).inf
        (.step (a := (p.step a).2.1) (.tail _ (.head _)))).inf (.step (a := (p.step a).2.2) (.tail _ (.tail _ (.head _)))))) using 1 <;>
      · ext; simp [Y, step]; tauto
  cases nonempty_fintype α
  refine (this .univ).imp fun n b _ _ _ _ _ V V' k h h' => ?_
  convert b k h h' using 1 <;> ext <;> simp [Y, steps, forall_and, and_comm]

variable [Tensor Ω]

theorem Near.abs_size (h : V.Near δ) (m : t ∈ Icc 0 δ⁻¹) : |exc (V.A t) V.zero / V.unit - t| ≤ δ := by
  have z : 0 ∈ Icc 0 δ⁻¹ := ⟨le_rfl, m.1.trans m.2⟩
  simpa [inf_assoc, inf_eq_left.2 (h.le t), m.1] using h.rk_near t m 0 z 0 z

theorem Near.hasLeg (h : V.Near δ) (m : t ∈ Icc 0 δ⁻¹) (l : δ < t) : V.HasLeg t :=
  ⟨h.toValid, (h.zero_le_A t).lt_of_ne fun e => l.not_ge (by simpa [e, abs_of_nonneg m.1] using h.abs_size m)⟩

structure Approx (V : Rough Ω β) (τ : TripodRankType Ω) (p : Pattern α) (ε : ℝ) : Prop extends V.HasLeg p.t where
  near (K) : dist (V.type p K) (τ p K) ≤ ε

theorem Approx.of_tendsto {I : Type} {l : Filter I} [l.NeBot] {θ : I → TripodRankType Ω} {τ : TripodRankType Ω} {p : Pattern α}
    (t : ∀ K, Tendsto (θ · p K) l (𝓝 (τ p K))) (h : ∀ᶠ i in l, V.Approx (θ i) p ε) : V.Approx τ p ε :=
  ⟨h.exists.choose_spec.1, fun K => le_of_tendsto (tendsto_const_nhds.dist (t K)) (h.mono fun _ h => h.near K)⟩

theorem exists_approx [Tripod.Alike] (p : Pattern α) (e : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃β β' : Type⦄ [Finite β] [Finite β']
    ⦃V : Rough Ω β⦄ ⦃V' : Rough Ω β'⦄, V.Close δ V' → V.Approx V'.type p ε := by
  have t := p.pos
  obtain ⟨n, b⟩ := exists_built_steps p
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt (mul_pos t e) (1 + 2 * Nat.card α)
  obtain ⟨δ', d', a⟩ := Alike.out p.t (n + Nat.card α) η e
  obtain ⟨δ, d, l⟩ := exists_between (lt_min (lt_min d' e) (lt_min t (inv_pos.2 t)))
  simp only [lt_min_iff] at l
  have m : p.t ∈ Icc 0 δ⁻¹ := ⟨t.le, le_inv_of_le_inv₀ d l.2.2.le⟩
  have key {Ω : Lin} [Tensor Ω] {β : Type} [Finite β] {V : Rough Ω β} {R K} (n : V.Near δ) (o : V.In (On R)) (k : On Rᶜ K) :
      |exc (V.steps p ⊓ (K.tens (V.A p.t) ⊔ V.zero.right α)) (V.zero.right α) / V.unit - p.t * V.type p K| ≤ η * Nat.card α := by
    have h := n.hasLeg m l.2.1
    have := h.excess_tripod_lift (h.leg.induce (V.steps p) ⊓ h.leg.lax K)
    rw [h.leg.lift_inf, h.lift_steps, lift_lax] at this
    rw [this, h.type_eq o k, mul_div_right_comm, ← sub_mul, abs_mul, abs_of_nonneg (rk_nonneg _)]
    exact mul_le_mul ((n.abs_size m).trans l.1.2.le) (rk_le_card _) (rk_nonneg _) e.le
  refine ⟨δ, d, fun Ω _ _ β β' _ _ V V' h => ⟨h.left.hasLeg m l.2.1, fun K => ?_⟩⟩
  obtain ⟨R, r, o, o'⟩ := Site.exists_large (h.left.eventually_on.and h.right.eventually_on)
  obtain ⟨g, k⟩ := exists_on_compl r K
  have u := a r o o' (h.mono d l.1.1.le) ((b _ h.left.toValid h.right.toValid).inf (.const k))
  have v := key h.left o k; have w := key h.right o' k
  simp only [type_perm, Real.dist_eq, abs_le] at u v w ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ t <;> linarith

end Rough

variable [Tensor Ω] [Tensor Ω'] {F : SubField Ω} {τ : TripodRankType Ω} {τ' : TripodRankType Ω'} {σ : PartialFieldEmb F Ω'}

namespace TripodRankType

def In (τ : TripodRankType Ω) (F : SubField Ω) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] (p : Pattern α), ∀ ε > 0, ∃ (β : Type) (_ : Finite β) (V : Rough Ω β), V.In F.toClass ∧ V.Approx τ p ε

def Takes (σ : PartialFieldEmb F Ω') (τ : TripodRankType Ω) (τ' : TripodRankType Ω') : Prop := ∀ ⦃α : Type⦄ [Finite α] (p : Pattern α), ∀ ε > 0,
  ∃ (β : Type) (_ : Finite β) (V : Rough Ω β), V.In F.toClass ∧ V.Approx τ p ε ∧ (V.map (σ ·)).Approx τ' p ε

theorem Takes.left (h : Takes σ τ τ') : τ.In F := fun _ _ p ε e => let ⟨_, f, V, m, a, _⟩ := h p ε e; ⟨_, f, V, m, a⟩

theorem Takes.right [Complete Ω] (h : Takes σ τ τ') : τ'.In σ.range := fun _ _ p ε e =>
  let ⟨_, f, _, m, _, a⟩ := h p ε e; ⟨_, f, _, m.map fun _ => σ.range_self, a⟩

theorem Takes.apply_eq (h : Takes σ τ τ') (p : Pattern α) {K} (k : F K) : τ' p (σ K) = τ p K := eq_of_forall_dist_le fun ε e => by
  obtain ⟨_, _, V, m, a, b⟩ := h p _ (half_pos e)
  linarith [dist_triangle_left (τ' p (σ K)) (τ p K) (V.type p K), a.near K, m.type_map p σ k ▸ b.near (σ K)]

namespace In
variable (h : τ.In F) (p : Pattern α)
include h

theorem mono {F'} (l : F ≤ F') : τ.In F' := fun _ _ p ε e => let ⟨_, f, V, m, a⟩ := h p ε e; ⟨_, f, V, m.map (f := id) fun _ x => l x, a⟩

theorem takes : Takes ((SitedFieldEmbedding.id Ω).toPartialFieldEmb F) τ τ := fun _ _ p ε e => let ⟨_, f, V, m, a⟩ := h p ε e; ⟨_, f, V, m, a, a⟩

theorem of_closed {P : (Ω.Sub α → ℝ) → Prop} (c : IsClosed {d | P d})
    (m : ∀ (β : Type) [Finite β] (V : Rough Ω β), V.HasLeg p.t → P (V.type p)) : P (τ p) := by
  choose β _ V _ a using fun n : ℕ => h p (1 / (n + 1)) (by positivity)
  exact c.mem_of_tendsto (tendsto_pi_nhds.2 fun K => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => (a n).near K) tendsto_one_div_add_atTop_nhds_zero_nat) (.of_forall fun n => m _ _ (a n).1)

theorem perm_eq (g K) : τ p (perm g K) = τ p K :=
  h.of_closed p (P := fun d => d _ = d K) (isClosed_eq (by fun_prop) (by fun_prop)) fun _ _ V _ => V.type_perm p g K

theorem supermodular : Supermodular (τ p) 0 1 where
  bot := h.of_closed p (P := fun d => d _ = 0) (isClosed_eq (by fun_prop) (by fun_prop)) fun _ _ _ h => h.supermodular.bot
  add_le X Y := h.of_closed p (P := fun d => d X + d Y ≤ d _ + d _) (isClosed_le (by fun_prop) (by fun_prop)) fun _ _ _ h => h.supermodular.add_le X Y
  ge {X Y} l := h.of_closed p (P := fun d => 0 * (rk Y - rk X) ≤ d Y - d X) (isClosed_le (by fun_prop) (by fun_prop)) fun _ _ _ h => h.supermodular.ge l
  le {X Y} l := h.of_closed p (P := fun d => d Y - d X ≤ 1 * (rk Y - rk X)) (isClosed_le (by fun_prop) (by fun_prop)) fun _ _ _ h => h.supermodular.le l

end In
end TripodRankType

variable {I J : Type} {ι : I → Type} {κ : J → Type} [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] {l : Filter I} {l' : Filter J}
  {U : ∀ i, Rough Ω (ι i)} {V : ∀ i, Rough Ω (κ i)}

variable (l U) in
def TripodRankType.lim : TripodRankType Ω := fun _ _ p K => limUnder l fun i => (U i).type p K

theorem TripodRankType.lim_rescale (h : 0 < q) : TripodRankType.lim l (fun i => (U i).rescale q) = (TripodRankType.lim l U).rescale h := by
  ext; simp only [lim, Rough.type_rescale _ h, rescale]

namespace Tripod.Same
variable [Complete Ω] [Complete Ω']

theorem map_of_in [ByRanks] (h : Same l l' U V) (u : ∀ i, (U i).In F.toClass) (v : ∀ i, (V i).In F.toClass) (σ : PartialFieldEmb F Ω') :
    Same l l' (fun i => (U i).map (σ ·)) fun i => (V i).map (σ ·) := by
  have a {β : Type} [Finite β] {W : Rough Ω β} (w : W.In F.toClass) : (W.map (F.toLin ·)).map (F.incl ·) = W :=
    w.map_congr (f := fun X => F.incl (F.toLin X)) (g := id) fun _ => F.incl_toLin
  have b {β : Type} [Finite β] {W : Rough Ω β} (w : W.In F.toClass) : (W.map (F.toLin ·)).map (σ.toSitedFieldEmbedding ·) = W.map (σ ·) :=
    (congrArg (fun W : Rough Ω β => W.map (σ ·)) (a w) :)
  have := (map_iff (l := l) (l' := l') (U := fun i => (U i).map (F.toLin ·)) (V := fun i => (V i).map (F.toLin ·)) F.incl).trans (map_iff σ.toSitedFieldEmbedding).symm
  simp only [a (u _), a (v _), b (u _), b (v _)] at this
  exact this.1 h

variable [Tripod.Alike] [l.NeBot] [l'.NeBot]

theorem tendsto_type (h : Same l l' U V) (p : Pattern α) (K) : Tendsto (fun i => (U i).type p K) l (𝓝 (TripodRankType.lim l U p K)) := by
  refine tendsto_nhds_limUnder (CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => ?_⟩))
  obtain ⟨δ, d, a⟩ := Rough.exists_approx p (ε := ε / 3) (by positivity)
  obtain ⟨j, c⟩ := (h.symm δ d).curry.exists
  refine ⟨{x | dist x ((V j).type p K) ≤ ε / 3}, c.mono fun i c => (a c.symm).near K, fun x u y v => ?_⟩
  linarith [dist_triangle_right x y ((V j).type p K), u.out, v.out]

theorem approx (h : Same l l' U V) (p : Pattern α) (e : 0 < ε) : ∀ᶠ i in l, (U i).Approx (TripodRankType.lim l' V) p ε :=
  let ⟨δ, d, a⟩ := Rough.exists_approx p e
  (h δ d).curry.mono fun _ c => .of_tendsto (h.symm.tendsto_type p) (c.mono fun _ c => a c)

theorem lim_eq (h : Same l l' U V) : TripodRankType.lim l U = TripodRankType.lim l' V := by
  ext α _ p K
  exact eq_of_forall_dist_le fun ε e => le_of_tendsto ((h.tendsto_type p K).dist tendsto_const_nhds) ((h.approx p e).mono fun _ a => a.near K)

theorem lim_in (h : Same l l U U) (u : ∀ i, (U i).In F.toClass) : (TripodRankType.lim l U).In F := fun _ _ p _ e =>
  let ⟨i, a⟩ := (h.approx p e).exists; ⟨_, _, _, u i, a⟩

theorem takes [ByRanks] (h : Same l l U U) (u : ∀ i, (U i).In F.toClass) (σ : PartialFieldEmb F Ω') :
    TripodRankType.Takes σ (TripodRankType.lim l U) (TripodRankType.lim l fun i => (U i).map (σ ·)) := fun _ _ p _ e =>
  let ⟨i, a⟩ := ((h.approx p e).and ((h.map_of_in u u σ).approx p e)).exists; ⟨_, _, _, u i, a⟩

end Tripod.Same
end GaussianFoundations.Moduli
