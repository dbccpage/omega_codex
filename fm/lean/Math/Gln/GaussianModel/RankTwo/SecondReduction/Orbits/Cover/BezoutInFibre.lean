import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.JetPreservation

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Lattices Planes Filter Topology Finset RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)
open Angle (Jordan tile node jordan_tile jordan_univ volume_tile)
open MeasureTheory (volume)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Far W} [F.Principal] {α 𝔸 κ : Type} [Finite κ]
  {s : Set Angle} {t ε ε' M V c σ : ℝ} {d : ℕ} (A : F.Pt → F.K.Sub Unit) (g : G)

def onLeaf (w : α → F.I → Qbar) (θ : Adele) (k : α) : F.K.Sub Unit := A (F.dir (g * slide θ) (w k))

namespace Chart
variable [Countable F.I] (P : F.Chart)

theorem mem_arc_sup {a Y} (h : a ∈ F.integralSequences) (l : Jordan s) (z : 0 ≤ ε) (o : P.high.res.Stable Y) {y} :
    y ∈ P.arc a s ε κ ⊔ Y.pow κ ↔ P.toZ κ y ∈ P.zeros a s ε ⊔ P.high.res.coeffsIn Y := by
  have q := isMonic_arc h l z
  rw [toZ_eq, ← Acts.mem_cond_iff _ o q, cond_eq_sup _ o q, Lin.Sub.mem_sup, Lin.Sub.mem_sup]
  refine ⟨fun ⟨x, a, y, b, e⟩ => ⟨_, Lin.Map.mem_preimage.1 a, _, Acts.oper_mem _ P.isOper_Φ o b, by rw [← e, map_add]⟩, fun ⟨x, a, y, b, e⟩ =>
    ⟨P.high.res.oper κ κ P.Ψ x, ?_, _, Acts.oper_mem _ P.isOper_Ψ o b, by rw [← map_add, e, ← toU_emb, ← toZ_eq, toU_toZ]⟩⟩
  rwa [P.mem_arc h l z, toZ_Ψ, Acts.emb_mem_ideal _ q]

variable (κ ε d) in
def outer (o : 𝔸 → F.I → Qbar) (S : Finset 𝔸) (turn : FldInt) (r : ℕ) : F.K.Res.Sub κ := S.inf fun a => P.arc (o a) (tile d r) ε κ ⊔
  (ValuedField.red (onLeaf A g o (node d r) a) ⊓ ValuedField.red (onLeaf A g o (node d r + turn) a)).pow κ

variable (α 𝔸 ε M d) in
structure ArcOrbitConfiguration where
  x : ℕ → Row α P.low
  w : ℕ → α → F.I → Qbar
  D : ℕ → α →₀ ℝ
  o : 𝔸 → F.I → Qbar
  S : Finset 𝔸
  turn : FldInt
  order : ℝ
  collision (r : ℕ) : P.Collision (w r) (D r) (onLeaf A g (w r) (node d r)) (x r)
  thin (r) : Thin ε (D r)
  int (a : 𝔸) : o a ∈ F.integralSequences
  apart : ∀ a ∈ S, F.Apart (o a) 0
  order_mem : order ∈ Set.Icc 0 ε
  mass_le (r) : mass (D r) + 2 * (#S * order) ≤ M

variable {A g P} in
theorem ArcOrbitConfiguration.le (p : P.ArcOrbitConfiguration α 𝔸 ε M d A g) (r) : mass (p.D r) ≤ M := le_trans (le_add_of_nonneg_right (by have := p.order_mem.1; positivity)) (p.mass_le r)

variable {A g P} (κ) in
abbrev ArcOrbitConfiguration.fibre (p : P.ArcOrbitConfiguration α 𝔸 ε M d A g) (r : ℕ) : F.K.Res.Sub κ := ValuedField.red ((p.x r).relations κ (onLeaf A g (p.w r) (node d r)) (p.D r))

variable (ε M V c d) in
def Bound : Prop := ∀ {α 𝔸 : Type} (p : P.ArcOrbitConfiguration α 𝔸 ε M d A g) (n : ℕ), M + 1 ≤ n → exc (P.high.res.polys (Fin n) V)
  ((range d).inf fun r => (p.fibre _ r ⊔ P.arc 0 (tile d r) n _) ⊓ P.outer _ p.order d A g p.o p.S p.turn r) ≤ c

variable {A g} (off : ∀ z, On P.low.sitesᶜ (A z))
include off

theorem eventually_bound (z : 0 ≤ V) (h : P.RankLe A g V M c ε) : ∀ᶠ d in atTop, P.Bound ε M V c d A g := by
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨Angle.tendsto_mesh, .of_forall Angle.mesh_pos⟩).eventually h, eventually_gt_atTop 0] with d h pos α 𝔸 p n fit
  let cell (a) (r N : ℕ) (m) : F.Cell := ⟨a, F.arc (node d r + N * p.turn) (tile d r), node d r + N * p.turn, 1 / d, m⟩
  have step (r N : ℕ) := isArc (F := F) (node d r + N * p.turn) (@jordan_tile d r)
  have fine {a r} (l : r ∈ range d) (N) {m} (i : a ∈ F.integralSequences) (k : m ∈ Set.Icc 0 ε) : (cell a r N m).Fine ε (Angle.mesh d) :=
    ⟨i, F.density_tile _ (mem_range.1 l), k, .of_forall fun i j => RayPrime.norm_of_mem_arc fun _ m => by
      simpa only [cell, Angle.coe_add, Angle.coe_natCast_mul, Angle.coe_int, smul_zero, add_zero] using Angle.norm_sub_node pos m⟩
  have key := h (Fin n) ((range d).sigma fun r => (p.D r).support.disjSum (p.S ×ˢ range 2))
    (fun i => i.2.elim (fun k => cell (p.w i.1 k) i.1 0 (p.D i.1 k)) fun a => cell (p.o a.1) i.1 a.2 p.order)
    (by rintro ⟨r, k | a⟩ m; exacts [fine (mem_sigma.1 m).1 _ ((p.collision r).int k) (p.thin r k), fine (mem_sigma.1 m).1 _ (p.int _) p.order_mem]) (by
      rw [sum_sigma]
      refine (sum_le_card_nsmul _ _ (M * (1 / d)) fun r _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (p.mass_le r) (by positivity))).trans_eq (by simp; field_simp)
      simp [cell, ← sum_mul, mass]; ring)
  refine le_trans ?_ ((Lin.Map.excess_preimage_le₄ (P.high.res.oper _ _ P.Φ : F.K.Res.Map (Fin n) (Fin n)) ..).trans (((ValuedField.red (K := F.K)).toSpec.excess_spec_le ..).trans key))
  refine excess_mono₃ (fun y m => Lin.Map.mem_preimage.2 ((P.high.red_polys (κ := Fin n) z).ge (Acts.oper_mem_of_le _ P.isOper_Φ P.degree_Φ z m)))
    (Finset.le_inf fun r i => le_inf (fun y m => ?_) (Finset.le_inf fun a j y m => ?_)) <;> rw [Lin.Map.mem_preimage] at m
  · have := Lin.Map.mem_preimage.1 <| (p.collision r).compare (κ := Fin n) (step r 0) (by rw [Nat.card_fin]; linarith [p.le r]) <| Lax.mono _ (Finset.le_inf fun k j =>
      (inf_le (b := ⟨r, .inl k⟩) (mem_sigma.2 ⟨i, inl_mem_disjSum.2 j⟩)).trans (by simp [cell, Polys.cell, onLeaf])) m
    rwa [← toU_emb, ← toZ_eq, toU_toZ, Nat.card_fin] at this
  have o θ : P.high.res.Stable (ValuedField.red (onLeaf A g p.o θ a)) := P.high.stable_res (Galois.Point.on _ (P.sites_high ▸ off _))
  have q := isMonic_arc (p.int a) (@jordan_tile d r) p.order_mem.1
  have k (N : ℕ) (l : N < 2) : P.high.res.oper _ _ P.Φ y ∈ P.high.res.cond (Fin n) (F.modulus (p.o a) (F.arc 0 (tile d r)) p.order)
      (ValuedField.red (onLeaf A g p.o (node d r + N * p.turn) a)) := by
    have q' := F.isMonic_modulus (p.int a) (step r N).density p.order_mem.1
    refine (Acts.mem_cond_iff _ (o _) q).2 (sup_le_sup_right (P.ideal_eq_zeros (p.int a) (step r N) p.order_mem.1).le _ ((Acts.mem_cond_iff _ (o _) q').1 ?_))
    rw [Acts.cond, Lin.Map.mem_preimage, ← Lax.map_pow]
    exact P.high.oper_mem_red q'.rem (fun x m => Lin.Map.mem_preimage.1 (Lin.Sub.mem_finsetInf.1 m ⟨r, .inr (a, N)⟩
      (mem_sigma.2 ⟨i, inr_mem_disjSum.2 (mem_product.2 ⟨j, mem_range.2 l⟩)⟩))) m
  rw [P.mem_arc_sup (p.int a) jordan_tile p.order_mem.1 (Class.inf _ (o _) (o _)), toZ_eq, ← Acts.mem_cond_iff _ (Class.inf _ (o _) (o _)) q]
  simp only [Acts.cond, Lin.Map.mem_preimage, Lin.Sub.mem_pow, Lin.Sub.mem_inf] at k ⊢
  exact fun i => ⟨by simpa using k 0 two_pos i, by simpa using k 1 one_lt_two i⟩

theorem eventually_forall_bound {s η} (z : 0 ≤ s) (p : 0 < η) (h : ∀ V ∈ Set.Icc s t, P.RankLe A g V M (σ * V + c) ε) :
    ∀ᶠ d in atTop, ∀ V ∈ Set.Icc s t, P.Bound ε M V (σ * V + c + η) d A g := by
  have k (V) (m : V ∈ Set.Icc s t) : ∀ᶠ x : ℕ × ℝ in atTop ×ˢ 𝓝 V, x.2 ≤ t → P.Bound ε M x.2 (σ * x.2 + c + η) x.1 A g := by
    obtain ⟨U, a, b⟩ := (((by fun_prop : ContinuousAt (fun U => σ * min U t) V).eventually_lt (continuousAt_const (y := σ * V + η))
      (by simpa [m.2])).filter_mono nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := .Ioi V))).exists
    have l := le_min (m.1.trans (le_of_lt b)) (m.1.trans m.2)
    filter_upwards [(P.eventually_bound off (z.trans l) (h _ ⟨l, min_le_right ..⟩)).prod_mk ((eventually_le_nhds (Set.mem_Ioi.1 b)).and
      (continuousAt_const.eventually_lt (by fun_prop : ContinuousAt (σ * · + η) V) a))] with x ⟨h, a, b⟩ l α 𝔸 p n f
    exact ((excess_mono₃ (Acts.polys_mono _ (le_min a l)) le_rfl).trans (h p n f)).trans (by linarith)
  exact (Eventually.curry (isCompact_Icc.mem_prod_nhdsSet_of_forall k)).mono fun d h V m => h.self_of_nhdsSet V m m.2

variable {P} (p : P.ArcOrbitConfiguration α 𝔸 ε M d A g) {a : ℕ → ℝ} (z : 0 ≤ a)
include z

omit off in
theorem ArcOrbitConfiguration.sum_div_le_excess_polys {n : ℕ} (f : M + 1 ≤ n) (l : ∀ r, a r ≤ n) (k : ∑ r ∈ range d, a r / d ≤ V) (k' : V ≤ n) :
    ∑ r ∈ range d, (p.x r).count (onLeaf A g (p.w r) (node d r)) (p.D r) (a r) / d ≤
      exc (P.high.res.polys (Fin n) V) ((range d).inf fun r => p.fibre _ r ⊔ P.arc 0 (tile d r) (a r) _) := by
  have h := P.hermite (κ := Fin n) (range d) (fun _ => zero_mem _) (@jordan_tile d) z
    (fun _ _ _ _ n => comaximal_steps (zero_mem _) n (z _) (z _))
  simp only [sum_tiles, Nat.card_fin] at h
  obtain ⟨h, top⟩ := h (k.trans k')
  have le := inf_mono_fun (s := range d) fun r _ => le_sup_right (a := p.fibre (Fin n) r) (b := P.arc 0 (tile d r) (a r) _)
  have := (excess_inf_inf_le_sum_excess (range d) (fun r => p.fibre (Fin n) r ⊔ P.arc 0 (tile d r) (a r) _) fun r => P.arc 0 (tile d r) (a r) _).trans_eq <|
    sum_congr rfl (g := fun r => a r / d - (p.x r).count (onLeaf A g (p.w r) (node d r)) (p.D r) (a r) / d) fun r m => by
      have c := p.collision r
      have f : mass (p.D r) + 1 ≤ Nat.card (Fin n) := by rw [Nat.card_fin]; linarith [p.le r]
      have := (c.stable_red f).excess_top_sup_arc_eq_count_div (z r) (by simpa using l r) (mem_range.1 m)
      rw [excess_of_ge₂ le_top, rk_top] at this
      rw [Row.count_eq (κ := Fin n) _ c.nonneg (by linarith) c.on (z r), ← this, excess_of_ge₂ le_sup_right, P.rk_arc (zero_mem _) jordan_tile (z r)
        ((mul_le_of_le_one_right (z r) MeasureTheory.measureReal_le_one).trans (by simpa using l r)), volume_tile (mem_range.1 m)]; ring
  rw [sum_sub_distrib, excess_of_ge₂ le] at this
  rw [excess_of_ge₂ le_top] at h
  rw [exc, top_unique (top.ge.trans (sup_le_sup (Acts.polys_mono _ k) le))]; linarith

omit off in
theorem ArcOrbitConfiguration.sum_le (l : ∀ r, a r ≤ M) (h : P.Bound ε M (∑ r ∈ range d, a r / d) c d A g) :
    ∑ r ∈ range d, (p.x r).count (onLeaf A g (p.w r) (node d r)) (p.D r) (a r) / d ≤ c := by
  obtain ⟨n, k⟩ := exists_nat_ge (max (M + 1) (∑ r ∈ range d, a r / d))
  rw [max_le_iff] at k
  have l r : a r ≤ n := by linarith [l r, k.1]
  refine (p.sum_div_le_excess_polys z k.1 l le_rfl k.2).trans (le_trans (excess_mono₃ le_rfl (inf_mono_fun fun r _ => inf_le_left.trans (sup_le_sup_left (fun y m => ?_) _))) (h p n k.1))
  exact (P.mem_arc (zero_mem _) jordan_tile (z r)).2 (P.zeros_le (zero_mem _) jordan_tile jordan_tile subset_rfl (z r) (l r) ((P.mem_arc (zero_mem _) jordan_tile n.cast_nonneg).1 m))

end Chart
end RankTwoForms.Points.Far
