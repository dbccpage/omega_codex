import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.UnitRemoval
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.ComparableQuotients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Diagonal Compare Submodule Filter Topology
open Summit.Model.Over (move_mem_sections_of_mem)
open Set (Icc)
open scoped ENNReal NNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ n : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ}

def oddUnit : X.self.Fnˣ →* X.self.Fnˣ := Units.map (od (F := X.self.Fn)).toMonoidHom

theorem HasOrder.odd {H} {e v : Deg H} {u : X.self.Fnˣ} : HasOrder e v u → HasOrder e v (oddUnit u)
  | ⟨σ, a, b⟩ => ⟨oddUnit σ, move_mem_sections_of_mem _ a, Set.mem_of_eq_of_mem (map_mul od σ.1 _).symm (move_mem_sections_of_mem _ b)⟩

theorem eventually_keeps {l : Filter ι} {h : ι → (convex P).Convex} {A : ι → Native X} {Γ : ∀ i, Deg (h i) → (A i).Sub} (k : IsRay l U A Γ) {t a b ε : ℝ} {δ : ℝ≥0∞} (pos : 0 ≤ t) (far : t + a < b) (p : 0 < ε) (q : 0 < δ) :
    ∀ᶠ s in X.self.nearby (t • U), ∀ᶠ i in l, Compare.Within (A i) ε δ ((ray Γ a i).map ((A i).y s)) (ray Γ b i) := by
  obtain ⟨z, f, near, -⟩ := exists_fractions (X := X) (Divisors.smul_mem pos k.nef) tendsto_id
  have keeps := ((k.comp (tendsto_snd.mono_left curry_le_prod)).keeps (z := fun j : _ × ι => z j.1)
    (fun ε p => (tendsto_fst.mono_left curry_le_prod).eventually (f ε p)) pos far).eventually_le_const q
  obtain ⟨_, h⟩ := (eventually_curry_iff.1 ((eventually_curry_iff.1 keeps).and (near.symm.eventually_le_const p))).exists
  exact h.mono fun s h => h.1.mono fun i k => zero_add ε ▸ Compare.Within.near h.2 ⟨0, by simp, ((𝔤).anti_right le_sup_left).trans k⟩

variable (g : Grid n) (l : Filter ι) in
def Takes (U : P → ℝ) (F : Set X.F) {H : ι → (convex P).Convex} (A : ι → Native X) (Φ : ∀ i, ℝ → ℝ → (A i).Sub) (p υ : ∀ i, Deg (H i)) : Prop := ∀ ε > 0, ∃ u : ℝ → X.self.Fnˣ,
  (∀ᶠ i in l, HaveOrders g (p i) (υ i) u) ∧ ∀ r ∈ g.𝓢, ∀ t ∈ g.𝓢, ∀ b ∈ g.𝓢, r ≤ t →
    ∀ᶠ a in (X.self.nearby ((t - r) • U)).comap X.self.embed, a ∈ F →
      ∀ᶠ i in l, Compare.Within (A i) ε g.δ ((Φ i r b).map ((A i).y (ev (X.self.embed a) * od (u t * (u r)⁻¹).1))) (Φ i t b)

structure Frame (f : X₀.Hom X pull) (L : ι → Level X pull U) where
  proper (i : ι) : (L i).IsProper
  large : IsLarge U
  B : (P → ℝ) → Set X.self.Fn
  base : Compare.IsBase (fun i => (L i).Z.1) (fun i => ⟨(L i).p.1, (L i).ample.nef⟩) B
  toric (i : ι) : IsToric B (L i).Z
  cleared (i : ι) : AreCleared B (L i).Z fun e => .map f.change.hom ((X₀.self.nearby (e • (L i).z.1)).comap X₀.self.embed)
  F : Set X.F
  one : 1 ∈ F
  turns : ∃ S, Nonempty (Turns S F) ∧ ∀ D, B D ⊆ S

def Grid.IsSparse (g : Grid n) : Prop := 0 < g.δ ∧ ∃ 𝓣 ⊆ g.𝓢, 𝓣.card * g.δ ≤ g.η ∧ (∀ t ∈ 𝓣, t ∈ Icc (1 / 4 : ℝ) n) ∧
  ∀ t ∈ Icc (1 / 4 : ℝ) n, ∃ a ∈ 𝓣, ∃ b ∈ 𝓣, t ∈ Icc a b ∧ b ≤ a + g.ξ

variable [NeZero d] {f : X₀.Hom X pull} {l : Filter ι} [l.NeBot] {L : ι → Level X pull U} {𝕋 : ι → Summit.Near.EvenSiteBaseChange X.self} {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)] {y : ∀ i, X.self.Fn →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)} {G : ∀ i, Lattice (L i).H (y i)} {N : ∀ i, Bool → Lattice (L i).H (y i)}
  {g : Grid n} {Φ : ∀ i, ℝ → ℝ → Submodule (𝕋 i).base.Cᵐᵒᵖ (V i)} {υ : ∀ i, Deg (L i).H} {B : ℝ≥0}

set_option maxHeartbeats 1600000 in
theorem Frame.nonempty_alike (F : Frame f L) (sparse : g.IsSparse) (wide : ∀ᶠ i in l, IsWide g (A := native (y i)) (G i) (N i) (Φ i) (L i).p (υ i) B)
    (finite : ∀ i, (G i).IsFinite) (sum : ∀ i, N i false ⊔ N i true = G i) (bounded : ∀ t : ℝ, ∃ b : ℝ≥0, ∀ᶠ i in l, Rk ((G i).row (t • (L i).p)) ⊥ ≤ b)
    (base : ∀ t ∈ g.𝓢, ∀ b ∈ g.𝓢, ∀ c ∈ g.𝓢, b ≤ c → ∀ i, ∀ s ∈ F.B ((c - b) • (L i).Z.1), Φ i t b ≤ (Φ i t c).comap (y i s))
    (takes : Takes g l U F.F (native <| y ·) Φ (L · |>.p) υ) : Nonempty (Compare.Alike f l (Twister.even X).mover G N n (100 * g.η)) := by
  obtain ⟨pos, 𝓣, sub, few, mem, cover⟩ := sparse
  have θ0 := g.pos
  have le : (g.δ : ℝ≥0∞) ≤ g.η := ENNReal.coe_le_coe.2 g.le
  obtain ⟨ε, ε0, cheap⟩ : ∃ ε > (0 : ℝ), .ofReal (ε + ε) * (B + B : ℝ≥0∞) ≤ g.δ :=
    ((ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ((tendsto_id (x := 𝓝 (0 : ℝ))).add tendsto_id)) (b := B + B) (by simp)).eventually_le_const (by simpa)).exists_gt
  obtain ⟨u, orders, takes⟩ := takes ε ε0
  replace orders : ∀ᶠ i in l, HaveOrders g (L i).p (υ i) (oddUnit <| u ·) := orders.mono fun i o t m => ⟨(o t m).1.odd, HasOrder.odd (u := (u t)⁻¹) (o t m).2⟩
  let Ψ (t b i) := flat (A := native (y i)) (G i) (Φ i) (L i).p (oddUnit <| u ·) t b
  have ray : IsRay l U (fun i => native ((y i).comp ev)) fun i => (L i).lattice (G i) := {
    nef := l.nonempty_of_neBot.elim (L · |>.nef)
    large := F.large
    le i := (L i).fixed.ge.trans (le_add_of_nonneg_right (F.proper i).base.1)
    lattice i := ⟨fun a b s k => row_maps (G i) (move_mem_sections_of_mem TestsBoundedBy.even ⟨s, k, rfl⟩) (add_sub_cancel a.1 b.1).le, fun _ => (Transport.Frame.gauge_eq ..).trans_ne (finite i _)⟩
    bounded t := (bounded t).imp fun _ k => k.mono fun i => (Transport.Frame.gauge_eq ..).trans_le }
  have steps {t b c} (mt : t ∈ g.𝓢) (mb : b ∈ g.𝓢) (mc : c ∈ g.𝓢) (z : b ≤ c) (i s) (m : s ∈ F.B ((c - b) • (L i).Z.1)) : Ψ t b i ≤ (Ψ t c i).comap (y i (ev s)) := by
    obtain ⟨γ, e⟩ := exists_move_eq TestsBoundedBy.even s
    replace m : ev s ∈ F.B ((c - b) • (L i).Z.1) := Set.mem_of_eq_of_mem e (F.base.copy γ s m)
    rintro _ ⟨⟨v, k, rfl⟩, o⟩
    refine ⟨⟨_, base t mt b mb c mc z i _ m k, DFunLike.congr_fun ((commute_evenEmbedding_oddEmbedding s _).map (y i)).eq.symm v⟩, row_maps (G i) (F.base.le m) ?_ o⟩
    refine (add_le_add le_rfl (smul_le_smul_of_nonneg_left (F.base.mem i).2 (sub_nonneg.2 z))).trans_eq ?_
    change (t + b) • (L i).p.1 + (c - b) • (L i).p.1 = (t + c) • (L i).p.1; module
  have kept {r t b e} (mr : r ∈ g.𝓢) (mt : t ∈ g.𝓢) (mb : b ∈ g.𝓢) (z : r ≤ t) (e0 : 0 < e) : ∀ᶠ a in (X.self.nearby ((t - r) • U)).comap X.self.embed, a ∈ F.F →
      ∀ᶠ i in l, Compare.Within (native ((y i).comp ev)) e (5 * g.δ) ((Ψ r b i).map (y i (ev (X.self.embed a)))) (Ψ t b i) := by
    filter_upwards [takes r mr t mt b mb z, (eventually_keeps ray (a := r + b) (b := t + b + g.θ) (sub_nonneg.2 z) (by linarith) (lt_min e0 ε0) (ENNReal.coe_pos.2 pos)).comap _]
      with a old keeps m
    filter_upwards [old m, keeps, wide, orders] with i old ⟨w, small, keeps⟩ wide o
    refine ⟨w, small.trans (min_le_left ..), wide.takes o mt mb (ε := ε) ?_ keeps (le_trans ?_ cheap)⟩
    · rw [Units.val_mul, map_mul od, ← mul_assoc, (commute_evenEmbedding_oddEmbedding ..).eq] at old; exact old
    have := small.trans (min_le_right ..)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (by simpa))) le_rfl
  have one : ∀ᶠ i in l, ∀ a ∈ g.𝓢, ∀ b ∈ g.𝓢, a ≤ b → 𝔤 (Ψ a a i) (Ψ b b i) ≤ 6 * g.η := by
    refine g.𝓢.eventually_all.2 fun a ma => g.𝓢.eventually_all.2 fun b mb => eventually_imp_distrib_left.2 fun z => ?_
    have lim : Tendsto (fun _ : Unit => (1 : X.F)) ⊤ ((X.self.nearby ((b - a) • U)).comap X.self.embed) := tendsto_comap_iff.2 <|
      (Summit.Model.Over.nearby_sec (.of_forall fun _ => X.self.all.one (smul_nonneg (sub_nonneg.2 z) F.large.nonneg))).congr (by simp)
    filter_upwards [eventually_top.1 (lim.eventually (kept ma mb mb z ε0)) () F.one, wide] with i k wide
    have high : b + b ≤ 2 * n + 3 := by linarith [(g.mem b mb).2]
    rw [map_one, map_one, map_one, Module.End.one_eq_id, Submodule.map_id] at k
    refine ((𝔤).mono_left fun v m => ?_).trans ((k.gauge_le (Γ := (G i).row ((2 * n + 3 : ℝ) • (L i).p))
      (fun c => row_maps (G i) (move_mem_sections_of_mem TestsBoundedBy.even (Summit.Model.Over.emb_const_mem_sections c)) (add_zero _).le) wide.bounded).trans ?_)
    · simpa using steps ma ma mb z i 1 (F.base.mono (smul_nonneg (sub_nonneg.2 z) (F.base.mem i).1) (by simpa using F.base.const 1)) m
    rw [Gauge.eq_zero (X := Ψ a b i) _ (inf_le_right.trans (wide.mono (G i) (high.trans' (by linarith)))), Gauge.eq_zero (X := Ψ b b i) _ (inf_le_right.trans (wide.mono (G i) high)),
      zero_add, zero_add]
    exact (add_le_add (mul_le_mul' le_rfl le) ((mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left ε0.le)) le_self_add).trans (cheap.trans le))).trans_eq (by ring)
  have up {c : ℝ≥0∞} (z : c ≤ 100 := by norm_num) : c * g.η ≤ ↑(100 * g.η) := by push_cast; gcongr
  refine ⟨{ F with
    y i := (y i).comp ev
    gives i _ s m := congrArg (y i) ((congrArg X.self.fn (Tests.Filtration.value_of ((Twister.even X).mem m))).trans (fn_even s))
    sound := Twister.isSound _
    fix s := let ⟨_, _, _, e⟩ := Compare.exists_even fun _ : Unit => s.1; (e ()).2.2.trans (X.self.hasSwaps.fix _ s)
    finite, sum, bounded, 𝓣
    δ := 5 * g.δ
    small := ⟨by positivity, by rw [← NNReal.coe_le_coe] at few ⊢; push_cast at few ⊢; linarith [NNReal.coe_le_coe.2 g.le, g.η.coe_nonneg]⟩
    Φ := Ψ
    kept := ⟨fun t m => le_trans (by norm_num) (mem t m).1, fun t _ b _ => ⟨t + b, tendsto_const_nhds.congr fun i => ((𝔤).eq_zero inf_le_right).symm⟩,
      fun t mt b mb c mc z _ => steps (sub mt) (sub mb) (sub mc) z, fun r mr t mt b mb z _ _ => kept (sub mr) (sub mt) (sub mb) z⟩
    ties t m := ⟨mem t m, (wide.and orders).mono fun i k => (k.1.tied k.2 (mem t m) (sub m)).mono up⟩
    steady t m := ?_
    dense := ?_ }⟩
  · filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds (mul_pos two_pos θ0))] with θ z
    filter_upwards [wide, orders] with i wide o S k
    refine (Transport.Frame.gauge_eq ..).ge.trans (((𝔤).mono (wide.mono S (add_le_add le_rfl z)) (wide.mono S (sub_le_sub_left z _))).trans ?_)
    obtain rfl | ⟨k, rfl⟩ := k
    exacts [(wide.jump_top ⟨by linarith [m.1], by linarith [m.1, m.2]⟩).trans (le.trans ((one_mul _).ge.trans up)), (wide.steady o m k).trans up]
  filter_upwards [wide, orders, one] with i wide o one t m
  obtain ⟨a, ma, b, mb, m, step⟩ := cover t m
  exact ⟨a, ma, b, mb, m, fun k => (wide.isDense o one (sub ma) (sub mb) (mem a ma).1 (mem b mb).2 m step k).imp
    (fun h => (Transport.Frame.gauge_eq ..).ge.trans (h.trans up)) fun h => (Transport.Frame.gauge_eq ..).ge.trans (h.trans up)⟩

end FormsAsCovers.Summit.Robustness.Join
