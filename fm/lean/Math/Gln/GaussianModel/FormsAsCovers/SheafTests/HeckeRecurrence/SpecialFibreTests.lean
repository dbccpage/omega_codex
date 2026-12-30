import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.LatticeChangeHecke
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.PatchExistence
import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.HeckeLatticeSums

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Grand Grand.𝔸 FormsAsCovers.Tube Global NumberField Filter Space Cusp
open Grand.Limit (Divisors IsConvex)
variable {n N : ℕ} {P J : Type} [Divisors P] {Ω : Set P} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] {S D : Ω → ℝ}

attribute [local irreducible] duration age

structure Places (Ω : Set P) (c : P → Chain n) (τ : P → ℝ → ℝ) : Prop where
  units : Flat.IsUnits c
  two : 2 ≤ frank n
  fixed (p : Ω) : (c p).IsFixed
  sharp (p : Ω) : (c p).z = 0
  tropical (p : Ω) : Tropical (c p) (τ p)

def Under (τ : P → ℝ → ℝ) (S D : Ω → ℝ) (σ : ℝ) : Prop := ∀ᶠ C : ℝ in atTop, ∀ p s, 0 < S p → |s - σ| ≤ 1 / 4 → 0 < τ p s → D p ≤ C * τ p s

structure IsFibre (N : ℕ) (c : P → Chain n) (τ : P → ℝ → ℝ) (S : Ω → ℝ) : Prop extends Places Ω c τ where
  div : S ∈ (space Ω).Div
  convexOn : (space Ω).ConvexOn {p | 0 < S p} (-S)
  nonneg : 0 ≤ S
  level (p) : 0 < S p → (c p).zp N = 0
  under (σ) : Under τ S S σ

structure IsSmall (f : Lattices n N → ℝ) (σ : ℝ) : Prop where
  weight : IsWeight f
  spot {z} : f z ≠ 0 → |spot z - σ| ≤ 1 / 4
  compact : ∃ R, ∀ z, f z ≠ 0 → ∃ x ∈ frames n, span N x = z ∧ size x.1 ≤ R

namespace IsFibre
variable {c : P → Chain n} {τ : P → ℝ → ℝ} (h : IsFibre N c τ S) (K : Charts Ω c τ N)
include h
set_option linter.unusedSectionVars false

theorem window {u} (lin : reframe u ∈ linearGL n) : IsFibre N (fun p => inWindow u (c p)) (fun p s => τ p (s - Real.log (absDet u))) S where
  units := h.units.smul _
  two := h.two
  fixed p := (h.fixed p).smul (inv_mem lin)
  sharp p := by simpa [inWindow] using h.sharp p
  tropical p g m := by
    have e : view (inWindow u (c p)) g = view (c p) (reframe u * g) := by rw [← view_smul (g := (reframe u)⁻¹) (c := c p), inv_mul_cancel_left, inWindow]
    have d : absDet (reframe u) = absDet u := by simp [reframe]
    have := h.tropical p _ (mul_mem lin m)
    rwa [← e, position, map_mul, d, Real.log_mul (absDet_pos _).ne' (absDet_pos _).ne', neg_add_rev] at this
  div := h.div
  convexOn := h.convexOn
  nonneg := h.nonneg
  level p s := by simpa [inWindow] using h.level p s
  under σ := (h.under (σ - Real.log (absDet u))).mono fun _ k p s a b => k p _ a (by simpa using b)

def charts : Charts Ω c τ N :=
  (exists_charts h.units h.two (fun p m => h.fixed ⟨p, m⟩) (fun p m => h.sharp ⟨p, m⟩) (fun p m => h.tropical ⟨p, m⟩) one_pos).choose

theorem lt_graph {i p} (q : 0 < (K.patch i).e p) : (c p).zp N < τ p (spot (K.point i p)) := by
  have s := (K.isChart i).stays q
  have t := h.tropical p (Frame.toGL (here K i p)) (mul_mem i.2 ((K.isChart i).linear q) : _ ∈ frames n)
  rw [view_toGL, show position (Frame.toGL (here K i p)) = spot (span N (here K i p)) by simp [position, Frame.toGL, absDet_adelic, spot_span]] at t
  obtain ⟨j, l⟩ := (t s).le
  have := q.trans_le ((K.isChart i).le q)
  rw [view_zParameter, sub_pos] at this
  exact this.trans_le (((le_add_of_nonneg_right (s.age_nonneg _)).trans (le_add_of_nonneg_right (s.mirror.age_nonneg _))).trans l)

theorem admits (σ) : ∃ C, K.atlas.Admits {z | |spot z - σ| ≤ 1 / 4} S C := by
  obtain ⟨C, pos, k⟩ := ((eventually_gt_atTop 0).and (h.under σ)).exists
  refine ⟨C, h.div, h.nonneg, pos, fun i p q m l => ?_⟩
  have t := h.lt_graph K q
  have e : (K.patch i).e p + (K.patch i).main p = τ p (spot (K.point i p)) - (c p).zp N := by
    rw [(K.isChart i).main q, (K.of_core q m).1, view_zParameter]; exact sub_add_sub_cancel' ..
  refine le_of_le_of_eq ?_ (congrArg (C * ·) e.symm)
  obtain z | z := le_or_gt (S p) 0
  · exact z.trans (mul_pos pos (sub_pos.2 t)).le
  · rw [h.level p z] at t ⊢; rw [sub_zero]; exact k p _ z l t

theorem isTest {f σ} (w : IsWeight f) (s : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) :
    ∀ᶠ T in (space Ω).rich, ∀ a χ, T.IsTest (T.LiesOn S) a χ → ∃ b, T.IsTest (T.LiesOn S) b (K.net.test T f S χ) :=
  let ⟨_, _, b⟩ := K.net_bounded
  (K.net.isTest b (h.admits K σ).choose_spec h.convexOn (w.rapid K s)).mono fun _ ⟨_, k⟩ a χ t => ⟨_, (k a χ t).2⟩

end IsFibre

theorem exists_isTest_sum {Q : Type} {T : Sheaves Q} {F} (s : Finset J) (a : J → ℝ) {t : J → T.Ob → ℝ} (h : ∀ u, ∃ b, T.IsTest F b (t u)) :
    ∃ b, T.IsTest F b (∑ u ∈ s, a u • t u) :=
  s.sum_induction _ (∃ b, T.IsTest F b ·) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) ⟨0, by simp [Objects.Additive], le_rfl, by simp⟩
    fun u _ => ⟨_, (h u).choose_spec.smul _⟩

theorem exists_slight_sum [Fintype J] {c : J → P → Chain n} {τ : J → P → ℝ → ℝ} (h : ∀ u, IsFibre N (c u) (τ u) S) (K : ∀ u, Charts Ω (c u) (τ u) N)
    {f : J → Lattices n N → ℝ} {σ r : J → ℝ} (a : J → ℝ) (b : ∀ u, IsSmall (f u) (σ u)) (pos : ∀ u, 0 < r u) :
    ∃ R, ∀ {V D : Ω → ℝ} {C : ℝ} {d}, V ∈ (space Ω).Div → 0 ≤ V → D ∈ (space Ω).Div → (∀ u, Under (τ u) S D (σ u)) →
    (∀ p : Ω, 0 < S p → 0 < D p → Agree (fun u => view (c u p) 1) (fun u => a u • f u) σ r d R (C * V p)) →
    ∀ᶠ T in (space Ω).rich, T.Keeps S V → ∀ x χ, T.IsTest (T.LiesOn S) x χ → T.Slight S V D (∑ u, a u • (K u).net.test T (f u) S χ) := by
  obtain _ | ⟨⟨u₀⟩⟩ := isEmpty_or_nonempty J
  · exact ⟨0, fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ => by simpa using .zero⟩
  obtain ⟨R, k⟩ := exists_slight K (f := fun u => a u • f u) (σ := σ) (fun u => ⟨Subalgebra.smul_mem _ ((b u).weight.smooth _) _,
    fun z => (b u).spot (right_ne_zero_of_mul z), (b u).compact.imp fun _ h z o => h z (right_ne_zero_of_mul o)⟩) pos
  refine ⟨R, fun {V D C d} dV pV dD un ag => ?_⟩
  obtain ⟨L, pL, l, un⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop C).and (eventually_all.2 un))).exists
  choose A adm using fun u => (h u).admits (K u) (σ u)
  choose H m bd using fun u => (K u).net_bounded
  have rp (u) := (b u).weight.rapid (K u) (Z := {z | |spot z - σ u| ≤ 1 / 4}) fun _ => (b u).spot
  filter_upwards [k (d := d) pL (h u₀).div dV pV dD (fun u => ⟨_, (adm u).1, (adm u).2, (adm u).3, fun i p x y z =>
      (adm u).le i p x y ((b u).spot (right_ne_zero_of_mul z))⟩) fun p s hd => ⟨fun u => (h u).level p s, by
      rintro u _ o i q rfl -
      exact un u p _ s ((b u).spot (right_ne_zero_of_mul o)) ((Chain.fibreWeight_nonneg ..).trans_lt ((h u).lt_graph (K u) q)), fun β x m r i lt near =>
      have l := mul_le_mul_of_nonneg_right l (pV p)
      (ag p s hd β x m r i (l.trans_lt lt) near).imp fun _ => .imp_right fun k α => ⟨(k α).1, (k α).2.1, (k α).2.2.mono l⟩⟩,
    eventually_all.2 fun u => (K u).net.linear (bd u) (adm u) (h u).convexOn (rp u) (rp u) (a u) 0,
    eventually_all.2 fun u => (h u).isTest (K u) (b u).weight fun _ => (b u).spot] with T sl lin test kp x χ t
  obtain ⟨y, t'⟩ := exists_isTest_sum .univ a fun u => test u x χ t
  have e (M) (m : T.LiesOn S M) : (∑ u, (K u).net.test T (a u • f u) S χ) M = (∑ u, a u • (K u).net.test T (f u) S χ) M := by
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun u _ => by simpa using lin u x χ t M m
  exact (sl kp x y χ t ⟨fun A B C h x y z => by simpa only [e, x, y, z] using t'.1 h x y z, t'.2, fun m => e _ m ▸ t'.le m⟩).congr fun M m _ => (e M m).symm

end FormsAsCovers.Tests.Hecke
