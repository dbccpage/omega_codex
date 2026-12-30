import Gln.GaussianModel.SteinbergForms.Cycles.GraphIntegrals
import Gln.GaussianModel.SteinbergForms.Cycles.PathPairs

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P I ι κ n : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Finite n] {S : Variety Ω G P}
  {F : S.Ground} {E : I → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] {Z : I → Type} [∀ i, MulAction G (Z i)] {𝒰 : Ultrafilter I}
  {V : ∀ i, Variety (E i) G (Z i)} {V' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)} {K : ∀ i, (V i).Ground} {K' : V'.Ground} {U U' : Set Site} {v : ℝ} {w : κ → Width}
set_option linter.unusedSectionVars false

structure Tuple.IsFresh (M : Tuple Ω G P κ) (F : S.Ground) (U : Set Site) (w : κ → Width) : Prop where
  mem (k) : M.frame k ∈ F.frames
  width (k) : (M.frame k).width = w k
  off : Disjoint U M.sites

theorem Variety.Ground.exists_isFresh (F : S.Ground) (c : U.Countable) (p : ∀ k, (w k).Pos) : ∃ M : Tuple Ω G P κ, M.IsFresh F U w :=
  (F.exists_tuple c p).imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩

theorem Tuple.IsFresh.anti {M : Tuple Ω G P κ} (h : M.IsFresh F U w) (l : U' ⊆ U) : M.IsFresh F U' w := { h with off := h.off.mono_left l }

theorem Tuple.IsFresh.joins {M : Tuple Ω G P κ} {T : Stop Ω G P ι} (h : M.IsFresh F U w) (l : ∀ k a, 1 ≤ w k a) (s : T.IsSlim F v) (u : T.sites ⊆ U) (π) :
    T.Joins S M π := ⟨h.off.mono_left u, s.fits s, fun i => s.fits_of i (h.mem _) (h.width _ ▸ l _)⟩

theorem Tuple.IsLim.isFresh {M M'} (h : IsLim K M M') (f : M'.IsFresh K' U w) (i) : (M i).IsFresh (K i) U w :=
  ⟨h.mem i, fun k => (h.width i k).trans (f.width k), f.off.mono_right (h.sites i)⟩

theorem Variety.Ground.Power.exists_isFresh {𝒰} (X : F.Power 𝒰) {M : Tuple Ω G P κ} (f : M.IsFresh F U w) :
    ∃ M', Tuple.IsLim (fun _ => F) (fun _ => M) M' ∧ M'.IsFresh X.ground U w := by
  obtain ⟨M', h⟩ := X.exists_tuple f.mem; exact ⟨M', h.1, h.2.2, fun k => (h.1.width 0 k).symm.trans (f.width k), h.2.1 ▸ f.off⟩

namespace Cycle

theorem Term.Valid.exists_isLim (k : Variety.Ground.IsLim K K') {Y' : Term _ G _ ι n} (y : Y'.Valid K' U) (s : Y'.IsSlim K' v) :
    ∃ Y, IsLim K Y Y' ∧ ∀ i, (Y i).Valid (K i) U := by
  obtain ⟨T, t⟩ := k.exists_tuple y.mem
  obtain ⟨X, x, a, b, e⟩ := exists_ultralimit_mem_on (k.const ▸ y.const.1) y.on_source
  obtain ⟨R, r, c, d, f⟩ := exists_ultralimit_mem_on (k.const ▸ y.const.2) y.on_rel
  have h : Stop.IsLim K (fun i => ⟨T i, Y'.cell⟩) Y'.toStop := ⟨t, fun _ => rfl⟩
  have z (i) : (Term.mk ⟨T i, Y'.cell⟩ (X i) ⊥).Valid (K i) U :=
    ⟨t.mem i, (h.isSlim k s i).fits (h.isSlim k s i), ⟨a i, Class.bot _⟩, (t.sites i).trans y.sites, On.mono (b i) (Set.sdiff_subset_sdiff_right (t.sites i)),
      Class.bot _, bot_le⟩
  exact ⟨fun i => ⟨⟨T i, Y'.cell⟩, X i, R i ⊓ (X i ⊓ (T i).space.pow n)⟩,
    ⟨h, ⟨x, e⟩, inf_eq_left.2 y.rel_le ▸ Lim.inf ⟨r, f⟩ (Lim.inf ⟨x, e⟩ t.space.pow)⟩,
    fun i => { z i with const := ⟨a i, Class.inf _ (c i) (z i).const_top⟩, on_rel := Class.inf _ (d i) (z i).on_top, rel_le := inf_le_right }⟩

theorem LimPath.head {l l'} (h : LimPath (ι := ι) (𝒰 := 𝒰) K l l') (i) :
    (∀ T ∈ (l i).head?, ∀ i a, v ≤ (T.frame i).width a) ↔ ∀ T ∈ l'.head?, ∀ i a, v ≤ (T.frame i).width a := by
  obtain _ | ⟨t, _⟩ := h; simp; simp [t.tuple.width]

theorem LimPath.tail {l l'} (h : LimPath (ι := ι) (𝒰 := 𝒰) K l l') : LimPath K (fun i => (l i).tail) l'.tail := by cases h; exacts [.nil, ‹_›]

theorem LimPath.narrow {l l'} (h : LimPath (ι := ι) (𝒰 := 𝒰) K l l') (i) :
    (∀ T ∈ l i, ∀ i a, (T.frame i).width a ≤ v) ↔ ∀ T ∈ l', ∀ i a, (T.frame i).width a ≤ v := by
  induction h with | nil => simp | cons t _ j => simp only [List.forall_mem_cons, t.tuple.width, j]

def Turns (S : Variety Ω G P) (l : List (Stop Ω G P ι)) : Prop := ∀ T ∈ l, ∀ i, (T.cell i).star.supp ⊆ S.nhd

theorem LimPath.turns {l l'} (h : LimPath (ι := ι) (𝒰 := 𝒰) K l l') (k : Variety.Ground.IsLim K K') (i) : Turns (V i) (l i) ↔ Turns V' l' := by
  unfold Turns; rw [k.nhd_eq]; induction h with | nil => simp | cons t _ j => simp only [List.forall_mem_cons, t.cell, j]

structure InequalityConstants (ι : Type) where
  (k L N : ℕ)
  (v w v' w' C : ℝ)
  W : Finset (ι → Width)
  weight : Fin N → ℝ
  le : v ≤ v'
  one_le : 1 ≤ w'
  wide : ∀ u ∈ W, ∀ i a, 1 ≤ u i a

variable (Ω G P κ) in
structure Config (q : InequalityConstants ι) where
  Y : Term Ω G P ι Unit
  (p l : List (Stop Ω G P ι))
  N : q.W → Tuple Ω G P ι
  M : Fin q.N → Tuple Ω G P κ

namespace Config
variable {q : InequalityConstants ι} (A : Config Ω G P κ q) (e : G → ℝ) (c : (κ ⊕ κ ≃ ι) → ℝ)

structure Valid (F : S.Ground) (U : Set Site) : Prop where
  countable : U.Countable
  term : A.Y.Valid F U
  slim : A.Y.IsSlim F q.v
  p : IsPath F q.v U A.p
  l : IsPath F q.v' (U ∪ sitesOf A.p) A.l
  length : A.p.length = 2 * q.k + 1 ∧ A.l.length = q.L + 2
  wide : ∀ T ∈ A.l.head?, ∀ i a, q.w ≤ (T.frame i).width a
  narrow : ∀ T ∈ A.l.tail, ∀ i a, (T.frame i).width a ≤ q.v
  turns : Turns S A.l
  N (u) : (A.N u).IsFresh F (U ∪ sitesOf A.p) u
  M (j) : (A.M j).IsFresh F (U ∪ sitesOf (A.p ++ A.l)) fun _ _ => q.w' + j.1

def value (b : ℕ) : ℝ := ∑ j, q.weight j * matched e c ((A.Y.part (A.p ++ A.l) q.k b).number (A.M j))
def cost : ℝ := ∑ j, |q.weight j| * (mass e c * (3 * q.C / (A.M j).unit))

variable {A e c}

theorem Valid.path (h : A.Valid F U) : IsPath F q.v' U (A.p ++ A.l) := isPath_append.2 ⟨h.p.mono q.le, h.l⟩

variable (K) in
structure IsLim (A : ∀ i, Config (E i) G (Z i) κ q) (A' : Config (FieldUltraproduct 𝒰 E) G (∀ i, Z i) κ q) : Prop where
  Y : Term.IsLim K (fun i => (A i).Y) A'.Y
  p : LimPath K (fun i => (A i).p) A'.p
  l : LimPath K (fun i => (A i).l) A'.l
  N (u) : Tuple.IsLim K (fun i => (A i).N u) (A'.N u)
  M (j) : Tuple.IsLim K (fun i => (A i).M j) (A'.M j)

namespace IsLim
variable {A : ∀ i, Config (E i) G (Z i) κ q} {A' : Config (FieldUltraproduct 𝒰 E) G (∀ i, Z i) κ q} (h : IsLim K A A') (k : Variety.Ground.IsLim K K') (a : A'.Valid K' U)
include h

theorem cost : Tendsto (fun i => (A i).cost e c) 𝒰 (𝓝 (A'.cost e c)) :=
  tendsto_finsetSum _ fun j _ => ((tendsto_const_nhds.div (h.M j).unit (A'.M j).unit_pos.ne').const_mul _).const_mul _

include k a

theorem gap (u b) : Tendsto (fun i => ((A i).Y.koszul (A i).p).gap ((A i).N u) b) 𝒰 (𝓝 ((A'.Y.koszul A'.p).gap (A'.N u) b)) :=
  have y := a.term.along a.slim a.p
  (h.Y.koszul k h.p a.slim (a.p.anti a.term.sites)).gap k (h.N u) ((a.N u).joins (q.wide u u.2) y.2 y.1.sites _) b

theorem value [∀ i, IsRich (E i)] (i : Integrable e) (b) : Tendsto (fun i => (A i).value e c b) 𝒰 (𝓝 (A'.value e c b)) := by
  have y := a.term.along (a.slim.mono q.le) a.path
  have t := h.Y.after k (h.p.append h.l) (a.slim.mono q.le) (a.path.anti a.term.sites) b
  refine tendsto_finsetSum _ fun j _ => .const_mul _ ?_
  have o := (a.M j).joins (fun _ _ => le_add_of_le_of_nonneg q.one_le (by positivity)) y.2 y.1.sites
  unfold Term.part; split
  exacts [t.1.matched i k (h.M j) (by rwa [Term.piece_toStop]), t.2.matched i k (h.M j) (by rwa [Term.syzygy_toStop])]

end IsLim
end Config

def Nearly (F : S.Ground) (e : G → ℝ) (c : (κ ⊕ κ ≃ ι) → ℝ) (q : InequalityConstants ι) : Prop := ∀ (A : Config Ω G P κ q) U η, A.Valid F U → 0 < η → q.C * η ≤ 1 →
  (∀ u, ∀ a < 2 * q.k, (A.Y.koszul A.p).gap (A.N u) (a + 1) < η) → ∀ b ≤ q.k, |A.value e c b| ≤ A.cost e c * η

variable {e : G → ℝ} {c : (κ ⊕ κ ≃ ι) → ℝ} {q : InequalityConstants ι}

theorem Nearly.limit [∀ i, IsRich (E i)] (k : Variety.Ground.IsLim K K') (n : Integrable e) (h : ∀ᶠ i in 𝒰, Nearly (K i) e c q) : Nearly K' e c q := by
  intro A U η a pos small gap b le
  obtain ⟨Y, y, z⟩ := a.term.exists_isLim k a.slim; obtain ⟨p, hp⟩ := a.p.exists_limPath k; obtain ⟨l, hl⟩ := a.l.exists_limPath k
  choose N hN using fun u => k.exists_tuple (a.N u).mem
  choose M hM using fun j => k.exists_tuple (a.M j).mem
  have t : Config.IsLim K (fun i => ⟨Y i, p i, l i, (N · i), (M · i)⟩) A := ⟨y, hp, hl, hN, hM⟩
  refine le_of_tendsto_of_tendsto (t.value k a n b).abs (t.cost.mul_const η) ?_
  filter_upwards [h, eventually_all.2 fun u => (Set.finite_lt_nat _).eventually_all.2 fun x m => (t.gap k a u _).eventually_lt_const (gap u x m)] with i h g
  exact h ⟨Y i, p i, l i, (N · i), (M · i)⟩ U η ⟨a.countable, z i, y.stop.isSlim k a.slim i, hp.isPath k a.p i, (hl.isPath k a.l i).anti (Set.union_subset_union_right _ (hp.sites i)),
    hp.length i ▸ hl.length i ▸ a.length, (hl.head i).2 a.wide, (hl.tail.narrow i).2 a.narrow, (hl.turns k i).2 a.turns, fun u => ((hN u).isFresh (a.N u) i).anti (Set.union_subset_union_right _ (hp.sites i)),
    fun j => ((hM j).isFresh (a.M j) i).anti (Set.union_subset_union_right _ ((hp.append hl).sites i))⟩ pos small g b le

theorem Nearly.of_power [IsRich Ω] {𝒰} (X : F.Power 𝒰) (n : Integrable e) (h : Nearly X.ground e c q) : Nearly F e c q := by
  intro A U η a pos small gap b le
  obtain ⟨T, s, u, w⟩ := X.exists_stop a.slim; obtain ⟨p, hp, p', ep, -⟩ := X.exists_path a.p; obtain ⟨l, hl, l', el, -⟩ := X.exists_path a.l
  replace ep : sitesOf p = sitesOf A.p := ep 0
  replace el : sitesOf l = sitesOf A.l := el 0
  choose N hN N' using fun u => X.exists_isFresh (a.N u)
  choose M hM M' using fun j => X.exists_isFresh (a.M j)
  let B : Config _ G _ κ q := ⟨⟨T, udiag 𝒰 Ω A.Y.source, udiag 𝒰 Ω A.Y.rel⟩, p, l, N, M⟩
  have t : Config.IsLim (fun _ => F) (fun _ => A) B := ⟨⟨s, ⟨inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩, inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩, hp, hl, hN, hM⟩
  have v : B.Valid X.ground U := ⟨a.countable, t.Y.valid X.isLim (fun _ => a.term) w fun _ => u.symm, w, p', by simpa only [B, ep], hp.length 0 ▸ hl.length 0 ▸ a.length,
    (hl.head 0).1 a.wide, (hl.tail.narrow 0).1 a.narrow, (hl.turns X.isLim 0).1 a.turns, by simpa only [B, ep], by simpa only [B, sitesOf_append, ep, el] using M'⟩
  rw [tendsto_const_nhds_iff.1 (t.value X.isLim v n b), tendsto_const_nhds_iff.1 t.cost]
  exact h B U η v pos small (fun u x m => tendsto_const_nhds_iff.1 (t.gap X.isLim v u _) ▸ gap u x m) b le

end Cycle
end SteinbergForms
