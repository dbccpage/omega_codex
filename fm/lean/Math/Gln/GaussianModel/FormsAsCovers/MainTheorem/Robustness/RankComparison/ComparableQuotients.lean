import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.MovedLatticeQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal
open scoped NNReal

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ}

omit [NeZero d] in
theorem IsPair.comp {κ : Type} {l : Filter ι} {𝓚 : Filter κ} {s} {h : ι → (convex P).Convex} {A : ι → Diagonal.Native X} {Γ : ∀ i, Deg (h i) → (A i).Sub} {N η η' w τ} (k : IsPair l U A Γ N η w τ)
    (lim : Tendsto s 𝓚 l) (le : η ≤ η') : IsPair 𝓚 U (A <| s ·) (fun j => Γ (s j)) (fun b j => N b (s j)) η' w τ := by
  have this (L m t o) := (k.steady L m t o).mono fun _ k => (lim.eventually k).mono fun _ k => k.trans (ENNReal.coe_le_coe.2 le)
  exact ⟨k.top.comp lim, (k.bot · |>.comp lim), Set.forall_mem_insert.2 ⟨this _ (.inl rfl), Set.forall_mem_range.2 fun b => this _ (.inr ⟨b, rfl⟩)⟩⟩

def Level.down (L : Level X pull U) (a : Deg ⟨L.p.1, L.ample.nef⟩) : Deg L.H := RegularPairs.down (h := ⟨L.p.1, L.ample.nef⟩) L.p.2 a

abbrev Level.lattice (L : Level X pull U) {R V : Type} [Ring R] [AddCommGroup V] [Module R V] {φ : _ →+* Module.End R V} (S : Sub (X.self.all.deg L.H) φ) := (S.row <| L.down ·)

section

variable {K V : Type} [OpField K] [Algebra ℚ Kᵐᵒᵖ] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : (convex P).Convex} {h : Deg H} {φ : X.self.all.Alg H →+* Module.End Kᵐᵒᵖ V}
  {y : X.self.Fn →+* Module.End Kᵐᵒᵖ V} {m : Mover X} {G N N' : Sub (X.self.all.deg H) φ} {a b c η : ℝ} (am : IsAmple (X.self.all.rich H) h) (fin : G.IsFinite)
include fin

theorem koszulHomologyLength_subquotient_inf_le (sum : N ⊔ N' = G) (a) : Ranks.koszulHomologyLength₃ am.axes (G.sp (N ⊓ N')) a ≤ Ranks.koszulHomologyLength₃ am.axes (G.sp N') a + Ranks.koszulHomologyLength₃ am.axes (G.sp N) a := by
  have le := le_sup_left.trans sum.le
  obtain ⟨_, _, _, t⟩ := fin.exists_short le (N ⊓ N')
  obtain ⟨f, rank⟩ := (fin.mono le).exists_hom (u := .id) (C := N ⊓ N') (C' := N') fin (fun _ _ => rfl) (fun a => (Submodule.map_id _).trans_le (le a)) fun _ => (Submodule.map_id _).trans_le inf_le_right
  refine (Ranks.defect_le_add_of_shortExact₂ t).trans (add_le_add (sub_nonpos.1 (le_of_abs_le ((Ranks.abs_koszulHomologyLength_sub_le_sum_isoError f).trans_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => ?_))))) (by dsimp only; rw [sup_inf_self]))
  rw [isoError_eq, rank, fin.len_sp_obj_eq_toReal, (fin.mono le).len_sp_obj_eq_toReal, ← sum, Sub.row_sup, Sub.row_inf, QuaternionForms.Gauge.sup_self, QuaternionForms.Gauge.self_inf, Submodule.map_id]; ring

theorem Gives.koszulDefect_quotient_of_gives (k : Gives φ y m) (fix : ∀ s : Subring.center X.self.Ring, m.ring s = s) {η : ℝ≥0}
    (reg : (rowsFrom (A := native y) (G.row <| · • h) (N.row <| · • h) c).IsRegular 0 (y <| scalar am.axes ·) η) : Ranks.koszulHomologyLength₃ am.axes (G.sp N) (c • h) ≤ ↑((d + 2) * η) := by
  rw [k.axes am fix] at reg
  rw [← ENNReal.ofReal_le_coe, Hodge.koszulHomologyLength_eq_sum_homology]
  exact (Finset.sum_le_card_nsmul _ _ (η : ℝ≥0∞) fun q l => ((Inner.homology_subquotient_eq_mod fin ..).trans (homol_rows (y := y) (𝔸 := am.axes) q)).trans_le
    (by simpa using! reg 0 le_rfl q (Finset.mem_range_succ_iff.1 l))).trans_eq (by simp)

theorem Gives.abs_koszulHomologyLength_subquotient_sub_le (k : Gives φ y m) (up : 0 ≤ h.1) (l : a ≤ b) {η : ℝ≥0} (jump : ∀ n ≤ d + 1, ∀ S ∈ [G, N], Rk (S.row ((b + n) • h)) (S.row ((a + n) • h)) ≤ η) :
    |Ranks.koszulHomologyLength₃ am.axes (G.sp N) (a • h) - Ranks.koszulHomologyLength₃ am.axes (G.sp N) (b • h)| ≤ 2 ^ (d + 1) * ((d + 2) * (2 * η)) := Hodge.abs_koszulHomologyLength_sub_le_of_scalar (X.self.all.cen ((b - a) • h) 1) fun n o => by
  have e (x : ℝ) : x • h + n • am.axes.h = (x + n) • h := by rw [am.axes_h]; module
  have one := k (g := (b - a) • h) (X.self.all.one (smul_nonneg (sub_nonneg.2 l) up))
  simp only [map_one] at one
  rw [e, e, isoError_eq, fin.len_sp_obj_eq_toReal, fin.len_sp_obj_eq_toReal, fin.rank_act (by convert of_mem (F := X.self.all) ((b - a) • h) 1 using 2; exacts [by module, rfl]), show φ (X.self.all.cen ((b - a) • h) 1).1 = _ from one, Module.End.one_eq_id, Submodule.map_id]
  have p := ENNReal.toReal_le_add ((Rk.triangle _ _ (N.row ((b + n) • h))).trans (add_le_add (jump n o G (by simp)) le_rfl)) (by simp) (fin.ne_top _)
  have q := ENNReal.toReal_le_add ((Rk.triangle (G.row ((a + n) • h)) _ _).trans (add_le_add le_rfl (jump n o N (by simp)))) (fin.ne_top _) (by simp)
  change (Rk _ _).toReal + (Rk _ _).toReal - 2 * (Rk _ _).toReal ≤ _
  rw [ENNReal.coe_toReal] at p q; linarith only [p, q]

end

variable (f : X₀.Hom X pull) (l : Filter ι) {L : ι → Level X pull U} {𝕋 : ι → EvenSiteBaseChange X.self} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (𝕋 i).base.Cᵐᵒᵖ (V i)]
  {φ : ∀ i, X.self.all.Alg (L i).H →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)} (m : Mover X) (G : ∀ i, Sub (X.self.all.deg (L i).H) (φ i)) (N : ∀ i, Bool → Sub (X.self.all.deg (L i).H) (φ i))
  (n : ℕ) (η : ℝ≥0)

structure Alike where
  y (i : ι) : X.self.Fn →+* Module.End (𝕋 i).base.Cᵐᵒᵖ (V i)
  gives (i : ι) : Gives (φ i) (y i) m
  sound : m.IsSound
  fix (s : Subring.center X.self.Ring) : m.ring s = s
  proper (i : ι) : (L i).IsProper
  finite (i : ι) : (G i).IsFinite
  sum (i : ι) : N i false ⊔ N i true = G i
  bounded (t : ℝ) : ∃ b : ℝ≥0, ∀ᶠ i in l, Rk ((G i).row (t • (L i).p)) ⊥ ≤ b
  large : Diagonal.IsLarge U
  steady : ∀ t ∈ Set.Icc (1 / 4 : ℝ) n, ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ i in l, ∀ S ∈ insert (G i) (Set.range (N i)), Rk (S.row ((t + θ) • (L i).p)) (S.row ((t - θ) • (L i).p)) ≤ η
  B : (P → ℝ) → Set X.self.Fn
  base : IsBase (fun i => (L i).Z.1) (fun i => ⟨(L i).p.1, (L i).ample.nef⟩) B
  toric (i : ι) : IsToric B (L i).Z
  cleared (i : ι) : AreCleared B (L i).Z fun e => .map f.change.hom ((X₀.self.nearby (e • (L i).z.1)).comap X₀.self.embed)
  F : Set X.F
  turns : ∃ S, Nonempty (Turns S F) ∧ ∀ D, B D ⊆ S
  𝓣 : Finset ℝ
  δ : ℝ≥0
  small : 0 < δ ∧ 𝓣.card * (δ + δ) + δ ≤ η
  Φ : ℝ → ℝ → ∀ i, Submodule (𝕋 i).base.Cᵐᵒᵖ (V i)
  kept : IsKept l U (fun i => (L i).Z.1) (native <| y ·) (fun i => (L i).lattice (G i)) B 𝓣 δ Φ F
  ties : ∀ t ∈ 𝓣, t ∈ Set.Icc (1 / 4 : ℝ) n ∧ ∀ᶠ i in l, IsNearIsoToQuotients ((G i).row (t • (L i).p)) (Φ t t i) (N i · |>.row (t • (L i).p)) η
  dense : ∀ᶠ i in l, ∀ t ∈ Set.Icc (1 / 4 : ℝ) n, ∃ a ∈ 𝓣, ∃ b ∈ 𝓣, t ∈ Set.Icc a b ∧ ∀ k, letI r (S : Sub _ (φ i)) (t : ℝ) := S.row (t • (L i).p)
    Rk (r (G i) t) (r (G i) a ⊔ r (N i k) t) ≤ η ∧ Rk (r (G i) t ⊓ r (N i k) b) (r (N i k) t) ≤ η

namespace Alike

variable {f l m G N n η} (A : Alike f l m G N n η)
include A

theorem sub (i k) : N i k ≤ G i := (k.rec le_sup_left le_sup_right : N i k ≤ _).trans (A.sum i).le

theorem pos : 0 < η := A.small.1.trans_le (le_add_self.trans A.small.2)

variable [l.NeBot]

theorem isPair : IsPair l U (native <| A.y ·) (fun i => (L i).lattice (G i)) (fun k i => (L i).lattice (N i k)) η (1 / 4) n := by
  have ray {S} (le : S ≤ G) : IsRay l U (native <| A.y ·) fun i => (L i).lattice (S i) := {
    nef := l.nonempty_of_neBot.elim (L · |>.nef)
    large := A.large
    le i := (L i).fixed.ge.trans (le_add_of_nonneg_right (A.proper i).base.1)
    lattice i := ⟨fun a b s k => show _ ≤ Submodule.comap (A.y i _) _ from A.gives i (g := (L i).down b - (L i).down a) k ▸ (S i).stable (of_mem ..), fun a => (gauge_eq ..).trans_ne ((A.finite i).mono (le i) ((L i).down a))⟩
    bounded t := (A.bounded t).imp fun _ k => k.mono fun i k => (gauge_eq ..).trans_le ((Rk.mono_left (le i _)).trans k) }
  refine ⟨ray le_rfl, fun k => ray (A.sub · k), fun S o t k => (A.steady t k).mono fun _ k => k.mono fun i k => (gauge_eq ..).trans_le ?_⟩
  obtain rfl | ⟨j, rfl⟩ := o; exacts [k _ (.inl rfl), k _ (.inr ⟨j, rfl⟩)]

theorem exists_tied : ∃ (κ : Type) (𝓚 : Filter κ) (s : κ → ι) (θ : κ → Twister X) (Z : _), 𝓚.NeBot ∧ (∀ ⦃p : _ → _ → Prop⦄, (∀ θ, ∀ᶠ i in l, p θ i) → ∀ᶠ j in 𝓚, p (θ j) (s j)) ∧
    IsTied 𝓚 U (fun j => (L (s j)).Z.1) (fun j => along (along (native (A.y (s j))) (θ j).fn) Grand.Variety.ev) (fun j => (L _).lattice (G (s j))) (fun k j => (L _).lattice (N (s j) k))
      A.B (14 * η) (1 / 4) n Z := by
  obtain ⟨S, ⟨T⟩, sub⟩ := A.turns
  obtain ⟨κ, 𝓚, σ, Z, ne, lim, tied⟩ := A.kept.exists_tied A.isPair T A.base sub A.small.1 n.cast_nonneg A.small.2 A.ties (by simpa only [gauge_eq] using! A.dense) fun k i _ => A.sub i k _
  exact ⟨κ, 𝓚, _, _, Z, ne, fun p k => lim.eventually (p := fun j => p (T.θ j.1) j.2) (eventually_curry_iff.2 (.of_forall fun j => k (T.θ j))), tied⟩

theorem regular_at {c : ℝ} (low : 1 / 4 < c) (high : c + beyond d (beyond d 0) ≤ n)
    (reg : ∀ᶠ i in l, ∀ k ≤ beyond d (beyond d 0), Ranks.koszulHomologyLength₃ (L i).ample.axes ((G i).sp (N i false)) ((c + k) • (L i).p) ≤ η) :
    ∃ᶠ i in l, ∀ k, Ranks.koszulHomologyLength₃ (L i).ample.axes ((G i).sp (N i k)) (c • (L i).p) ≤ ↑((d + 2) * (twistComparisonConstantCost d * (14 * η))) := by
  obtain ⟨κ, 𝓚, s, θ, Z, _, slow, tied⟩ := A.exists_tied
  have lim : Tendsto s 𝓚 l := fun S k => slow (p := fun _ i => i ∈ S) fun _ => k
  have up : η ≤ 14 * η := le_mul_of_one_le_left η.2 (by norm_num)
  have pair := A.isPair.comp lim up
  have cross := IsTied.regular (A := fun j => native (A.y (s j))) (φ := θ) (K := 0) (c := c) tied pair
    (fun j => ⟨congrArg (· + (L (s j)).Z.1) (L (s j)).fixed, (A.proper _).base.2, (A.proper _).base.1, A.toric _⟩) (A.pos.trans_le up) ⟨by norm_num, low⟩ high
  refine lim.frequently (Eventually.frequently (((lim.eventually reg).and cross).mono fun j ⟨reg, cross⟩ k => ?_))
  have old := (A.gives (s j)).regular (η := ↑(14 * η)) (L _).ample (A.finite _) A.fix fun k p => (reg k p).trans up
  rw [ENNReal.ofReal_coe_nnreal] at old
  have new := cross (generate (L (s j)).ample) (j := false) old k
  exact (A.gives _).koszulDefect_quotient_of_gives _ (A.finite _) A.fix (by rw [ENNReal.coe_mul, ENNReal.coe_natCast]; exact new)

variable (d) in
def cost : ℝ := 2 * ((d + 2) * (twistComparisonConstantCost d * 14) + 2 * (2 ^ (d + 1) * ((d + 2) * 2))) + 14

omit A in
theorem cost_fourteen_le_constant : 14 ≤ cost d := le_add_of_nonneg_left (by positivity)

omit A in
set_option maxHeartbeats 500000 in
theorem regular {𝒰 : Ultrafilter ι} (A : Alike f 𝒰 m G N n η) {r : ℕ} (far : r + beyond d (beyond d 0) ≤ n)
    (reg : ∀ᶠ i in 𝒰, ∀ x ∈ Set.Icc (1 / 2 : ℝ) n, Ranks.koszulHomologyLength₃ (L i).ample.axes ((G i).sp (N i false)) (x • (L i).p) ≤ η) :
    ∀ᶠ i in 𝒰, ∀ x ∈ Set.Icc (1 / 2 : ℝ) r, ∀ S ∈ insert (N i false ⊓ N i true) (Set.range (N i)), Ranks.koszulHomologyLength₃ (L i).ample.axes ((G i).sp S) (x • (L i).p) ≤ cost d * η := by
  suffices ∀ c ∈ Set.Icc (1 / 2 : ℝ) r, ∀ᶠ p : ι × ℝ in 𝒰.1 ×ˢ 𝓝 c, ∀ k, Ranks.koszulHomologyLength₃ (L p.1).ample.axes ((G p.1).sp (N p.1 k)) (p.2 • (L p.1).p) ≤ cost d * η / 2 by
    refine (Eventually.curry (isCompact_Icc.mem_prod_nhdsSet_of_forall this)).mono fun i k x o => ?_
    replace k := k.self_of_nhdsSet x o
    exact Set.forall_mem_insert.2 ⟨(koszulHomologyLength_subquotient_inf_le _ (A.finite i) (A.sum i) _).trans ((add_le_add (k _) (k _)).trans_eq (add_halves _)),
      Set.forall_mem_range.2 fun j => (k j).trans (half_le_self (by unfold cost; positivity))⟩
  intro c o
  have row {k : ℕ} (p : k ≤ beyond d (beyond d 0)) : c + k ∈ Set.Icc (1 / 2 : ℝ) n := ⟨le_add_of_le_of_nonneg o.1 k.cast_nonneg, by grw [o.2, p]; exact_mod_cast far⟩
  have here := Ultrafilter.frequently_iff_eventually.1 (A.regular_at (by linarith [o.1]) (row le_rfl).2 (reg.mono fun _ reg _ p => reg _ (row p)))
  obtain ⟨t, steady, (p : 0 < t)⟩ := (((Set.finite_Iic (d + 1)).eventually_all.2 fun k (p : k ≤ d + 1) =>
    A.steady (c + k) (Set.Icc_subset_Icc_left (by norm_num) (row (by unfold beyond; nlinarith)))).and eventually_mem_nhdsWithin).exists
  filter_upwards [(here.and ((Set.finite_Iic _).eventually_all.2 steady)).prod_mk (Icc_mem_nhds (sub_lt_self c p) (lt_add_of_pos_right c p))] with ⟨i, x⟩ ⟨⟨here, steady⟩, near⟩ k
  have up := (A.proper i).nonneg
  have move {x} (o : x ∈ Set.Icc (c - t) (c + t)) := abs_le.1 <| (A.gives i).abs_koszulHomologyLength_subquotient_sub_le (N := N i k) (η := η) (L i).ample (A.finite i) up o.1 fun j q => by
    have le : x + j ≤ c + j + t := by linarith [o.2]
    rw [sub_add_eq_add_sub]
    exact List.forall_mem_cons.2 ⟨(Rk.mono_left (((A.gives i).climbs up (G i)).mono le)).trans (steady j q _ (.inl rfl)),
      List.forall_mem_singleton.2 ((Rk.mono_left (((A.gives i).climbs up (N i k)).mono le)).trans (steady j q _ (.inr ⟨k, rfl⟩)))⟩
  have := here k; push_cast at this; unfold cost
  linarith only [η.coe_nonneg, this, (move near).1, (move ⟨sub_le_self c p.le, le_add_of_nonneg_right p.le⟩).2]

end Alike

end FormsAsCovers.Summit.Robustness.Compare
