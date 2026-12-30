import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.LowerContinuousPart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.ThickComplexApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Transport.Frame (rowsOf finite_rowsOf irreg)
open Covers (In Cvx)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {E : Y.Cx H} {a b p : Deg H} {K θ : ℝ} {s η : ℝ≥0} {D : Set (P → ℝ)}

variable (p K θ s η D) in
structure IsReady (i : M ⟶ rowsOf E) : Prop extends IsThickPlainSubmodule i where
  steady (a : Deg H) : {x : ℝ | ¬IsSteady M (a + x • (convex P).polar H)}.Countable
  onto ⦃a : Deg H⦄ : In K p a → Rk ⊤ (i.app a).hom.range ≤ η
  size ⦃a : Deg H⦄ : In K p a → dim M a ≤ s
  kernels ⦃a : Deg H⦄ : In K p a → Kernels M a (θ • p) η
  grows ⦃a : Deg H⦄ : In K p a → dim M (a + θ • p) ≤ dim M a + 2 * η
  kills ⦃g : Deg H⦄ : g.1 ∈ D → ∀ a, reach M a (a + g) 1 = 0
  worth : IsNearThickComplex₂ p K η M E.obj.chi
  parameterCondition (w : ℝ) : IsFirm p w M

set_option maxHeartbeats 400000 in
theorem exists_ready (big : X.IsBig H) (am : IsAmple (Y.all.rich H) p) (pos : 0 ≤ θ) (up : 0 ≤ p.1) (has : (Values.kind Y H D).Has p E) (plain : IsPlain M) (u : M ⟶ rowsOf E)
    (near : ∀ a, In (K + 1) p a → irreg E a ≤ η ∧ Rk ⊤ (u.app a).hom.range ≤ η) (size : cost d K * Transport.size p E ≤ s) (thin : cost d K * thinAt p θ E ≤ ↑(η + η)) :
    ∃ (N : _) (i : N ⟶ rowsOf E), IsReady p K θ s (η + η) D i := by
  have thick := (Transport.isThick_iff am).2 has.thick
  obtain ⟨N, i, neat, coker⟩ := exists_isThickPlainSubmodule big thick u plain
  have fin : Rate.Fast.HasRows N := fun a => (neat.plain.isOver a).finite
  have onto ⦃a⦄ (m : In K p a) := coker a η ((Covers.eventually_narrow am one_pos).mono fun δ k =>
    (near _ ((m.add (In.of (Cvx.polar.smul k.1.le) k.2).neg).congr)).2)
  have le a : dim N a ≤ dim (rowsOf E) a := ENNReal.toReal_mono (finite_rowsOf E a) (finite_of_injective (neat.injective a))
  have rank a : Rk (i.app a).hom.range ⊥ = elen (N.obj a) := by rw [LinearMap.range_eq_map, ← Submodule.map_bot (i.app a).hom, Rk.map_eq (neat.injective a)]; rfl
  have ge ⦃a⦄ (m : In K p a) : dim (rowsOf E) a ≤ η + dim N a :=
    ENNReal.toReal_le_add (b := η) ((Rk.triangle ..).trans (add_le_add (onto m) (rank a).le)) ENNReal.coe_ne_top (fin a)
  refine ⟨N, i, neat, neat.countable big thick, fun a m => (onto m).trans (by simp), fun a m => ?_,
    fun a m => kernels_of_loss (neat.injective a) (fun _ x y => (loss_rowsOf am.nef m x y rfl).trans thin) rfl, fun a m => ?_, fun g m a => ?_, ⟨fin, E, ?_, ?_, rfl⟩, fun w ε pos => ?_⟩
  · grw [le, dim_rowsOf, Transport.len_le_row, Transport.row_le am.nef m, size]
  · have k := (loss_rowsOf (E := E) am.nef m (Y.all.one (smul_nonneg pos up)) isUnit_one (v := θ • p) rfl).trans thin
    rw [loss_eq (finite_rowsOf E _) (finite_rowsOf E _)] at k
    push_cast at k ⊢; linarith [le (a + θ • p), ge m, reach_le_left (b := a + θ • p) (s := 1) (finite_rowsOf E a), η.coe_nonneg]
  · have zero : (Language.Thick.coh 0 E).act a (a + g) (Y.all.of g 1) = 0 := by
      obtain ⟨_, e⟩ := Ranks.exists_twist E (a := a) (g := g) rfl
      have z : Shear.sec (Y.all.cen g 1) g E = 0 := has.kill ⟨g, Y.all.of g 1, of_mem .., fun y => (Subring.mem_center_iff.1 (Y.all.cen g 1).2 y).symm⟩ ⟨m, rfl⟩
      exact (e (Y.all.cen g 1)).symm.trans (by rw [z]; simp)
    rw [reach, add_sub_cancel_left, Rk.eq_zero, ENNReal.toReal_zero]
    rintro _ ⟨v, rfl⟩
    exact neat.injective _ (congr($(i.comm a (a + g) (Y.all.of g 1)) v).trans (.trans (by simp [zero]) (map_zero _).symm))
  · refine ⟨_, 𝟙 _, spMap fin (hasRows_rowModule _) i ≫ (pointRowsModuleIso _).symm.hom, fun a m => ?_⟩
    grw [isoError_iso, isoError_spMap, show erank (i.app a) = _ from (Rk.top_bot_subtype _).trans (rank a), show isoError ((𝟙 (sp fin) :).app a) = 0 from isoError_of_isIso (𝟙 _),
      (near a (In.mono m am.nef (by simp))).1]
    change 0 + (dim N a + dim (rowsOf E) a - 2 * dim N a) + _ ≤ _
    push_cast; linarith [ge m]
  · exact squeeze_zero' (.of_forall fun _ => Transport.loss_nonneg ..) (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) =>
      Transport.loss_le_thin (U := Transport.injective Y H) ⟨θ • p, 1, Y.all.one (smul_nonneg z.le up), isUnit_one, rfl⟩ (of_mem ..)) has.thick
  filter_upwards [(has.thick.const_mul (cost d w)).eventually_le_const (u := ε) (by simpa), self_mem_nhdsWithin] with θ l (z : 0 < θ) a m
  have k := kernels_of_loss (v := θ • p) (neat.injective a) (fun _ x y => (loss_rowsOf am.nef m x y rfl).trans l) rfl 1 (Y.all.one (smul_nonneg z.le up)) isUnit_one
  rwa [reach, add_sub_cancel_left, ← Rk.top_bot_subtype] at k

variable {P₀ ι : Type} [Divisors P₀] {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ} {l : Filter ι} {L : ι → Compare.Level X pull U} {Y : ι → X.Over} {E : ∀ i, (Y i).Cx (L i).H}

theorem eventually_ready {w} (h : Compare.IsSmooth l L w E) (far : K + 1 ≤ w) (up : ∀ i, 0 ≤ (L i).p.1) (size : ∀ᶠ i in l, cost d K * Transport.size (L i).p (E i) ≤ s) (pos : 0 < η) :
    ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in l, ∃ (N : _) (j : N ⟶ rowsOf (E i)), IsReady (L i).p K θ s η (L i).D j := by
  obtain ⟨rough, plain⟩ := h ↑(η / 2) (by positivity)
  have c := Transport.cost_twist_constant_pos d K
  filter_upwards [rough.deep (η / cost d K) (by positivity), self_mem_nhdsWithin] with θ deep (z : 0 < θ)
  filter_upwards [deep, rough.has, rough.regular, plain, size] with i deep has regular ⟨M, u, plain, off⟩ size
  rw [← add_halves η]
  refine exists_ready (L i).big (L i).ample z.le (up i) has plain u (fun a m => ?_) size ?_
  · replace m := m.mono (L i).ample.nef far
    exact ⟨regular a m, le_add_self.trans ((off a m).trans ENNReal.ofReal_coe_nnreal.le)⟩
  rw [add_halves, ← le_div_iff₀' c]; exact (le_add_of_nonneg_right (mul_nonneg z.le (Transport.size_nonneg ..))).trans deep

end FormsAsCovers.Summit.Robustness.RegularPairs
