import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ProductAtLevel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Tests.Filtration Finset Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (irreg Below)
open FormsAsCovers.Shear (tw sec)
open Hodge (gaugeOf)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X E F Q : 𝔸.Mod R} {x : Subring.center B} {g h k : G} {c y ε : ℝ}

theorem irreg_tw (X : 𝔸.Mod R) (e g) : irreg ((tw 𝔸 R e).obj X) g = irreg X (g + e) := by simp [irreg, Tests.Mods.row_tw, Language.Thick.len_coh]

theorem sec_twisted (e : sec x g X = 0) (a : G) : sec x g ((tw _ _ a).obj X) = 0 := by
  have := (𝔸.toTwist_twist R x X.obj (add_comm a g)).trans (𝔸.twist_map_toTwist R x X.obj rfl).symm
  rw [show (𝔸.toTwist R x g).app X.obj = 0 from congrArg (·.hom) e, Functor.map_zero, zero_comp] at this
  exact ObjectProperty.hom_ext _ (zero_of_comp_mono _ this)

variable [Module ℝ G] {A : FormsAsCovers.Language.Rich 𝔸}

theorem below_first (b : Below A h c 1 Q F) (t : IsExt E F Q) : Below A h (c + 1) 1 E F :=
  ⟨one_pos, by linarith [b.2], by linarith [b.size, (isSize_size h).le₁ t], fun {_ g} s p l d => by
    linarith [b.loss s p l d, (isSize_loss h g s).le₁ t, mul_nonneg p (size_nonneg h F)]⟩

def Plan.cost (p : Plan) (r : ℕ) : ℝ := Transport.cost r 1 * (Transport.cost r 1 * (p.C * Transport.cost r 2))

theorem Plan.cost_errorConstant_nonneg (p : Plan) (r) : 0 ≤ p.cost r := by have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r 2; unfold Plan.cost; positivity

theorem Plan.Smoothed.below {p : Plan} (s : p.Smoothed (y • k) A ε Q E) (m : y ∈ Set.Icc 1 2) (d : Dom A k g) : Below A k (p.cost r) 1 ((tw _ _ g).obj E) Q := by
  have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r 2; have pos := one_pos.trans_le m.1; have nef := A.nef.smul_mem pos.le d.nef
  have u : Dom A ((1 : ℝ) • y • k) k := (Dom.of_abs (x := 1) d.nef (abs_one.trans_le m.1)).congr
  have v := Dom.of_abs d.nef ((abs_of_pos pos).trans_le m.2)
  refine ⟨one_pos, p.cost_errorConstant_nonneg r, ?_, fun {δ _} t z _ _ => le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg z (size_nonneg ..))) (p.cost_errorConstant_nonneg r))⟩
  · grw [size_tw (K := 1) d.nef (by simpa), size_le nef u, s.size, size_le d.nef v, Plan.cost]; linarith only
  · grw [loss_tw (K := 1) d.nef (by simpa), loss_le nef u, s.loss, loss_le d.nef v, Plan.cost]; linarith only
end

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {a g k : Deg H} {F Q : Y.Cx H} {c θ : ℝ}

theorem gaugeOf_nonneg (p : 0 ≤ θ) : 0 ≤ gaugeOf k θ F := add_nonneg (thin_nonneg ..) (mul_nonneg p (size_nonneg ..))

theorem tendsto_gaugeOf (t : IsThick F) (nef : IsConvex k.1) : Tendsto (gaugeOf k · F) (𝓝[>] 0) (𝓝 0) := by
  simpa using! (t.tendsto nef).add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size k F))

theorem gaugeOf_le (b : Below (Y.all.rich H) k c 1 Q F) (nef : IsConvex k.1) (m : θ ∈ Set.Ioc 0 1) : gaugeOf k θ Q ≤ 2 * c * gaugeOf k θ F := by
  have := b.2; have z : 0 ≤ Hodge.thinOf k θ F := thin_nonneg ..
  have le : Hodge.thinOf k θ Q ≤ c * gaugeOf k θ F := thin_le_of (mul_nonneg this (gaugeOf_nonneg m.1.le)) fun s u n =>
    (one_mul _).ge.trans ((b.loss s m.1.le m.2 (.refl ((Y.all.rich H).nef.smul_mem m.1.le nef))).trans (mul_le_mul_of_nonneg_left (add_le_add (loss_le_thin u n) le_rfl) this))
  unfold gaugeOf at le ⊢; linarith [mul_le_mul_of_nonneg_left b.size m.1.le, mul_nonneg this z]

theorem deeply_of_below {Y : ι → X.Over} {H : ι → (convex P).Convex} {l : Filter ι} {k : ∀ i, Deg (H i)} {F Q : ∀ i, (Y i).Cx (H i)} (deep : Hodge.HasDeepSizeBound l k F)
    (b : ∀ᶠ i in l, IsConvex (k i).1 ∧ Below ((Y i).all.rich (H i)) (k i) c 1 (Q i) (F i)) : Hodge.HasDeepSizeBound l k Q := fun ε z => by
  obtain ⟨δ, y, lt⟩ := exists_pos_mul_lt z (2 * c)
  filter_upwards [deep δ y, Ioc_mem_nhdsGT one_pos] with θ h m
  filter_upwards [h, b] with i h ⟨n, b⟩
  have := b.2
  grw [gaugeOf_le b n m, h, lt]

theorem loss_le_gaugeOf {D s} (b : Below (Y.all.rich H) k c 1 Q F) (fine : IsFine D ((d + 1 : ℝ) • k) F) (nef : IsConvex k.1) (m : θ ∈ Set.Ioc 0 (1 / 2)) (cv : IsConvex g.1)
    (dom : Dom (Y.all.rich H) (θ • k) g) (mem : s ∈ Y.all.sec g) (rank : 1 - θ ≤ ‖Y.fn s‖) : loss k g (Y.all.of g s) Q ≤ c * (3 + cost d 1) * gaugeOf k θ F := by
  have := b.2; have := cost_twist_constant_pos d 1; have := size_nonneg k F; have t : 0 ≤ Hodge.thinOf k θ F := thin_nonneg ..
  have one : θ ≤ 1 := by linarith only [m.2]
  have pos := m.1
  grw [← one_mul (loss ..), b.loss _ m.1.le one dom, loss_le_rank fine nef cv (one_smul ℝ k ▸ dom.of_le nef one) mem, Hodge.thin_le_thinOf (by exact nef) dom m.2, sub_le_comm.1 rank, gaugeOf, ← sub_nonneg]
  ring_nf; positivity

end FormsAsCovers.Summit.Robustness.Exact
