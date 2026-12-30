import Gln.GaussianModel.Varieties.CycleClasses.Negligible
import Gln.GaussianModel.Varieties.CycleClasses.BaseChange
import Gln.GaussianModel.Varieties.Product.RegularCycleSpan

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class GaussianVarieties.Class.Family

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {γ : Germs F R}

theorem Product.IsFilledByRegularSheaves.cl_eq {W} {x : Λ X γ} (h : IsFilledByRegularSheaves γ W x) : γ.cl X W = x := by
  obtain ⟨E, P, l, good, H⟩ := h.out
  obtain ⟨g, ⟨f, k⟩, good⟩ := (H.and (eventually_forall_ge_atTop.2 good)).exists
  obtain ⟨C, t, s⟩ := k
  have := has_of_good (M := E.twist (axesAt X γ id) g) (w := 1) (x := ray X γ g * x) (by simp) (fun i j _ => Mod.good_twist.2 (by rw [← add_smul]; exact good _ (by omega) i))
    (fun j _ => by
      rw [Order.times_one]
      exact Order.le _ (f.small (j + g) (by omega)) fun i => by rw [dim_twist, ← add_smul, (t i).dim]; exact le_add_of_nonneg_right (dim_nonneg ..))
    ((limCl_ray l g).congr (by simp))
  exact ((f.hasClass h.isCycle).unique ((hasClass_seq t).1 (eventually_atTop.2 ⟨g, fun _ => this.mono⟩)
    (hasClass_zero (by simp) (Order.times_one _ ▸ eventually_atTop.2 ⟨g, s⟩)))).trans (add_zero x)

theorem Class.computes_dim : Computes (X := X) (γ := γ) (fun _ M => dim M 0) Λ.chi.1 := by
  refine ⟨⟨fun o s => o.le (s 0 le_rfl) (by simp [abs_of_nonneg (dim_nonneg ..)]), fun o _ _ _ _ _ =>
    ⟨o.le o.zero fun c => by simp [c.seq.dim], Order.le _ (Order.zero _) fun c => by rw [dim_pi]; simp⟩⟩, fun E w x _ g _ l => l.chi.congr fun i => ?_⟩
  have k : (E i).Good 0 := by simpa using g i 0 le_rfl
  rw [map_smul, ClassSpace.chi_cl (EventuallyRegularSections.isSheaf (γ.stages S).ample (M := E) (eventually_atTop.2 ⟨0, fun j l i => g i j l⟩) i), (Rep.Fine.of_good k inferInstance inferInstance).chi,
    Rep.dimH_of_good k, smul_eq_mul, inv_mul_eq_div]; rfl

namespace Germs

section
variable [IsHard (lin F)] [γ.HasSections] {K : Type} [Fintype K] {α : K → Type} [∀ k, Fintype (α k)] {c : K → ℝ} {W : ∀ k, Problem S F (α k)} {a₀ : ℕ}

theorem killed_of_dot (r : ∀ k, γ.RegularFrom a₀ (W k)) (h : ∀ y, Λ.dot y (∑ k, c k • γ.cl X (W k)) = 0) : ∃ b, γ.Killed c W b := by
  classical
  have has (X) [Embedded X S] (k) := (follows_of_regularFrom (X := X) (r k)).hasClass (eventually_atTop.2 ⟨_, (r k).defect⟩)
  have m := isMap_transport X (S.var Qbar)
  have (k : K) := (has (S.var Qbar) k).unique (eventually_atTop.2 ⟨_, fun _ => (Has.rename m (follows_of_regularFrom (X := X) (r k)).finite
    (by simpa only [reindex_refl] using (has X k).exists.choose_spec)).mono⟩)
  refine (negligible r fun y => by simpa [this, Λ.dot_push] using h _).killed r ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_all.2 (has X)), eventually_ge_atTop a₀] with a H l
  have (k : K) : γ.dim (W k) (fun _ => a) = Λ.dot (ray X γ a) (γ.cl X (W k)) := tendsto_nhds_unique ((follows_of_regularFrom (X := X) (r k)).tendsto a (by omega))
    (by simpa [Λ.dot_def] using (H k).tendsto computes_dim)
  simpa [this] using h (ray X γ a)

theorem killed_of_cl (r : ∀ k, γ.RegularFrom a₀ (W k)) (h : ∑ k, c k • γ.cl X (W k) = 0) : ∃ b, γ.Killed c W b := killed_of_dot (X := X) r fun _ => by rw [h, map_zero]

end

variable (X γ) in
theorem cl_empty : γ.IsCycle (∅ : Problem S F Unit) ∧ γ.cl X (∅ : Problem S F Unit) = 1 := by
  simpa using And.intro (cutsOut_empty X γ).isCycle ((cutsOut_empty X γ).cl_eq (limCl_top X _))

variable (X γ) in
theorem span_unit (h : Function.Surjective γ.emb) : Submodule.span ℝ (γ.cl X '' {W : Problem S F Unit | W.Countable ∧ γ.IsCycle W}) = ⊤ :=
  top_unique ((Product.span_isFilledByRegularSheaves_eq_top X γ h).ge.trans (Submodule.span_mono (Set.insert_subset ⟨∅, ⟨Set.countable_empty, (cl_empty X γ).1⟩, (cl_empty X γ).2⟩
    fun _ ⟨W, h⟩ => ⟨W, ⟨h.countable, h.isCycle⟩, h.cl_eq⟩)))

variable (X γ) in
theorem span_cl (h : Function.Surjective γ.emb) : Submodule.span ℝ {x | ∃ (α : Type) (_ : Fintype α) (W : Problem S F α), W.Countable ∧ γ.IsCycle W ∧ γ.cl X W = x} = ⊤ :=
  top_unique ((span_unit X γ h).ge.trans (Submodule.span_mono fun _ ⟨W, h, e⟩ => ⟨_, _, W, h.1, h.2, e⟩))

end Germs

theorem Λ.eq_zero_of_dot {x : Λ X γ} (h : ∀ y, dot x y = 0) : x = 0 := by
  obtain ⟨s, m, c, eq⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).1 ((γ.all.span_unit X Function.surjective_id).ge (Submodule.mem_top (x := x)))
  choose a z using fun W : s => (m W.2).2.exists_nat
  have r (W : s) : γ.all.RegularFrom (Finset.univ.sup a) W.1 := ⟨(m W.2).1, fun b l => z W b fun k => le_trans (mod_cast Finset.le_sup (Finset.mem_univ W)) (l k)⟩
  obtain ⟨b, k⟩ := Germs.killed_of_dot (X := X) (c := c) r fun y => by
    rw [eq, dot_comm]
    exact (tendsto_nhds_unique ((Λ.lim (γ := γ.all) x).dot y.lim) (x.lim.dot (Λ.lim (γ := γ) y))).trans (h y)
  refine (Module.forall_dual_apply_eq_zero_iff ℝ (V := Λ X γ.all) x).1 fun ℓ => ?_
  obtain ⟨μ, grid, C, t, high, v⟩ := γ.all.exists_test ℓ fun _ => (b + Finset.univ.sup a : ℕ)
  rw [← eq, ← k μ grid C t fun x m j => le_trans (by simp) (high x m j), map_sum]
  exact Finset.sum_congr rfl fun W _ => (map_smul ..).trans (congrArg _ (v _ W.1 fun x l => (r W).defect x fun j => le_trans (by simp) (l j)).limUnder_eq.symm)

end GaussianVarieties
