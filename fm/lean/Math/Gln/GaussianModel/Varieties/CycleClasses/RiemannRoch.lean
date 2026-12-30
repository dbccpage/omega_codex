import Gln.GaussianModel.Varieties.CycleClasses.BaseChange
import Gln.GaussianModel.Varieties.CycleClasses.Duality
import Gln.GaussianModel.Varieties.Product.RegularCycleSpan

namespace GaussianVarieties.Germs
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety GaussianVarieties.Class Finset

variable {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (X : Variety Qbar) {S : Blocks} [e : Embedded X S]
  {γ : Germs F R} [Fintype α] {W : Problem S F α} {a : S.ι → ℝ}

theorem tests_sum_eq_zero_iff_sum_cl_eq_zero [IsHard (lin F)] [γ.HasSections] {ι : Type*} {α : ι → Type} [∀ i, Fintype (α i)] (s : Finset ι) (c : ι → ℝ) {W : ∀ i, Problem S F (α i)} (h : ∀ i, γ.IsCycle (W i)) :
    (∃ a, ∀ μ grid C, (∀ b ∈ grid, a ≤ b) → γ.IsTest μ grid C → ∑ i ∈ s, c i * limUnder atTop (fun s => μ ((W i).part s)) = 0) ↔ ∑ i ∈ s, c i • γ.cl X (W i) = 0 := by
  classical
  obtain ⟨b, z⟩ := ((tendsto_const_atTop.comp tendsto_natCast_atTop_atTop).eventually_forall_ge_atTop ((s.eventually_all.2 fun i _ => h i).and eventually_pos)).exists
  refine ⟨fun ⟨a, k⟩ => (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun ℓ => ?_, fun o => ?_⟩
  · obtain ⟨μ, grid, C, t, l, h⟩ := γ.exists_test ℓ (a ⊔ fun _ => b)
    rw [← k μ grid C (le_sup_left.trans <| l · ·) t, map_sum]
    exact sum_congr rfl fun i m => (map_smul ..).trans (congrArg (c i * ·) (h _ _ fun a l => (z a (le_sup_right.trans l)).1 i m).limUnder_eq.symm)
  choose V l count d using fun i => γ.exists_countable (W i)
  let j (k) := (s.equivFin.symm k).1
  have sum {M : Type} [AddCommMonoid M] (f : ι → M) : ∑ k, f (j k) = ∑ i ∈ s, f i := (s.equivFin.symm.sum_comp (f ·)).trans (sum_coe_sort ..)
  obtain ⟨a, k⟩ := killed_of_cl (X := X) (γ := γ) (c := c ∘ j) (W := (V <| j ·)) (a₀ := b)
    (fun k => ⟨count _, fun a m => (defect_of_subset (l _) (d _) (z a m).2).trans ((z a m).1 _ (s.equivFin.symm k).2)⟩)
    ((sum fun i => c i • γ.cl X (V i)).trans (by simpa only [((h _).of_subset X (l _) (d _)).2]))
  refine ⟨(fun _ => a) ⊔ fun _ => b, fun μ grid C g t => .trans (.trans (sum_congr rfl fun i m => ?_) (sum fun i => c i * limUnder atTop fun s => μ ((V i).part s)).symm)
    (k μ grid C t (le_sup_left.trans <| g · ·))⟩
  rw [t.limit_of_subset (l i) (d i) fun a k => (z a (le_sup_right.trans (g a k))).imp_left (· i m)]

theorem IsCycle.eventually_eq [IsHard (lin F)] [γ.HasSections] (h : γ.IsCycle W) {J : Type} {l : Filter J} (ν : J → ∀ ⦃α : Type⦄ [Fintype α], Problem S F α → ℝ) (y : J → Λ X γ)
    (test : ∀ a, ∀ᶠ b in l, ∃ grid C, (∀ c ∈ grid, a ≤ c) ∧ γ.IsTest (ν b) grid C)
    (lim : ∀ b (α : Type) [Fintype α] (W : Problem S F α), Tendsto (fun s => ν b (W.part s)) atTop (𝓝 (ν b W))) {s} (span : Submodule.span ℝ s = ⊤)
    (eq : ∀ x ∈ s, ∃ V : Problem S F Unit, γ.IsCycle V ∧ γ.cl X V = x ∧ ∀ᶠ b in l, ν b V = Λ.chi (y b * x)) : ∀ᶠ b in l, ν b W = Λ.chi (y b * γ.cl X W) := by
  obtain ⟨n, c, x, sum⟩ := Submodule.mem_span_set'.1 (span.ge (x := γ.cl X W) trivial)
  choose V cyc cl dim using fun k => eq _ (x k).2
  let f : Option (Fin n) → Σ (α : Type) (_ : Fintype α), {W : Problem S F α // γ.IsCycle W} := fun | none => ⟨α, _, W, h⟩ | some k => ⟨Unit, _, V k, cyc k⟩
  let (k : Option (Fin n)) := (f k).2.1
  obtain ⟨a, k⟩ := (tests_sum_eq_zero_iff_sum_cl_eq_zero X univ (·.elim (-1) c) (f · |>.2.2.2)).2 (by simp [f, cl, sum])
  filter_upwards [test a, eventually_all.2 dim] with b ⟨grid, C, l, t⟩ d
  have := k _ grid C l t
  simp only [(lim ..).limUnder_eq] at this
  simpa [f, ← sum, mul_sum, d, neg_add_eq_zero] using this

theorem IsCycle.eventually_dim (h : γ.IsCycle W) : ∀ᶠ a in atTop, γ.dim W a = Λ.chi (Λ.line X γ (S.round a) * γ.cl X W) := by
  refine (((γ.toAll.isCycle_map W).2 h).eventually_eq X (fun a _ _ W => γ.all.dim W a) (fun a => Λ.line X _ (S.round a))
    (fun a => (eventually_ge_atTop a).mono fun b l => ⟨_, _, by simpa, γ.all.isTest_dim b⟩) (fun _ _ _ _ => γ.all.tendsto_dim_part ..)
    (Product.span_isFilledByRegularSheaves_eq_top X γ.all Function.surjective_id) ?_).mono fun a k => ?_
  · rintro _ (rfl | ⟨V, h⟩)
    swap; · exact ⟨V, h.isCycle, h.cl_eq, h.dim⟩
    have c := cutsOut_empty X γ.all
    exact ⟨_, c.isCycle, c.cl_eq (limCl_top X _), (c.tendsto.and c.good).mono fun a h => tendsto_nhds_unique h.1 (tendsto_share_chi (limCl_top X _) h.2)⟩
  rw [← γ.toAll.dim_map, k, h.cl_map X γ.toAll]
  exact tendsto_nhds_unique ((γ.all.limCl_line X a).mul (show γ.all.LimCl _ _ from (γ.cl X W).lim)).chi ((γ.limCl_line X a).mul (γ.cl X W).lim).chi

theorem dim_eq_chi (h : ∀ b ≥ a, γ.defect W b = 0) : γ.dim W a = Λ.chi (Λ.line X γ (fun j => if S.moving j then a j else ⌈a j⌉) * γ.cl X W) := by
  have line (a : S.ι → ℝ) : ∑ T : Finset (Fin (S.width + 1)), (-1 : ℝ) ^ #T • Λ.line X γ (S.round (a · + #T)) = 0 :=
    (LimCl.sum _ fun T _ => (γ.limCl_line X _).const_smul _).unique .zero fun i => by simp only [← degree_add, sum_twist]
  have top : Tendsto (fun n : ℕ => (a · + n)) atTop atTop := tendsto_atTop.2 fun b => eventually_all.2 fun j =>
    (tendsto_atTop_add_const_left _ (a j) tendsto_natCast_atTop_atTop).eventually_ge_atTop (b j)
  have := eq_zero_of_koszul (Fin (S.width + 1)) (b := 0) (f := fun n => γ.dim W (a · + n) - Λ.chi (Λ.line X γ (S.round (a · + n)) * γ.cl X W)) (fun n _ => by
      simpa [mul_sub, sum_mul, add_assoc] using congr($(γ.euler_eq_zero (h (a · + n) fun _ => le_add_of_nonneg_right n.cast_nonneg)) - Λ.chi ($(line (a · + n)) * γ.cl X W)))
    ((top.eventually (IsCycle.eventually_dim X (eventually_atTop.2 ⟨a, h⟩))).mono fun _ => sub_eq_zero.2)
  simpa [sub_eq_zero] using! this

end GaussianVarieties.Germs
