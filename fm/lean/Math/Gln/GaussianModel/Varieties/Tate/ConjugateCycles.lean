import Gln.GaussianModel.Varieties.Tate.DefectContinuity
import Gln.GaussianModel.Varieties.Tate.DirectIntegral
import Gln.GaussianModel.Varieties.Statement.WeilCohomology

noncomputable section

namespace GaussianVarieties.Tate
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Problem Statement
open GaussianFoundations (Site)
open scoped Classical

variable {F R α : Type} [OpField F] [OpField R] [Algebra Qbar R] [Algebra Qbar F] [Fintype α] {γ : Germs F R} (T : OfCycles γ) {X : Factor}

def Mixes (ℓ : T.H X → ℂ) : Prop := ∃ A : Set Site, A.Countable ∧ ∀ (J α ι : Type) [Countable J] [Fintype α] [Fintype ι] (m : J → X.blocks.Mark) (e : ι → F) (x : ι → J → α → F),
  CompleteOrthogonalIdempotents e → (∀ i j a k, x i j a ⫫ e k) → (∀ i, Lies Aᶜ (e i) ∧ ∀ j a, Lies Aᶜ (x i j a)) → (∀ i, γ.IsCycle (family m (x i))) →
    ℓ (T.cl (family m fun j a => ∑ i, e i * x i j a)) = ∑ i, ‖e i‖ * ℓ (T.cl (family m (x i)))

theorem mixes (ℓ : Module.Dual ℂ (T.H X)) : Mixes T ℓ := by
  obtain ⟨y, rfl⟩ := (LinearMap.flip_surjective_iff₁ (B := (LinearMap.mul ℂ (T.H X)).compr₂ T.integral)).2
    ((injective_iff_map_eq_zero _).2 fun x h => T.poincare x (LinearMap.congr_fun h)) ℓ
  have cyc {J α ι : Type} [Fintype α] [Fintype ι] {m : J → X.blocks.Mark} {e : ι → F} {x : ι → J → α → F} (c : CompleteOrthogonalIdempotents e) (a : ∀ i j a k, x i j a ⫫ e k)
      (h : ∀ i, γ.IsCycle (family m (x i))) : γ.IsCycle (family m fun j a => ∑ i, e i * x i j a) :=
    (eventually_all.2 h).mono fun b h => ((adds_defect m γ b).mean c a).trans (by simp [h])
  let V : Submodule ℂ (T.H X) :=
    { carrier := {y | Mixes T fun x => T.integral (x * y)}
      zero_mem' := ⟨∅, by simp⟩
      add_mem' := fun ⟨A, a, h⟩ ⟨B, b, k⟩ => ⟨_, a.union b, fun J α ι _ _ _ m e x c p l z => by
        have {C} (s : (A ∪ B)ᶜ ⊆ C) (i) := And.intro ((l i).1.mono s) fun j a => ((l i).2 j a).mono s
        simp [mul_add, Finset.sum_add_distrib, h J α ι m e x c p (this (by simp)) z, k J α ι m e x c p (this (by simp)) z]⟩
      smul_mem' := fun t y ⟨A, a, h⟩ => ⟨A, a, fun J α ι _ _ _ m e x c p l z => by simp [h J α ι m e x c p l z, Finset.mul_sum, mul_left_comm]⟩ }
  refine DirectSum.Decomposition.inductionOn (T.deg X) (motive := (· ∈ V)) V.zero_mem (fun {j} y => ?_) (fun _ _ => V.add_mem) y
  obtain ⟨j, rfl | rfl⟩ := j.even_or_odd'
  on_goal 2 =>
    have (W : Cycle γ X) : T.integral (T.cl W.problem * y.1) = 0 := (iSup_le fun i x m => T.integral_eq_zero (SetLike.mul_mem_graded m y.2) (by omega) :
      ⨆ i, T.deg X (2 * i) ≤ (T.integral ∘ₗ .mulRight ℂ y.1).ker) (T.cl_mem W)
    exact ⟨∅, by simp, fun J α ι _ _ _ m e x c p _ z => (this ⟨_, Set.countable_range _, cyc c p z⟩).trans
      (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (this ⟨_, Set.countable_range _, z i⟩)).symm⟩
  refine Submodule.span_le.2 ?_ (T.span j y.2)
  rintro _ ⟨B, -, H, rfl⟩
  have := B.countable.to_subtype
  obtain ⟨A, a, lies⟩ := exists_lies fun b : B.problem => b.1.2
  refine ⟨A, a, fun J α ι _ _ _ m e x c p l z => ?_⟩
  have rr (x : J → α → F) (l : ∀ j a, Lies Aᶜ (x j a)) (z : γ.IsCycle (family m x)) : ∃ P : Polynomial ℂ, P.eval 0 = T.integral (T.cl (family m x) * T.cl B.problem) ∧
      ∀ᶠ a : ℝ in atTop, P.eval (a : ℂ) = γ.dim (tensor B.problem (family m x)) fun _ => a := by
    obtain ⟨t, e⟩ := H ⟨_, Set.countable_range _, z⟩ fun b h => Set.forall_mem_range.2 fun j => ⟨A, lies.apply ⟨b, h⟩, lies_pi.2 (l j)⟩
    have comm (x) : T.cl B.problem * x = x * T.cl B.problem := Submodule.iSup_induction _ (motive := fun b => b * x = x * b) (T.cl_mem B)
      (fun i b m => DirectSum.Decomposition.inductionOn (T.deg X) (motive := (Commute b ·)) (by simp) (fun y => by simpa [mul_assoc, commute_iff_eq] using T.commute m y.2) (fun _ _ => .add_right) x)
      (by simp) fun _ _ => Commute.add_left
    refine ⟨∑ k ∈ .range (X.d + 1), .X ^ k * .C (T.integral (T.cl (tensor B.problem (family m x)) * T.ω ^ k) / k.factorial), ?_,
      (T.riemann_roch ⟨tensor B.problem (family m x), (B.countable.image2 Set.countable_univ _).union ((Set.countable_range _).image2 Set.countable_univ _), t⟩).mono fun a h => .trans ?_ h.symm⟩
    exacts [by simpa [Polynomial.eval_finsetSum, Finset.sum_range_succ', comm] using congr(T.integral $e), by simp [Polynomial.eval_finsetSum, mul_comm_div, -Polynomial.X_pow_mul_C]]
  choose P P0 hP using fun i => rr _ (l i).2 (z i)
  obtain ⟨Q, Q0, hQ⟩ := rr _ (fun j a => sum_mem (S := lying F _) fun i _ => mul_mem (l i).1 ((l i).2 j a)) (cyc c p z)
  suffices Q = ∑ i, .C (‖e i‖ : ℂ) * P i by simpa [Polynomial.eval_finsetSum, P0, Q0] using congr(($this).eval 0)
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injOn_mapsTo Complex.ofReal_injective.injOn (fun a h => ?_)
    (frequently_cofinite_iff_infinite.1 ((hQ.and (eventually_all.2 hP)).frequently.filter_mono atTop_le_cofinite)))
  let n : B.problem × α ⊕ J × B.α → X.blocks.Mark := Sum.elim (·.1.1.1) (m ·.1)
  let t (x : J → α → F) : B.problem × α ⊕ J × B.α → B.α × α → F := Sum.elim (fun q b => if b.2 = q.2 then q.1.1.2 b.1 else 0) fun q b => if b.1 = q.2 then x q.1 b.2 else 0
  have ht (x) : tensor B.problem (family m x) = family n (t x) := by ext; simp [tensor, n, t]
  have off (b : B.problem) (a k) : b.1.2 a ⫫ e k := ⟨A, (lies.apply b).apply a, (l k).1⟩
  have := (adds_dim n γ fun _ => a).mean c (x := fun i => t (x i)) <| by rintro i (j | j) a k <;> simp [t, apply_ite (· ⫫ e k), off, p]
  rw [show (fun j a => ∑ i, e i * t (x i) j a) = t fun j a => ∑ i, e i * x i j a by ext (j | j) a <;> simp [t, ← Finset.sum_mul, c.complete]] at this
  simp [Polynomial.eval_finsetSum, h.1, h.2, ht, this]

variable (X) in
def CoordinatesAreTests : Prop := ∀ (ℓ : Module.Dual ℂ (T.H X)) a₀, ∃ μ grid C, γ.IsTest (S := X.blocks) μ grid C ∧ (∀ a ∈ grid, a₀ ≤ a) ∧
  ∀ (α : Type) [Fintype α] (W : Problem X.blocks F α), (∀ a ≥ a₀, γ.defect W a = 0) → Tendsto (fun s => μ (α := α) (W.part s)) atTop (𝓝 (ℓ (T.cl W)).re)

variable {T} {G J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {K : Type} [OpField K] {φ : K →ₒ F} {ρ : OpAction G F}

theorem CoordinatesAreTests.exists_integral (test : CoordinatesAreTests T X) (o : ρ.Over φ) (f : ρ.Faithful) (ℓ : Module.Dual ℂ (T.H X)) [Countable J] (m : J → X.blocks.Mark) {x : G → J → α → F}
    (c : Continuous x) {A : Set Site} (s : A.Countable) (l : ∀ g j a, Lies (A \ (mixes T ℓ).choose) (x g j a)) {a₀} {D : _ → ℝ} {b : ℝ}
    (h : ∀ g, ∀ a ≥ a₀, γ.defect (family m (x g)) a = 0 ∧ γ.dim (family m (x g)) a = D a) (v : ∀ g, (ℓ (T.cl (family m (x g)))).re = b) :
    ∃ z : J → α → F, γ.IsCycle (family m z) ∧ (ℓ (T.cl (family m z))).re = b ∧ ∀ h j k a, (∀ g, ρ h (x g j a) = x (h * g) k a) → ρ h (z j a) = z k a := by
  obtain ⟨count, mix⟩ := (mixes T ℓ).choose_spec
  generalize (mixes T ℓ).choose = B at *
  obtain ⟨ι, _, e, g, z, E, t, inv⟩ := Tate.exists_integral o f (x := fun g (p : J × α) => x g p.1 p.2) (by fun_prop) (s.union count) fun g p => (l ..).mono (by grind)
  have ap (n g j a k) : x g j a ⫫ e n k := ⟨_, (l ..).mono (by grind), (E n).2 k⟩
  let y (n j a) := ∑ i, e n i * x (g n i) j a
  have reg (n a) (l : a ≥ a₀) : γ.defect (family m (y n)) a = 0 := ((adds_defect m γ a).mean (E n).1 fun _ => ap n _).trans (by simp [h _ a l])
  have dim (n a) (l : a ≥ a₀) : γ.dim (family m (y n)) a = D a := ((adds_dim m γ a).mean (E n).1 fun _ => ap n _).trans (by simp [h _ a l, ← Finset.sum_mul, sum_rank (E n).1])
  have lim (a l) := tendsto_dim_union γ (z := z.curry) (tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => t (j, a)) (dim · a l) fun ε p => by
    have anti {s t : Finset J} (k : s ≤ t) (g) := γ.dim_anti (a := a) (W := family (fun j : s => m j) (x g ·)) (W' := family (fun j : t => m j) (x g ·))
      (Set.range_subset_iff.2 fun j => ⟨⟨j, k j.2⟩, rfl⟩)
    obtain ⟨s, k⟩ := isCompact_univ.elim_directed_cover (fun s : Finset J => {g | γ.dim (family (fun j : s => m j) (x g ·)) a < D a + ε})
      (fun s => isOpen_lt ((continuous_dim γ _).comp (by fun_prop)) continuous_const)
      (fun g _ => Set.mem_iUnion.2 ((tendsto_finite m γ (tame_size a) (x g)).eventually_lt_const ((h g a l).2.trans_lt (lt_add_of_pos_right _ p))).exists)
      (Monotone.directed_le fun s t k g => (anti k g).trans_lt)
    filter_upwards [eventually_ge_atTop s] with t le n
    refine ((adds_dim _ γ a).mean (E n).1 (x := fun i (j : t) => x (g n i) j) fun _ _ => ap n _ _).trans_le ((Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((anti le _).trans (le_of_lt (k (Set.mem_univ (g n i))))) (norm_nonneg _)).trans (by simp [← Finset.sum_mul, sum_rank (E n).1]))
  have dist (a) (l : a ≥ a₀) : Tendsto (fun n => distance γ (family m (y n)) (family m z.curry) a) atTop (𝓝 0) := by
    simpa [distance, dim _ a l, (lim a l).1] using ((lim a l).2.const_sub (D a)).add ((lim a l).2.const_sub (D a))
  have cyc (a) (l : a ≥ a₀) : γ.defect (family m z.curry) a = 0 := ((ge_of_tendsto' (tendsto_finsetSum _ fun T _ => dist _ (l.le.trans fun _ => by simp))
    fun n => defect_le_distance γ (reg n a l)).trans_eq Finset.sum_const_zero).antisymm γ.defect_nonneg
  refine ⟨z.curry, eventually_atTop.2 ⟨_, cyc⟩, ?_, fun h j k a => inv h (j, a) (k, a)⟩
  obtain ⟨μ, grid, C, t, le, H⟩ := test ℓ a₀
  refine (eq_of_abs_sub_nonpos ((ge_of_tendsto' ((tendsto_finsetSum _ fun a k => dist a (le a k)).const_mul C) fun n => ?_).trans (by simp))).symm
  convert test_sub t (H _ _ (reg n)) (H _ _ cyc) (fun a k => ⟨reg n a (le a k), cyc a (le a k)⟩) isUnit_one using 3
  · rw [mix J α _ m _ _ (E n).1 (fun _ => ap n _) (fun i => ⟨((E n).2 i).mono (by grind), fun _ _ => (l ..).mono (by grind)⟩) fun _ => eventually_atTop.2 ⟨_, (h _ · · |>.1)⟩]
    simp [v, ← Finset.sum_mul, sum_rank (E n).1]
  · rw [show Problem.comap _ _ = family m z.curry by simp [Problem.comap, Prod.map], distance]; ring

end GaussianVarieties.Tate
