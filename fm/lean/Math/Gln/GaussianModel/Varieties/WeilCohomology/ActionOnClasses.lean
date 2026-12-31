import Gln.GaussianModel.Varieties.WeilCohomology.ActionOnConditions
import Gln.GaussianModel.Varieties.CycleClasses.Main
import Gln.GaussianModel.Varieties.Descent.Main

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Problem RamanujanBound

variable {S T : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] [Fintype α] (γ : Germs F R)
  {X Y : Variety Qbar} [Embedded X S] [Embedded Y T] {W V : Problem S F α} {σ : Qbar ≃+* Qbar} {t : ℝ} {φ : F →ₒ[Qbar] F}

theorem exists_cl_sub (ℓ : Λ X γ →ₗ[ℝ] ℝ) (a₀ : S.ι → ℝ) : ∃ (grid : Finset _) (C : ℝ), (∀ a ∈ grid, a₀ ≤ a) ∧ ∀ W V : Problem S F α,
    (∀ a ≥ a₀, γ.defect W a = 0 ∧ γ.defect V a = 0) → |ℓ (γ.cl X W) - ℓ (γ.cl X V)| ≤ C * ∑ a ∈ grid, (γ.dim W a + γ.dim V a - 2 * γ.dim (W ∪ V) a) := by
  classical
  obtain ⟨μ, grid, C, t, l, h⟩ := γ.exists_test ℓ a₀
  exact ⟨grid, C, l, fun W V z => by
    simpa [Problem.comap, Prod.map] using Tate.test_sub t (h α W (z · · |>.1)) (h α V (z · · |>.2)) (fun a m => z a (l a m)) isUnit_one⟩

variable {γ}

theorem Implies.cl_eq (h : Implies W V) (k : Implies V W) (c : γ.IsCycle V) : γ.cl X W = γ.cl X V := Module.eval_apply_injective ℝ <| LinearMap.ext fun ℓ => by
  obtain ⟨a, z⟩ := eventually_atTop.1 c
  obtain ⟨grid, C, -, e⟩ := exists_cl_sub (α := α) γ ℓ a
  simpa [h.dim_union, h.dim_eq γ k, two_mul, sub_eq_zero] using e W V (by simpa [h.defect_eq γ k])

theorem span_const (h : ∀ i, S.moving i = false) :
    Submodule.span ℝ {x : Λ X γ | ∃ (α : Type) (_ : Fintype α) (W : Problem S R α), γ.IsCycle (W.map γ.const) ∧ γ.cl X (W.map γ.const) = x} = ⊤ := by
  refine top_unique ((Product.span_isFilledByRegularSheaves_const_eq_top X γ h).ge.trans (Submodule.span_mono ?_))
  rintro _ (rfl | ⟨W, k⟩)
  exacts [⟨Unit, _, ∅, by rw [Problem.map, Set.image_empty]; exact Germs.cl_empty ..⟩, ⟨Unit, _, W, k.isCycle, k.cl_eq⟩]

theorem exists_map {ι M : Type*} [AddCommGroup M] [Module ℝ M] (u v : ι → M) (h : ∀ s (c : ι → ℝ), ∑ i ∈ s, c i • u i = 0 → ∑ i ∈ s, c i • v i = 0) :
    ∃ f : Module.End ℝ M, ∀ i, f (u i) = v i :=
  let K := (Finsupp.linearCombination ℝ u).ker
  have ⟨f, e⟩ := (K.liftQ _ le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot' _ _ rfl)
  let g := K.liftQ (Finsupp.linearCombination ℝ v) fun c => h c.support c
  ⟨g ∘ₗ f, fun i => by
    simpa using show g (f (Finsupp.linearCombination ℝ u _)) = Finsupp.linearCombination ℝ v _ from congr(g ($e (K.mkQ (.single i 1))))⟩

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels]

variable (X) in
theorem killed_iff {ι : Type*} {α : ι → Type} [∀ i, Fintype (α i)] (s : Finset ι) (c : ι → ℝ) {W : ∀ i, Problem S F (α i)} (h : ∀ i, γ.IsCycle (W i)) :
    Killed γ s c W ↔ ∑ i ∈ s, c i • γ.cl X (W i) = 0 := have := γ.const.isHard; Germs.tests_sum_eq_zero_iff_sum_cl_eq_zero X s c h

variable (X) in
theorem exists_linear (h : γ.IsSymmetry σ t φ) : ∃ f : Module.End ℝ (Λ X γ), ∀ (α : Type) [Fintype α] (W : Problem S F α), γ.IsCycle W →
    f (γ.cl X W) = γ.cl X (W.move σ t φ) := by
  let ι := Σ (α : Type) (_ : Fintype α), {W : Problem S F α // γ.IsCycle W}
  let (i : ι) := i.2.1
  refine (exists_map (fun i : ι => γ.cl X i.2.2.1) (fun i => γ.cl X (i.2.2.1.move σ t φ)) fun s c z => ?_).imp fun f e α _ W c => e ⟨α, _, W, c⟩
  obtain ⟨a, k⟩ := (killed_iff X s c fun i => i.2.2.2).2 z
  obtain ⟨ρ, i, b, high⟩ := exists_move h a
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun ℓ => ?_
  obtain ⟨d, z⟩ := eventually_atTop.1 (s.eventually_all.2 fun i _ => h.isCycle i.2.2.2)
  obtain ⟨μ, grid, C, T, l, lim⟩ := γ.exists_test ℓ (b ⊔ d)
  obtain ⟨grid, C, l, T⟩ := high μ grid C (le_sup_left.trans <| l · ·) T
  refine (map_sum ℓ ..).trans (.trans (Finset.sum_congr rfl fun j m => (map_smul ..).trans (congrArg (c j * ·) (Tendsto.limUnder_eq ?_).symm)) (k _ grid C l T))
  obtain ⟨p, q⟩ := i _ j.2.2.1
  classical
  refine p.cl_eq (X := X) q (h.isCycle j.2.2.2) ▸ ((lim _ _ fun a l => (p.defect_eq γ q a).trans (z a (le_sup_right.trans l) j m)).comp
    (tendsto_finset_image_atTop_atTop (Function.surjInv_eq Set.imageFactorization_surjective))).congr fun s => ?_
  simp [Set.image_image, Set.imageFactorization]

variable (h : γ.IsSymmetry σ t φ)

@[irreducible] def move : Module.End ℝ (Λ X γ) := (exists_linear X h).choose

theorem move_cl (c : γ.IsCycle W) : move h (γ.cl X W) = γ.cl X (W.move σ t φ) := by rw [move]; exact (exists_linear X h).choose_spec α W c

@[elab_as_elim] theorem cycle_induction {P : Λ X γ → Prop} (zero : P 0) (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : ℝ) x, P x → P (c • x))
    (cl : ∀ (α : Type) [Fintype α] (W : Problem S F α), γ.IsCycle W → P (γ.cl X W)) (x) : P x :=
  Submodule.span_induction (p := fun x _ => P x) (by rintro _ ⟨α, _, W, _, c, rfl⟩; exact cl α W c) zero (fun x y _ _ => add x y) (fun c x _ => smul c x) ((γ.rational_eq_top X).ge trivial)

theorem map_box (x : Λ X γ) (y : Λ Y γ) : move h (Λ.box x y) = Λ.box (move h x) (move h y) := by
  induction x using cycle_induction with
  | cl α W a => induction y using cycle_induction with
    | cl β V b =>
      rw [← a.cl_box X Y b, move_cl h a, move_cl h b, move_cl h (a.box b), ← (h.isCycle a).cl_box X Y (h.isCycle b)]
      exact (move_box h.pos φ W V).1.cl_eq (move_box h.pos φ W V).2 ((h.isCycle a).box (h.isCycle b))
    | _ => simp_all
  | _ => simp_all

theorem move_rename {e : S.Iso T} {f : X.Map Y} [f.Linear] [f.Moderate] (m : e.IsMap f) (y) : move h (Λ.pull f y) = Λ.pull f (move h y) := by
  induction y using cycle_induction with
  | cl α W a => rw [← a.cl_reindex m, move_cl h a, move_cl h (a.reindex e), ← (h.isCycle a).cl_reindex m, move_reindex]
  | _ => simp_all

theorem move_fixed (c : ∀ x, φ (γ.const x) = γ.const x) (f : ∀ i, S.moving i = false) (x : Λ X γ) : move h x = x := by
  refine LinearMap.congr_fun (LinearMap.ext_on (g := .id) (span_const f) ?_) x
  rintro _ ⟨α, _, W, a, rfl⟩
  rw [move_cl h a, Problem.move, Problem.map, Set.image_image]
  exact congrArg (γ.cl X) (Set.image_congr' (g := Prod.map id (γ.const ∘ ·)) fun _ => Prod.ext (by ext1; simp [Blocks.Mark.move, f]) (funext fun _ => c _))

end GaussianVarieties.Weil
