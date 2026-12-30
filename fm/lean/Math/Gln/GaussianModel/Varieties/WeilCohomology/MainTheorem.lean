import Gln.GaussianModel.Varieties.WeilCohomology.GroupAction
import Gln.GaussianModel.Varieties.WeilCohomology.ProjectionPreimage
import Gln.GaussianModel.Varieties.WeilCohomology.CyclesAndBundles

noncomputable section
namespace GaussianVarieties.Weil.Acts
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Function Super RamanujanBound GaussianVarieties.Statement
open scoped ComplexOrder

variable {F R Z : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin F)] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Group Z] [TopologicalSpace Z]
  [AlgClosed F] [γ.HasModels] {t : Z →* ℝ} {σ : Z →* Qbar ≃+* Qbar} {φ : Z → F →ₒ[Qbar] F} (A : Acts γ t σ φ)

def cohomology : Cohomology where
  H X := (super γ).H (obj X)
  deg X j := (A.flow X).deg j
  graded X :=
    { toDecomposition := (A.flow X).isInternal.chooseDecomposition
      one_mem := by rw [Nat.cast_zero]; exact A.one_mem X
      mul_mem _ _ _ _ := by rw [Nat.cast_add]; exact A.mul_mem }
  pull := pull γ
  integral := H.chi
  ω {X} := toH γ (ω γ X)
  conj := H.conj.comp H.par.toLinearMap
  commute a b := by rw [mul_comm (_ : ℕ)]; exact H.mul_comm_of_par (A.par_eq b) (A.par_eq a)
  pull_mem f := A.pull_mem f
  pull_id f h := AlgHom.ext ((Morphism.ext (funext h) : f = ident _) ▸ pull_ident γ)
  pull_comp f g h e := AlgHom.ext (pull_comp γ f g h e)
  integral_eq_zero {X j x} m n := by
    have : (H.conj (toH γ 1) * x).chi = 0 := (A.flow X).orthogonal (v := 0) (map_one (toH γ (W := obj X)) ▸ A.one_mem X) m (by simpa using mod_cast n)
    rwa [conj_toH, map_one, one_mul] at this
  poincare x h := H.eq_zero fun y => (H.chi_swap ..).trans (h _)
  kunneth := A.kunneth
  ω_mem {X} := by
    have := (A.flow X).pow_mem (v := (2 : ℕ)) (A.one_mem X) 1 (by simp)
    rwa [A.flow_pow, pow_one, mul_one] at this
  lefschetz {X j k} e := by
    rify at e
    simp only [← A.flow_pow]; push_cast
    rw [← (A.flow X).surjective e]
    exact Set.InjOn.bijOn_image fun x a y b h => sub_eq_zero.1 ((A.flow X).injective (sub_mem a b) ((map_sub ..).trans (sub_eq_zero.2 h)) e.le)
  conj_ω := (congrArg H.conj (par_toH ..)).trans (conj_toH ..)
  conj_mul := by simp [H.conj_mul]
  conj_pull := conj_pull
  conj_conj {X j x} m := ⟨A.conj_mem (A.par_mem m), .trans (by simp [H.par_conj]) (A.par_eq m)⟩
  hodge {X j k x} e m n z := by
    have p := (A.flow X).definite e m (by rwa [A.flow_pow]) n
    have r := Complex.conj_eq_iff_re.1 (((A.flow X).symm ..).trans ((A.flow X).adjoint_pow k x x))
    rw [← Complex.zero_lt_real, Complex.ofReal_mul, r, A.flow_pow] at p
    exact p.trans_eq congr($(by simp) * $((H.chi_swap ..).trans (congrArg (fun y => H.chi (_ * y)) (H.par_conj x))))

def ofCycles : OfCycles γ where
  toCohomology := A.cohomology
  cl {X} _ _ W := toH γ (γ.cl (obj X).var W)
  conj_cl _ := (congrArg H.conj (par_toH ..)).trans (conj_toH ..)
  cl_mem {X} W := by
    have : ⨆ j : ℕ, (A.flow X).deg j ≤ (⨆ j : ℕ, (A.flow X).deg (2 * j : ℕ)).comap (H.of.toLinearMap ∘ₗ H.even) := iSup_le fun j x m => by
      obtain ⟨j, rfl | rfl⟩ := j.even_or_odd' <;> simp [-Nat.cast_mul, H.of_even, A.par_eq m, pow_succ, -smul_add]
      exact Submodule.mem_iSup_of_mem j (add_mem m m)
    exact this ((A.flow X).isInternal.submodule_iSup_eq_top.ge (x := toH γ (γ.cl (obj X).var W.problem)) trivial)
  riemann_roch {X} W := ((tendsto_atTop.2 fun b : Unit → ℝ => (eventually_ge_atTop (b ())).mono fun a l => show b ≤ fun _ => a from fun _ => l).eventually_forall_ge_atTop
      W.isCycle).mono fun a h => by
    rw [γ.dim_eq_chi (obj X).var h]; exact chi_line γ X a _
  span {X} j (x : (super γ).H _) m := by
    refine mem_span_toH γ (W := obj X) (span_bundles γ X) ?_ ((A.par_eq m).trans (by rw [pow_mul, neg_one_sq, one_pow, one_smul]))
    rintro _ ⟨B, p, h, rfl⟩
    exact ⟨B, p, fun W a => (h W a).imp id fun e => (congrArg (toH γ (W := obj X)) e).trans
      (map_mul (toH γ (W := obj X)) (γ.cl _ B.problem) (γ.cl _ W.problem)), rfl⟩
  relations {X} n W c := .trans (show ∑ i, (c i : ℂ) • toH γ _ = 0 ↔ _ by simp [← map_eq_zero_iff _ (toH_injective γ (W := obj X))])
    (killed_iff (obj X).var .univ c fun i => (W i).isCycle).symm
  pull_cl X Y := ⟨_, left X Y, right X Y, isProduct_segre X Y,
    ⟨cell, (pointsEquiv X Y).surjective.forall.2 fun (x, y) => by simpa using (rep_pair x y).imp fun _ => And.right⟩,
    fun W => pulls_left W.isCycle, fun W => pulls_right W.isCycle⟩
  subvariety {X Y} i e h := by
    obtain ⟨g, _, d, p⟩ := exists_inclusion i e h
    have r : Set.range i = .range (image g) := by rw [← image_surjective.range_comp]; exact congrArg _ (funext p)
    have e (x) := (H.pull_id _).symm.trans (pull_pull γ i _ g p x)
    rw [r]
    refine ⟨(e _).trans ((pull_toH ..).trans (congrArg _ (pull_ω γ X d))), fun c => (cl_vanishing γ g c).1, fun (x : (super γ).H _) => ?_⟩
    have := ((((H.chi ∘ₗ .mulRight ℂ x).restrictScalars ℝ) ∘ₗ (toH γ).toLinearMap).continuous_of_finiteDimensional.tendsto _).comp (tendsto_power γ g)
    have k := chi_push_mul γ g 1 x
    rw [map_one (toH γ), one_mul, ← e] at k
    refine Tendsto.mono_right ?_ (congrArg 𝓝 k).le
    simpa [← (cl_vanishing γ g _).2, comp_def] using! this

def theorem1 [IsTopologicalGroup Z] : EquivariantWeilCohomology γ t σ (φ ·) where
  toOfCycles := A.ofCycles
  act := A.act
  act_cl z W := ⟨(A.symm z).isCycle W.isCycle, ((A.act_toH ..).trans (congrArg _ (move_cl _ W.isCycle))).symm⟩
  act_pull _ := onH_pull _ _
  act_mem _ _ z _ := A.act_mem z
  act_ω := A.act_ω
  act_conj := A.act_conj
  integral_act := A.chi_act
  continuous {X} x (y : (super γ).H _) := A.continuous x (H.chi ∘ₗ .mulRight ℂ y)
  unitary := A.unitary

end GaussianVarieties.Weil.Acts
