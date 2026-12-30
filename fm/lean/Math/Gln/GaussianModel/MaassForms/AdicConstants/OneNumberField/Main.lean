import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.Limit
import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.AdditionalOperators
import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.SecondConditioning
import Gln.GaussianModel.Foundations.Motives.Readings.Main

noncomputable section
namespace Maass.First
open GaussianFoundations GaussianFoundations.TestsBoundedBy Equiv
open GaussianFoundations.Motives.Split (End Size)
variable {K : Type} [Field K] [NumberField K] {L : Lin}

section
variable [Ranked L] [Complete L] [Degrees L] (W : WideFirst K L) {I : Finset Site} {k : Kernel K}

theorem WideFirst.θ_act (σ : finitary) (h : Good I k) : SemiconjBy (W.θ σ).1 (W.act k) (W.act fun n => (k n).move σ) :=
  .mul_left (W.index_eq σ ▸ W.conj σ.2.choose_spec h) (W.commuteGateAct _ h)

def WideFirst.extra : Extra W.toFirstWorld where
  gen I a := ∃ k, Good I k ∧ W.act k = a
  mono l := .imp fun _ => .imp_left (·.mono l)
  comm d := by rintro ⟨k, h, rfl⟩ ⟨l, h', rfl⟩; exact W.comm h h' d
  old d := by
    rintro ⟨k, h, rfl⟩ b
    cases b with
    | mat a m => rw [W.mat_eq]; exact W.comm h (.kernel _ (.of_found a.2)) (d.mono_right (by simpa))
    | index f => rw [W.index_eq]; exact W.comm h (.index f) d
    | gate => exact (W.commuteGateAct _ h).symm
    | proj t => exact W.mul_proj t (W.act_morphism h (exists_small h.adm).choose_spec).choose_spec.1 (W.act_q h _) (W.act_q h _)
  mor := fun ⟨_, h, e⟩ => ⟨_, e ▸ W.act_morphism h (exists_small h.adm).choose_spec⟩
  conj σ := fun ⟨_, h, e⟩ => ⟨_, ⟨_, h.move σ, rfl⟩, e ▸ W.θ_act σ h⟩

end

def Kernels.matrices [Sited L] (ρ : Kernels K (End L)) (o : ∀ {I k}, Good I k → On I (ρ.act k).graph)
    (e : ∀ {I k} (s t), Good I k → perm (swap s t) (ρ.act k).graph = (ρ.act fun n => (k n).move (swap s t)).graph) : Matrices .factorial K Adic.Admissible L where
  act := ρ.act
  act_unit := (congrArg _ (kernel_unit (σ := .factorial))).trans ρ.act_one
  act_congr R _ _ a b h := ρ.act_congr (.kernel R a) (.kernel R b) (h.mono fun n e => by ext; simp only [Chart.kernel, e])
  act_add R _ _ := ρ.add_kernel R
  act_mul R _ _ := ρ.mul_kernel R
  act_tens R R' d a b x y := (congrArg _ (kernel_tens R R' a d b)).trans (ρ.mul (.kernel R x) (.kernel R' y)).symm
  perm_act R g a x := by
    have x := Good.kernel R x
    obtain ⟨h, p, k⟩ := exists_swaps g (fun h => perm h (ρ.act (R.kernel a)).graph = (ρ.act fun n => Ker.move h (R.kernel a n)).graph) (perm_one _)
      (fun s t h _ _ p => by rw [perm_mul, p, e s t (x.move h)]; rfl) R.sites
    have k s m := k s (.inl m)
    rw [← On.congr (o x) k, p, kernel_move]; simp only [(x.loc _).move_congr k]

instance : ExistsChargedBitsAllSizes := ⟨fun K _ _ => by
  obtain ⟨L, _, _, _, ⟨W⟩⟩ := exists_first K Seed.claim
  obtain ⟨L', w, d, ρ, bits, o, size, conj⟩ := W.extra.exists_model_with_further_operators
  have mem {I k} (h : Good I k) : W.act k ∈ W.extra.germ.ring := W.extra.germ.gen_mem (.inr ⟨k, h, rfl⟩)
  obtain ⟨f, e⟩ : ∃ f : AddMonoid.End L.M → End L', ∀ {a} m, f a = ρ ⟨a, m⟩ := ⟨_, fun m => Subtype.val_injective.extend_apply ρ 0 ⟨_, m⟩⟩
  let π : Kernels K (End L') := ⟨fun k => f (W.act k), by rw [W.act_one, e (one_mem _)]; exact ρ.map_one, fun x y h => congrArg f (W.act_congr x y h),
    fun x y => by rw [W.act_add x y, e (mem x), e (mem y), e (add_mem (mem x) (mem y)), ← map_add]; rfl,
    fun x y => by rw [W.act_comp x y, e (mem x), e (mem y), e (mul_mem (mem x) (mem y)), ← map_mul]; rfl⟩
  have z {I k D} (h : Good I k) (s : Small (fun n => .of (k n)) D) : Size (f (W.act k)) (Finsupp.linearCombination ℝ (d.div ∘ W.div) D) := by
    rw [e (mem h), ← Finsupp.apply_linearCombination]; exact size _ _ (W.act_morphism h s)
  exact ⟨L', w, {
    toMatrices := π.matrices (fun h => by simpa only [π, e (mem h)] using o _ _ (.inr ⟨_, h, rfl⟩))
      fun s t h => by simpa only [π, e (mem h), e (mem (h.move _))] using conj s t ⟨_, mem h⟩ ⟨_, mem (h.move _)⟩ (W.θ_act _ h)
    div := d.div ∘ W.div
    div_nonneg v := inf_eq_left.1 (by simpa [W.div_nonneg] using (d.div_inf 0 (W.div v)).symm)
    unit := 1
    unit_pos := one_pos
    divisorDegree_div v := (d.divisorDegree_div _).trans (W.divisorDegree_div v)
    div_inf h := by simp only [Function.comp_apply, ← d.div_inf, W.div_inf h, map_zero]
    bdl_graph R _ h := (z (.kernel R h) (exists_small (Good.kernel R h).adm).choose_spec).bundle_graph₃
    deg_graph R a _ h s := (z (.kernel R h) ((among_kernel R a).small s)).deg_eq.trans (by simp) }, rfl, bits⟩⟩

instance : WideGaussian := ⟨⟨∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1, fun K _ _ => by
  obtain ⟨L, _, 𝓦, one, swaps, B, -⟩ := ExistsChargedBitsAllSizes.out K
  obtain ⟨M, L', _, w, φ, C, B, h⟩ := exists_gaussian swaps B
  exact ⟨L', w, C.wide ((Carry.ofExt φ).wide 𝓦), B, one, h⟩⟩⟩

end Maass.First
