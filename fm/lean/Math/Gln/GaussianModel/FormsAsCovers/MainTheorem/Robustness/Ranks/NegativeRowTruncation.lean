import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Truncation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits Filter Function RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand GenericFibreTheory.Rational HomologicalComplex Rate.Roof
open CochainComplex (mappingCone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Algebra ℚ R] {Γ Δ : Set G} (good : ∀ b ∈ Δ, ∀ g ∈ Γ, ∀ n : ℕ, 𝔸.Good (selfMod 𝒜) (b - g + n • 𝔸.h))
include good

theorem kill_step (K : GradedComplex 𝒜 R) : ∃ (L : _) (f : K ⟶ L), (∀ b ∈ Δ, Injective ((𝔸.ComplexHypercohomology R b 0).map f)) ∧ ∀ g ∈ Γ, ∀ j < 0, (𝔸.ComplexHypercohomology R g j).map f = 0 := by
  let K' := (𝔸.cech R).obj K
  choose f e using fun i : Γ × Set.Iio (0 : ℤ) => exists_desc (M := K'.cycles i.2) (g := i.1.1) (𝟙 _)
  let u := Sigma.desc fun i => ofCycles (f i)
  refine ⟨mappingCone u, (𝔸.toCech R).app K ≫ mappingCone.inr u, fun b m => ?_, fun g m j l => ?_⟩
  · have z : (𝔸.ComplexHypercohomology R b 0).map u = 0 := sigma_eq_zero fun i => IsZero.eq_of_src (.of_iso
      ((good_iff.1 (good_free ((K'.cycles i.2).obj i.1) (good b m _ i.1.2))).2 (0 + -i.2) (by simpa using i.2.2.out))
      ((𝔸.H R b 0).mapIso (((HomotopyCategory.singleFunctors _).shiftIso (-i.2.1) i.2.1 0 (by simp)).app _).symm ≪≫ (𝔸.HShift R b _ 0).app _)) ..
    rw [Functor.map_comp]
    refine Injective.comp (g := (𝔸.ComplexHypercohomology R b 0).map (mappingCone.inr u)) ((injective_iff_map_eq_zero _).2 fun x h => ?_)
      ((ModuleCat.mono_iff_injective ((𝔸.ComplexHypercohomology R b 0).map ((𝔸.toCech R).app K))).1 inferInstance)
    obtain ⟨y, rfl⟩ := exists_of_inr u h
    exact congr($z y)
  let i : Γ × Set.Iio (0 : ℤ) := (⟨g, m⟩, ⟨j, l⟩)
  have : Epi ((GrMod.eval 𝒜 _ g).map (f i)) := (ModuleCat.epi_iff_surjective _).2 fun v =>
    ⟨_, (e i g v ⟨1, by simpa [i] using SetLike.one_mem_graded 𝒜⟩).trans congr($((K'.cycles j).act_one g) v)⟩
  have : Epi ((homologyFunctor _ _ j ⋙ GrMod.eval 𝒜 _ g).map (ofCycles (f i))) := by
    rw [Functor.comp_map, homologyFunctor_map, homologyMap_ofCycles, Functor.map_comp, Functor.map_comp]; infer_instance
  have : Epi ((PartCohomology 𝒜 R g j).map (ofCycles (f i))) := by
    rw [← NatIso.naturality_2 (Serre.homologyIso (GrMod.eval 𝒜 (ModuleCat.{0} R) g) j)]; infer_instance
  have : IsIso ((𝔸.toH R g j).app K') := 𝔸.saturated_cech K g j
  have := epi_of_epi_fac ((𝔸.toH R g j).naturality (ofCycles (f i))).symm
  have z : (𝔸.ComplexHypercohomology R g j).map (u ≫ mappingCone.inr u) = 0 := ((𝔸.H R g j).congr_map (Pretriangulated.comp_distTriang_mor_zero₁₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished u))).trans (Functor.map_zero ..)
  rw [Functor.map_comp, zero_of_epi_comp ((𝔸.ComplexHypercohomology R g j).map (ofCycles (f i))) (g := (𝔸.ComplexHypercohomology R g j).map (mappingCone.inr u)), comp_zero]
  rw [← Functor.map_comp, ← Sigma.ι_comp_desc (fun i => ofCycles (f i)) i, Category.assoc, Functor.map_comp, z, comp_zero]

theorem kill_all (X : 𝔸.Large R) : ∃ (Q : _) (q : X ⟶ Q), (∀ g ∈ Γ, ∀ j < 0, Q.hl g j = 0) ∧ ∀ b ∈ Δ, ∀ Y (u : Y ⟶ X), hrank (u ≫ q) b 0 = hrank u b 0 := by
  obtain ⟨K, rfl⟩ := X.exists_Q
  choose next step inj zero using kill_step (R := R) good
  obtain ⟨A, f, rfl, inj, zero⟩ : ∃ (A : ℕ → GradedComplex 𝒜 R) (f : ∀ n, A n ⟶ A (n + 1)), A 0 = K ∧ (∀ n, ∀ b ∈ Δ, Injective ((𝔸.ComplexHypercohomology R b 0).map (f n))) ∧
    ∀ n, ∀ g ∈ Γ, ∀ j < 0, (𝔸.ComplexHypercohomology R g j).map (f n) = 0 := ⟨fun n => n.rec K fun _ => next, fun _ => step _, rfl, fun _ => inj _, fun _ => zero _⟩
  let s : ∐ A ⟶ ∐ A := Sigma.desc fun n => f n ≫ Sigma.ι A (n + 1)
  have e₀ : (𝟙 _ - s) ≫ Sigma.π A 0 = Sigma.π A 0 := Sigma.hom_ext _ _ fun n => by simp [s, Sigma.ι_π_of_ne]
  have e₁ n : (𝟙 _ - s) ≫ Sigma.π A (n + 1) = Sigma.π A (n + 1) - Sigma.π A n ≫ f n := Sigma.hom_ext _ _ fun k => by
    rcases eq_or_ne k n with rfl | h <;> simp [s, Sigma.ι_π_of_ne, Sigma.ι_π_of_ne_assoc, *]
  have key {a j x y} (h : (𝔸.ComplexHypercohomology R a j).map (𝟙 _ - s) x = (𝔸.ComplexHypercohomology R a j).map (Sigma.ι A 0) y) : (𝔸.ComplexHypercohomology R a j).map (Sigma.π A 0) x = y ∧
      ∀ n, (𝔸.ComplexHypercohomology R a j).map (Sigma.π A (n + 1)) x = (𝔸.ComplexHypercohomology R a j).map (f n) ((𝔸.ComplexHypercohomology R a j).map (Sigma.π A n) x) := by
    refine ⟨by rw [← e₀, Functor.map_comp_apply, h, ← Functor.map_comp_apply, Sigma.ι_π_eq_id, Functor.map_id_apply], fun n => sub_eq_zero.1 ?_⟩
    have := congrArg ((𝔸.ComplexHypercohomology R a j).map (Sigma.π A (n + 1))) h
    rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, e₁, Sigma.ι_π_of_ne _ (by simp), Functor.map_zero, Functor.map_sub, Functor.map_comp] at this
  have mono (a j) : Function.Injective ((𝔸.ComplexHypercohomology R a j).map (𝟙 _ - s)) := (injective_iff_map_eq_zero _).2 fun x h => by
    obtain ⟨z, k⟩ := key (h.trans (map_zero _).symm)
    have z n : (𝔸.ComplexHypercohomology R a j).map (Sigma.π A n) x = 0 := n.rec z fun n h => by rw [k, h, map_zero]
    obtain ⟨N, e, -⟩ := (eventually_sum x).exists
    rw [← e, Functor.map_sum]; refine (LinearMap.congr_fun (ModuleCat.hom_sum ..) x).trans ((LinearMap.sum_apply ..).trans ?_)
    exact Finset.sum_eq_zero fun n _ => (Functor.map_comp_apply ..).trans (by rw [z, map_zero])
  refine ⟨_, (𝔸.Q R).map (Sigma.ι A 0 ≫ mappingCone.inr (𝟙 _ - s)), fun g m j l => ?_,
    fun b m Y u => hrank_comp_of_mono u _ ((injective_iff_map_eq_zero _).2 fun y h => ?_)⟩
  · have t := 𝔸.isTri_cone (𝟙 _ - s)
    have z : hrank ((𝔸.Q R).map s) g j = 0 := (hrank_largeLocalisation_map ..).trans <| by
      rw [← Functor.comp_map, sigma_eq_zero (f := (𝔸.ComplexHypercohomology R g j).map s) fun n => by
        rw [← Functor.map_comp, Sigma.ι_comp_desc, Functor.map_comp, zero n g m j l, zero_comp]]; simp
    obtain ⟨δ, t'⟩ := t.rot
    obtain ⟨C, p, t''⟩ := IsTri.cocone ((𝔸.Q R).map (𝟙 _ - s))
    have h₁ : hrank ((𝔸.Q R).map (mappingCone.inr (𝟙 _ - s))) g j = 0 := by
      have := t.zero
      rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero, CategoryTheory.Functor.map_id, Category.id_comp] at this
      exact this ▸ le_zero_iff.1 ((hrank_comp_le_left ..).trans z.le)
    obtain ⟨δ, d⟩ := t
    have t₁ : IsTri ((𝔸.Q R).map (mappingCone.inr (𝟙 _ - s))) δ := isTri_of_mem (Pretriangulated.rot_of_distTriang _ d)
    have h₂ := hrank_comp_of_mono (Pretriangulated.Triangle.mk ((𝔸.Q R).map (𝟙 _ - s)) ((𝔸.Q R).map (mappingCone.inr (𝟙 _ - s))) δ).invRotate.mor₁ _ (mono g (j + 1))
    erw [(isTri_of_mem (Pretriangulated.inv_rot_of_distTriang _ d)).zero] at h₂
    rw [cohomologyLength_eq_hrank_add t₁, h₁]; simpa using h₂.symm
  rw [Functor.map_comp_apply] at h
  obtain ⟨x, e⟩ := exists_of_inr _ h
  obtain ⟨rfl, k⟩ := key e
  obtain ⟨N, -, z⟩ := (eventually_sum x).exists
  induction N with
  | zero => exact z
  | succ n ih => exact ih (inj n b m (by rw [← k, z, map_zero]))

end FormsAsCovers.Summit.Robustness.Ranks
