import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Rows
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Roof.Free

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Rate.Roof
open CategoryTheory Limits Filter Function RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand GenericFibreTheory.Rational HomologicalComplex
open CochainComplex (mappingCone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {K L : GradedComplex 𝒜 R} {a b : G} {j : ℤ}

theorem sigma_eq_zero {ι : Type} {A : ι → GradedComplex 𝒜 R} {V} {f : (𝔸.ComplexHypercohomology R a j).obj (∐ A) ⟶ V} (h : ∀ i, (𝔸.ComplexHypercohomology R a j).map (Sigma.ι A i) ≫ f = 0) : f = 0 :=
  (isColimitOfPreserves (𝔸.ComplexHypercohomology R a j) (coproductIsCoproduct A)).hom_ext fun i => (h i.as).trans comp_zero.symm

theorem exists_of_inr (f : K ⟶ L) {x} (h : (𝔸.ComplexHypercohomology R a j).map (mappingCone.inr f) x = 0) : ∃ y, (𝔸.ComplexHypercohomology R a j).map f y = x :=
  (ShortComplex.moduleCat_exact_iff _).1 ((𝔸.H R a j).map_distinguished_exact _ (HomotopyCategory.mappingCone_triangleh_distinguished f)) x h

theorem eventually_sum {A : ℕ → GradedComplex 𝒜 R} (x : (𝔸.ComplexHypercohomology R a j).obj (∐ A)) : ∀ᶠ N in atTop,
    (𝔸.ComplexHypercohomology R a j).map (∑ n ∈ .range N, Sigma.π A n ≫ Sigma.ι A n) x = x ∧ (𝔸.ComplexHypercohomology R a j).map (Sigma.π A N) x = 0 := by
  let p : Submodule R ((𝔸.ComplexHypercohomology R a j).obj (∐ A)) :=
    { carrier := {x | ∀ᶠ N in atTop, (𝔸.ComplexHypercohomology R a j).map (∑ n ∈ .range N, Sigma.π A n ≫ Sigma.ι A n) x = x ∧ (𝔸.ComplexHypercohomology R a j).map (Sigma.π A N) x = 0}
      zero_mem' := .of_forall fun _ => ⟨map_zero _, map_zero _⟩
      add_mem' h k := (Eventually.and h k).mono fun _ h => by simp only [map_add, h, add_zero, and_self]
      smul_mem' _ _ h := Eventually.mono h fun _ h => by simp only [map_smul, h, smul_zero, and_self] }
  refine (Submodule.Quotient.mk_eq_zero p).1 congr($(sigma_eq_zero (f := ModuleCat.ofHom p.mkQ) fun i => ?_) x)
  refine ConcreteCategory.hom_ext _ _ fun y => ?_
  change p.mkQ ((𝔸.ComplexHypercohomology R a j).map (Sigma.ι A i) y) = 0
  refine (Submodule.Quotient.mk_eq_zero p).2 ((eventually_gt_atTop i).mono fun N l => ?_)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, Sigma.ι_π_of_ne _ l.ne, Preadditive.comp_sum,
    Finset.sum_eq_single_of_mem i (by simpa) fun n _ h => by rw [Sigma.ι_π_of_ne_assoc _ h.symm, zero_comp], Sigma.ι_π_eq_id_assoc, Functor.map_zero]
  exact ⟨rfl, rfl⟩

def ofCycles {M} (f : M ⟶ K.cycles j) : (single _ (.up ℤ) j).obj M ⟶ K := mkHomFromSingle (f ≫ K.iCycles j) (by simp)

theorem homologyMap_ofCycles {M} (f : M ⟶ K.cycles j) : homologyMap (ofCycles f) j = (singleObjHomologySelfIso _ j M).hom ≫ f ≫ K.homologyπ j := by
  rw [← cancel_epi (homologyπ _ j), homologyπ_naturality, homologyπ_singleObjHomologySelfIso_hom_assoc, ← Category.assoc]
  exact (cancel_mono (K.iCycles j)).1 (by simp [ofCycles, singleObjCyclesSelfIso_hom]) =≫ _

variable [Algebra ℚ R] {Γ : Set G} (good : ∀ g ∈ Γ, ∀ n : ℕ, 𝔸.Good (selfMod 𝒜) (b - g + n • 𝔸.h))
include good

theorem exists_step (K : GradedComplex 𝒜 R) : ∃ (L : _) (f : K ⟶ L), Injective ((𝔸.ComplexHypercohomology R b 0).map f) ∧ ∀ g ∈ Γ, ∀ j < 0, (𝔸.ComplexHypercohomology R g j).map f = 0 := by
  let K' := (𝔸.cech R).obj K
  choose f e using fun i : Γ × Set.Iio (0 : ℤ) => exists_desc (M := K'.cycles i.2) (g := i.1.1) (𝟙 _)
  let u := Sigma.desc fun i => ofCycles (f i)
  refine ⟨mappingCone u, (𝔸.toCech R).app K ≫ mappingCone.inr u, ?_, fun g m j l => ?_⟩
  · have z : (𝔸.ComplexHypercohomology R b 0).map u = 0 := sigma_eq_zero fun i => IsZero.eq_of_src (.of_iso
      ((good_iff.1 (good_free ((K'.cycles i.2).obj i.1) (good _ i.1.2))).2 (0 + -i.2) (by simpa using i.2.2.out))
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

variable [BigLength R]

theorem exists_kill (X : 𝔸.Large R) : ∃ (Q : _) (q : X ⟶ Q), (∀ g ∈ Γ, ∀ j < 0, Q.hl g j = 0) ∧ ∀ Y (u : Y ⟶ X), hrank (u ≫ q) b 0 = hrank u b 0 := by
  obtain ⟨K, rfl⟩ := X.exists_Q
  choose next step inj zero using exists_step (R := R) good
  obtain ⟨A, f, rfl, inj, zero⟩ : ∃ (A : ℕ → GradedComplex 𝒜 R) (f : ∀ n, A n ⟶ A (n + 1)), A 0 = K ∧ (∀ n, Injective ((𝔸.ComplexHypercohomology R b 0).map (f n))) ∧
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
    fun Y u => hrank_comp_of_mono u _ ((injective_iff_map_eq_zero _).2 fun y h => ?_)⟩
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
  | succ n ih => exact ih (inj n (by rw [← k, z, map_zero]))

end FormsAsCovers.Rate.Roof
