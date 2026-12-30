import Gln.GaussianModel.Varieties.Heart.StabilityCondition.GradedRightModule
import Gln.GaussianModel.Varieties.Heart.Defs
import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.FreeResolution
import Gln.GaussianModel.Cohomology.Classes.BaseChange.FiniteCoefficients

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits RamanujanBound RamanujanBound.Variety GaussianCohomology GaussianCohomology.Cx Function Matrix
open scoped TensorProduct
variable (X : Variety Qbar) (R : Type) [Ring R] [Algebra Qbar R] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

abbrev Forms := R ⊗[Qbar] X.A

def forms (g : X.G) : Submodule R (Forms X R) := (X.deg g).baseChange R

abbrev formed (g : X.G) := (forms X R g).toAddSubgroup

variable {X R} {a b c : X.G}

theorem forms_mul {f g} (p : f ∈ forms X R a) (q : g ∈ forms X R b) (e : a + b = c := by module) : f * g ∈ forms X R c :=
  e ▸ mul_mem_baseChange (fun _ p _ => SetLike.mul_mem_graded p) p q

theorem forms_tmul (c : R) {f} (h : f ∈ X.deg a) : c ⊗ₜ f ∈ forms X R a := Submodule.tmul_mem_baseChange_of_mem c h

@[elab_as_elim] theorem baseChange_induction {B : Type} [AddCommGroup B] [Module Qbar B] {P : Submodule Qbar B} {C : R ⊗[Qbar] B → Prop} {f} (h : f ∈ P.baseChange R)
    (tmul : ∀ c, ∀ f ∈ P, C (c ⊗ₜ f)) (add : ∀ f g, C f → C g → C (f + g)) : C f := by
  obtain ⟨f, rfl⟩ := h
  exact f.inductionOn (fun c f => tmul c _ f.2) fun _ _ => by rw [map_add]; apply add

theorem central (a : X.A) (f : Forms X R) : Commute (1 ⊗ₜ a) f := f.inductionOn (fun _ _ => .tmul (.one_left _) (.all ..)) fun _ _ => .add_right

theorem Maps.mul {m : Matrix ι κ _} {n : Matrix κ μ _} (p : Maps (formed X R) a b m) (q : Maps (formed X R) b c n) : Maps (formed X R) a c (m * n) :=
  fun _ _ => sum_mem fun _ _ => forms_mul (p ..) (q ..)

variable (R) in
def Times (M : X.Mod) : X.Rep R := M.times R R

variable (R) in
def coefs (M : X.Mod) : R ⊗[Qbar] M ≃ₗ[R] Times R M :=
  { TensorProduct.comm Qbar R M with map_smul' c f := f.inductionOn (fun _ _ => rfl) (by simp +contextual) }

theorem coefs_mem {M : X.Mod} {f} : coefs R M f ∈ (Times R M).deg a ↔ f ∈ (M.deg a).baseChange R := by
  refine ⟨fun ⟨v, e⟩ => ?_, fun h => baseChange_induction h (fun c _ m => Mod.tmul_mem_times m c) fun _ _ => by rw [map_add]; exact add_mem⟩
  rw [← (coefs R M).symm_apply_eq.2 e]
  exact v.inductionOn (fun f c => Submodule.tmul_mem_baseChange_of_mem c f.2) fun _ _ => by rw [map_add, map_add]; exact add_mem

variable (R ι) in
def Free (b : X.G) : X.Rep R := .pi fun _ : ι => X.freeOn R R (- -b)

def row (b : X.G) : (ι → Forms X R) ≃ₗ[R] Free R ι b :=
  { AddEquiv.piCongrRight fun _ => (coefs R X.O).toAddEquiv with map_smul' c v := funext fun i => (coefs R X.O).map_smul c (v i) }

theorem row_mem {v : ι → _} : row b v ∈ (Free R ι b).deg a ↔ ∀ i, v i ∈ forms X R (a + b) :=
  Mod.mem_pi.trans (forall_congr' fun _ => (coefs_mem (M := X.O)).trans (by rw [neg_neg]; rfl))

theorem smul_row (f : X.A) (v : ι → Forms X R) : f • row b v = row b fun i => v i * 1 ⊗ₜ f := funext fun i =>
  show f • coefs R X.O (v i) = coefs R X.O (v i * 1 ⊗ₜ f) from (v i).inductionOn (fun c g => by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]; rfl)
    fun _ _ p q => by simp only [add_mul, map_add, smul_add, p, q]

def fromRows {M : X.Rep R} (f : (ι → Forms X R) →ₗ[R] M) (mul : ∀ (c : X.A) v, f (fun i => v i * 1 ⊗ₜ c) = c • f v) (mem : ∀ a v, (∀ i, v i ∈ forms X R (a + b)) → f v ∈ M.deg a) :
    Free R ι b ⟶ M :=
  ⟨⟨⟨(f ∘ₗ (row b).symm.toLinearMap).toAddHom, fun c => (row b).surjective.forall.2 (by simp [smul_row, mul])⟩,
    fun m => mem _ _ (row_mem.1 (by simpa using m))⟩, (f ∘ₗ (row b).symm.toLinearMap).map_smul⟩

@[simp] theorem fromRows_row {M : X.Rep R} (f : (ι → Forms X R) →ₗ[R] M) (p q v) : fromRows (b := b) f p q (row b v) = f v := congrArg f ((row b).symm_apply_apply v)

theorem row_ext {M : X.Rep R} {f g : Free R ι b ⟶ M} (h : ∀ v, f (row b v) = g (row b v)) : f = g := Variety.Rep.hom_ext ((row b).surjective.forall.2 h)

def strict (m : Matrix ι κ (Forms X R)) (h : Maps (formed X R) a b m) : Free R ι a ⟶ Free R κ b := fromRows ((row b).toLinearMap ∘ₗ m.vecMulLinear.restrictScalars R)
  (fun c v => .trans (congrArg (row b) (funext fun _ => (Finset.sum_congr rfl fun _ _ => (central ..).right_comm _).trans (Finset.sum_mul ..).symm)) (smul_row ..).symm)
  fun _ _ k => row_mem.2 fun _ => sum_mem fun _ _ => forms_mul (k _) (h ..)

@[simp] theorem strict_row (m : Matrix ι κ (Forms X R)) (h : Maps _ a b m) (v) : strict m h (row a v) = row b (v ᵥ* m) := fromRows_row ..

def rowPart (b : X.G) (v : ι → Forms X R) (h : ∀ i, v i ∈ forms X R (b - a)) : (Free R ι b).Part (-a) := ⟨row b v, row_mem.2 (by rwa [neg_add_eq_sub])⟩

variable [X.Projective] [Norm R] [Neumann R]

instance : Module.Finite R (forms X R a) := inferInstanceAs (Module.Finite R (LinearMap.range _))

variable (R ι) in
def sheaf (b : X.G) : FiniteComplexes X R := ⟨(of X R).obj (Free R ι b), isFin_of (.pi fun _ => isSheaf_freeOn ..)⟩

def matrix (m : Matrix ι κ (Forms X R)) (h : Maps (formed X R) a b m) : sheaf R ι a ⟶ sheaf R κ b := ObjectProperty.homMk ((of X R).map (strict m h))

@[reassoc] theorem matrix_comp {m : Matrix ι κ _} {n : Matrix κ μ _} (p : Maps (formed X R) a b m) (q : Maps _ b c n) : matrix m p ≫ matrix n q = matrix _ (p.mul q) :=
  ObjectProperty.hom_ext _ (((of X R).map_comp ..).symm.trans (congrArg _ (row_ext fun v => (congrArg (strict n q) (strict_row m p v)).trans (by simp))))

open Cut Cut.Gen

open Classical in
def inc (b : X.G) (i : ι) : X.freeOn R R (- -b) ⟶ Free R ι b := Variety.Rep.piLift fun j => if j = i then 𝟙 _ else 0

omit [X.Projective] [Norm R] [Neumann R] in
theorem inc_apply [DecidableEq ι] (i : ι) (x) : inc (R := R) b i x = Pi.single (M := fun _ => X.freeOn R R (- -b)) i x := funext fun j => by
  change (@ite (X.freeOn R R (- -b) ⟶ X.freeOn R R (- -b)) _ (Classical.dec _) _ _) x = _
  rw [Pi.single_apply]; split <;> rfl

theorem inc_strict (m : Matrix ι κ (Forms X R)) (h : Maps _ a b m) (i) : inc a i ≫ strict m h = toHom (rowPart b (m i) (h i)) := Cut.free_ext fun c => by
  classical
  rw [toHom_gen, ← mul_one c, ← smul_eq_mul, map_smul, map_smul, smul_eq_mul, mul_one]
  refine congrArg _ (Variety.Rep.Part.ext (.trans (congrArg (strict m h) ?_) ((strict_row m h (Pi.single i 1)).trans (congrArg _ (single_one_vecMul ..)))))
  exact (inc_apply ..).trans (funext fun j => (Pi.apply_single (fun _ => coefs R X.O) (fun _ => map_zero _) i (1 : Forms X R) j).symm)

theorem sheaf_ext {E} {f g : (of X R).obj (Free R ι b) ⟶ E} (h : ∀ i, (of X R).map (inc b i) ≫ f = (of X R).map (inc b i) ≫ g) : f = g := by
  classical
  have : ∑ i : ι, Variety.Rep.piProj _ i ≫ inc b i = 𝟙 (Free R ι b) := Variety.Rep.hom_ext fun x =>
    (map_sum (AddMonoidHom.mk' (fun f : Free R ι b ⟶ Free R ι b => f x) fun _ _ => rfl) ..).trans
      ((Finset.sum_congr rfl fun i _ => inc_apply i _).trans (Finset.univ_sum_single (M := fun _ => X.freeOn R R (- -b)) x))
  rw [← Category.id_comp f, ← Category.id_comp g, ← (of X R).map_id, ← this]
  simp only [Functor.map_sum, Preadditive.sum_comp, Functor.map_comp, Category.assoc, h]

theorem exists_desc {E} (f : ι → (_ ⟶ E)) : ∃ g, ∀ i, (of X R).map (inc b i) ≫ g = f i := by
  classical
  have (i j : ι) : inc (R := R) b i ≫ Variety.Rep.piProj _ j = if j = i then 𝟙 _ else 0 := rfl
  refine ⟨∑ i, (of X R).map (Variety.Rep.piProj _ i) ≫ f i, fun i => ?_⟩
  simp only [Preadditive.comp_sum, ← Functor.map_comp_assoc, this]
  rw [Finset.sum_eq_single i] <;> simp +contextual

theorem good_free (h : X.O.Good (a + b)) : (Free R ι b).Good a := Mod.good_pi.2 fun _ => Mod.good_twist.2 (Variety.Rep.Present.good (by simpa [add_comm]) R)

def partRows : rows ι (forms X R (a + b)) ≃ₗ[R] (Free R ι b).Part a where
  toFun v := ⟨row b v.1, row_mem.2 (v.2 · trivial)⟩
  invFun x := ⟨(row b).symm x.1, fun i _ => row_mem.1 (by simpa using x.2) i⟩
  map_add' _ _ := Variety.Rep.Part.ext (map_add (row b) ..)
  map_smul' _ _ := Variety.Rep.Part.ext (map_smul (row b) ..)
  left_inv _ := by simp
  right_inv _ := Variety.Rep.Part.ext ((row b).apply_symm_apply _)

instance : Module.Finite R ((Free R ι b).Part a) := .equiv partRows
instance : Module.Projective R ((Free R ι b).Part a) := .of_equiv' partRows

theorem matrix_inj (good : X.O.Good (-a + b)) {m n : Matrix ι κ (Forms X R)} {p : Maps _ a b m} {q} (e : matrix m p = matrix n q) : m = n := funext fun i => by
  have := congr(partEquiv _ _ ((of X R).map (inc a i) ≫ $(e).hom ≫ 𝟙 _))
  simp only [matrix, ObjectProperty.homMk_hom, ← Functor.map_comp_assoc, inc_strict, ← ev_apply, partEquiv_ev] at this
  exact (row b).injective (congrArg (·.1) ((toΓ_part (good_free good)).1 (a₁ := rowPart b (m i) (p i)) (a₂ := rowPart b (n i) (q i)) (by simpa [onΓ, sheaf] using this)))

theorem exists_rows (good : X.O.Good (-a + b)) (f : sheaf R ι a ⟶ sheaf R κ b) : ∃ m h, matrix m h = f := by
  choose v e using fun i => ((toΓ_part (good_free good)).2.comp partRows.surjective) (partEquiv _ _ ((of X R).map (inc a i) ≫ f.hom))
  refine ⟨(v · |>.1), fun i j => neg_add_eq_sub a b ▸ (v i).2 j trivial, ObjectProperty.hom_ext _ (sheaf_ext fun i => (partEquiv ..).injective (.trans ?_ (e i)))⟩
  rw [matrix, ObjectProperty.homMk_hom, ← Functor.map_comp, inc_strict, ← Category.comp_id ((of X R).map _), ← ev_apply]
  exact (partEquiv_ev ..).trans (by simp [onΓ]; rfl)

theorem matrix_zero {h} : matrix (a := a) (b := b) (0 : Matrix ι κ (Forms X R)) h = 0 :=
  ObjectProperty.hom_ext _ ((congrArg _ (row_ext fun v => (strict_row ..).trans (by simp))).trans ((of X R).map_zero ..))

theorem hrank_zero {E F : Cx X R} {g : E ⟶ F} : Cx.hrank g a 0 = 0 ↔ ((Γ X R).map g).part a = 0 := by
  rw [hrank_eq_zero_iff]
  have w := fun x => congr(Variety.Rep.Hom.part $((CohomologyZeroIsoSections X R).hom.naturality g) a x)
  simp only [part_comp] at w
  simp only [LinearMap.ext_iff, (bijective_part ((CohomologyZeroIsoSections X R).app E) a).2.forall, Iso.app_hom, ← w, LinearMap.zero_apply]
  exact forall_congr' fun _ => (map_eq_zero_iff _ (bijective_part ((CohomologyZeroIsoSections X R).app F) a).1).symm

theorem comp_eq_zero {E F : FiniteComplexes X R} (f : sheaf R ι b ⟶ E) {g : E ⟶ F} (z : Cx.hrank g.hom (-b) 0 = 0) : f ≫ g = 0 :=
  ObjectProperty.hom_ext _ (sheaf_ext fun i => (Category.assoc ..).symm.trans (.trans ((partEquiv ..).map_eq_zero_iff.1 (by rw [partEquiv_comp, hrank_zero.1 z]; rfl)) comp_zero.symm))

theorem exists_sections (E : FiniteComplexes X R) (b : X.G) : ∃ (n : ℕ) (p : sheaf R (Fin n) b ⟶ E), ∀ {F} (g : E ⟶ F), p ≫ g = 0 → Cx.hrank g.hom (-b) 0 = 0 := by
  have := (space_H (cohomologyLength_ne_top E.2 (-b) 0)).1
  have := Module.Finite.of_surjective _ (bijective_part ((CohomologyZeroIsoSections X R).app E.obj) (-b)).2
  obtain ⟨n, v, span⟩ := Module.Finite.exists_fin (R := R) (M := ((Γ X R).obj E.obj).Part (-b))
  obtain ⟨p, e⟩ := exists_desc fun i => (partEquiv ..).symm (v i)
  refine ⟨n, ObjectProperty.homMk p, fun g z => hrank_zero.2 (LinearMap.ext_on_range span fun i => ?_)⟩
  rw [← (partEquiv ..).eq_symm_apply.1 (e i), ← partEquiv_comp, Category.assoc, show p ≫ g.hom = 0 from congr($(z).hom)]; simp

end GaussianVarieties.Heart
