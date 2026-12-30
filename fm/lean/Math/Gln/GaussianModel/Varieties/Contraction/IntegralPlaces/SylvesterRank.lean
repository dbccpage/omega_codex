import Gln.GaussianModel.Cohomology.Rank.Action
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.AdditiveFunctions
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.UniversalProperty
import Mathlib.CategoryTheory.Preadditive.Mat

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Integral
open CategoryTheory Limits RamanujanBound GaussianCohomology GaussianFoundations.Laurent Opposite
open scoped Freyd

scoped instance instHasKernelsOppositeOfHasCokernels {C : Type*} [Category C] [HasZeroMorphisms C] [HasCokernels C] : HasKernels Cᵒᵖ := ⟨fun f => ⟨_, CokernelCofork.IsColimit.ofπOp _ (cokernel.condition f.unop) (cokernelIsCokernel f.unop)⟩⟩

def kernelUnop {C : Type*} [Category C] [HasZeroMorphisms C] [HasCokernels C] {X Y : Cᵒᵖ} (f : X ⟶ Y) : (kernel f).unop ≅ cokernel f.unop :=
  ((KernelFork.IsLimit.ofιUnop _ (kernel.condition f) (kernelIsKernel f)).coconePointUniqueUpToIso (cokernelIsCokernel f.unop) :)

theorem exists_length {Q : Type*} [Category Q] [Preadditive Q] [HasFiniteBiproducts Q] [HasBinaryBiproducts Q] (r : ∀ {X Y : Q}, (X ⟶ Y) → ℝ)
    (mul : ∀ {W X Y Z} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z), r (a ≫ b ≫ c) ≤ r b) (sum : ∀ {W X Y Z} (a : W ⟶ X) (b : Y ⟶ Z), r (biprod.map a b) = r a + r b)
    (le : ∀ {X Y Z} (a : X ⟶ Y) (b : Y ⟶ Z), r a + r b ≤ r (𝟙 Y) + r (a ≫ b)) :
    ∃ _ : SemiLength (Freyd (Freyd Q)ᵒᵖ), ∀ {X Y} (f : X ⟶ Y), rank ((Freyd.of _).map ((Freyd.of Q).map f).op) = r f := by
  let μ (X : Freyd Q) := r (𝟙 X.G) - r X.rel
  have key {X Y : Freyd Q} (f : X ⟶ Y) : ∃ Z, Nonempty (cokernel f ≅ Z) ∧ μ Y ≤ μ X + μ Z := by
    obtain ⟨g, ⟨h, e⟩, rfl⟩ := Freyd.exists_homMk f
    refine ⟨_, ⟨(cokernelIsCokernel _).coconePointUniqueUpToIso (Freyd.isColimitCokernel g _)⟩, show _ - _ ≤ _ - _ + (r (𝟙 Y.G) - r (biprod.desc Y.rel g)) from ?_⟩
    have := le (biprod.map (𝟙 Y.R) X.rel) (biprod.desc Y.rel g)
    rw [show 𝟙 (Y.R ⊞ X.G) = biprod.map (𝟙 _) (𝟙 _) by cat_disch, sum, sum, show biprod.map _ _ ≫ _ = biprod.desc (𝟙 _) h ≫ Y.rel ≫ 𝟙 _ by ext <;> simp [e]] at this
    linarith [mul (biprod.desc (𝟙 _) h) Y.rel (𝟙 _)]
  have epi {X Y : Freyd Q} (f : X ⟶ Y) [Epi f] : μ Y ≤ μ X := by
    obtain ⟨Z, ⟨e⟩, l⟩ := key f
    obtain ⟨h, e⟩ := (Freyd.of_π_eq_zero (g := 𝟙 Z.G)).1 (((isZero_cokernel_of_epi f).of_iso e.symm).eq_of_tgt ..)
    exact l.trans (by simpa [μ, e] using mul h Z.rel (𝟙 _))
  have iso {X Y} (e : X ≅ Y) : μ X = μ Y := (epi e.inv).antisymm (epi e.hom)
  replace key {X Y : Freyd Q} (f : X ⟶ Y) : μ Y ≤ μ X + μ (cokernel f) := let ⟨_, ⟨e⟩, l⟩ := key f; iso e ▸ l
  have add (X Y) : μ (X ⊞ Y) = μ X + μ Y := by
    refine ((key biprod.inl).trans_eq (congrArg _ (iso cokernelBiprodInlIso))).antisymm ?_
    let Z : Freyd Q := ⟨biprod.map X.rel Y.rel⟩
    let p : X ⊞ Y ⟶ Z := biprod.desc (Freyd.homMk biprod.inl ⟨biprod.inl, by simp [Z]⟩) (Freyd.homMk biprod.inr ⟨biprod.inr, by simp [Z]⟩)
    have : Epi p := epi_of_epi_fac (h := 𝟙 Z) (f := biprod.lift (Freyd.homMk biprod.fst ⟨biprod.fst, by simp [Z]⟩) (Freyd.homMk biprod.snd ⟨biprod.snd, by simp [Z]⟩))
      (by simp [p, Freyd.homMk_comp, Freyd.homMk_add, Freyd.id_def, Z])
    refine (epi p).trans_eq' ?_
    simp only [μ, Z, show 𝟙 (X.G ⊞ Y.G) = biprod.map (𝟙 _) (𝟙 _) by cat_disch, sum]; ring
  obtain ⟨χ, h, e⟩ := Freyd.exists_additive (P := (Freyd Q)ᵒᵖ) (μ ·.unop) (fun e => iso e.unop.symm) fun X Y => (iso (biprod.opIso X.unop Y.unop).unop).trans (add ..)
  let : SemiLength _ := ⟨χ, fun X => by rw [Freyd.additive_eq h, e, e, e, iso (kernelUnop X.rel)]; linarith [key X.rel.unop], h⟩
  refine ⟨this, fun {X Y} f => ?_⟩
  have zero (X) : μ ((Freyd.of Q).obj X) = r (𝟙 X) := sub_eq_self.2 <| by
    have z {X Y Z W : Q} : r (0 : X ⟶ Y) = r (0 : Z ⟶ W) := le_antisymm (by simpa using mul (0 : X ⟶ Z) 0 (0 : W ⟶ Y)) (by simpa using mul (0 : Z ⟶ X) 0 (0 : Y ⟶ W))
    exact z.trans (left_eq_add.1 (z.trans ((congrArg r (by cat_disch)).trans (sum (0 : X ⟶ X) (0 : X ⟶ X)))))
  have k : χ _ = χ _ - _ := (len_congr (PreservesKernel.iso (Freyd.of _) ((Freyd.of Q).map f).op)).trans (len_kernel _)
  rw [e, e, iso (kernelUnop ((Freyd.of Q).map f).op ≪≫ (cokernelIsCokernel _).coconePointUniqueUpToIso (Freyd.isColimitπ ⟨f⟩)), zero] at k
  exact (sub_right_inj.1 k).symm

structure Rows (A : Type) where
  ι : Type
  [fintype : Fintype ι]
  [dec : DecidableEq ι]
attribute [instance] Rows.fintype Rows.dec

section
variable {K A : Type} [Field K] [Ring A] [Algebra K A]
instance : Category (Rows A) := { Hom X Y := Matrix X.ι Y.ι A, id _ := 1, comp f g := f * g, assoc := Matrix.mul_assoc }
theorem comp_eq {X Y Z : Rows A} (f : Matrix X.ι Y.ι A) (g : Matrix Y.ι Z.ι A) : CategoryStruct.comp (X := X) (Y := Y) (Z := Z) f g = f * g := rfl
instance : Preadditive (Rows A) := ⟨fun X Y => inferInstanceAs (AddCommGroup (Matrix X.ι Y.ι A)), fun _ _ _ => Matrix.add_mul, fun _ _ _ => Matrix.mul_add⟩
instance : Linear K (Rows A) := ⟨fun X Y => inferInstanceAs (Module K (Matrix X.ι Y.ι A)), fun _ _ _ => Matrix.smul_mul, fun _ _ _ => Matrix.mul_smul⟩
instance : HasFiniteBiproducts (Rows A) :=
  have e {J : Type} [Fintype J] [DecidableEq J] {F : J → Rows A} {X : Type} (m : Matrix X (Σ i, (F i).ι) A) (i p q) :
    (m * Matrix.of fun (a : Σ i, (F i).ι) b => if a = ⟨i, b⟩ then (1 : A) else 0) p q = m p ⟨i, q⟩ := by simp [Matrix.mul_apply]
  have : HasFiniteProducts (Rows A) := ⟨fun n =>
    have (F : Fin n → Rows A) : HasProduct F := ⟨Fan.mk (f := F) ⟨Σ i, (F i).ι⟩ fun i => Matrix.of fun a b => if a = ⟨i, b⟩ then 1 else 0,
      Fan.IsLimit.mk _ (fun c p q => c.proj q.1 p q.2) (fun _ i => Matrix.ext (e _ i)) fun _ m h => Matrix.ext fun p q => (e m q.1 p q.2).symm.trans (congrFun₂ (h q.1) p q.2)⟩
    ⟨fun _ => hasLimit_of_iso Discrete.natIsoFunctor.symm⟩⟩
  .of_hasFiniteProducts
instance : HasBinaryBiproducts (Rows A) := hasBinaryBiproducts_of_finite_biproducts _
end

open Matrix FormsAsCovers.Hall in
theorem exists_neumann_of_rank (K : Type) [Field K] {A : Type} [Ring A] [Algebra K A] {r} (h : IsMatrixRank (A := A) r) (one : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], r ι ι 1 = Fintype.card ι)
    (le : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : Matrix ι κ A) (b : Matrix κ μ A), r _ _ a + r _ _ b ≤ Fintype.card κ + r _ _ (a * b)) :
    ∃ (N : NeumannAlg K) (φ : A →ₐ[K] N), ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ A), mrank (a.map φ) = r _ _ a := by
  classical
  have mul {W X Y Z : Rows A} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) : r _ _ (a ≫ b ≫ c) ≤ r _ _ b := Category.assoc a b c ▸ h.mul_le a b c
  obtain ⟨_, e⟩ := exists_length (Q := Rows A) (r _ _ ·) mul (fun {W X Y Z} a b => .trans (le_antisymm
    (by rw [biprod.map_eq]; simpa [comp_eq, fromCols_mul_fromBlocks, fromCols_mul_fromRows, ← Matrix.mul_assoc] using!
      h.mul_le (fromCols (biprod.fst : W ⊞ Y ⟶ _) (biprod.snd : W ⊞ Y ⟶ _)) (fromBlocks a 0 0 b) (fromRows (biprod.inl : _ ⟶ X ⊞ Z) (biprod.inr : _ ⟶ X ⊞ Z)))
    ((h.mul_le (fromRows (biprod.inl : _ ⟶ W ⊞ Y) (biprod.inr : _ ⟶ W ⊞ Y)) (biprod.map a b) (fromCols (biprod.fst : X ⊞ Z ⟶ _) (biprod.snd : X ⊞ Z ⟶ _))).trans_eq' (by
      rw [fromRows_mul, fromRows_mul_fromCols]
      show r _ _ (fromBlocks ((biprod.inl ≫ biprod.map a b) ≫ biprod.fst) ((biprod.inl ≫ biprod.map a b) ≫ biprod.snd) ((biprod.inr ≫ biprod.map a b) ≫ biprod.fst)
        ((biprod.inr ≫ biprod.map a b) ≫ biprod.snd)) = _
      simp))) (h.blocks a b)) fun a b => (le a b).trans_eq (congrArg (· + _) (one _).symm)
  let F := (Freyd.of (Rows A)).op ⋙ Freyd.of _
  replace e {X Y : Rows A} (f : X ⟶ Y) : RamanujanBound.rank (F.map f.op) = r _ _ f := e f
  have : F.Additive := inferInstanceAs (_ ⋙ _).Additive
  have smul {X Y : Rows A} (c : K) (f : X ⟶ Y) : F.map (c • f).op = c • F.map f.op :=
    .trans (congrArg (Freyd.of (Freyd (Rows A))ᵒᵖ).map (congrArg Quiver.Hom.op ((Freyd.of _).map_smul c f))) ((Freyd.of _).map_smul c ((Freyd.of _).map f).op)
  clear_value F
  let u (x : A) : (⟨Unit⟩ : Rows A) ⟶ ⟨Unit⟩ := of fun _ _ => x
  let ρ : A →+* End (F.obj (op ⟨Unit⟩)) := .mk' ⟨⟨fun x => F.map (u x).op, F.map_id _⟩, fun x y =>
    (congrArg (F.map ·.op) (show u (x * y) = u x ≫ u y from Matrix.ext (by simp [u, comp_eq, Matrix.mul_apply]))).trans (F.map_comp (u y).op (u x).op)⟩
    fun x y => F.map_add (f := (u x).op) (g := (u y).op)
  have unit : len (F.obj (op ⟨Unit⟩)) = 1 := (rank_id _).symm.trans ((congrArg RamanujanBound.rank (F.map_id _).symm).trans ((e (𝟙 ⟨Unit⟩)).trans ((one Unit).trans (by simp))))
  obtain ⟨N, φ, k⟩ := GaussianCohomology.exists_neumann (k := K) (.mk' ρ fun c x => smul c (u x)) (unit ▸ one_pos)
  refine ⟨N, φ, fun {ι κ} _ _ a => (one_mul _).symm.trans (unit ▸ (k a).symm.trans (.trans ?_ (e (X := ⟨ι⟩) (Y := ⟨κ⟩) a)))⟩
  let p {ι : Type} [Fintype ι] (i : ι) : (⟨Unit⟩ : Rows A) ⟶ ⟨ι⟩ := of fun _ j => if i = j then 1 else 0
  let q {ι : Type} [Fintype ι] (i : ι) : (⟨ι⟩ : Rows A) ⟶ ⟨Unit⟩ := of fun j _ => if i = j then 1 else 0
  let a' : (⟨ι⟩ : Rows A) ⟶ ⟨κ⟩ := a
  refine le_antisymm ((rank_comp_comp_le (biproduct.desc fun i : κ => F.map (q i).op) (F.map a'.op) (biproduct.lift fun i : ι => F.map (p i).op)).trans_eq' (congrArg _ ?_))
    ((rank_comp_comp_le (biproduct.lift fun i : κ => F.map (p i).op) (mat ρ a) (biproduct.desc fun i : ι => F.map (q i).op)).trans_eq' (congrArg RamanujanBound.rank ?_))
  · refine biproduct.hom_ext _ _ fun i => biproduct.hom_ext' _ _ fun j => ?_
    simp only [mat, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, biproduct.matrix_π, biproduct.ι_desc, ← F.map_comp, ← op_comp]
    exact congrArg (F.map ·.op) (show p i ≫ a' ≫ q j = u (a i j) from Matrix.ext (by simp [u, p, q, a', comp_eq, Matrix.mul_apply]))
  · have sum : a' = ∑ j, (∑ i, q i ≫ u (a i j)) ≫ p j := by
      simp only [comp_eq, p, q, u]; refine Matrix.ext fun i j => ?_
      erw [Matrix.sum_apply]; simp [Matrix.mul_apply]; erw [Matrix.sum_apply]; simp [Matrix.mul_apply, a']
    refine .trans ?_ (congrArg (F.map ·.op) sum).symm
    simp only [op_sum, op_comp, F.map_sum, F.map_comp, mat, biproduct.matrix_desc, biproduct.lift_desc]; rfl

end GaussianVarieties.Integral
