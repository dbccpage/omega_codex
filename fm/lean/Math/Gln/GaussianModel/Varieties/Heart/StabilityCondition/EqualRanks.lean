import Gln.GaussianModel.Varieties.Heart.StabilityCondition.RankBounds
import Gln.GaussianModel.Varieties.MarkedSpace.Basic
import Gln.GaussianModel.Cohomology.GenericBundles.LineBundleSum

namespace GaussianVarieties.Heart
open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall.Angles GaussianCohomology Marked Submodule
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {C : Type*} [Category C] [Preadditive C] {R : Type} [Ring R] (P : C ⥤ D) (y : C ⥤ ModuleCat.{0} R) (F : RankFn D)
  {E E' X Y : D} {M N : C} {ι κ : Type} [Fintype ι] [Fintype κ]

def Alike (e : E ⟶ X) (e' : E' ⟶ X) : Prop := ∀ ⦃Y⦄ (u : X ⟶ Y), F.r (e ≫ u) = F.r (e' ≫ u)

def Gives (e : E ⟶ P.obj M) (B : Submodule R (y.obj M)) : Prop := ∃ (L N : C) (d : L ⟶ N) (o : L ⟶ M) (Z : D) (i : Z ⟶ _),
  F.IsExact i (P.map d) ∧ Alike F e (i ≫ P.map o) ∧ (y.map d).hom.ker.map (y.map o).hom = B

variable {P y F}

theorem rank_le_of_cone {e : E ⟶ X} {e' : E' ⟶ X} {c : X ⟶ Y} (t : IsTri e' c) (z : F.r (e ≫ c) = 0) {Z} (u : X ⟶ Z) : F.r (e ≫ u) ≤ F.r (e' ≫ u) := by
  linarith [(F.isExact t).ghost e u]

theorem rank_desc_le {A : ι → D} (e : ∀ i, A i ⟶ X) : F.r (biproduct.desc e) ≤ ∑ i, F.r (e i) := by
  rw [biproduct.desc_eq]; exact (F.sum_le ..).trans (Finset.sum_le_sum fun _ _ => F.right ..)

theorem Alike.desc {A A' : ι → D} {e : ∀ i, A i ⟶ X} {e' : ∀ i, A' i ⟶ X} (h : ∀ i, Alike F (e i) (e' i)) : Alike F (biproduct.desc e) (biproduct.desc e') := by
  have le {A A' : ι → D} {e : ∀ i, A i ⟶ X} {e' : ∀ i, A' i ⟶ X} (h : ∀ i, Alike F (e i) (e' i)) {Y} (u : X ⟶ Y) :
      F.r (biproduct.desc e ≫ u) ≤ F.r (biproduct.desc e' ≫ u) := by
    obtain ⟨_, c, t⟩ := IsTri.cone (biproduct.desc e')
    have z i : e' i ≫ c = 0 := by simpa using biproduct.ι _ i ≫= t.zero
    refine rank_le_of_cone t ((F.nonneg _).antisymm' ?_) u
    rw [show biproduct.desc e ≫ c = biproduct.desc (e · ≫ c) by ext; simp]
    exact (rank_desc_le _).trans (by simp [fun i => h i c, z])
  exact fun _ u => (le h u).antisymm (le (fun i _ u => (h i u).symm) u)

variable {e : E ⟶ P.obj M} {B : Submodule R (y.obj M)}

theorem Gives.alike (h : Gives P y F e B) {e' : E' ⟶ _} (k : Alike F e' e) : Gives P y F e' B :=
  have ⟨_, _, d, o, _, i, x, a, b⟩ := h
  ⟨_, _, d, o, _, i, x, fun _ u => (k u).trans (a u), b⟩

theorem Gives.push (h : Gives P y F e B) (f : M ⟶ N) : Gives P y F (e ≫ P.map f) (B.map (y.map f).hom) := by
  obtain ⟨_, _, d, o, _, i, x, a, rfl⟩ := h
  exact ⟨_, _, d, o ≫ f, _, i, x, fun _ u => by simpa using a (P.map f ≫ u), by simp [map_comp]⟩

variable [HasFiniteBiproducts C] [P.Additive] [y.Additive]

theorem map_apply {L} (f : L ⟶ M) (g : M ⟶ N) (v) : (y.map g).hom ((y.map f).hom v) = (y.map (f ≫ g)).hom v := by simp

theorem sum_parts (M : ι → C) (v) : ∑ i, (y.map (biproduct.ι M i)).hom ((y.map (biproduct.π M i)).hom v) = v := by
  simp only [map_apply, ← LinearMap.sum_apply, ← ModuleCat.hom_sum, ← y.map_sum, biproduct.total]; simp

theorem isExact_iso {Z} {f : E ⟶ X} {g : X ⟶ Y} (h : F.IsExact f g) (i : Z ≅ X) {E' Y'} (a : E' ≅ E) (b : Y ≅ Y') {f' g'} (x : f' ≫ i.hom = a.hom ≫ f)
    (z : i.hom ≫ g ≫ b.hom = g') : F.IsExact f' g' := by
  obtain rfl := i.eq_comp_inv.2 x
  subst z
  exact ⟨by simp [reassoc_of% h.zero], by simpa [F.dim_iso i] using h.add⟩

@[simp] theorem sumIso_hom (M : ι → C) : (Angles.sumIso P M).hom = biproduct.lift fun i => P.map (biproduct.π M i) := rfl
@[simp] theorem sumIso_inv (M : ι → C) : (Angles.sumIso P M).inv = biproduct.desc fun i => P.map (biproduct.ι M i) := rfl

theorem Gives.desc {A : ι → D} {e : ∀ i, A i ⟶ P.obj M} {B : ι → Submodule R (y.obj M)} (h : ∀ i, Gives P y F (e i) (B i)) : Gives P y F (biproduct.desc e) (⨆ i, B i) := by
  choose L N d o Z j x a b using h
  refine ⟨_, _, biproduct.map d, biproduct.desc o, _, biproduct.map j ≫ (Angles.sumIso P L).inv,
    isExact_iso (.map x) (Angles.sumIso P L) (.refl _) (Angles.sumIso P N).symm (by rw [Category.assoc, Iso.inv_hom_id]; simp) ?_, ?_, le_antisymm ?_ (iSup_le fun i => ?_)⟩
  · rw [← Iso.eq_inv_comp]
    exact biproduct.hom_ext' _ _ fun i => by simpa using congrArg P.map (biproduct.ι_map d i).symm |>.trans (P.map_comp ..)
  · convert Alike.desc a; ext; simp [← P.map_comp]
  · rintro _ ⟨v, z, rfl⟩
    rw [← sum_parts L v, map_sum]
    refine sum_mem fun i _ => mem_iSup_of_mem i ((b i).le ⟨(y.map (biproduct.π L i)).hom v, ?_, by rw [map_apply (biproduct.ι L i), biproduct.ι_desc]⟩)
    simpa only [map_apply, biproduct.map_π, map_zero, SetLike.mem_coe, LinearMap.mem_ker] using congrArg (y.map (biproduct.π N i)).hom z
  · rw [← b]
    rintro _ ⟨v, z : _ = _, rfl⟩
    refine ⟨(y.map (biproduct.ι L i)).hom v, show _ = _ from ?_, by rw [map_apply, biproduct.ι_desc]⟩
    rw [map_apply, biproduct.ι_map, ← map_apply, z, map_zero]

variable [Norm R] [Neumann R]

structure SameRanks (P : C ⥤ D) (y : C ⥤ ModuleCat.{0} R) (F : RankFn D) : Prop where
  finite (M : C) : FinDim R (y.obj M)
  rank {M N : C} (f : M ⟶ N) : F.r (P.map f) = linearMapRealRank (y.map f).hom

variable (same : SameRanks P y F)
include same

theorem Gives.rank (h : Gives P y F e B) : F.r e = rdim R B := by
  obtain ⟨L, N, d, o, _, i, x, a, rfl⟩ := h
  have := same.finite L
  have := hasBinaryBiproducts_of_finite_biproducts C
  have e := a (𝟙 _)
  rw [Category.comp_id, Category.comp_id] at e
  have k : (y.map (biprod.lift d o)).hom.ker = (y.map d).hom.ker ⊓ (y.map o).hom.ker := by
    refine le_antisymm (fun v (z : _ = _) => ⟨show _ = _ from ?_, show _ = _ from ?_⟩) fun v ⟨(p : _ = _), (q : _ = _)⟩ => by simp [biprod.lift_eq, p, q]
    · simpa only [map_apply, biprod.lift_fst, map_zero] using congrArg (y.map biprod.fst).hom z
    · simpa only [map_apply, biprod.lift_snd, map_zero] using congrArg (y.map biprod.snd).hom z
  have s : F.r (i ≫ P.map (biprod.lift d o)) = F.r (i ≫ P.map o) := le_antisymm
    (F.le_of_eq_comp (𝟙 _) (P.map biprod.inr) (by simp [biprod.lift_eq, reassoc_of% x.zero])) (F.le_of_eq_comp (𝟙 _) (P.map biprod.snd) (by simp [← P.map_comp]))
  have g := x.ghost (𝟙 _) (P.map (biprod.lift d o))
  have f := F.frobenius i (P.map (biprod.lift d o)) (P.map biprod.fst)
  rw [← P.map_comp, biprod.lift_fst, x.zero, F.zero] at f
  simp only [Category.id_comp, s, same.rank] at f g
  have n := realDim_ker_add_lrank (y.map (biprod.lift d o)).hom
  rw [k] at n
  linarith [realDim_ker_add_lrank (y.map d).hom, realModuleDim_inf_ker_add_map (y.map o).hom (y.map d).hom.ker]

theorem Gives.exc (h : Gives P y F e B) {e' : E' ⟶ P.obj M} {B'} (k : Gives P y F e' B') {u : _ ⟶ Y} (x : F.IsExact e' u) : F.r (e ≫ u) = exc B B' := by
  have := same.finite M
  have s := (Gives.desc (P := P) (y := y) (F := F) (A := fun b => bif b then E else E') (e := Bool.rec e' e) (B := fun b => bif b then B else B') (Bool.rec k h)).rank same
  have r : F.r (biproduct.desc (f := fun b => bif b then E else E') (Bool.rec e' e)) = F.r (biprod.desc e' e) := le_antisymm
    (F.le_of_eq_comp (biproduct.desc (Bool.rec biprod.inl biprod.inr)) (𝟙 _) (by ext (_ | _) <;> simp))
    (F.le_of_eq_comp (biprod.desc (biproduct.ι (fun b => bif b then E else E') false) (biproduct.ι (fun b => bif b then E else E') true)) (𝟙 _) (by ext <;> simp))
  rw [r, x.desc, k.rank same, iSup_bool_eq] at s
  unfold Marked.exc
  linarith [realModuleDim_sup_add_inf B B', show rdim R ↥((bif true then B else B') ⊔ bif false then B else B') = rdim R ↥(B ⊔ B') from rfl]

theorem Gives.matrix (h : Gives P y F e B) {e' : E' ⟶ P.obj N} {B'} (k : Gives P y F e' B') {u : _ ⟶ Y} (x : F.IsExact e' u) (m : ι → κ → (M ⟶ N)) :
    F.r (biproduct.matrix fun i j => e ≫ P.map (m i j) ≫ u) =
      Marked.exc ((pi .univ fun _ => B).map (.pi fun j => ∑ i, (y.map (m i j)).hom ∘ₗ .proj i)) (pi .univ fun _ => B') := by
  classical
  have := same.finite
  have r := (Gives.desc fun i => h.push (biproduct.lift (m i))).exc same (.desc fun j => k.push (biproduct.ι (fun _ : κ => N) j))
    (isExact_iso (.map fun _ : κ => x) (Angles.sumIso P _) (.refl _) (.refl _) (by rw [← Iso.eq_comp_inv]; ext; simp) rfl)
  refine (congrArg F.r (by ext; simp [← P.map_comp_assoc])).trans (r.trans ?_)
  have a : ⨆ j, B'.map (y.map (biproduct.ι (fun _ : κ => N) j)).hom = (pi .univ fun _ => B').comap (.pi fun j => (y.map (biproduct.π _ j)).hom) := by
    refine le_antisymm (iSup_le fun j => map_le_iff_le_comap.2 fun v b l _ => ?_) fun v b => ?_
    · simp only [LinearMap.pi_apply, map_apply]
      obtain rfl | n := eq_or_ne j l <;> simp [*]
    · rw [← sum_parts _ v]; exact sum_mem fun j _ => mem_iSup_of_mem j (mem_map_of_mem (b j trivial))
  rw [a, ← excess_map_eq_excess_comap, ← iSup_map_single (p := fun _ : ι => B), Submodule.map_iSup, Submodule.map_iSup]
  simp only [← map_comp]
  congr! 4 with i
  ext v j
  simp only [LinearMap.comp_apply, LinearMap.pi_apply, map_apply, biproduct.lift_π]
  simp [Pi.single_apply, apply_ite]

end GaussianVarieties.Heart
