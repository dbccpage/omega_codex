import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.InnerSymmetries02
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Realisation
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.LengthRules
import Gln.GaussianModel.Foundations.Ultralimits.Quotient

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub Curves CategoryTheory
open GaussianFoundations.Laurent (Op)

theorem exists_lin {R W : Type} [Ring R] [Length R] [AddCommGroup W] [Module R W] [Short R W] (pos : 0 < rlen (⊤ : Submodule R W)) :
    ∃ (N : Lin) (_ : Ranked N) (op : Module.End R W →+* Op N) (sub : SupHom (Submodule R W) (N.Sub Unit)), ∀ A,
      rk (sub A) = rlen A / rlen (⊤ : Submodule R W) ∧ ∀ r, sub (A.map r) = (toMap (op r)).image (sub A) := by
  let ρ : Prerank (.ofModule R W) :=
    { rank X := rlen (ofModule.symm X) / rlen (⊤ : Submodule R W)
      top := by simpa [rlen, len_top_congr (.funUnique Unit R W)] using div_self pos.ne'
      exact {ι _ _ _} f X := by
        cases nonempty_fintype ι
        rw [← add_div, ← length_inf_ker_add_map (f.linearMap R) (ofModule.symm X)]; congr 3
      mono {ι _ _ _} l := by cases nonempty_fintype ι; gcongr }
  let o : Module.End R W →+* Op (.ofModule R W) := .mk' ⟨⟨fun r => ⟨r.toAddMonoidHom, ofModule (LinearMap.eqLocus (r ∘ₗ .proj (Sum.inl ()))
    (.proj (Sum.inr ()))), fun v w => (Laurent.unit_fun_eq (v := r ∘ v) (w := w)).symm⟩, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl
  let s := (Submodule.orderIsoMapComap (LinearEquiv.funUnique Unit R W)).symm.trans ofModule
  have e (A x) : x ∈ s A ↔ x () ∈ A := .rfl
  refine ⟨ρ.Quot, inferInstance, (Op.mapHom ρ.proj).comp o, ⟨fun A => ρ.proj (s A), by simp⟩, fun A => ⟨?_, fun r => ?_⟩⟩
  · rw [← realLength_map (LinearEquiv.funUnique Unit R W).symm.injective A, Submodule.map_equiv_eq_comap_symm]; exact ρ.rk_proj _
  · refine .trans (congrArg (ρ.proj ·) (SetLike.ext fun x => ?_)) ((ρ.proj.map_image (f := toMap (o r))).trans (by rw [onMap_toMap]; rfl))
    simp only [Lin.Map.mem_image, e, Laurent.exists_unit_fun, Laurent.unit_fun_eq]; rfl

variable {C : Type*} [Category.{0} C] [Preadditive C] {good : C → Prop} (ρ : Rank good)

structure Images (A : C) (s : Set C) where
  N : Lin
  [ranked : Ranked N]
  op : End A →+* Op N
  im {P : C} : (P ⟶ A) → N.Sub Unit
  rk_im {P : C} (u : P ⟶ A) : P ∈ s → rk (im u) = ρ.rk u / ρ.size A
  im_comp {P : C} (u : P ⟶ A) (r : End A) : P ∈ s → im (u ≫ r) = (toMap (op r)).image (im u)
  comp_le {P Q : C} (v : P ⟶ Q) (u : Q ⟶ A) : P ∈ s → Q ∈ s → im (v ≫ u) ≤ im u
  add_le {P : C} (u v : P ⟶ A) : P ∈ s → im (u + v) ≤ im u ⊔ im v

attribute [instance] Images.ranked

theorem exists_images [HasSums good] {α : Type} {X : α → C} (h : ∀ a, good (X a)) {A} (g : good A) (pos : 0 < ρ.size A) :
    Nonempty (Images ρ A (.range X)) := by
  choose b sum ok using fun P Q : Subtype good => HasSums.exists_sum P.2 Q.2
  let _ : Mul (Subtype good) := ⟨fun P Q => ⟨_, ok P Q⟩⟩
  let Y := FreeMagma.lift fun o : Option α => (o.elim ⟨A, g⟩ fun a => ⟨_, h a⟩ : Subtype good)
  let D := InducedCategory C fun t => (Y t).1
  have : HasSums fun _ : D => True := ⟨fun {P Q} _ _ => ⟨⟨FreeMagma.mul P Q, ⟨(b ..).fst⟩, ⟨(b ..).snd⟩, ⟨(b ..).inl⟩, ⟨(b ..).inr⟩,
    InducedCategory.hom_ext (b ..).inl_fst, InducedCategory.hom_ext (b ..).inl_snd, InducedCategory.hom_ext (b ..).inr_fst,
      InducedCategory.hom_ext (b ..).inr_snd⟩, InducedCategory.hom_ext (sum ..), trivial⟩⟩
  obtain ⟨R, Φ, len⟩ := (ρ.comap (good' := fun _ : D => True) (inducedFunctor _) fun {P} _ => (Y P).2).model
  let a : D := FreeMagma.of none
  have r {P : D} (u : P ⟶ a) : rlen (LinearMap.range (Φ.map u).hom) = ρ.rk u.hom := by
    rw [rlen, len trivial trivial]; exact ENNReal.toReal_ofReal (ρ.rk_nonneg (Y P).2 g _)
  have : Short R (Φ.obj a) := ⟨by simpa using (len trivial trivial (𝟙 a)).trans_ne ENNReal.ofReal_ne_top⟩
  have top : rlen (⊤ : Submodule R (Φ.obj a)) = ρ.size A := .trans (by simp) (r (𝟙 a))
  have comp {P Q T : D} (u : P ⟶ Q) (v : Q ⟶ T) := congr($(Φ.map_comp u v).hom)
  have fac {P Q : D} {w : P ⟶ a} (u : P ⟶ Q) (v : Q ⟶ a) (e : u.hom ≫ v.hom = w.hom) : (Φ.map w).hom = (Φ.map v).hom ∘ₗ (Φ.map u).hom :=
    (InducedCategory.hom_ext e : u ≫ v = w) ▸ comp u v
  have add {P Q : D} (u v : P ⟶ Q) := congr($(Φ.map_add (f := u) (g := v)).hom)
  let φ : End A →+* Module.End R (Φ.obj a) := .mk' ⟨⟨fun u => (Φ.map (X := a) (Y := a) ⟨u⟩).hom, congr($(Φ.map_id a).hom)⟩,
    fun u v => @comp a a a ⟨v⟩ ⟨u⟩⟩ fun u v => @add a a ⟨u⟩ ⟨v⟩
  obtain ⟨N, _, op, sub, e⟩ := exists_lin (top ▸ pos)
  have (P : C) : ∃ im : (P ⟶ A) → N.Sub Unit, P ∈ Set.range X → ∃ (t : D) (i : (Y t).1 ≅ P), ∀ u, im u = sub (LinearMap.range (Φ.map (X := t) (Y := a) ⟨i.hom ≫ u⟩).hom) := by
    obtain ⟨k, rfl⟩ | n := em (P ∈ Set.range X)
    exacts [⟨_, fun _ => ⟨FreeMagma.of (some k), .refl _, fun _ => rfl⟩⟩, ⟨⊥, n.elim⟩]
  choose im t i q using this
  refine ⟨N, op.comp φ, im _, fun {P} u m => ?_, fun {P} u r m => ?_, fun {P Q} v u m n => ?_, fun {P} u v m => ?_⟩
  · rw [q P m, (e _).1, r, top]; exact congrArg (· / _) (ρ.iso_comp (Y _).2 (Set.forall_mem_range.2 h P m) g (i P m).hom u)
  · rw [RingHom.comp_apply, q P m, q P m, ← (e _).2, ← LinearMap.range_comp]
    exact congr(sub (LinearMap.range $(fac (Q := a) (w := ⟨_⟩) ⟨(i P m).hom ≫ u⟩ ⟨r⟩ (Category.assoc ..))))
  · have : ((i P m).hom ≫ v ≫ (i Q n).inv) ≫ (i Q n).hom ≫ u = (i P m).hom ≫ v ≫ u := by simp
    rw [q P m, q Q n]
    exact OrderHomClass.mono sub ((congrArg _ (fac (Q := t Q n) (w := ⟨_⟩) ⟨_⟩ ⟨_⟩ this)).trans_le (LinearMap.range_comp_le_range ..))
  · rw [q P m, q P m, q P m, ← SupHomClass.map_sup]
    have := congr((Φ.map (X := t P m) (Y := a) ⟨$(Preadditive.comp_add _ _ _ (i P m).hom u v)⟩).hom).trans (@add _ a ⟨_⟩ ⟨_⟩)
    exact OrderHomClass.mono sub ((congrArg _ this).trans_le (LinearMap.range_add_le ..))

end SteinbergRankThree.Bundles.DeFinettiTheory
