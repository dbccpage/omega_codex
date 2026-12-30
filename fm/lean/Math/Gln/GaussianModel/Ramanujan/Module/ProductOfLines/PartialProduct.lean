import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.TotalSize
import Mathlib.CategoryTheory.Triangulated.Adjunction

noncomputable section
namespace RamanujanBound.Lines
open CategoryTheory Limits Axes Axes.Large Real ZeroObject

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {I : Finset (Fin r)} {j : Fin r} {E : (lines r).Mod R}

variable (R) in
abbrev tw (a : Fin r → ℤ) : (lines r).Mod R ⥤ (lines r).Mod R := FinPart.map ((lines r).twist R a)

theorem cohomologyLength_twist_lines (a b : Fin r → ℤ) (E : (lines r).Mod R) : ((tw R a).obj E).obj.hl b = E.obj.hl (b + a) := funext (cohomologyLength_twist₂ _ _ a E.obj b)

def twZero (E : (lines r).Mod R) : (tw R 0).obj E ≅ E := ObjectProperty.isoMk _ (((lines r).twistZero R).app E.obj)

def twAdd {a b c : Fin r → ℤ} (h : a + b = c) (E : (lines r).Mod R) : (tw R b).obj ((tw R a).obj E) ≅ (tw R c).obj E :=
  ObjectProperty.isoMk _ (((lines r).twistAdd R a b c h).app E.obj)

def twCancel {a b : Fin r → ℤ} (h : a + b = 0) (E : (lines r).Mod R) : (tw R b).obj ((tw R a).obj E) ≅ E := twAdd h E ≪≫ twZero E

instance (a : Fin r → ℤ) : (tw R a).IsEquivalence where
  essSurj := ⟨fun E => ⟨_, ⟨twCancel (neg_add_cancel a) E⟩⟩⟩

variable (R) in
def along (I : Finset (Fin r)) : ObjectProperty ((lines r).Mod R) := fun E => ∀ j ∉ I, Vanishes j 0 E.obj

theorem along_iff : along R I E ↔ ∀ j ∉ I, ∀ a, a j = 0 → sizeAt E a ≤ 0 := by
  simp only [along, Vanishes, (sizeAt_nonneg ..).ge_iff_eq', sizeAt_eq_zero]

theorem along_zero (h : IsZero E) : along R I E := along_iff.2 fun _ _ a _ => by
  simpa [FinPart.isNorm.zero h] using (exists_sizeAt_le a).choose_spec R E

theorem along_ext {A V} (t : IsExt A E V) (h : along R I A) (k : along R I V) : along R I E := fun j m a e n => by
  simpa [h j m a e, k j m a e] using cohomologyLength_le_add_of_isExt t a n

instance : (along R I).IsClosedUnderIsomorphisms :=
  ⟨fun e h => along_ext ((IsExt.id_zero _ (isZero_zero _)).iso₂ e) h (along_zero (isZero_zero _))⟩

instance : (along R I).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, along_zero (isZero_zero _)⟩
  isStableUnderShiftBy k := ⟨fun E h j m a e n => ((cohomologyLength_congr₂ (FinPart.shiftIso E k) a n).trans (cohomologyLength_shift₂ ..)).trans (h j m a e _)⟩
  toIsTriangulatedClosed₂ := .mk' fun _ t => along_ext (isTri_of_mem t).isExt

variable (R) in
abbrev Part (I : Finset (Fin r)) := (along R I).FullSubcategory

theorem Part.complete {ρ : Slicing (Part R I)} {ε : ℝ} (t : ρ.Turns (standard r R) (·.obj) ε) : ρ.Complete fun E => ‖E.obj‖ := by
  refine standard_milnor.complete.restrict _ t fun E h => along_iff.2 fun j m a e => le_of_forall_gt_imp_ge_of_dense fun ε p => ?_
  obtain ⟨C, c⟩ := exists_sizeAt_le a
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p |C|
  obtain ⟨A, B, k, b, t⟩ := h δ q
  have := along_iff.1 k j m a e
  have := (c R B).trans (mul_le_mul (le_abs_self C) b B.norm_nonneg (abs_nonneg C))
  obtain t | t := t <;> linarith [sizeAt_le_add t a]

theorem along_of_erase (h : along R (I.erase j) E) : along R I E := fun i m => h i (mt Finset.mem_of_mem_erase m)

variable (R I j) in
abbrev Part.incl : Part R (I.erase j) ⥤ Part R I := (along R I).lift (along R _).ι fun E => along_of_erase E.2

theorem along_tw (h : along R I E) {b : Fin r → ℤ} (z : ∀ i ∉ I, b i = 0) : along R I ((tw R b).obj E) := fun i m a e n => by
  rw [cohomologyLength_twist_lines, h i m _ (by simp [e, z i m])]

variable (R) in
abbrev Part.lower (m : j ∈ I) : Part R I ⥤ Part R I :=
  (along R I).lift ((along R I).ι ⋙ tw R (-Pi.single j 1)) fun E => along_tw E.2 fun i h => by simp [(ne_of_mem_of_not_mem m h).symm]

instance (m : j ∈ I) : (Part.lower R m).IsEquivalence where
  essSurj := ⟨fun E => ⟨⟨_, along_tw E.2 (b := Pi.single j 1) fun i h => by simp [(ne_of_mem_of_not_mem m h).symm]⟩,
    ⟨ObjectProperty.isoMk _ (twCancel (add_neg_cancel _) E.obj)⟩⟩⟩

theorem Part.exists_coreflection (j : Fin r) (E : Part R I) : ∃ (A : Part R (I.erase j)) (f : (incl R I j).obj A ⟶ E),
    (∀ X, Function.Bijective fun g : X ⟶ A => (incl R I j).map g ≫ f) ∧ ∀ a, a j = 1 → A.obj.obj.hl a = E.obj.obj.hl a := by
  obtain ⟨A, V, ⟨f, g, t⟩, h, k⟩ := exists_components j E.obj
  have e (a) (e : a j = 1) : A.obj.hl a = E.obj.obj.hl a := funext fun n =>
    le_antisymm (by simpa [k a e] using cohomologyLength_left_le_add₂ t.isExt a n) (by simpa [k a e] using cohomologyLength_le_add_of_isExt t.isExt a n)
  have p : along R (I.erase j) A := fun i m => vanishes_of_box fun a b z n => by
    obtain o | o := mem_box.1 b j
    · exact h a o n
    · rw [e a o, E.2 i (by grind) a z]
  refine ⟨⟨A, p⟩, ObjectProperty.homMk f, fun X => ?_, e⟩
  have x := X.2 j (by simp)
  refine ⟨fun u v e => ObjectProperty.hom_ext _ (t.cancel_left ?_ (congrArg (·.hom) e)), fun u => ?_⟩
  · exact FinPart.perp_iff.2 (x.perp fun a e n => ((cohomologyLength_congr₂ (FinPart.shiftIso V (-1)) a n).trans (cohomologyLength_shift₂ ..)).trans (k a e _))
  · obtain ⟨v, e⟩ := t.lift u.hom (FinPart.perp_iff.2 (x.perp k) _)
    exact ⟨ObjectProperty.homMk v, ObjectProperty.hom_ext _ e⟩

theorem Part.exists_line (m : j ∈ I) : ∃ (U : Part R I ⥤ Part R (I.erase j)) (_ : U.CommShift ℤ) (_ : U.IsTriangulated)
    (_ : IsLine (incl R I j) U (lower R m)), ∀ E, Splits j E.obj (U.obj ((lower R m).obj E)).obj (U.obj E).obj := by
  obtain ⟨U, adj, e⟩ : ∃ (U : Part R I ⥤ Part R (I.erase j)) (_ : incl R I j ⊣ U), ∀ E a, a j = 1 → (U.obj E).obj.obj.hl a = E.obj.obj.hl a := by
    choose A f b e using exists_coreflection (R := R) (I := I) j
    exact ⟨_, Adjunction.adjunctionOfEquivRight (fun X E => (Equiv.ofBijective _ (b E X)).symm) fun X' X E u v => by
      obtain ⟨v, rfl⟩ := (Equiv.ofBijective _ (b E X)).surjective v
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]; exact (Category.assoc ..).symm, e⟩
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have s (E) : Splits j E.obj (U.obj ((lower R m).obj E)).obj (U.obj E).obj :=
    ⟨(U.obj _).2 j (by simp), (U.obj _).2 j (by simp), fun a h => (e _ a h).trans (cohomologyLength_twist_lines ..), e E⟩
  have z {I} {E : Part R I} : IsZero E ↔ total (r := r) E.obj = 0 :=
    .trans ⟨(along R I).ι.map_isZero, IsZero.of_full_of_faithful_of_isZero (along R I).ι _⟩ total_eq_zero.symm
  refine ⟨U, _, adj.isTriangulated_rightAdjoint, ⟨adj, fun E => ?_, fun A => ?_, fun a b => ?_⟩, s⟩
  · let F := (along R I).ι ⋙ (isFin _).ι
    have := preservesBinaryBiproducts_of_preservesBiproducts F
    exact (isExt_map_iff F).1 ((koszul j (F.obj ((lower R m).obj E))).of_iso (.refl _) (F.mapBiprod ..).symm
      ((isFin _).ι.mapIso (twCancel (neg_add_cancel _) E.obj)))
  · refine z.2 (total_eq_zero.2 (isZero_of_box fun a b n => ?_))
    obtain o | o := mem_box.1 b j
    · exact (s _).zero₀ a o n
    · rw [(s _).eq₀ a o]; exact A.2 j (by simp) _ (by simp [o]) n
  · rw [z, (s _).total_eq, z.1 a, z.1 b, add_zero]

end RamanujanBound.Lines
