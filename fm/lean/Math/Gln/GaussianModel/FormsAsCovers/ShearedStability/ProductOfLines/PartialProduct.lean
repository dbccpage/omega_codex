import Gln.GaussianModel.FormsAsCovers.ShearedStability.StableValues.Defs
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GradedRows.Defs
import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Defs

noncomputable section

namespace FormsAsCovers.Shear.Lines
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines RamanujanBound.Descent ZeroObject
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] (S : Stable (Val R)) {I : Finset (Fin r)} {j : Fin r} {X A V : (lines r).Large R}

abbrev rowAt (a : Fin r → ℤ) (X : (lines r).Large R) : Val R := (row (lines r) R a).obj X

def Rows (Q : Val R → Prop) (X : (lines r).Large R) : Prop := ∀ a ∈ RamanujanBound.Lines.box r 0, Q (rowAt a X)

def total (X : (lines r).Large R) : ℝ := ∑ a ∈ RamanujanBound.Lines.box r 0, S.mass (rowAt a X)

def charge (I : Finset (Fin r)) (z : Fin r → ℍ) (X : (lines r).Large R) : ℂ :=
  ∑ a ∈ RamanujanBound.Lines.box r 0, (∏ i ∈ I, if a i = 0 then 1 - (z i : ℂ) else z i) * S.Z (rowAt a X)

def along (I : Finset (Fin r)) : ObjectProperty ((lines r).Large R) := fun X => (∀ a, S.P (rowAt a X)) ∧ ∀ j ∉ I, Vanishes j 0 X

theorem total_nonneg (X : (lines r).Large R) : 0 ≤ total S X := sum_nonneg (by simp)

theorem row_koszul (i a) (X : (lines r).Large R) : IsExt (rowAt (a - Pi.single i 1) X) (rowAt a X ⊞ rowAt a X) (rowAt (a + Pi.single i 1) X) :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (row (lines r) R a)
  ((koszul i X).map (row _ R a)).of_iso (rowTwist (sub_eq_add_neg ..).symm X) (Functor.mapBiprod ..) (rowTwist rfl X)

theorem mem_of_rows (h : Rows S.P X) (a) : S.P (rowAt a X) :=
  Box.induction (P := fun a => S.P (rowAt a X)) 0 h (fun i a p q => mem₃ _ (row_koszul i a X) q (mem₂ _ (.biprod ..) p p))
    (fun i a p q => mem₁ _ (row_koszul i a X) (mem₂ _ (.biprod ..) p p) q) a

theorem exists_mass_row_le (a : Fin r → ℤ) : ∃ C ≥ 0, ∀ {R : Type} [Ring R] [BigLength R] (S : Stable (Val R)) (X),
    (∀ a, S.P (rowAt (r := r) a X)) → S.mass (rowAt a X) ≤ C * total S X := by
  induction a using Box.induction (c := 0) with
  | base a m => exact ⟨1, zero_le_one, fun S X _ => by simpa [total] using single_le_sum (f := fun a => S.mass (rowAt a X)) (by simp) m⟩
  | add i a p q =>
    obtain ⟨⟨C, _, p⟩, C', _, q⟩ := And.intro p q
    exact ⟨2 * C + C', by linarith, fun S X h => by
      linarith [p S X h, q S X h, S.mass_le₂ (.biprod ..) (h a) (h a), S.mass_le₃ (row_koszul i a X) (h _) (mem₂ _ (.biprod ..) (h a) (h a))]⟩
  | sub i a p q =>
    obtain ⟨⟨C, _, p⟩, C', _, q⟩ := And.intro p q
    exact ⟨2 * C + C', by linarith, fun S X h => by
      linarith [p S X h, q S X h, S.mass_le₂ (.biprod ..) (h a) (h a), S.mass_le₁ (row_koszul i a X) (mem₂ _ (.biprod ..) (h a) (h a)) (h _)]⟩

theorem eventually_charge (I : Finset (Fin r)) (z) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ z' in nhds z, ∀ X, ‖charge S I z X - charge S I z' X‖ ≤ δ * total S X := by
  filter_upwards [(RamanujanBound.Lines.box r 0).eventually_all.2 fun a _ => Metric.tendsto_nhds.1 ((continuous_weight I a).tendsto z) δ p] with z' h X
  rw [charge, charge, ← sum_sub_distrib, total, mul_sum]
  refine norm_sum_le_of_le _ fun a m => ?_
  rw [← sub_mul, norm_mul]
  exact mul_le_mul (dist_eq_norm' (E := ℂ) .. ▸ (h a m).le) (S.norm_Z_le _) (norm_nonneg _) p.le

structure Splits (j : Fin r) (X A V : (lines r).Large R) : Prop where
  zero₀ : Vanishes j 0 A
  zero₁ : Vanishes j 0 V
  eq₀ (a : Fin r → ℤ) : a j = 1 → Nonempty (rowAt a A ≅ rowAt (a - Pi.single j 1) X)
  eq₁ (a : Fin r → ℤ) : a j = 1 → Nonempty (rowAt a V ≅ rowAt a X)

namespace Splits

theorem total_eq (h : Splits j X A V) : total S X = total S A + total S V := by
  simp only [total, sum_box j, ← sum_add_distrib]
  refine sum_congr rfl fun a m => ?_
  have e := (mem_filter.1 m).2
  have z : (a - Pi.single j 1 : Fin r → ℤ) j = 0 := by simp [e]
  rw [S.mass_iso (h.eq₀ a e).some, S.mass_iso (h.eq₁ a e).some, S.mass_zero (isZero_row.2 (h.zero₀ _ z)),
    S.mass_zero (isZero_row.2 (h.zero₁ _ z)), zero_add, zero_add]

theorem charge_eq (h : Splits j X A V) (i : j ∈ I) (z) :
    charge S I z X = (1 - z j) * charge S (I.erase j) z A + z j * charge S (I.erase j) z V := by
  simp only [charge, sum_box j, mul_sum, ← sum_add_distrib, ← mul_prod_erase _ _ i]
  refine sum_congr rfl fun a m => ?_
  have e := (mem_filter.1 m).2
  have o : (a - Pi.single j 1 : Fin r → ℤ) j = 0 := by simp [e]
  rw [prod_congr rfl (g := fun i => if a i = 0 then 1 - (z i : ℂ) else z i) fun i m => by simp [ne_of_mem_erase m],
    S.Z_iso (h.eq₀ a e).some, S.Z_iso (h.eq₁ a e).some, S.Z_zero (isZero_row.2 (h.zero₀ _ o)), S.Z_zero (isZero_row.2 (h.zero₁ _ o))]
  simp [e, mul_assoc]

theorem rows_iff (h : Splits j X A V) {Q : Val R → Prop} (z : ∀ {X}, IsZero X → Q X) (i : ∀ {X Y}, Q X → (X ≅ Y) → Q Y) :
    Rows Q X ↔ Rows Q A ∧ Rows Q V := by
  refine ⟨fun k => ⟨fun a m => ?_, fun a m => ?_⟩, fun k a m => ?_⟩ <;> obtain e | e := mem_box.1 m j
  · exact z (isZero_row.2 (h.zero₀ _ e))
  · exact i (k _ (sub_mem_box m e)) (h.eq₀ a e).some.symm
  · exact z (isZero_row.2 (h.zero₁ _ e))
  · exact i (k _ m) (h.eq₁ a e).some.symm
  · simpa using i (k.1 _ (add_mem_box m e)) (h.eq₀ (a + Pi.single j 1) (by simpa)).some
  · exact i (k.2 _ m) (h.eq₁ a e).some

theorem below_iff (h : Splits j X A V) {θ} : Rows (S.below θ) X ↔ Rows (S.below θ) A ∧ Rows (S.below θ) V := h.rows_iff .zero .of_iso

theorem above_iff (h : Splits j X A V) {θ} : Rows (S.above θ) X ↔ Rows (S.above θ) A ∧ Rows (S.above θ) V := h.rows_iff .zero .of_iso

end Splits

theorem along_zero (h : IsZero X) : along S I X := ⟨fun _ => S.P.prop_of_isZero (Functor.map_isZero _ h), fun _ _ a _ => isZero_iff.1 h a⟩

theorem along_ext (t : IsExt A X V) (h : along S I A) (k : along S I V) : along S I X :=
  ⟨fun a => mem₂ _ (t.map _) (h.1 a) (k.1 a), fun j m a e n => Box.zero₂ t (h.2 j m a e n) (k.2 j m a e n)⟩

instance : (along S I).IsClosedUnderIsomorphisms :=
  ⟨fun e h => along_ext S ((IsExt.id_zero _ (isZero_zero _)).iso₂ e) h (along_zero S (isZero_zero _))⟩

instance : (along S I).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, along_zero S (isZero_zero _)⟩
  isStableUnderShiftBy k := ⟨fun X h => ⟨fun a => S.P.prop_of_iso (((row _ R a).commShiftIso k).app X).symm (S.P.le_shift k _ (h.1 a)),
    fun j m a e _ => (cohomologyLength_shift₂ ..).trans (h.2 j m a e _)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun _ t => along_ext S (isTri_of_mem t).isExt

theorem converges_along (I : Finset (Fin r)) (a b : ℝ) :
    Converges (along S I) (total S) fun X => along S I X ∧ Rows (S.above a) X ∧ Rows (S.below b) X :=
  ((Converges.sum (RamanujanBound.Lines.box r 0) (fun e => (S.converges a b).comap (row (lines r) R e) S.mass_iso) (by simp)).and
    fun e : {e : Fin r → ℤ // ∃ j ∉ I, e j = 0} => Converges.zero.comap (row (lines r) R e.1) fun _ => rfl).mono
    (fun _ h => ⟨fun e m => ⟨h.2.1 e m, h.2.2 e m⟩, fun ⟨e, j, m, z⟩ => isZero_row.2 (h.1.2 j m e z)⟩)
    fun _ h _ => ⟨mem_of_rows S h.1, fun j m e z => isZero_row.1 (h.2 ⟨e, j, m, z⟩)⟩

abbrev Part (I : Finset (Fin r)) := (along S I).FullSubcategory

theorem isNorm_total (I : Finset (Fin r)) : IsNorm fun E : Part S I => total S E.obj where
  le_add {A _ C} t := (sum_le_sum fun a _ => S.mass_le₂ ((t.map (along S I).ι).map (row _ R a)) (A.2.1 a) (C.2.1 a)).trans sum_add_distrib.le
  shift_one A := sum_congr rfl fun a _ =>
    (S.mass_iso ((((along S I).ι ⋙ row _ R a).commShiftIso (1 : ℤ)).app A)).trans (S.mass_shift (A.2.1 a) 1)
  eq_zero {A} := (sum_eq_zero_iff_of_nonneg (by simp)).trans ⟨fun h => .of_full_of_faithful_of_isZero (along S I).ι _ <|
    Box.isZero fun a m => isZero_row.1 (S.isZero_of_mass (A.2.1 a) (h a m).le), fun h a _ => S.mass_zero (((along S I).ι ⋙ row _ R a).map_isZero h)⟩

theorem along_of_erase (h : along S (I.erase j) X) : along S I X := ⟨h.1, fun i m => h.2 i (mt mem_of_mem_erase m)⟩

variable (I j) in
abbrev Part.incl : Part S (I.erase j) ⥤ Part S I := (along S I).lift (along S _).ι fun E => along_of_erase S E.2

theorem along_twist (h : along S I X) {b : Fin r → ℤ} (z : ∀ i ∉ I, b i = 0) : along S I (((lines r).twist R b).obj X) :=
  ⟨fun _ => S.P.prop_of_iso (rowTwist rfl X).symm (h.1 _), fun i m a e n => by rw [cohomologyLength_twist₂, h.2 i m _ (by simp [e, z i m])]⟩

abbrev Part.twist (b : Fin r → ℤ) (z : ∀ i ∉ I, b i = 0) : Part S I ⥤ Part S I :=
  (along S I).lift ((along S I).ι ⋙ (lines r).twist R b) fun E => along_twist S E.2 z

def twistCancel {a b : Fin r → ℤ} (h : a + b = 0) (X : (lines r).Large R) : ((lines r).twist R b).obj (((lines r).twist R a).obj X) ≅ X :=
  ((lines r).twistAdd R a b 0 h ≪≫ (lines r).twistZero R).app X

instance (b : Fin r → ℤ) (z : ∀ i ∉ I, b i = 0) : (Part.twist S b z).IsEquivalence where
  essSurj := ⟨fun E => ⟨⟨_, along_twist S E.2 (b := -b) (by simpa)⟩, ⟨ObjectProperty.isoMk _ (twistCancel (neg_add_cancel b) E.obj)⟩⟩⟩

abbrev Part.lower (m : j ∈ I) : Part S I ⥤ Part S I := twist S (-Pi.single j 1) fun i h => by simp [(ne_of_mem_of_not_mem m h).symm]

theorem Part.exists_coreflection (j : Fin r) (E : Part S I) : ∃ (A : Part S (I.erase j)) (f : (incl S I j).obj A ⟶ E),
    (∀ X, Function.Bijective fun g : X ⟶ A => (incl S I j).map g ≫ f) ∧ ∀ a, a j = 1 → Nonempty (rowAt a A.obj ≅ rowAt a E.obj) := by
  obtain ⟨A, V, ⟨f, g, t⟩, h, k⟩ := exists_large_components j E.obj
  have e (a) (e : a j = 1) := (t.isExt.map (row _ R a)).nonempty_iso₁₂ (isZero_row.2 (k a e))
  have p : along S (I.erase j) A := by
    refine ⟨mem_of_rows S fun a b => ?_, fun i m => Box.vanishes (.inl rfl) fun a b z => ?_⟩ <;> obtain o | o := mem_box.1 b j
    · exact S.P.prop_of_isZero (isZero_row.2 (h a o))
    · exact S.P.prop_of_iso (e a o).some.symm (E.2.1 a)
    · exact h a o
    · exact isZero_row.1 ((isZero_row.2 (E.2.2 i (by grind) a z)).of_iso (e a o).some)
  refine ⟨⟨A, p⟩, ObjectProperty.homMk f, fun X => ?_, e⟩
  have x := X.2.2 j (by simp)
  refine ⟨fun u v e => ObjectProperty.hom_ext _ (t.cancel_left ?_ (congrArg (·.hom) e)), fun u => ?_⟩
  · exact x.perp fun a e n => (cohomologyLength_shift₂ ..).trans (k a e _)
  · obtain ⟨v, e⟩ := t.lift u.hom (x.perp k _)
    exact ⟨ObjectProperty.homMk v, ObjectProperty.hom_ext _ e⟩

theorem Part.exists_line (m : j ∈ I) : ∃ (U : Part S I ⥤ Part S (I.erase j)) (_ : U.CommShift ℤ) (_ : U.IsTriangulated)
    (_ : IsLine (incl S I j) U (lower S m)), ∀ E, Splits j E.obj (U.obj ((lower S m).obj E)).obj (U.obj E).obj := by
  obtain ⟨U, adj, e⟩ : ∃ (U : Part S I ⥤ Part S (I.erase j)) (_ : incl S I j ⊣ U),
      ∀ E a, a j = 1 → Nonempty (rowAt a (U.obj E).obj ≅ rowAt a E.obj) := by
    choose A f b e using exists_coreflection S (I := I) j
    exact ⟨_, Adjunction.adjunctionOfEquivRight (fun X E => (Equiv.ofBijective _ (b E X)).symm) fun X' X E u v => by
      obtain ⟨v, rfl⟩ := (Equiv.ofBijective _ (b E X)).surjective v
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]; exact (Category.assoc ..).symm, e⟩
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have s (E) : Splits j E.obj (U.obj ((lower S m).obj E)).obj (U.obj E).obj :=
    ⟨(U.obj _).2.2 j (by simp), (U.obj _).2.2 j (by simp), fun a h => ⟨(e _ a h).some ≪≫ rowTwist (sub_eq_add_neg ..).symm E.obj⟩, e E⟩
  have z {I : Finset (Fin r)} {E : Part S I} : IsZero E ↔ total S E.obj = 0 := (isNorm_total S I).eq_zero.symm
  refine ⟨U, _, adj.isTriangulated_rightAdjoint, ⟨adj, fun E => ?_, fun A => ?_, fun a b => ?_⟩, s⟩
  · let F := (along S I).ι
    have := preservesBinaryBiproducts_of_preservesBiproducts F
    exact (isExt_map_iff F).1 ((koszul j (F.obj ((lower S m).obj E))).of_iso (.refl _) (F.mapBiprod ..).symm (twistCancel (neg_add_cancel _) E.obj))
  · refine .of_full_of_faithful_of_isZero (along S _).ι _ (Box.isZero (c := 0) fun a b => ?_)
    obtain o | o := mem_box.1 b j
    · exact (s _).zero₀ a o
    · exact isZero_row.1 ((isZero_row.2 (A.2.2 j (by simp) _ (by simp [o]))).of_iso ((s ((incl S I j).obj A)).eq₀ a o).some)
  · rw [z, (s _).total_eq, z.1 a, z.1 b, add_zero]

theorem isZero_rowAt (h : ∀ j, Vanishes j 0 X) {a} (m : a ∈ RamanujanBound.Lines.box r 0) (n : a ≠ 1) : IsZero (rowAt a X) :=
  have ⟨j, n⟩ := Function.ne_iff.1 n; isZero_row.2 (h j a ((mem_box.1 m j).resolve_right n))

theorem bijective_row (h : ∀ j, Vanishes j 0 X) (Y) : Function.Bijective fun f : X ⟶ Y => (row (lines r) R 1).map f := by
  let j := constAdj r R 1
  have : IsIso (j.counit.app X) := (tri_cone _).isIso_left.2 <| Box.isZero (c := 0) fun a m => isZero_row.1 <| by
    have t := (tri_cone (j.counit.app X)).map (row _ R a)
    obtain rfl | n := eq_or_ne a 1
    · exact t.isIso_left.1 inferInstance
    · exact t.isExt.rot.isZero (isZero_rowAt h m n) (Functor.map_isZero _ (isZero_rowAt (vanishes_const 1 · _) m n))
  convert (((asIso (j.counit.app X)).symm.homFromEquiv (Z := Y)).trans (j.homEquiv _ Y)).bijective
  simp [Adjunction.homEquiv_unit]

variable (r) in
abbrev Part.value : Part S (∅ : Finset (Fin r)) ⥤ S.P.FullSubcategory := S.P.lift ((along S _).ι ⋙ row _ R 1) fun E => E.2.1 1

instance : (Part.value r S).IsEquivalence where
  faithful := ⟨@fun E F _ _ e => ObjectProperty.hom_ext _ ((bijective_row (E.2.2 · (by simp)) F.obj).1 congr($(e).hom))⟩
  full := ⟨@fun E F g => have ⟨f, e⟩ := (bijective_row (E.2.2 · (by simp)) F.obj).2 g.hom; ⟨ObjectProperty.homMk f, ObjectProperty.hom_ext _ e⟩⟩
  essSurj := ⟨fun W => by
    have e := asIso ((constAdj r R 1).unit.app W.obj)
    refine ⟨⟨(const r R 1).obj W.obj, mem_of_rows S fun a m => ?_, fun j _ => vanishes_const 1 j _⟩, ⟨ObjectProperty.isoMk _ e.symm⟩⟩
    obtain rfl | n := eq_or_ne a 1
    exacts [S.P.prop_of_iso e W.2, S.P.prop_of_isZero (isZero_rowAt (vanishes_const 1 · _) m n)]⟩

end FormsAsCovers.Shear.Lines
