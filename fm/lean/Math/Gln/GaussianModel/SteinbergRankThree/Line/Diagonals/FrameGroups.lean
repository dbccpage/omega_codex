import Gln.GaussianModel.SteinbergRankThree.Line.Sites.AffineGroup
import Gln.GaussianModel.MaassForms.Curve.Frames

noncomputable section
namespace SteinbergRankThree.Line.Embedding
open GaussianFoundations Maass Filter Topology Divisor
variable {K : Type} [Field K] [NumberField K] {v : Ideles.Place K} {E : Type} [NormedField E] (F : Embedding v E) {k : Lin} [Tensor k]

@[simps] def lift : Frame k (Shift v) (Away v) ≃ Frame k F.Affine (Away v) where
  toFun T := ⟨fun D => T.K (F.toDiv D), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun _ => T.on_K _, by simp [T.rk_K],
    fun D D' => T.K_sup (F.toDiv D) (F.toDiv D')⟩
  invFun T := ⟨fun D => T.K (F.toDiv.symm D), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun _ => T.on_K _, by simp [T.rk_K],
    fun D D' => T.K_sup (F.toDiv.symm D) (F.toDiv.symm D')⟩

variable (T T' : Frame k (Shift v) (Away v)) {α : Profile (Shift v)}

@[simp] theorem toDiv_smul (g D) : F.toDiv (F.ofShift g • D) = g • F.toDiv D := by ext; simp [← map_inv]
theorem lift_sub (D) : F.lift (T.sub D) = (F.lift T).sub (F.toDiv.symm D) := by apply Frame.ext <;> simp [funext_iff]
theorem lift_translate (g) : F.lift (T.translate g) = (F.lift T).translate (F.ofShift g) := by apply Frame.ext <;> simp [funext_iff]
theorem lift_move (g) : F.lift (T.move g) = (F.lift T).move g := rfl
theorem lift_box (A B) : (F.lift T).box (F.lift T') A B = T.box T' (F.toDiv A) (F.toDiv B) := rfl

theorem about_extend_apply (f : F.Circle) (x y : Away v) : (extend f α).about x y = α (shift (y - f • x)) := by
  rw [← coe_toDiv, about_extend, Line.about_apply]

theorem isBox_extend {A B} : IsBox (extend 1 α) A B ↔ IsBox α (F.toDiv A) (F.toDiv B) := by simp [IsBox, about_extend_apply]

theorem lift_D [Complete k] (α) : (F.lift T).D (F.lift T') (extend 1 α) = T.D T' α := eq_of_forall_le_iff fun X => by
  rw [Frame.le_D, Frame.le_D, F.toDiv.surjective.forall₂]; simp only [isBox_extend]; rfl

variable {F T T'} in
theorem rules_of_lift {c V D} (h : (F.lift T).Rules c V (F.lift T') (extend 1 α) D) : T.Rules c (F.ofShift ⁻¹' V) T' α D := by
  have e : ∫ g, extend (1 : F.Circle) α g ^ 2 = ∫ g, α g ^ 2 := by
    convert mass_extend (1 : F.Circle) (α.weigh α 1) using 1 <;> rw [mass_eq_integral] <;> congr 1 <;> ext g
    · obtain ⟨c, f, rfl⟩ := exists_affine g; simp +contextual [sq]
    · simp [sq]
  refine ⟨fun {A B} b => h.le_box (A := F.toDiv.symm A) (B := F.toDiv.symm B) (F.isBox_extend.2 b), by simpa [e] using h.exc_le,
    fun {B A} s l l' a m => ?_⟩
  have := h.excess_box_le (E := F.toDiv.symm B) (A := F.toDiv.symm A) ?_ (by simpa) (by simpa) a fun g x => ?_
  · simpa [e, lift_box] using this
  · refine (closure_minimal (fun g n => ?_) (α.hasCompactSupport.image isOpenEmbedding_ofShift.continuous).isClosed).trans (Set.image_subset_iff.2 s)
    obtain ⟨c, f, rfl⟩ := exists_affine g
    obtain ⟨rfl, z⟩ : f = 1 ∧ α (shift c) ≠ 0 := by simpa using n
    exact ⟨shift c, subset_tsupport _ z, rfl⟩
  obtain ⟨c, f, rfl⟩ := exists_affine g
  obtain rfl | n := eq_or_ne f 1
  · simpa using m (shift c) x
  · simp [n]

def restrict (C : Curve k F.Affine (Away v)) : Curve k (Shift v) (Away v) where
  frames := {T | F.lift T ∈ C.frames}
  bound := C.bound
  nhd := F.ofShift ⁻¹' C.nhd
  bound_nonneg := C.bound_nonneg
  nhd_mem := isOpenEmbedding_ofShift.continuous.tendsto' 1 1 (map_one _) C.nhd_mem
  unbounded w := let ⟨T, h⟩ := C.unbounded w; ⟨F.lift.symm T, h⟩
  sub_mem m D := by simpa only [Set.mem_ofPred_eq, lift_sub] using C.sub_mem m _
  translate_mem m g := by simpa only [Set.mem_ofPred_eq, lift_translate] using C.translate_mem m _
  move_mem m := C.move_mem m
  compatible m m' d α := (C.compatible m m' d (extend 1 α)).imp fun D h A B l l' =>
    rules_of_lift (by rw [lift_sub, lift_sub]; exact h _ _ (by simpa) (by simpa))

@[simp] theorem mem_restrict {C : Curve k F.Affine (Away v)} {T} : T ∈ (F.restrict C).frames ↔ F.lift T ∈ C.frames := .rfl

end SteinbergRankThree.Line.Embedding
