import Gln.GaussianModel.SteinbergRankThree.Line.Sites.MultiplierGroup
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.IdeleModulus

noncomputable section
namespace SteinbergRankThree.Line.Embedding
open GaussianFoundations.Ideles (Place pnorm pnorm_pos one_lt_pnorm one_lt_pnorm')
open Maass Filter Topology MeasureTheory Function
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] {v : Place K} {E : Type} [NormedField E] (F : Embedding v E)

instance : MeasurableSpace F.Circle := ⊤
instance : MeasureSpace F.Circle := ⟨.count⟩

def Motion : Type := Away v × F.Circle
deriving TopologicalSpace, T2Space, LocallyCompactSpace, SecondCountableTopology, MeasureSpace

instance : Group F.Motion where
  mul g h := (g.1 + g.2 • h.1, g.2 * h.2)
  one := (0, 1)
  inv g := (-(g.2⁻¹ • g.1), g.2⁻¹)
  mul_assoc g h k := Prod.ext (show g.1 + g.2 • h.1 + (g.2 * h.2) • k.1 = g.1 + g.2 • (h.1 + h.2 • k.1) by rw [smul_add, mul_smul, add_assoc]) (mul_assoc g.2 _ _)
  one_mul g := Prod.ext ((zero_add _).trans (one_smul F.Circle g.1)) (one_mul g.2)
  mul_one g := Prod.ext (add_eq_left.2 (smul_zero g.2)) (mul_one g.2)
  inv_mul_cancel g := Prod.ext (neg_add_cancel (g.2⁻¹ • g.1)) (inv_mul_cancel g.2)

theorem Motion.group : IsTopologicalGroup F.Motion :=
  { continuous_mul := show Continuous fun p : (Away v × F.Circle) × Away v × F.Circle => (p.1.1 + p.1.2 • p.2.1, p.1.2 * p.2.2) by fun_prop
    continuous_inv := show Continuous fun g : Away v × F.Circle => (-(g.2⁻¹ • g.1), g.2⁻¹) by fun_prop }

instance : (volume : Measure F.Circle).IsHaarMeasure :=
  { lt_top_of_isCompact _ c := Measure.count_apply_lt_top.2 c.finite_of_discrete
    open_pos _ _ := Measure.count_ne_zero
    map_mul_left_eq_self := map_mul_left_eq_self .count }

theorem Motion.haar : (volume : Measure F.Motion).IsHaarMeasure :=
  { lt_top_of_isCompact := (inferInstance : IsFiniteMeasureOnCompacts (volume : Measure (Away v × F.Circle))).1
    open_pos := (inferInstance : (volume : Measure (Away v × F.Circle)).IsOpenPosMeasure).1
    map_mul_left_eq_self g := (((measurePreserving_add_left volume g.1).comp (measurePreserving_of_modulus (g.2.modulus_idele))).prod
      (measurePreserving_mul_left volume g.2)).map_eq }

theorem Motion.right : (volume : Measure F.Motion).IsMulRightInvariant := ⟨fun g =>
  (Measure.measurePreserving_swap.comp (((measurePreserving_mul_right volume g.2).skew_product (g := fun f (c : Away v) => c + f • g.1)
    (continuous_snd.add (continuous_fst.smul continuous_const)).measurable (.of_forall fun _ => map_add_right_eq_self volume _)).comp
      Measure.measurePreserving_swap)).map_eq⟩

def Affine : HaarGroup where
  carrier := F.Motion
  topologicalGroup := Motion.group F
  borel := inferInstanceAs (BorelSpace (Away v × F.Circle))
  haar := Motion.haar F
  right := Motion.right F

def affine : Away v × F.Circle ≃ₜ F.Affine := .refl _

variable {F} (c d u x y : Away v) (f f' : F.Circle)

@[simp] theorem affine_mul : F.affine (c, f) * F.affine (d, f') = F.affine (c + f • d, f * f') := rfl
@[simp] theorem affine_inv : (F.affine (c, f))⁻¹ = F.affine (-(f⁻¹ • c), f⁻¹) := rfl
@[simp] theorem affine_one : F.affine (0, 1) = 1 := rfl
theorem exists_affine (g : F.Affine) : ∃ c f, g = F.affine (c, f) := ⟨g.1, g.2, rfl⟩

instance : MulAction F.Affine (Away v) where
  smul g x := (F.affine.symm g).1 + (F.affine.symm g).2 • x
  one_smul x := congr((F.affine.symm $(one_mul (F.affine (x, 1)))).1)
  mul_smul g h x := congr((F.affine.symm $(mul_assoc g h (F.affine (x, 1)))).1)

@[simp] theorem affine_smul : F.affine (c, f) • x = c + f • x := rfl

variable (F) in
def ofShift : Shift v →* F.Affine := .mk' (fun g => F.affine (shift.symm g, 1)) fun _ _ => by rw [affine_mul, one_smul, one_mul]; rfl
variable (F) in
def multiplier : F.Affine →* F.Circle := .mk' (fun g => (F.affine.symm g).2) fun _ _ => rfl

@[simp] theorem ofShift_shift : F.ofShift (shift c) = F.affine (c, 1) := rfl
@[simp] theorem ofShift_smul (g : Shift v) : F.ofShift g • x = g • x := congrArg (shift.symm g + ·) (one_smul F.Circle x)
@[simp] theorem multiplier_affine : F.multiplier (F.affine (c, f)) = f := rfl

theorem isOpenEmbedding_ofShift : IsOpenEmbedding F.ofShift :=
  ⟨isEmbedding_prodMkLeft (X := Away v) (1 : F.Circle), show IsOpen (Set.range fun c : Away v => (c, (1 : F.Circle))) by
    rw [← Set.image_univ, ← Set.prod_singleton]; exact isOpen_univ.prod (isOpen_discrete _)⟩

instance : ContinuousSMul F.Affine (Away v) := ⟨show Continuous fun p : (Away v × F.Circle) × Away v => p.1.1 + p.1.2 • p.2 by fun_prop⟩
instance : MulAction.IsPretransitive F.Affine (Away v) := ⟨fun x y => ⟨F.affine (y - x, 1), by simp⟩⟩

theorem far_affine : far F.Affine (Away v) = far (Shift v) (Away v) := by
  ext s; rw [far_plane, mem_cocompact']
  exact ⟨fun ⟨K, S, c, f, h⟩ => ⟨_, c.smul_set f.isCompact, h⟩, fun ⟨K, c, h⟩ => ⟨(fun c => F.affine (c, 1)) '' K, {0},
    c.image (F.affine.continuous.comp (.prodMk_left 1)), by simp, fun x m => ⟨_, ⟨x, h m, rfl⟩, 0, rfl, by simp⟩⟩⟩

instance : FaithfulSMul F.Affine (Away v) := faithfulSMul_iff.2 fun g h => by
  obtain ⟨c, f, rfl⟩ := exists_affine g
  obtain rfl : c = 0 := by simpa using h 0
  rw [show f = 1 from eq_of_smul_eq_smul (α := Away v) (by simpa using h), affine_one]

instance : Points F.Affine (Away v) where
  free := mem_of_superset (isOpenEmbedding_ofShift.isOpen_range.mem_nhds ⟨1, rfl⟩) (Set.range_subset_iff.2 (shift.surjective.forall.2 (by simp +contextual)))
  nonempty := ⟨0⟩
  unbounded x := by rw [far_affine]; exact .of_forall (MulAction.exists_smul_eq F.Affine x)

variable (F) in
theorem exists_stabilizer : ∃ g : F.Affine, g • x = x ∧ ¬IsOfFinOrder g :=
  let ⟨f, h⟩ := Circle.exists_infinite_order F
  ⟨F.affine (x - f • x, f), by simp, fun k => h (F.multiplier.isOfFinOrder k)⟩

variable (F) in
def conjAffine (t : (Away v)ˣ) : F.Affine ≃ₜ* F.Affine :=
  .mk' (F.affine.symm.trans (((Homeomorph.smul t).prodCongr (.refl _)).trans F.affine)) fun g h =>
    Prod.ext ((smul_add t g.1 _).trans (congrArg (t • g.1 + ·) (g.2.idele_smul_comm t h.1))) rfl

@[simp] theorem conjAffine_affine (t) : F.conjAffine t (F.affine (c, f)) = F.affine (t • c, f) := rfl

theorem conjAffine_smul (t g) : F.conjAffine t g • t • x = t • g • x := by
  obtain ⟨c, f, rfl⟩ := exists_affine g; simp [f.idele_smul_comm t]

variable (F) in
def toDiv : Divisor F.Affine (Away v) ≃+o Div v where
  toFun D := ⟨D, D.nonneg, fun x => by simpa only [comp_def, ofShift_smul] using (D.continuous_orbit x).comp isOpenEmbedding_ofShift.continuous,
    far_affine.ge D.eventually_zero⟩
  invFun D := ⟨D, D.nonneg, fun _ => (continuous_div D).comp (continuous_id.smul continuous_const), far_affine.le D.eventually_zero⟩
  map_add' _ _ := rfl
  map_le_map_iff' := .rfl

@[simp] theorem coe_toDiv (D) : ⇑(F.toDiv D) = D := rfl
@[simp] theorem coe_toDiv_symm (D) : ⇑(F.toDiv.symm D) = D := rfl

variable (ψ : Profile F.Affine) (α : Profile (Shift v))

def slice (ψ : Profile F.Affine) (f : F.Circle) : Profile (Shift v) :=
  .ofFun (fun g => ψ (F.affine (shift.symm g, f))) (by simp) (by fun_prop)
    (.of_support_subset_isCompact (ψ.hasCompactSupport.isCompact.image (shift.continuous.comp F.affine.symm.continuous.fst)) fun _ z => ⟨_, subset_tsupport ψ z, rfl⟩)

def extend (f : F.Circle) (α : Profile (Shift v)) : Profile F.Affine :=
  .ofFun (fun g => if F.multiplier g = f then α (shift (F.affine.symm g).1) else 0) (fun _ => ite_nonneg (α.nonneg _) le_rfl)
    ((continuous_prod_of_discrete_right (α := Away v) (β := F.Circle)).2 fun f' => .if_const (f' = f) α.continuous continuous_const)
    (.of_support_subset_isCompact (α.hasCompactSupport.isCompact.prod (isCompact_singleton (x := f))) fun _ z =>
      ⟨subset_tsupport α (ite_ne_right_iff.1 z).2, (ite_ne_right_iff.1 z).1⟩)

@[simp] theorem slice_apply : slice ψ f (shift c) = ψ (F.affine (c, f)) := rfl
@[simp] theorem extend_apply : extend f α (F.affine (c, f')) = if f' = f then α (shift c) else 0 := rfl

@[simp] theorem slice_extend : slice (extend f α) f' = if f' = f then α else 0 := Divisor.ext (shift.surjective.forall.2 (by split <;> simp [*]))

theorem profile_ext {ψ φ : Profile F.Affine} (h : ∀ c f, ψ (F.affine (c, f)) = φ (F.affine (c, f))) : ψ = φ := Divisor.ext fun g => h g.1 g.2

@[simp] theorem extend_zero : extend f 0 = 0 := profile_ext (by simp)
@[simp] theorem slice_zero : slice 0 f = 0 := rfl

variable {ψ c f} in
theorem slice_ne_zero (h : ψ (F.affine (c, f)) ≠ 0) : slice ψ f ≠ 0 := DFunLike.ne_iff.2 ⟨shift c, h⟩

theorem finite_slice : (support (slice ψ)).Finite :=
  (ψ.hasCompactSupport.isCompact.image F.affine.symm.continuous.snd).finite_of_discrete.subset fun _ m =>
    let ⟨_, z⟩ := DFunLike.ne_iff.1 m; ⟨_, subset_tsupport ψ z, rfl⟩

theorem sum_extend_slice {s : Finset F.Circle} (h : support (slice ψ) ⊆ s) : ∑ f ∈ s, extend f (slice ψ f) = ψ :=
  profile_ext fun c f => by simpa [eq_comm (a := (0 : ℝ))] using not_imp_comm.1 fun z => h (slice_ne_zero (c := c) (f := f) z)

@[simp] theorem mass_extend : (extend f α).mass = α.mass := by
  rw [Divisor.mass_eq_integral, mass_profile]
  trans ∫ p : Away v × F.Circle, α (shift p.1) * Set.indicator {f} 1 p.2
  · exact congrArg (MeasureTheory.integral (α := Away v × F.Circle) volume) (funext fun p => (extend_apply p.1 f p.2 α).trans (by simp [Pi.single_apply]))
  · rw [Measure.volume_eq_prod, integral_prod_mul fun c => α (shift c), integral_indicator_one (.singleton f)]
    exact (congrArg (_ * ·) (count_real_singleton f)).trans (mul_one _)

theorem mass_eq_sum_slice {s : Finset F.Circle} (h : support (slice ψ) ⊆ s) : ψ.mass = ∑ f ∈ s, (slice ψ f).mass := by
  simpa using congrArg Divisor.mass (sum_extend_slice ψ h).symm

@[simp] theorem about_extend : F.toDiv ((extend f α).about x) = α.about (f • x) := Divisor.ext fun y => by
  rw [Line.about_apply, coe_toDiv, Divisor.about_apply, finsum_cond_eq_sum_of_cond_iff (extend f α) (p := (· • x = y)) (t := {F.affine (y - f • x, f)})]; · simp
  intro g; obtain ⟨c, f', rfl⟩ := exists_affine g
  simp +contextual [eq_sub_iff_add_eq]

theorem about_affine {s : Finset F.Circle} (h : support (slice ψ) ⊆ s) : ψ.about x y = ∑ f ∈ s, ψ (F.affine (y - f • x, f)) := by
  conv_lhs => rw [← sum_extend_slice ψ h, Divisor.about_sum, Divisor.sum_apply]
  exact Finset.sum_congr rfl fun f _ => by rw [← coe_toDiv, about_extend]; simp

theorem map_extend_thin : map (extend 1) (thin (Shift v)) = thin F.Affine := by
  refine le_antisymm (fun s m => ?_) fun s m => ?_ <;> obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 m
  · refine eventually_thin.2 ⟨_, isOpenEmbedding_ofShift.continuous.tendsto 1 n, δ, d, fun α z a b =>
      h _ (fun e => z (by simpa using congr(slice $e 1))) (fun g => ?_) fun g => ?_⟩ <;> obtain ⟨c, f, rfl⟩ := exists_affine g
    · simpa +contextual using fun _ => @a (shift c)
    · rw [extend_apply]; split; exacts [b _, d.le]
  · refine eventually_thin.2 ⟨_, (isOpenEmbedding_ofShift (F := F)).image_mem_nhds.2 n, δ, d, fun ψ z a b => ?_⟩
    have e : extend 1 (slice ψ 1) = ψ := (Finset.sum_singleton (fun f => extend f (slice ψ f)) 1).symm.trans <| sum_extend_slice ψ fun f m => by
      obtain ⟨g, z⟩ := DFunLike.ne_iff.1 m
      obtain ⟨_, -, e⟩ := a z
      exact Finset.mem_singleton.2 (congrArg F.multiplier e).symm
    rw [← e]
    exact h _ (fun k => z (by rw [← e, k, extend_zero])) (fun g m => (isOpenEmbedding_ofShift (F := F)).injective.mem_set_image.1 (a m)) fun _ => b _

@[simp] theorem mass_toDiv (D) : (F.toDiv D).mass = D.mass := by
  obtain ⟨n, ψ, x, h, rfl⟩ := D.exists_cells (map_extend_thin.ge range_mem_map)
  rw [map_sum, Divisor.mass_sum, Divisor.mass_sum]; congr with i
  obtain ⟨α, e⟩ := (h i).1
  simp [← e]

@[simp] theorem mass_toDiv_symm (D) : (F.toDiv.symm D).mass = D.mass := (mass_toDiv _).symm

end SteinbergRankThree.Line.Embedding
