import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section
namespace RamanujanBound.Variety.Tor
open Function CategoryTheory TensorProduct

structure Short {k : Type} [CommRing k] {X : Variety k} {U V W : X.Mod} (u : U ⟶ V) (v : V ⟶ W) : Prop where
  inj : Injective u.hom
  exact : Exact u.hom v.hom
  surj : Surjective v.hom

variable {k : Type} [Field k] {X : Variety k} {U W : X.Mod} (V : X.Mod)

def coverDeg (g : X.G) : Submodule k (X.A ⊗[k] V) := .span k {x | ∃ a b, ∃ m ∈ X.deg a, ∃ n ∈ V.deg b, a + b = g ∧ m ⊗ₜ n = x}

theorem coverDeg_internal : DirectSum.IsInternal (coverDeg V) := by
  refine isInternal_of_proj (Submodule.eq_top_iff'.2 fun x => ?_) fun g => ?_
  · induction x with
    | add _ _ a b => exact add_mem a b
    | tmul a m =>
      induction a using X.O.induction with
      | add _ _ a b => rw [add_tmul]; exact add_mem a b
      | mem g a ha =>
        induction m using V.induction with
        | add _ _ a b => rw [tmul_add]; exact add_mem a b
        | mem h m hm => exact Submodule.mem_iSup_of_mem (g + h) (Submodule.subset_span ⟨g, h, a, ha, m, hm, rfl, rfl⟩)
  · let q : V →ₗ[k] X.A →ₗ[k] X.A ⊗[k] V := DirectSum.toModule k _ _ (fun h =>
      ((TensorProduct.mk k X.A V).compl₁₂ (X.O.proj (g - h)) (V.deg h).subtype).flip) ∘ₗ (DirectSum.decomposeLinearEquiv V.deg).toLinearMap
    have hq {h m} (hm : m ∈ V.deg h) (a) : q m a = X.O.proj (g - h) a ⊗ₜ m := by
      simp [q, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hm, ← DirectSum.lof_eq_of k]
    clear_value q
    refine ⟨(lift q.flip).toAddMonoidHom, fun h x hx => ?_⟩
    have := LinearMap.eqOn_span (f := lift q.flip) (g := if h = g then .id else 0) ?_ hx
    · split_ifs at this ⊢ <;> exact this
    rintro _ ⟨a, b, m, hm, n, hn, rfl, rfl⟩
    simp only [lift.tmul, LinearMap.flip_apply, hq hn, X.O.proj_eq_ite hm, eq_sub_iff_add_eq]
    split_ifs <;> simp

abbrev cover : X.Mod where
  carrier := X.A ⊗[k] V
  deg := coverDeg V
  internal := coverDeg_internal V
  smul_mem {g h a x} ha hx := by
    refine (Submodule.span_le (p := (coverDeg V (g + h)).comap ((LinearMap.lsmul X.A _ a).restrictScalars k))).2 ?_ hx
    rintro _ ⟨b, c, m, hm, n, hn, rfl, rfl⟩
    exact Submodule.subset_span ⟨g + b, c, _, X.mul_mem ha hm, n, hn, add_assoc .., rfl⟩

def toBase : cover V ⟶ V where
  hom := LinearMap.id.liftBaseChange X.A
  map_mem {g x} hx := by
    refine (Submodule.span_le (p := (V.deg g).comap (((LinearMap.id (R := k)).liftBaseChange X.A).restrictScalars k))).2 ?_ hx
    rintro _ ⟨b, c, m, hm, n, hn, rfl, rfl⟩
    exact V.smul_mem hm hn

@[simp] theorem toBase_tmul (a : X.A) (m : V) : toBase V (a ⊗ₜ m) = a • m := rfl

def syz : X.Mod := Mod.ker (toBase V)

def toCover : syz V ⟶ cover V := ⟨(toBase V).hom.ker.subtype, id⟩

theorem short_cover : Short (toCover V) (toBase V) :=
  ⟨Subtype.val_injective, LinearMap.exact_subtype_ker_map _, fun m => ⟨1 ⊗ₜ m, one_smul X.A m⟩⟩

variable {V}

def coverMap (u : V ⟶ W) : cover V ⟶ cover W where
  hom := (u.hom.restrictScalars k).baseChange X.A
  map_mem {g x} hx := by
    refine (Submodule.span_le (p := (coverDeg W g).comap ((u.hom.restrictScalars k).lTensor X.A))).2 ?_ hx
    rintro _ ⟨b, c, m, hm, n, hn, rfl, rfl⟩
    exact Submodule.subset_span ⟨b, c, m, hm, _, u.map_mem hn, rfl, rfl⟩

theorem coverMap_toBase (u : V ⟶ W) : coverMap u ≫ toBase W = toBase V ≫ u := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add _ _ a b => rw [map_add, map_add, a, b]
  | tmul a m => exact (u.hom.map_smul a m).symm

theorem toBase_coverMap (u : V ⟶ W) (x) : toBase W (coverMap u x) = u (toBase V x) := congr($(coverMap_toBase u).hom x)

def syzygyMap₂ (u : V ⟶ W) : syz V ⟶ syz W where
  hom := (coverMap u).hom.restrict (p := (toBase V).hom.ker) (q := (toBase W).hom.ker) fun x h => by
    rw [LinearMap.mem_ker] at h ⊢; rw [toBase_coverMap, h, map_zero]
  map_mem := (coverMap u).map_mem

theorem syzygyMap₂_toCover (u : V ⟶ W) : syzygyMap₂ u ≫ toCover W = toCover V ≫ coverMap u := rfl

variable {u : U ⟶ V} {v : V ⟶ W}

theorem Short.cover (h : Short u v) : Short (coverMap u) (coverMap v) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap (M := X.A) (u.hom.restrictScalars k) h.inj,
    lTensor_exact X.A (f := u.hom.restrictScalars k) (g := v.hom.restrictScalars k) h.exact h.surj,
    LinearMap.lTensor_surjective X.A (g := v.hom.restrictScalars k) h.surj⟩

theorem Short.syz (h : Short u v) : Short (syzygyMap₂ u) (syzygyMap₂ v) where
  inj _ _ e := Subtype.ext (h.cover.inj (congrArg Subtype.val e))
  exact := by
    rintro ⟨x, hx⟩
    constructor
    · intro e
      obtain ⟨y, rfl⟩ := (h.cover.exact x).1 (congrArg Subtype.val e)
      exact ⟨⟨y, h.inj (by rw [← toBase_coverMap, map_zero]; exact hx)⟩, rfl⟩
    · rintro ⟨y, e⟩
      exact Subtype.ext ((h.cover.exact x).2 ⟨y.1, congrArg Subtype.val e⟩)
  surj := by
    rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := h.cover.surj z
    obtain ⟨m, e⟩ := (h.exact _).1 ((toBase_coverMap v y).symm.trans hz)
    obtain ⟨x, rfl⟩ := (short_cover U).surj m
    refine ⟨⟨y - coverMap u x, by rw [LinearMap.mem_ker, map_sub, toBase_coverMap, e, sub_self]⟩, Subtype.ext ?_⟩
    change coverMap v (y - coverMap u x) = coverMap v y
    rw [map_sub, h.cover.exact.apply_apply_eq_zero, sub_zero]

end RamanujanBound.Variety.Tor
