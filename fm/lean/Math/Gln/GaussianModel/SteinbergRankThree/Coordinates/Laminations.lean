import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.StrongApproximation
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions
import Gln.GaussianModel.SteinbergRankThree.Labels.Defs

noncomputable section

namespace SteinbergRankThree
open Half MeasureTheory Coordinates

variable [Datum]

instance : MulAction Γ G := .compHom _ Γ.toG
instance : MulAction Γ Hs := .compHom _ Γ.toSL

theorem Γ.smul_G (γ : Γ) (g : G) : γ • g = Γ.toG γ * g := rfl

theorem Γ.smul_Hs (γ : Γ) (z : Hs) : γ • z = Γ.toSL γ • z := rfl

theorem Γ.smul_eq_unitMat (γ : Γ) (z : Hs) : γ • z = unitMat γ.1 • z := congrArg (· • z) (Units.ext rfl : (Γ.toSL γ).toGL = unitMat γ.1)

instance : LeafAction Hs Γ := ⟨fun _ => Hs.isFn_sl_smul isFn_id _⟩

instance : ContinuousConstSMul Γ G := ⟨fun _ => continuous_const.mul continuous_id⟩

instance : SMulInvariantMeasure Γ G volume := ⟨fun γ _ _ => measure_preimage_mul _ (Γ.toG γ) _⟩

instance : Transversal Γ G := ⟨1, by simpa [MulAction.orbit, Γ.smul_G, DenseRange] using Γ.denseRange_toG⟩

@[ext] structure Aff where
  lin : Γ
  shift : D

abbrev AffineTransversal := G × Addr

abbrev AffineLeaf := Hs × (Fin 3 → Cl)

namespace Aff

instance instMul : Mul Aff := ⟨fun a b => ⟨a.lin * b.lin, a.shift * b.lin.1 + b.shift⟩⟩
instance instOne : One Aff := ⟨1, 0⟩
instance instInv : Inv Aff := ⟨fun a => ⟨a.lin⁻¹, -a.shift * (a.lin.1 : D)⁻¹⟩⟩

variable (a b : Aff)

@[simp] theorem mul_lin : (a * b).lin = a.lin * b.lin := rfl
@[simp] theorem mul_shift : (a * b).shift = a.shift * b.lin.1 + b.shift := rfl
@[simp] theorem one_lin : lin 1 = 1 := rfl
@[simp] theorem one_shift : shift 1 = 0 := rfl
@[simp] theorem inv_lin : a⁻¹.lin = a.lin⁻¹ := rfl
@[simp] theorem inv_shift : a⁻¹.shift = -a.shift * (a.lin.1 : D)⁻¹ := rfl

instance instGroup : Group Aff := .ofLeftAxioms (fun a b c => Aff.ext (mul_assoc ..) (by simp [add_mul, mul_assoc, add_assoc]))
  (fun a => Aff.ext (one_mul _) (by simp)) fun a => Aff.ext (inv_mul_cancel _) (by simp)

instance : Countable Aff := (show Function.Injective fun a : Aff => (a.lin, a.shift) from fun _ _ h =>
  Aff.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).countable

@[simps] def ofLin : Γ →* Aff := ⟨⟨(⟨·, 0⟩), rfl⟩, fun _ _ => Aff.ext rfl (by simp)⟩

@[simps] def ofShift (d : D) : Aff := ⟨1, d⟩

@[simp] theorem ofShift_zero : ofShift 0 = 1 := rfl

theorem ofShift_add (d e : D) : ofShift (d + e) = ofShift d * ofShift e := Aff.ext (by simp) (by simp)

theorem ofLin_mul_ofShift : ofLin a.lin * ofShift a.shift = a := Aff.ext (by simp) (by simp)

instance : SMul Aff AffineTransversal := ⟨fun a x => (a.lin • x.1, addr a.shift * x.1.1 + x.2)⟩

theorem smul_affineTransversal (x : AffineTransversal) : a • x = (a.lin • x.1, addr a.shift * x.1.1 + x.2) := rfl

instance : MulAction Aff AffineTransversal where
  one_smul x := by simp [smul_affineTransversal]
  mul_smul a b x := by simp [smul_affineTransversal, Γ.smul_G, add_mul, mul_assoc, add_assoc]

instance : SMul Aff AffineLeaf := ⟨fun a y => (a.lin • y.1, (Hs.factor (unitMat a.lin.1) y.1)⁻¹ • (site y.1.vec (matL a.shift) + y.2))⟩

theorem smul_affineLeaf (y : AffineLeaf) : a • y = (a.lin • y.1, (Hs.factor (unitMat a.lin.1) y.1)⁻¹ • (site y.1.vec (matL a.shift) + y.2)) := rfl

theorem site_vec (z : Hs) (m j) : site z.vec m j = z.form (m j) := rfl

theorem site_smul (γ : GL (Fin 3) ℚ_[ℓ]) (z : Hs) (m) : site (γ • z).vec m = (Hs.factor γ z)⁻¹ • site z.vec (m * γ.1) :=
  funext fun _ => Hs.form_smul ..

instance : MulAction Aff AffineLeaf where
  one_smul y := by simp [smul_affineLeaf]
  mul_smul a b y := by
    simp only [smul_affineLeaf, mul_lin, mul_smul, Prod.mk.injEq, true_and]
    simp [Γ.smul_eq_unitMat, site_smul, Hs.factor_mul, smul_smul, mul_comm, add_assoc]

instance : LeafAction AffineLeaf Aff := ⟨fun a => .prodMk (Hs.isFn_sl_smul isFn_fst _) <| isFn_pi fun j =>
  (Hs.isFn_factor_inv isFn_fst _).mul ((Hs.isFn_form isFn_fst (matL a.shift j)).add ((isFn_apply j).comp isFn_snd))⟩

instance : ContinuousConstSMul Aff AffineTransversal := ⟨fun a => by simp only [smul_affineTransversal, Γ.smul_G]; fun_prop⟩

theorem measurePreserving : MeasurePreserving fun x : AffineTransversal => a • x :=
  (measurePreserving_mul_left volume (Γ.toG a.lin)).skew_product (g := fun (g : G) u => addr a.shift * g.1 + u)
    (Continuous.measurable (by unfold Function.uncurry; fun_prop)) (.of_forall fun _ => map_add_left_eq_self ..)

instance : SMulInvariantMeasure Aff AffineTransversal volume := ⟨fun a _ m => a.measurePreserving.measure_preimage m.nullMeasurableSet⟩

theorem dense_orbit (x : AffineTransversal) : Dense (MulAction.orbit Aff x) := by
  refine dense_iff_inter_open.2 fun U o ⟨y, m⟩ => ?_
  obtain ⟨V, W, v, w, p, q, l⟩ := isOpen_prod_iff.1 o y.1 y.2 m
  obtain ⟨γ, h⟩ := Γ.denseRange_toG.exists_mem_open (v.preimage (continuous_mul_const x.1)) ⟨y.1 * x.1⁻¹, by simpa⟩
  obtain ⟨d, k⟩ := denseRange_addr.exists_mem_open (w.preimage (f := (· * (x.1.1 : Addr) + x.2)) (by fun_prop))
    ⟨(y.2 - x.2) * (x.1.1⁻¹ : Addrˣ), by simpa⟩
  exact ⟨(⟨γ, d⟩ : Aff) • x, l ⟨h, k⟩, _, rfl⟩

instance : Transversal Aff AffineTransversal := ⟨(1, 0), dense_orbit _⟩

end Aff
end SteinbergRankThree
