import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.MonotoneCoupling
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TateCurve
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.BuildingVertices
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set MeasureTheory Vertex
open scoped NNReal

variable [Datum]

instance : MulAction Γ Vertex := .compHom _ (unitMat.comp Γ.subtype)

theorem smul_vertex (γ : Γ) (v : Vertex) : γ • v = unitMat γ • v := rfl

theorem smul_point (γ : Γ) (z : Hs) : γ • z = unitMat γ • z := congrArg (· • z) (Units.ext rfl : (Γ.toSL γ).toGL = unitMat γ)

@[simp] theorem type_smul_vertex (γ : Γ) (v : Vertex) : type (γ • v) = type v := by
  rw [smul_vertex, type_smul, show (unitMat γ).1.det = 1 from (Γ.toSL γ).2]; simp

instance : Nonempty Vertex := ⟨origin⟩

theorem _root_.SteinbergRankThree.Half.Vertex.HasOrders.isUnitFn {θ m} (h : HasOrders θ m) : IsUnitFn θ :=
  ⟨h.isFn, h.isInv, fun z => nnnorm_pos.1 (h.nnnorm z ▸ NNReal.rpow_pos ell_pos)⟩

@[simps] def building : Mesh Hs Γ Vertex where
  depth := 1
  depth_pos := one_pos
  hat := hat
  nonneg := hat_nonneg
  hat_smul γ v z := by rw [smul_vertex, smul_point, hat_smul]
  finite R := (finite_hat R).subset fun _ => .imp fun _ => .imp_right ne_of_gt
  bounded v := by
    obtain ⟨R, m⟩ := exists_region v.pt
    refine ⟨R + 1, fun z p => mem_region_iff_height.2 ?_⟩
    have l : spread v.pt z ≤ ℓ := (logb_le_iff (spread_pos ..) ell_pos).1 (le_of_lt (by simpa [hat, Real.logb_self_eq_one one_lt_ell_real] using p))
    grw [height_le_spread v.pt, l, mem_region_iff_height.1 m, pow_succ']
  sum z := by simpa [affine] using affine_const 1 z
  exists_pos v := ⟨v.pt, by simp [hat_pt]⟩
  trop v := .sup .zero <| .sub .one <| .of_greatest (f := fun (θ : Hs → Cl) z => lg (θ z)) fun R => by
    obtain ⟨s, h, e⟩ := exists_spread_eq v R
    choose _ h using h
    refine ⟨s, s.finite_toSet, fun θ m => .lg (h θ m).isUnitFn, fun z r => ⟨fun θ m => ?_, ((Finset.le_sup_iff (spread_pos ..)).1 (e r).ge).imp fun θ k => ⟨k.1, ?_⟩⟩⟩
    · exact (logb_le_iff (nnnorm_pos.2 ((h θ m).isUnitFn.3 z)) (spread_pos ..)).2 (Finset.sup_le_iff.1 (e r).le θ m)
    · exact (logb_le_iff (spread_pos ..) ((spread_pos ..).trans_le k.2)).2 k.2

@[simp] theorem interp_building (a z) : building.interp a z = affine a z := building.interp_eq_finsum a z

theorem mem_units_building {m} (h : m ∈ divisors) : m ∈ building.units :=
  (neg_mem h).imp fun θ h => ⟨h.isUnitFn, funext fun z => ell_rpow_strictMono.injective (by
    simp [rpow_logNorm (h.isUnitFn.3 z), h.nnnorm, affine, finsum_neg_distrib])⟩

theorem isCochain_cochain {f : GL (Fin 3) ℚ_[ℓ] → ℝ} (h : IsHarmonic f) : building.IsCochain (cochain f) := by
  have swap u a b : cochain f u b a = -cochain f u a b := by rw [cochain_rotate h, cochain_swap h]
  have zero u v : cochain f u u v = 0 ∧ cochain f u v u = 0 ∧ cochain f v u u = 0 := by simp [cochain_of_not, IsChamber]
  refine ⟨swap, fun {z u v a b} p q r s => ?_, fun u v => ?_⟩
  · have i := (isSimplex_iff_hat.2 ⟨z, fun _ h => h⟩ : IsSimplex {v | 0 < hat v z}).injOn_type
    have : ∀ u v a b : ZMod 3, u = v ∨ u = a ∨ u = b ∨ v = a ∨ v = b ∨ a = b := by decide
    specialize this u.type v.type a.type b.type
    rw [i.eq_iff p q, i.eq_iff p r, i.eq_iff p s, i.eq_iff q r, i.eq_iff q s, i.eq_iff r s] at this
    have := cochain_swap h
    grind
  by_cases e : IsSimplex {u, v} ∧ u ≠ v
  · obtain ⟨d, m, e⟩ := exists_span_divisors e.1 e.2 (cochain f u v) (zero ..).2.1 (zero ..).2.2 (by
      rw [finsum_mem_def, (indicator_eq_self (s := {w | IsChamber u v w}) (f := cochain f u v)).2 fun _ => not_imp_comm.1 (cochain_of_not f), finsum_cochain h])
    exact ⟨d, Submodule.span_mono (image_mono fun _ => mem_units_building) m, fun z p w q => .symm <| e w (isSimplex_iff_hat.2 ⟨z, by simpa using ⟨p.1, p.2, q⟩⟩)⟩
  · exact ⟨0, zero_mem _, fun z p w _ => cochain_of_not f fun c => e ⟨isSimplex_iff_hat.2 ⟨z, by simpa using p⟩, c.2.1⟩⟩

theorem isTyped_building (k : ZMod 3) : building.IsTyped fun v => (k + type v).val :=
  ⟨rfl, by simp, fun {_ _ z} p q e => (isSimplex_iff_hat.2 ⟨z, fun _ h => h⟩ : IsSimplex {v | 0 < hat v z}).injOn_type p q
    (add_left_cancel (ZMod.val_injective _ e)), fun v => ⟨v.pt, by simp [hat_pt, apply_ite]⟩⟩

def Vertex.picking (k : ZMod 3) : Picking Hs Γ Vertex := (isTyped_building k).picking

theorem Vertex.pick_smul (γ : GL (Fin 3) ℚ_[ℓ]) (k z) {t} (m : t ∈ Ico 0 1) : (picking k).pick (γ • z) t = γ • (picking (k + γ.1.det.valuation)).pick z t := by
  have := ((picking (k + γ.1.det.valuation)).mem _ z t).2 ⟨m, rfl⟩
  generalize (picking (k + γ.1.det.valuation)).pick z t = v at this ⊢
  exact (((picking k).mem ..).1 (by simpa [picking, Mesh.IsTyped.picking, Mesh.below, affine_smul, type_smul, add_assoc] using this)).2

namespace Torus

theorem val_mem_unitLogs : val ∈ unitLogs Clˣ := neg_mem (IsUnitFn.mem ⟨isFn_val, isFn_inv, Units.ne_zero⟩)

instance : MulAction Period ℤ where
  smul k n := k.int + n
  one_smul := zero_add
  mul_smul _ _ := add_assoc _ _

@[simp] theorem smul_int (k : Period) (n : ℤ) : k • n = k.int + n := rfl

variable [TatePeriod]

@[simps pick] def picking : Picking Clˣ Period ℤ where
  pick y t := ⌊val y + t⌋
  lo n y := (n - val y) ⊔ 0
  hi n y := (n - val y + 1) ⊓ 1
  mem n y t := by simp [Int.floor_eq_iff]; grind
  lo_smul := by simp
  hi_smul := by simp
  trop_lo n := .sup (.sub (.intCast n) (.of_mem val_mem_unitLogs)) .zero
  trop_hi n := .inf (.add (.sub (.intCast n) (.of_mem val_mem_unitLogs)) .one) .one
  finite R := (finite_Icc (-R : ℤ) R).subset <| image2_subset_iff.2 fun y r t m => by
    rw [mem_region, abs_le] at r; exact ⟨Int.le_floor.2 (by push_cast; linarith [m.1]), Int.floor_le_iff.2 (by push_cast; linarith [m.2])⟩
  bounded n := ⟨n.natAbs + 1, fun y t m e => by rw [Int.floor_eq_iff] at e; simp [mem_region]; grind⟩
  exists_pick n := ⟨tatePeriodUnit ^ n, by simp⟩

theorem interp_id (y) : picking.mesh.interp (↑) y = val y := by
  have a := Int.floor_le (val y); have b := Int.lt_floor_add_one (val y)
  generalize ⌊val y⌋ = n at a b
  rw [Mesh.interp_eq (s := {n, n + 1}), Finset.sum_pair (by simp)]
  · rw [show picking.mesh.hat n y = n + 1 - val y by simp only [Picking.mesh_hat, picking]; grind,
      show picking.mesh.hat (n + 1) y = val y - n by simp only [Picking.mesh_hat, picking]; push_cast; grind]
    push_cast; ring
  · intro k _ p
    obtain ⟨t, m, rfl⟩ := picking.pos_iff.1 p
    simp [Int.floor_eq_iff]; grind

end Torus

end SteinbergRankThree.Bundles
