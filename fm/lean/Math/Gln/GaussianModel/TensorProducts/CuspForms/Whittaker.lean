import Gln.GaussianModel.TensorProducts.CuspForms.Defs
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.Iwasawa
import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.WhittakerRepresentation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸 MeasureTheory Matrix Filter Topology
open RamanujanBound.Change (upper simple whittaker adeleClassCharacter Above uinv umul)
open scoped BoundedContinuousFunction

variable {n N : ℕ} {K : Type} [CommRing K] {F : GL (Fin n) 𝔸 → ℂ}

theorem upper_mem (y : Above n → K) : upper y ∈ unipotents n K := ⟨RamanujanBound.Change.triangular_upper y, RamanujanBound.Change.upper_self y⟩
theorem exists_upper {u} (m : u ∈ unipotents n K) : ∃ y, upper y = u := ⟨_, RamanujanBound.Change.upper_entries (fun _ _ l => m.1 l) m.2⟩

theorem superTrace_upper (y : Above n → K) : superTrace (upper y).1 = simple y := by
  rw [superTrace, simple, Finset.sum_filter, ← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun p h => ite_eq_right fun e => h ⟨⟨p, by omega⟩, rfl⟩) fun p => ?_).symm
  exact if_congr eq_comm (congrFun (RamanujanBound.Change.entries_upper y) p).symm rfl

theorem map_mem {L : Type} [CommRing L] (f : K →+* L) {u} (m : u ∈ unipotents n K) : GeneralLinearGroup.map f u ∈ unipotents n L :=
  ⟨m.1.map f, fun i => (congrArg f (m.2 i)).trans f.map_one⟩

theorem psi_rational (γ : GL (Fin n) ℚ) : psi (superTrace (ratGL γ).1) = 1 := by
  convert psi_algebraMap (superTrace γ.1)
  simp only [superTrace, map_sum, apply_ite, map_zero]; rfl

theorem toGL_upper (y : Above n → 𝔸) : toGL (upper y) = upper fun p => toAdele (y p) :=
  have m := map_mem toAdele.toRingHom (upper_mem y)
  (RamanujanBound.Change.upper_entries (fun _ _ l => m.1 l) m.2).symm.trans (congrArg upper (funext fun p => congrArg toAdele (congrFun (RamanujanBound.Change.entries_upper y) p)))

abbrev last (h : GL (Fin (n + 1)) K) : Fin (n + 1) → K := h⁻¹.1 (.last n)

theorem last_mul (h : GL (Fin (n + 1)) K) {u} (m : u ∈ unipotents (n + 1) K) : last (h * u) = last h := funext fun j => by
  rw [last, _root_.mul_inv_rev, Units.val_mul, mul_apply, Fintype.sum_eq_single (.last n), (inv_mem m).2, one_mul]
  exact fun i ne => mul_eq_zero_of_left ((inv_mem m).1 (i.le_last.lt_of_ne ne)) _

def whittakerFunction₂ (F : GL (Fin n) 𝔸 → ℂ) (h : GL (Fin n) 𝔸) : ℂ := whittaker (-1) (old F) (toGL h⁻¹)

theorem whittakerFunction_eq (h) : whittakerFunction₂ F h = ∫ y, F (h * (toGL.symm (upper y))⁻¹) * adeleClassCharacter (-1 : ℚ) (-simple y) ∂Automorphic.Tate.cell ℚ (Above n) := by
  simp [whittakerFunction₂, whittaker, old]

def Twists (W : GL (Fin n) 𝔸 → ℂ) : Prop := ∀ h ⦃u⦄, u ∈ unipotents n 𝔸 → W (h * u) = psi (superTrace u.1) * W h

theorem Twists.rational (t : Twists F) (h) {γ} (m : γ ∈ unipotents n ℚ) : F (h * ratGL γ) = F h := by
  simpa [psi_rational] using t h (u := ratGL γ) (map_mem _ m)

theorem Twists.norm (t : Twists F) (h) {u} (m : u ∈ unipotents n 𝔸) : ‖F (h * u)‖ = ‖F h‖ := by simp [t h m]

theorem twists_whittaker_of_isCusp (c : Grand.Cusp.IsCusp (old F)) : Twists (whittakerFunction₂ F) := fun h u m => by
  obtain ⟨y, rfl⟩ := exists_upper m
  rw [whittakerFunction₂, _root_.mul_inv_rev, map_mul, map_inv, toGL_upper, ← RamanujanBound.Change.upper_unipotentInv, RamanujanBound.Change.whittaker_upper c.left, RamanujanBound.Change.simple_unipotentInv,
    superTrace_upper, ← psi_toAdele, RamanujanBound.Change.adeleClassCharacter_apply, map_neg, map_one, neg_mul_neg, one_mul, simple, simple, map_sum toAdele]; rfl

theorem hasLevel_whittaker (l : HasLevel N F) : HasLevel N (whittakerFunction₂ F) := fun k m h => by simp only [whittakerFunction_eq, mul_assoc, l k m]

variable (n) in
theorem exists_continuousLinearMap_whittaker : ∃ L : (GL (Fin n) 𝔸 →ᵇ ℂ) →L[ℝ] GL (Fin n) 𝔸 →ᵇ ℂ, ∀ F, L F = whittakerFunction₂ F := by
  have c (F : GL (Fin n) 𝔸 →ᵇ ℂ) : Continuous (old F) := F.continuous.comp toGL.symm.continuous.inv
  have le (F : GL (Fin n) 𝔸 →ᵇ ℂ) (h) : ‖whittakerFunction₂ F h‖ ≤ ‖F‖ := by
    rw [whittakerFunction_eq]
    refine (norm_integral_le_of_norm_le_const (C := ‖F‖) (.of_forall fun y => ?_)).trans (by simp)
    simp [RamanujanBound.Change.adeleClassCharacter_apply, F.norm_coe_le_norm]
  have i (F g) : Integrable _ (Automorphic.Tate.cell ℚ (Above n)) := .of_bound (RamanujanBound.Change.Series.continuous_integrand (a := -1) (c F) g).aestronglyMeasurable ‖F‖
    (.of_forall fun y => by simp [RamanujanBound.Change.adeleClassCharacter_apply, old, F.norm_coe_le_norm])
  let L : (GL (Fin n) 𝔸 →ᵇ ℂ) →+ GL (Fin n) 𝔸 →ᵇ ℂ := .mk' (fun F => .ofNormedAddCommGroup (whittakerFunction₂ F)
    ((RamanujanBound.Change.continuous_whittaker (c F)).comp (toGL.continuous.comp continuous_inv)) _ (le F))
    fun F G => BoundedContinuousFunction.ext fun h => (integral_congr_ae (.of_forall fun _ => add_mul ..)).trans (integral_add (i F _) (i G _))
  exact ⟨L.toRealLinearMap (AddMonoidHomClass.continuous_of_bound L 1 fun F => by
    simpa using! (BoundedContinuousFunction.norm_le (f := L F) (norm_nonneg F)).2 (le F)), fun _ => rfl⟩

theorem IsSmooth.isSmooth_whittakerFunction : IsSmooth F → IsSmooth (whittakerFunction₂ F) := fun ⟨θ, d, e⟩ => by
  obtain ⟨L, l⟩ := exists_continuousLinearMap_whittaker n
  refine ⟨_, L.contDiff.comp_contDiffAt 0 d, e.mono fun x e h => ?_⟩
  simp only [Function.comp, l, whittakerFunction_eq, e, germ]
  split_ifs <;> simp [mul_assoc]

def InCube (c : GL (Fin n) 𝔸) : Prop := ∀ i j, |(c.1 i j).1| ≤ 1 ∧ (c.1 i j).2 ∈ Zhat

open Grand.Cusp.Bessel in
theorem iwasawa (h : GL (Fin n) 𝔸) : ∃ c a u, InCube c ∧ InCube c⁻¹ ∧ u ∈ unipotents n 𝔸 ∧ h * u = c * (diagGL a)⁻¹ := by
  obtain ⟨c, m, t⟩ := exists_triangular (toGL h⁻¹)
  obtain ⟨c, rfl⟩ : ∃ x, toGL x = c := toGL.surjective c
  have cube {c : GL (Fin n) 𝔸} (m : ∀ i j, (toGL c).1 i j ∈ GaussianFoundations.Ideles.cube ℚ 1) : InCube c := fun i j =>
    ⟨(norm_arch_toAdele _).ge.trans (m i j).1, toAdele_mem_integral.1 (m i j).2⟩
  rw [← map_mul] at t
  obtain ⟨a, y, e⟩ := exists_diagGL (b := h⁻¹ * c) fun _ _ l => toAdele.map_eq_zero_iff.1 (t l)
  obtain ⟨z, e'⟩ := diagGL_mul_upper a y
  exact ⟨c, a, _, cube fun i j => (m i j).1, cube fun i j => (m i j).2, upper_mem z, by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← e', e, mul_inv_cancel_left]⟩

variable (n) in
theorem exists_cocompact : ∃ C, IsCompact C ∧ ∀ u ∈ unipotents n 𝔸, ∃ γ ∈ unipotents n ℚ, u⁻¹ * ratGL γ ∈ C := by
  obtain ⟨C, c, sub⟩ := RamanujanBound.Change.Series.exists_tile_subset n ℚ
  refine ⟨_, c.image (toGL.symm.continuous.comp RamanujanBound.Change.continuous_upper), fun u m => ?_⟩
  obtain ⟨y, e⟩ := exists_upper (inv_mem m)
  obtain ⟨γ, mem, -⟩ := RamanujanBound.Change.existsUnique_cell_right fun p => toAdele (y p)
  refine ⟨_, upper_mem γ, _, sub mem, toGL.symm_apply_eq.2 ?_⟩
  rw [RamanujanBound.Change.upper_unipotentMul, ← RamanujanBound.Change.global_upper, ← toGL_upper, e, map_mul, toGL_rationalGL]

end GaussianTensorProducts.Cusp
