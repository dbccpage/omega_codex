import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Basic
import Gln.GaussianModel.Foundations.Theta.Marks.Bits

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
open GaussianFoundations.Theta.Marks (HasCharges)
variable {L : Lin} [World L] {d : ℕ+} {ι κ : Type} [Finite ι] [Finite κ]

def DegreeRescaled (L : Lin) (_ : ℕ+) : Lin := L

namespace DegreeRescaled

private theorem pos : (0 : ℝ) < d := mod_cast d.2

instance : Tensor (DegreeRescaled L d) := inferInstanceAs (Tensor L)

instance : Degrees (DegreeRescaled L d) where
  divisors := { Degrees.divisors L with degree := (d : ℝ) • ddeg, degree_nonneg _ h := mul_nonneg pos.le (divisor_degree_nonneg h) }
  Bdl := Bdl (L := L)
  ht X := d * ht (L := L) X
  vol D X := d * vol (L := L) D X
  dense := Degrees.dense (L := L)
  closed c := by simp only [← le_div_iff₀' pos]; exact Degrees.closed (L := L) _
  ht_nonneg h := mul_nonneg pos.le (Degrees.ht_nonneg (L := L) h)
  ht_top := mul_eq_zero_of_right _ (Degrees.ht_top (L := L))
  ht_prod h h' := (congrArg _ (Degrees.ht_prod (L := L) h h')).trans (mul_add ..)
  continuous_vol D := continuous_const.mul (Degrees.continuous_vol (L := L) D)
  vol_zero X := mul_eq_zero_of_right _ (Degrees.vol_zero (L := L) X)
  vol_bot D := mul_eq_zero_of_right _ (Degrees.vol_bot (L := L) D)
  vol_add D E X := (congrArg _ (Degrees.vol_add (L := L) D E X)).trans ((mul_add ..).trans (congrArg _ (mul_left_comm ..)))
  vol_prod D E X Y := (congrArg _ (Degrees.vol_prod (L := L) D E X Y)).trans (mul_add ..)
  vol_diagonal D E := congrArg ((d : ℝ) * ·) (Degrees.vol_diagonal (L := L) D E)
  exact i h := by simp only [← mul_sub, ← mul_add]; exact mul_le_mul_of_nonneg_left (Degrees.exact (L := L) i h) pos.le

variable (d) in
def of : SitedFieldEmbedding L (DegreeRescaled L d) := ⟨.id L, fun _ _ => rfl⟩

def val : SitedFieldEmbedding (DegreeRescaled L d) L := ⟨.id L, fun _ _ => rfl⟩

def div : (DegreeRescaled L d).Div ≃ₗ[ℝ] L.Div := .refl ℝ L.Div

variable (X Y : (DegreeRescaled L d).Sub ι) (D : ι → (DegreeRescaled L d).Div) (V : (DegreeRescaled L d).Div)

@[simp] theorem val_of (X : L.Sub ι) : val (of d X) = X := rfl
@[simp] theorem of_val : of d (val X) = X := rfl
theorem finiteHeight_iff_val : Bdl X ↔ Bdl (val X) := .rfl
theorem ht_eq : ht X = d * ht (val X) := rfl
theorem degree_eq₂ : ddeg V = d * ddeg (div V) := rfl
theorem vol_eq : vol D X = d * vol (div <| D ·) (val X) := rfl
theorem deg_eq : deg D X = d * deg (div <| D ·) (val X) := (mul_sub ..).symm
theorem neutral_iff : Neutral X ↔ Neutral (val X) := and_congr_right' (mul_eq_zero_iff_left pos.ne')
theorem lenAt_eq (f : Mat ι κ) : lenAt V f X = d * lenAt (div V) f (val X) := (mul_neg ..).symm

theorem distAt_eq : distAt V X Y = distAt (div V) (val X) (val Y) := by
  rw [distAt, lenAt_eq, degree_eq₂, mul_left_comm, mul_div_mul_left _ _ pos.ne']; rfl

theorem slopesLe_iff {a : ℝ} : SlopesLe D X Y a ↔ SlopesLe (div <| D ·) (val X) (val Y) (a / d) :=
  forall₄_congr fun Z _ _ _ => by rw [deg_eq, deg_eq, ← mul_sub, ← le_div_iff₀' pos, mul_div_right_comm]; rfl

instance : World (DegreeRescaled L d) where
  toTensor := inferInstance
  complete := Complete.complete (L := L)
  toDegrees := inferInstance
  bdl_perm := Invariant.bdl_perm (L := L)
  ht_perm g _ h := congrArg ((d : ℝ) * ·) (Invariant.ht_perm g ((finiteHeight_iff_val _).1 h))
  vol_perm g D X := congrArg ((d : ℝ) * ·) (Invariant.vol_perm g (div <| D ·) (val X))
  exists_packing ι _ _ := (World.exists_packing (L := L) ι).imp fun _ h => ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, h.2.1, mul_eq_zero_of_right _ h.2.2⟩
  deg_tens D E _ X Y x y b b' := by
    simp only [deg_eq, mul_left_comm _ (d : ℝ), ← mul_add]; exact congrArg _ (World.deg_tens (L := L) D E x y b b')
  slopes_tens D E _ _ _ _ _ x' x y' y a' a b' b l l' := by
    have h := World.slopes_tens (L := L) D E x' x y' y a' a b' b l l'
    simp only [deg_eq, slopesLe_iff, ← mul_add, ← mul_sub, add_div]
    exact ⟨congrArg _ h.1, fun _ _ => h.2 _ _⟩

theorem hasSwaps (h : (Neutral : Class L).HasSwaps) : (Neutral : Class (DegreeRescaled L d)).HasSwaps := fun g R c f _ _ X ε p =>
  let ⟨θ, G, Y, n, h⟩ := h g R c f X ε p
  ⟨θ, G, Y, (neutral_iff _).2 n, h⟩

theorem hasCharges {C : ℝ} (h : HasCharges L C) : HasCharges (DegreeRescaled L d) C := fun β _ s i => (h β s i).map fun B =>
  { B with height_gate γ _ h := congrArg ((d : ℝ) * ·) (B.height_gate γ h), ht_q ξ t := mul_eq_zero_of_right _ (B.ht_q ξ t) }

end DegreeRescaled

variable {τ : Scale} {K : Type} [Field K] [NumberField K] (𝓦 : Wide τ K L) (d)

def Wide.rescaleDegree : Wide τ K (DegreeRescaled L d) where
  toMatrices := 𝓦.toMatrices
  div := 𝓦.div
  div_nonneg := 𝓦.div_nonneg
  unit := d * 𝓦.unit
  unit_pos := mul_pos (mod_cast d.2) 𝓦.unit_pos
  divisorDegree_div v := congrArg ((d : ℝ) * ·) (𝓦.divisorDegree_div v)
  div_inf := 𝓦.div_inf
  bdl_graph := 𝓦.bdl_graph
  deg_graph R _ _ a s := (DegreeRescaled.deg_eq _ _).trans (mul_eq_zero_of_right _ (𝓦.deg_graph R a s))

@[simp] theorem Wide.rescaleDegree_unit : (𝓦.rescaleDegree d).unit = d * 𝓦.unit := rfl
@[simp] theorem Wide.div_rescaleDegree (v) : DegreeRescaled.div ((𝓦.rescaleDegree d).div v) = 𝓦.div v := rfl
theorem Wide.graph_rescaleDegree (k) : DegreeRescaled.val ((𝓦.rescaleDegree d).act k).graph = (𝓦.act k).graph := rfl

end Maass
