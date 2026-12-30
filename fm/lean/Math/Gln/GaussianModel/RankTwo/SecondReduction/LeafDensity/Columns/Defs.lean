import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.Lengths
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SlopesAndCrossings

noncomputable section
namespace RankTwoForms.Integers.Dense.Columns
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter MeasureTheory Finset
open ValuedField hiding move
open scoped MatrixGroups Topology Classical

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} (Λ : Levels W) (A A' : F.Pt → F.K.Sub Unit)

@[simps] def whole (k : F.I → FldInt) : Slope F := ⟨fun i => intEmb (k i), .of_forall fun i => ⟨(F.p i).residue (k i), k i, 1, by simp⟩⟩

def entry (k : Slope F) (i : F.I) : FldInt := Function.invFun intEmb (k.val i)

theorem ofNat_eq (k : F.I → ℕ) : .ofNat k = whole (F := F) (k ·) := by ext; simp

@[simp] theorem entry_whole (k : F.I → FldInt) (i) : entry (whole k) i = k i := Function.leftInverse_invFun (fun _ _ => intEmb_inj.1) _

@[simp] theorem entry_ofNat (k : F.I → ℕ) (i) : entry (.ofNat k) i = k i := by rw [ofNat_eq, entry_whole]

@[simp] theorem res_whole (k : F.I → FldInt) (i) : (whole k).res i = (F.p i).residue (k i) := HasResidue.eq ⟨k i, 1, by simp⟩

def short (p : RayPrime) (j : ZMod p) : FldInt := (RayPrime.exists_short.choose_spec.2 p j).choose

@[simp] theorem residue_short (p : RayPrime) (j) : p.residue (short p j) = j := (RayPrime.exists_short.choose_spec.2 p j).choose_spec.1

def onColumn (B : G) (k : Slope F) : F.K.Sub Unit := A fun i => (B * slide (entry k i : Adele), 0)

def onRow (B : G) (k : Slope F) : F.K.Sub Unit := A fun i => (B * slide (entry k i : Adele) * fricke, 0)

variable (F) in
def firsts (K : ℕ) : Finset (Slope F) := sampled fun (j : Fin K) _ => j

def lifted {r} (y : Fin r → ∀ i, ZMod (F.p i)) : Finset (Slope F) := univ.image fun j => whole fun i => short (F.p i) (y j i)

def points (K : ℕ) {r} (y : Fin r → F.I → ℕ) : Finset (Slope F) := (lifted fun j i => y j i) ∪ firsts F K

structure Mirrors : Prop where
  same (M n : ℕ+) (v : ℚ) (K r B) : (v : ℝ) ∈ Set.Icc 0 1 → ∀ Θ > 0,
    (F.slope.pow r fun y => total Λ (high F M) n Θ v (onColumn A B) (points K y)) = F.slope.pow r fun y => total Λ (low F M) n Θ v (onRow A' B) (points K y)
  forget (M n K δ) : ∀ Θ > 0, letI u (g) := total Λ (low F M) n Θ 1 (onRow A' g) (firsts F K)
    Tendsto (fun R => ∫ g, u (g * ofInt δ) ∂boxLaw 0 R 1 - ∫ g, u g ∂boxLaw 0 R 1) atTop (𝓝 0)

variable {Λ A} {l : F.I → ℝ} {n r K : ℕ} {Θ v ε : ℝ} {C C' : Slope F → F.K.Sub Unit} {S T : Finset (Slope F)} {β γ : Type} [Fintype β] [Fintype γ]

theorem image_union_image (f : β → Slope F) (g : γ → Slope F) : univ.image f ∪ univ.image g = univ.image (Sum.elim f g) := by ext; simp

theorem card_firsts : #(firsts F K) ≤ K := card_image_le.trans (by simp)

theorem card_points (y : Fin r → F.I → ℕ) : #(points K y) ≤ r + K := (card_union_le ..).trans (add_le_add (card_image_le.trans (by simp)) card_firsts)

theorem total_image (k : β → Slope F) :
    total Λ l n Θ v C (univ.image k) = Grid.lenAt univ Θ (lat (Grid.polys F Λ l v)) fun j => Grid.zeros F Λ l (fun i => (k j).val i) n ⊔ C (k j) := by
  rw [total, van, inf_image]; rfl

theorem total_mem (p : 0 < Θ) : total Λ l n Θ v C S ∈ Set.Icc 0 Θ := ⟨len_nonneg .., Grid.lenAt_le inf_le_right p.le⟩

@[fun_prop] theorem bdd_total {Ω : Type*} (p : 0 < Θ) (C : Ω → Slope F → _) (S : Ω → _) : Bdd fun ω => total Λ l n Θ v (C ω) (S ω) := .of_mem fun _ => total_mem p

theorem total_union : total Λ l n Θ v C (S ∪ T) - total Λ l n Θ v C S = len (lat (Grid.polys F Λ l v) ⊓ van Λ l n Θ C S) (van Λ l n Θ C T) := by
  simp only [total, van, inf_union]
  rw [len_inf_eq _ _ _ (by rw [← inf_union]; exact Grid.within_inf inf_le_right), add_sub_cancel_left]

theorem abs_total_sub (p : 0 < Θ) (h : ∀ k, dist (C k) (C' k) ≤ ε) : |total Λ l n Θ v C S - total Λ l n Θ v C' S| ≤ Θ * (#S * ε) :=
  have k {C C'} (h : ∀ k, dist (C k) (C' k) ≤ ε) : total Λ l n Θ v C' S - total Λ l n Θ v C S ≤ Θ * (#S * ε) :=
    sub_le_iff_le_add'.2 (lenAt_le_add p _ fun k => (dist_sup_sup ..).trans (by simpa using h k))
  abs_sub_le_iff.2 ⟨k (by simpa [dist_comm] using h), k h⟩

theorem continuous_total (h : IsKernel A) (p : 0 < Θ) : Continuous fun g => total Λ l n Θ v (onRow A g) S := Metric.continuous_iff'.2 fun g ε e => by
  obtain ⟨η, o, l⟩ := exists_pos_mul_lt e (Θ * #S)
  obtain ⟨δ, d, h⟩ := h.near η o
  filter_upwards [((show Continuous fun b => move (b * g⁻¹) from continuous_move.comp' (continuous_mul_const _)).tendsto' g 0 (by simp)).eventually_le_const d] with b m
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_total_sub (C := onRow A b) (C' := onRow A g) (ε := η) p fun k => ?_) (by rwa [← mul_assoc])
  replace h := h (fun _ => b * g⁻¹) (fun i => (g * slide (entry k i : Adele) * fricke, 0)) (.of_forall fun _ => m)
  simp only [onRow, mul_assoc, inv_mul_cancel_left] at h ⊢; exact h

end RankTwoForms.Integers.Dense.Columns
