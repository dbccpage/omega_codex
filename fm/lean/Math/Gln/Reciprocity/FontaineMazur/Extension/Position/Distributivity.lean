import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Product.Subspaces

open Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ}

theorem Bundle.Lat.val_le_of_layers {Y Z : E.Lat}
    (h : ∀ c ε : Λ, 0 ≤ ε → Y ⊓ ((ε + c) +ᵥ E.o) ≤ (ε +ᵥ Z) ⊔ (c +ᵥ E.o)) : val Y ≤ val Z := by
  obtain ⟨δ, hY, hZ⟩ := (Y.eventually_boundedBy.and Z.eventually_boundedBy).exists
  have key (ε : Λ) (hε : 0 ≤ ε) (k : ℕ) :
      val (Y ⊓ ((k • ε - δ) +ᵥ E.o)) ≤ val ((ε +ᵥ Z) ⊓ ((k • ε - δ) +ᵥ E.o)) := by
    induction k with
    | zero =>
      rw [zero_smul, zero_sub, inf_of_le_right hY.ge, inf_of_le_right (hZ.ge.trans (Z.le_vadd hε))]
    | succ k ih =>
      rw [succ_nsmul', add_sub_assoc]
      generalize k • ε - δ = c at *
      have le : c +ᵥ E.o ≤ (ε + c) +ᵥ E.o := Lat.vadd_le_vadd (le_add_of_nonneg_left hε) le_rfl
      have sub := le_inf (h c ε hε) inf_le_right
      rw [sup_comm, sup_inf_assoc_of_le _ le, sup_comm] at sub
      have := relVal_mono sub (le_refl (c +ᵥ E.o))
      rw [relVal_sup_eq_of_le le_rfl, relVal, relVal, inf_assoc, inf_assoc, inf_of_le_right le] at this
      linarith
  have lim := (((tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mul_const (size δ)).mul_const E.dim).const_add (val Z)
  rw [zero_mul, zero_mul, add_zero] at lim
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := (key ((2 / n : ℝ) • δ) (smul_nonneg (by positivity) hY.nonneg) n).trans (val_mono inf_le_left)
  rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ (by positivity), two_smul,
    add_sub_cancel_right, inf_of_le_left hY.le, Lat.val_vadd, size_smul] at this

namespace Tensor

variable (t : Tensor E F P)

theorem lat_inf_lat_le (Y : E.Lat) (X : F.Lat) (c : Λ) :
    t.lat Y F.o ⊓ t.lat E.o X ≤ t.lat ((-c +ᵥ Y) ⊓ E.o) X ⊔ (c +ᵥ P.o) := calc
  _ = t.lat (-c +ᵥ Y) (c +ᵥ F.o) ⊓ t.lat E.o X := by simp
  _ ≤ t.lat (-c +ᵥ Y) (X ⊔ (c +ᵥ F.o)) ⊓ t.lat E.o (X ⊔ (c +ᵥ F.o)) :=
    inf_le_inf (t.lat_mono le_rfl le_sup_right) (t.lat_mono le_rfl le_sup_left)
  _ ≤ _ := by
    rw [← t.inf_lat, t.lat_sup]
    exact sup_le_sup_left ((t.lat_mono inf_le_right le_rfl).trans (by simp)) _

theorem distributes_lat_of_forall_vadd (Y : E.Lat) {X X' : F.Lat} (h : ∀ c : Λ, Distributes (c +ᵥ F.o) X X') :
    Distributes (t.lat Y F.o) (t.lat E.o X) (t.lat E.o X') := by
  refine distributes_iff.2 (eq_of_le_of_val_le le_inf_sup (Lat.val_le_of_layers fun c ε hε => ?_)).symm
  have key (X : F.Lat) :
      t.lat ((-c +ᵥ Y) ⊓ E.o) (((ε + c) +ᵥ F.o) ⊓ X) ≤ ε +ᵥ (t.lat Y F.o ⊓ t.lat E.o X) := by
    rw [Lat.vadd_inf]
    refine le_inf ((t.lat_mono inf_le_left inf_le_left).trans ?_)
      ((t.lat_mono inf_le_right inf_le_right).trans (Lat.le_vadd hε _))
    rw [t.lat_vadd, t.vadd_lat, vadd_vadd, add_neg_cancel_right]
  refine le_trans ?_ ((t.lat_inf_lat_le Y (((ε + c) +ᵥ F.o) ⊓ (X ⊔ X')) c).trans (sup_le_sup_right ?_ _))
  · rw [t.lat_inf, t.lat_sup, t.lat_vadd, t.lat_o, inf_assoc, inf_comm (_ ⊔ _)]
  · rw [(h _).inf_sup, t.lat_sup, Lat.vadd_sup]
    exact sup_le_sup (key X) (key X')

theorem distributes_vadd_lat_lat (c : Λ) (Y : E.Lat) (Z : F.Lat) :
    Distributes (c +ᵥ P.o) (t.lat Y F.o) (t.lat E.o Z) := by
  have h (η : Λ) : Distributes Z (η +ᵥ F.o) (c +ᵥ F.o) := by
    rw [distributes_iff, ← Lat.sup_vadd, Lat.inf_sup_vadd]
  simpa using (t.distributes_lat_of_forall_vadd Y fun η => (h η).rotate).swap

end Tensor

theorem Ground.distributes_rename_lat (G : Ground Λ) (X Y Z : G.Lat) :
    Distributes ((G.rename IndexRelabelling.odd).lat X) ((G.rename IndexRelabelling.even).lat ((G.rename IndexRelabelling.even).lat Y))
      ((G.rename IndexRelabelling.even).lat ((G.rename IndexRelabelling.odd).lat Z)) := by
  simpa [G.lat_unit, G.unit_lat] using
    G.tensor.swap.distributes_lat_of_forall_vadd X fun c => G.tensor.distributes_vadd_lat_lat c Y Z

end FontaineMazurTheory
