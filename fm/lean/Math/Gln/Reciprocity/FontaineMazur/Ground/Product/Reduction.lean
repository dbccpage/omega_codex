import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Reduction

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} {δ : Λ}

namespace Embedding

variable (e : Embedding E F) (h : 0 < δ)

def red : BoundedLatticeHom (E.Red h) (F.Red h) where
  toFun A := ⟨e.lat A.lat, by simpa only [lat_vadd, lat_o] using e.lat_le_lat.2 A.ge,
    by simpa only [lat_o] using e.lat_le_lat.2 A.le⟩
  map_sup' _ _ := Red.ext (map_sup e.lat ..)
  map_inf' _ _ := Red.ext (map_inf e.lat ..)
  map_top' := Red.ext e.lat_o
  map_bot' := Red.ext (by simp)

@[simp] theorem lat_red (A : E.Red h) : (e.red h A).lat = e.lat A.lat := rfl

@[simp] theorem val_red (A : E.Red h) : val (e.red h A) = val A := by simp [Red.val_eq, e.dim_eq]

instance isReading_reduction : IsDimensionScalingReading (e.red h) 1 := ⟨zero_le_one, by simp⟩

theorem reduce_sub (S : E.Sub) : F.reduce h (e.sub S) = e.red h (E.reduce h S) := Red.ext (e.red_sub S δ)

@[simp] theorem mapLength_sub (S T : E.Sub) (Y Z : E.Lat) :
    mapLength (e.sub S) (e.lat Y) (e.sub T) (e.lat Z) = mapLength S Y T Z := by
  rw [mapLength, ← map_sup, ← lat_cut, ← lat_cut, relVal_lat, mapLength]

@[simp] theorem red_sub_le {S T : E.Sub} : (e.sub S).red δ ≤ (e.sub T).red δ ↔ S.red δ ≤ T.red δ := by
  simp [red_sub]

end Embedding

namespace Tensor

variable (t : Tensor E F P) (h : 0 < δ)

def redRight : BoundedLatticeHom (F.Red h) (P.Red h) where
  toFun B := ⟨t.lat E.o B.lat, (t.o_lat_mem ⟨B.ge, B.le⟩).1, (t.o_lat_mem ⟨B.ge, B.le⟩).2⟩
  map_sup' _ _ := Red.ext (t.lat_sup ..)
  map_inf' _ _ := Red.ext (t.lat_inf ..)
  map_top' := Red.ext t.lat_o
  map_bot' := Red.ext (by simp)

def redLeft : BoundedLatticeHom (E.Red h) (P.Red h) := t.swap.redRight h

variable (A : E.Red h) (B B' : F.Red h) (S : E.Sub) (T : F.Sub)

@[simp] theorem lat_redLeft : (t.redLeft h A).lat = t.lat A.lat F.o := rfl

@[simp] theorem lat_redRight : (t.redRight h B).lat = t.lat E.o B.lat := rfl

@[simp] theorem val_redRight : val (t.redRight h B) = E.dim * val B := by simp [Red.val_eq, t.dim_eq]; ring

@[simp] theorem val_redLeft : val (t.redLeft h A) = F.dim * val A := t.swap.val_redRight h A

instance isReading_reductionLeft : IsDimensionScalingReading (t.redLeft h) F.dim := ⟨F.dim_nonneg, by simp⟩

instance isReading_reductionRight : IsDimensionScalingReading (t.redRight h) E.dim := ⟨E.dim_nonneg, by simp⟩

theorem reduce_left : P.reduce h (t.left S) = t.redLeft h (E.reduce h S) := Red.ext (t.red_left S δ)

theorem reduce_right : P.reduce h (t.right T) = t.redRight h (F.reduce h T) := Red.ext (t.red_right T δ)

theorem val_reduce_inf_redRight : val (P.reduce h (t.left S) ⊓ t.redRight h B) = val S * val B := by
  rw [val_reduce_inf]; simp [Red.val_eq]; ring

theorem val_redLeft_inf_reduce : val (t.redLeft h A ⊓ P.reduce h (t.right T)) = val A * val T := by
  rw [inf_comm, mul_comm]; exact t.swap.val_reduce_inf_redRight h A T

theorem distributes_reduce : Distributes (P.reduce h (t.left S)) (t.redRight h B) (t.redRight h B') := by
  rw [distributes_iff_val, ← map_sup, ← map_inf]
  simp only [val_reduce_inf_redRight, ← mul_add, val_sup_add_val_inf]

theorem relVal_reduce_inf_redRight {S S' : E.Sub} (le : S' ≤ S) :
    relVal (P.reduce h (t.left S) ⊓ t.redRight h B) (P.reduce h (t.left S') ⊔ t.redRight h B') =
      (val S - val S') * relVal B B' := by
  rw [Red.relVal_eq, Red.relVal_eq, ← mul_div_assoc, ← t.relVal_red_inf_lat ⟨B.ge, B.le⟩ ⟨B'.ge, B'.le⟩ le]; rfl

end Tensor

namespace Ground

variable {G : Ground Λ} {ι κ : Type*} [Countable ι]

section

variable {s : Set ι} {S S' T T' : G.Sub} {Y : G.Lat}

theorem IsSupportedOnFactors.vol_eq (hS : G.IsSupportedOnFactors s S) (hY : G.LatOn sᶜ Y) : Y.vol S = val S * val Y := by
  simpa [hS.left, hY.right] using (G.split s).vol_left S G.o Y

theorem IsSupportedOnFactors.deg_inf (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (fS : S.FinDeg) (fT : T.FinDeg) :
    (S ⊓ T).deg = val T * S.deg + val S * T.deg := by
  simpa [hS.left, hT.right] using (G.split s).lat_deg_inf G.o G.o fS fT

theorem IsSupportedOnFactors.deg_sup (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (fS : S.FinDeg) (fT : T.FinDeg) :
    (S ⊔ T).deg = (1 - val T) * S.deg + (1 - val S) * T.deg := by
  have := (G.split s).lat_deg_sup G.o G.o fS fT
  simp [hS.left, hT.right, hS.deg_inf hT fS fT] at this; linarith

theorem IsSupportedOnFactors.contact_eq_zero (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (hδ : 0 ≤ δ) : contact δ S T = 0 := by
  simpa only [hS.left, hT.right] using (G.split s).contact_left_right hδ S T

theorem IsSupportedOnFactors.red_inf (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (hδ : 0 ≤ δ) : (S ⊓ T).red δ = S.red δ ⊓ T.red δ :=
  (contact_eq_zero_iff_inf hδ).1 (hS.contact_eq_zero hT hδ)

theorem IsSupportedOnFactors.red_sup (hS : G.IsSupportedOnFactors s S) (hT : G.IsSupportedOnFactors sᶜ T) (hδ : 0 ≤ δ) : (S ⊔ T).red δ = S.red δ ⊔ T.red δ :=
  (contact_eq_zero_iff_sup hδ).1 (hS.contact_eq_zero hT hδ)

variable (hS : G.IsSupportedOnFactors s S) (hS' : G.IsSupportedOnFactors s S') (hT : G.IsSupportedOnFactors sᶜ T) (hT' : G.IsSupportedOnFactors sᶜ T') (hδ : 0 ≤ δ)
include hS hS' hT hT' hδ

theorem IsSupportedOnFactors.lengthMod_inf_sup (zero : contact δ S S' = 0) :
    lengthMod δ (S ⊓ T) (S' ⊔ T') = relVal S S' * lengthMod δ T T' := by
  simpa only [hS.left, hS'.left, hT.right, hT'.right] using (G.split s).lengthMod_inf_sup hδ zero T T'

theorem IsSupportedOnFactors.contact_inf_sup (zero : contact δ S S' = 0) :
    contact δ (S ⊓ T) (S' ⊔ T') = relVal S S' * contact δ T T' := by
  simpa only [hS.left, hS'.left, hT.right, hT'.right] using (G.split s).contact_inf_sup hδ zero T T'

theorem IsSupportedOnFactors.lengthMod_inf_inf_le :
    lengthMod δ (S ⊓ T) (S' ⊓ T') ≤ val T * lengthMod δ S S' + val S * lengthMod δ T T' := by
  simpa only [hS.left, hS'.left, hT.right, hT'.right] using (G.split s).lengthMod_inf_inf_le hδ S S' T T'

end

variable {s : κ → Set ι} {u : Finset κ} {S T : κ → G.Sub} (d : (u : Set κ).PairwiseDisjoint s)
  (hS : ∀ k ∈ u, G.IsSupportedOnFactors (s k) (S k)) (hδ : 0 ≤ δ)
include d hS hδ

theorem lengthMod_finsetSup_le (V : G.Sub) : lengthMod δ (u.sup S) V ≤ ∑ k ∈ u, lengthMod δ (S k) V := by
  classical
  refine u.induction_on' (by simp [lengthMod_of_le]) fun a v ha le out ih => ?_
  rw [Finset.sup_insert, Finset.sum_insert out]
  linarith [lengthMod_sup_le hδ (S a) (v.sup S) V,
    (hS a ha).contact_eq_zero (.finsetSup (IsSupportedOnFactors.compl_of_pairwiseDisjoint d hS ha le out)) hδ]

theorem lengthMod_finsetInf_le (V : G.Sub) : lengthMod δ V (u.inf S) ≤ ∑ k ∈ u, lengthMod δ V (S k) := by
  classical
  refine u.induction_on' (by simp [lengthMod_of_le]) fun a v ha le out ih => ?_
  rw [Finset.inf_insert, Finset.sum_insert out]
  linarith [lengthMod_inf_le hδ V (S a) (v.inf S),
    (hS a ha).contact_eq_zero (.finsetInf (IsSupportedOnFactors.compl_of_pairwiseDisjoint d hS ha le out)) hδ]

theorem red_finsetSup_le {Y : G.Lat} (ge : -δ +ᵥ G.o ≤ Y) (h : ∀ k ∈ u, (S k).red δ ≤ Y) : (u.sup S).red δ ≤ Y := by
  classical
  refine u.induction_on' (by simpa) fun a v ha le out ih => ?_
  rw [Finset.sup_insert, (hS a ha).red_sup (.finsetSup (IsSupportedOnFactors.compl_of_pairwiseDisjoint d hS ha le out)) hδ]
  exact sup_le (h a ha) ih

theorem le_red_finsetInf {Y : G.Lat} (le : Y ≤ G.o) (h : ∀ k ∈ u, Y ≤ (S k).red δ) : Y ≤ (u.inf S).red δ := by
  classical
  refine u.induction_on' (by simpa [Sub.red_top hδ]) fun a v ha le out ih => ?_
  rw [Finset.inf_insert, (hS a ha).red_inf (.finsetInf (IsSupportedOnFactors.compl_of_pairwiseDisjoint d hS ha le out)) hδ]
  exact le_inf (h a ha) ih

theorem contact_finsetInf_finsetSup (hT : ∀ k ∈ u, G.IsSupportedOnFactors (s k) (T k)) (zero : ∀ k ∈ u, contact δ (S k) (T k) = 0) :
    contact δ (u.inf S) (u.sup T) = 0 := by
  classical
  refine u.induction_on' ((contact_comm hδ ..).trans (contact_of_le le_top δ)) fun a v ha le out ih => ?_
  rw [Finset.inf_insert, Finset.sup_insert, (hS a ha).contact_inf_sup (hT a ha)
    (.finsetInf (IsSupportedOnFactors.compl_of_pairwiseDisjoint d hS ha le out))
    (.finsetSup (IsSupportedOnFactors.compl_of_pairwiseDisjoint d hT ha le out)) hδ (zero a ha), ih, mul_zero]

omit hδ

theorem reduce_finsetSup (h : 0 < δ) : G.reduce h (u.sup S) = u.sup fun k => G.reduce h (S k) :=
  le_antisymm (red_finsetSup_le d hS h.le (Red.ge _) fun _ hk => Finset.le_sup (f := fun k => G.reduce h (S k)) hk)
    (Finset.sup_le fun _ hk => reduce_mono h (Finset.le_sup hk))

theorem reduce_finsetInf (h : 0 < δ) : G.reduce h (u.inf S) = u.inf fun k => G.reduce h (S k) :=
  le_antisymm (Finset.le_inf fun _ hk => reduce_mono h (Finset.inf_le hk))
    (le_red_finsetInf d hS h.le (Red.le _) fun _ hk => Finset.inf_le (f := fun k => G.reduce h (S k)) hk)

end Ground

end FontaineMazurTheory
