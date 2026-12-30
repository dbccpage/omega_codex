import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open MetricLattice Topology

namespace FontaineMazurTheory.Local.NewPlaces.Contact

open Bundle

variable {Λ : DepthSpace} {E F P : Bundle Λ} {S S' T T' U : E.Sub} {B C : F.Sub} {δ η : Λ}

theorem gap_comm (f : E.Sub → ℝ) (S T : E.Sub) : submodularGap f S T = submodularGap f T S := by
  simp only [submodularGap, sup_comm, inf_comm, add_comm]

theorem gap_of_le (f : E.Sub → ℝ) (h : S ≤ T) : submodularGap f S T = 0 := by simp [submodularGap, h]

theorem gap_cocycle (f : E.Sub → ℝ) (le : S' ≤ S) (T : E.Sub) :
    submodularGap f S T + submodularGap f S' (S ⊓ T) = submodularGap f S' T + submodularGap f S (S' ⊔ T) := by
  simp only [submodularGap]
  rw [← inf_assoc, inf_of_le_left le, ← sup_assoc, sup_of_le_left le, inf_comm S (S' ⊔ T), sup_inf_assoc_of_le _ le, inf_comm T S]
  ring

theorem contact_le_neg_gap (hS : S.FinDeg) (hT : T.FinDeg) (h : 0 ≤ δ) : contact δ S T ≤ -submodularGap Sub.deg S T := by
  unfold submodularGap; linarith [liouville hS hT h]

theorem gap_nonpos (hS : S.FinDeg) (hT : T.FinDeg) : submodularGap Sub.deg S T ≤ 0 := by
  simpa using contact_le_neg_gap hS hT (le_refl (0 : Λ))

theorem gap_eq_zero_of_le (hS' : S'.FinDeg) (hS : S.FinDeg) (hT : T.FinDeg) (le : S' ≤ S) (inf : S ⊓ T ≤ S')
    (h : submodularGap Sub.deg S T = 0) : submodularGap Sub.deg T S' = 0 := by
  linarith [gap_cocycle Sub.deg le T, (gap_comm ..).trans (gap_of_le Sub.deg inf), gap_nonpos hS' hT, gap_nonpos hS (hS'.sup hT),
    gap_comm Sub.deg T S']

theorem gap_eq_zero_of_ge (hS' : S'.FinDeg) (hS : S.FinDeg) (hT : T.FinDeg) (le : S' ≤ S) (sup : S ≤ S' ⊔ T)
    (h : submodularGap Sub.deg S' T = 0) : submodularGap Sub.deg T S = 0 := by
  linarith [gap_cocycle Sub.deg le T, gap_of_le Sub.deg sup, gap_nonpos hS hT, gap_nonpos hS' (hS.inf hT), gap_comm Sub.deg T S]

def total (S T : E.Sub) : ℝ := ⨆ δ : {δ : Λ // 0 ≤ δ}, contact δ.1 S T

theorem total_comm (S T : E.Sub) : total S T = total T S := iSup_congr fun δ => contact_comm δ.2 S T

theorem total_of_le (h : S ≤ T) : total S T = 0 := by simp [total, contact_of_le h]

theorem total_eq_mul {X Y : P.Sub} {c : ℝ} (pos : 0 ≤ c) (h : ∀ δ : Λ, 0 ≤ δ → contact δ X Y = c * contact δ S T) :
    total X Y = c * total S T := by
  rw [total, total, Real.mul_iSup_of_nonneg pos]; exact iSup_congr fun δ => h δ.1 δ.2

theorem le_total (hS : S.FinDeg) (hT : T.FinDeg) (h : 0 ≤ δ) : contact δ S T ≤ total S T :=
  le_ciSup (f := fun δ : {δ : Λ // 0 ≤ δ} => contact δ.1 S T) ⟨_, Set.forall_mem_range.2 fun δ => contact_le_neg_gap hS hT δ.2⟩ ⟨δ, h⟩

theorem tendsto_total (hS : S.FinDeg) (hT : T.FinDeg) : Filter.Tendsto (fun δ : Λ => contact δ S T) .atTop (𝓝 (total S T)) := by
  refine tendsto_order.2 ⟨fun a h => ?_, fun a h => (Filter.eventually_ge_atTop 0).mono fun _ k => (le_total hS hT k).trans_lt h⟩
  obtain ⟨δ, lt⟩ := exists_lt_of_lt_ciSup h
  exact (Filter.eventually_ge_atTop δ.1).mono fun _ k => lt.trans_le (contact_mono δ.2 k S T)

theorem gap_vol_le (hS : S.FinDeg) (hT : T.FinDeg) (Y : E.Lat) : submodularGap Y.vol S T ≤ total S T := by
  obtain ⟨δ, h⟩ := Y.exists_boundedBy
  have pos := add_nonneg h.1 h.1
  unfold submodularGap
  linarith [vol_add_vol_le_mapLength h.le h.ge pos S T, le_total hS hT pos, mapLength_eq_zero_iff.2 (mapsInto_of_lat_le (le_refl Y) S T)]

theorem gap_red (h : 0 ≤ δ) (S T : E.Sub) : submodularGap (S.red δ).vol S T = contact δ S T := by
  simp only [submodularGap, Sub.red_vol h, lengthMod_self, lengthMod_of_le inf_le_left, lengthMod_of_ge h le_sup_left]
  rw [contact_comm h, contact, relVal_eq_val_sup_sub, sup_comm]; ring

theorem exists_gap_ge (h : 0 ≤ δ) (hS : S ≤ U) (hT : T ≤ U) (V : E.Sub) :
    ∃ Y : E.Lat, contact δ S T + contact δ U V ≤ submodularGap Y.vol S T + submodularGap Y.vol U V := by
  have low := Lat.neg_vadd_le h (-δ +ᵥ E.o)
  have low' := low.trans (S.le_red δ)
  refine ⟨U.cut (S.red δ) (-δ +ᵥ (-δ +ᵥ E.o)), add_le_add ?_ ?_⟩
  · simp only [← gap_red h, submodularGap, Sub.cut_vol_of_le _ low', hS, hT, sup_le hS hT, inf_le_of_left_le hS, le_refl]
  · have twist : submodularGap (-δ +ᵥ U.red δ).vol U V = contact δ U V := by
      simp only [← gap_red h, submodularGap, Lat.vadd_vol]
      linear_combination -size (-δ) * val_sup_add_val_inf U V
    have mono := Lat.vol_sub_vol_mono (Sub.cut_mono (le_refl U) (S.le_red δ) (le_refl (-δ +ᵥ (-δ +ᵥ E.o)))) (inf_le_right : U ⊓ V ≤ V)
    rw [← twist, Sub.red.eq_1 δ U, Sub.vadd_cut]
    simp only [submodularGap, Sub.cut_vol_of_ge le_rfl, Sub.cut_vol_of_ge le_sup_left]
    linarith

theorem total_cocycle (hS' : S'.FinDeg) (hS : S.FinDeg) (hT : T.FinDeg) (le : S' ≤ S) :
    total S T + total S' (S ⊓ T) = total S' T + total S (S' ⊔ T) := by
  refine le_antisymm (le_of_tendsto ((tendsto_total hS hT).add (tendsto_total hS' (hS.inf hT))) ?_)
    (le_of_tendsto ((tendsto_total hS' hT).add (tendsto_total hS (hS'.sup hT))) ?_) <;>
    filter_upwards [Filter.eventually_ge_atTop 0] with δ h
  · obtain ⟨Y, hY⟩ := exists_gap_ge h le (inf_le_left : S ⊓ T ≤ S) T
    linarith [gap_cocycle Y.vol le T, gap_vol_le hS' hT Y, gap_vol_le hS (hS'.sup hT) Y]
  · obtain ⟨Y, hY⟩ := exists_gap_ge h (le_sup_left : S' ≤ S' ⊔ T) le_sup_right S
    rw [contact_comm h _ S, gap_comm _ _ S] at hY
    linarith [gap_cocycle Y.vol le T, gap_vol_le hS hT Y, gap_vol_le hS' (hS.inf hT) Y]

variable (t : Tensor E F P)

theorem gap_left_right (hS : S.FinDeg) (hB : B.FinDeg) : submodularGap Sub.deg (t.left S) (t.right B) = 0 := by
  have := t.lat_deg_sup E.o F.o hS hB
  simp only [t.lat_o, Lat.o_deg] at this
  unfold submodularGap; linarith

theorem deg_sup (hS : S.FinDeg) (hB : B.FinDeg) : (t.left S ⊔ t.right B).deg =
    (F.dim - val B) * S.deg + (E.dim - val S) * B.deg + val S * (⊤ : F.Sub).deg + val B * (⊤ : E.Sub).deg := by
  have l := t.deg_inf hS .top
  have r := t.deg_inf .top hB
  have := gap_left_right t hS hB
  simp only [map_top, inf_top_eq, top_inf_eq, val_top, submodularGap, t.deg_inf hS hB] at l r this
  linarith

variable (hS : S.FinDeg) (hT : T.FinDeg) (hC : C.FinDeg) (hB : B.FinDeg)
include hS hT hC hB

theorem gap_inf_sup : submodularGap Sub.deg (t.left S ⊓ t.right C) (t.left T ⊔ t.right B) =
    relVal C B * submodularGap Sub.deg S T + relVal S T * submodularGap Sub.deg C B := by
  have l := @t.finDeg_left
  have r := @t.finDeg_right
  have i := hS.inf hT
  have j := hC.inf hB
  have u := hS.sup hT
  have v := hC.sup hB
  have inf := gap_eq_zero_of_le ((l hS).inf (r j)) (r j) ((l i).inf (r hC)) inf_le_right (by simp only [map_inf]; order)
    (gap_eq_zero_of_le ((l i).inf (r hC)) (l i) (r j) inf_le_left (by simp only [map_inf]; order) (gap_left_right t i j))
  have sup := gap_eq_zero_of_ge (r v) ((l hT).sup (r v)) ((l u).sup (r hB)) le_sup_right (by simp only [map_sup]; order)
    (gap_eq_zero_of_ge (l u) ((l u).sup (r hB)) (r v) le_sup_left (by simp only [map_sup]; order) (gap_left_right t u v))
  have eq : (t.left (S ⊔ T) ⊔ t.right B) ⊓ (t.left T ⊔ t.right (C ⊔ B)) = t.left S ⊓ t.right C ⊔ (t.left T ⊔ t.right B) := by
    rw [sup_comm _ (t.right B), sup_inf_assoc_of_le _ (le_sup_of_le_right (t.right_mono le_sup_right)), t.left_inf_sup,
      t.left_sup_inf_right, t.left_inf_right_sup S, inf_of_le_right (le_sup_right : T ≤ S ⊔ T)]
    order
  rw [submodularGap, ← t.inf_inf_sup, t.inf_inf_inf, inf_of_le_left (inf_le_left : S ⊓ T ≤ S), inf_left_idem] at inf
  rw [submodularGap, eq, t.sup_sup_sup, sup_right_idem, sup_of_le_right (le_sup_right : B ≤ C ⊔ B)] at sup
  simp (disch := assumption) only [submodularGap, relVal, t.deg_inf, deg_sup, eq_sub_of_add_eq (val_sup_add_val_inf S T),
    eq_sub_of_add_eq (val_sup_add_val_inf C B)] at inf sup ⊢
  linarith

theorem total_inf_sup : total (t.left S ⊓ t.right C) (t.left T ⊔ t.right B) = relVal C B * total S T + relVal S T * total C B := by
  have key {T : E.Sub} (hT : T.FinDeg) : relVal C B * total S T + total (t.left S ⊓ t.right C)
      (t.left (S ⊓ T) ⊓ t.right (C ⊔ B) ⊔ t.left S ⊓ t.right ((C ⊔ B) ⊓ B)) = total (t.left S ⊓ t.right C) (t.left T ⊔ t.right B) := by
    have := total_cocycle ((t.finDeg_left hS).inf (t.finDeg_right hC)) ((t.finDeg_left hS).inf (t.finDeg_right (hC.sup hB)))
      ((t.finDeg_left hT).sup (t.finDeg_right hB)) (inf_le_inf_left _ (t.right_mono le_sup_left))
    rw [t.inf_inf_sup, total_of_le (T := t.left S ⊓ t.right C ⊔ _) (by rw [t.left_inf_right_sup]; order), add_zero] at this
    rw [← this, add_left_inj]
    refine (total_eq_mul (relVal_nonneg C B) fun δ h => ?_).symm
    rw [inf_comm, sup_comm (t.left T), ← relVal_sup_eq_of_le le_rfl C]
    exact t.swap.contact_inf_sup h ((contact_comm h ..).trans (contact_of_le le_sup_right δ)) S T
  have inner := key (hS.inf hT)
  rw [inf_left_idem, total_comm S, total_of_le inf_le_left, mul_zero, zero_add] at inner
  rw [← key hT, inner, add_right_inj]
  refine total_eq_mul (relVal_nonneg S T) fun δ h => ?_
  rw [t.contact_inf_sup h ((contact_comm h ..).trans (contact_of_le inf_le_left δ))]
  simp [relVal]

end FontaineMazurTheory.Local.NewPlaces.Contact
