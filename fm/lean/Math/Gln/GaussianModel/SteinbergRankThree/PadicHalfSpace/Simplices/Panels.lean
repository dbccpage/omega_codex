import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Simplices.BarycentricCoordinates

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Pointwise
open Function Set Filter Hs

variable [Datum]

namespace Vertex

def IsSimplex (S : Set Vertex) : Prop := ∃ s, S ⊆ range (corner s)

def IsChamber (u v w : Vertex) : Prop := IsSimplex {u, v, w} ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w

variable {u v w : Vertex} {z : Hs} {s t : GL (Fin 3) ℚ_[ℓ]} (γ : GL (Fin 3) ℚ_[ℓ]) {S T : Set Vertex}

theorem IsSimplex.mono (h : IsSimplex S) (l : T ⊆ S) : IsSimplex T := h.imp fun _ => l.trans

@[simp] theorem isSimplex_smul : IsSimplex (γ • S) ↔ IsSimplex S :=
  (mul_left_surjective γ).exists.trans (exists_congr fun s => by
    rw [← funext (smul_corner γ s), range_smul, smul_set_subset_smul_set_iff])

@[simp] theorem isSimplex_singleton (v) : IsSimplex {v} :=
  (exists_smul_origin v).imp fun s e => singleton_subset_iff.2 ⟨0, (corner_zero s).trans e⟩

theorem IsSimplex.injOn_type (h : IsSimplex S) : InjOn type S := h.elim fun s l => (type_corner_injective s).injOn_range.mono l

theorem isSimplex_iff_hat : IsSimplex S ↔ ∃ z, ∀ v ∈ S, 0 < hat v z := by
  refine ⟨fun ⟨s, l⟩ => ?_, fun ⟨z, h⟩ => (exists_inv_smul_mem z).imp fun s m v k => support_hat_subset m (h v k).ne'⟩
  obtain ⟨z, e⟩ := exists_hat_eq s (a := fun _ => 3⁻¹) (fun _ => by simp) (by simp)
  exact ⟨z, fun v m => by obtain ⟨k, rfl⟩ := l m; simp [e]⟩

theorem IsSimplex.exists_sl (h : IsSimplex S) : ∃ s : SL(3, ℚ_[ℓ]), S ⊆ range (corner s.toGL) := by
  obtain ⟨z, h⟩ := isSimplex_iff_hat.1 h
  obtain ⟨s, m⟩ := exists_smul_mem_chamber z
  exact ⟨s⁻¹, fun v k => support_hat_subset (by rwa [map_inv, inv_inv]) (h v k).ne'⟩

theorem finite_star (v) : {w | IsSimplex {v, w}}.Finite := by
  obtain ⟨R, m⟩ := exists_region (pt v)
  refine (finite_hat (R + 1)).subset fun w h => ?_
  obtain ⟨z, h⟩ := isSimplex_iff_hat.1 h
  refine ⟨z, ?_, (h w (by simp)).ne'⟩
  rw [mem_region_iff_height] at *
  grw [height_le_spread (pt v), hat_pos_iff.1 (h v (by simp)), m, pow_succ']

theorem isChamber_corner (s) : IsChamber (corner s 0) (corner s 1) (corner s 2) :=
  ⟨⟨s, by simp [insert_subset_iff]⟩, by simp [(corner_injective s).eq_iff]⟩

theorem IsChamber.swap : IsChamber u v w → IsChamber v u w | ⟨h, a, b, c⟩ => ⟨h.mono (by grind), a.symm, c, b⟩

theorem IsChamber.rotate : IsChamber u v w → IsChamber v w u | ⟨h, a, b, c⟩ => ⟨h.mono (by grind), c, a.symm, b.symm⟩

theorem isChamber_comm : IsChamber u v w ↔ IsChamber v u w := ⟨.swap, .swap⟩

theorem IsChamber.isSimplex_pair (h : IsChamber u v w) : IsSimplex {u, v} := h.1.mono (by grind)

@[simp] theorem isChamber_smul : IsChamber (γ • u) (γ • v) (γ • w) ↔ IsChamber u v w := by
  simp only [IsChamber, ← smul_set_singleton, ← smul_set_insert, isSimplex_smul, ne_eq, smul_left_cancel_iff]

theorem IsChamber.exists_corner (h : IsChamber u v w) : (∃ s, corner s = ![u, v, w]) ∨ ∃ s, corner s = ![v, u, w] := by
  obtain ⟨⟨s, l⟩, n⟩ := h
  simp only [insert_subset_iff, singleton_subset_iff] at l
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, k, rfl⟩ := l
  simp only [(corner_injective s).ne_iff] at n
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : j = 1 + i ∧ k = 2 + i ∨ i = 1 + j ∧ k = 2 + j := by revert i j k; decide
  · exact .inl ⟨s * rotationAt ℓ ^ i.1, funext fun k => by rw [corner_rotation_pow]; fin_cases k <;> simp⟩
  · exact .inr ⟨s * rotationAt ℓ ^ j.1, funext fun k => by rw [corner_rotation_pow]; fin_cases k <;> simp⟩

theorem corner_ne_swap (a : corner s 0 = corner t 1) : corner s 1 ≠ corner t 0 := fun b => by
  apply_fun type at a b
  simp only [type_corner] at a b
  generalize (s.1.det.valuation : ZMod 3) = x, (t.1.det.valuation : ZMod 3) = y at a b
  revert x y; decide

@[elab_as_elim] theorem IsSimplex.edge_induction_on_standard_panel {p : Vertex → Vertex → Prop} (swap : ∀ u v, p u v → p v u) (std : ∀ s, p (corner s 2) (corner s 0))
    (h : IsSimplex {u, v}) (n : u ≠ v) : p u v := by
  obtain ⟨s, l⟩ := h
  obtain ⟨⟨i, rfl⟩, j, rfl⟩ := pair_subset_iff.1 l
  rw [(corner_injective s).ne_iff] at n
  have k (k : Fin 3) : p (corner s (2 + k)) (corner s k) := by simpa [corner_rotation_pow] using std (s * rotationAt ℓ ^ k.1)
  obtain rfl | rfl : i = 2 + j ∨ j = 2 + i := by clear l; revert i j; decide
  exacts [k j, swap _ _ (k i)]

def side (i : Option (Fin ℓ)) : GL (Fin 3) ℚ_[ℓ] := i.elim 1 fun a => (adjacentAt ℓ a).toGL

@[simp] theorem side_none : side none = 1 := rfl

theorem val_side (a : Fin ℓ) : (side (some a)).1 = !![0, 1, 0; -1, (a.1 : ℚ_[ℓ]), 0; 0, 0, 1] := rfl

theorem val_side_inv (a : Fin ℓ) : (side (some a))⁻¹.1 = !![(a.1 : ℚ_[ℓ]), -1, 0; 1, 0, 0; 0, 0, 1] :=
  Units.inv_eq_of_mul_eq_one_right (by simp [val_side, Matrix.one_fin_three])

theorem side_mem : ∀ i, side i ∈ maximalAt ℓ
  | none => one_mem _
  | some a => by simp [mem_maximalAt, val_side, Fin.forall_fin_succ, Matrix.det_fin_three, IsUltrametricDist.norm_natCast_le_one]

@[simp] theorem corner_side_zero (s i) : corner (s * side i) 0 = corner s 0 := by
  simp [corner_zero, mul_smul, (mem_maximalAt_iff_origin.1 (side_mem i)).1]

@[simp] theorem corner_side_two (s i) : corner (s * side i) 2 = corner s 2 := by
  rw [← smul_corner, (corner_two_iff (side_mem i)).2 (by cases i <;> simp [val_side]), ← corner_eq_smul]

theorem corner_eq_side (m : s ∈ maximalAt ℓ) (h : corner s 2 = corner 1 2) (i) :
    corner s 1 = corner (side i) 1 ↔ ‖i.elim (s.1 0 1) fun a => a.1 * s.1 0 1 - s.1 1 1‖ < 1 := by
  have k := mul_mem (inv_mem (side_mem i)) m
  have e := (corner_two_iff k).1 (by rw [← smul_corner, inv_smul_eq_iff, h, ← corner_eq_smul, ← one_mul (side i), corner_side_two])
  rw [corner_eq_smul (side i), ← inv_smul_eq_iff, smul_corner, corner_one_iff k, and_iff_left e.1]
  cases i
  · simp
  · rw [Units.val_mul, val_side_inv, Matrix.mul_apply]; simp [Fin.sum_univ_three, sub_eq_add_neg]

theorem corner_side_injective (s) : Injective fun i => corner (s * side i) 1 := fun i j h => by
  simp only [← smul_corner s, smul_left_cancel_iff] at h
  rw [corner_eq_side (side_mem i) (by rw [← one_mul (side i), corner_side_two])] at h
  rcases i with _ | a <;> rcases j with _ | b <;> simp [val_side] at h ⊢
  exact Fin.ext ((Nat.modEq_iff_dvd.2 (Padic.norm_intCast_lt_one_iff.1 (by simpa using h))).eq_of_lt_of_lt a.2 b.2)

theorem exists_side (a : corner s 0 = corner 1 0) (b : corner s 2 = corner 1 2) : ∃ i, corner s 1 = corner (side i) 1 := by
  obtain ⟨k, m, c, rfl⟩ := exists_maximalAt (s := s) (by simpa [corner_zero] using a)
  rw [corner_mul_scalar] at b ⊢
  simp only [corner_eq_side m b]
  have l := (mem_maximalAt.1 m).1
  rcases (l 0 1).lt_or_eq with h | h
  · exact ⟨none, h⟩
  obtain ⟨n, q, e⟩ := PadicInt.exists_mem_range (p := ℓ) ⟨k.1 1 1 / k.1 0 1, by simp [h, l]⟩
  have e : ‖k.1 1 1 / k.1 0 1 - n‖ < 1 := PadicInt.mem_nonunits.1 e
  rw [div_sub' (norm_ne_zero_iff.1 (by simp [h])), norm_div, h, div_one, norm_sub_rev, mul_comm] at e
  exact ⟨some ⟨n, q⟩, e⟩

theorem isChamber_standard_panel_iff : IsChamber (corner s 2) (corner s 0) w ↔ ∃ i, corner (s * side i) 1 = w := by
  refine ⟨fun h => ?_, fun ⟨i, e⟩ => by simpa [e] using (isChamber_corner (s * side i)).rotate.rotate⟩
  obtain ⟨t, e⟩ | ⟨t, e⟩ := h.exists_corner
  · obtain ⟨i, h⟩ := exists_side (s := s⁻¹ * (t * rotationAt ℓ)) (by rw [← smul_corner, corner_rotation, e]; simp [smul_corner])
      (by rw [← smul_corner, corner_rotation, e]; simp [smul_corner])
    exact ⟨i, by rw [← smul_corner, ← h, smul_corner, mul_inv_cancel_left, corner_rotation, e]; rfl⟩
  · refine (corner_ne_swap (s := t) (t := s * rotationAt ℓ * rotationAt ℓ) ?_ ?_).elim <;> simp [e, corner_rotation]

theorem chambers_eq (s) : {w | IsChamber (corner s 2) (corner s 0) w} = range fun i => corner (s * side i) 1 := Set.ext fun _ => isChamber_standard_panel_iff

theorem finsum_chambers {V : Type*} [AddCommMonoid V] (s) (m : Vertex → V) :
    ∑ᶠ w ∈ {w | IsChamber (corner s 2) (corner s 0) w}, m w = ∑ i, m (corner (s * side i) 1) := by
  rw [chambers_eq, finsum_mem_range (corner_side_injective s), finsum_eq_sum_of_fintype]

theorem ncard_chambers (h : IsSimplex {u, v}) (n : u ≠ v) : {w | IsChamber u v w}.ncard = ℓ + 1 := by
  refine h.edge_induction_on_standard_panel (p := fun u v => {w | IsChamber u v w}.ncard = ℓ + 1) (fun u v => by simp [isChamber_comm (u := u)]) (fun s => ?_) n
  rw [chambers_eq, ncard_range_of_injective (corner_side_injective s)]; simp

theorem finite_chambers (u v) : {w | IsChamber u v w}.Finite := (finite_star v).subset fun _ h => IsChamber.isSimplex_pair (.rotate h)

end Vertex
end SteinbergRankThree.Half
