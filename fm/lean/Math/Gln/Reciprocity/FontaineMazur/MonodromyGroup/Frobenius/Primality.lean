import Gln.Reciprocity.FontaineMazur.Extension.Position
import Gln.Reciprocity.FontaineMazur.Ground.Product.Reduction

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace LocalStep

open Bundle

variable {Λ : DepthSpace} {G : Ground Λ} {δ w : Λ} {b : ℝ}

theorem relVal_sub_relVal_le {L : Type*} [Lattice L] [ValuedLattice L] {x y z w : L} (hx : x ≤ y) (hz : z ≤ w) :
    relVal x z - relVal x w ≤ relVal y z - relVal y w := by
  have := relVal_mono (inf_le_inf_right w hx) (le_refl z)
  simp only [relVal, inf_assoc, inf_eq_right.2 hz] at this ⊢
  linarith

theorem val_twist_inf {q : Λ} (ge : -δ ≤ q) (le : q ≤ 0) (T T' : G.Sub) :
    val ((q +ᵥ G.o) ⊓ T.red δ) - val ((q +ᵥ G.o) ⊓ (T.red δ ⊓ T'.red δ)) = lengthMod (q + δ) T T' := by
  have key (T : G.Sub) : (q +ᵥ G.o) ⊓ T.red δ = q +ᵥ T.red (q + δ) := by
    simpa [inf_comm] using Sub.red_add_inf_vadd (neg_nonneg.2 le) (neg_le_iff_add_nonneg.1 ge) T
  rw [inf_inf_distrib_left, key, key]
  exact Lat.relVal_vadd ..

theorem val_twist_inf_twist (q r : Λ) : val ((q +ᵥ G.o) ⊓ (r +ᵥ G.o)) = size (q ⊓ r) := by
  rw [← Lat.inf_vadd]; simp

theorem primality [G.SplitPlaces] (hδ : 0 ≤ δ) (S S' T T' : G.Sub)
    (thick : ∀ w, 0 ≤ w → w ≤ δ + δ → b * size (w ⊔ δ - δ) ≤ lengthMod w T T') :
    b * lengthMod δ S S' ≤ lengthMod (δ + δ) (G.tensor.left S ⊓ G.tensor.right T) (G.tensor.left S' ⊔ G.tensor.right T') := by
  rcases hδ.eq_or_lt with rfl | pos
  · simp
  set Δ := δ + δ with hΔ
  have deep : 0 < Δ := add_pos pos pos
  have half : δ ≤ Δ := le_add_of_nonneg_right hδ
  set Z := S.red Δ ⊔ S'.red Δ with hZ
  have Zle : Z ≤ G.o := sup_le (Sub.red_le_o deep.le _) (Sub.red_le_o deep.le _)
  obtain ⟨q, anti, bounds, position⟩ := G.exists_position (Y := Z) (α := -Δ) (β := 0)
    (le_sup_of_le_left (Sub.le_red ..)) (by simpa using Zle)
  have int (W : G.Lat) (a b : ℝ) : IntervalIntegrable (fun θ => val ((q θ +ᵥ G.o) ⊓ W)) volume a b :=
    Antitone.intervalIntegrable fun _ _ h => val_mono (inf_le_inf_right _ (Lat.vadd_le_vadd (anti h) le_rfl))
  set f : Λ → ℝ → ℝ := fun η θ => size (q θ ⊔ -η + η) with hf
  have f_eq (η θ) : f η θ = val ((q θ +ᵥ G.o) ⊓ ((0 : Λ) +ᵥ G.o)) - val ((q θ +ᵥ G.o) ⊓ (-η +ᵥ G.o)) := by
    have := congrArg size (inf_add_sup (q θ) (-η))
    simp only [hf, val_twist_inf_twist, inf_eq_left.2 (bounds θ).2, size_add, size_neg] at this ⊢
    linarith
  have int_f (η a b) : IntervalIntegrable (f η) volume a b := by rw [funext (f_eq η)]; exact (int ..).sub (int ..)
  have top_layer {η : Λ} (nonneg : 0 ≤ η) (le : η ≤ Δ) : ∫ θ in (0 : ℝ)..1, f η θ = lengthMod η S S' + val S' * size η := by
    have twist (r : Λ) : val (G.tensor.lat Z G.o ⊓ G.tensor.lat G.o (r +ᵥ G.o)) = val (Z ⊓ (r +ᵥ G.o)) := by
      rw [G.tensor.lat_vadd, ← G.tensor.vadd_lat, ← G.tensor.inf_lat, G.tensor.val_lat]; simp
    simp only [f_eq]
    rw [intervalIntegral.integral_sub (int ..) (int ..), ← position, ← position, twist, twist, zero_vadd, inf_eq_left.2 Zle,
      lengthMod_eq_of_depth_le le, Sub.val_red nonneg, G.dim_eq]
    have : val (-η +ᵥ G.o) = -size η := by simp
    linarith [val_sup_add_val_inf Z (-η +ᵥ G.o)]
  have one : val S' ≤ 1 := (CompleteMetricLattice.val_le_mass _).trans_eq G.dim_eq
  have zero (θ : ℝ) (mem : θ ∈ Ioo 0 (val S')) : q θ = 0 := by
    have nonneg := neg_nonneg.2 (bounds θ).2
    have a := top_layer nonneg (neg_le.1 (bounds θ).1)
    rw [← intervalIntegral.integral_add_adjacent_intervals (int_f _ 0 θ) (int_f _ θ 1)] at a
    have c := intervalIntegral.integral_mono_on mem.1.le (int_f (-q θ) 0 θ) (intervalIntegrable_const (c := size (-q θ)))
      fun x _ => size_mono (add_le_of_nonpos_left (sup_le (bounds x).2 (by simpa using (bounds θ).2)))
    have d := intervalIntegral.integral_mono_on (mem.2.le.trans one) (int_f (-q θ) θ 1) (intervalIntegrable_const (c := (0 : ℝ)))
      fun x hx => by simp [hf, sup_eq_right.2 (anti hx.1)]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at c d
    refine neg_eq_zero.1 (nonneg.eq_or_lt.resolve_right fun lt => ?_).symm
    nlinarith [size_pos lt, lengthMod_nonneg (-q θ) S S', mem.2]
  set g : ℝ → ℝ := fun θ => lengthMod (q θ + Δ) T T' with hg
  have int_g (a b) : IntervalIntegrable g volume a b :=
    Antitone.intervalIntegrable fun _ _ h => lengthMod_mono (add_le_add (anti h) le_rfl) le_rfl le_rfl
  have total : ∫ θ in (0 : ℝ)..1, g θ =
      relVal (G.tensor.lat Z G.o ⊓ (G.tensor.right T).red Δ) ((G.tensor.right T').red Δ) := by
    rw [relVal, inf_assoc, G.tensor.red_right, G.tensor.red_right, ← G.tensor.lat_inf, position, position,
      ← intervalIntegral.integral_sub (int ..) (int ..)]
    exact intervalIntegral.integral_congr fun θ _ => (val_twist_inf (bounds θ).1 (bounds θ).2 T T').symm
  have int_h (x y) := (int_g x y).sub ((int_f δ x y).const_mul b)
  have first := intervalIntegral.integral_mono_on_of_le_Ioo (CompleteMetricLattice.val_nonneg S')
    (intervalIntegrable_const (c := lengthMod Δ T T' - b * size δ)) (int_h ..) fun θ mem => by simp [hg, hf, zero θ mem, hδ]
  have second : 0 ≤ ∫ θ in val S'..1, g θ - b * f δ θ := intervalIntegral.integral_nonneg one fun θ _ => by
    refine sub_nonneg.2 (le_of_eq_of_le ?_ (thick _ (neg_le_iff_add_nonneg.1 (bounds θ).1) (add_le_of_nonpos_left (bounds θ).2)))
    simp only [hf, sup_add, sup_sub, hΔ, ← add_assoc, add_sub_cancel_right, neg_add_cancel, sub_self]
  have sum := add_le_add first second
  rw [intervalIntegral.integral_add_adjacent_intervals (int_h ..) (int_h ..),
    intervalIntegral.integral_sub (int_g ..) ((int_f ..).const_mul b), intervalIntegral.integral_const_mul, top_layer hδ half, total,
    intervalIntegral.integral_const, smul_eq_mul] at sum
  have super := relVal_sub_relVal_le (inf_le_right (a := G.tensor.lat Z G.o) (b := (G.tensor.right T).red Δ))
    (Sub.red_mono (le_sup_right (a := G.tensor.left S') (b := G.tensor.right T')) Δ)
  have whole : lengthMod Δ (G.tensor.right T) (G.tensor.right T') = lengthMod Δ T T' := by simp [G.right_eq]
  have part := G.tensor.lengthMod_right_sup deep.le S' T T'
  have distrib : G.tensor.lat Z G.o ⊓ (G.tensor.right T).red Δ ≤
      (G.tensor.left S ⊓ G.tensor.right T).red Δ ⊔ (G.tensor.left S' ⊔ G.tensor.right T').red Δ := by
    have := (G.tensor.swap.distributes_reduce deep (G.reduce deep S) (G.reduce deep S') T).inf_sup
    have : (G.tensor.right T).red Δ ⊓ (G.tensor.lat (S.red Δ) G.o ⊔ G.tensor.lat (S'.red Δ) G.o) =
      (G.tensor.right T).red Δ ⊓ G.tensor.lat (S.red Δ) G.o ⊔ (G.tensor.right T).red Δ ⊓ G.tensor.lat (S'.red Δ) G.o :=
      congrArg (·.1) this
    rw [inf_comm, hZ, G.tensor.sup_lat, this, ← G.tensor.red_left, ← G.tensor.red_left, G.tensor.red_inf deep.le, inf_comm]
    exact sup_le_sup_left (inf_le_of_right_le (Sub.red_mono le_sup_left _)) _
  have last := (relVal_mono distrib le_rfl).trans_eq (relVal_sup_eq_of_le le_rfl _)
  simp only [lengthMod, G.dim_eq] at *
  linarith

end LocalStep

end FontaineMazurTheory.Monodromy
