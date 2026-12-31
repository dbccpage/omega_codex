import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.NearbyTilts
import Gln.GaussianModel.Foundations.LargeExtensions.Splitting.FreeObjectsToBundles

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub MeasureTheory
variable {L : Lin} [Tensor L] {ι κ α β : Type} [Finite ι] [Finite κ] {ε : ℝ} {P : Class L}
  (dense : ∀ (ι : Type) [Finite ι], Dense {X : L.Sub ι | P X}) (copy : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X))

include dense copy in
theorem exists_near_off {A : Set Site} (c : A.Countable) (e : 0 < ε) {t : Tilt (L.Sub ι)} (o : t.All (On Aᶜ).Mem) :
    ∃ f, (t.map f).All (fun X => P X ∧ On Aᶜ X) ∧ t.All fun Z => dist (f Z) Z ≤ ε := by
  have (Z : L.Sub ι) (o : On Aᶜ Z) : ∃ X, (P X ∧ On Aᶜ X) ∧ dist X Z ≤ ε := by
    obtain ⟨S, l, s, z⟩ := On.exists_countable o
    obtain ⟨X, x, d⟩ := Metric.mem_closure_iff.1 (dense ι Z) ε e
    obtain ⟨T, t, k, on⟩ := exists_on_union S X
    obtain ⟨g, f, k⟩ := exists_copy s t c k
    exact ⟨_, ⟨copy g x, On.mono (On.copy on f) (Set.union_subset l k.subset_compl_left)⟩, by rw [← On.fixed z f, Emb.dist_eq, dist_comm]; exact d.le⟩
  choose! f h k using this
  exact ⟨f, t.all_map.2 (o.imp h), o.imp k⟩

variable [Degrees L] [Complete L] (D : ι → L.Div) (E : κ → L.Div)

def Tilt.predictedH0 (t : Tilt (L.Sub ι)) (t' : Tilt (L.Sub κ)) (w : ℝ) : ℝ := ∫ x, t'.h0 E (x + w) ∂t.law D

theorem Tilt.predictedH0_comm (t t' w) : predictedH0 D E t t' w = predictedH0 E D t' t w :=
  (HarderNarasimhanLattice.integral_h0 whole whole w).trans (by rw [Measure.conv_comm]; exact (HarderNarasimhanLattice.integral_h0 whole whole w).symm)

theorem Tilt.predictedH0_le (t) {t' : Tilt β} {f g : β → L.Sub κ} (h : t'.All fun Z => dist (f Z) (g Z) ≤ ε) (w) :
    predictedH0 D E t (t'.map f) w ≤ predictedH0 D E t (t'.map g) w + Nat.card ι * (t'.weight * ε) := by
  have i (t' : Tilt _) := HarderNarasimhanLattice.integrable_h0 (S := t.hn D) (T := t'.hn E) whole whole w
  simpa [predictedH0, integral_add (i _) (integrable_const _), HarderNarasimhanLattice.law_univ _ whole] using integral_mono (i _) ((i _).add (integrable_const _)) fun x => h0_le_add E h (x + w)

omit [Complete L] in
theorem Tilt.h0_tens_le {t : Tilt α} {t' : Tilt β} {f g : α → L.Sub ι} {f' g' : β → L.Sub κ} (h : t.All fun Z => dist (f Z) (g Z) ≤ ε)
    (k : t'.All fun Z => dist (f' Z) (g' Z) ≤ ε) (F w) : ((t.map f).tens (t'.map f')).h0 F w ≤
      ((t.map g).tens (t'.map g')).h0 F w + t.weight * (Nat.card κ * ε) + t'.weight * (Nat.card ι * ε) := Tilt.h0_le _ _ fun X x => by
  have e Y Z : |rk (X ⊓ Y) - rk (X ⊓ Z)| ≤ dist Y Z := (abs_rk_sub_le ..).trans (by simpa using dist_inf_inf X Y X Z)
  have p := (h.imp fun Z d => (e ((f Z).left κ) ((g Z).left κ)).trans (by simp; gcongr : _ ≤ Nat.card κ * ε)).abs_sub_le
  have q := (k.imp fun Z d => (e ((f' Z).right ι) ((g' Z).right ι)).trans (by simp; gcongr : _ ≤ Nat.card ι * ε)).abs_sub_le
  have := ((t.map g).tens (t'.map g')).le_h0 F x w
  generalize Tilt.h0 _ F w = m at this
  simp only [Tilt.deg, Tilt.tens, sum_append, sum_map] at this ⊢; linarith [le_of_abs_le p, le_of_abs_le q]

include dense copy in
theorem c4_of_dense (H : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (D E) ⦃S : Set Site⦄ ⦃t : Tilt (L.Sub ι)⦄ ⦃t' : Tilt (L.Sub κ)⦄,
    t.All (fun X => P X ∧ On S X) → t'.All (fun X => P X ∧ On Sᶜ X) → t.Adds t' D E) : C4 L := by
  refine FreeC4.c4 <| freeC4_iff.2 fun ι κ _ _ D E S t t' o o' => adds_of_h0 whole whole whole 0 fun w => eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨δ, p, q⟩ := exists_pos_mul_lt e (2 * (t.weight * Nat.card κ + t'.weight * Nat.card ι))
  obtain ⟨R, r, y⟩ := Site.exists_large (t'.all eventually_on).eventually
  obtain ⟨f, a, d⟩ := exists_near_off dense copy (A := R ∩ Sᶜ) (r.mono Set.inter_subset_left) p (o.imp fun _ z => On.mono z (by grind))
  obtain ⟨A, c, x⟩ := Site.exists_large ((t.map f).all eventually_on).eventually
  obtain ⟨g, b, d'⟩ := exists_near_off dense copy (A := A ∩ (R ∩ Sᶜ)ᶜ) (c.mono Set.inter_subset_left) p
    ((y.and o').imp fun _ z => On.mono (On.inter z.1 z.2) (by grind))
  have k := (H D E ((a.and x).imp fun _ z => ⟨z.1.1, On.inter z.2 z.1.2⟩) b).h0_eq w
  have s := d.imp fun _ => (dist_comm ..).trans_le; have s' := d'.imp fun _ => (dist_comm ..).trans_le
  have u := Tilt.h0_tens_le d d' (fun p => D p.1 + E p.2) w; have u' := Tilt.h0_tens_le s s' (fun p => D p.1 + E p.2) w
  have v := t.predictedH0_le D E d' w; have v' := t.predictedH0_le D E s' w
  have z := (t'.map g).predictedH0_le E D d w; have z' := (t'.map g).predictedH0_le E D s w
  simp only [Tilt.map_id, Tilt.predictedH0_comm E D] at u u' v v' z z'
  unfold Tilt.predictedH0 at *
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end GaussianFoundations.Splitting
