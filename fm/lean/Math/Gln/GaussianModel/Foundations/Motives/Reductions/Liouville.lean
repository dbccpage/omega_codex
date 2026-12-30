import Gln.GaussianModel.Foundations.Motives.Reductions.Basic
import Gln.GaussianModel.Foundations.CodesAndCurves.Symmetry.Liouville

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (locDist placesOver window PrimePlace)
open Integers.Symmetry (locLoss)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {H K η c : ℝ} {f g : L.Place → ℝ → ℝ}
  (D : PrimeDivisors L Nat.Primes)

def HasTotalLengthLeCost (H : ℝ) (f : L.Place → ℝ → ℝ) : Prop :=
  ∃ δ : L.Place → ℝ, Integrable δ ∧ 0 ≤ᵐ[volume] δ ∧ ∫ v, δ v ≤ H ∧ ∀ᵐ v, RegularPlace v → ∀ a > 0, a * f v a ≤ δ v

theorem integrable_div_ord {δ : L.Place → ℝ} (i : Integrable δ) (p) : Integrable (fun v => δ v / D.ord p v) (placesOver D p) := by
  rw [placesOver, integrable_withDensity_iff (measurable_order _).ennreal_ofReal (by simp)]
  refine (i.indicator (measurable_order (D.div p) (measurableSet_singleton 0).compl)).congr (.of_forall fun v => ?_)
  by_cases z : order (D.div p) v = 0 <;> simp [PrimeDivisors.ord, z, order_nonneg]

theorem sum_integral_div_ord_le {δ : L.Place → ℝ} (i : Integrable δ) (z : 0 ≤ᵐ[volume] δ) (S : Finset Nat.Primes) :
    ∑ p ∈ S, ∫ v, δ v / D.ord p v ∂placesOver D p ≤ ∫ v, δ v := by
  have j (p) : Integrable fun v => D.ord p v * (δ v / D.ord p v) := by
    simpa [order_nonneg, mul_comm] using (integrable_withDensity_iff (measurable_order _).ennreal_ofReal (by simp)).1 (integrable_div_ord D i p)
  simp only [Integers.integral_placesOver]
  rw [← integral_finsetSum _ fun p _ => j p]
  refine integral_mono_ae (integrable_finsetSum _ fun p _ => j p) i ?_
  filter_upwards [z, ae_all_iff.2 fun p => ae_hasOrder (D.div_nonneg p)] with v z o
  by_cases! e : ∃ p ∈ S, D.ord p v ≠ 0
  · obtain ⟨p, m, n⟩ := e
    rw [Finset.sum_eq_single_of_mem p m fun q _ k => ?_, mul_div_cancel₀ _ n]
    exact mul_eq_zero_of_left ((o q).unique (LiesOver.other ⟨(o p).2.lt_of_ne' n, o p⟩ k)) _
  · rwa [Finset.sum_eq_zero fun p m => by simp [e p m]]

namespace HasTotalLengthLeCost

theorem mono_ae (h : HasTotalLengthLeCost H f) (l : H ≤ K) (k : ∀ᵐ v, RegularPlace v → ∀ a > 0, g v a ≤ f v a) : HasTotalLengthLeCost K g :=
  let ⟨δ, i, z, b, h⟩ := h
  ⟨δ, i, z, b.trans l, by filter_upwards [h, k] with v h k r a p using (mul_le_mul_of_nonneg_left (k r a p) p.le).trans (h r a p)⟩

theorem mono (h : HasTotalLengthLeCost H f) (l : H ≤ K) (k : ∀ v, RegularPlace v → ∀ a > 0, g v a ≤ f v a) : HasTotalLengthLeCost K g := h.mono_ae l (.of_forall k)
theorem le (h : HasTotalLengthLeCost H f) (l : H ≤ K) : HasTotalLengthLeCost K f := h.mono l (by simp)
protected theorem zero : HasTotalLengthLeCost (L := L) 0 fun _ _ => 0 := ⟨0, by simp [EventuallyLE.rfl]⟩

protected theorem add : HasTotalLengthLeCost H f → HasTotalLengthLeCost K g → HasTotalLengthLeCost (H + K) fun v a => f v a + g v a := fun ⟨δ, i, z, b, h⟩ ⟨δ', i', z', b', h'⟩ =>
  ⟨δ + δ', i.add i', by filter_upwards [z, z'] with v using add_nonneg, integral_add' i i' ▸ add_le_add b b',
    by filter_upwards [h, h'] with v h h' r a p using mul_add a .. ▸ add_le_add (h r a p) (h' r a p)⟩

theorem const_mul (h : HasTotalLengthLeCost H f) (p : 0 ≤ c) : HasTotalLengthLeCost (c * H) fun v a => c * f v a :=
  let ⟨δ, i, z, b, h⟩ := h
  ⟨_, i.const_mul c, z.mono fun _ => mul_nonneg p, by rw [integral_const_mul]; gcongr,
    h.mono fun v h r a q => mul_left_comm c .. ▸ mul_le_mul_of_nonneg_left (h r a q) p⟩

protected theorem sum {α : Type*} {s : Finset α} {H : α → ℝ} {f : α → L.Place → ℝ → ℝ} (h : ∀ i ∈ s, HasTotalLengthLeCost (H i) (f i)) :
    HasTotalLengthLeCost (∑ i ∈ s, H i) fun v a => ∑ i ∈ s, f i v a := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem nonneg : HasTotalLengthLeCost H f → 0 ≤ H := fun ⟨_, _, z, b, _⟩ => (integral_nonneg_of_ae z).trans b

theorem exists_loss (h : HasTotalLengthLeCost H f) : ∃ δ : Nat.Primes → L.Place → ℝ, (∀ p, Integrable (δ p) (placesOver D p)) ∧ (∀ p, 0 ≤ᵐ[placesOver D p] δ p) ∧
    (∀ S, ∑ p ∈ S, ∫ v, δ p v ∂placesOver D p ≤ H) ∧ ∀ p, ∀ᵐ v ∂placesOver D p, ∀ Δ > 0, Δ * f v (Δ * D.ord p v) ≤ δ p v := by
  obtain ⟨δ, i, z, b, h⟩ := h
  refine ⟨_, integrable_div_ord D i, fun p => (Integers.placesOver_ac D p).ae_le (z.mono fun v z => div_nonneg z (order_nonneg ..)),
    fun S => (sum_integral_div_ord_le D i z S).trans b, fun p => ?_⟩
  filter_upwards [(Integers.placesOver_ac D p).ae_le h, ae_liesOver D p] with v h o Δ q
  rw [le_div_iff₀ o.pos, mul_right_comm]; exact h o.regular _ (mul_pos q o.pos)

variable (h : HasTotalLengthLeCost H f) {S : Finset Nat.Primes} {Δ : Nat.Primes → ℝ}
include h

theorem sum_integral_le (q : ∀ p ∈ S, 0 ≤ Δ p) : ∑ p ∈ S, Δ p * ∫ v, f v (Δ p * D.ord p v) ∂placesOver D p ≤ H := by
  obtain ⟨δ, i, z, b, h⟩ := h.exists_loss D
  refine (Finset.sum_le_sum fun p m => ?_).trans (b S)
  obtain e | q := (q p m).eq_or_lt
  · simpa [← e] using integral_nonneg_of_ae (z p)
  rw [← integral_const_mul]
  by_cases j : Integrable (fun v => Δ p * f v (Δ p * D.ord p v)) (placesOver D p)
  exacts [integral_mono_ae j (i p) ((h p).mono fun v h => h _ q), integral_undef j ▸ integral_nonneg_of_ae (z p)]

theorem integral_le (p) {Δ : ℝ} (q : 0 < Δ) : ∫ v, f v (Δ * D.ord p v) ∂placesOver D p ≤ H / Δ :=
  (le_div_iff₀' q).2 (by simpa using h.sum_integral_le D (S := {p}) (Δ := fun _ => Δ) fun _ _ => q.le)

theorem exists_bound : ∃ c : Nat.Primes → ℝ, 0 ≤ c ∧ (∀ S, ∑ p ∈ S, c p ≤ H) ∧
    ∀ p, ∀ Δ ≥ 0, ∀ η ≥ 0, Δ * η * (placesOver D p).real {v | ∃ Δ' ≥ Δ, η < f v (Δ' * D.ord p v)} ≤ c p := by
  obtain ⟨δ, i, z, b, h⟩ := h.exists_loss D
  refine ⟨_, fun p => integral_nonneg_of_ae (z p), b, fun p Δ q η e => ?_⟩
  obtain rfl | q := q.eq_or_lt
  · simpa using integral_nonneg_of_ae (z p)
  refine le_trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (by simp) (measure_mono_ae ?_)) (by positivity))
    (mul_meas_ge_le_integral_of_nonneg (z p) (i p) (Δ * η))
  filter_upwards [h p] with v h ⟨Δ', l, k⟩
  exact (mul_le_mul l k.le e (q.le.trans l)).trans (h _ (q.trans_le l))

theorem sum_measure_le (e : 0 < η) (q : ∀ p ∈ S, 0 ≤ Δ p) :
    ∑ p ∈ S, Δ p * (placesOver D p).real {v | ∃ Δ' ≥ Δ p, η < f v (Δ' * D.ord p v)} ≤ H / η := by
  obtain ⟨c, -, b, h⟩ := h.exists_bound D
  rw [le_div_iff₀ e, Finset.sum_mul]
  exact (Finset.sum_le_sum fun p m => mul_right_comm _ η _ ▸ h p _ (q p m) η e.le).trans (b S)

theorem measure_le (e : 0 < η) (p) {Δ : ℝ} (q : 0 < Δ) : (placesOver D p).real {v | ∃ Δ' ≥ Δ, η < f v (Δ' * D.ord p v)} ≤ H / η / Δ :=
  (le_div_iff₀' q).2 (by simpa using h.sum_measure_le D e (S := {p}) (Δ := fun _ => Δ) fun _ _ => q.le)

end HasTotalLengthLeCost

variable [Locals L] {F G : L.Sheaf ι} {X Y : L.Sub ι} {v : L.Place} {a : ℝ}

theorem cost_lengthBound_imAt_sub_imAt (l : F ≤ G) (s : sat G ≤ sat F) : HasTotalLengthLeCost (height F - height G) fun v a => rk (imAt v a G) - rk (imAt v a F) := by
  have c : sheafCorank G = sheafCorank F := by rw [sheafCorank, s.antisymm (sat.mono l), sheafCorank]
  have e : ∀ᵐ v : L.Place, ∀ a, lenTo G v a - lenTo F v a ≤ locLen F v - locLen G v := by
    filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v i j a
    rw [lenTo, lenTo, locLen, locLen, ← integral_sub i j, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    simpa [c] using setIntegral_mono_set (s := Ioc 0 a) (i.sub j) (.of_forall fun b => by simpa [c] using tail_anti l v b) (.of_forall Ioc_subset_Ioi_self)
  refine ⟨_, (integrable_locLen F).sub (integrable_locLen G), e.mono fun v h => by simpa using h 0, ?_,
    e.mono fun v h r a p => by simpa [mul_sub, r.rk_imAt p] using h a⟩
  rw [integral_sub' (integrable_locLen F) (integrable_locLen G), integral_locLen, integral_locLen]; linarith [hiddenLength_anti l s]

theorem cost_lengthBound_sat_sub_imAt (F : L.Sheaf ι) : HasTotalLengthLeCost (height F - ht (sat F)) fun v a => rk (sat F) - rk (imAt v a F) := by
  simpa using cost_lengthBound_imAt_sub_imAt (le_sheaf_sat F) (by simp)

theorem cost_lengthBound_excess_imAt (s : sat F ≤ sat G) : HasTotalLengthLeCost (len F G) fun v a => exc (imAt v a F) (imAt v a G) := by
  simpa [exc, len] using cost_lengthBound_imAt_sub_imAt (le_sup_right (a := F) (b := G)) (by simpa)

theorem cost_lengthBound_map (f : Mat ι κ) (x : Bdl X) : HasTotalLengthLeCost (ht X - ht (X ⊓ ker f) - ht (X.map f)) fun v a => rk (X.map f) - rk ((redAt v a X).map f) := by
  simpa [x, height_map_sheaf] using cost_lengthBound_sat_sub_imAt ((sheaf X).map f)

theorem cost_lengthBound_sup (x : Bdl X) (y : Bdl Y) :
    HasTotalLengthLeCost (ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y)) fun v a => rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y) := by
  simpa [x, y, height_sheaf_sup] using cost_lengthBound_sat_sub_imAt (sheaf X ⊔ sheaf Y)

theorem rk_redAt_inf_sub (X Y : L.Sub ι) : rk (redAt v a X ⊓ redAt v a Y) - rk (X ⊓ Y) = rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y) := by
  simp only [rk_inf_eq_dist, rk_sup_eq_dist, Spec.rk_eq]; ring

theorem cost_lengthBound_inf (x : Bdl X) (y : Bdl Y) :
    HasTotalLengthLeCost (ht X + ht Y - ht (X ⊓ Y) - ht (X ⊔ Y)) fun v a => rk (redAt v a X ⊓ redAt v a Y) - rk (X ⊓ Y) := by
  simpa only [rk_redAt_inf_sub] using cost_lengthBound_sup x y

theorem RegularPlace.locLoss_eq (r : RegularPlace v) (p : 0 < a) (X Y : L.Sub ι) : locLoss v a X Y = 2 * (rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y)) := by
  simp only [locLoss, r.locDist_eq p, rk_sup_eq_dist, Spec.rk_eq]; ring

theorem cost_lengthBound_locDist (x : Bdl X) (y : Bdl Y) : HasTotalLengthLeCost (2 * (ht X + ht Y)) fun v a => dist X Y - locDist v a X Y :=
  ((cost_lengthBound_sup x y).const_mul zero_le_two).mono (by linarith [ht_nonneg (Bdl.inf x y), ht_nonneg (Bdl.sup x y)]) fun _ r _ p => (r.locLoss_eq p X Y).le

theorem dist_sup_redAt (Z Z') (X Y : L.Sub ι) : dist (Z ⊔ Z') (redAt v a (X ⊔ Y)) ≤
    dist Z (redAt v a X) + dist Z' (redAt v a Y) + (rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y)) :=
  (dist_triangle ..).trans (add_le_add (dist_sup_sup ..) (by rw [dist_of_le (Lax.sup_le ..), Spec.rk_eq]))

theorem dist_inf_redAt (Z Z') (X Y : L.Sub ι) : dist (Z ⊓ Z') (redAt v a (X ⊓ Y)) ≤
    dist Z (redAt v a X) + dist Z' (redAt v a Y) + (rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y)) :=
  (dist_triangle ..).trans (add_le_add (dist_inf_inf ..) (by rw [dist_comm, dist_of_le (Lax.inf_le ..), Spec.rk_eq, rk_redAt_inf_sub]))

structure Tracks (H : ℝ) (X : L.Sub ι) (Z : ∀ (v : L.Place) a, (Loc v a).Sub ι) : Prop where
  bdl : Bdl X
  sharp : HasTotalLengthLeCost (H - ht X) fun v a => dist (Z v a) (redAt v a X)

namespace Tracks
variable {Z Z' : ∀ (v : L.Place) a, (Loc v a).Sub ι}

theorem hasTotalLengthLeCost_dist_of_tracks (h : Tracks H X Z) : HasTotalLengthLeCost H fun v a => dist (Z v a) (redAt v a X) := h.2.le (sub_le_self _ (ht_nonneg h.1))
theorem le (h : Tracks H X Z) (l : H ≤ K) : Tracks K X Z := ⟨h.1, h.2.le (by simpa)⟩
theorem leaf (x : Bdl X) : Tracks (ht X) X fun v a => redAt v a X := ⟨x, by simpa using HasTotalLengthLeCost.zero⟩

theorem sheaf (F : L.Sheaf ι) : Tracks (height F) (sat F) fun v a => imAt v a F :=
  ⟨by simp, (cost_lengthBound_sat_sub_imAt F).mono le_rfl fun v _ a _ => by rw [dist_of_le (imAt_le_redAt (v := v) (a := a) (F := F) le_rfl), Spec.rk_eq]⟩

theorem sup (h : Tracks H X Z) (k : Tracks K Y Z') : Tracks (H + K) (X ⊔ Y) fun v a => Z v a ⊔ Z' v a :=
  ⟨Bdl.sup h.1 k.1, ((h.2.add k.2).add (cost_lengthBound_sup h.1 k.1)).mono (by linarith [ht_nonneg (Bdl.inf h.1 k.1)]) fun _ _ _ _ => dist_sup_redAt ..⟩

theorem inf (h : Tracks H X Z) (k : Tracks K Y Z') : Tracks (H + K) (X ⊓ Y) fun v a => Z v a ⊓ Z' v a :=
  ⟨Bdl.inf h.1 k.1, ((h.2.add k.2).add (cost_lengthBound_sup h.1 k.1)).mono (by linarith [ht_nonneg (Bdl.sup h.1 k.1)]) fun _ _ _ _ => dist_inf_redAt ..⟩

theorem map (h : Tracks H X Z) (f : Mat ι κ) : Tracks H (X.map f) fun v a => (Z v a).map f :=
  ⟨Bdl.map h.1, (h.2.add (cost_lengthBound_map f h.1)).mono (by linarith [ht_nonneg (Bdl.inf h.1 (Bdl.comap (f := f) Bdl.bot))]) fun v _ a _ =>
    (dist_triangle ..).trans (add_le_add (dist_map_le ..) (by rw [dist_of_le (Lax.map_le ..), Spec.rk_eq]))⟩

theorem prod {Y : L.Sub κ} {Z'} (h : Tracks H X Z) (k : Tracks K Y Z') : Tracks (H + K) (X.prod Y) fun v a => (Z v a).prod (Z' v a) :=
  ⟨Bdl.prod h.1 k.1, (h.2.add k.2).mono (by linarith [ht_prod h.1 k.1]) (by simp)⟩

theorem comap (h : Tracks H X Z) (f : Mat κ ι) : Tracks H (X.comap f) fun v a => (Z v a).comap f := by
  have n : Neutral (Lin.Sub.map f ⊤ : L.Sub ι) := by in_class
  have e := height_comap f (Sheaf.sheaf X); have x := h.1
  rw [← sheaf_comap f x, height_sheaf (Bdl.comap x), height_sheaf x] at e
  refine ⟨Bdl.comap x, (h.2.add (cost_lengthBound_sat_sub_imAt (.map f ⊤ ⊔ Sheaf.sheaf X))).mono (by linarith [ht_nonneg (isBundle_sat (.map f ⊤ ⊔ Sheaf.sheaf X))])
    fun v _ a _ => (dist_triangle ..).trans (add_le_add (dist_comap_le ..) ?_)⟩
  rw [dist_comm, dist_of_le (Lax.comap_le ..)]; simp [rk_comap, exc, x]

variable {α : Type*} {s : Finset α} {H : α → ℝ} {X : α → L.Sub ι} {Z : α → ∀ (v : L.Place) a, (Loc v a).Sub ι} (h : ∀ i ∈ s, Tracks (H i) (X i) (Z i))
include h

theorem finsetSup : Tracks (∑ i ∈ s, H i) (s.sup X) fun v a => s.sup (Z · v a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using leaf (Bdl.bot (L := L) (ι := ι))
  | cons i s _ ih => simpa only [Finset.sum_cons, Finset.sup_cons] using (h i (by simp)).sup (ih fun j m => h j (by simp [m]))

theorem finsetInf : Tracks (∑ i ∈ s, H i) (s.inf X) fun v a => s.inf (Z · v a) := by
  induction s using Finset.cons_induction with
  | empty => simpa [ht_top] using leaf (Bdl.top (L := L) (ι := ι))
  | cons i s _ ih => simpa only [Finset.sum_cons, Finset.inf_cons] using (h i (by simp)).inf (ih fun j m => h j (by simp [m]))

end Tracks
end GaussianFoundations.Motives
