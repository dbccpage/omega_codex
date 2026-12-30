import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
open Integers (locDist placesOver window PrimePlace most likely primesIn SubspaceFamilyCondition)
open Integers.Symmetry (locLoss depth)
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {H η c : ℝ} {f g : L.Place → ℝ → ℝ}
  (D : PrimeDivisors L Nat.Primes)

def Typical (f : L.Place → ℝ → ℝ) : Prop := ∀ ε > 0, ∃ H, HasTotalLengthLeCost H fun v a => f v a - ε

theorem HasTotalLengthLeCost.typical (h : HasTotalLengthLeCost H f) : Typical f := fun _ p => ⟨H, h.mono le_rfl fun _ _ _ _ => sub_le_self _ p.le⟩

namespace Typical

theorem of_approx (h : ∀ ε > 0, ∃ g, Typical g ∧ ∀ v, RegularPlace v → ∀ a > 0, f v a ≤ g v a + ε) : Typical f := fun _ p =>
  let ⟨_, t, l⟩ := h _ (half_pos p); (t _ (half_pos p)).imp fun _ c => c.mono le_rfl fun v r a p => by linarith [l v r a p]

theorem mono (h : Typical f) (l : ∀ v, RegularPlace v → ∀ a > 0, g v a ≤ f v a) : Typical g :=
  of_approx fun _ e => ⟨f, h, fun v r a p => by linarith [l v r a p]⟩

protected theorem add (h : Typical f) (k : Typical g) : Typical fun v a => f v a + g v a := fun _ p =>
  let ⟨_, h⟩ := h _ (half_pos p); let ⟨_, k⟩ := k _ (half_pos p); ⟨_, (h.add k).mono le_rfl fun _ _ _ _ => by linarith⟩

theorem const_mul (h : Typical f) (q : 0 ≤ c) : Typical fun v a => c * f v a := by
  obtain rfl | q := q.eq_or_lt
  · simpa using HasTotalLengthLeCost.zero.typical
  exact fun ε p => let ⟨_, h⟩ := h _ (div_pos p q); ⟨_, (h.const_mul q.le).mono le_rfl (by simp [mul_sub, mul_div_cancel₀ _ q.ne'])⟩

protected theorem sum {α : Type*} {s : Finset α} {f : α → L.Place → ℝ → ℝ} (h : ∀ i ∈ s, Typical (f i)) : Typical fun v a => ∑ i ∈ s, f i v a := by
  induction s using Finset.cons_induction with
  | empty => exact HasTotalLengthLeCost.zero.typical
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i (by simp)).add (ih fun j m => h j (by simp [m]))

variable (h : Typical f) (e : 0 < η)
include h e

theorem exists_summable : ∃ c : Nat.Primes → ℝ, 0 ≤ c ∧ Summable c ∧
    ∀ p, ∀ Δ > 0, placesOver D p {v | ∃ Δ' ≥ Δ, η < f v (Δ' * D.ord p v)} ≤ .ofReal (c p / Δ) := by
  have e' := half_pos e
  obtain ⟨H, h⟩ := h _ e'
  obtain ⟨c, z, b, h⟩ := h.exists_bound D
  refine ⟨_, fun p => div_nonneg (z p) e'.le, (summable_of_sum_le z b).div_const (η / 2), fun p Δ q => ?_⟩
  rw [← ofReal_measureReal, div_div, mul_comm]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).2 (by simpa only [lt_sub_iff_add_lt, add_halves] using h p Δ q.le _ e'.le))

theorem eventually_measure_le {ε : ℝ} (q : 0 < ε) : ∀ᶠ Δ in atTop, ∀ p, placesOver D p {v | ∃ Δ' ≥ Δ, η < f v (Δ' * D.ord p v)} ≤ .ofReal ε := by
  obtain ⟨c, z, s, h⟩ := h.exists_summable D e
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((∑' p, c p) / ε)] with Δ k l p
  exact (h p Δ k).trans (ENNReal.ofReal_le_ofReal ((div_le_iff₀' k).2 ((s.le_tsum p fun _ _ => z _).trans ((div_le_iff₀ q).1 l))))

theorem likely {Δ : ℝ} (q : 0 < Δ) : ∀ᶠ x in likely D, ∀ Δ' ≥ Δ, f x.2 (Δ' * D.ord x.1 x.2) ≤ η := by
  obtain ⟨c, -, s, h⟩ := h.exists_summable D e
  exact Integers.likely_iff.2 (tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal (s.tendsto_cofinite_zero.div_const Δ))
    fun p => le_trans (by simp) (h p Δ q))

theorem most {t : ℝ} (q : 0 < t) : ∀ᶠ x in most D, ∀ a ≥ t * depth D x, f x.2 a ≤ η := by
  obtain ⟨c, z, s, h⟩ := h.exists_summable D e
  suffices ∀ᶠ x in Integers.most D, ∀ Δ ≥ t * (Real.log x.1 / x.1), f x.2 (Δ * D.ord x.1 x.2) ≤ η by
    filter_upwards [this, Integers.most_le_likely Integers.likely_order_pos] with x h (p : 0 < D.ord x.1 x.2) a l
    simpa [p.ne'] using h (a / D.ord x.1 x.2) ((le_div_iff₀ p).2 (by rwa [mul_assoc]))
  refine Integers.most_iff.1 fun ℓ => ?_
  have : Tendsto (fun P => ∑ p ∈ primesIn ℓ P, c p / t) atTop (𝓝 0) := fun U u =>
    let ⟨S, h⟩ := (s.div_const t).vanishing u
    (Integers.eventually_primesIn S.eventually_cofinite_notMem ℓ).mono fun _ m => h _ (Finset.disjoint_left.2 m)
  refine tendsto_nhds_bot_mono' (by simpa using ENNReal.tendsto_ofReal this) fun P => ?_
  rw [Integers.window_apply, ENNReal.ofReal_sum_of_nonneg fun p _ => div_nonneg (z p) q.le]
  refine Finset.sum_le_sum fun p _ => ?_
  have w := Integers.weight_pos p
  refine (mul_le_mul_right (le_trans (by simp) (h p _ (mul_pos q w))) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul w.le, ← div_div, mul_div_cancel₀ _ w.ne']

end Typical

variable [Locals L] {X Y : L.Sub ι}

theorem typical_locDist (X Y : L.Sub ι) : Typical fun v a => dist X Y - locDist v a X Y := .of_approx fun ε p => by
  obtain ⟨A, x, d⟩ := Degrees.dense.exists_dist_lt X (ε := ε / 4) (by positivity)
  obtain ⟨B, y, d'⟩ := Degrees.dense.exists_dist_lt Y (ε := ε / 4) (by positivity)
  exact ⟨_, (cost_lengthBound_locDist x y).typical, fun v _ a _ => by linarith [Integers.locDist_le_add v a A B X Y, dist_triangle4 X A B Y, dist_comm X A, dist_comm Y B]⟩

theorem typical_sup (X Y : L.Sub ι) : Typical fun v a => rk (X ⊔ Y) - rk (redAt v a X ⊔ redAt v a Y) :=
  (typical_locDist X Y).mono fun v r a p => by
    change _ ≤ locLoss v a X Y; linarith [r.locLoss_eq p X Y, Integers.Symmetry.locLoss_nonneg v a X Y]

theorem rk_map_sub_eq (v a) (f : Mat ι κ) (X : L.Sub ι) :
    rk (X.map f) - rk ((redAt v a X).map f) = rk (X ⊔ ker f) - rk (redAt v a X ⊔ redAt v a (ker f)) := by
  rw [← rk_redAt_inf_sub, redAt_comap f Neutral.bot, Lax.map_bot]; linarith [rk_exact f X, rk_exact f (redAt v a X), (redAt v a).rk_eq X]

def Follows (X : L.Sub ι) (Z : ∀ (v : L.Place) a, (Loc v a).Sub ι) : Prop := Typical fun v a => dist (Z v a) (redAt v a X)

namespace Follows
variable {Z Z' : ∀ (v : L.Place) a, (Loc v a).Sub ι}

theorem _root_.GaussianFoundations.Motives.Tracks.follows (h : Tracks H X Z) : Follows X Z := h.hasTotalLengthLeCost_dist_of_tracks.typical
theorem leaf (X : L.Sub ι) : Follows X fun v a => redAt v a X := by simpa [Follows] using HasTotalLengthLeCost.zero.typical

theorem sup (h : Follows X Z) (k : Follows Y Z') : Follows (X ⊔ Y) fun v a => Z v a ⊔ Z' v a :=
  ((h.add k).add (typical_sup X Y)).mono fun _ _ _ _ => dist_sup_redAt ..

theorem inf (h : Follows X Z) (k : Follows Y Z') : Follows (X ⊓ Y) fun v a => Z v a ⊓ Z' v a :=
  ((h.add k).add (typical_sup X Y)).mono fun _ _ _ _ => dist_inf_redAt ..

theorem map (h : Follows X Z) (f : Mat ι κ) : Follows (X.map f) fun v a => (Z v a).map f :=
  (h.add (typical_sup X (ker f))).mono fun _ _ _ _ =>
    (dist_triangle ..).trans (add_le_add (dist_map_le ..) (by rw [dist_of_le (Lax.map_le ..), Spec.rk_eq, rk_map_sub_eq]))

theorem prod {Y : L.Sub κ} {Z'} (h : Follows X Z) (k : Follows Y Z') : Follows (X.prod Y) fun v a => (Z v a).prod (Z' v a) := (h.add k).mono (by simp)

variable {α : Type*} {s : Finset α} {X : α → L.Sub ι} {Z : α → ∀ (v : L.Place) a, (Loc v a).Sub ι} (h : ∀ i ∈ s, Follows (X i) (Z i))
include h

theorem finsetSup : Follows (s.sup X) fun v a => s.sup (Z · v a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using leaf (⊥ : L.Sub ι)
  | cons i s _ ih => simpa only [Finset.sup_cons] using (h i (by simp)).sup (ih fun j m => h j (by simp [m]))

theorem finsetInf : Follows (s.inf X) fun v a => s.inf (Z · v a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using leaf (⊤ : L.Sub ι)
  | cons i s _ ih => simpa only [Finset.inf_cons] using (h i (by simp)).inf (ih fun j m => h j (by simp [m]))

end Follows

theorem tendsto_sup_low {Z : Flow} {A B : Z → L.Sub ι} (a : UniformContinuous A) (b : UniformContinuous B) (ca : SubspaceFamilyCondition A) (cb : SubspaceFamilyCondition B)
    (θ : Integers.Classes D Z) {h : ℝ} (p : 0 < h) (z) : Tendsto (fun x => let u := z * (θ.cls x)⁻¹
      rk (A u ⊔ B u) - rk (redAt x.2 (h * depth D x) (A u) ⊔ redAt x.2 (h * depth D x) (B u))) (most D) (𝓝 0) := by
  have u : UniformContinuous fun z => (A z).prod (B z) := by
    rw [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero] at a b ⊢; simpa using a.add b
  have c : SubspaceFamilyCondition fun z => (A z).prod (B z) := fun ε e => by
    obtain ⟨C, h⟩ := ca _ (half_pos e); obtain ⟨C', h'⟩ := cb _ (half_pos e)
    refine ⟨C + C', fun z => ?_⟩
    obtain ⟨X, x, d, l⟩ := h z; obtain ⟨Y, y, d', l'⟩ := h' z
    exact ⟨_, Bdl.prod x y, by rw [dist_prod]; linarith, by linarith [ht_prod x y]⟩
  refine (zero_div (2 : ℝ) ▸ (Integers.Symmetry.tendsto_loss_low D (K := Lin.Sub.ker (Mat.fst + Mat.snd : Mat (ι ⊕ ι) ι)) u c p (by in_class) θ z).div_const 2).congr' ?_
  filter_upwards [Integers.most_le_likely (Integers.likely_of_ae (Q := fun x => LiesOver D x.1 x.2) (.of_forall (ae_liesOver D))),
    Integers.Symmetry.most_depth_pos D] with x (o : LiesOver D x.1 x.2) q
  rw [o.regular.locLoss_eq (mul_pos p q), ← rk_map_sub_eq]; simp [← Lin.Sub.sup_eq_map]

end GaussianFoundations.Motives
