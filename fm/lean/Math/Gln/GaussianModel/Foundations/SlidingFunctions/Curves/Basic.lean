import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Defs
import Gln.GaussianModel.Foundations.Motives.Reductions.Curve
import Gln.GaussianModel.Foundations.Motives.Reductions.Basic
import Gln.GaussianModel.Foundations.Motives.Crossings.ProfileOrders

noncomputable section
namespace GaussianFoundations
open Motives
open Filter Topology MeasureTheory Set Places Graphs Rules Crossings
open Integers (placesOver locDist log_prime_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Motives.Curve D Z} {p : Nat.Primes} {v : L.Place}
  {w : ℕ} {χ φ α : Z → ℝ} {a : ℝ}

theorem SlidingFunctions.Curves.excTo_eq_locDist (X Y : L.Sub Unit) (v) (n : 0 ≤ a) : excessUpToDepth X Y v a = a * (locDist v a X Y + rk X - rk Y) / 2 := by
  obtain rfl | p := n.eq_or_lt; · simp
  have e := excessUpToDepth_mul X Y v p 1
  change _ = a * ∫ t in Ioc 0 1, (Integers.sumRk v (a * t) X Y - rk Y) at e
  simp only [mul_one, mul_comm a, ← intervalIntegral.integral_of_le zero_le_one] at e
  rw [intervalIntegral.integral_sub (Integers.integrable_sumRk ..) (by simp), ← Integers.locRk] at e
  rw [Integers.locDist_eq, show excessUpToDepth X Y v a = (Integers.locRk v a X Y - rk Y) * a by simpa using e]; ring

theorem SlidingFunctions.Curves.masses (o : IsOpenProfile φ) (o' : IsOpenProfile α) (m : mass (φ ⊔ α) < a) : mass φ < a ∧ mass α < a :=
  ⟨(mass_mono o.profile (o.sup o').profile le_sup_left).trans_lt m, (mass_mono o'.profile (o.sup o').profile le_sup_right).trans_lt m⟩

namespace Motives.Curve
open SlidingFunctions.Curves

def _root_.GaussianFoundations.Motives.FullCurve.moved (C : FullCurve D Z) (g : Equiv.Perm Site) : FullCurve D Z where
  toCurve := C.copy g
  energy_clopen := C.energy_clopen
  one_class := C.one_class
  crossing_all := by simpa [ReductionLE] using C.crossing_all
  chain_all p k w n := by
    obtain ⟨T, a, b, c, d⟩ := C.chain_all p k w n
    exact ⟨fun a => perm g (T a), fun _ _ l => (perm g).mono (a l), by simpa using b, by simpa using c, by simpa [ReductionLE] using d⟩
  apart_all p k := (C.apart_all p k).mono fun v h w ξ φ ψ a b c d e => by
    simp only [copy_K, val_perm, ← Hom.map_sup, h w ξ φ ψ a b c d e, Lax.map_top]

@[simp] theorem _root_.GaussianFoundations.Motives.FullCurve.moved_toCurve (C : FullCurve D Z) (g) : (C.moved g).toCurve = C.copy g := rfl

namespace SharpAt
variable (h : C.SharpAt p v)
include h

theorem copy (g) : (C.copy g).SharpAt p v where
  ord_pos := h.ord_pos
  period k o m := by simp only [copy_K, copy_frob, val_perm, h.period k o m]
  crossing k o o' m n l := by simpa [ReductionLE] using h.crossing k o o' m n l
  excAt_zero o o' m m' := by simp only [copy_K, excAt_move, h.excAt_zero o o' m m', exc, val_perm, ← Hom.map_sup, Emb.rk_eq]
  twist := by simpa only [copy_K, excAt_move] using @h.twist
  length := by simpa only [copy_K, copy_frob, excessUpToDepth, excAt_move] using @h.length

variable (o : IsOpenProfile φ) (o' : IsOpenProfile α)
include o o'

theorem locDist_add (x : IsOpenProfile χ) (m : mass χ + mass (φ ⊔ α) < w) (n : 0 < a) :
    locDist v a (C.K w (χ + φ)) (C.K w (χ + α)) = locDist v a (C.K w φ) (C.K w α) := by
  have l : mass (φ ⊔ α) < w := by linarith [mass_nonneg x.profile]
  have e : excessUpToDepth (C.K w (χ + φ)) (C.K w (χ + α)) v a = excessUpToDepth (C.K w φ) (C.K w α) v a := integral_congr_ae (.of_forall fun b =>
    mul_left_cancel₀ ((mass_nonneg (o.sup o').profile).trans_lt l).ne' (h.twist x o o' m l b))
  have k := masses o o' (lt_sub_iff_add_lt'.2 m)
  have s := mass_add x.profile o.profile; have s' := mass_add x.profile o'.profile
  rw [excTo_eq_locDist _ _ _ n.le, excTo_eq_locDist _ _ _ n.le, C.rk_K (x.add o) (by linarith), C.rk_K (x.add o') (by linarith),
    C.rk_K o (masses o o' l).1, C.rk_K o' (masses o o' l).2, s, s'] at e
  exact mul_left_cancel₀ n.ne' (by linear_combination 2 * e)

variable (m : mass (φ ⊔ α) < w)
include m

theorem eventually_length (c : Continuous φ) (c' : Continuous α) (s : ∀ k ≠ (1 : ℤ), ∀ z ∈ tsupport φ, z * C.frob (p, v) ^ k ∉ tsupport α) :
    ∀ᶠ a in atTop, a * mass α - w * excessUpToDepth (C.K w φ) (C.K w α) v a = Real.log p * D.ord p v * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v)) := by
  obtain ⟨b, le⟩ := o'.bdd
  obtain ⟨d, le'⟩ := (o.compact.image (f := fun z => Z.exp z * (φ z + b)) (Z.continuous_exp.mul (by fun_prop))).bddAbove
  have pos := mul_pos (log_prime_pos p) h.ord_pos
  filter_upwards [(tendsto_id.atTop_div_const pos).eventually ((eventually_ge_atTop 0).and (eventually_gt_atTop d))] with a l
  have := h.length o o' c c' m s l.1 fun z i y => lt_of_le_of_lt (le_trans (by have := Z.exp_pos z; dsimp; gcongr; exact le ⟨y, rfl⟩) (le' ⟨z, i, rfl⟩)) l.2
  rwa [mul_assoc _ (Real.log p), id, div_mul_cancel₀ _ pos.ne'] at this

theorem length_le (s : ∀ k ≠ (1 : ℤ), ∀ z, 0 < φ z → α (z * C.frob (p, v) ^ k) = 0) (n : 0 ≤ a) :
    a * mass α - w * excessUpToDepth (C.K w φ) (C.K w α) v a ≤ Real.log p * D.ord p v * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v)) := by
  have seq {ψ : Z → ℝ} (o : IsOpenProfile ψ) (m : mass ψ < w) : ∃ f : ℕ → Z → ℝ, (∀ n, Within (f n) ψ) ∧
      Tendsto (fun n => mass (f n)) atTop (𝓝 (mass ψ)) ∧ Tendsto (fun n => C.K w (f n)) atTop (𝓝 (C.K w ψ)) := by
    obtain ⟨f, mono, i, t⟩ := o.exists_seq
    have t : Tendsto (fun n => mass (f n)) atTop (𝓝 (mass ψ)) := integral_tendsto_of_tendsto_of_monotone (fun n => (i n).profile.integrable)
      o.profile.integrable (.of_forall fun z _ _ l => mono l z) (.of_forall t)
    refine ⟨f, i, t, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    simpa [dist_comm _ (C.K w ψ), C.dist_K_of_le (i _).isOpen o m ((i _).le o)] using (t.const_sub (mass ψ)).div_const w
  obtain ⟨f, i, -, t⟩ := seq o (masses o o' m).1
  obtain ⟨g, j, tm, t'⟩ := seq o' (masses o o' m).2
  refine le_of_tendsto' ((tm.const_mul a).sub ((((continuous_excessUpToDepth continuous_fst continuous_snd (continuous_const (y := a)) v).tendsto _).comp
    (t.prodMk_nhds t')).const_mul (w : ℝ))) fun k => ?_
  have m' : mass (f k ⊔ g k) < w := (mass_mono ((i k).isOpen.sup (j k).isOpen).profile (o.sup o').profile (sup_le_sup ((i k).le o) ((j k).le o'))).trans_lt m
  obtain ⟨b, e, l⟩ := ((h.eventually_length (i k).isOpen (j k).isOpen m' (i k).continuous (j k).continuous fun r ne z x y =>
    (((j k).profile.nonneg _).trans_lt ((j k).lt _ y)).ne' (s r ne z (((i k).profile.nonneg _).trans_lt ((i k).lt _ x)))).and (eventually_ge_atTop a)).exists
  have w0 := (mass_nonneg (o.sup o').profile).trans_lt m
  refine le_trans ?_ (e.trans_le (mul_le_mul_of_nonneg_left ?_ (mul_pos (log_prime_pos p) h.ord_pos).le))
  · have := (excTo_sub (C.K w (f k)) (C.K w (g k)) v n l).trans_le (intervalIntegral.integral_mono l (monotone_excAt ..).intervalIntegrable
      (intervalIntegrable_const (c := mass (g k) / w)) fun x => (excessAt_le_excess ..).trans (by
        rw [exc, C.rk_K (j k).isOpen (masses (i k).isOpen (j k).isOpen m').2]; linarith [rk_le_one (C.K w (f k) ⊔ C.K w (g k))]))
    rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_div_assoc, le_div_iff₀ w0] at this
    simp only [Function.comp]; linarith
  obtain ⟨B, le⟩ := o'.bdd
  refine integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (mul_nonneg (Z.exp_pos z).le ((i k).profile.nonneg z)) ((j k).profile.nonneg _))
    ((o.mul Z.continuous_exp Z.exp_pos).profile.integrable.mul_bdd (c := B) (o'.lsc.measurable.comp (measurable_mul_const _)).aestronglyMeasurable
      (.of_forall fun z => (Real.norm_of_nonneg (o'.nonneg _)).trans_le (le ⟨_, rfl⟩))) (.of_forall fun z => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((i k).le o z) (Z.exp_pos z).le) ((j k).le o' _) ((j k).profile.nonneg _) (mul_nonneg (Z.exp_pos z).le (o.nonneg z))

theorem apart (s : ∀ (k : ℤ) z, 0 < φ z → α (z * C.frob (p, v) ^ k) = 0) : val v (C.K w φ) ⊔ val v (C.K w α) = ⊤ := by
  have z z : Z.exp z * φ z * α (z * C.frob (p, v)) = 0 := by
    obtain e | l := (o.profile.nonneg z).eq_or_lt
    exacts [by simp [← e], mul_eq_zero_of_right _ (by simpa using s 1 z l)]
  have l := h.length_le o o' m (fun k _ => s k) zero_le_one
  have w0 := (mass_nonneg (o.sup o').profile).trans_lt m
  have : mass α / w ≤ excessAtDepth (C.K w φ) (C.K w α) v 0 := by
    refine ge_of_tendsto ((continuousWithinAt_excessAtDepth ..).mono Ioi_subset_Ici_self) (eventually_nhdsWithin_of_forall fun a (n : 0 < a) => ?_)
    have l := h.length_le o o' m (fun k _ => s k) n.le
    simp only [z, integral_zero] at l
    exact (div_le_iff₀ w0).2 (le_of_mul_le_mul_left (by nlinarith [excessUpToDepth_le_mul (C.K w φ) (C.K w α) v n.le]) n)
  rw [h.excAt_zero o o' (masses o o' m).1 (masses o o' m).2, exc, Spec.rk_eq, C.rk_K o' (masses o o' m).2] at this
  exact eq_of_le_of_rk_le le_top (by linarith [rk_le_one (⊤ : (Fib v).Sub Unit)])

theorem corank_le [Locals L] (r : RegularPlace v) {ξ : ℝ} (s : ∀ z, 0 < φ z → Z.pos z ∈ Icc ξ (ξ + 1 / 2))
    (s' : ∀ z, 0 < α (z * C.frob (p, v)) → Z.pos z ∈ Icc ξ (ξ + 1 / 2)) (n : 0 < a) :
    w * a * (1 - rk (redAt v a (C.K w φ) ⊔ redAt v a (C.K w α))) ≤ Real.log p * D.ord p v * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v)) := by
  have w0 := (mass_nonneg (o.sup o').profile).trans_lt m
  refine le_trans (le_of_eq ?_) (h.length_le o o' m (fun k ne z l => le_antisymm (not_lt.1 fun l' => ?_) (o'.nonneg _)) n.le)
  · rw [excTo_eq_locDist _ _ _ n.le, r.locDist_eq n, dist_eq_two_mul_excess, exc]
    simp only [Spec.rk_eq, C.rk_K o' (masses o o' m).2]; field_simp; ring
  have a := s z l
  have b := s' (z * C.frob (p, v) ^ k * (C.frob (p, v))⁻¹) (by simpa using l')
  simp only [Z.pos_mul, Z.pos_inv, Z.pos_zpow, C.pos_frob] at b
  have := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (mod_cast p.2.two_le : (2 : ℝ) ≤ p))
  obtain i | i : (k : ℝ) ≤ 0 ∨ (2 : ℝ) ≤ k := by norm_cast; omega
  all_goals nlinarith [a.1, a.2, b.1, b.2]

end SharpAt

instance [C.Sharp] (g) : (C.copy g).Sharp := ⟨fun _ k => (C.sharp k).mono fun _ h => h.copy g⟩
instance (C : FullCurve D Z) [C.Sharp] (g) : (C.moved g).Sharp := inferInstanceAs (C.copy g).Sharp

end GaussianFoundations.Motives.Curve
