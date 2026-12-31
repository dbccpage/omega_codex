import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Motives Maass Planes Filter
open GaussianFoundations.Motives.Fields (layer layer_mono exists_mem_layer)
open Maass.Reduction.ValuationRanks.Valuations (ord spot sizes)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {p : RayPrime} {v : L.Place} {F : Type} [Field F] [NumberField F]
  {w : Spot F} {e : F →+* Qbar}

theorem ord_of_hasOrder {V : L.Div} {t} (h : HasOrder v V t) : ord V v = t := by simp [ord, h.ordAt, h.nonneg]

theorem hasOrder_divisor {𝓦 : Wide τ F L} (k : 0 < ord (𝓦.div w) v) {D} (h : 0 ≤ D) : HasOrder v (𝓦.divisor D) (D w * ord (𝓦.div w) v) := by
  classical
  have o := hasOrder_ord (𝓦.div_nonneg w) k
  refine (HasOrder.sum (t := fun u => D u * if u = w then ord (𝓦.div w) v else 0) fun u _ => .smul ?_ (h u)).congr (by simp +contextual)
  split_ifs with n
  · exact n ▸ o
  have := ordAt_inf (𝓦.div_nonneg u) (𝓦.div_nonneg w) v
  rw [𝓦.div_inf n, (HasOrder.zero v).ordAt, o.ordAt, eq_comm] at this
  exact hasOrder_iff.2 ⟨𝓦.div_nonneg u, le_rfl, by simpa [k.not_ge] using this⟩

variable (W p v) in
open Classical in
def placeNorm (y : Qbar) : ℝ :=
  if y = 0 then 0 else Real.exp ((ord (W.size y - W.size y ⊓ 0) v - ord (-(W.size y ⊓ 0)) v) / ord (W.splitting.div p.rat) v)

variable (o : 0 < ord (power W p 1) v)
include o

theorem ord_rat_pos : 0 < ord (W.splitting.div p.rat) v :=
  have h := (ord_power_pos W p).1 o; pos_of_mul_pos_right (ord_primes_div W p h ▸ h) (Nat.cast_nonneg _)

variable (e) in
theorem exists_spot : ∃ 𝔭, 0 < ord ((W.wide e).div (some 𝔭)) v := by
  replace o := ord_rat_pos o
  have s := (W.sum_part e (Rat.castHom F) _).trans (W.part_rat _ (Theta.ratPrimes p.rat).1)
  have k := hasOrder_ord (W.splitting.div_nonneg p.rat) o
  have h := HasOrder.sum (v := v) (S := Adic.placesAbove₂ (Rat.castHom F) (some (Theta.ratPrimes p.rat).1)) fun w m => hasOrder_toReal (W.part_nonneg e w) <| by
    rw [← inf_eq_left.2 (show W.part e w ≤ W.splitting.div p.rat from (Finset.single_le_sum (fun w _ => W.part_nonneg e w) m).trans_eq s),
      ordAt_inf (W.part_nonneg e w) k.effective, k.ordAt]
    simp
  rw [s] at h
  obtain ⟨w, m, l⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => 0) (Finset.sum_const_zero.trans_lt (o.trans_eq (k.unique h)))
  obtain _ | 𝔭 := w
  · simp at m
  exact ⟨𝔭, pos_of_mul_pos_right (l.trans_eq (ord_place_smul v ((W.wide e).div_nonneg _) (by simp))) (by simp)⟩

theorem placeNorm_eq (k : 0 < ord ((W.wide e).div w) v) (y) :
    placeNorm W p v (e y) = w.abs y ^ (ord ((W.wide e).div w) v / ord (W.splitting.div p.rat) v) := by
  replace o := ord_rat_pos o
  obtain rfl | n := eq_or_ne y 0
  · simpa [placeNorm] using (Real.zero_rpow (div_pos k o).ne').symm
  rw [placeNorm, ite_eq_right ((map_ne_zero e).2 n), W.size_eq, ← map_zero (W.wide e).divisor, ← Wide.divisor_inf, ← map_sub, ← map_neg,
    ord_of_hasOrder (hasOrder_divisor k (sub_nonneg.2 inf_le_left)), ord_of_hasOrder (hasOrder_divisor k (neg_nonneg.2 inf_le_right)),
    Real.rpow_def_of_pos (Logs.abs_pos w n), Finsupp.sub_apply, Finsupp.neg_apply, Logs.logs_apply]
  congr 1; ring

theorem placeNorm_laws (x y) : placeNorm W p v (x * y) = placeNorm W p v x * placeNorm W p v y ∧
    placeNorm W p v (x + y) ≤ max (placeNorm W p v x) (placeNorm W p v y) := by
  obtain ⟨n, a, b, rfl, rfl⟩ : ∃ (n : ℕ) (a b : layer n), algebraMap _ Qbar a = x ∧ algebraMap _ Qbar b = y :=
    have ⟨m, a⟩ := exists_mem_layer x; have ⟨n, b⟩ := exists_mem_layer y
    ⟨m ⊔ n, ⟨x, layer_mono le_sup_left a⟩, ⟨y, layer_mono le_sup_right b⟩, rfl, rfl⟩
  obtain ⟨𝔭, k⟩ := exists_spot (algebraMap (layer n) Qbar) o
  have z := div_nonneg k.le (ord_place_nonneg (W.splitting.div p.rat) v)
  simp only [← map_mul, ← map_add, placeNorm_eq o k]
  rw [← Real.mul_rpow (Spot.abs_nonneg ..) (Spot.abs_nonneg ..), ← Real.rpow_max (Spot.abs_nonneg ..) (Spot.abs_nonneg ..) z]
  exact ⟨by simp only [Spot.abs, map_mul], Real.rpow_le_rpow (Spot.abs_nonneg ..) (NumberField.HeightOneSpectrum.adicAbv_add_le_max _ 𝔭 a b) z⟩

def placeAbs : AbsoluteValue Qbar ℝ :=
  have z y : 0 ≤ placeNorm W p v y := by unfold placeNorm; positivity
  { toFun := placeNorm W p v
    map_mul' x y := (placeNorm_laws o x y).1
    nonneg' := z
    eq_zero' _ := by simp [placeNorm]
    add_le' x y := (placeNorm_laws o x y).2.trans (max_le_add_of_nonneg (z x) (z y)) }

theorem placeAbs_ultra : IsNonarchimedean (placeAbs o) := fun x y => (placeNorm_laws o x y).2

theorem placeAbs_prime : placeAbs o (p : ℕ) = ((p : ℕ) : ℝ)⁻¹ := by
  have k : 0 < ord (W.rat.div (spot p.rat)) v := ord_rat_pos o
  have h := placeNorm_eq o k ((p.rat : ℚ) ^ (1 : ℤ))
  rw [show ord (W.rat.div (spot p.rat)) v / ord (W.splitting.div p.rat) v = 1 from div_self k.ne', Reduction.ValuationRanks.Valuations.abs_zpow] at h
  simpa [sizes, spot, Real.exp_neg, Real.exp_log, p.2.pos] using! h

theorem placeAbs_ideal (a) (m : a ∈ p.asIdeal) : placeAbs o (intEmb a) < 1 := by
  have k : 0 < ord ((W.wide datum.datumEmbedding).div (some p.above)) v :=
    pos_of_mul_pos_right (o.trans_eq (ord_place_smul v ((W.wide _).div_nonneg _) (by positivity))) (by positivity)
  refine (placeNorm_eq o k _).trans_lt (Real.rpow_lt_one (Spot.abs_nonneg ..) ?_ (div_pos k (ord_rat_pos o)))
  exact (p.above.adicAbv_coe_lt_one_iff _ a).2 m

theorem placeAbs_le_iff (k : 0 < ord ((W.wide e).div w) v) {y} {t n : ℝ} :
    placeAbs o (e y) ≤ ((p : ℕ) : ℝ) ^ (-(t * n)) ↔ w.abs y ≤ Real.exp (-t * ord (power W p 1) v / ord ((W.wide e).div w) v * n) := by
  have q := ord_rat_pos o
  rw [show placeAbs o _ = _ from placeNorm_eq o k y, ← Real.rpow_le_rpow_iff (Spot.abs_nonneg w y) (Real.exp_nonneg _) (div_pos k q), ← Real.exp_mul,
    Real.rpow_def_of_pos (Nat.cast_pos.2 p.2.pos), ord_power_rat W p ((ord_power_pos W p).1 o)]
  congr! 2; field_simp

end RankTwoForms.Integers.Orbits.Galois
