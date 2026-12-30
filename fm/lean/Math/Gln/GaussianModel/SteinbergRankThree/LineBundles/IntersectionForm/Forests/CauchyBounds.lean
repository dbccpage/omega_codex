import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.LogarithmicGap
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Half.Hs Lam Set Filter IsUltrametricDist
open scoped NNReal

variable [Datum] {𝕜 : Coef} {x z w : Hs} {B : ℝ≥0} {f : Hs → Cl} {t : ℕ}

private theorem sub_le {a b : Cl} (h : ‖a‖₊ ≤ B) (k : ‖b‖₊ ≤ B) : ‖a - b‖₊ ≤ B :=
  sub_eq_add_neg a b ▸ (nnnorm_add_le_max ..).trans (max_le h (by simpa))

theorem exists_sub_taylorPoly_le (h : IsFn 𝕜 f) (x t) : ∃ B, ∀ z, logGap x z < 1 → ‖f z - taylorPoly t x f z‖₊ ≤ B * logGap x z ^ t := by
  obtain ⟨R, m⟩ := exists_region x
  obtain ⟨n, b⟩ := h.exists_bound
  refine ⟨ℓ ^ (n * (R + 1)) * (ℓ ^ (R + 1) * height x) ^ t, fun z l => ?_⟩
  have c : ‖coord z - coord x‖₊ ≤ height x * logGap x z := pi_nnnorm_le_iff.2 fun i => by
    rw [← nnnorm_neg, mul_comm]; grw [← coord_le_height x i]
    simpa [coord_eq] using form_sub_le_logGap l (Pi.single (Fin.castSucc i) 1)
  grw [sub_taylorPoly_le ⟨h, b R⟩ m (by rwa [mem_region_iff_height, ← height_congr (spread_of_logGap l), ← mem_region_iff_height]), c]
  exact le_of_eq (by ring)

private theorem remainder (h : IsFn 𝕜 f) (b : ∀ y, logGap x y < 1 → ‖f y‖₊ ≤ B) (c : ∀ y, spread x y = 1 → ‖taylorPoly t x f y‖₊ ≤ B)
    (l : logGap x z < 1) : ‖f z - taylorPoly t x f z‖₊ ≤ B * logGap x z ^ t := by
  obtain ⟨𝕜', k⟩ := exists_isFn_taylorPoly t x f
  obtain ⟨C, e⟩ := exists_sub_taylorPoly_le h x t
  exact schwarz_logGap (𝕜 := 𝕜 ⊔ 𝕜') (f := fun z => f z - taylorPoly t x f z) ((h.mono le_sup_left).sub (k.mono le_sup_right)) l
    (fun y l => sub_le (b y l) (c y (spread_of_logGap l))) e

theorem OnLine.taylorPoly {s} (o : OnLine x z s w) (t f) :
    taylorPoly (t + 1) x f w - taylorPoly t x f w = (taylorPoly (t + 1) x f z - taylorPoly t x f z) * s ^ t := by
  have e (d) : monomialAt x d w = monomialAt x d z * s ^ d.degree := by
    have k (i) : coord w i - coord x i = (coord z i - coord x i) * s := by
      simpa [coord_eq, sub_eq_iff_eq_add'] using o (Pi.single (Fin.castSucc i) 1)
    simp only [monomialAt, k, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
  rw [← show Lam.taylorPoly (t + 1) x (Lam.taylorPoly t x f) = Lam.taylorPoly t x f by simp]
  have c := coeff_taylorPoly t x f
  generalize Lam.taylorPoly t x f = g at c
  simp only [Lam.taylorPoly, ← Finset.sum_sub_distrib, Finset.sum_mul, jetOf, c, e]
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain l | l := Nat.lt_succ_iff_lt_or_eq.1 d.2 <;> simp [l, mul_assoc]

theorem taylorPoly_le_of_logGap (h : IsFn 𝕜 f) (b : ∀ y, logGap x y < 1 → ‖f y‖₊ ≤ B) (t z) (l : spread x z = 1) : ‖taylorPoly t x f z‖₊ ≤ B := by
  induction t generalizing z with
  | zero => simp
  | succ t i =>
    rw [← sub_add_cancel (taylorPoly (t + 1) x f z) (taylorPoly t x f z)]
    refine (nnnorm_add_le_max ..).trans (max_le (le_of_forall_gt_imp_ge_of_dense fun ε q => ?_) (i z l))
    obtain ⟨C, c⟩ := exists_sub_taylorPoly_le h x (t + 1)
    obtain ⟨δ, p, r⟩ := exists_pos_mul_lt q.pos C
    obtain ⟨s, u, v⟩ := exists_nnnorm_between (lt_min p one_pos)
    rw [lt_min_iff] at v
    have a := mul_le_of_le_one_left' (a := ‖s‖₊) (logGap_le_one x z)
    obtain ⟨w, o, d⟩ := exists_onLine l (a.trans_lt v.2)
    replace d := d.trans a
    refine le_of_mul_le_mul_right ?_ (pow_pos u t)
    rw [← nnnorm_pow, ← nnnorm_mul, ← o.taylorPoly, ← sub_sub_sub_cancel_left _ _ (f w), nnnorm_pow]
    refine sub_le (by grw [remainder h b i (d.trans_lt v.2), d, q]) ?_
    grw [c w (d.trans_lt v.2), d, pow_succ', ← mul_assoc, ← r, ← v.1]

theorem sub_taylorPoly_le_logGap (h : IsFn 𝕜 f) (b : ∀ y, spread x y = 1 → ‖f y‖₊ ≤ B) (t) (l : spread x z = 1) :
    ‖f z - taylorPoly t x f z‖₊ ≤ B * logGap x z ^ t := by
  have a (y) (l : logGap x y < 1) := b y (spread_of_logGap l)
  have c := taylorPoly_le_of_logGap h a t
  obtain k | k := (logGap_le_one x z).lt_or_eq
  exacts [remainder h a c k, by simpa [k] using sub_le (b z l) (c z l)]

theorem taylorPoly_eq_zero_of_logGap (h : IsFn 𝕜 f) (b : ∀ y, spread x y = 1 → ‖f y‖₊ ≤ B * logGap x y ^ t) : taylorPoly t x f = 0 :=
  taylorPoly_eq_zero.2 (h.zeroAt_iff.2 ⟨B * (ℓ ^ 37) ^ t, 0, fun y l _ => by grw [b y l, logGap_le_gap, mul_pow, mul_assoc]⟩)

end SteinbergRankThree.Bundles
