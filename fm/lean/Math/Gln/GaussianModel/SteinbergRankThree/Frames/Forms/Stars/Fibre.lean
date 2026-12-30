import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.Spanning
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Casimir.Defs

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open Half Function Finset Casimir
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {𝕜 : Coef} {f : (ι → Hs) → Cl} {d n : ι → ℕ} {o : ι} {B : ℝ≥0} {y z : ι → Hs}

def polys (x : Hs) (n : ℕ) : Submodule Cl (Hs → Cl) := .span Cl (.range fun d : Jet Hs (n + 1) => monomialAt x d.1)

theorem monomial_mem (x : Hs) {d : Var Hs →₀ ℕ} {n} (l : d.degree ≤ n) : monomialAt x d ∈ polys x n :=
  Submodule.subset_span ⟨⟨d, Nat.lt_succ_of_le l⟩, rfl⟩

instance (x : Hs) : SetLike.GradedMonoid (polys x) where
  one_mem := by convert monomial_mem x (d := 0) (n := 0) (by simp); ext; simp [monomialAt]
  mul_mem m n f g a b := by
    refine Submodule.span_le.2 ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))
    rintro _ ⟨_, ⟨⟨d, k⟩, rfl⟩, _, ⟨⟨e, l⟩, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (funext fun y => ?_) (monomial_mem x (d := d + e) (by rw [map_add]; omega))
    simp only [monomialAt, Pi.mul_apply, Finsupp.add_apply, pow_add, prod_mul_distrib]

theorem form_mem (x : Hs) (a) : (Hs.form · a) ∈ polys x 1 := by
  have m (j : Fin 2) := (polys x 1).smul_mem (algebraMap _ Cl (a j.castSucc)) (monomial_mem x (d := .single j 1) (by simp))
  convert add_mem (add_mem (m 0) (m 1)) ((polys x 1).smul_mem (x.form a) (monomial_mem x (d := 0) (by simp))) using 1
  ext y; simp only [Pi.add_apply, Pi.smul_apply]
  simp [monomialAt, Hs.form_apply, Fin.sum_univ_three, Hs.coord_eq, Algebra.smul_def]; ring

theorem taylorPoly_factor {f : Hs → Cl} (h : IsFn ⊥ f) (n : ℕ) (m : GL (Fin 3) ℚ_[ℓ]) (x : Hs) :
    taylorPoly (n + 1) x (Hs.factor m ^ n * f ∘ (m • ·)) = Hs.factor m ^ n * taylorPoly (n + 1) (m • x) f ∘ (m • ·) := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has (m • x)).exists
  replace h := h.mono (bot_le (a := 𝕜))
  have s : IsFn 𝕜 fun z : Hs => m • z := by is_fn
  have e {f} (h : IsFn 𝕜 f) := taylorPoly_mul (f := Hs.factor m ^ n) (f' := f ∘ (m • ·)) ((Hs.isFn_factor m).pow n) (h.comp s) (n + 1) x
  rw [← e h, ← taylorPoly_comp h s, e ((isLinear_taylorPoly k _).isFn h)]
  have p (d : Jet Hs (n + 1)) : Hs.factor m ^ n * monomialAt (m • x) d.1 ∘ (m • ·) ∈ polys x n := by
    obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ d.2)
    generalize d.1 = d at e
    have := SetLike.mul_mem_graded (SetLike.prod_pow_mem_graded (polys x) (F := univ) _ _ d fun j _ =>
      sub_mem (form_mem x (m j.castSucc)) ((polys x 1).smul_mem (coord (m • x) j) (form_mem x (m 2)))) (SetLike.pow_mem_graded r (form_mem x (m 2)))
    rw [e, Finsupp.degree_eq_sum]; simp only [smul_eq_mul, mul_one] at this
    convert this using 1; ext y
    simp only [Pi.mul_apply, Pi.pow_apply, comp_apply, Finset.prod_apply, monomialAt]
    rw [pow_add, mul_right_comm, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    congr! 2 with j
    rw [← mul_pow, mul_sub, Hs.coord_eq (m • y), Hs.vec_smul, mul_inv_cancel_left₀ (by simp), mul_comm]; rfl
  obtain ⟨v, e⟩ : ∃ v : Jet Hs (n + 1) → Cl, polyAt x v = Hs.factor m ^ n * taylorPoly (n + 1) (m • x) f ∘ (m • ·) :=
    ((Submodule.mem_span_range_iff_exists_fun _).1 (sum_mem (t := univ) fun d _ => (polys x n).smul_mem (jetOf _ (m • x) f d) (p d))).imp
      fun v e => funext fun y => by simpa [polyAt, taylorPoly, mul_sum, mul_left_comm] using congrFun e y
  rw [← e]; ext y; simp only [taylorPoly, jetOf_polyAt]; rfl

theorem box_factor (h : IsFn 𝕜 f) (d : ι → ℕ) (m : ι → GL (Fin 3) ℚ_[ℓ]) (y) : letI φ := outer fun b => Hs.factor (m b) ^ d b
    box (d · + 1) y (φ * f ∘ (m • ·)) = φ * box (d · + 1) (m • y) f ∘ (m • ·) := by
  have u {𝕜 f} (h : IsFn 𝕜 f) : IsFn 𝕜 ((outer fun b => Hs.factor (m b) ^ d b) * f ∘ (m • ·)) :=
    (isFn_outer fun b => (Hs.isFn_factor _).pow _).mul (h.comp (isFn_pi_smul m))
  have e (f : ι → Hs → Cl) : (outer fun b => Hs.factor (m b) ^ d b) * outer f ∘ (m • ·) = outer fun b => Hs.factor (m b) ^ d b * f b ∘ (m b • ·) :=
    funext fun _ => prod_mul_distrib.symm
  refine pure_induction f h (fun c _ f k => ?_) fun f g h k a b => ?_
  · rw [Pi.smul_comp, mul_smul_comm, box_smul (u (isFn_outer k)), box_smul (isFn_outer k), Pi.smul_comp, mul_smul_comm, box_outer k, e, e,
      box_outer (𝕜 := ⊥) fun b => by exact ((Hs.isFn_factor _).pow _).mul ((k b).comp (by is_fn))]
    simp only [taylorPoly_factor (k _)]; rfl
  · rw [Pi.add_comp, mul_add, box_add (u h) (u k), a, b, box_add h k, Pi.add_comp, mul_add]

theorem box_smul_le (h : IsFn 𝕜 f) {m : ι → GL (Fin 3) ℚ_[ℓ]} (l : ∀ z ∈ region _ 0, ‖f (m • z)‖₊ ≤ B) (a : y ∈ region _ 0) (b : z ∈ region _ 0) :
    ‖box (d · + 1) (m • y) f (m • z)‖₊ ≤ B := by
  let φ := outer fun b => Hs.factor (m b) ^ d b
  refine le_of_mul_le_mul_left (a := ‖φ z‖₊) ?_ (by simp [φ, outer, pos_iff_ne_zero, prod_eq_zero_iff])
  rw [← nnnorm_mul, ← show _ = φ z * box (d · + 1) (m • y) f (m • z) from congrFun (box_factor h d m y) z]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun e _ => (nnnorm_mul ..).trans_le (mul_le_of_le_of_le_one ?_ ?_)
  · refine (coef_le (B := ‖φ z‖₊ * B) ((isFn_outer fun b => (Hs.isFn_factor _).pow _).mul (h.comp (isFn_pi_smul m))) a (fun x s => ?_) e).trans (by simp)
    have r := mem_of_spread a s
    refine (nnnorm_mul ..).trans_le (mul_le_mul' ?_ (l x r))
    simp [φ, outer, Hs.factor, mem_region_zero.1 (mem_region_pi.1 r _), mem_region_zero.1 (mem_region_pi.1 b _)]
  · have {z : ι → Hs} (m : z ∈ region _ 0) (b : ι) (v : Fin 2) : ‖coord (z b) v‖₊ ≤ 1 := by simpa using (mem_region_pi.1 m b).1 v
    simp only [term, monomialAt, nnnorm_prod, nnnorm_pow, sub_eq_add_neg]
    exact prod_le_one fun _ _ => prod_le_one fun v _ => pow_le_one' ((IsUltrametricDist.nnnorm_add_le_max ..).trans (by simp [this a, this b])) _

theorem box_le_of_pull (e : d o = 0) (h : IsFn 𝕜 f) {x : Hs} {k : GL (Fin 3) ℚ_[ℓ]} (v : k • x ∈ region Hs 0)
    (l : ∀ z ∈ region _ 0, ‖star (d · + 1) o (pull n (fun _ => k⁻¹) f) z‖₊ ≤ 1) (s : ∀ b, spread x (z b) = 1) :
    ‖box (d · + 1) (fun _ => x) f z‖₊ ≤ canon x ^ ∑ b, n b := by
  have p := isFn_pull h n fun _ => k⁻¹
  have q := isFn_pull (isFn_star p (d · + 1) o) n fun _ => k
  have F : Flat (d · + 1) 1 (pull n (fun _ => k) _) :=
    Flat.subst (f := _ - _) (by simpa using (flat_sub_star (a := (d · + 1)) (o := o) (by simpa) p).mono le_rfl k) (p.sub (isFn_star p (d · + 1) o)) (isFn_fac _ _)
  rw [pull_sub, pull_pull, show ((fun _ => k⁻¹) * fun _ : ι => k) = 1 from inv_mul_cancel fun _ => k, pull_one] at F
  simp only [Flat, coef_sub h q, sub_eq_zero, Pi.one_apply, one_smul] at F
  have r : (fun _ : ι => k) • (fun _ : ι => x) ∈ region _ 0 := mem_region_pi.2 fun _ => v
  have := box_smul_le (d := d) (B := canon x ^ ∑ b, n b) (m := (fun _ => k)⁻¹) (z := (fun _ : ι => k) • z) q (fun y m => ?_) r
    (mem_of_spread r (by simpa using s))
  · simpa only [inv_smul_smul, box, F] using this
  have c (b) : spread x (k⁻¹ • y b) = 1 := by
    rw [← spread_smul k, smul_inv_smul, spread_eq_one]; simp [mem_region_zero.1 v, mem_region_zero.1 (mem_region_pi.1 m b)]
  have := nnnorm_fac n (fun _ => k) ((fun _ : ι => k)⁻¹ • y)
  rw [smul_inv_smul, wt_eq_one m, mul_one] at this
  rw [pull, nnnorm_mul, this, smul_inv_smul]
  exact (mul_le_of_le_one_right' (l _ m)).trans (by simp [wt, ← canon_congr (c _), prod_pow_eq_pow_sum])

theorem exists_monomialAt_eq_sum_exponent₂ {n : ℕ} (d : Jet Hs (n + 1)) :
    ∃ c : TernaryMonomialExponent n → Fn 𝕜 Hs, ∀ x y : Hs, monomialAt x d.1 y = ∑ e, (c e).1 x * ∏ a, y.vec a ^ e.1 a := by
  obtain ⟨d, l⟩ := d
  have l : d 0 + d 1 < n + 1 := by simpa [Finsupp.degree_eq_sum] using l
  let E (p : Fin (d 0 + 1) × Fin (d 1 + 1)) : TernaryMonomialExponent n := ⟨![p.1, p.2, n - p.1 - p.2], by simp [Fin.sum_univ_three]; omega⟩
  let C (j : Fin 2) (k : ℕ) : Fn 𝕜 Hs := ⟨fun x => (-coord x j) ^ (d j - k) * (d j).choose k, mem_Fn.2 (by is_fn)⟩
  refine ⟨fun e => ∑ p with E p = e, C 0 p.1 * C 1 p.2, fun x y => ?_⟩
  trans ∑ p : Fin (d 0 + 1) × Fin (d 1 + 1), (C 0 p.1 * C 1 p.2).1 x * ∏ a, y.vec a ^ (E p).1 a
  · simp only [monomialAt, Fin.prod_univ_two, sub_eq_add_neg, add_pow, sum_range, sum_mul_sum, Fintype.sum_prod_type]
    congr! 2; simp [C, E, Fin.prod_univ_three, Hs.coord_eq]; ring
  rw [← sum_fiberwise univ E]
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, sum_mul]
  exact sum_congr rfl fun e _ => sum_congr rfl fun p m => by rw [(mem_filter.1 m).2]

theorem exists_mono (h : IsFn 𝕜 f) (d : ι → ℕ) :
    ∃ P : Mono d → Hs → Cl, (∀ e, IsFn 𝕜 (P e)) ∧ ∀ x z, box (d · + 1) (fun _ => x) f z = ∑ e, P e x * mono e z := by
  choose c k using fun b => exists_monomialAt_eq_sum_exponent₂ (𝕜 := 𝕜) (n := d b)
  refine ⟨fun e x => ∑ j, (coef j f fun _ => x) * ∏ b, (c b (j b) (e b)).1 x,
    fun e => .sum fun j _ => ((isFn_coef h j).comp (by is_fn)).mul (.prod fun b _ => mem_Fn.1 (c ..).2), fun x z => ?_⟩
  simp only [box, term, k, prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib, mul_sum, sum_mul, mul_assoc, mono]
  exact sum_comm

theorem card_exponent_le_card_jet (n : ℕ) : Fintype.card (TernaryMonomialExponent n) ≤ Fintype.card (Jet Hs (n + 1)) := by
  have s (e : TernaryMonomialExponent n) := (Fin.sum_univ_three _).symm.trans e.2
  refine Fintype.card_le_of_injective (fun e => ⟨.single 0 (e.1 0) + .single 1 (e.1 1), by have := s e; simp; omega⟩) fun e f h => ?_
  have a : e.1 0 = f.1 0 := by simpa using congrArg (·.1 0) h
  have b : e.1 1 = f.1 1 := by simpa using congrArg (·.1 1) h
  have := s e; have := s f
  ext j; fin_cases j <;> simp <;> omega

end SteinbergRankThree.Lam.Upper
