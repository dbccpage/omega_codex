import Gln.GaussianModel.TensorProducts.Polarisation.PolarisationRelation
import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Main
import Gln.GaussianModel.TensorProducts.LocalCalculus.Global

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter MaxClosedConvexSet Theory Finset Real

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R Q δ t k ε N c : ι → ℝ} {𝒮 : Theory R P} {Ω M H Y Y' g : ι → P → ℝ} {y : ι → Cls P} {C : ℕ}

variable (R t N H Y Y' y C) in
def Within : Prop := ∃ (c k ε : ι → ℝ) (x : ι → Cls P), Bounded R c ∧ Bounded R k ∧ (Bounded R ε ∧ ∀ i, 0 ≤ ε i) ∧ HasGaugedErrorSizePrice R H Y Y' t k ε x ∧
  (∀ᶠ i in large R, c i ^ 2 * (ε i * big (k i) ^ C) ≤ N i) ∧ ∀ i, y i = (c i : ℂ) • x i

theorem DeepPartBoundsCost.within (b : Bounded R c) (l : ∀ i, c i ^ 2 * (ε i * big (k i) ^ C) ≤ N i) : DeepPartBoundsCost R t k H Y Y' y ε → Within R t N H Y Y' (fun i => (c i : ℂ) • y i) C
  | ⟨k', ε', x, w, z, e, p⟩ => ⟨c, k', ε', y, b, x, ⟨w, (z · |>.2)⟩, p, e.mono fun i h => le_trans (by
    have := big_pos (k' i); have := (z i).2.trans h.2
    gcongr; exacts [h.2, max_le_max le_rfl (abs_le_abs_of_nonneg (z i).1 h.1)]) (l i), fun _ => rfl⟩

section
variable {B : J → ι → P → ℝ} {T : J → ι → Set P} {X : J → ι → (P → ℝ) → Cls P} {s : Slope 𝒮 Ω g Q B T X}

variable (s) in
include s in
theorem Slope.bdd {κ : Type} (e : κ → ι) (j) {V} (h : Normed (fun k => R (e k)) V) : Bdd (fun k => R (e k)) fun k => X j (e k) (V k) := by
  obtain ⟨_, z⟩ := (s.machine j).exists
  simpa [(z _).1.zero] using ((s.operator j).supp e h (.const .zero)).bdd

theorem Slope.Covered.thin (c : s.Covered δ M) (j) : Supp (fun k : ι × Set.Icc (0 : ℝ) 1 => R k.1) (fun k p => k.2 * majorant p) fun k =>
    X j k.1 (fun p => max (B j k.1 p - Ω k.1 p) 0) - X j k.1 fun p => kept (B j k.1 p) (Ω k.1 p) (s.margin δ (fun _ => k.2) M k.1 p) := by
  obtain ⟨Z, b, l⟩ := c.normed_gap.size
  refine ((s.operator j).supp Prod.fst ((c.normed_deep j).comp Prod.fst) (c.normed_kept (η := fun k : ι × Set.Icc (0 : ℝ) 1 => k.2) Prod.fst
    ((Bounded.const 1).of_nonneg (·.2.2.1) (·.2.2.2)) j)).mono ⟨_, _, ((Bounded.const 3).mul b).comp Prod.fst, ((Bounded.const 3).mul_negligible c.faint.1).comp Prod.fst, fun k p => ?_⟩
  have z := c.margin_nonneg (η := fun _ => k.2) (i := k.1) k.2.2.1 p; have o := (s.operator j).nonneg k.1 p
  refine le_trans (b := 3 * s.margin δ (fun _ => k.2) M k.1 p) (by clear * - z o; unfold kept; grind) ?_
  rw [abs_of_nonneg (mul_nonneg k.2.2.1 (majorant_pos p).le), margin]
  linarith [mul_le_mul_of_nonneg_left ((l k.1).le p) k.2.2.1]

end

variable [Fintype J] {t : Bool → ι → ℝ} {B : Bool → J → ι → P → ℝ} {T : Bool → J → ι → Set P} {X : Bool → J → ι → (P → ℝ) → Cls P} {a : Bool × J → ι → ℂ} {ρ ξ : ι → Cls P}

variable (𝒮 Ω Y Y' t B T X a ρ ξ) in
structure Whole : Prop where
  bounded (σ) : Bounded R fun i => exp |t σ i|
  hodge : (∀ i, IsConvex (𝒮.hodge i)) ∧ BoundedSize R 𝒮.hodge
  fibre : IsLinear R Ω ∧ ∀ i p, 0 ≤ Ω i p
  separates : ∃ δ U, (Negligible R δ ∧ ∀ i, 0 ≤ δ i) ∧ Separates δ 𝒮 Ω U B
  coefficient (e i) : ‖a e i‖ ^ 2 ≤ exp (half n * t e.1 i)
  eq (i) : ξ i = ∑ e, a e i • X e.1 e.2 i (fun p => max (B e.1 e.2 i p - Ω i p) 0) + ρ i
  base : IsBase R Y ∧ IsBase R Y'
  fibres : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, Dominates (fun p => Q i * Y' i p) z ∧ Dominates (fun p => Q i * Y' i p) z'
  grounded (σ j) : Grounded 𝒮 Ω Y Y' (B σ j) (T σ j)
  stumps : (∀ i, ρ i ∈ grade P (half n)) ∧ Bdd R ρ ∧ Acts 𝒮 Y ρ
  kills : IsNegligibleClass R fun i => cl (Y' i) * ξ i
  primitive : ∃ L : Bool × J → ι → P → ℝ, (∀ e, IsLinear R (L e)) ∧
    IsNegligibleClass R fun i => cl (Y i) * ξ i - ∑ e, a e i • (cl (L e i) * X e.1 e.2 i fun p => max (B e.1 e.2 i p - Ω i p) 0)

namespace Whole
variable (w : Whole 𝒮 Ω Y Y' t B T X a ρ ξ) (s : ∀ σ, Slope 𝒮 Ω (fun i p => majorant (flow (t σ i) p)) Q (B σ) (T σ) (X σ))
include w

theorem bounded_coefficient (e) : Bounded R (a e) := ((w.bounded e.1).pow (half n)).sqrt.of_le fun i =>
  le_sqrt_of_sq_le ((w.coefficient e i).trans (by rw [← exp_nat_mul]; gcongr; exact le_abs_self _))

theorem exists_covered (d : Negligible R δ ∧ ∀ i, 0 ≤ δ i) : ∃ M, ∀ σ, (s σ).Covered δ M := by
  let A (σ i p) := (s σ).L i p + (s σ).ψ i p + (s σ).U i p
  have g (σ) := IsPolarisationBoundedCost.size_gauge (P := P) (w.bounded σ)
  have cA (σ i) : IsConvex (A σ i) := ((s σ).convex i).2.1.add (.of_unit ((s σ).unit.1 i))
  have sA (σ) : BoundedSize R (A σ) := (((s σ).sizes (g σ)).1.add ((s σ).sizes (g σ)).2).add (s σ).unit.2
  have vA (σ) := (s σ).upright.1.add (s σ).upright.2
  refine ⟨fun i p => max (𝒮.hodge i p) (max (A true i p) (A false i p)), fun σ => ⟨fun i => ⟨(w.hodge.1 i).max ((cA ..).max (cA ..)), w.hodge.1 i⟩,
    ⟨w.hodge.2.max ((sA _).max (sA _)), w.hodge.2⟩, ((vA true).max (vA false)).of_le fun i p _ => ?_, fun i p => by cases σ <;> simp [A], d, w.fibre,
    ⟨g σ, fun _ _ => majorant_pos _⟩, (huge_gauge · (w.bounded σ))⟩⟩
  have := ((s true).size i p).1
  simp only [A]; clear * - this; grind

theorem exists_close (c : ∀ σ, (s σ).Covered δ M) : ∀ᶠ η in tiny R, ∀ᶠ i in large R,
    letI ζ := ∑ e, a e i • X e.1 e.2 i (fun p => kept (B e.1 e.2 i p) (Ω i p) ((s e.1).margin δ η M i p)) + ρ i
    ‖deg (ξ i * star (ξ i)) - deg (ζ * star ζ)‖ ≤ 1 + 1 := by
  let f : ι × Set.Icc (0 : ℝ) 1 → ι := Prod.fst
  have ba (e) := (w.bounded_coefficient e).comp f
  have thin := Supp.sum (s := univ) fun (e : Bool × J) _ => ((c e.1).thin e.2).smul (ba e)
  have x := (Bdd.sum (s := univ) fun e _ => ((s e.1).bdd f e.2 (((c e.1).normed_deep e.2).comp f)).smul (ba e)).add (w.stumps.2.1.comp f)
  obtain ⟨N, d, b, e, l⟩ := Values.le_of_supp ((thin.mul x.star).add (thin.star.mul (x.sub thin.bdd))) (·.2.2.1) .refl
  obtain ⟨N, b, -, lN⟩ := b.exists_uniform f
  obtain ⟨d, e, -, ld⟩ := e.exists_uniform f
  filter_upwards [tiny_pos, tiny_le (.const 1), tiny_le b] with η pos one small
  filter_upwards [eventually_le e (.const _) fun _ => one_pos] with i le
  let k : ι × Set.Icc (0 : ℝ) 1 := (i, ⟨η i, (pos.2.2 i).le, by simpa using one i⟩)
  refine le_of_eq_of_le ?_ ((l k).deg.trans (add_le_add ((mul_le_mul_of_nonneg_right (le_of_abs_le (lN k)) k.2.2.1).trans ((mul_comm ..).trans_le (small i)))
    ((le_of_abs_le (ld k)).trans le)))
  rw [← map_sub, w.eq]
  simp only [k, f, smul_sub, sum_sub_distrib, star_sub, star_add, Slope.margin]
  congr 2; ring

end Whole

set_option maxHeartbeats 600000 in
variable (P J) in
theorem exists_sign_of_sides (bQ : Bounded R Q) : ∃ N, Bounded R N ∧ ∀ {𝒮 : Theory R P} {Ω Y Y' t ρ ξ} {B : Bool → J → _} {T X a}, Whole 𝒮 Ω Y Y' t B T X a ρ ξ →
    (∀ σ, Slope 𝒮 Ω (fun i p => majorant (flow (t σ i) p)) Q (B σ) (T σ) (X σ)) → ∀ᶠ i in large R, -N i ≤ (-1) ^ half n * (deg (ξ i * star (ξ i))).re := by
  obtain ⟨C, sign⟩ := exists_sign P ((Bool × J) × Fin 3)
  let m : ℝ := 2 * (1 + #(univ : Finset (Bool × J)) * 97)
  have one : 1 ≤ m := one_le_mul_of_one_le_of_one_le one_le_two (le_add_of_nonneg_right (by positivity))
  let N (i) := Q i ^ 2 * big (600 * Q i ^ 2 * m + 1) ^ C
  refine ⟨fun i => 3 + #(univ : Finset ((Bool × J) × Fin 3)) * N i, by simp only [N]; bounded, fun {𝒮 Ω Y Y' t ρ ξ B T X a} w s => ?_⟩
  obtain ⟨δ, U, d, sep⟩ := w.separates
  obtain ⟨M, c⟩ := w.exists_covered s d
  obtain ⟨Z, bZ, lZ⟩ := (huge_one.and (eventually_all.2 fun σ => ((c σ).bound (c σ).normed_gap.size).and ((c σ).bound w.fibre.1.size))).exists
  obtain ⟨η, close, h⟩ := ((w.exists_close s c).and (eventually_all.2 fun σ => (c σ).fine.and
    (tiny_le (Q := fun i => 6 * Z i * big (1200 * (s σ).Q' i ^ 3 * m + Z i + 1) ^ C) (by have := bZ.1; have := (s σ).bounded; bounded)))).exists
  have f (σ) := (h σ).1
  obtain ⟨𝒦, K, L, C₀, summit, bK, lin, size, reach₀, stumps⟩ := exists_stumps c f sep w.stumps.2.2
  have convex := (summit true).some.convex
  have normed {H} (m : ∀ i, (𝒦 i).Mem (H i)) : Normed R H := .of_convex (fun i => (convex i).out (m i)) ⟨K, bK, fun i => size i _ (m i)⟩
  choose C₁ reach deep using fun e : Bool × J =>
    (summit e.1).some.close (c e.1) (f e.1) (w.grounded e.1 e.2) bZ (lZ e.1).1 (lZ e.1).2 (normed fun i => (𝒦 i).mem).size
  obtain ⟨ε, nε, pε, -⟩ := (Negligible.zero (R := R) (E := ℝ)).exists_uniform id
  choose H θ mH mθ near fixed using fun i => ((reach₀ i).and (Reach.all (s := univ) fun e _ => reach e i)).exists_fixed (size i) (pε i)
  have near : IsNegligibleClass R fun i => cl (H i) - cl (θ i) := (IsNegligibleClass.small ((normed mH).sub (normed mθ)) ⟨ε, nε, near⟩).congr fun _ => cl_sub ..
  replace deep (e) := deep e one mH (normed mH).size near fun i => (fixed i).2 e (mem_univ e)
  replace stumps := stumps mθ ((normed mH).size.mul (.const m)) (fixed · |>.1)
  let x (e : Bool × J) (i) := X e.1 e.2 i fun p => kept (B e.1 e.2 i p) (Ω i p) ((s e.1).margin δ η M i p)
  have q (i) : big (600 * Q i ^ 2 * m + 1) ^ C ≤ N i := le_mul_of_one_le_left (pow_pos (big_pos _) C).le (one_le_pow₀ ((s true).le i).1)
  have terms (e) : ∃ y : Fin 3 → _, (∀ r, Within R (t e.1) N H Y Y' (y r) C) ∧ Based R H (fun i p => Y i p + Y' i p) fun i => cl (H i) * x e i - ∑ r, y r i := by
    obtain ⟨-, y₀, y₁, y₂, a, b, c, d⟩ := deep e
    have r := (s e.1).ratio
    exact ⟨![_, _, _], Fin.forall_fin_succ.2 ⟨a.within (.const 1) (by simp [N]), Fin.forall_fin_two.2
      ⟨b.within ((s e.1).bounded.of_nonneg (fun i => zero_le_one.trans (r i).1) (r · |>.2)) fun i =>
        (mul_inv_cancel_left₀ (pow_ne_zero 2 (one_pos.trans_le (r i).1).ne') _).trans_le (q i),
      c.within (.const 1) fun i => le_trans (by simpa [mul_assoc] using (h e.1).2 i) ((one_le_pow₀ (one_le_big _)).trans (q i))⟩⟩,
      d.congr (by simp [Fin.sum_univ_three, x])⟩
  choose y within based using terms
  choose b k ε v bb bk bε priced le eq using within
  have ba := w.bounded_coefficient
  have same (i) : IsConvex fun p => m * H i p - m * H i p := by simpa using IsConvex.zero
  have aρ := stumps.1.scale (.const m) (fun _ => one_pos.trans_le one) same
  have kills {Z : Bool × J → ι → P → ℝ} (k : ∀ e, Polar.Kills R _ _ (Z e)) := IsNegligibleClass.sum (s := univ) fun e _ => ((k e).err ((c e.1).err (f e.1) e.2)).smul (ba e)
  have base (Z) (k : Z ∈ [Y, Y']) : IsNegligibleClass R fun i => cl (Z i) * ξ i - cl (Z i) * (∑ e, a e i • x e i + ρ i) :=
    (kills (Z := fun _ => Z) fun e => (c e.1).kills_base (w.grounded e.1 e.2) Z k).congr fun i => by
      simp only [w.eq, x, mul_add, add_sub_add_right_eq_sub, mul_sum, mul_smul_comm, mul_sub, smul_sub, sum_sub_distrib]
  obtain ⟨L', lin', prim⟩ := w.primitive
  have last := sign (ξ := fun i => ∑ e, a e i • x e i + ρ i) (a := fun e i => a e.1 i * b e.1 e.2 i) (fun i => (convex i).out (mH i)) (normed mH).size w.base.1 w.base.2
    (fun i => add_mem (sum_mem fun e _ => Submodule.smul_mem _ _ (((s e.1).operator e.2).grade i (((c e.1).normed_kept id (f e.1).pos.1 e.2).divisor i))) (w.stumps.1 i))
    ((Bdd.sum fun e _ => ((s e.1).bdd id e.2 ((c e.1).normed_kept id (f e.1).pos.1 e.2)).smul (ba e)).add w.stumps.2.1)
    ((Admits.sum fun e _ => (deep e).1.smul (ba e)).add aρ) (fun e => ⟨(ba _).mul (bb ..).ofReal, w.bounded e.1.1, bk e.1 e.2, bε e.1 e.2⟩) (fun e => priced e.1 e.2)
    (((((Based.sum (s := univ) fun e _ => (based e).smul (ba e)).add
      ((stumps.2.scale (.const m) (fun _ => one_pos.trans_le one) same).mono_base w.base.1.1 (by simpa using w.base.2.1))).add
      ((Based.linear lin aρ w.fibres).mono_base w.base.2.1 (by simpa using w.base.1.1))).add
      (.negl ((near.add ((Bdd.cl (Normed.const (P := P) .majorant)).isNegligibleClass_smul d.1.ofReal)).mul w.stumps.2.1))).congr fun i => by
        rw [Fintype.sum_prod_type (α₁ := Bool × J)]
        simp only [eq, smul_sub, sum_sub_distrib, smul_sum, mul_smul, mul_add, mul_sum, mul_smul_comm]; ring)
    ((Based.sum (s := univ) fun e _ => (Based.linear (lin' e) (deep e).1 w.fibres).smul (ba e)).near
      (((prim.sub (base Y (by simp))).add (kills fun e => (c e.1).kills e.2 (lin' e))).congr fun i => by simp only [mul_sub, smul_sub, sum_sub_distrib]; ring))
    ((w.kills.sub (base Y' (by simp))).congr (by simp))
  filter_upwards [last, close, eventually_all.2 fun e => eventually_all.2 (le e)] with i last close le
  have total := sum_le_card_nsmul univ (fun e : (Bool × J) × Fin 3 => ‖a e.1 i * b e.1 e.2 i‖ ^ 2 * exp (-(half n * t e.1.1 i)) * (ε e.1 e.2 i * big (k e.1 e.2 i) ^ C)) (N i)
    fun e _ => le_trans (by
      have := (bε e.1 e.2).2 i; have := big_pos (k e.1 e.2 i)
      grw [norm_mul, mul_pow, w.coefficient, mul_right_comm (exp _), ← exp_add]; simp) (le e.1 e.2)
  rw [nsmul_eq_mul] at total
  replace close := abs_le.1 ((Complex.abs_re_le_norm _).trans close)
  simp only [Complex.sub_re, x] at close last
  obtain e | e := neg_one_pow_eq_or ℝ (half n) <;> rw [e] at last ⊢ <;> linarith only [close.1, close.2, last, total]

end GaussianTensorProducts.Polar
