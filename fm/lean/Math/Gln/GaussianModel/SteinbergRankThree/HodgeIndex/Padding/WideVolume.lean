import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.Main
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.Saturation
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

attribute [local irreducible] Family.vol Family.inter Family.hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {H : V.Cl} {η Λ ε : ℝ}

namespace Pads
variable {𝓕 : Family V} {N L X q : ℕ → Sys Ω} {a b c h : ℝ} {u : ℕ → ℕ}

private theorem le_of_nat (h : ∀ s : ℕ, s * (a - b) ≤ c) : a ≤ b := not_lt.1 fun l =>
  let ⟨s, p⟩ := exists_nat_gt (c / (a - b))
  (h s).not_gt ((div_lt_iff₀ (sub_pos.2 l)).1 p)

theorem Good.inter_le (g : Good 𝓕 N L a) (n : 𝓕.Rational N) (v : 𝓕.vol N = 1) (x : 𝓕.Rational X) : 𝓕.inter L X ≤ a * 𝓕.inter N X :=
  le_of_nat (c := 𝓕.inter N X ^ 2 / 2) fun s => by
    have l := g.rational
    have := vol_mul_vol_le n ((l.pow s).mul x)
    have i := inter_nonneg n l
    have j := inter_nonneg n x
    grw [v, vol_mul (l.pow s) x, inter_mul n (l.pow s) x, inter_pow n l, inter_pow_left l x, Family.vol_pow l, g.vol n v, g.degree] at this
    linarith [vol_nonneg x]

variable (V) in
theorem eventually_wide (h0 : 0 < h) (h1 : h ≤ 1) (D : ℝ) : ∀ᶠ γ in 𝓝 (0 : ℝ), ∀ (𝓕 : Family V) N X A i v, EventuallyHasRoof 𝓕 N A i γ → 1 ≤ γ * A →
    (1 - γ) * A ≤ i → (∀ j, 𝓕.Pure (N ^ j) ∧ 𝓕.Pure (N ^ j * X)) → 𝓕.vol (N ^ A * X) = v → v < D * A ^ 2 → ∀ Λ ≥ 0,
      ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in V.pads (A * 𝓕.unit n), |𝓕.term X Λ (n, p) - min v Λ| ≤ h * (4 * v + Λ) := by
  filter_upwards [eventually_lower V (β := h ^ 2 / 14) (by positivity) (by nlinarith) D] with γ lower 𝓕 N X A i v r big near pure vol lt Λ l
  have x : 𝓕.Rational X := by simpa using (pure 0).2.rational
  have a0 : (0 : ℝ) < A := A.cast_nonneg.lt_of_ne' fun z => by linarith [z ▸ big]
  have n := r.rational
  have m := (n.pow A).mul x
  have v0 := (pow_pos a0 2).trans_le ((sq_le_vol n r.vol x A).trans vol.le)
  refine eventually_of_pads ?_
  filter_upwards [lower 𝓕 N X A i v r big near pure vol lt, r.late, x.hullIn_le_sqrt a0, 𝓕.pads_over fun n => mul_pos a0 (𝓕.unit_pos n)]
    with L ⟨stable, lower⟩ ⟨g, _⟩ own ⟨_, z⟩
  have y := g.rational.mul x
  obtain ⟨K, σ, s, high, few⟩ := exists_hasShare_hullIn_le (u := v * (1 + h) ^ 2) y z own (by positivity) l
  have small : σ ≤ h := by
    obtain rfl | pos := s.nonneg.eq_or_lt
    · exact h0.le
    obtain ⟨Q, q, chain⟩ := (within s).chain' y
    have k := s.rational y pos
    have a : v * (1 + h) ≤ 𝓕.inter (N ^ A * X) K :=
      le_of_sq_le_sq (by linear_combination vol_mul_vol_le m k + v * high pos - 𝓕.vol K * vol) (inter_nonneg m k)
    have b : (1 - σ) * (v - 𝓕.inter (N ^ A * X) Q) ≤ h ^ 2 * v := by
      obtain rfl | p := s.le_one.eq_or_lt
      · rw [sub_self, zero_mul]; positivity
      have b := sum_hull_le (s := {()}) (c := fun _ => (√v)⁻¹) (Λ := fun _ => v) (q p).1 (by simp) (by simp [v0.le]) fun u z => by
        rw [Finset.sum_singleton, inv_mul_le_iff₀ (by positivity), ← Real.sqrt_mul v0.le]
        exact Real.le_sqrt_of_sq_le (by rw [sq]; gcongr <;> simp)
      grw [Finset.sum_singleton, inv_mul_le_iff₀ (by positivity)] at b
      have c := sqrt_le_inter m (q p).1
      have := sub_pos.2 p
      rw [vol] at c
      linear_combination (q p).2 v v0.le + stable + (1 - σ) * (b + c)
    replace chain := chain _ m
    rw [inter_mul m g.rational x, mul_inter (n.pow A) x g.rational, mul_inter (n.pow A) x x, inter_self x, inter_pow_left n g.rational, inter_pow_left n x,
      inter_comm x g.rational] at chain
    exact le_of_mul_le_mul_left
      (by linear_combination chain + σ * a + b + (A : ℝ) * g.degree + g.inter_le n r.vol x + vol - vol_pow_mul n r.vol x A) (mul_pos v0 h0)
  refine ((tendsto_hullIn y.over z l).sub_const _).abs.eventually_le_const ?_
  have f := isHull_hullIn y.over.sourced z
  generalize 𝓕.hullIn _ _ = F at f lower few ⊢
  have := mul_le_mul_of_nonneg_right small l
  have := mul_le_mul_of_nonneg_left h1 (mul_pos h0 v0).le
  have := mul_pos h0 v0
  have := mul_nonneg h0.le l
  obtain c | c := le_total v Λ
  · rw [min_eq_left c, abs_lt]; constructor <;> linarith [f.mono v0.le c]
  · rw [min_eq_right c, abs_lt]; constructor <;> linarith [f.le_add l c, f.le l]

theorem pure_fixed {X : Sys Ω} (w : 0 < η) (unit : ∀ n, 𝓕.unit n = η * u n) (x : V.Finite X) :
    𝓕.Pure (fun n => X ^ u n) ∧ 𝓕.vol (fun n => X ^ u n) = η⁻¹ ^ 2 * (V.cls X ⬝ V.cls X) :=
  pure_pow x (Variety.hasVolume x) (tendsto_const_nhds.congr fun n => by rw [eq_div_iff (𝓕.unit_pos n).ne', unit, inv_mul_cancel_left₀ w.ne'])

theorem inter_fixed {X : Sys Ω} (w : 0 < η) (unit : ∀ n, 𝓕.unit n = η * u n) (one : H ⬝ H = 1) (t : Tendsto (fun n => V.cls (q n)) 𝓕.𝒰 (𝓝 (η • H)))
    (fin : ∀ n, V.Finite (q n)) (r : 𝓕.Rational fun n => q n ^ u n) (v : 𝓕.vol (fun n => q n ^ u n) = 1) (x : V.Finite X) :
    𝓕.inter (fun n => q n ^ u n) (fun n => X ^ u n) = η⁻¹ * (H ⬝ V.cls X) := by
  have le {X} (x : V.Finite X) : 𝓕.inter (fun n => q n ^ u n) (fun n => X ^ u n) ≤ η⁻¹ * (H ⬝ V.cls X) := by
    obtain ⟨⟨y, -⟩, e⟩ := pure_fixed w unit x
    have cls (n) : V.cls (q n ^ u n * X ^ u n) = 𝓕.unit n • η⁻¹ • (V.cls (q n) + V.cls X) := by
      rw [← mul_pow, Variety.cls_pow ((fin n).mul x), Variety.cls_mul (fin n) x, smul_smul, unit]; congr 1; field
    have t := (t.add_const (V.cls X)).const_smul η⁻¹
    rw [smul_add, inv_smul_smul₀ w.ne'] at t
    have : 𝓕.vol ((fun n => q n ^ u n) * fun n => X ^ u n) ≤ (H + η⁻¹ • V.cls X) ⬝ (H + η⁻¹ • V.cls X) := le_of_forall_sub_le fun ε e => by
      refine ge_of_tendsto (((continuous_id.hodgeDot continuous_id).tendsto _).comp t) ((vol_le_cls (r.mul y) (B := ‖H + η⁻¹ • V.cls X‖ + 1) ?_ e).mono fun n h => ?_)
      · filter_upwards [t.norm.eventually_le_const (lt_add_one _)] with n h
        have p := (𝓕.unit_pos n).le
        exact ⟨((fin n).pow _).mul (x.pow _), by grw [Pi.mul_apply, cls, norm_smul_of_nonneg p, h, mul_comm]⟩
      · rw [Pi.mul_apply, cls, smul_dot, dot_smul] at h
        exact le_of_mul_le_mul_right (h.trans_eq (by dsimp; ring)) (𝓕.sq_unit_pos n)
    simp only [vol_mul r y, v, e, add_dot, dot_add, smul_dot, dot_smul, one, dot_comm _ H] at this
    linarith
  have y := (pure_fixed w unit x).1.rational
  refine (le x).antisymm (le_of_nat (c := 𝓕.inter (fun n => q n ^ u n) (fun n => X ^ u n) ^ 2 / 2) fun s => ?_)
  have := (isClosed_le (f := fun a : V.Cl => η⁻¹ ^ 2 * (((s : ℝ) • a + V.cls X) ⬝ ((s : ℝ) • a + V.cls X)))
    (g := fun a => (η⁻¹ * (H ⬝ (s : ℝ) • a) + 𝓕.inter (fun n => q n ^ u n) (fun n => X ^ u n)) ^ 2) (by fun_prop) (by fun_prop)).mem_of_tendsto t
    (.of_forall fun m => by
      have f := (fin m).pow s
      have z := (pure_fixed w unit f).1.rational
      have e := (pure_fixed w unit (f.mul x)).2
      simp only [mul_pow] at e
      rw [Set.mem_ofPred, ← Variety.cls_pow (fin m), ← Variety.cls_mul f x, ← e]
      refine le_trans (by rw [v, one_mul]; rfl) ((vol_mul_vol_le r (z.mul y)).trans (pow_le_pow_left₀ (inter_nonneg r (z.mul y)) ?_ 2))
      grw [inter_mul r z y, le f])
  simp only [Set.mem_ofPred, add_dot, dot_add, smul_dot, dot_smul, one, dot_comm _ H] at this
  generalize 𝓕.inter _ _ = c at this ⊢
  linear_combination (norm := (apply le_of_eq; field)) (this + η⁻¹ ^ 2 * Variety.cls_dot_nonneg (V := V) X X) / 2

end Pads

variable (a : V.IsAdditive) (one : H ⬝ H = 1) (t : ∀ η > (0 : ℝ), Tendsto (fun p => V.cls p.1) (V.pads η) (𝓝 (η • H)))
include a one t

open Pads in
theorem Variety.frequently_hull_pads {ι : Type} [Finite ι] {X : ι → Sys Ω} {Λ : ι → ℝ} (x : ∀ i, V.Finite (X i)) (w : 0 < η) (l : ∀ i, 0 ≤ Λ i) (e : 0 < ε) :
    ∃ᶠ m : ℕ in atTop, ∀ i, ∀ᶠ p in V.pads (η * m),
      |(p.1 * X i ^ m).hull V.const (p.2 * m ^ 2 * Λ i) / (p.2 * m ^ 2) - min ((η • H + V.cls (X i)) ⬝ (η • H + V.cls (X i))) (Λ i)| ≤ ε := by
  obtain ⟨v, sq⟩ : ∃ v : ι → ℝ, ∀ i, (η • H + V.cls (X i)) ⬝ (η • H + V.cls (X i)) = v i := ⟨_, fun _ => rfl⟩
  obtain ⟨h, h0, h1, h2⟩ := ((eventually_le_nhds one_pos).and
    (eventually_all.2 fun i => ((continuous_mul_const (4 * v i + Λ i)).tendsto 0).eventually_le_const (u := ε) (by simpa))).exists_gt
  obtain ⟨γ, γ0, γ1, wide⟩ := ((eventually_lt_nhds one_pos).and (eventually_all.2 fun i => eventually_wide V h0 h1 (v i / η ^ 2 + 1))).exists_gt
  obtain ⟨q, 𝓕, u, A, i, fin, unit, n, big, near, roof⟩ := exists_roofed (T := fun n q => dist (V.cls q) (η • H) < 1 / (n + 1)) a w γ0 γ1 one_pos
    fun n => Metric.tendsto_nhds.1 (t η w) _ (by positivity)
  obtain ⟨k, ⟨r, -⟩, p, pure⟩ := (roof.and (slow_pos.and (eventually_all.2 fun o => eventually_countable_forall.2 fun j =>
    (n.pow j).slow_pure.and ((n.pow j).mul (pure_fixed w unit ((x o).pow A)).1.rational).slow_pure))).exists
  have a0 := pos_of_mul_pos_right (one_pos.trans_le big) γ0.le
  replace unit (n) : (𝓕.scale k).unit n = η * (u n * k n : ℕ) := by simp only [𝓕.unit_scale p, unit, Nat.cast_mul, mul_assoc]
  generalize 𝓕.scale k = 𝓖 at *
  simp only [← pow_mul] at r
  have cast (n) : ((A * (u n * k n) : ℕ) : ℝ) = A / η * 𝓖.unit n := by push_cast [unit]; field
  refine (tendsto_natCast_atTop_iff.1 ((𝓖.large.const_mul_atTop (div_pos a0 w)).congr fun n => (cast n).symm)).frequently (eventually_all.2 fun o => ?_).frequently
  obtain ⟨⟨y, -⟩, vol⟩ := pure_fixed w unit ((x o).pow A)
  rw [sq]
  filter_upwards [wide o 𝓖 _ (fun n => (X o ^ A) ^ (u n * k n)) A i ((A / η) ^ 2 * v o) r big near
    (fun j => by simpa only [Pi.mul_def, Pi.pow_def, mul_pow, pow_mul, pow_right_comm _ j] using And.intro (pure o j).1.1 (pure o j).2.1)
    (by
      rw [vol_pow_mul r.rational r.vol y, vol, inter_fixed w unit one ((tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        (fun n => (fin n).1.le) tendsto_one_div_add_atTop_nhds_zero_nat)).mono_left 𝓖.le_atTop) (fun n => (fin n).2) r.rational r.vol ((x o).pow A)]
      simp only [← sq, cls_pow (x o), add_dot, dot_add, smul_dot, dot_smul, one, dot_comm _ H]
      field)
    (by linear_combination pow_pos a0 2) ((A / η) ^ 2 * Λ o) (mul_nonneg (sq_nonneg _) (l o))] with n h'
  rw [cast, ← mul_assoc η, mul_div_cancel₀ _ w.ne']
  filter_upwards [h', 𝓖.pad_over a0 n] with p h' ⟨_, z⟩
  have := 𝓖.unit_pos n
  rw [pow_mul, show p.2 * (A / η * 𝓖.unit n) ^ 2 * Λ o = p.2 * 𝓖.unit n ^ 2 * ((A / η) ^ 2 * Λ o) by ring]
  rw [← mul_min_of_nonneg _ _ (sq_nonneg _), Family.term] at h'
  rw [abs_le] at h' ⊢
  exact ⟨by linear_combination (norm := (apply le_of_eq; field)) h'.1 / (A / η) ^ 2 + h2 o,
    by linear_combination (norm := (apply le_of_eq; field)) h'.2 / (A / η) ^ 2 + h2 o⟩

theorem Variety.frequently_hull_pad {X : Sys Ω} (x : V.Finite X) (w : 0 < η) (l : 0 ≤ Λ) (e : 0 < ε) : ∃ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m),
    |(p.1 * X ^ m).hull V.const (p.2 * m ^ 2 * Λ) / (p.2 * m ^ 2) - min ((η • H + V.cls X) ⬝ (η • H + V.cls X)) Λ| ≤ ε :=
  (frequently_hull_pads a one t (fun _ : Unit => x) w (fun _ => l) e).mono fun _ h => h ()

end SteinbergRankThree.Hodge
