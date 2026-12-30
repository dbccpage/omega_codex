import Gln.GaussianModel.RankTwo.Points.Line.AgreementPlaces
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset Polynomial AllFields
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} {α κ : Type} [Finite κ] {f g U : τ → Qbar[X]} {s t e ε v : ℝ} {V : L.Div} {z y : Qbar}

variable (W) in
structure Whole (t : ℝ) (f : τ → Qbar[X]) : Prop where
  short : Short fun i => (f i).natDegree
  size : Coeffs (W.Size (t • W.infty)) f

namespace Whole

theorem mul (h : Whole W s f) (k : Whole W t g) : Whole W (s + t) fun i => f i * g i :=
  ⟨(h.short.add k.short).mono (.of_forall fun _ => natDegree_mul_le), add_smul s t W.infty ▸ h.size.mul k.size h.short fun _ _ => SizeOn.mul⟩

theorem prod {S : Finset α} {f : α → τ → Qbar[X]} {t : α → ℝ} (h : ∀ j ∈ S, Whole W (t j) (f j)) : Whole W (∑ j ∈ S, t j) fun i => ∏ j ∈ S, f j i := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨by simpa using .const 0, by simpa using (IsPoly.one (R := W.Size 0)).coeffs⟩
  | cons j S n k => rw [forall_mem_cons] at h; simpa only [sum_cons, prod_cons] using h.1.mul (k h.2)

theorem adm (h : Whole W t f) : IsPoly Adm f := ⟨h.short, fun n => (h.size n).adm⟩

theorem integral (h : Whole W t f) [d : Fact (W.infty ⊓ V = 0)] : IsPoly (W.Integral V) f :=
  ⟨h.short, fun n => (h.size n).mono_on le_top fun _ m => by simp [eq_zero_of_inf d.1 m]⟩

end Whole

theorem size_eq_neg_meet {ζ : ℕ} {x} (n : (t • meet W z ζ).1 x ≠ 0) : (W.size (ζ - z)).1 x = -(meet W z ζ).1 x := by simp [meet] at n ⊢; grind

theorem vanishes_meet (ζ : ℕ) {n} (r : (Width.N τ).Ratio n t) : W.Vanishes (t • meet W z ζ) fun i => (ζ - z) ^ n i :=
  (SizeOn.pow _ r).mono_on le_rfl fun _ m => by simp [size_eq_neg_meet m]

theorem powers_meet (ζ : ℕ) [Fact (W.infty ⊓ t • meet W z ζ = 0)] : Powers (W.Integral (t • meet W z ζ)) z := by
  simpa using (Powers.nat (R := W.Integral (t • meet W z ζ)) ζ).sub (.of_size fun x m => (size_eq_neg_meet m).trans_le (neg_nonpos.2 (meet_nonneg W x)))

variable (W) in
theorem eventually_finite (z) (p : 0 < t) : ∀ᶠ ζ in atTop, PosDiv (t • meet W z ζ) ∧ Fact (W.infty ⊓ t • meet W z ζ = 0) :=
  (modulus_meet W z).mono fun _ m => let ⟨o, _, _, l⟩ := m.smul p; ⟨o, fact_infty_of_sum o.nonneg l⟩

variable [Q.Linear]

variable (W Q) in
theorem exists_inverse (z) (p : 0 ≤ ε) (pos : 0 < (ε + e) * Q.scale) (q : 0 ≤ e) : ∃ c, ∀ᶠ ζ : ℕ in atTop, ∃ U d, Whole W (e * Q.scale * log ζ + c) U ∧ Bezout Adm (X ^ Q.len e ·) U ∧
    W.Vanishes (((ε + e) * Q.scale) • meet W z ζ) d ∧ ∀ i, X ^ Q.len e i ∣ U i * taylor (ζ : Qbar) (Q.root z ε i) - C (d i) := by
  obtain ⟨d, c, o, h⟩ := exists_poles W z
  refine ⟨e * Q.scale * (c + log 2) + (ε + e) * Q.scale * log 2, ?_⟩
  filter_upwards [h, Nat.cofinite_eq_atTop ▸ (Nat.cast_injective (R := Qbar)).tendsto_cofinite.eventually (eventually_cofinite_ne z),
    eventually_finite W z pos] with ζ ⟨h, _⟩ ne ⟨_, _⟩
  set n := Q.len ε
  set m := Q.len e
  have r := Q.ratio_N (Q.ratio_len q)
  have r' := Q.ratio_N (Q.ratio_add (Q.ratio_len p) (Q.ratio_len q))
  set U := fun i => C ((d : Qbar) ^ m i) * ∑ k ∈ range (m i + 1), X ^ k * (C (((-1) ^ k * (n i + m i).choose k : ℤ) : Qbar) * (X + C (ζ - z)) ^ (m i - k))
  have term (k : τ → ℕ) : W.Size (((ε + e) * Q.scale * log 2) • W.infty) fun i => (((-1) ^ k i * (n i + m i).choose (k i) : ℤ) : Qbar) :=
    .int two_pos r' (.of_forall fun i => by simp; exact mod_cast Nat.choose_le_two_pow ..)
  have short : IsPoly Adm U := (Planes.IsPoly.const (Adm.pow _ (Q.short_len e))).mul <| .sum (Q.short_len e) fun k s => (IsPoly.X_pow s).mul <|
    (Planes.IsPoly.const (term k).adm).mul (.pow (add_mem X_mem_powerRing (C_mem_powerRing.2 (.adm _))) ((Q.short_len e).mono (.of_forall fun _ => Nat.sub_le ..)))
  have size : Coeffs (W.Size ((e * Q.scale) • W.size d + (((ε + e) * Q.scale * log 2) • W.infty + (e * Q.scale) • taylorSize W (ζ - z)))) U :=
    (Coeffs.const (P := W.Size _) (SizeOn.pow _ r)).mul (P'' := W.Size _) (.sum (Q.short_len e) fun k _ => .X_pow_mul ((Coeffs.const (P := W.Size _) (term k)).mul
      (.X_add_C_pow _ r (.of_forall fun _ => Nat.sub_le ..)) (by simpa only [natDegree_C] using .const 0) fun _ _ => SizeOn.mul) _)
      (by simpa only [natDegree_C] using .const 0) fun _ _ => SizeOn.mul
  have dvd (i) : X ^ m i ∣ U i * taylor (ζ : Qbar) (Q.root z ε i) - C (d ^ m i * (ζ - z) ^ (n i + m i)) := by
    have k := add_pow (-X) (X + C (ζ - z)) (n i + m i)
    rw [neg_add_cancel_left, ← sum_range_add_sum_Ico _ (show m i + 1 ≤ _ by omega)] at k
    rw [show taylor (ζ : Qbar) (Q.root z ε i) = (X + C (ζ - z)) ^ n i by simp [Width.root, add_sub_assoc, n], C_mul, mul_assoc, ← mul_sub, C_pow (a := ζ - z), k, sum_mul,
      ← sub_sub, ← sum_sub_distrib]
    refine (dvd_sub (dvd_sum fun k l => ⟨0, ?_⟩) (dvd_sum fun k l => ?_)).mul_left _
    · rw [Nat.add_sub_assoc (by grind), pow_add, neg_pow (X : Qbar[X])]; simp; ring
    · exact ((pow_dvd_pow_of_dvd_of_le (by simp) (by grind)).mul_right _).mul_right _
  refine ⟨U, _, ⟨short.short, fun k => (size k).mono fun x => ?_⟩, ?_, .mul_left ?_ (vanishes_meet ζ r'), dvd⟩
  · have := mul_le_mul_of_nonneg_left (h x) (mul_nonneg q Q.scale_nonneg)
    simp [taylorSize] at this ⊢; linarith
  · have b : IsPoly Adm fun i => C ((d : Qbar)⁻¹ ^ m i * (ζ - z)⁻¹ ^ (n i + m i)) * taylor (ζ : Qbar) (Q.root z ε i) :=
      (Planes.IsPoly.const ((Adm.pow _ (Q.short_len e)).mul (.pow _ (.of_ratio r')))).mul ((IsOper.taylor (.adm _)).poly (.root (.adm _)))
    refine ⟨_, _, (IsMonic.X_pow (R := Adm) (Q.ratio_len q)).quo.poly (IsPoly.one.sub (b.mul short)), b, fun i => ?_⟩
    have one : C ((d : Qbar)⁻¹ ^ m i * (ζ - z)⁻¹ ^ (n i + m i)) * C (d ^ m i * (ζ - z) ^ (n i + m i)) = 1 := by
      rw [← C_mul, inv_pow, inv_pow, ← mul_inv, inv_mul_cancel₀ (by simp [o, sub_ne_zero.2 ne]), C_1]
    obtain ⟨x, k⟩ := dvd i
    generalize C ((d : Qbar)⁻¹ ^ m i * (ζ - z)⁻¹ ^ (n i + m i)) = a at one
    have : 1 - a * taylor (ζ : Qbar) (Q.root z ε i) * U i = X ^ m i * -(a * x) := by linear_combination -one - a * k
    rw [this, mul_divByMonic_cancel_left _ (monic_X_pow _)]; linear_combination -this
  · exact Powers.nat (R := W.Integral _) d (Q.short_len e)

def divided (U : τ → Qbar[X]) (y : Qbar) (n : τ → ℕ) (i : τ) (p : Qbar[X]) : Qbar[X] := U i * taylor y p %ₘ X ^ n i

section
variable {R : (τ → Qbar) → Prop} [PolyClosed R] {L : Lin} [Ranked L] (𝒜 : Acts Q R L) {Y : L.Sub Unit} {x : κ → L.M} {n : τ → ℕ}
  (u : IsPoly R U) (p : Powers R y)
include u p

theorem isOper_divided : IsOper R (divided U y n) := (IsOper.cut n).comp ((IsOper.mul u).comp (.taylor p))

omit [Ranked L] in
theorem divided_mem_polys : 𝒜.oper κ κ (divided U y (Q.len e)) x ∈ 𝒜.polys κ e := by
  refine Lin.Map.mem_image.2 ⟨𝒜.oper κ κ (divided U y (Q.len e)) x, trivial, ?_⟩
  rw [𝒜.cut_eq, Acts.rem, 𝒜.oper_oper_cut (.cut _) (isOper_divided u p)]
  exact DFunLike.congr_fun (𝒜.oper_congr_cut (isOper_divided u p) (.of_forall fun i f _ => by simp [divided, cut_cut_eq])).symm x

omit [Ranked L] in
theorem divided_mem_iff (b : Bezout R (X ^ Q.len e ·) U) (s : 𝒜.Stable Y) : 𝒜.oper κ κ (divided U y (Q.len e)) x ∈ Y.pow κ ↔ x ∈ condition 𝒜 κ y e Y := by
  have d (f : Qbar[X]) {k n} (l : k ≤ n) : X ^ k ∣ f %ₘ X ^ n - f := (pow_dvd_pow _ l).trans (dvd_modByMonic_sub ..)
  have key {U U' g} (u : IsPoly R U) (u' : IsPoly R U') (k : IsPoly R g) (h : ∀ i, X ^ Q.len e i ∣ U' i - g i * U i)
      (m : 𝒜.oper κ κ (divided U y (Q.len e)) x ∈ Y.pow κ) : 𝒜.oper κ κ (divided U' y (Q.len e)) x ∈ Y.pow κ := by
    have t := (IsOper.cut (Q.len e)).comp (.mul k)
    convert 𝒜.oper_mem (κ' := κ) t s m using 1
    rw [𝒜.oper_oper_cut t (isOper_divided u p)]
    refine DFunLike.congr_fun (𝒜.oper_congr_cut (isOper_divided u' p) (.of_forall fun i f _ => ?_)) x
    simp only [divided, cut_cut_eq]
    refine modByMonic_eq_of_dvd_sub (monic_X_pow _) ?_
    convert (((pow_dvd_pow X (min_le_right (Nat.card κ * Q i) _)).trans (h i)).mul_right (taylor y f)).sub ((d (U i * taylor y f) le_rfl).mul_left (g i)) using 1
    ring
  obtain ⟨a, g, -, k, h⟩ := b
  rw [condition, Lin.Map.mem_preimage, show 𝒜.jet κ y e = 𝒜.oper κ κ (divided (fun _ => 1) y (Q.len e)) by unfold divided; simp [Acts.jet]]
  exact ⟨key u .one k fun i => ⟨a i, by linear_combination -h i⟩, key .one u u (by simp)⟩

theorem divided_mem {d} (q : Powers R z) (o : 0 ≤ ε) (k : 𝒜.Kills d) (b : IsPoly R g) (h : ∀ i, X ^ n i ∣ U i * taylor y (Q.root z ε i) - C (d i) * g i)
    (s : 𝒜.Stable Y) (m : x ∈ condition 𝒜 κ z ε Y) : 𝒜.oper κ κ (divided U y n) x ∈ Y.pow κ := by
  have r := IsMonic.root (Q := Q) q o
  have t := isOper_divided (n := n) u p
  rw [𝒜.oper_eq_of_kills k (t.comp r.rem) ((isOper_divided (n := n) b p).comp r.quo) (.of_forall fun i f => ?_), ← 𝒜.oper_rem t r]
  · exact 𝒜.oper_mem t s ((𝒜.jet_mem_iff q o s).1 (Lin.Map.mem_preimage.1 m))
  unfold divided
  rw [C_mul', ← smul_modByMonic, ← add_modByMonic, ← C_mul']
  refine modByMonic_eq_of_dvd_sub (monic_X_pow _) ?_
  convert (h i).mul_right (-taylor y (f /ₘ Q.root z ε i)) using 1
  have := congrArg (taylor y) (modByMonic_add_div f (Q.root z ε i))
  rw [map_add, taylor_mul] at this; linear_combination U i * this

end

theorem mor_divided (F : Frame W Q) (u : Whole W t U) (ζ : ℕ) (n) (o : 0 ≤ v) :
    ((F.oper κ κ (divided U ζ n)).comp (F.cut κ v)).Mor 0 fun _ => (t + v * Q.scale * (log ζ + log 2)) • W.infty := by
  refine F.mor_oper (isOper_divided u.adm (.adm _)) fun j l => .cut ?_ _
  simp only [taylor_X_pow]
  refine u.size.mul (.X_add_C_pow (W := W) (Z := .univ) _ (Q.ratio_N (Q.ratio_len o)) l) u.short fun _ _ a b => (a.mul b).mono ?_
  rw [add_smul, mul_smul (v * _)]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (by simpa using taylorSize_int (W := W) ζ) (mul_nonneg o Q.scale_nonneg))

end RankTwoForms.Points.Line
