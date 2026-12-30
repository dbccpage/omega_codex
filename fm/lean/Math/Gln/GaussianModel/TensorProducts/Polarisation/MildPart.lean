import Gln.GaussianModel.TensorProducts.Polarisation.Slope
import Gln.GaussianModel.TensorProducts.Polarisation.Constructions
import Gln.GaussianModel.TensorProducts.LocalCalculus.Global
import Gln.GaussianModel.TensorProducts.LocalCalculus.Additive
import Gln.GaussianModel.TensorProducts.Base.Fibres
import Mathlib.NumberTheory.Bertrand

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand.Limit Filter Finset Polar

variable {I P ι J : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ} {𝒯 : Theory R P} {ϑ B V W u v b : ι → P → ℝ} {T S : ι → Set P} {X Y : ι → Loc P}

theorem Near.atMost (h : 𝒯.Near u v) : ∀ᶠ δ in faint R, ∀ i, ∀ p ∈ 𝒯.good i, |u i p - v i p| ≤ δ i * majorant p := by
  obtain ⟨δ, d, -, l⟩ := h.exists_pos
  simpa [AtMost] using atMost_of (u := fun i p => |u i p - v i p|) (v := fun _ _ => 0) (S := 𝒯.good) d (by simpa using l)

theorem NullOff.only : 𝒯.NullOff S X → (𝒯.only fun i => (S i)ᶜ).Null X
  | ⟨_, a, b⟩ => (NullOff.le ⟨_, a.full, b.full⟩ le_only).null fun _ _ => And.right

structure IsCycle.Shown (h : 𝒯.IsCycle ϑ B T X) (Y : ι → Loc P) : Prop where
  solid : 𝒯.Solid Y
  null : 𝒯.Null fun i => cut (ϑ i) * X i - Y i
  homog (i) : Homog (half n - 1) (Y i)

theorem IsCycle.isBand (h : 𝒯.IsCycle ϑ B T X) : 𝒯.IsBand B := ⟨h.actual, h.test.1.2.near h.near.symm, h.nonneg⟩
theorem IsBand.isCuttingDivisor_of_isBand (h : 𝒯.IsBand B) : 𝒯.Slim B := ⟨h.1.good, h.2, fun i p _ => h.3 i p⟩

theorem IsBand.only (h : 𝒯.IsBand B) (𝒮 : Theory R P) (S) : (𝒮.only S).Slim B :=
  ⟨(h.1.normed.actual (𝒮.only S)).good, .of_size h.1.size, fun i p _ => h.3 i p⟩

namespace IsCycle.Shown
variable {h : 𝒯.IsCycle ϑ B T X} (y : h.Shown Y)
include y

theorem lives : 𝒯.NullOff T fun i => cut (B i) * Y i := (h.lives.off.congr_null y.null).mul_left (.cut h.isBand.isCuttingDivisor_of_isBand)

theorem below : 𝒯.Null fun i => cut (ϑ i) * (X i - Y i) := (y.null.mul_left (.cut h.test.1)).congr fun _ => by simp only [mul_sub, ← mul_assoc, cut_mul_self]

theorem test : 𝒯.IsTest B Y := Values.test_near (h.test.congr_null y.below y.solid.step) y.solid.tame h.isBand.isCuttingDivisor_of_isBand h.near.symm

theorem evals (v : Normed R V) (l : ∀ i p, 0 ≤ V i p ∧ V i p ≤ B i p) : Evals R 𝒯.good V X V fun i => eval (V i) (Y i) :=
  have e : 𝒯.Near (fun i p => min (V i p) (ϑ i p)) V := (Near.refl.min h.near).trans (.of_eq fun i p _ => min_eq_left (l i p).2)
  (y.solid.evals h.test y.below v (fun i p => (l i p).1) e (by simp)).near e

theorem cert (k : 𝒯.Null fun i => cut (ϑ i) * X i * dv (u i)) (a : 𝒯.Actual v) (e : 𝒯.Near u v) : 𝒯.Cert (fun _ => ∅) B fun i W _ => eval W (Y i) * cl (v i) :=
  ((y.solid.mul (.dv a)).cert h.isBand.isCuttingDivisor_of_isBand ((((k.sub ((Null.near e).mul h.test.tame)).sub (y.null.mul (.dv a.good))).mul_left (.cut h.isBand.isCuttingDivisor_of_isBand)).off.congr
    fun _ => by ring)).congr fun i _ _ _ _ => eval_mul_divisor (y.solid.step i)

theorem operator : Operator R 𝒯.good T B fun i W => eval W (Y i) :=
  ⟨h.actual.normed, h.nonneg, h.le, fun i _ d => by simpa [half, add_comm] using y.solid.mem_grade (y.homog i) d,
    fun e _ _ v w => (y.solid.comp e).supp_sub v w fun _ _ => le_rfl, fun e _ v l =>
      ((y.solid.full (𝒮 := 𝒯.only fun i => (T i)ᶜ)).comp e).err ((h.isBand.only 𝒯 _).comp e) (y.lives.only.comp e) ⟨v, fun k p => (l k p).1, fun k p _ => (l k p).2⟩ fun _ _ => le_rfl⟩

theorem vanishes (s : (𝒯.only S).Slim b) (nb : Normed R b) (z : ∀ i p, 0 ≤ b i p) (k : (𝒯.only S).Null fun i => cut (b i) * Y i) (v : Normed R V) (w : Normed R W)
    (l : ∀ i p, 0 ≤ W i p ∧ W i p ≤ V i p ∧ V i p ≤ B i p) (e : AtMost R (fun i p => V i p - W i p) b (𝒯.only T).good) :
    Err R (𝒯.only S).good V fun i => eval (V i) (Y i) - eval (W i) (Y i) := by
  have ev {U} (u : Normed R U) (o : ∀ i p, 0 ≤ U i p ∧ U i p ≤ V i p) := And.intro
    ((y.evals u fun i p => ⟨(o i p).1, (o i p).2.trans (l i p).2.2⟩).mono (.of_le fun i p => (abs_of_nonneg (o i p).1).trans_le (o i p).2))
    ((Below.refl.near h.near.symm).of_le fun i p _ => (abs_of_nonneg (o i p).1).trans_le ((o i p).2.trans (l i p).2.2))
  have o (i p) : 0 ≤ min (V i p - W i p) (b i p) ∧ min (V i p - W i p) (b i p) ≤ V i p := by simp [l, z]
  have nν := (v.sub w).min nb
  have p := ev v fun i p => ⟨(l i p).1.trans (l i p).2.1, le_rfl⟩
  have q := ev w fun i p => (l i p).imp_right And.left
  have r := ev nν o
  obtain ⟨δ, d, d0, e⟩ := e.out
  exact ((((((p.1.sub_right h.test p.2 q.2 q.1).sub_right h.test (p.2.sub q.2) r.2 r.1).unique (h.test.full.evals_lives ((p.2.sub q.2).sub r.2)
    (((v.sub w).sub nν).actual 𝒯).good h.lives.full ⟨δ, d, fun i p m => by
      have a := e i p m; have b := mul_nonneg (d0 i) (majorant_pos p).le
      rw [Real.norm_eq_abs]; clear * - a b; grind⟩)).shrink fun _ => Set.inter_subset_left).add
    ((y.solid.full (𝒮 := 𝒯.only S)).err s k ⟨nν, fun i p => (o i p).1, by simp⟩ fun i p => (o i p).2))).congr (by simp)

end IsCycle.Shown

namespace Seed
variable (s : 𝒯.Seed J)

theorem fibres {Q : ι → ℝ} (b : Bounded R Q) (j) (l : IsLinear R u) :
    Polar.Kills R (𝒯.only fun i => {p | ∃ q : ℕ, q.Prime ∧ q ≤ Q i ∧ 0 < zp q p}ᶜ).good (s.B j) u := by
  obtain ⟨⟨A, a, legs⟩, C, c, large⟩ := And.intro s.legs s.large
  obtain ⟨N, ⟨bN, one⟩, x, y, w⟩ := (huge_one.and ((huge_ge a).and ((huge_ge c).and (huge_ge b)))).exists
  choose q pr lo hi using fun i => Nat.exists_prime_lt_and_le_two_mul ⌈N i⌉₊ (by simpa using one_pos.trans_le (one i))
  have bq : Bounded R fun i => (q i : ℝ) := ((Bounded.const 2).mul bN.ceil).of_nonneg (by simp) fun i => mod_cast hi i
  have lt (i) := Nat.lt_of_ceil_lt (lo i)
  have two (i) : Real.log 2 ≤ Real.log (q i) := Real.log_le_log two_pos (mod_cast (pr i).two_le)
  have inv := Bounded.inv_of_le (R := R) (Real.log_pos one_lt_two) two
  have ne (i) := Complex.ofReal_ne_zero.2 ((Real.log_pos one_lt_two).trans_le (two i)).ne'
  have zero (i p) (m : p ∉ (𝒯.only fun i => {p | ∃ q : ℕ, q.Prime ∧ q ≤ Q i ∧ 0 < zp q p}ᶜ).good i) : zp (q i) p = 0 :=
    (fibreWeight_nonneg ..).antisymm' (not_lt.1 fun z => m ⟨large i p _ (pr i) ((y i).trans (lt i).le) z, fun ⟨r, a, l, k⟩ =>
      k.ne' (primeFibre_eq_zero_of_ne (pr i) z a (Nat.cast_lt.1 ((l.trans (w i)).trans_lt (lt i))).ne)⟩)
  refine .of_linear l (((Polar.Kills.of_over (.of_convex (fun _ => isConvex_zp₃ _) (boundedSize_zp bq)) (.of_zero zero)).const_mul inv).of_cl fun i => ?_)
    (((Polar.Kills.of_min (.of_convex (fun _ => convex_zp' _) (size_zp' bq)) (.of_zero fun i p m => ?_)).const_mul inv).of_cl fun i => ?_)
  · rw [cl_mul, class_fibreAt (pr i).ne_zero, Complex.ofReal_inv, inv_smul_smul₀ (ne i)]
  · have a := legs j i p _ (pr i) ((x i).trans (lt i).le); have b := zero i p m; have c := (s.cycle j).nonneg i p; have d := zp'_nonneg (q i) p
    clear * - a b c d; grind
  · rw [cl_mul, cl_zp' (pr i).ne_zero, Complex.ofReal_inv, inv_smul_smul₀ (ne i)]

structure Mild where
  Y : J → ι → Loc P
  (v ψ : ι → P → ℝ)
  y : J → Option s.K → ι → P → ℝ
  w : J → Bool → ι → P → ℝ
  Q : ι → ℝ
  r : ι → Need P
  shown (j) : (s.cycle j).Shown (Y j)
  needs : 𝒯.Needs r
  bounded : Bounded R Q ∧ ∀ i, 1 ≤ Q i
  convex (i) : IsConvex (fun p => 𝒯.hodge i p / 8 + v i p) ∧ IsConvex (fun p => Q i * (𝒯.hodge i p / 8 + v i p) - (r i).K p) ∧
    IsConvex fun p => 𝒯.hodge i p / 4 + v i p + ψ i p
  room (i p) : |v i p| ≤ 2 * ψ i p ∧ ∀ j, 2 * s.B j i p ≤ Q i * ψ i p
  size (i p) : |𝒯.hodge i p| + |v i p| + ψ i p ≤ Q i * majorant p ∧ ∀ f ∈ (r i).F, |f.2 p| ≤ Q i * majorant p
  vertical : 𝒯.Vertical ψ
  roof : AtMost R (|ψ · ·|) (fun i p => Q i * |𝒯.roof i p|) 𝒯.good ∧ ∀ j σ, AtMost R (|w j σ · ·|) (fun i p => Q i * |𝒯.roof i p|) 𝒯.good
  machine (j i) : Machine (𝒯.good i) (s.tube j i) (s.B j i) (r i).K (Q i) (r i).δ (r i).F (eval · (Y j i))
  kills (j i) (c : Option s.K → ℝ) : (∀ k, |c k| ≤ 1) →
    Certified (𝒯.good i) (s.B j i) (r i).K (s.B j i) (Q i) (r i).δ (r i).F 0 fun W _ => eval W (Y j i) * cl fun p => ∑ k, c k * y j k i p
  hodge (j i) : cl (𝒯.hodge i) = cl (y j none i) + cl (w j true i) - cl (w j false i)
  near (j k) : 𝒯.Actual (y j (some k)) ∧ 𝒯.Near (s.killer j k) (y j (some k))
  dominates (j i) : Dominates (r i).K (fun p => 2 * s.B j i p) ∧ ∀ σ, Dominates (r i).K (w j σ i) ∧ ∀ p, 0 ≤ w j σ i p

theorem nonempty_mild [Fintype J] : Nonempty s.Mild := by
  choose Y so nu ho using fun j => (s.cycle j).test.tame.exists_solid
  have sh (j) : (s.cycle j).Shown (Y j) := ⟨so j, nu j, ho j _ fun i => ((Homog.cut _).mul ((s.cycle j).homog i)).cast (zero_add _)⟩
  have b (j) := (s.cycle j).isBand
  have aH : 𝒯.Actual 𝒯.hodge := Standard.actual ⟨s.convex, s.size, _, .const 1, by simpa using Below.zero⟩
  choose u gu vu ku using fun j => (s.cycle j).hodge
  choose x ax ex using gu
  choose k ak ek using s.good
  let y (j) (o : Option s.K) : ι → P → ℝ := o.elim (fun i p => 𝒯.hodge i p - x j i p) (k j)
  let w (j) (σ : Bool) (i p) := max ((bif σ then 1 else -1) * x j i p) 0
  have vw (j σ) : 𝒯.Vertical (w j σ) := (((vu j).near (ex j).symm).const_mul (.const _)).max .zero
  have aw (j σ) : 𝒯.Actual (w j σ) := ((ax j).const_mul (.const _)).max .zero (vw j σ)
  have cy (j o) : 𝒯.Cert (fun _ => ∅) (s.B j) fun i W _ => eval W (Y j i) * cl (y j o i) := by
    cases o
    exacts [(sh j).cert (by simpa only [divisor_sub₂] using ku j) (aH.sub (ax j)) (Near.refl.sub (ex j)), (sh j).cert (s.kills ..) (ak ..) (ek ..)]
  choose Q₁ b₁ e₁ using fun j m => ((so j).cert (b j).isCuttingDivisor_of_isBand (sh j).lives).ever (b j) m
  choose Q₂ b₂ e₂ using fun j => ((so j).certificate_symm (sh j).test).ever (b j) 0
  choose Q₃ b₃ e₃ using fun j => ((sh j).cert (((s.flat j).mul (s.cycle j).test.tame).congr fun i => by
    linear_combination s.X j i * dv (s.ϑ j i) * cut_mul_self (s.ϑ j i)) (b j).1 (s.cycle j).near).ever (b j) 0
  choose Q₄ b₄ e₄ using fun j o => (cy j o).ever (b j) 0
  have two (j) := (b j).1.const_mul (.const 2)
  have total := Actual.sum (s := univ) fun j _ => two j
  obtain ⟨r, needs, h⟩ := ((total.const_mul (.const 2)).ever.and (Ever.all fun j => (e₁ j 0).and <| (e₁ j 1).and <| (e₂ j).and <| (e₃ j).and <| (Ever.all (e₄ j)).and <|
    (two j).ever.and (Ever.all fun σ => (aw j σ).ever))).out
  simp only [Set.sdiff_empty] at h
  obtain ⟨v, Λ, vv, sv, bΛ, c⟩ := needs.1.exists_part s.convex s.size
  have inv := Bounded.inv_of_le (R := R) one_pos (c · |>.1)
  have pos (i) := one_pos.trans_le (c i).1
  let ψ (i p) := 2⁻¹ * |v i p| + (Λ i)⁻¹ * ∑ j, 2 * s.B j i p
  have vψ : 𝒯.Vertical ψ := (vv.abs.const_mul (.const _)).add ((Below.sum fun j _ => (b j).2.const_mul (.const 2)).const_mul inv)
  have abs {u : ι → P → ℝ} (h : BoundedSize R u) : BoundedSize R (|u · ·|) := h.of_le (by simp)
  have sψ : BoundedSize R ψ := ((abs sv).mul (.const _)).add (total.size.mul inv)
  obtain ⟨_, bF, lF⟩ := needs.flat.1.size
  obtain ⟨_, bF, -, uF⟩ := bF.exists_uniform Sigma.fst
  obtain ⟨Q, one, lΛ, l₀, size, rψ, l⟩ := (huge_one.and <| (huge_ge bΛ).and <| (huge_ge bF).and <| (huge_size (((abs s.size).add (abs sv)).add sψ)).and <| (huge_below vψ).and <|
    eventually_all.2 fun j => (huge_ge (b₁ j 0)).and <| (huge_ge (b₁ j 1)).and <| (huge_ge (b₂ j)).and <| (huge_ge (b₃ j)).and <|
      (huge_ge ((Bounded.const (Fintype.card (Option s.K) : ℝ)).mul (.sum (s := univ) fun o _ => b₄ j o))).and <| eventually_all.2 fun σ => huge_below (vw j σ)).exists
  have z (i p) (j) (_ : j ∈ univ) := mul_nonneg zero_le_two ((b j).3 i p)
  have z' (i p) := mul_nonneg (inv_pos.2 (pos i)).le (sum_nonneg (z i p))
  refine ⟨Y, v, ψ, y, w, Q, r, sh, needs, one, fun i => ⟨(c i).2.1, ((c i).2.2.add ((c i).2.1.const_mul (sub_nonneg.2 (lΛ i)))).congr fun _ => by ring, ?_⟩,
    fun i p => ⟨by simp only [ψ]; linarith [z' i p], fun j => (single_le_sum (z i p) (mem_univ j)).trans ?_⟩,
    fun i p => ⟨le_of_abs_le (size i p), fun f m => (lF ⟨i, f, m⟩).mono ((le_of_abs_le (uF _)).trans (l₀ i)) p⟩, vψ, ⟨rψ, fun j => (l j).2.2.2.2.2⟩, fun j i => ?_, fun j i a o => ?_,
    fun j i => by simp [y, w, cl_sub, add_sub_assoc, ← cl_parts], fun j o => ⟨ak j o, ek j o⟩, fun j i => ((h i).2 j).2.2.2.2.2.imp_right fun d σ => ⟨d σ, by simp [w]⟩⟩
  · refine (((((h i).1.mono (c i).2.2).1.div_const (pos i).le).div_const zero_le_two).add (((c i).2.1.max ((s.convex i).div_const (c := 8) (by simp))).add
      ((s.convex i).div_const (c := 16) (by simp)))).congr fun p => ?_
    rw [show max (𝒯.hodge i p / 8 + v i p) (𝒯.hodge i p / 8) = 𝒯.hodge i p / 8 + (v i p + |v i p|) / 2 by clear * -; grind]
    have := pos i
    simp only [ψ]; field_simp; ring
  · have := z' i p
    exact (mul_inv_cancel_left₀ (pos i).ne' _).ge.trans (mul_le_mul (lΛ i) (le_add_of_nonneg_left (by positivity)) this (zero_le_one.trans (one.2 i)))
  · obtain ⟨a, b, c, d, -⟩ := (h i).2 j
    exact ⟨eval_zero, a.le ((l j).1 i), b.le ((l j).2.1 i), c.le ((l j).2.2.1 i), d.le ((l j).2.2.2.1 i)⟩
  have e := ((h i).2 j).2.2.2.2.1
  exact ((Certified.sum (s := univ) fun k m => ((e k).smul (a k)).le (by simpa [o k] using single_le_sum (fun k _ => (e k).1) m)).le ((l j).2.2.2.2.1 i)).congr
    fun _ _ _ _ => by simp only [cl_sum, cl_mul, mul_sum, mul_smul_comm]

end Seed
end GaussianTensorProducts.Theory
