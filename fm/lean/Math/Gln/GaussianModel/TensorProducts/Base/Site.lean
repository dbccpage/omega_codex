import Gln.GaussianModel.TensorProducts.Base.Annihilation
import Gln.GaussianModel.TensorProducts.Base.OnePrime
import Gln.GaussianModel.TensorProducts.Polarisation.Defs

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Theory Finset

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R α Q c ω : ι → ℝ} {𝒯 : Theory R P} {ρ σ : ℝ} {q : ι → ℕ} {S : ι → Finset ℕ}
  {u v B Z V V' : ι → P → ℝ} {X : ι → Loc P} {y y' t d : ι → Cls P} {i : ι} {p : P}

namespace Base

structure Fibre (R : ι → ℝ) (u : ι → P → ℝ) : Prop where
  normed : Normed R u
  unit : ∃ a b : ι → ℝ, Bounded R a ∧ Bounded R b ∧ ∀ i, (fun p => u i p - a i * z p - b i * z' p) ∈ units P

namespace Fibre

theorem linear (h : Fibre R u) : IsLinear R u := ⟨h.normed.size, h.unit⟩

protected theorem z : Fibre R fun _ (p : P) => z p :=
  ⟨.const convex_z.isDivisor, _, _, .const 1, .const 0, fun _ => by convert zero_mem (units P) using 2; simp⟩

protected theorem z' : Fibre R fun _ (p : P) => z' p :=
  ⟨.const convex_z'.isDivisor, _, _, .const 0, .const 1, fun _ => by convert zero_mem (units P) using 2; simp⟩

protected theorem zp (b : Bounded R fun i => (q i : ℝ)) (k : ∀ i, q i ≠ 0) : Fibre R fun i (p : P) => zp (q i) p :=
  ⟨.of_convex (fun _ => isConvex_zp₃ _) (boundedSize_zp b), _, _, bounded_log b, .const 0, fun i => by simpa only [zero_mul, sub_zero] using zp_sub_log_mul_z_mem_units (k i)⟩

protected theorem zp' (b : Bounded R fun i => (q i : ℝ)) (k : ∀ i, q i ≠ 0) : Fibre R fun i (p : P) => zp' (q i) p :=
  ⟨.of_convex (fun _ => convex_zp' _) (size_zp' b), _, _, .const 0, bounded_log b, fun i => by simpa only [zero_mul, sub_zero] using zp'_unit (k i)⟩

protected theorem add : Fibre R u → Fibre R v → Fibre R fun i p => u i p + v i p
  | ⟨h, _, _, a, b, e⟩, ⟨k, _, _, a', b', e'⟩ => ⟨h.add k, _, _, a.add a', b.add b', fun i => by convert add_mem (e i) (e' i) using 2; simp only [Pi.add_apply]; ring⟩

theorem const_mul (k : Bounded R c) : Fibre R u → Fibre R fun i p => c i * u i p
  | ⟨h, _, _, a, b, e⟩ => ⟨h.const_mul k, _, _, k.mul a, k.mul b, fun i => by convert (units P).smul_mem (c i) (e i) using 2; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩

protected theorem sub (h : Fibre R u) (k : Fibre R v) : Fibre R fun i p => u i p - v i p := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (k.const_mul (.const (-1)))

theorem div_const (h : Fibre R u) (k : Bounded R fun i => (c i)⁻¹) : Fibre R fun i p => u i p / c i := by simpa only [div_eq_inv_mul] using h.const_mul k

theorem cl_eq (h : Fibre R u) : ∃ a b : ι → ℂ, Bounded R a ∧ Bounded R b ∧ ∀ i, cl (u i) = a i • cl z + b i • cl z' :=
  let ⟨_, _, a, b, e⟩ := h.unit
  ⟨_, _, a.ofReal, b.ofReal, fun i => by have := cl_unit (e i); rw [cl_sub, cl_sub, cl_mul, cl_mul] at this; linear_combination this⟩

end Fibre

theorem negligible_sub_of_eqOn_support (h : Supp R B d) (a : Normed R u) (b : Normed R v) (e : ∀ i p, B i p ≠ 0 → u i p = v i p) :
    IsNegligibleClass R fun i => cl (u i) * d i - cl (v i) * d i :=
  ((Supp.cl (a.sub b) .refl).apart h (NegligibleSize.zero.congr fun i p => by
    obtain z | z := eq_or_ne (B i p) 0; exacts [by simp [z], by simp [e i p z]])).congr fun _ => by rw [cl_sub, sub_mul]

theorem curve_nonneg {q c} (h : 0 ≤ c) (p : P) : 0 ≤ curve q c p := le_min (fibreWeight_nonneg q p) (div_nonneg (zp'_nonneg q p) h)

theorem curve_of_le {q c} (h : 0 < c) (l : zp' q p ≤ c * zp q p) : curve q c p = zp' q p / c := min_eq_right ((div_le_iff₀' h).2 l)

theorem curve_of_ge {q c} (h : 0 < c) (l : c * zp q p ≤ zp' q p) : curve q c p = zp q p := min_eq_left ((le_div_iff₀' h).2 l)

theorem curve_le_tau {q c} (pr : q.Prime) (h : tau p σ ≠ 0) (l : exp σ ≤ c) : curve q c p ≤ tau p σ := by
  obtain e | o := (fibreWeight_nonneg q p).eq_or_lt'
  · exact (min_le_left ..).trans (e.trans_le (tau_nonneg ..))
  have := zp'_nonneg q p
  grw [← (progression pr o h).le h, curve, exp_neg, div_eq_inv_mul]; gcongr

end Base
open Base

variable (𝒯) in
structure Site (ρ : ℝ) (α : ι → ℝ) (S : ι → Finset ℕ) (B : ι → P → ℝ) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1 / 8
  sharp : ∀ i, ∀ p ∈ 𝒯.good i, z p = 0
  bounded : Bounded R fun i => exp |α i|
  primes : ∃ T : ι → ℝ, Bounded R T ∧ ∀ i, ∀ q ∈ S i, q.Prime ∧ q ≤ T i
  good : ∀ i, placesOver (S i) ⊆ 𝒯.good i
  normed : Normed R B
  eq : ∀ i, ∀ p ∈ 𝒯.good i, B i p = strip ρ (α i) p
  nonneg : ∀ i p, 0 ≤ B i p
  legs : ∀ i p, ∀ q ∈ S i, 0 < B i p → 0 < zp' q p → 0 < zp q p

namespace Site
variable (h : Site 𝒯 ρ α S B)
include h

local notation "Fits" => Fit 𝒯 (fun i => strip ρ (α i)) (fun i => near ρ (α i))

theorem prime {q} (m : q ∈ S i) : q.Prime := let ⟨_, _, k⟩ := h.primes; (k i q m).1

theorem card : Bounded R fun i => (#(S i) : ℝ) := let ⟨_, b, k⟩ := h.primes; bounded_card b fun i q m => (k i q m).2

theorem bounded_prime (m : ∀ i, q i ∈ S i) : Bounded R fun i => (q i : ℝ) :=
  let ⟨_, b, k⟩ := h.primes; b.of_nonneg (fun _ => Nat.cast_nonneg _) fun i => (k i _ (m i)).2

theorem comp {κ : Type} (e : κ → ι) : Site (𝒯.comp e) ρ (fun k => α (e k)) (fun k => S (e k)) fun k => B (e k) :=
  let ⟨_, b, k⟩ := h.primes
  ⟨h.pos, h.small, fun _ => h.sharp _, h.bounded.comp e, ⟨_, b.comp e, fun _ => k _⟩, fun _ => h.good _, h.normed.comp e, fun _ => h.eq _, fun _ => h.nonneg _, fun _ => h.legs _⟩

theorem roofed : 𝒯.full.HasVerticalGraphs fun i => |α i| + 1 :=
  hasVerticalGraphs_full h.sharp (fun _ => by positivity) ((h.bounded.mul (.const (exp 1))).congr fun _ => (exp_add ..).symm)

theorem fibre (m : ∀ i, q i ∈ S i) : Fibre R fun i (p : P) => zp (q i) p := .zp (h.bounded_prime m) fun i => (h.prime (m i)).ne_zero

theorem fibre' (m : ∀ i, q i ∈ S i) : Fibre R fun i (p : P) => zp' (q i) p := .zp' (h.bounded_prime m) fun i => (h.prime (m i)).ne_zero

theorem fibre_sum {x : ι → ℕ → ℝ} (b : Bounded R Q) (l : ∀ i, ∀ q ∈ S i, |x i q| ≤ Q i) : Fibre R fun i (p : P) => ∑ q ∈ S i, x i q * zp q p := by
  have k := h.comp (Sigma.fst (β := fun i => S i))
  have c := (b.comp (Sigma.fst (β := fun i => S i))).of_abs_le fun y => l _ _ y.2.2
  refine ⟨.sum_finset (u := fun i q p => x i q * zp q p) h.card ((k.fibre (·.2.2)).normed.const_mul c), _, _,
    .sum_finset (f := fun i q => x i q * log q) h.card (c.mul (bounded_log (k.bounded_prime (·.2.2)))), .const 0, fun i => ?_⟩
  convert sum_mem fun q m => (units P).smul_mem (x i q) (zp_sub_log_mul_z_mem_units (h.prime (i := i) m).ne_zero) using 2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, sum_mul, mul_assoc, zero_mul, sub_zero]

theorem fibre_fibreSum : Fibre R fun i (p : P) => zs (S i) p := by simpa only [one_mul, zs] using h.fibre_sum (x := fun _ _ => 1) (.const 1) (by simp)

theorem over_fibreSum : Over R 𝒯.good fun i => zs (S i) :=
  .of_zero fun i p k => sum_eq_zero fun q m => (fibreWeight_nonneg q p).eq_of_not_lt' fun o => k (h.good i ⟨q, m, h.prime m, o⟩)

theorem normed_deep (b : Bounded R ω) : Normed R fun i => deep (S i) (ω i) (B i) := (h.normed.sub (h.fibre_fibreSum.normed.const_mul b)).max (.const .zero)

theorem normed_curve (m : ∀ i, q i ∈ S i) (one : ∀ i, 1 ≤ c i) : Normed R fun i (p : P) => curve (q i) (c i) p :=
  (h.fibre m).normed.min ((h.fibre' m).div_const (.inv_of_le one_pos one)).normed

theorem on_near : p ∈ near ρ (α i) → ∃ σ, OnGraph ρ (α i) p σ ∧ strip ρ (α i) p = tau p σ ∧ spot (α i) p = σ
  | ⟨σ, l, k⟩ => ⟨σ, ⟨by linarith [h.pos], k⟩, strip_eq h.pos h.small k l, spot_eq k (by linarith [h.small])⟩

theorem exp_le (k : OnGraph ρ (α i) p σ) : exp σ ≤ exp (|α i| + 1) := exp_le_exp.2 (by linarith [abs_le.1 k.le, h.small, le_abs_self (α i)])

theorem of_deep {ω q} (w : 1 ≤ ω) (ne : deep (S i) ω (B i) p ≠ 0) (m : q ∈ S i) :
    zp q p = 0 ∧ zp' q p = 0 ∨ ∃ σ, OnGraph ρ (α i) p σ ∧ 0 < zp q p ∧ ω * zp q p < tau p σ ∧ zp' q p = exp σ * zp q p := by
  have l : ω * zs (S i) p < B i p := by simpa [deep] using ne
  have pos := l.trans_le' (mul_nonneg (by linarith) (setFibre_nonneg _ p))
  obtain e | o := (fibreWeight_nonneg q p).eq_or_lt'
  · exact .inl ⟨e, (zp'_nonneg q p).eq_of_not_lt' fun k => (h.legs i p q m pos k).ne' e⟩
  rw [h.eq i p (h.good i ⟨q, m, h.prime m, o⟩)] at l pos
  rw [zs_eq_zp_of_pos (fun _ => h.prime) m o] at l
  obtain ⟨σ, a, b, k⟩ := exists_of_strip h.pos h.small pos.ne'
  exact .inr ⟨σ, ⟨a.le, b⟩, o, l.trans_le k, zp'_of_branch (h.prime m) o (by nlinarith)⟩

theorem le_of_deep {ω q c} (w : 1 ≤ ω) (ne : deep (S i) ω (B i) p ≠ 0) (m : q ∈ S i) (l : exp (|α i| + 1) ≤ c) : zp' q p ≤ c * zp q p := by
  obtain ⟨a, b⟩ | ⟨σ, k, o, -, e⟩ := h.of_deep w ne m
  · rw [a, b, mul_zero]
  · grw [e, h.exp_le k, l]

theorem fits_of_abs_le_mul_tau (g : Normed R V) (b : Bounded R Q) (l : ∀ i, ∀ p ∈ 𝒯.good i, ∀ σ, OnGraph ρ (α i) p σ → B i p = tau p σ → |V i p| ≤ Q i * tau p σ) : Fits V :=
  ⟨(g.actual 𝒯).good, Q, b, fun i p m k => let ⟨σ, o, e, _⟩ := h.on_near k; (l i p m σ o ((h.eq i p m).trans e)).trans_eq (congrArg _ e.symm)⟩

theorem fits_deep_of_one_le (b : Bounded R ω) (w : ∀ i, 1 ≤ ω i) : Fits fun i => deep (S i) (ω i) (B i) := h.fits_of_abs_le_mul_tau (h.normed_deep b) (.const 1) fun i p _ σ _ e => by
  have := mul_nonneg (zero_le_one.trans (w i)) (setFibre_nonneg (S i) p)
  rw [deep, abs_of_nonneg (le_max_right ..), one_mul, e]; exact max_le (by linarith) (tau_nonneg ..)

omit h in
theorem one_le (l : ∀ i, exp (|α i| + 1) ≤ c i) (i) : 1 ≤ c i := (one_le_exp (by positivity)).trans (l i)

theorem fits_curve_of_exp_le (m : ∀ i, q i ∈ S i) (l : ∀ i, exp (|α i| + 1) ≤ c i) : Fits fun i => curve (q i) (c i) :=
  h.fits_of_abs_le_mul_tau (h.normed_curve m (one_le l)) (.const 1) fun i p _ σ k _ => by
    rw [abs_of_nonneg (curve_nonneg (by linarith [one_le l i]) p), one_mul]; exact curve_le_tau (h.prime (m i)) k.ne ((h.exp_le k).trans (l i))

omit h in
theorem under_curve (m : ∀ i, q i ∈ S i) (l : ∀ i, 1 ≤ c i) : Under R (fun i (p : P) => curve (q i) (c i) p) fun i => zs (S i) :=
  .of_le fun i p => (abs_of_nonneg (curve_nonneg (by linarith [l i]) p)).trans_le ((min_le_left ..).trans (primeFibre_le_setFibre (m i) p))

variable (x : Carried 𝒯 (fun i => strip ρ (α i)) (fun i => near ρ (α i)) X) (o : Over R 𝒯.good Z)
include x o

theorem kill_fibre (f : Fits V) (k : Evals R 𝒯.good Z X V y) (l : Fibre R v) : IsNegligibleClass R fun i => cl (v i) * y i := by
  obtain ⟨_, _, a, b, e⟩ := l.cl_eq
  exact (((x.kill_zero f k o Fibre.z.normed fun i p m _ _ => h.sharp i p m).smul a).add
    ((x.kill_zero f k o Fibre.z'.normed fun _ _ _ ⟨_, _, t⟩ _ => z'_of_tau t).smul b)).congr fun i => by rw [e, add_mul, smul_mul_assoc, smul_mul_assoc]

theorem negligible_band_mul (f : Fits V) (k : Evals R 𝒯.good Z X V y) : IsNegligibleClass R fun i => cl (B i) * y i :=
  have s := (slim_abs_of_good f.good).min x.test.slim
  x.kill f k o h.normed <| (((h.roofed.null_strip (α := α) h.pos (fun _ => by linarith [h.small]) s fun _ _ _ ne =>
    (z_eq_zero_of_band_ne_zero fun e => ne ((congrArg _ (div_eq_zero_iff.2 (.inl e))).trans (min_eq_right (abs_nonneg _)))).2).add
    ((Null.near (𝒯 := 𝒯.full) (.of_eq h.eq)).mul_left (.cut s))).mul x.lives.tame).congr fun _ => by ring

variable (m : ∀ i, q i ∈ S i) (l : ∀ i, exp (|α i| + 1) ≤ c i)
include m l

theorem curve_congr (f : Fits V) (f' : Fits V') (k : Evals R 𝒯.good Z X V y) (k' : Evals R 𝒯.good Z X V' y')
    (e : ∀ i p σ, OnGraph ρ (α i) p σ → B i p = tau p σ → c i * zp (q i) p < zp' (q i) p → V i p = V' i p) :
    IsNegligibleClass R fun i => cl (curve (q i) (c i)) * y i - cl (curve (q i) (c i)) * y' i := by
  have v := (h.fibre' m).div_const (.inv_of_le one_pos (one_le l))
  refine ((x.kill_zero (f.sub f') (x.sub f f' k k') o ((h.normed_curve m (one_le l)).sub v.normed) fun i p g t ne => ?_).add
    (h.kill_fibre x o (f.sub f') (x.sub f f' k k') v)).congr fun _ => by rw [cl_sub]; ring
  obtain ⟨σ, a, b, -⟩ := h.on_near t
  exact sub_eq_zero.2 (curve_of_le (by linarith [one_le l i]) (not_lt.1 fun far => ne (sub_eq_zero.2 (e i p σ a ((h.eq i p g).trans b) far))))

variable (un : Under R (fun i => zs (S i)) Z) (b : Bounded R ω) (w : ∀ i, 1 ≤ ω i)
include un b w

theorem curve_deep (k : Evals R 𝒯.good Z X (fun i => curve (q i) (c i)) t) : IsNegligibleClass R fun i => cl (curve (q i) (c i)) * t i + cl (deep (S i) (ω i) (B i)) * t i := by
  have nz (i p) := mul_nonneg (zero_le_one.trans (w i)) (setFibre_nonneg (S i) (p : P))
  have g := h.normed.sub (h.normed_deep b)
  have eq (i p) : B i p - deep (S i) (ω i) (B i) p = min (B i p) (ω i * zs (S i) p) := by unfold deep; grind
  have ab (i p) : |B i p - deep (S i) (ω i) (B i) p| = min (B i p) (ω i * zs (S i) p) := by rw [eq, abs_of_nonneg (le_min (h.nonneg i p) (nz i p))]
  have f := h.fits_of_abs_le_mul_tau g (.const 1) fun i p _ σ _ e => by rw [ab, e, one_mul]; exact min_le_left ..
  have u := (Under.of_le_mul b fun i p => (ab i p).trans_le (min_le_right ..)).trans un
  obtain ⟨y, e⟩ := x.exists_evals f g u
  have f' := h.fits_curve_of_exp_le m l
  refine (((h.curve_congr x o m l f' f k e fun i p σ a e far => ?_).add (x.symm f f' e k g (h.normed_curve m (one_le l)) u ((under_curve m (one_le l)).trans un) o)).add
    (h.negligible_band_mul x o f' k)).congr fun _ => by rw [cl_sub]; ring
  have z := fibreWeight_nonneg (q i) p
  rw [eq, e, tau_of_trunk (h.prime (m i)) a.ne (far.trans_le' (by grw [h.exp_le a, l])), curve_of_ge (by linarith [one_le l i]) far.le, min_eq_left]
  exact (primeFibre_le_setFibre (m i) p).trans (le_mul_of_one_le_left (setFibre_nonneg ..) (w i))

omit un in
theorem deep_mul (k : Evals R 𝒯.good Z X V y) (k' : Evals R 𝒯.good (fun i => deep (S i) (ω i) (B i)) X (fun i => deep (S i) (ω i) (B i)) d)
    (f : Fits V) (g : Normed R V) (u : Under R V Z) (g' : Normed R v) (e : ∀ i p, deep (S i) (ω i) (B i) p ≠ 0 → V i p = v i p) :
    IsNegligibleClass R fun i => cl (deep (S i) (ω i) (B i)) * y i - cl (v i) * d i :=
  (x.symm f (h.fits_deep_of_one_le b w) k k' g (h.normed_deep b) u .refl o).trans (negligible_sub_of_eqOn_support k'.supp g g' e)

theorem point (k : Evals R 𝒯.good Z X V y) (k' : Evals R 𝒯.good (fun i => deep (S i) (ω i) (B i)) X (fun i => deep (S i) (ω i) (B i)) d) (f : Fits V)
    (e : ∀ i p σ, OnGraph ρ (α i) p σ → c i * zp (q i) p < zp' (q i) p → V i p = zp (q i) p) :
    IsNegligibleClass R fun i => cl (curve (q i) (c i)) * y i + cl (fun p => zp' (q i) p / c i) * d i := by
  have f' := h.fits_curve_of_exp_le m l
  have g := h.normed_curve m (one_le l)
  have u := (under_curve m (one_le l)).trans un
  have pos (i) : 0 < c i := by linarith [one_le l i]
  obtain ⟨t, a⟩ := x.exists_evals f' g u
  exact (((h.curve_congr x o m l f f' k a fun i p σ k _ far => (e i p σ k far).trans (curve_of_ge (pos i) far.le).symm).add (h.curve_deep x o m l un b w a)).sub
    (h.deep_mul x o m l b w a k' f' g u ((h.fibre' m).div_const (.inv_of_le one_pos (one_le l))).normed
      fun i p ne => curve_of_le (pos i) (h.le_of_deep (w i) ne (m i) (l i)))).congr fun _ => by ring

end Site
end GaussianTensorProducts
