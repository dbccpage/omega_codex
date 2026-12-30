import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Basic

noncomputable section
namespace GaussianTensorProducts.Polar.IsPolarisationBoundedCost
open Grand.Limit Real Finset

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ} {y : ι → Cls P}

theorem sq_eq_zero {u v : P → ℝ} (a : IsConvex u) (b : IsConvex v) (e : cl v = (log (2 : ℕ) : ℂ) • cl u) (h : ∀ p, u p = 0 ∨ v p = 0) : cl u * cl u = 0 := by
  have := cl_mul_cl a.isDivisor b.isDivisor h
  rwa [e, mul_smul_comm, smul_eq_zero_iff_right (Complex.ofReal_ne_zero.2 (log_pos (by simp)).ne')] at this

theorem cube_eq_zero (a b : ℝ) : cl (fun p : P => a * z p + b * z' p) ^ 3 = 0 := by
  have x := sq_eq_zero convex_z (isConvex_zp₃ 2) (class_fibreAt two_ne_zero) fun p : P => (fibreWeight_nonneg 2 p).lt_or_eq'.imp_left z_eq_zero_of_zp_pos
  have y := sq_eq_zero convex_z' (convex_zp' 2) (cl_zp' two_ne_zero) fun p : P => (zp'_nonneg 2 p).lt_or_eq'.imp_left z_eq_zero_of_zp_pos
  rw [cl_add, cl_mul, cl_mul]
  exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m := 2) (n := 2) (by rw [smul_pow, sq (cl _), x, smul_zero])
    (by rw [smul_pow, sq (cl _), y, smul_zero]) le_rfl

def Lin (L : P → ℝ) : Prop := ∃ a b : ℝ, (fun p => L p - a * z p - b * z' p) ∈ units P

def Low (Y : P → ℝ) : Prop := IsConvex Y ∧ ∃ L, Lin L ∧ ∀ p, Y p ≤ L p

theorem _root_.GaussianTensorProducts.IsLinear.lin {L : ι → P → ℝ} (h : IsLinear R L) (i) : Lin (L i) := let ⟨_, _, _, _, _, m⟩ := h; ⟨_, _, m i⟩
theorem _root_.GaussianTensorProducts.Polar.IsBase.low {Y : ι → P → ℝ} (h : IsBase R Y) (i) : Low (Y i) := let ⟨_, l, e⟩ := h.le; ⟨h.1 i, _, l.lin i, e i⟩

theorem _root_.GaussianTensorProducts.Polar.IsBase.add {Y Z : ι → P → ℝ} : IsBase R Y → IsBase R Z → IsBase R fun i p => Y i p + Z i p
  | ⟨c, s, _, l, e⟩, ⟨c', s', _, l', e'⟩ => ⟨fun i => (c i).add (c' i), s.add s', _, l.add l', fun i p => add_le_add (e i p) (e' i p)⟩

theorem _root_.GaussianTensorProducts.Polar.IsBase.const_mul {Y : ι → P → ℝ} {M : ι → ℝ} (h : IsBase R Y) (b : Bounded R M) (z : ∀ i, 0 ≤ M i) : IsBase R fun i p => M i * Y i p :=
  let ⟨c, s, _, l, e⟩ := h; ⟨fun i => (c i).const_mul (z i), s.mul b, _, l.const_mul b, fun i p => mul_le_mul_of_nonneg_left (e i p) (z i)⟩

theorem Lin.le {L : P → ℝ} : Lin L → ∃ u ∈ units P, ∀ᶠ q in Filter.atTop, IsConvex (fun p => L p + q * (z p + z' p)) ∧ ∀ p, L p - u p ≤ q * (z p + z' p)
  | ⟨a, b, m⟩ => ⟨_, m, by
    filter_upwards [Filter.eventually_ge_atTop |a|, Filter.eventually_ge_atTop |b|] with q x y
    refine ⟨(((convex_z.dominates.mul x).add (convex_z'.dominates.mul y)).add_unit m).1.congr fun _ => by ring, fun p => ?_⟩
    nlinarith [z_nonneg p, z'_nonneg p, le_of_abs_le x, le_of_abs_le y]⟩

theorem Low.deg_eq {V L Y Z K : P → ℝ} (a : Low Y) (b : Low Z) (l : Lin L) (d : IsDivisor V) (pos : ∀ p, 0 ≤ V p) (le : ∀ p, V p ≤ L p) (k : IsConvex K) (j : ℕ) :
    ∀ x ∈ nefClasses P, deg (cl V * cl Y * x * (cl K + cl Z) ^ j) = deg (cl V * cl Y * x * cl K ^ j) := by
  have key (x) (m : x ∈ nefClasses P) : deg (cl V * cl Y * cl Z * x) = 0 := by
    obtain ⟨⟨c, _, f, e⟩, c', _, f', e'⟩ := And.intro a b
    obtain ⟨⟨u, i, h⟩, ⟨u', i', h'⟩, _, -, g⟩ := And.intro f.le (And.intro f'.le l.le)
    obtain ⟨q, ⟨-, h⟩, ⟨-, h'⟩, ⟨g, -⟩, o⟩ := (h.and (h'.and (g.and (Filter.eventually_ge_atTop 0)))).exists
    obtain ⟨_, _, v, rfl⟩ := exists_prod m
    obtain ⟨s, t, l⟩ := l
    have := deg_eq_zero_of_cube g (Eq.trans (congrArg (· ^ 3) (by rw [← sub_eq_zero, ← cl_sub, ← cl_unit l]; exact cl_congr fun _ => by ring))
      (cube_eq_zero (s + q) (t + q))) d (fun p => by rw [abs_of_nonneg (pos p)]; nlinarith [le p, z_nonneg p, z'_nonneg p]) (c.sub_unit i) (c'.sub_unit i')
      (fun p => by dsimp; linarith [e p, h p, pos p, le p]) (fun p => by dsimp; linarith [e' p, h' p, pos p, le p])
      (prod_mem_grade (s := univ) fun i _ => IsConvex.isDivisor (v i))
    rwa [cl_sub, cl_sub, cl_unit i, cl_unit i', sub_zero, sub_zero] at this
  induction j with
  | zero => simp
  | succ j ih =>
    intro x m
    have e := congrArg₂ (· + ·) (ih _ (mul_mem m (nef k))) (key _ (mul_mem m (pow_mem (nef (k.add b.1)) j)))
    rw [← map_add, add_zero, cl_add] at e
    convert e using 2 <;> ring

variable {H Y : ι → P → ℝ}

theorem _root_.GaussianTensorProducts.Polar.Admits.exists_sums (h : Admits R H y) {M : ι → ℝ} (b : Bounded R M) : ∃ (Q : ι → ℝ) (L : ι → P → ℝ) (x : ι → Cls P), Bounded R Q ∧
    (∀ i, M i ≤ Q i ∧ 0 < Q i) ∧ IsLinear R L ∧ (∀ i, Sums (products (fun p => Q i * H i p) (L i)) (Q i) (x i)) ∧ IsNegligibleClass R fun i => y i - x i :=
  let ⟨Q, L, x, q, l, _, s, e⟩ := h; have k (i) := max_le_iff.1 (le_big (max (M i) (Q i)))
  ⟨_, L, x, (b.max q).big, fun i => ⟨(k i).1, big_pos _⟩, l, fun i => ((s i).enlarge (k i).2 fun _ => le_rfl).le (k i).2, e⟩

theorem of_based (h : Based R H Y y) (c : ∀ i, IsConvex (H i)) (size : BoundedSize R H) (base : IsBase R Y) : ∃ (Q : ι → ℝ) (x : ι → Cls P), Bounded R Q ∧
    IsNegligibleClass R (fun i => y i - x i) ∧ ∀ i, ∀ M > 0, ∀ Z E, Low Z → IsConvex (fun p => Z p - M * Y i p) → IsConvex E → SizeLE E 1 →
      IsPolarisationBoundedCost (fun p => H i p + E p + Z p) (Q i / M) (x i) := by
  induction h with
  | negl h => exact ⟨_, 0, .const 0, by simpa, fun _ _ _ _ _ _ _ _ _ => of_part (by simp) (by simp)⟩
  | add _ _ h k =>
    obtain ⟨⟨_, x, a, e, h⟩, _, x', b, e', k⟩ := And.intro h k
    exact ⟨_, fun i => x i + x' i, (Bounded.const (2 ^ power P)).mul (a.add b), (e.add e').congr fun _ => by ring,
      fun i M m Z E l s c z => ((h i M m Z E l s c z).add (k i M m Z E l s c z)).le (le_of_eq (by ring))⟩
  | @mul Q' e y b _ dom h =>
  obtain ⟨Q, L, x, q, pos, lin, s, near⟩ := h.exists_sums b
  obtain ⟨⟨A, a, sa⟩, B, b', sb⟩ := And.intro size base.size
  replace dom (i) : Dominates (fun p => Q i * Y i p) (e i) := (dom i).mono (((base.1 i).const_mul (sub_nonneg.2 (pos i).1)).congr fun _ => sub_mul ..)
  have ne : Normed R e := ((Normed.of_convex (dom · |>.1) ((base.size.mul q).add ‹_›)).sub (.of_convex (dom · |>.convex) (base.size.mul q))).congr (by simp)
  refine ⟨fun i => Q i ^ 2 * big (Q i) ^ (power P + 3) * (2 ^ (power P + 1) * const P * vol (majorant (P := P))) * Q i * (lin.size.choose i * B i *
    (Q i * A i) ^ (half n - 1) * (Q i * (A i + 1)) ^ (half n - 1)), fun i => x i * cl (e i), by have := lin.size.choose_spec.1; bounded,
    (near.mul (.cl ne)).congr fun _ => by ring, fun i M m Z E low rest cE sE => ?_⟩
  have o := (pos i).2
  have sl := lin.size.choose_spec.2 i
  have sH := (sa i).const_mul o.le
  have sK := ((sa i).add sE).const_mul o.le
  have cK := ((c i).add cE).const_mul o.le
  have cH := (c i).const_mul o.le
  have := const_pos P; have := vol_nonneg (isConvex_majorant (P := P)); have := sl.nonneg; have := (sa i).nonneg; have := (sb i).nonneg
  refine (scale o (sums ((s i).mul_right (T := {x | IsPolarisationBoundedCost _ (M⁻¹ ^ 2 * (2 ^ (power P + 1) * (const P * (M * Q i * (lin.size.choose i * B i *
    (Q i * A i) ^ (half n - 1) * (Q i * (A i + 1)) ^ (half n - 1) * vol (majorant (P := P))))))) x}) ?_) (by positivity) fun _ _ h => h)).le (le_of_eq (by field_simp))
  rintro _ ⟨V, x, head, le, rfl⟩
  have d := (dom i).const_mul m.le
  have v : IsDivisor V := ⟨_, head.2⟩
  refine (((split (y := x) (C := const P) (.of_dominates d) d.convex ((((c i).add cE).add rest).const_mul o.le |>.congr fun _ => by ring) v head.1
    (mul_mem (pow_mem (nef cH) (half n - 1)) (pow_mem (nef ((((c i).add cE).add low.1).const_mul o.le)) (half n - 1))) (by positivity) fun Y a b =>
    (term head ((cE.add low.1).const_mul o.le |>.congr fun _ => by ring) a b).le (by rw [mul_assoc (cl V * _)])).smul (M⁻¹ : ℝ)).le ?_).congr ?_
  · grw [← deg_le isConvex_majorant v (base.1 i) cH cK sl.nonneg (sb i).nonneg sH.nonneg sK.nonneg (fun p => (le p).trans (sl.le p)) (sb i).le sH.le sK.le]
    rw [← (base.low i).deg_eq (Z := fun p => Q i * Z p) ?_ (lin.lin i) v head.1 le cK _ _ (pow_mem (nef cH) _), ← cl_add, ← deg_smul (M * Q i)]
    · simp only [← mul_add, cl_mul M, cl_mul (Q i) (Y i), Complex.norm_real, norm_eq_abs, sq_abs, smul_smul, mul_smul_comm, smul_mul_assoc, mul_assoc, Complex.ofReal_mul, le_rfl]
    obtain ⟨c, L, ⟨a, b, u⟩, l⟩ := low
    exact ⟨c.const_mul o.le, _, ⟨Q i * a, Q i * b, by convert (units P).smul_mem (Q i) u using 1; ext; dsimp; ring⟩, fun p => mul_le_mul_of_nonneg_left (l p) o.le⟩
  rw [cl_mul M, mul_smul_comm, smul_mul_assoc, Complex.ofReal_inv, inv_smul_smul₀ (mod_cast m.ne'), mul_right_comm]

theorem of_admits (h : Admits R H y) (c : ∀ i, IsConvex (H i)) (size : BoundedSize R H) : ∃ (Q : ι → ℝ) (x : ι → Cls P), Bounded R Q ∧
    IsNegligibleClass R (fun i => y i - x i) ∧ ∀ i E, ∀ ε ≤ 1, IsConvex E → SizeLE E ε → IsPolarisationBoundedCost (fun p => H i p + E p) (Q i * ε) (x i * cl E) := by
  obtain ⟨Q, L, x, q, pos, lin, s, near⟩ := h.exists_sums (.const 1)
  obtain ⟨⟨A, a, sa⟩, B, b, sb⟩ := And.intro size lin.size
  refine ⟨fun i => Q i ^ 2 * big (Q i) ^ (power P + 3) * (const P * vol (majorant (P := P))) * B i * (Q i * A i) ^ (half n - 1) * (Q i * (A i + 1)) ^ (half n - 1),
    x, by bounded, near, fun i E ε one cE sE => ?_⟩
  have o := (pos i).2
  have sH := (sa i).const_mul o.le
  have sK := ((sa i).add (sE.mono one)).const_mul o.le
  have k := cE.const_mul o.le
  have := const_pos P; have := vol_nonneg (isConvex_majorant (P := P)); have := sE.nonneg; have := (sa i).nonneg; have := (sb i).nonneg
  refine (scale o (sums ((s i).mul_right (T := {x | IsPolarisationBoundedCost _ (const P * (B i * ε * (Q i * A i) ^ (half n - 1) * (Q i * (A i + 1)) ^ (half n - 1) *
    vol (majorant (P := P)))) x}) ?_) (by positivity) fun _ _ h => h)).le (le_of_eq (by ring))
  rintro _ ⟨V, x, head, le, rfl⟩
  refine ((term head (k.congr fun _ => by ring) cE (.of_dominates ((cE.dominates.enlarge (pos i).1).mono (head.2.convex.congr fun _ => by ring)))).le ?_).congr (mul_right_comm ..)
  grw [deg_le isConvex_majorant ⟨_, head.2⟩ cE head.2.convex (((c i).add cE).const_mul o.le) this sE.nonneg sH.nonneg sK.nonneg
    (fun p => (le p).trans ((sb i).le p)) sE.le sH.le sK.le]

end GaussianTensorProducts.Polar.IsPolarisationBoundedCost
