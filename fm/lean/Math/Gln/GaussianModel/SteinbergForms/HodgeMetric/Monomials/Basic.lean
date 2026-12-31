import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.HodgeBundleLines
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.Main

namespace SteinbergForms.Cover.Frac
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Levels
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (poles deg)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {Γ : Type} [Group Γ]
  (T : Y.Toric Γ) {x y z u : Frac Y 𝒰} {p q r s t : ℝ} {D E : Filling.Divisor n}

theorem tally_mono (x : Frac Y 𝒰) (l : s ≤ t) : meanGaussValuationCount s x ≤ meanGaussValuationCount t x := count_mono _ _ (.of_forall fun _ => l)

theorem above_iff : Above p x ↔ x ∈ above 𝒰 (fun _ => Y.gauss) 1 p := by simp [Above, meanGaussValuationCount, mem_above]

namespace Above

theorem mono (h : Above p x) (l : q ≤ p := by linarith) : Above q x := fun t k => h t (k.trans_le l)
protected theorem zero : Above p (0 : Frac Y 𝒰) := above_iff.2 (zero_mem _)
protected theorem one : Above 0 (1 : Frac Y 𝒰) := above_iff.2 (one_above fun _ => one_pos)
protected theorem add (h : Above p x) (k : Above p y) : Above p (x + y) := above_iff.2 (add_mem (above_iff.1 h) (above_iff.1 k))
protected theorem neg (h : Above p x) : Above p (-x) := above_iff.2 (neg_mem (above_iff.1 h))
protected theorem mul (h : Above p x) (k : Above q y) (l : r ≤ p + q := by linarith) : Above r (x * y) := above_iff.2 (mul_above (above_iff.1 h) (above_iff.1 k) l)
protected theorem smul (h : Above p x) (g : Laurent.Sym) : Above p (g • x) := above_iff.2 (smul_above g (above_iff.1 h) fun _ => one_pos)

end Above

namespace Tiny

protected theorem zero : Tiny (0 : Frac Y 𝒰) := fun _ => .zero
protected theorem add (h : Tiny x) (k : Tiny y) : Tiny (x + y) := fun p => (h p).add (k p)
protected theorem symm (h : Tiny (x - y)) : Tiny (y - x) := fun p => by simpa using (h p).neg
protected theorem trans (h : Tiny (x - y)) (k : Tiny (y - z)) : Tiny (x - z) := by simpa using h.add k
protected theorem smul (h : Tiny x) (g : Laurent.Sym) : Tiny (g • x) := fun p => (h p).smul g
theorem left (h : Tiny (x - y)) (k : Above p z) : Tiny (z * x - z * y) := fun q => mul_sub z .. ▸ k.mul (h (q - p))
theorem right (h : Tiny (x - y)) (k : Above p z) : Tiny (x * z - y * z) := fun q => sub_mul x .. ▸ (h (q - p)).mul k
theorem above (h : Tiny (x - y)) (k : Above p y) : Above p x := by simpa using (h p).add k
theorem mul_one (h : Tiny (x - 1)) (k : Tiny (y - 1)) : Tiny (x * y - 1) := (h.right (k.above .one)).trans (by simpa)

theorem of_above {Θ : ℕ → ℝ} (h : x ∈ Frac.above 𝒰 (fun _ => Y.gauss) Θ p) (pos : 0 < p) (big : Tendsto Θ 𝒰 atTop) : Tiny x := fun _ t _ =>
  (count_mono _ _ ((big.const_mul_atTop (half_pos pos)).eventually_ge_atTop t)).trans (h _ (half_lt_self pos))

end Tiny

namespace HasVal

theorem of_eq (h : HasVal p x) (e : p = q) : HasVal q x := e ▸ h

protected theorem one : IsGauss (1 : Frac Y 𝒰) := ⟨isUnit_one, .one, by simpa [show (1 : Frac Y 𝒰)⁻¹ = 1 from Ring.inverse_one _] using Above.one⟩

protected theorem mul (h : HasVal p x) (k : HasVal q y) (e : r = p + q := by ring) : HasVal r (x * y) :=
  ⟨h.unit.mul k.unit, h.above.mul k.above, inv_mul_rev h.unit k.unit ▸ k.above_inv.mul h.above_inv⟩

protected theorem inv (h : HasVal p x) (e : q = -p := by ring) : HasVal q x⁻¹ :=
  ⟨isUnit_inv h.unit, h.above_inv.mono, by simpa [e, inv_inv_of h.unit] using h.above⟩

protected theorem smul (h : HasVal p x) (g : Laurent.Sym) : HasVal p (g • x) := ⟨by simpa using h.unit, h.above.smul g, perm_inv g x ▸ h.above_inv.smul g⟩

theorem le_tally (h : HasVal p x) (l : p < t) : 1 ≤ meanGaussValuationCount t x := by
  have : meanGaussValuationCount 0 (x * x⁻¹) ≤ meanGaussValuationCount t x + meanGaussValuationCount (-t) x⁻¹ := count_mul_le _ _ _ _ _ _
  have e : meanGaussValuationCount 0 (1 : Frac Y 𝒰) = 1 := by
    rw [meanGaussValuationCount, count, map_one, ← map_one (Rand.mk 𝒰 _), Rand.count_mk]; simp [Bop.IsProj.one.count]
  rw [mul_inv h.unit] at this
  linarith [h.above_inv _ (neg_lt_neg l)]

theorem of_meanGaussValuationCount (h : Above p x) (k : ∀ t > p, 1 ≤ meanGaussValuationCount t x) : HasVal p x := by
  have u := isUnit_iff_norm.2 ((k _ (lt_add_one p)).trans (count_le_norm ..))
  refine ⟨u, h, fun s l => ?_⟩
  obtain ⟨t, a, b⟩ := exists_between (lt_neg.1 l)
  have : meanGaussValuationCount s x⁻¹ + meanGaussValuationCount t x ≤ 1 + meanGaussValuationCount (s + t) (x⁻¹ * x) := le_count_mul _ _ _ _ _ _
  rw [inv_mul u] at this
  linarith [k t a, Above.one (Y := Y) (𝒰 := 𝒰) (s + t) (by linarith)]

end HasVal

theorem Tiny.hasVal (h : Tiny (x - y)) (k : HasVal p y) : HasVal p x := .of_meanGaussValuationCount (h.above k.above) fun t l => by
  have : meanGaussValuationCount t (x + (y - x)) ≤ meanGaussValuationCount t x + meanGaussValuationCount t (y - x) := count_add_le ..
  rw [add_sub_cancel] at this
  linarith [k.le_tally l, h.symm _ t (lt_add_one t)]

theorem Tiny.inv (h : Tiny (x - 1)) : Tiny (x⁻¹ - 1) := by
  simpa [inv_mul (h.hasVal .one).unit] using h.symm.left (h.hasVal .one).above_inv

theorem diag_above {x : ℕ → Frac Y 𝒰} {ε : ℕ → ℝ} (z : Tendsto ε atTop (𝓝 0)) (h : ∀ k, meanGaussValuationCount (-ε k) (x k) ≤ ε k) :
    ∀ᶠ κ in slow (𝒰 : Filter ℕ), Above 0 (diag κ x) := by
  filter_upwards [slow_tendsto, eventually_countable_forall.2 fun t : ℚ => diag_count (fun _ => Y.gauss) x fun _ _ => t] with κ big lim s l
  obtain ⟨t, a, b⟩ := exists_rat_btwn l
  exact (tally_mono _ a.le).trans (le_of_tendsto_of_tendsto (lim t) (z.comp big) <|
    ((z.comp big).eventually_le_const (neg_pos.2 b)).mono fun _ l => (tally_mono _ (le_neg.1 l)).trans (h _))

theorem diag_gauss {x : ℕ → Frac Y 𝒰} {ε : ℕ → ℝ} (z : Tendsto ε atTop (𝓝 0)) (h : ∀ k, meanGaussValuationCount (-ε k) (x k) ≤ ε k) (k : ∀ k, 1 - ε k ≤ meanGaussValuationCount (ε k) (x k)) :
    ∀ᶠ κ in slow (𝒰 : Filter ℕ), IsGauss (diag κ x) := by
  filter_upwards [slow_tendsto, eventually_countable_forall.2 fun t : ℚ => diag_count (fun _ => Y.gauss) x fun _ _ => t, diag_above z h] with κ big lim h
  refine .of_meanGaussValuationCount h fun s l => ?_
  obtain ⟨t, a, b⟩ := exists_rat_btwn l
  exact le_trans (by simp) <| (le_of_tendsto_of_tendsto ((z.comp big).const_sub 1) (lim t) <|
    ((z.comp big).eventually_le_const a).mono fun _ l => (k _).trans (tally_mono _ l)).trans (tally_mono _ b.le)

theorem above_move (g : Γ × SL(n, ℚ_[ℓ])) (h : ∀ t < p, count (fun _ => T.vertex g.2⁻¹ 0) (fun _ => t) x ≤ 0) : Above p (move T (fun _ => g) x) := fun s l => by
  obtain ⟨t, a, b⟩ := exists_between l
  simpa [meanGaussValuationCount, T.vertex_zero] using (count_move T (fun _ => g) (fun _ => g.2⁻¹) (fun _ => 0) x fun _ => a).trans (h t b)

def IsScalar (E : Filling.Divisor n) (x : Frac Y 𝒰) : Prop := ∀ g, HasVal (-(T.vertex g⁻¹ 0).height E) (move T (fun _ => (1, g)) x)

variable {T} in
theorem IsScalar.hasVal (h : IsScalar T E x) : HasVal (-Y.gauss.height E) x := by
  simpa [T.vertex_zero, ← Pi.one_def, Prod.mk_one_one] using h 1

variable {T} in
theorem IsScalar.mul (h : IsScalar T D x) (k : IsScalar T E y) : IsScalar T (D + E) (x * y) := fun g => by
  rw [map_mul, map_add]; exact (h g).mul (k g)

variable (𝒰) in
theorem exists_scalar {α : Type*} [MulAction Laurent.Sym α] [Nominal α] (h : deg E = 0) (z : α) : ∃ u ∈ S Y 𝒰 E, IsScalar T E u ∧ u ⫫ z := by
  obtain ⟨a, b, k, -⟩ := Y.exists_unit h Set.countable_empty
  have ab {D a} (m : Y.Integral D a) (d : deg D = 0) (π : Laurent.Sym) (g) :
      Above (-(T.vertex g⁻¹ 0).height D) (move T (fun _ => (1, g)) (π • of 𝒰 fun _ => ⟨a, _, m.mem⟩)) := above_move T _ fun t l => by
    rw [smul_of]
    have k := ((((T.vertex g⁻¹ 0).integral_of_deg d).2 m).perm π).vanishes.ae
    exact ((Deep.of_lattice (t := fun _ => 0 - (T.vertex g⁻¹ 0).height D) (.of_forall fun _ => by exact k)).count_eq (.of_forall fun _ => by simpa)).le
  obtain ⟨π, ap⟩ := exists_apart_copy (of 𝒰 fun _ => (⟨a, _, k.left.mem⟩ : Y.ring)) z
  refine ⟨_, smul_S π (exact_le ⟨_, fun _ => k.left.mem, rfl⟩), fun g => ?_, ap⟩
  have e : of 𝒰 ((fun _ => ⟨a, _, k.left.mem⟩) * fun _ => ⟨b, _, k.right.mem⟩ : ℕ → Y.ring) = of 𝒰 1 := of_congr (.of_forall fun _ => k.mul)
  replace e := congrArg (fun x => move T (fun _ => (1, g)) (π • x)) e
  simp only [map_mul, smul_mul', map_one, smul_one] at e
  have u := isUnit_iff_norm.2 ((norm_one.ge.trans (congrArg _ e).ge).trans (norm_mul_le_left ..))
  refine ⟨u, ab k.left h π g, ?_⟩
  rw [u.mul_left_cancel ((mul_inv u).trans e.symm), ← map_neg]
  exact ab k.right (by simpa) π g

variable [n.AtLeastTwo]

theorem exists_loss (b r b' r') (D) : ∃ C, ∀ x ∈ exact Y 𝒰 D, ∀ s t, s + C < t → count (fun _ => T.vertex b' r') (fun _ => t) x ≤ 0 →
    count (fun _ => T.vertex b r) (fun _ => s) x ≤ 0 := by
  have k (b r b' r' D) : ∃ α, level (T.vertex b r) D 0 ≤ level (T.vertex b' r') D (-α) := by
    obtain ⟨c, l⟩ : ∃ c, _ ≤ ValuedField.twist c _ := ⟨_, T.lattice_le_twist b r b' r' D⟩
    exact ⟨(T.vertex b' r').height D - (T.vertex b r).height D - c, by rw [level, ValuedField.twist_le_iff]; convert l using 1; simp only [level, ValuedField.twist_twist]; ring_nf⟩
  obtain ⟨⟨α, a⟩, β, b⟩ := And.intro (k b r b' r' (poles n 1)) (k b' r' b r (D + poles n 1))
  exact ⟨α + β, fun x m s t l z => nonpos_of_mul_nonpos_right ((count_le (α := fun _ => α) (β := fun _ => β) m (fun _ => a) (fun _ => b) fun _ => by linarith).trans
    (mul_nonpos_of_nonneg_of_nonpos (Divisor.volume_nonneg _) z)) (Divisor.Ample.volume_pos (by simp [Divisor.Ample]))⟩

theorem Tiny.count_le (h : Tiny x) (m : x ∈ S Y 𝒰 D) (b r t) : count (fun _ => T.vertex b r) (fun _ => t) x ≤ 0 := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨c, mc, f, d, u⟩ := exists_narrow (fun _ => T.vertex b r) (E := poles n 1) m (by simp [Divisor.Ample]) e fun _ => one_pos
  obtain ⟨⟨B, down⟩, C, up⟩ := And.intro (exists_loss (𝒰 := 𝒰) T 1 0 b r (poles n 1)) (exists_loss (𝒰 := 𝒰) T b r 1 0 (D + poles n 1))
  rw [T.vertex_zero] at up down
  have k : Above (-B - 1) c := fun s l => down c mc s (-1) (by linarith) (d.count_eq (.of_forall (by simp))).le
  linarith [up _ f (t + 1) (t + C + 2) (by linarith) ((h (t + C + B + 4)).mul k le_rfl _ (by linarith)),
    le_count_mul (fun _ => T.vertex b r) x c (fun _ => t) (fun _ => 1) fun _ => t + 1]

theorem Tiny.move (h : Tiny x) (m : x ∈ S Y 𝒰 D) (g) : Tiny (move T (fun _ => g) x) := fun _ => above_move T g fun _ _ => h.count_le T m ..

end SteinbergForms.Cover.Frac
