import Gln.GaussianModel.RankTwo.Leaf.Statements

noncomputable section
namespace RankTwoForms.Leaf.Place
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (V : Place 𝓕 K) {w w' x y c : Qbar}

def radius (t : ℝ) : ℝ := (V.p : ℝ) ^ (-t)

abbrev gauss (w : Qbar) (t : ℚ) : Filter Qbar := disc V.abs V.p w t

theorem one_lt_p : (1 : ℝ) < V.p := mod_cast V.prime.one_lt
theorem radius_pos (t : ℝ) : 0 < V.radius t := Real.rpow_pos_of_pos (one_pos.trans V.one_lt_p) _
@[simp] theorem radius_zero : V.radius 0 = 1 := by simp [radius]
theorem radius_add (s t : ℝ) : V.radius (s + t) = V.radius s * V.radius t := by rw [radius, neg_add, Real.rpow_add (one_pos.trans V.one_lt_p)]; rfl
theorem radius_neg (t : ℝ) : V.radius (-t) = (V.radius t)⁻¹ := Real.rpow_neg (by simp) _
theorem radius_pow (t : ℝ) (n : ℕ) : V.radius t ^ n = V.radius (t * n) := by rw [radius, radius, ← neg_mul, Real.rpow_mul_natCast (by simp)]
@[simp] theorem radius_le_radius {s t : ℝ} : V.radius s ≤ V.radius t ↔ t ≤ s := by simp [radius, V.one_lt_p]
@[simp] theorem radius_lt_radius {s t : ℝ} : V.radius s < V.radius t ↔ t < s := by simp [← not_le]
theorem radius_min (s t : ℝ) : V.radius (min s t) = max (V.radius s) (V.radius t) := Antitone.map_min fun _ _ => V.radius_le_radius.2
@[simp] theorem logb_radius (t : ℝ) : Real.logb V.p (V.radius t) = -t := Real.logb_rpow (one_pos.trans V.one_lt_p) V.one_lt_p.ne'

theorem abs_sub_le_max (x y z : Qbar) : V.abs (x - z) ≤ max (V.abs (x - y)) (V.abs (y - z)) := by simpa using V.ultra (x - y) (y - z)

theorem max_abs_congr {r : ℝ} (h : V.abs (w - w') ≤ r) (x) : max r (V.abs (w - x)) = max r (V.abs (w' - x)) := by
  have := V.abs_sub_le_max w w' x; have := V.abs_sub_le_max w' w x; have := V.abs.map_sub w w'; grind

theorem abs_intCast_le (k : ℤ) : V.abs k ≤ 1 := V.ultra.apply_intCast_le_one (by simp) (by simp) (by simp)

theorem abs_intCast {k : ℤ} (h : k ≠ 0) : V.abs k = V.radius (padicValInt V.p k) := by
  have := Fact.mk V.prime
  obtain ⟨m, e⟩ := padicValInt_dvd (p := V.p) k
  obtain ⟨a, b, c⟩ : IsCoprime (V.p : ℤ) m := (Nat.prime_iff_prime_int.1 V.prime).coprime_iff_not_dvd.2 fun d => by
    have := (padicValInt_dvd_iff (p := V.p) (padicValInt V.p k + 1) k).1 (by nth_rw 2 [e]; exact mul_dvd_mul_left _ d)
    omega
  have l := V.ultra (a * V.p) (b * m)
  rw [show (a * V.p + b * m : Qbar) = 1 from mod_cast c, map_one, map_mul, map_mul, V.abs_p, le_max_iff] at l
  have : V.abs m = 1 := (V.abs_intCast_le m).antisymm <| (l.resolve_left ((mul_le_of_le_one_left (by simp) (V.abs_intCast_le a)).trans_lt
    (inv_lt_one_of_one_lt₀ V.one_lt_p)).not_ge).trans (mul_le_of_le_one_left (by simp) (V.abs_intCast_le b))
  nth_rw 1 [e]; simp [this, V.abs_p, radius]

def ord (k : FldInt) : ℕ := (V.p.toPadicInt k).valuation

theorem abs_eq_radius {k : FldInt} (h : k ≠ 0) : V.abs (intEmb k) = V.radius (V.ord k) := by
  rw [V.abs_intEmb, ← V.p.coe_toPadicInt, ← PadicInt.norm_def, PadicInt.norm_eq_zpow_neg_valuation (by simpa [← PadicInt.coe_eq_zero])]; simp [radius, ord]

abbrev ideal : Ideal FldInt := V.p.ideal.asIdeal

theorem mem_pow_iff {k : FldInt} (h : k ≠ 0) {j : ℕ} : k ∈ V.ideal ^ j ↔ j ≤ V.ord k := by
  rw [V.p.mem_pow_iff_norm, ← V.abs_intEmb, V.abs_eq_radius h, ← Nat.cast_le (α := ℝ), ← V.radius_le_radius (t := j)]; simp [radius]

theorem mem_pow_ord (k) : k ∈ V.ideal ^ V.ord k := by obtain rfl | h := eq_or_ne k 0; exacts [zero_mem _, (V.mem_pow_iff h).2 le_rfl]
@[simp] theorem ord_one : V.ord 1 = 0 := by simp [ord]
theorem ord_of_notMem {k} (h : k ∉ V.ideal) : V.ord k = 0 := by simpa [h] using V.mem_pow_iff (k := k) (j := 1) (by rintro rfl; simp at h)
theorem ord_mul {k m : FldInt} (a : k ≠ 0) (b : m ≠ 0) : V.ord (k * m) = V.ord k + V.ord m := by
  rw [ord, map_mul]; apply PadicInt.valuation_mul <;> simpa [← PadicInt.coe_eq_zero]

def HasOrd (I : Ideal FldInt) (j : ℕ) : Prop := I ≤ V.ideal ^ j ∧ ¬I ≤ V.ideal ^ (j + 1)

theorem hasOrd_pow (j) : V.HasOrd (V.ideal ^ j) j := ⟨le_rfl, (Ideal.pow_succ_lt_pow V.p.ideal.ne_bot j).not_ge⟩
theorem hasOrd_span {k} (h : k ≠ 0) : V.HasOrd (.span {k}) (V.ord k) := by simp [HasOrd, V.mem_pow_iff h]
variable {V} in
theorem HasOrd.ne_bot {I j} (h : V.HasOrd I j) : I ≠ ⊥ := fun e => h.2 (e ▸ bot_le)

theorem exists_abs_eq (t : ℚ) : ∃ c, V.abs c = V.radius t := by
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq ((V.p : Qbar) ^ t.num) t.pos
  refine ⟨c, (pow_left_inj₀ (by simp) (V.radius_pos _).le t.den_nz).1 ?_⟩
  rw [← map_pow, e, radius_pow, show (t * t.den : ℝ) = t.num from mod_cast t.mul_den_eq_num]; simp [V.abs_p, radius, Real.rpow_neg]

theorem tendsto_gauss_iff {α : Type*} {l : Filter α} {f : α → Qbar} {t : ℚ} :
    Tendsto f l (V.gauss w t) ↔ ∀ β, ∀ᶠ a in l, V.abs (f a - β) = max (V.radius t) (V.abs (w - β)) := by
  simp only [gauss, disc, tendsto_iInf, tendsto_principal]; rfl

theorem eventually_abs (w : Qbar) (t : ℚ) (β) : ∀ᶠ α in V.gauss w t, V.abs (α - β) = max (V.radius t) (V.abs (w - β)) :=
  V.tendsto_gauss_iff.1 tendsto_id β

theorem eventually_abs_eq (w : Qbar) (t : ℚ) : ∀ᶠ α in V.gauss w t, V.abs (α - w) = V.radius t := by
  simpa [(V.radius_pos _).le] using V.eventually_abs w t w

theorem gauss_le_cofinite (w : Qbar) (t : ℚ) : V.gauss w t ≤ cofinite := le_cofinite_iff_eventually_ne.2 fun β =>
  (V.eventually_abs w t β).mono fun α e n => by have := V.radius_pos t; simp only [n, sub_self, map_zero] at e; grind

instance (w : Qbar) (t : ℚ) : (disc V.abs V.p w t).NeBot := by
  classical
  refine (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {B} f => ?_
  obtain ⟨c, e⟩ := V.exists_abs_eq t
  have r := V.radius_pos t
  let s := {β ∈ insert w f.toFinset | V.abs (w - β) ≤ V.radius t}
  have m : w ∈ s := by simp [s, r.le]
  obtain ⟨α, h⟩ := IsAlgClosed.exists_root (Lagrange.nodal s id - .C (c ^ #s)) (by
    rw [Polynomial.degree_sub_C] <;> simp [Lagrange.degree_nodal, ne_empty_of_mem m, nonempty_iff_ne_empty])
  replace h : ∏ β ∈ s, V.abs (α - β) = ∏ β ∈ s, V.radius t := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Lagrange.eval_nodal, id, sub_eq_zero] at h; simp [← map_prod, h, e]
  have k (β) (m : β ∈ s) := V.max_abs_congr (mem_filter.1 m).2 α
  simp only [V.abs.map_sub _ α] at k
  have l : V.abs (α - w) ≤ V.radius t := not_lt.1 fun l => h.not_gt (prod_lt_prod_of_nonempty₀ (fun _ _ => r) (by grind) ⟨w, m⟩)
  refine ⟨α, Set.mem_iInter₂.2 fun β b => .trans (max_eq_right (not_lt.1 fun n => ?_)).symm (V.max_abs_congr l β)⟩
  refine h.not_lt (prod_lt_prod₀ (fun γ m => (V.abs.nonneg _).lt_of_ne' fun z => ?_) (by grind) ⟨β, ?_, n⟩)
  · exact (prod_pos fun _ _ => r).ne' (h ▸ prod_eq_zero m z)
  · have := V.max_abs_congr l β; simp [s, b]; grind

theorem gauss_congr {t : ℚ} (h : V.abs (w - w') ≤ V.radius t) : V.gauss w t = V.gauss w' t :=
  iInf_congr fun β => by rw [← radius, V.max_abs_congr h]

theorem tendsto_gauss_affine {s : ℚ} (h : V.abs c = V.radius s) (x w : Qbar) (t : ℚ) : Tendsto (c * · + x) (V.gauss w t) (V.gauss (c * w + x) (s + t)) := by
  have n : c ≠ 0 := V.abs.pos_iff.1 (h ▸ V.radius_pos s)
  refine V.tendsto_gauss_iff.2 fun β => (V.eventually_abs w t ((β - x) / c)).mono fun α e => ?_
  have k (α) : c * α + x - β = c * (α - (β - x) / c) := by field_simp; ring
  rw [k, k, map_mul, map_mul, e, Rat.cast_add, radius_add, h, mul_max_of_nonneg _ _ (V.radius_pos _).le]

theorem tendsto_gauss_add (x w : Qbar) (t : ℚ) : Tendsto (· + x) (V.gauss w t) (V.gauss (w + x) t) := by
  simpa using V.tendsto_gauss_affine (c := 1) (s := 0) (by simp) x w t

theorem radius_level (w : Qbar) (t : ℚ) (x) : V.radius (V.level w t x) = max (V.radius t) (V.abs (w - x)) := by
  rw [level, radius, neg_neg]; exact Real.rpow_logb (one_pos.trans V.one_lt_p) V.one_lt_p.ne' (lt_max_of_lt_left (V.radius_pos t))

theorem level_le (w : Qbar) (t : ℚ) (x) : V.level w t x ≤ t := V.radius_le_radius.1 (V.radius_level w t x ▸ le_max_left ..)

theorem level_of_le {t : ℚ} (h : V.abs (w - x) ≤ V.radius t) : V.level w t x = t := by rw [level, ← radius, max_eq_left h]; simp

theorem level_eq_min {t : ℚ} {s : ℝ} (h : V.abs (w - x) = V.radius s) : V.level w t x = min (t : ℝ) s := by
  rw [level, ← radius, h, ← radius_min]; simp

theorem level_congr {t : ℚ} (h : V.abs (w - w') ≤ V.radius t) (x) : V.level w t x = V.level w' t x := by
  rw [level, level, ← radius, V.max_abs_congr h]

theorem level_eq_min_level {t t' : ℚ} (h : t ≤ t') (w x) : V.level w t x = min (t : ℝ) (V.level w t' x) := by
  have : V.radius (V.level w t x) = V.radius (min t (V.level w t' x)) := by
    rw [radius_min, radius_level, radius_level, ← max_assoc, max_eq_left (V.radius_le_radius.2 (mod_cast h : (t : ℝ) ≤ t'))]
  simpa using congrArg (Real.logb V.p) this

def valuation (x : Qbar) : ℝ := -Real.logb V.p (V.abs x)

theorem radius_valuation (h : x ≠ 0) : V.radius (V.valuation x) = V.abs x := by
  rw [valuation, radius, neg_neg]; exact Real.rpow_logb (one_pos.trans V.one_lt_p) V.one_lt_p.ne' (V.abs.pos h)

theorem eventually_valuation (w : Qbar) (t : ℚ) (x) : ∀ᶠ α in V.gauss w t, V.valuation (α - x) = V.level w t x :=
  (V.eventually_abs w t x).mono fun _ => congrArg (-Real.logb V.p ·)

theorem exists_over (w : Qbar) (t : ℚ) : ∃ P, V.Over P w t := ⟨(Ultrafilter.of (V.gauss w t)).map (0, ·), Ultrafilter.of_le _⟩

namespace Over
variable {V} {P : Ultrafilter Pt} {t : ℚ} (h : V.Over P w t)
include h

theorem le : (P : Filter Pt) ≤ (V.gauss w t).comap Prod.snd := Tendsto.le_comap h

theorem generic : (P : Filter Pt) ≤ generic := h.le.trans (comap_mono (V.gauss_le_cofinite w t))

theorem congr (l : V.abs (w - w') ≤ V.radius t) : V.Over P w' t := Tendsto.mono_right h (V.gauss_congr l).le

theorem add (x : Pt) : V.Over (P.map (· + x)) (w + x.2) t := tendsto_map'_iff.2 ((V.tendsto_gauss_add x.2 w t).comp h)

theorem rotate (θ : Angle) : V.Over (P.map (· + (θ, 0))) w t := by simpa using h.add (θ, 0)

theorem affine {k : FldInt} (n : k ≠ 0) (x : Pt) : V.Over (P.map (dilate k · + x)) (intEmb k * w + x.2) (V.ord k + t) :=
  tendsto_map'_iff.2 (((V.tendsto_gauss_affine (by simpa using V.abs_eq_radius n) x.2 w t).comp h).congr (by simp))

end Over
end RankTwoForms.Leaf.Place
