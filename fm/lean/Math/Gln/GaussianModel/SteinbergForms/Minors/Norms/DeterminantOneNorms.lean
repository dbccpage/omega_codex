import Gln.GaussianModel.SteinbergForms.Minors.Norms.FlagQuotientNorms

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergForms.Lam Finset
open SteinbergRankThree.Bundles (lg logNorm_mul₃ rpow_logNorm rpow_logb one_lt_ell_real ell_rpow_strictMono logb_le_iff)
open scoped NNReal MatrixGroups Matrix

variable [SteinbergRankThree.Datum] {m R : ℕ} {x y z y' z' : Hs m} {a : Row m} {K r s : ℝ≥0}

def lb (r : ℝ≥0) : ℝ := Real.logb ℓ r

theorem rpow_lb (p : 0 < r) : (ℓ : ℝ≥0) ^ lb r = r := rpow_logb p

@[simp] theorem lb_rpow (t : ℝ) : lb (ℓ ^ t) = t := ell_rpow_strictMono.injective (rpow_lb (NNReal.rpow_pos ell_pos))

@[simp] theorem lb_one : lb 1 = 0 := by simp [lb]

theorem lb_mul (p : 0 < r) (q : 0 < s) : lb (r * s) = lb r + lb s := Real.logb_mul (NNReal.coe_pos.2 p).ne' (NNReal.coe_pos.2 q).ne'

theorem exists_int_lb {c : ℚ_[ℓ]} (p : 0 < r) (e : r = ‖c‖₊ * s) : ∃ n : ℤ, n = lb r - lb s :=
  (exists_int_logb c).imp fun _ h => by subst e; rw [lb_mul (pos_of_mul_pos_left p zero_le) (pos_of_mul_pos_right p zero_le), ← h]; simp [lb]

def size (z : Hs m) (a : Row m) : ℝ≥0 := ‖z.form a‖₊ * canon z ^ ((m + 1 : ℕ) : ℝ)⁻¹

@[simp] theorem size_zero (z : Hs m) : size z 0 = 0 := by simp [size]

theorem size_pos (z : Hs m) (n : a ≠ 0) : 0 < size z a := mul_pos (by simpa) (NNReal.rpow_pos (canon_pos z))

theorem lb_size (z : Hs m) (n : a ≠ 0) : lb (size z a) = lg (z.form a) + (m + 1 : ℝ)⁻¹ * lb (canon z) := by
  rw [size, lb_mul (by simpa) (NNReal.rpow_pos (canon_pos z))]; simp [lb, lg, Real.logb_rpow_eq_mul_logb_of_pos]

theorem size_smul (γ : SL(m + 1, ℚ_[ℓ])) (z : Hs m) (a) : size (γ • z) a = size z (a ᵥ* γ.1) := by
  rw [size, canon_sl_smul, NNReal.mul_rpow, NNReal.pow_rpow_inv_natCast _ m.succ_ne_zero, z.sl_smul, z.nnnorm_form_smul, ← mul_assoc,
    div_mul_cancel₀ _ (z.factor_pos _).ne']; rfl

theorem size_congr (h : spread y z = 1) : size y = size z := funext fun a => by rw [size, spread_eq_one.1 h, canon_congr h, size]

theorem size_le_spread (y z : Hs m) (a) : size y a ≤ spread y z ^ 2 * size z a := by
  have l : canon y ≤ spread y z ^ (m + 1) * canon z := ciSup_le' fun γ => by
    rw [nnnorm_logForm, div_le_iff₀ (y.prod_row_pos _), mul_comm _ (canon z), mul_assoc, ← Fin.prod_const, ← prod_mul_distrib, spread_comm]
    grw [det_le_canon γ.1 z]; gcongr; exact z.form_le_spread ..
  grw [size, l, y.form_le_spread z, NNReal.mul_rpow, NNReal.pow_rpow_inv_natCast _ m.succ_ne_zero, size]; exact le_of_eq (by ring)

theorem isNorm_size (h : height z ≤ K) : IsNorm (K ^ 4) (size z) := by
  obtain ⟨o, k⟩ := exists_vertex (m := m)
  have e (a) : size o a = ‖a‖₊ := by simp [size, canon_of_mem_region k, mem_region_zero.1 k]
  have l : spread o z ^ 2 ≤ K ^ 4 := by grw [spread_le_height, mem_region_iff_height.1 k, h]; simp [← pow_mul]
  refine ⟨fun a b => ?_, by simp [size, nnnorm_smul, mul_assoc], fun a => by grw [size_le_spread z o, spread_comm, l, e],
    fun a => by grw [← e, size_le_spread o z, l]⟩
  grw [size, map_add, IsUltrametricDist.nnnorm_add_le_max, max_mul]; rfl

theorem exists_size_le (y z : Hs m) : ∃ a ≠ 0, size y a ≤ size z a := by
  obtain ⟨γ, e⟩ := exists_logForm_eq y
  have k (z : Hs m) : ∏ i, size z (γ i) = canon z * ∏ i, ‖z.form (γ i)‖₊ := by
    simp only [size]; rw [prod_mul_distrib, Fin.prod_const, NNReal.rpow_inv_natCast_pow _ m.succ_ne_zero, mul_comm]
  by_contra! c
  refine (prod_lt_prod₀ (fun i _ => size_pos z (Hs.row_ne_zero γ i)) (fun i _ => (c _ (by simp)).le) ⟨0, mem_univ _, c _ (by simp)⟩).not_ge ?_
  rw [k, k, ← e, nnnorm_logForm, div_mul_cancel₀ _ (y.prod_row_pos _).ne']; exact det_le_canon ..

def ratio (y z : Hs m) : ℝ≥0 := ⨆ a, size y a / size z a

theorem ratio_le_iff : ratio y z ≤ K ↔ ∀ a, size y a ≤ K * size z a := by
  refine (ciSup_le_iff ⟨_, Set.forall_mem_range.2 fun a => NNReal.div_le_of_le_mul (size_le_spread y z a)⟩).trans (forall_congr' fun a => ?_)
  obtain rfl | n := eq_or_ne a 0; exacts [by simp, div_le_iff₀ (size_pos z n)]

theorem size_le_ratio (y z : Hs m) (a) : size y a ≤ ratio y z * size z a := ratio_le_iff.1 le_rfl a

theorem one_le_ratio (y z : Hs m) : 1 ≤ ratio y z :=
  let ⟨a, n, l⟩ := exists_size_le z y; (le_mul_iff_one_le_left (size_pos z n)).1 (l.trans (size_le_ratio y z a))

variable (m) in
theorem exists_ratio_eq (R) : ∃ S : Finset (Row m), 0 ∉ S ∧ ∀ y ∈ region (Hs m) R, ∀ z ∈ region (Hs m) R, ∃ a ∈ S, ratio y z ≤ size y a / size z a := by
  classical
  obtain ⟨S, n, h⟩ := exists_finite_rows (m := m) R
  refine ⟨n.toFinset.erase 0, by simp, fun y p z q => ?_⟩
  obtain ⟨b, mem, max⟩ := exists_max_image (insert 0 n.toFinset) (fun a => size y a / size z a) (by simp)
  have l : ratio y z ≤ size y b / size z b := ciSup_le fun a => by
    obtain rfl | k := eq_or_ne a 0
    · simp
    obtain ⟨c, k, e⟩ := exists_norm_smul k
    obtain ⟨d, m, e⟩ := h _ e
    grw [← max d (by simp [m])]
    simp only [size, ← e y p, ← e z q, map_smul, nnnorm_smul, mul_assoc, mul_div_mul_left _ _ (nnnorm_ne_zero_iff.2 k), le_rfl]
  have k : b ≠ 0 := by rintro rfl; simpa using (one_le_ratio y z).trans l
  exact ⟨b, by simpa [k] using mem, l⟩

def capped (y z : Hs m) : ℝ≥0 := ratio y z ⊓ ℓ ^ 4

theorem one_le_capped (y z : Hs m) : 1 ≤ capped y z := le_min (one_le_ratio y z) (one_le_pow₀ one_lt_ell.le)

theorem capped_pos (y z : Hs m) : 0 < capped y z := one_pos.trans_le (one_le_capped y z)

def side (y z : Hs m) (s : Bool) (a : Row m) : ℝ≥0 := bif s then size y a / capped y z else size z a

theorem side_pos (y z : Hs m) (s) (n : a ≠ 0) : 0 < side y z s a := by cases s; exacts [size_pos z n, div_pos (size_pos y n) (capped_pos y z)]

def joint (y z : Hs m) (a : Row m) : ℝ≥0 := side y z true a ⊔ side y z false a

theorem isNorm_joint (p : height y ≤ K) (q : height z ≤ K) : IsNorm (K ^ 4) (joint y z) := by
  replace p := isNorm_size p; replace q := isNorm_size q
  refine ⟨fun a b => ?_, by simp [joint, side, p.smul, q.smul, mul_max, mul_div_assoc], fun a => max_le ?_ (q.le a), fun a => ?_⟩
  · simp only [joint, side, cond]; grw [p.add, q.add, ← max_div_div_right zero_le, max_max_max_comm]
  · exact (div_le_self zero_le (one_le_capped y z)).trans (p.le a)
  · grw [q.ge]; gcongr; exact le_sup_right

theorem isNorm_joint' (y z : Hs m) : IsNorm ((height y ⊔ height z) ^ 4) (joint y z) := isNorm_joint le_sup_left le_sup_right

theorem vecMul_sl (a : Row m) (γ δ : SL(m + 1, ℚ_[ℓ])) : a ᵥ* γ.1 ᵥ* δ.1 = a ᵥ* (γ * δ).1 := Matrix.vecMul_vecMul ..

@[simp] theorem ratio_smul (γ : SL(m + 1, ℚ_[ℓ])) (y z : Hs m) : ratio (γ • y) (γ • z) = ratio y z := by
  simp only [ratio, size_smul]
  exact Function.Surjective.iSup_comp (f := (· ᵥ* γ.1)) (fun a => ⟨a ᵥ* (γ⁻¹).1, (vecMul_sl ..).trans (by simp)⟩) fun a => size y a / size z a

theorem side_smul (γ : SL(m + 1, ℚ_[ℓ])) (y z : Hs m) (s a) : side (γ • y) (γ • z) s a = side y z s (a ᵥ* γ.1) := by simp [side, capped, size_smul]

theorem joint_smul (γ : SL(m + 1, ℚ_[ℓ])) (y z : Hs m) (a) : joint (γ • y) (γ • z) a = joint y z (a ᵥ* γ.1) := by simp only [joint, side_smul]

theorem side_congr (p : size y = size y') (q : size z = size z') : side y z = side y' z' := by unfold side capped ratio; rw [p, q]

theorem joint_congr (p : size y = size y') (q : size z = size z') : joint y z = joint y' z' := by unfold joint; rw [side_congr p q]

@[simp] theorem side_self (z : Hs m) (s) : side z z s = size z := by
  ext; simp [side, show capped z z = 1 from le_antisymm (inf_le_of_left_le (ratio_le_iff.2 (by simp))) (one_le_capped z z)]

@[simp] theorem joint_self (z : Hs m) : joint z z = size z := by ext; simp [joint]

variable {X α : Type} {B : Set (X → ℝ)} {ρ τ : X → ℝ≥0} {y z : X → Hs m}

variable (B) in
structure IsLogPiecewiseLinear (ρ : X → ℝ≥0) : Prop where
  pos (x : X) : 0 < ρ x
  isPiecewiseLinear₂ : IsPiecewiseLinear₃ B fun x => lb (ρ x)

namespace IsLogPiecewiseLinear

theorem of_rpow {f} (h : IsPiecewiseLinear₃ B f) (e : ∀ x, ρ x = ℓ ^ f x) : IsLogPiecewiseLinear B ρ := ⟨fun x => e x ▸ NNReal.rpow_pos ell_pos, by simpa [e]⟩

theorem ell (n : ℕ) : IsLogPiecewiseLinear B fun _ => ℓ ^ n := of_rpow (.const n) (by simp)

theorem mul (h : IsLogPiecewiseLinear B ρ) (k : IsLogPiecewiseLinear B τ) : IsLogPiecewiseLinear B fun x => ρ x * τ x :=
  of_rpow (h.2.add k.2) fun x => by rw [NNReal.rpow_add ell_pos.ne', rpow_lb (h.1 x), rpow_lb (k.1 x)]

theorem rpow (h : IsLogPiecewiseLinear B ρ) (c : ℚ) : IsLogPiecewiseLinear B fun x => ρ x ^ (c : ℝ) := of_rpow (h.2.smul c) fun x => by rw [mul_comm, NNReal.rpow_mul, rpow_lb (h.1 x)]

theorem inv (h : IsLogPiecewiseLinear B ρ) : IsLogPiecewiseLinear B fun x => (ρ x)⁻¹ := by simpa [NNReal.rpow_neg_one] using h.rpow (-1)

theorem div (h : IsLogPiecewiseLinear B ρ) (k : IsLogPiecewiseLinear B τ) : IsLogPiecewiseLinear B fun x => ρ x / τ x := h.mul k.inv

theorem inf (h : IsLogPiecewiseLinear B ρ) (k : IsLogPiecewiseLinear B τ) : IsLogPiecewiseLinear B fun x => ρ x ⊓ τ x :=
  of_rpow (h.2.inf k.2) fun x => by rw [ell_rpow_strictMono.monotone.map_min, rpow_lb (h.1 x), rpow_lb (k.1 x)]

theorem sup (h : IsLogPiecewiseLinear B ρ) (k : IsLogPiecewiseLinear B τ) : IsLogPiecewiseLinear B fun x => ρ x ⊔ τ x :=
  of_rpow (h.2.sup k.2) fun x => by rw [ell_rpow_strictMono.monotone.map_max, rpow_lb (h.1 x), rpow_lb (k.1 x)]

theorem of_greatest {s : Finset α} {φ : α → X → ℝ≥0} (h : ∀ a ∈ s, IsLogPiecewiseLinear B (φ a)) (l : ∀ x, ∀ a ∈ s, φ a x ≤ ρ x)
    (e : ∀ x, ∃ a ∈ s, ρ x ≤ φ a x) : IsLogPiecewiseLinear B ρ :=
  have p (x) : 0 < ρ x := let ⟨a, m, _⟩ := e x; ((h a m).1 x).trans_le (l x a m)
  ⟨p, .of_greatest (fun a m => (h a m).2) (fun x a m => (logb_le_iff ((h a m).1 x) (p x)).2 (l x a m))
    fun x => (e x).imp fun a k => ⟨k.1, (logb_le_iff (p x) ((h a k.1).1 x)).2 k.2⟩⟩

theorem root {N : X → Row m → ℝ≥0} (n : ∀ x, IsNorm K (N x)) (h : ∀ a ≠ 0, IsLogPiecewiseLinear B (N · a)) (i) : IsLogPiecewiseLinear B fun x => root (N x) i := by
  obtain ⟨S, s, e⟩ := exists_pivots K i
  simpa using (of_greatest (ρ := fun x => (Minors.root (N x) i)⁻¹) (s := S) (fun a m => (h a (ne_zero_of_pivots (s m))).inv)
    (fun x a m => inv_anti₀ ((n x).root_pos i) (root_le (s m))) fun x => (e _ (n x)).imp (by simp +contextual)).inv

end IsLogPiecewiseLinear

variable (B) in
structure Tame (y : X → Hs m) : Prop where
  bounded : ∃ K, ∀ x, height (y x) ≤ K
  isPiecewiseLinear₂ (a : Row m) : IsPiecewiseLinear₃ B fun x => lg ((y x).form a)

namespace Tame
variable (h : Tame B y) (k : Tame B z)
include h

theorem region : ∀ᶠ R in Filter.atTop, ∀ x, y x ∈ region _ R :=
  let ⟨K, l⟩ := h.1; ((tendsto_pow_atTop_atTop_of_one_lt one_lt_ell).eventually_ge_atTop K).mono fun _ k x => mem_region_iff_height.2 ((l x).trans k)

theorem form (n : a ≠ 0) : IsLogPiecewiseLinear B fun x => ‖(y x).form a‖₊ := ⟨by simp [n], h.2 a⟩

theorem smul (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : Tame B fun x => γ • y x := by
  obtain ⟨R, r⟩ := h.region.exists
  obtain ⟨K, l⟩ := exists_spread_le (isCompact_singleton (x := γ)) R
  refine ⟨⟨K * ℓ ^ R, fun x => by grw [height_le_spread (y x), l γ rfl _ (r x), mem_region_iff_height.1 (r x)]⟩, fun a => ?_⟩
  by_cases n : a ᵥ* γ.1 = 0
  · simpa [SteinbergForms.Hs.form_smul, n, lg] using IsPiecewiseLinear₃.zero
  · exact ((h.form n).div (h.form (Hs.row_ne_zero γ (.last m)))).2.congr fun x => congrArg lb ((y x).nnnorm_form_smul γ a).symm

theorem canon : IsLogPiecewiseLinear B fun x => canon (y x) := by
  obtain ⟨R, r⟩ := h.region.exists
  obtain ⟨S, l⟩ := (finiteUpToPowers_logForm (m := m) R).exists_le
  refine .of_greatest (s := S) (fun γ _ => ?_) (fun x γ _ => logForm_le γ (y x)) fun x => let ⟨γ, e⟩ := exists_logForm_eq (y x); e ▸ l γ _ (r x)
  obtain ⟨n, e⟩ := exists_int_logb γ.1.det
  simp only [nnnorm_logForm]
  exact .div ⟨fun _ => Hs.det_pos γ, (IsPiecewiseLinear₃.const n).congr fun _ => by simp [lb, e]⟩ <| by
    simpa [prod_fn] using prod_induction (s := univ) _ (IsLogPiecewiseLinear B) (fun _ _ => .mul) (.ell 0) fun i _ => h.form (Hs.row_ne_zero γ i)

theorem size (n : a ≠ 0) : IsLogPiecewiseLinear B fun x => size (y x) a := (h.form n).mul (by simpa using h.canon.rpow (m + 1)⁻¹)

include k

theorem capped : IsLogPiecewiseLinear B fun x => capped (y x) (z x) := by
  obtain ⟨R, p, q⟩ := (h.region.and k.region).exists
  obtain ⟨S, n, l⟩ := exists_ratio_eq m R
  exact .inf (.of_greatest (fun a m => have n := ne_of_mem_of_not_mem m n; (h.size n).div (k.size n))
    (fun _ _ _ => NNReal.div_le_of_le_mul (size_le_ratio ..)) fun x => l _ (p x) _ (q x)) (.ell 4)

theorem side (s) (n : a ≠ 0) : IsLogPiecewiseLinear B fun x => side (y x) (z x) s a := by cases s; exacts [k.size n, (h.size n).div (h.capped k)]

theorem joint (n : a ≠ 0) : IsLogPiecewiseLinear B fun x => joint (y x) (z x) a := (h.side k _ n).sup (h.side k _ n)

theorem root (i) : IsLogPiecewiseLinear B fun x => root (Minors.joint (y x) (z x)) i :=
  let ⟨⟨_, p⟩, _, q⟩ := And.intro h.1 k.1
  .root (fun x => isNorm_joint (le_sup_of_le_left (p x)) (le_sup_of_le_right (q x))) (fun _ => h.joint k) i

end Tame
end SteinbergForms.Minors
