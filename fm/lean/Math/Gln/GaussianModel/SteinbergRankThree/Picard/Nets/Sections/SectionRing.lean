import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.LeafPointFunctions

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H κ κ' : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasurableSpace H] [MulAction Γ H]
  {ν μ ξ ν' μ' : Line P Γ H} {w : ℝ} {f f' : σ → H → P → Cl} {α : Type*} {A B : Set (H × P)} {x : H × P} {n : ℕ}

instance instNeBotNNRealNhdsWithinOfNatIio_gaussianModel : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩

namespace IsSemiample

variable {ρ : P → ℝ≥0}

protected theorem eventually (h : IsSemiample ρ) (R) : ∀ᶠ n : ℕ in atTop, NefOn ⊥ (region P R) (ρ ^ n.factorial) := by
  obtain ⟨m, o, h⟩ := h R
  filter_upwards [eventually_ge_atTop m] with n l
  obtain ⟨k, e⟩ := Nat.dvd_factorial o l
  rw [e, pow_mul]; exact h.pow k

protected theorem pow (h : IsSemiample ρ) (n : ℕ) : IsSemiample (ρ ^ n) := fun R => (h R).imp fun m h => ⟨h.1, pow_right_comm ρ m n ▸ h.2.pow n⟩

theorem exists_le (h : IsSemiample ρ) (R) : ∃ c, ∀ z ∈ region P R, ρ z ≤ c := by
  obtain ⟨n, o, h⟩ := h R
  obtain ⟨c, l⟩ := exists_nef_le h
  exact ⟨1 ⊔ c, fun z r => le_sup_iff.2 ((le_total _ 1).imp_right fun a => (le_self_pow₀ a o.ne').trans (l z r))⟩

theorem exists_pos (h : IsSemiample ρ) (p : ∀ z, 0 < ρ z) (R) : ∃ c > 0, ∀ z ∈ region P R, c ≤ ρ z := by
  obtain ⟨n, o, h⟩ := h R
  obtain ⟨c, _, l⟩ := (domain_region ⊥ R).exists_pos h fun z _ => pow_pos (p z) n
  exact ⟨1 ⊓ c, by positivity, fun z r => inf_le_iff.2 ((le_total 1 _).imp_right fun a => (l z r).trans (pow_le_of_le_one zero_le a o.ne'))⟩

theorem nefSeq (h : IsSemiample ρ) (R w) : NefSeq ⊥ (region P R) fun (i : σ) z => ρ z ^ expo w i :=
  let ⟨n, o, h⟩ := h R
  (NefSeq.power h (.div (n := fun _ => n) (.expo w))).congr ((eventually_dvd_exponent w o.ne').mono fun i d z _ => by simp [← pow_mul, Nat.mul_div_cancel' d])

end IsSemiample

namespace Line

variable (μ ν)

theorem isWeight_ω : IsWeight fun _ : σ => μ.ω := ⟨fun R => (μ.step R).map fun f _ => f, fun R g =>
  let ⟨c, l⟩ := (μ.nef g).exists_le R; ⟨1, (const_le_size c one_pos).mono fun _ h z r => (l z r).trans h⟩⟩

theorem isMetric_ω (h : ∀ g z, 0 < μ.ω g z) : IsMetric fun _ : σ => μ.ω :=
  μ.isWeight_ω.isMetric fun R g => ((μ.nef g).exists_pos (h g) R).imp fun _ h => ⟨h.1, fun _ => h.2⟩

theorem isNef (w) : IsNef (μ.weight (σ := σ) w) := ⟨μ.isWeight_ω.power (.expo w), ⊥, fun R g => (μ.nef g).nefSeq R w⟩

theorem keeps_weight (w) : (μ.cocycle (σ := σ) w).Keeps (μ.weight w) := fun γ => by simp [weight, ← mul_pow, μ.keeps]

theorem add_cocycle (w) : (μ + ν).cocycle (σ := σ) w = μ.cocycle w * ν.cocycle w := by ext; simp [mul_pow]

theorem add_weight (w) : (μ + ν).weight (σ := σ) w = μ.weight w * ν.weight w := by ext : 3; simp [weight, mul_pow]

variable {μ ν} [LeafAction P Γ] {p : Polarisation P Γ}

theorem wide_polar : (polar H p).Wide p := ⟨1, one_pos, 0, by simp⟩

theorem Wide.add_left (h : μ.Wide p) (ν) : (ν + μ).Wide p := let ⟨n, o, ξ, e⟩ := h; ⟨n, o, n • ν + ξ, by rw [smul_add, e, add_assoc]⟩

theorem Wide.add_right (h : μ.Wide p) (ν) : (μ + ν).Wide p := add_comm ν μ ▸ h.add_left ν

theorem Wide.nsmul (h : μ.Wide p) : ∀ {n : ℕ}, n ≠ 0 → (n • μ).Wide p | n + 1, _ => succ_nsmul μ n ▸ h.add_left _

theorem Wide.isWide (h : μ.Wide p) (o : 0 < w) : IsWide p.ω (μ.weight (σ := σ) w) := by
  obtain ⟨n, _, ν, e⟩ := h
  have a := (μ.isNef (σ := σ) w).toIsWeight
  refine ⟨a, w / n, by positivity, (ν.isNef (w / n)).congr (a.div (p.isMetric _)) fun _ g => (eventually_exponent_nat_mul n (w / n)).mono fun i k z _ => ?_⟩
  rw [mul_div_cancel₀ _ (by positivity)] at k
  simp only [weight]; rw [k, pow_mul, ← nsmul_ω μ, e]; simp [mul_pow]

end Line

namespace IsSect

protected theorem zero : IsSect ν μ w (0 : σ → H → P → Cl) := ⟨.zero, by simp, by simp [IsNull]⟩

protected theorem add (a : IsSect ν μ w f) (b : IsSect ν μ w f') : IsSect ν μ w (f + f') :=
  ⟨a.1.add b.1, fun R g => by filter_upwards [a.le R g, b.le R g] with i a b z r using add_mul_le (a z r) (b z r),
    fun γ g => by convert (a.smul γ g).add (b.smul γ g) using 3; simp; ring⟩

protected theorem neg (a : IsSect ν μ w f) : IsSect ν μ w (-f) :=
  ⟨a.1.neg, by simpa using a.le, fun γ g => by convert (a.smul γ g).neg using 3; simp; ring⟩

protected theorem sub (a : IsSect ν μ w f) (b : IsSect ν μ w f') : IsSect ν μ w (f - f') := sub_eq_add_neg f f' ▸ a.add b.neg

protected theorem sum {s : Finset α} {f : α → σ → H → P → Cl} (h : ∀ a ∈ s, IsSect ν μ w (f a)) : IsSect ν μ w (∑ a ∈ s, f a) :=
  Finset.sum_induction _ _ (fun _ _ => IsSect.add) .zero h

protected theorem trans [LeafAction P Γ] (a : IsSect ν μ w f) (b : IsSect μ ξ w f') : IsSect ν ξ w (f' * f) where
  toIsTimes := b.1.mul a.1
  le R g := by
    filter_upwards [a.le R g, b.le R g] with i a b z r
    simp only [Pi.mul_apply]; grw [nnnorm_mul, mul_assoc, a z r, b z r]
  smul γ g := by
    convert ((a.smul γ g).mul_left (b.isMult g)).add ((b.smul γ g).mul_right ((a.isMult (γ⁻¹ • g)).smul γ⁻¹)) using 3; simp; ring

theorem shift (a : IsSect ν μ w f) (ξ) : IsSect (ν + ξ) (μ + ξ) w f :=
  ⟨a.1, fun R g => (a.le R g).mono fun i h z r => by simp only [Line.add_ω, mul_pow]; grw [← mul_assoc, h z r],
    fun γ g => by convert (a.smul γ g).mul_left ((ξ.cocycle w).isMult γ) using 3; simp; ring⟩

theorem cancel (a : IsSect (ν + ξ) (μ + ξ) w f) (p : ∀ g z, 0 < ξ.ω g z) : IsSect ν μ w f :=
  ⟨a.1, by simpa [mul_pow, ← mul_assoc, p] using a.le,
    fun γ g => by convert (a.smul γ g).mul_left ((ξ.unit γ).isInv.isMult_pow (.expo w)) using 3 with i z; have := ξ.factor_ne_zero γ z; simp [mul_pow]; field_simp⟩

protected theorem mul [LeafAction P Γ] (a : IsSect ν μ w f) (b : IsSect ν' μ' w f') : IsSect (ν + ν') (μ + μ') w (f * f') :=
  .trans (by simpa only [add_comm ν] using b.shift ν) (a.shift μ')

theorem nsmul_iff : IsSect (n • ν) (n • μ) w f ↔ IsSect ν μ (n * w) f := by
  have e := eventually_exponent_nat_mul (σ := σ) n w
  constructor <;> exact fun h => ⟨h.1, fun R g => (h.le R g).mp (e.mono fun i e => by simp [e, pow_mul]),
    fun γ g => (h.smul γ g).congr (e.mono fun i e => by simp [e, pow_mul])⟩

end IsSect

theorem units_trans : units ν μ w f ∩ units μ ξ w f' ⊆ units ν ξ w (f' * f) := fun _ h =>
  (h.1.and h.2).mono fun _ h => by simp only [Pi.mul_apply, nnnorm_mul, mul_assoc, h]

theorem units_shift (ξ) : units ν μ w f ⊆ units (ν + ξ) (μ + ξ) w f := fun _ h => h.mono fun _ h => by simp only [Line.add_ω, mul_pow, ← mul_assoc, h]

theorem units_cancel (p : ∀ g z, 0 < ξ.ω g z) : units (ν + ξ) (μ + ξ) w f = units ν μ w f := by simp [units, mul_pow, ← mul_assoc, (p _ _).ne']

theorem units_mul : units ν μ w f ∩ units ν' μ' w f' ⊆ units (ν + ν') (μ + μ') w (f * f') := fun _ h =>
  units_trans ⟨by simpa only [add_comm ν] using units_shift ν h.2, units_shift μ' h.1⟩

theorem units_nsmul : units (n • ν) (n • μ) w f = units ν μ (n * w) f :=
  Set.ext fun _ => eventually_congr ((eventually_exponent_nat_mul n w).mono fun i e => by simp [e, pow_mul])

namespace IsPower

theorem of_pow {u : P → Cl} (h : IsFn ⊥ u) (e : ∀ γ z, ν.factor γ z * u z = μ.factor γ z * u (γ⁻¹ • z)) (l : ∀ g z, ‖u z‖₊ * ν.ω g z ≤ μ.ω g z) :
    IsPower ν μ w fun (i : σ) _ z => u z ^ expo w i :=
  ⟨⟨.of_pow h w, fun _ g => .of_forall fun _ z _ => by grw [nnnorm_pow, ← mul_pow, l], by simp [← mul_pow, e, IsNull]⟩,
    fun _ _ => ⟨1, one_pos, 0, one_pos, u, h, by simp⟩⟩

theorem of_le (e : ν.factor = μ.factor) (l : ∀ g z, ν.ω g z ≤ μ.ω g z) : IsPower ν μ w (1 : σ → H → P → Cl) := by
  convert of_pow (σ := σ) (ν := ν) (μ := μ) (w := w) isFn_one (by simp [e]) (by simpa); simp

protected theorem one : IsPower μ μ w (1 : σ → H → P → Cl) := of_le rfl fun _ _ => le_rfl

theorem ell (n : ℤ) : IsPower (.const P Γ H n) 0 w fun (i : σ) _ _ => ((ℓ : Cl) ^ n) ^ expo w i :=
  of_pow (u := fun _ => _) (by is_fn) (by simp) (by simp [inv_mul_le_one])

protected theorem eventually (h : IsPower ν μ w f) (R g) : ∀ᶠ n : ℕ in atTop, ∃ p : P → Cl, IsFn ⊥ p ∧ ∀ᶠ c in 𝓝[<] 1, ∀ᶠ i in σ.𝒰,
    ∀ z ∈ region P R, ‖f i g z - p z ^ (expo w i / n.factorial)‖₊ * ν.ω g z ^ expo w i ≤ c * μ.ω g z ^ expo w i := by
  obtain ⟨m, o, c, l, p, k, h⟩ := h.power R g
  filter_upwards [eventually_ge_atTop m] with n le
  refine ⟨_, k.pow (n.factorial / m), mem_of_superset (Ioo_mem_nhdsLT l) fun d l => ?_⟩
  filter_upwards [h, eventually_dvd_exponent w n.factorial_ne_zero] with i h e z r
  grw [← pow_mul, mul_comm (_ / m), Nat.div_mul_div e (Nat.dvd_factorial o le), h z r, l.1]

protected theorem trans [LeafAction P Γ] (a : IsPower ν μ w f) (b : IsPower μ ξ w f') : IsPower ν ξ w (f' * f) := by
  refine ⟨a.1.trans b.1, fun R g => ?_⟩
  obtain ⟨n, ⟨p, hp, h⟩, q, hq, k⟩ := ((a.eventually R g).and (b.eventually R g)).exists
  obtain ⟨c, l : c < 1, h, k⟩ := (eventually_mem_nhdsWithin.and (h.and k)).exists
  refine ⟨_, n.factorial_pos, c, l, _, hq.mul hp, ?_⟩
  filter_upwards [h, k, a.le R g, b.le R g] with i h k a b z r
  have e (x y u v : Cl) : x * y - u * v = x * (y - v) + (x - u) * (y - (y - v)) := by ring
  simp only [Pi.mul_apply]; rw [mul_pow, e]; apply add_mul_le <;> rw [nnnorm_mul, mul_assoc]
  · grw [h z r, mul_left_comm, b z r]
  · grw [sub_mul_le (a z r) ((h z r).trans (mul_le_of_le_one_left' l.le)), k z r]

theorem shift (a : IsPower ν μ w f) (ξ) : IsPower (ν + ξ) (μ + ξ) w f := ⟨a.1.shift ξ, fun R g =>
  let ⟨n, o, c, l, p, k, h⟩ := a.power R g
  ⟨n, o, c, l, p, k, h.mono fun _ h z r => by simp only [Line.add_ω, mul_pow, ← mul_assoc]; grw [h z r]⟩⟩

theorem cancel (a : IsPower (ν + ξ) (μ + ξ) w f) (p : ∀ g z, 0 < ξ.ω g z) : IsPower ν μ w f :=
  ⟨a.1.cancel p, by simpa [mul_pow, ← mul_assoc, p] using a.power⟩

protected theorem mul [LeafAction P Γ] (a : IsPower ν μ w f) (b : IsPower ν' μ' w f') : IsPower (ν + ν') (μ + μ') w (f * f') :=
  .trans (by simpa only [add_comm ν] using b.shift ν) (a.shift μ')

theorem nsmul_iff (o : 0 < n) : IsPower (n • ν) (n • μ) w f ↔ IsPower ν μ (n * w) f := by
  refine ⟨fun h => ⟨IsSect.nsmul_iff.1 h.1, fun R g => ?_⟩, fun h => ⟨IsSect.nsmul_iff.2 h.1, fun R g => ?_⟩⟩ <;>
    obtain ⟨m, t, c, l, p, k, h⟩ := h.power R g
  · exact ⟨n * m, by positivity, c, l, p, k, h.mp ((eventually_exponent_nat_mul n w).mono fun i e => by simp [e, pow_mul, Nat.mul_div_mul_left _ _ o])⟩
  · refine ⟨m, t, c, l, _, k.pow n, h.mp ?_⟩
    filter_upwards [eventually_exponent_nat_mul n w, eventually_dvd_exponent w t.ne'] with i e d; simp [e, pow_mul, Nat.mul_div_assoc _ d]

end IsPower

protected theorem IsSect.one : IsSect μ μ w (1 : σ → H → P → Cl) := IsPower.one.1

protected theorem IsSect.pow [LeafAction P Γ] (a : IsSect ν μ w f) : ∀ n : ℕ, IsSect (n • ν) (n • μ) w (f ^ n)
  | 0 => pow_zero f ▸ .one
  | n + 1 => pow_succ f n ▸ (a.pow n).mul a

namespace Line.Unit

theorem mono (h : ν.Unit σ μ A) (s : B ⊆ A) : ν.Unit σ μ B := fun w o => (h w o).imp fun _ h => ⟨h.1, s.trans h.2⟩

theorem of_le (e : ν.factor = μ.factor) (l : ∀ g z, ν.ω g z ≤ μ.ω g z) : ν.Unit σ μ {x | ν.ω x.1 x.2 = μ.ω x.1 x.2} :=
  fun _ _ => ⟨1, .of_le e l, fun _ (h : _ = _) => by simp [units, h]⟩

theorem refl (μ : Line P Γ H) : μ.Unit σ μ A := (of_le rfl fun _ _ => le_rfl).mono fun _ _ => rfl

theorem const (n : ℤ) : (Line.const P Γ H n).Unit σ 0 A := fun _ _ => ⟨_, .ell n, fun _ _ =>
  .of_forall fun _ => by simpa using inv_mul_cancel₀ (pow_ne_zero _ (zpow_ne_zero n ell_pos.ne'))⟩

theorem trans [LeafAction P Γ] (a : ν.Unit σ μ A) (b : μ.Unit σ ξ B) : ν.Unit σ ξ (A ∩ B) := fun w o =>
  let ⟨_, a, s⟩ := a w o; let ⟨_, b, t⟩ := b w o; ⟨_, a.trans b, (inter_subset_inter s t).trans units_trans⟩

theorem add [LeafAction P Γ] (a : ν.Unit σ μ A) (b : ν'.Unit σ μ' B) : (ν + ν').Unit σ (μ + μ') (A ∩ B) := fun w o =>
  let ⟨_, a, s⟩ := a w o; let ⟨_, b, t⟩ := b w o; ⟨_, a.mul b, (inter_subset_inter s t).trans units_mul⟩

theorem shift [LeafAction P Γ] (a : ν.Unit σ μ A) (ξ) : (ν + ξ).Unit σ (μ + ξ) A := inter_self A ▸ a.add (refl ξ)

theorem cancel (a : (ν + ξ).Unit σ (μ + ξ) A) (p : ∀ g z, 0 < ξ.ω g z) : ν.Unit σ μ A :=
  fun w o => (a w o).imp fun _ h => ⟨h.1.cancel p, h.2.trans (units_cancel p).le⟩

theorem of_nsmul (a : (n • ν).Unit σ (n • μ) A) (p : 0 < n) : ν.Unit σ μ A := fun w o => by
  simpa only [IsPower.nsmul_iff p, units_nsmul, mul_div_cancel₀ w (Nat.cast_ne_zero.2 p.ne')] using a (w / n) (by positivity)

end Line.Unit

namespace IsNet

variable {q : κ → σ → H → P → Cl} {q' : κ' → σ → H → P → Cl}

protected theorem mul [LeafAction P Γ] (a : IsNet μ w q) (b : IsNet ν w q') : IsNet (μ + ν) w fun c : κ × κ' => q c.1 * q' c.2 :=
  ⟨fun c => by simpa using (a.power c.1).mul (b.power c.2),
    fun x => let ⟨c, a⟩ := a.cover x; let ⟨d, b⟩ := b.cover x; ⟨(c, d), by simpa using units_mul ⟨a, b⟩⟩⟩

protected theorem comp (a : IsNet μ w q) {e : κ' → κ} (s : e.Surjective) : IsNet μ w (q ∘ e) := ⟨fun _ => a.power _, fun x => s.exists.1 (a.cover x)⟩

theorem nsmul_iff (o : 0 < n) : IsNet (n • μ) w q ↔ IsNet μ (n * w) q := by
  have a {f : σ → _} := IsPower.nsmul_iff (ν := 0) (μ := μ) (w := w) (f := f) o
  have b {f : σ → _} := units_nsmul (n := n) (ν := 0) (μ := μ) (w := w) (f := f)
  simp only [smul_zero] at a b
  exact ⟨fun h => ⟨fun c => a.1 (h.1 c), by simpa only [b] using h.2⟩, fun h => ⟨fun c => a.2 (h.1 c), by simpa only [b] using h.2⟩⟩

end IsNet

theorem Line.exists_isNet {A : κ → Set (H × P)} (h : ∀ c, Line.Unit σ 0 μ (A c)) (k : ∀ x, ∃ c, x ∈ A c) (o : 0 < w) :
    ∃ q : κ → σ → H → P → Cl, IsNet μ w q := by
  choose q a s using fun c => h c w o
  exact ⟨q, a, fun x => (k x).imp fun c m => s c m⟩

end SteinbergRankThree.Picard
