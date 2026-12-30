import Gln.Reciprocity.FontaineMazur.Local.Transport.Shrinking
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.DefinableDimension

noncomputable section

open NumberField Real Filter FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {B : Base} {S : Scale ℕ} {P : ℕ → Points} {β : ∀ k, (P k).Pairing} (E : Elements S β)
  {A : ℕ → Type} [∀ k, AddCommGroup (A k)]

section Scalars

variable {R : Type} [CommRing R] [∀ k, Module R (A k)]

variable (A) in
def times (a : ℕ → R) : E.El A →+ E.El A := E.map fun k => DistribSMul.toAddMonoidHom (A k) (a k)

instance [S.Moderate A] (a : ℕ → R) : E.IsDefHom (times E A a) := by unfold times; infer_instance

scoped instance : SMul (ℕ → R) (E.El A) := ⟨fun a => times E A a⟩

theorem smul_eq_map (a : ℕ → R) (f : ∀ k, A k →+ A k) (h : ∀ k x, a k • x = f k x) (x : E.El A) : a • x = E.map f x :=
  DFunLike.congr_fun (E.map_congr h) x

scoped instance : Module (ℕ → R) (E.El A) where
  one_smul x := (smul_eq_map E _ (fun _ => .id _) (by simp) x).trans (E.id_map x)
  mul_smul a b x := (E.map_map _ (by simp [mul_smul]) x).symm
  smul_zero a := map_zero (times E A a)
  smul_add a := map_add (times E A a)
  add_smul a b x := (smul_eq_map E _ _ (by simp [add_smul]) x).trans (E.add_map _ _ x)
  zero_smul x := (smul_eq_map E _ (fun _ => 0) (by simp) x).trans (E.zero_map x)

@[simp] theorem times_apply (a : ℕ → R) (x : E.El A) : times E A a x = a • x := rfl

theorem smul_eq_zero_of_dvd {a b : ℕ → R} (h : ∀ k, a k ∣ b k) {x : E.El A} (zero : a • x = 0) : b • x = 0 := by
  obtain ⟨c, rfl⟩ := pi_dvd_iff.2 h
  rw [mul_comm, mul_smul, zero, smul_zero]

end Scalars

def len (x : ℝ) : E.Dim := E.value fun k => x * k

theorem len_add (x y : ℝ) : len E (x + y) = len E x + len E y := by simp only [len, add_mul, E.value_add]

@[simp] theorem len_zero : len E 0 = 0 := by simp [len]

theorem len_mono {x y : ℝ} (h : x ≤ y) : len E x ≤ len E y := E.value_mono fun _ => by gcongr

theorem len_lt (pos : 0 < E.value fun k => k) {x y : ℝ} (h : x < y) : len E x < len E y := by
  simpa only [len, E.value_const_mul] using mul_lt_mul_of_pos_right (E.real_lt_real.2 h) pos

variable (S) in
def HasRate (j : ℕ → ℕ) (ε : ℝ) : Prop := S.Small fun k => |j k - ε * k|

variable {j e : ℕ → ℕ} {ε η s : ℝ} {a : ℕ → 𝓞 B.E} {D D' T : Radii B}

theorem hasRate_const (n : ℕ) : HasRate S (fun _ => n) 0 := by simpa [HasRate] using S.small_const n

theorem hasRate_ceil (h : 0 ≤ ε) : HasRate S (fun k => ⌈ε * k⌉₊) ε :=
  S.small_one.mono fun _ => Nat.abs_ceil_sub_le (by positivity)

theorem HasRate.add (h : HasRate S j ε) (h' : HasRate S e η) : HasRate S (fun k => j k + e k) (ε + η) :=
  (Scale.Small.add h h').mono fun k => le_trans (by push_cast; ring_nf; rfl) (abs_add_le _ _)

theorem HasRate.const_mul (h : HasRate S j ε) (n : ℕ) : HasRate S (fun k => n * j k) (n * ε) :=
  (Scale.Small.const_mul h n).mono fun k => by simp [mul_assoc, ← mul_sub, abs_mul]

theorem HasRate.succ (h : HasRate S j ε) : HasRate S (fun k => j k + 1) ε := by simpa using h.add (hasRate_const 1)

variable (S) in
def HasSize (a : ℕ → 𝓞 B.E) (T : Radii B) : Prop :=
  ∃ f, S.Small f ∧ ∀ (k : ℕ) (w : InfinitePlace B.E), w (a k) ≤ exp (k * T w + f k)

theorem HasSize.mono (h : HasSize S a T) (le : ∀ w, T w ≤ D w) : HasSize S a D :=
  h.imp fun _ h => ⟨h.1, fun k w => (h.2 k w).trans (by gcongr; exact le w)⟩

theorem HasRate.hasSize (h : HasRate S j ε) (C : ℝ) (T : Radii B)
    (le : ∀ k (w : InfinitePlace B.E), w (a k) ≤ C * exp (T w) ^ j k) : HasSize S a (ε • T) := by
  refine ⟨_, (S.small_const C).add (Scale.Small.const_mul h ‖T‖), fun k w => (le k w).trans ?_⟩
  have : C ≤ exp C := by linarith [add_one_le_exp C]
  refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, Pi.smul_apply, smul_eq_mul]
  have : T w * (j k - ε * k) ≤ ‖T‖ * |j k - ε * k| :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact norm_le_pi_norm T w)
  linarith

theorem hasSize_const (a : 𝓞 B.E) : HasSize S (fun _ => a) 0 := by
  simpa using (hasRate_const 0).hasSize (S := S) (a := fun _ => a) ‖B.emb a‖ 0 fun _ w => by
    simpa [B.norm_emb_apply] using norm_le_pi_norm (B.emb a) w

def Fits (D : Radii B) : Prop := 0 < degree D ∧ degree D < B.unit

variable [∀ k, Module B.Adic (A k)]

variable (B A) in
structure BoxSystem (s : ℝ) where
  box : Radii B → AddSubgroup (E.El A)
  [isDef : ∀ D, E.IsDef (box D)]
  dim_box : ∀ {D}, Fits D → E.dim (box D) = len E (s * degree D)
  smul_mem' : ∀ {D D' a x}, Fits D → Fits D' → HasSize S a (D' - D) → x ∈ box D →
    (fun k => algebraMap _ B.Adic (a k)) • x ∈ box D'
  rank_le : ∀ {e η}, HasRate S e η → η ≤ 1 → E.rank (times E A fun k => B.gen ^ e k) ≤ len E (s * ((1 - η) * B.unit))

namespace BoxSystem

attribute [instance] isDef

variable {E} (𝔅 : BoxSystem B E A s) {x y : E.El A}

def Good (D : Radii B) : Prop :=
  ∀ {e η}, HasRate S e η → η * B.unit + degree D ≤ B.unit → ∀ x ∈ 𝔅.box D, (fun k => B.gen ^ e k) • x = 0 → x = 0

theorem smul_mem (h : Fits D) (h' : Fits D') (size : HasSize S a T) (le : ∀ w, D w + T w ≤ D' w) (mem : x ∈ 𝔅.box D) :
    (fun k => algebraMap _ B.Adic (a k)) • x ∈ 𝔅.box D' :=
  𝔅.smul_mem' h h' (size.mono fun w => le_sub_iff_add_le'.2 (le w)) mem

theorem const_smul_mem (h : Fits D) (a : 𝓞 B.E) (mem : x ∈ 𝔅.box D) :
    (fun _ : ℕ => algebraMap _ B.Adic a) • x ∈ 𝔅.box D := 𝔅.smul_mem h h (hasSize_const a) (by simp) mem

theorem mono (h : Fits D) (h' : Fits D') (le : ∀ w, D w ≤ D' w) : 𝔅.box D ≤ 𝔅.box D' := fun x mem => by
  simpa [← Pi.one_def] using 𝔅.smul_mem h h' (hasSize_const 1) (by simpa) mem

variable {𝔅} in
theorem Good.eq_zero (good : 𝔅.Good D) (h : Fits D) {c : B.Adic} (ne : c ≠ 0) (mem : x ∈ 𝔅.box D)
    (zero : (fun _ : ℕ => c) • x = 0) : x = 0 := by
  obtain ⟨T, -, dvd, -⟩ := exists_order ne
  exact good (hasRate_const (T + 1)) (by simpa using h.2.le) x mem (smul_eq_zero_of_dvd E (fun _ => dvd) zero)

variable [S.Moderate A]

include 𝔅 in
theorem entropy_le : E.entropy A ≤ len E (s * B.unit) := by
  have := 𝔅.rank_le (hasRate_const 0) zero_le_one
  rwa [Elements.rank, AddMonoidHom.range_eq_top.2 fun x => ⟨x, by simp [← Pi.one_def]⟩, E.dim_top, sub_zero, one_mul] at this

include 𝔅 in
theorem pow_smul_eq_zero (h : HasRate S e 1) (x : E.El A) : (fun k => B.gen ^ e k) • x = 0 :=
  DFunLike.congr_fun ((E.rank_nonpos_iff (times E A fun k => B.gen ^ e k)).1 (by simpa using 𝔅.rank_le h le_rfl)) x

theorem dim_le_dim_inf (h : Fits D) (L : AddSubgroup (E.El A)) [E.IsDef L] :
    E.dim L ≤ E.dim (L ⊓ 𝔅.box D) + len E (s * (B.unit - degree D)) := by
  have := len_add E (s * (B.unit - degree D)) (s * degree D)
  rw [← mul_add, sub_add_cancel] at this
  linarith [E.dim_sup_add_dim_inf L (𝔅.box D), E.dim_le (L ⊔ 𝔅.box D), 𝔅.entropy_le, 𝔅.dim_box h]

theorem mem_of_pow_smul_mem (h : Fits D) (h' : Fits (D + η • logs B.ϖ)) (good : 𝔅.Good (D + η • logs B.ϖ))
    (rate : HasRate S e η) (X : AddSubgroup (E.El A)) [E.IsDef X] (le : 𝔅.box D ≤ X)
    (inj : ∀ x ∈ X, (fun k => B.gen ^ e k) • x = 0 → x = 0) (mem : y ∈ X)
    (small : (fun k => B.gen ^ e k) • y ∈ 𝔅.box (D + η • logs B.ϖ)) : y ∈ 𝔅.box D := by
  have unit := B.unit_pos
  obtain ⟨θ, hθ⟩ : ∃ θ, θ * B.unit = B.unit - degree D - η * B.unit := ⟨_, div_mul_cancel₀ _ unit.ne'⟩
  have lt : degree D + η * B.unit < B.unit := by simpa using h'.2
  have rest := hasRate_ceil (S := S) (ε := θ) (by nlinarith)
  suffices 𝔅.box D = X ⊓ (𝔅.box (D + η • logs B.ϖ)).comap (times E A fun k => B.gen ^ e k) from this ▸ ⟨mem, small⟩
  refine E.eq_of_le_of_dim_le (le_inf le fun x hx => ?_) ?_
  · simpa using 𝔅.smul_mem h h' (rate.hasSize (a := fun k => B.ϖ ^ e k) 1 (logs B.ϖ)
      (by simp [exp_logs B.ϖ_ne_zero])) (fun _ => le_rfl) hx
  · have rank := 𝔅.rank_le (rest.add rate) (by nlinarith [h.1])
    rw [show (1 - (θ + η)) * B.unit = degree D by linarith, ← 𝔅.dim_box h] at rank
    refine le_trans (E.dim_le_of_injOn _ (AddMonoidHom.range _) (times E A fun k => B.gen ^ (⌈θ * k⌉₊ + e k))
      (fun x _ => ⟨x, rfl⟩) fun x hx zero => inj x hx.1 (good rest (by simp; linarith) _ hx.2 ?_)) rank
    simpa [smul_smul, Pi.mul_def, pow_add] using zero

theorem dim_le_of_shrinking {α : B.Adic} {Δ H : Radii B} (σ : Shrinking α Δ H) (rate : HasRate S j ε)
    (h : Fits D) (h₁ : Fits (D + ε • H)) (h₂ : Fits (D + ε • H + ε • Δ)) (h₃ : Fits (D + (σ.room * ε) • logs B.ϖ))
    (room : σ.room * ε * B.unit + degree (D + ε • H) ≤ B.unit)
    (good₁ : 𝔅.Good (D + ε • H)) (good₃ : 𝔅.Good (D + (σ.room * ε) • logs B.ϖ))
    (L Y : AddSubgroup (E.El A)) [E.IsDef L] [E.IsDef Y] (stable : ∀ (c : ℕ → B.Adic), ∀ x ∈ L, c • x ∈ L)
    (le : Y ≤ L ⊓ 𝔅.box (D + ε • H)) (moved : ∀ y ∈ Y, (fun k => α ^ j k) • y ∈ 𝔅.box (D + ε • H + ε • Δ)) :
    E.dim Y ≤ E.dim (L ⊓ 𝔅.box D) := by
  choose t₁ t₂ eq size using fun k => σ.exists_eq (j k)
  set p : ℕ → B.Adic := fun k => algebraMap _ _ σ.factor ^ j k with hp
  obtain ⟨u, hu⟩ := (Pi.isUnit_iff.2 fun k => σ.isUnit.pow (j k) : IsUnit p).exists_right_inv
  have back (x : E.El A) : p • u • x = x := by rw [smul_smul, hu, one_smul]
  refine E.dim_le_of_injOn _ _ (times E A u) (fun y hy => ⟨stable u y (le hy).1, ?_⟩)
    fun y _ (zero : u • y = 0) => by rw [← back y, zero, smul_zero]
  refine 𝔅.mem_of_pow_smul_mem h h₃ good₃ (rate.const_mul σ.room) ((𝔅.box (D + ε • H)).comap (times E A p))
    (fun x hx => ?_) (fun x hx zero => ?_) (by simpa [back] using (le hy).2) ?_
  · simpa using 𝔅.smul_mem h h₁ (rate.hasSize (a := fun k => σ.factor ^ j k) 1 H fun k w => by
      simpa using pow_le_pow_left₀ (by positivity) (σ.factor_le w) _) (fun _ => le_rfl) hx
  · have := good₁ (rate.const_mul σ.room) room (p • x) hx (by rw [smul_comm, zero, smul_zero])
    rw [← back x, smul_comm, this, smul_zero]
  · have e : (fun k => B.gen ^ (σ.room * j k)) =
        ((fun k => algebraMap _ _ (t₁ k)) + (fun k => algebraMap _ _ (t₂ k)) * fun k => α ^ j k) * p :=
      funext fun k => (eq k).trans (mul_comm _ _)
    rw [times_apply, e, mul_smul _ p, back, add_smul, mul_smul _ _ y]
    refine add_mem (𝔅.smul_mem h₁ h₃ (rate.hasSize (1 + B.radius) (fun w => σ.room * logs B.ϖ w - H w) fun k w => ?_)
        (fun w => by simp; linarith) (le hy).2)
      (𝔅.smul_mem h₂ h₃ (rate.hasSize (1 + B.radius) (fun w => σ.room * logs B.ϖ w - (H w + Δ w)) fun k w => ?_)
        (fun w => by simp; linarith) (moved y hy))
    all_goals rw [exp_sub, exp_nat_mul, exp_logs B.ϖ_ne_zero]
    exacts [(size k w).1, (size k w).2]

end BoxSystem

end FontaineMazurTheory.Local.Transport
