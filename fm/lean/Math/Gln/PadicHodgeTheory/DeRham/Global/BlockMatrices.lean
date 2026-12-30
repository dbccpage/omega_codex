import Gln.PadicHodgeTheory.DeRham.Global.LocalData
import Gln.PadicHodgeTheory.DeRham.Global.LinearSystem

noncomputable section

namespace GlobalDeRham.Main

open DeRhamLocal WittVector Finset Filter Function

variable {p : ℕ} [Fact p.Prime] {ι d o : Type} [Fintype ι] [Fintype d] [DecidableEq ι] [DecidableEq d] [DecidableEq o]

omit [Fintype ι] [Fintype d] [DecidableEq d] in
theorem blockY_rel {R R' : Type*} [Zero R] [Zero R'] {q : R → R' → Prop} (zero : q 0 0) {Ψ : ι → Matrix d d R}
    {s : ι → R} {Ψ' : ι → Matrix d d R'} {s' : ι → R'} (hΨ : ∀ a e e', q (Ψ a e e') (Ψ' a e e'))
    (hs : ∀ a, q (s a) (s' a)) (x y) : q (blockY (o := o) Ψ s x y) (blockY (o := o) Ψ' s' x y) := by
  obtain x | x := x <;> obtain y | y := y
  · exact hΨ ..
  · exact zero
  · exact zero
  · simp only [blockY, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
    split_ifs
    exacts [hs _, zero]

omit [Fintype ι] [Fintype d] [DecidableEq d] [DecidableEq ι] [DecidableEq o] in
theorem blockW_rel {R R' : Type*} [Zero R] [Zero R'] {q : R → R' → Prop} (zero : q 0 0) {h T : ι → Matrix o d R}
    {h' T' : ι → Matrix o d R'} (hh : ∀ a e e', q (h a e e') (h' a e e')) (hT : ∀ a e e', q (T a e e') (T' a e e'))
    (x y) : q (blockW h T x y) (blockW h' T' x y) := by
  obtain x | x := x <;> obtain y | y := y
  · exact hh ..
  · exact zero
  · exact zero
  · exact hT ..

variable {Γ : Type} [Group Γ] {χ : Γ →* ℤ_[p]ˣ} {res : PadicAbsoluteGaloisGroup₃ p →* Γ} {σ : Γ →* Matrix d d ℤ_[p]}

section
variable {K : ℕ} (Z : Pack χ res σ ι K)

def Pack.Φ (γ : Γ) : Matrix (ι × d ⊕ ι × Option d) (d ⊕ ι × Option d) (Ainf p) := blockY (Z.Ψ γ) (Z.s γ)

def Pack.H : Matrix (Option d ⊕ ι × Option d) (ι × d ⊕ d) (Ainf p) := blockW Z.h Z.R

omit [Fintype ι]

theorem Pack.small_Φ (γ x y) : IsSmall (Z.Φ γ x y) :=
  blockY_rel (q := fun a _ => IsSmall a) isSmall_zero (Ψ' := Z.Ψ γ) (s' := Z.s γ) (Z.small_Ψ γ) (Z.small_s γ) x y

omit [DecidableEq ι] in
theorem Pack.small_H (x y) : IsSmall (Z.H x y) :=
  blockW_rel (q := fun a _ => IsSmall a) isSmall_zero (h' := Z.h) (T' := Z.R) Z.small_h Z.small_R x y

theorem Pack.level_Φ (γ ν) (near : Near (3 * K) (χ ν)) (one : (σ ν).map (PadicInt.toZModPow K) = 1) (x y) :
    Z.Φ (γ * ν) x y - Z.Φ γ x y ∈ modulus p K :=
  blockY_rel (q := fun a b => a - b ∈ modulus p K) (by simp) (fun a => (Z.level γ ν near one a).1)
    (fun a => (Z.level γ ν near one a).2) x y

theorem Pack.moves_Φ (g γ x y) : Z.Φ (res g * γ) x y - galoisAinf g (Z.Φ γ x y) ∈ modulus p K :=
  blockY_rel (q := fun a b => a - galoisAinf g b ∈ modulus p K) (by simp) (fun a => (Z.moves g γ a).1)
    (fun a => (Z.moves g γ a).2) x y

end

variable {L : ℕ → ℕ} {𝒪 : ℕ → Subring (Ainf p)} {N : Type*} [AddCommGroup N] (op : (∀ k, 𝒪 k) →+* AddMonoid.End N)

variable (𝒪) in
def at' (k : ℕ) : (∀ k, 𝒪 k) →+* Ainf p := (𝒪 k).subtype.comp (Pi.evalRingHom (fun k => 𝒪 k) k)

theorem at'_apply (k : ℕ) (x : ∀ k, 𝒪 k) : at' 𝒪 k x = (x k).1 := rfl

theorem at'_ext {x y : ∀ k, 𝒪 k} (h : ∀ k, at' 𝒪 k x = at' 𝒪 k y) : x = y := funext fun k => Subtype.ext (h k)

theorem op_mul (x y : ∀ k, 𝒪 k) (v : N) : op (x * y) v = op x (op y v) := by rw [map_mul]; rfl

theorem op_sum {a : Type} (t : Finset a) (x : a → ∀ k, 𝒪 k) (v : N) : op (∑ i ∈ t, x i) v = ∑ i ∈ t, op (x i) v := by
  rw [map_sum]
  exact AddMonoidHom.finsetSum_apply ..

theorem op_sub (x y : ∀ k, 𝒪 k) (v : N) : op (x - y) v = op x v - op y v := by rw [map_sub]; rfl

def hom (x : ∀ k, 𝒪 k) : N →+ N := op x

theorem op_matrix_mul {a b c : Type} [Fintype b] [Fintype c] (X : Matrix a b (∀ k, 𝒪 k)) (Y : Matrix b c (∀ k, 𝒪 k))
    (v : c → N) (r : a) : ∑ e, op ((X * Y) r e) (v e) = ∑ e, op (X r e) (∑ e', op (Y e e') (v e')) := by
  simp only [Matrix.mul_apply, op_sum, op_mul, map_sum (op _)]
  exact Finset.sum_comm

theorem exists_system (Z : ∀ k, Pack χ res σ ι (L k)) (γ : ℕ → Γ) (hΦ : ∀ k a b, (Z k).Φ (γ k) a b ∈ 𝒪 k)
    (hH : ∀ k a b, (Z k).H a b ∈ 𝒪 k) :
    ∃ (Ψ : ι → Matrix d d (N →+ N)) (s : ι → N →+ N) (h R : ι → Matrix (Option d) d (N →+ N))
      (M M' : Matrix (Option d) d (∀ k, 𝒪 k)),
      (∀ a b v, op (fun k => ⟨_, hΦ k a b⟩) v = blockY Ψ s a b v) ∧
      (∀ a b v, op (fun k => ⟨_, hH k a b⟩) v = blockW h R a b v) ∧
      (∀ k, MatrixCongruentModulus (L k) (M.map (at' 𝒪 k)) ((Z k).A (γ k)) ∧ MatrixCongruentModulus (L k) (M'.map (at' 𝒪 k)) ((Z k).A' (γ k))) ∧
      (∀ (v w : d → N), (∀ e, w e = ∑ e', op (fun k => ((PadicInt.toZModPow (L k) (σ (γ k)⁻¹ e e')).val : 𝒪 k)) (v e')) →
        ∀ r, ∑ a, ∑ e, h a r e (∑ e', Ψ a e e' (w e')) = ∑ e, op (M r e) (v e)) ∧
      ∀ (v : d → N) r, ∑ a, s a (∑ e, R a r e (v e)) = ∑ e, op (M' r e) (v e) := by
  let Ψ (a : ι) : Matrix d d (∀ k, 𝒪 k) := .of fun e e' k => ⟨(Z k).Ψ (γ k) a e e', hΦ k (.inl (a, e)) (.inl e')⟩
  let s (a : ι) : ∀ k, 𝒪 k := fun k => ⟨(Z k).s (γ k) a, by
    simpa [Pack.Φ, blockY] using hΦ k (.inr (a, none)) (.inr (a, none))⟩
  let h (a : ι) : Matrix (Option d) d (∀ k, 𝒪 k) := .of fun r e k => ⟨(Z k).h a r e, hH k (.inl r) (.inl (a, e))⟩
  let R (a : ι) : Matrix (Option d) d (∀ k, 𝒪 k) := .of fun r e k => ⟨(Z k).R a r e, hH k (.inr (a, r)) (.inr e)⟩
  let J : Matrix d d (∀ k, 𝒪 k) := .of fun e e' k => ((PadicInt.toZModPow (L k) (σ (γ k)⁻¹ e e')).val : 𝒪 k)
  refine ⟨fun a => (Ψ a).map (hom op), fun a => hom op (s a), fun a => (h a).map (hom op), fun a => (R a).map (hom op),
    (∑ a, h a * Ψ a) * J, ∑ a, s a • R a, fun a b v => ?_, fun a b v => ?_, fun k => ⟨?_, ?_⟩, fun v w e r => ?_,
    fun v r => ?_⟩
  · have : (fun k => ⟨_, hΦ k a b⟩ : ∀ k, 𝒪 k) = blockY Ψ s a b := at'_ext fun k =>
      blockY_rel (q := fun x y => x = at' 𝒪 k y) (Ψ := (Z k).Ψ (γ k)) (s := (Z k).s (γ k)) (Ψ' := Ψ) (s' := s)
        (map_zero _).symm (fun _ _ _ => rfl) (fun _ => rfl) a b
    rw [this]
    exact blockY_rel (q := fun x (y : N →+ N) => op x v = y v) (by simp) (fun _ _ _ => rfl) (fun _ => rfl) a b
  · have : (fun k => ⟨_, hH k a b⟩ : ∀ k, 𝒪 k) = blockW h R a b := at'_ext fun k =>
      blockW_rel (q := fun x y => x = at' 𝒪 k y) (h := (Z k).h) (T := (Z k).R) (h' := h) (T' := R)
        (map_zero _).symm (fun _ _ _ => rfl) (fun _ _ _ => rfl) a b
    rw [this]
    exact blockW_rel (q := fun x (y : N →+ N) => op x v = y v) (by simp) (fun _ _ _ => rfl) (fun _ _ _ => rfl) a b
  · rw [Matrix.map_mul, Pack.A]
    refine MatrixCongruentModulus.mul (fun r e => ?_) fun e e' => ?_
    · simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, map_sum, map_mul]
      exact (Ideal.Quotient.eq (I := modulus p (L k))).1 rfl
    · simpa only [J, at'_apply, Matrix.map_apply, Matrix.of_apply, SubringClass.coe_natCast] using
        val_sub_padicIntToAinf_mem_modulus (L k) (σ (γ k)⁻¹ e e')
  · intro r e
    simp only [Pack.A', Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact (Ideal.Quotient.eq (I := modulus p (L k))).1 rfl
  · rw [op_matrix_mul]
    simp only [Matrix.sum_apply, op_sum]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) Finset.sum_comm
    rw [op_matrix_mul]
    simp only [e]
    rfl
  · simp only [Matrix.sum_apply, op_sum, Matrix.smul_apply, smul_eq_mul, op_mul]
    exact Eq.trans (Finset.sum_congr rfl fun a _ => map_sum (op (s a)) _ _) Finset.sum_comm

theorem IsTarget.congr {K c j₀ t j : ℕ} {A A' M M' : Matrix (Option d) d (Ainf p)} {x : Fin 5 → Ainf p} {ω : d → ℤ}
    (h : IsTarget K c j₀ t A A' x ω j) (e : MatrixCongruentModulus K M A) (e' : MatrixCongruentModulus K M' A') : IsTarget K c j₀ t M M' x ω j := by
  have last (a : d) : (M none a - M' none a) - (A none a - A' none a) ∈ modulus p K := by
    convert sub_mem (e none a) (e' none a) using 1
    ring
  refine ⟨h.thin, h.thin', fun a b => ⟨?_, ?_⟩, fun a => ?_, h.small, h.le, ?_⟩
  · simpa only [sub_add_sub_cancel] using add_mem (e (some a) b) (h.rows a b).1
  · simpa only [sub_add_sub_cancel] using add_mem (e' (some a) b) (h.rows a b).2
  · convert add_mem (Ideal.mul_mem_left _ ((p : Ainf p) ^ c) (last a)) (h.kills a) using 1
    ring
  · convert add_mem (Ideal.sum_mem _ (t := univ) fun a _ => Ideal.mul_mem_right (ω a : Ainf p) _ (last a)) h.range using 1
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring

variable {op} (zero : ∀ x : ∀ k, 𝒪 k, (∀ᶠ k in atTop, (x k).1 ∈ modulus p (L k)) → ∀ v, op x v = 0)
include zero

theorem op_congr {x y : ∀ k, 𝒪 k} (h : ∀ᶠ k in atTop, at' 𝒪 k x - at' 𝒪 k y ∈ modulus p (L k)) (v : N) :
    op x v = op y v := by
  rw [← sub_eq_zero, ← op_sub]
  exact zero _ h v

theorem exists_target {c j₀ t : ℕ → ℕ} {M M' : Matrix (Option d) d (∀ k, 𝒪 k)}
    (root : ∀ k, teichmuller p (rt (j₀ k) (pF p)) ∈ 𝒪 k) (inj : Injective (op fun k => ⟨_, root k⟩))
    (h : ∀ᶠ k in atTop, ∃ (x : Fin 5 → Ainf p) (ω : d → ℤ) (j : ℕ), (∀ l, x l ∈ 𝒪 k) ∧
      IsTarget (L k) (c k) (j₀ k) (t k) (M.map (at' 𝒪 k)) (M'.map (at' 𝒪 k)) x ω j) :
    (∀ v v' : d → N, (∀ r, ∑ e, op (M r e) (v' e) = ∑ e, op (M' r e) (v e)) →
      ∀ e, op (fun k => (p : 𝒪 k) ^ (L k - c k)) (v' e - v e) = 0) ∧
    (∀ e v, op (M none e - M' none e) (op (fun k => (p : 𝒪 k) ^ c k) v) = 0) ∧
    ∃ (F f : ∀ k, 𝒪 k) (j : ℕ → ℕ), (∀ᶠ k in atTop, IsSmall ((f k).1 - (p : Ainf p) ^ j k)) ∧
      (∀ᶠ k in atTop, j k + t k ≤ L k) ∧ (∀ v, op F v = 0 → op f v = 0) ∧
      ∀ v, ∃ u : d → N, op F v = ∑ e, op (M none e - M' none e) (u e) := by
  obtain ⟨y, hy⟩ := eventually_choice (β := fun k => (Fin 5 → 𝒪 k) × (d → ℤ) × ℕ)
    (q := fun k y => IsTarget (L k) (c k) (j₀ k) (t k) (M.map (at' 𝒪 k)) (M'.map (at' 𝒪 k)) (fun l => (y.1 l).1) y.2.1 y.2.2)
    (h.mono fun k ⟨x, ω, j, mem, ht⟩ => ⟨(fun l => ⟨x l, mem l⟩, ω, j), ht⟩)
  let x (l : Fin 5) : ∀ k, 𝒪 k := fun k => (y k).1 l
  have thin {u z : ∀ k, 𝒪 k} (h : ∀ᶠ k in atTop, teichmuller p (rt (j₀ k) (pF p)) - (u k).1 * (z k).1 ∈ modulus p (L k))
      (v : N) (e : op u v = 0) : v = 0 := by
    refine inj ?_
    rw [map_zero, op_congr zero (y := u * z) (h.mono fun k h => by rw [map_mul]; exact h), mul_comm, op_mul, e, map_zero]
  refine ⟨fun v v' e a => thin (u := x 0) (z := x 1) (hy.mono fun _ h => h.thin) _ ?_, fun a v => ?_,
    x 2 * x 4, x 4, fun k => (y k).2.2, hy.mono fun _ h => h.small, hy.mono fun _ h => h.le, fun v e => ?_, fun v => ?_⟩
  · have key (X : Matrix (Option d) d (∀ k, 𝒪 k)) (h : ∀ᶠ k in atTop, ∀ b, X.map (at' 𝒪 k) (some a) b -
        (p : Ainf p) ^ (L k - c k) * (x 0 k).1 * (1 : Matrix d d (Ainf p)) a b ∈ modulus p (L k)) (v : d → N) :
        ∑ e, op (X (some a) e) (v e) = op ((fun k => (p : 𝒪 k) ^ (L k - c k)) * x 0) (v a) := by
      rw [Fintype.sum_eq_single a fun b ne => zero _ (h.mono fun k h => ?_) _]
      · exact op_congr zero (h.mono fun k h => by simpa [at'_apply] using h a) _
      · simpa [Matrix.one_apply_ne' ne, at'_apply] using h b
    have := e (some a)
    rw [key M (hy.mono fun _ h b => (h.rows a b).1), key M' (hy.mono fun _ h b => (h.rows a b).2)] at this
    rw [← op_mul, mul_comm, map_sub, this, sub_self]
  · rw [← op_mul, mul_comm]
    exact zero _ (hy.mono fun k h => by simpa [at'_apply] using h.kills a) v
  · rw [op_mul] at e
    exact thin (u := x 2) (z := x 3) (hy.mono fun _ h => h.thin') _ e
  · refine ⟨fun a => op (fun k => (((y k).2.1 a : ℤ) : 𝒪 k)) v, ?_⟩
    simp only [← op_mul, ← op_sum]
    refine (op_congr zero (hy.mono fun k h => ?_) v).symm
    simp only [map_sum, map_mul, map_sub]
    simpa [at'_apply] using h.range

omit zero

theorem tendsto_ratio {u δ : ℕ → ℝ} {C m : ℕ} (pos : 0 < m) {i κ : ℕ → ℕ} (δpos : ∀ k, 0 < δ k)
    (le : ∀ᶠ k : ℕ in atTop, Real.exp (u k) ≤ k ^ C * δ k) (hκ : ∀ k, κ k = ⌈((m * k : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌉₊) :
    Tendsto (fun k => Real.exp (u k + i k * Real.log p) / (δ k * p ^ (i k + κ k))) atTop (nhds 0) := by
  have one : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have cube (k : ℕ) : k ≤ κ k ^ 3 := by
    have : ((m * k : ℕ) : ℝ) ≤ (κ k : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (((m * k : ℕ) : ℝ) ^ (1 / 3 : ℝ))) 3
      rwa [← hκ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
        Real.rpow_one] at this
    exact (Nat.le_mul_of_pos_left k pos).trans (by exact_mod_cast this)
  have top : Tendsto κ atTop atTop := tendsto_atTop_atTop.2 fun b => ⟨b ^ 3, fun k h =>
    (Nat.pow_le_pow_iff_left (by norm_num)).1 (h.trans (cube k))⟩
  refine squeeze_zero' (.of_forall fun k => by have := δpos k; positivity) (le.mono fun k le => ?_)
    ((tendsto_pow_const_div_const_pow_of_one_lt (3 * C) one).comp top)
  have := δpos k
  have hk : (k : ℝ) ^ C ≤ (κ k : ℝ) ^ (3 * C) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast cube k) C
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity), Function.comp_apply,
    div_le_div_iff₀ (by positivity) (by positivity), pow_add]
  calc _ ≤ ((κ k : ℝ) ^ (3 * C) * δ k) * p ^ i k * p ^ κ k := by
        gcongr
        exact le.trans (by gcongr)
    _ = _ := by ring

theorem exponent_le {ε : ℝ} {Q m : ℕ} (pos : 0 < m) (k : ℕ) :
    m * k - Q * ⌊ε * (m * k : ℕ)⌋₊ ≤ m * (⌈(1 - ε * Q) * k⌉₊ + Q) := by
  rw [tsub_le_iff_right, ← Nat.cast_le (α := ℝ)]
  have a := Nat.le_ceil ((1 - ε * Q) * k)
  have b := Nat.lt_floor_add_one (ε * (m * k : ℕ))
  have one : (1 : ℝ) ≤ m := Nat.one_le_cast.2 pos
  have Q0 : (0 : ℝ) ≤ Q := Q.cast_nonneg
  push_cast at b ⊢
  nlinarith [mul_le_mul_of_nonneg_left a (zero_le_one.trans one), mul_le_mul_of_nonneg_left b.le Q0,
    mul_le_mul_of_nonneg_left one Q0]

theorem mul_floor_le {ε : ℝ} {Q : ℕ} (pos : 0 < ε) (lt : ε * Q < 1) (K : ℕ) : Q * ⌊ε * K⌋₊ ≤ K := by
  rw [← Nat.cast_le (α := ℝ)]
  have b := Nat.floor_le (show 0 ≤ ε * K by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left b (Q.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_left lt.le (K.cast_nonneg (α := ℝ))]

theorem abs_floor_sub_le {ε : ℝ} (pos : 0 < ε) (m k : ℕ) : |(⌊ε * (m * k : ℕ)⌋₊ : ℝ) - ε * m * k| ≤ 1 := by
  have := Nat.abs_floor_sub_le (show 0 ≤ ε * (m * k : ℕ) by positivity)
  rwa [mul_assoc, ← Nat.cast_mul]

theorem sizes {ε u lg : ℝ} {r D m Q C : ℕ} (pos : 0 < ε) (lt : ε * Q < 1) (upos : 0 < u) (lpos : 0 < lg) (hr : r ≠ 0)
    (hm : 0 < m) (eq : r ^ 2 * u = D * (m * lg)) (hC : r ^ 2 * C < Q) :
    1 ≤ D ∧ (0 < ε * Q * u - ε * m * (C * lg) ∧ ε * Q * u - ε * m * (C * lg) < u) ∧ (0 < ε * Q * u ∧ ε * Q * u < u) ∧
      r ^ 2 * (ε * Q * u - ε * m * (C * lg)) = ε * m * lg * (Q * D - (r ^ 2 * C : ℕ)) := by
  have one : 1 ≤ D := Nat.one_le_iff_ne_zero.2 (by
    rintro rfl
    have : 0 < r ^ 2 * u := by positivity
    simp [eq] at this)
  have e : r ^ 2 * (ε * Q * u - ε * m * (C * lg)) = ε * m * lg * (Q * D - (r ^ 2 * C : ℕ)) := by
    push_cast
    linear_combination ε * Q * eq
  have hQ : 0 < Q := by omega
  have gap : ((r ^ 2 * C : ℕ) : ℝ) < Q * D := by exact_mod_cast hC.trans_le (Nat.le_mul_of_pos_right Q one)
  have a : ε * Q * u < u := by nlinarith
  have b : 0 ≤ ε * m * (C * lg) := by positivity
  refine ⟨one, ⟨(mul_pos_iff_of_pos_left (show (0 : ℝ) < r ^ 2 by positivity)).1 ?_, by linarith⟩, ⟨by positivity, a⟩, e⟩
  rw [e]
  exact mul_pos (by positivity) (sub_pos.2 gap)

theorem final_le {ε lg a x x' err : ℝ} {D m Q C k : ℕ} (pos : 0 < ε) (lpos : 0 < lg) (one : 1 ≤ D) (hC : C < Q)
    (ha : a = ε * m * lg * (Q * D - C)) {i : ℕ} (hi : i = ⌊ε * (m * k : ℕ)⌋₊) (le : x' ≤ x + err) :
    ε * m * lg * k ≤ (a * k - x') + (x - (D * ((Q * i : ℕ) * lg) - ((C + 1) * i : ℕ) * lg)) + err := by
  have b : (i : ℝ) ≤ ε * (m * k : ℕ) := hi ▸ Nat.floor_le (by positivity)
  have gap : (C : ℝ) + 1 ≤ Q * D := by exact_mod_cast hC.trans_le (Nat.le_mul_of_pos_right Q one)
  have := mul_le_mul_of_nonneg_left b (mul_nonneg (sub_nonneg.2 gap) lpos.le)
  subst ha
  push_cast at this ⊢
  nlinarith

theorem pow_smul_eq_zero {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {g : A} {q m e t : ℕ}
    (h : Associated g ((q : A) ^ m)) (le : t ≤ m * e) {a : M} (zero : (q ^ t • AddMonoidHom.id M) a = 0) :
    g ^ e • a = 0 := by
  obtain ⟨c, hc⟩ : (q : A) ^ t ∣ g ^ e := (pow_dvd_pow _ le).trans (pow_mul (q : A) m e ▸ h.symm.pow_pow.dvd)
  rw [hc, mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, show q ^ t • a = 0 from zero, smul_zero]

section
variable {A : Type} [AddCommGroup A] {q : ℕ} (e : A ≃+ (d → ZMod q))

omit [Fintype d] [DecidableEq d] in
theorem eval_nsmul (c : ℕ) (a : d) (y : A) :
    ((Pi.evalAddMonoidHom (fun _ => ZMod q) a).comp e.toAddMonoidHom) ((c • AddMonoidHom.id A) y) =
      (c • AddMonoidHom.id (ZMod q)) (((Pi.evalAddMonoidHom (fun _ => ZMod q) a).comp e.toAddMonoidHom) y) := by
  simp

omit [DecidableEq d] in
theorem eval_mulVec [NeZero q] {X : Matrix d d (ZMod q)} {y y' : A} (h : e y' = X.mulVec (e y)) (a : d) :
    ((Pi.evalAddMonoidHom (fun _ => ZMod q) a).comp e.toAddMonoidHom) y' =
      (∑ c, ((X a c).val • AddMonoidHom.id (ZMod q)).comp
        ((Pi.evalAddMonoidHom (fun _ => ZMod q) c).comp e.toAddMonoidHom)) y := by
  simp [h, Matrix.mulVec, dotProduct]

theorem mulLeft_natCast (c : ℕ) (y : ZMod q) :
    AddMonoidHom.mulLeft (((c : ℤ) : ZMod q)) y = (c • AddMonoidHom.id (ZMod q)) y := by simp

theorem mulLeft_zero (y : ZMod q) : AddMonoidHom.mulLeft (((0 : ℤ) : ZMod q)) y = (0 : ZMod q →+ ZMod q) y := by simp

end

theorem natCast_sub_mem (O : Subring (Ainf p)) (K c : ℕ) : (c : O).1 - ((c : ℤ) : Ainf p) ∈ modulus p K := by simp

omit [DecidableEq d] in
theorem log_card_fun (K : ℕ) : Real.log (Nat.card (d → ZMod (p ^ K))) = Fintype.card d * (K * Real.log p) := by
  simp [Nat.card_fun]

theorem continuous_res {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (e : Ω →+* PadicAlgCl p)
    (res : PadicAbsoluteGaloisGroup₃ p →* Gal(Ω/ℚ)) (h : ∀ g x, e (res g x) = g (e x)) : Continuous res := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff ℚ Ω s).1 (by simpa using hs)
  let b := Module.finBasis ℚ E
  have : ∀ᶠ g in nhds (1 : PadicAbsoluteGaloisGroup₃ p), ∀ i, g ∈ MulAction.stabilizer (PadicAbsoluteGaloisGroup₃ p) (e (b i)) := eventually_all.2 fun i =>
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (e (b i))).eventually_mem (one_mem _)
  refine this.mono fun g hg => le ((IntermediateField.mem_fixingSubgroup_iff ..).2 fun x hx => ?_)
  have eq : (res g).toLinearMap ∘ₗ E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => e.injective ((h g _).trans (hg i))
  exact LinearMap.congr_fun eq ⟨x, hx⟩

theorem exists_level [TopologicalSpace Γ] [IsTopologicalGroup Γ] (cont : Continuous σ) (K : ℕ) :
    ∃ N : OpenNormalSubgroup Γ, N.toSubgroup.index ≤ p ^ (Fintype.card d * Fintype.card d * K) ∧
      ∀ ν ∈ N, (σ ν).map (PadicInt.toZModPow K) = 1 := by
  let f : Γ →* Matrix d d (ZMod (p ^ K)) := (PadicInt.toZModPow K).mapMatrix.toMonoidHom.comp σ
  refine ⟨{ toSubgroup := f.ker, isOpen' := ?_ }, ?_, fun ν h => h⟩
  · refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have : ∀ᶠ ν in nhds (1 : Γ), ∀ a b, ‖σ ν a b - σ 1 a b‖ < (p : ℝ) ^ (-K : ℤ) :=
      eventually_all.2 fun a => eventually_all.2 fun b => by
        have := NeZero.pos p
        have c : Continuous fun ν => ‖σ ν a b - σ 1 a b‖ := ((cont.matrix_elem a b).sub continuous_const).norm
        exact c.continuousAt.eventually_lt continuousAt_const (by simp only [sub_self, norm_zero]; positivity)
    refine this.mono fun ν h => (MonoidHom.mem_ker.2 ?_ : ν ∈ f.ker)
    rw [← map_one f]
    ext a b
    exact zmod_eq_iff.2 (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow ..).1 (h a b).le))
  · change f.ker.index ≤ _
    rw [← MonoidHom.ker_toHomUnits, Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective (fun x : f.toHomUnits.range => x.1.1)
      (Units.val_injective.comp Subtype.val_injective)).trans_eq ?_
    change Nat.card (d → d → ZMod (p ^ K)) = _
    simp only [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := d), ← pow_mul]
    ring_nf

theorem index_inf_le [TopologicalSpace Γ] {N N' : OpenNormalSubgroup Γ} {a m k q : ℕ}
    (h : N.toSubgroup.index ≤ q ^ (3 * (m * k))) (h' : N'.toSubgroup.index ≤ q ^ (a * (m * k))) :
    (N ⊓ N').toSubgroup.index ≤ q ^ ((3 + a) * m * k) :=
  (Subgroup.index_inf_le (H := N.toSubgroup) (K := N'.toSubgroup)).trans ((Nat.mul_le_mul h h').trans_eq (by ring))

theorem mem_inf [TopologicalSpace Γ] {N N' : OpenNormalSubgroup Γ} {g : Γ} : g ∈ N ⊓ N' ↔ g ∈ N ∧ g ∈ N' := Iff.rfl

end GlobalDeRham.Main
