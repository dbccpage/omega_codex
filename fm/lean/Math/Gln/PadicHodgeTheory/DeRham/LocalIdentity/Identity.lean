import Gln.PadicHodgeTheory.DeRham.SenTheory.HighOrderPole
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Gluing
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Convolutions
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.BoundedChains

noncomputable section

namespace DeRhamLocal

open Matrix Finset WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

namespace IdentityAux

local notation "φ" => (WittVector.frobenius : Ainf p →+* Ainf p)

theorem frob_pow_teichmuller (i : ℕ) (x : Flat p) : (φ ^ i) (teichmuller p x) = teichmuller p (x ^ p ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, frobenius_eq_map_frobenius, map_teichmuller,
      frobenius_def, ← pow_mul, ← pow_succ]

theorem root_add_pow₄ (j i : ℕ) (x : Flat p) : rt (j + i) x ^ p ^ i = rt j x := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_mul, ← add_assoc, root_succ_pow₃, ih]

theorem frob_pow_xi_add (j i : ℕ) : (φ ^ i) (xi p (j + i)) = xi p j := by
  rw [xi, xi, map_sub, map_natCast, frob_pow_teichmuller, root_add_pow₄]

theorem frob_pow_xi_sub {j i : ℕ} (le : j ≤ i) :
    (φ ^ i) (xi p (i - j)) = p - teichmuller p (pF p ^ p ^ j) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [xi, map_sub, map_natCast, frob_pow_teichmuller, Nat.add_sub_cancel, pow_add, pow_mul, root_pow₂]

theorem isSmall_frob_pow {a : Ainf p} (h : IsSmall a) (i : ℕ) : IsSmall ((φ ^ i) a) := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [pow_succ']; exact ih.frobenius

variable (p) in
def F (P Δ i : ℕ) : Ainf p := (∏ j ∈ range (i + 1), xi p (i - j) ^ P) *
  ((∏ j ∈ Icc 1 i, xi p (j + i) ^ (P - Δ)) * ∏ j ∈ Icc (i + 1) (2 * i), xi p (j + i) ^ P)

theorem frob_pow_F (P Δ i : ℕ) : (φ ^ i) (F p P Δ i) =
    (∏ j ∈ range (i + 1), ((p : Ainf p) - teichmuller p (pF p ^ p ^ j)) ^ P) * XiProduct p P Δ i := by
  rw [F, XiProduct, map_mul, map_mul, map_prod, map_prod, map_prod]
  congr 1
  · exact prod_congr rfl fun j hj => by rw [map_pow, frob_pow_xi_sub (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  · congr 1 <;> exact prod_congr rfl fun j hj => by rw [map_pow, frob_pow_xi_add]

theorem dvd_F_of_mem (P Δ : ℕ) {i m : ℕ} (h : m ∈ Icc (i + 1) (2 * i)) : xi p m ^ (P - Δ) ∣ F p P Δ i := by
  rw [mem_Icc] at h
  obtain ⟨j, rfl⟩ : ∃ j, m = j + i := ⟨m - i, by omega⟩
  exact ((dvd_prod_of_mem (fun j => xi p (j + i) ^ (P - Δ)) (mem_Icc.2 (by omega))).mul_right _).mul_left _

theorem dvd_F_of_notMem (P Δ : ℕ) {i m : ℕ} (le : m ≤ 3 * i) (h : m ∉ Icc (i + 1) (2 * i)) :
    xi p m ^ P ∣ F p P Δ i := by
  rw [mem_Icc] at h
  rcases le_or_gt m i with hm | hm
  · obtain ⟨j, hj, rfl⟩ : ∃ j ≤ i, m = i - j := ⟨i - m, by omega, by omega⟩
    exact (dvd_prod_of_mem (fun j => xi p (i - j) ^ P) (mem_range.2 (by omega))).mul_right _
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + i := ⟨m - i, by omega⟩
    exact ((dvd_prod_of_mem (fun j => xi p (j + i) ^ P) (mem_Icc.2 (by omega))).mul_left _).mul_left _

omit [DecidableEq d] in
theorem exists_leg_congr {ω : d → ExtendedRobbaInterval p} {k₀ : d} (h : thetaI p (ω k₀) ≠ 0) {P Δ : ℕ} (le : Δ ≤ P) :
    ∃ γ : ExtendedRobbaInterval p, ∀ i, ∃ (R : d → Ainf p) (k : d) (v : ℕ) (A : ℕ → Ainf p), IsSmall (R k - (p : Ainf p) ^ v) ∧
      Fintype.card d * v + Δ * i ≤ Fintype.card d * (Δ * i) ∧
      ∀ m ≤ 3 * i, ∀ e, tI p ^ P ∣ leg m (F p P Δ i * R e) - ainfToRobbaInterval p (A m) * (γ * (tI p ^ (P - Δ) * ω e)) := by
  obtain ⟨β, β', hβ⟩ := (isCoprime_period_of_theta_ne_zero h).pow_right (n := Δ)
  obtain ⟨ν, hν⟩ := (associated_period_omega (p := p)).dvd
  refine ⟨(-ν) ^ (P - Δ) * β, fun i => ?_⟩
  obtain ⟨R, k, v, small, hv, hR⟩ := exists_modification ω k₀ Δ (Icc (i + 1) (2 * i))
  have card : (Icc (i + 1) (2 * i)).card = i := by rw [Nat.card_Icc]; omega
  rw [card] at hv
  have : ∀ m, ∃ A : Ainf p, m ≤ 3 * i → ∀ e, tI p ^ P ∣
      leg m (F p P Δ i * R e) - ainfToRobbaInterval p A * (((-ν) ^ (P - Δ) * β) * (tI p ^ (P - Δ) * ω e)) := by
    intro m
    have hx : leg m (xi p m) = tI p * -ν := by rw [leg_xi, hν, mul_neg]
    by_cases hm : m ∈ Icc (i + 1) (2 * i)
    · obtain ⟨G, hG⟩ := dvd_F_of_mem (p := p) P Δ hm
      refine ⟨(φ ^ m) (G * R k₀), fun _ e => ?_⟩
      change _ ∣ _ - leg m (G * R k₀) * _
      obtain ⟨z, hz⟩ := hR m hm e
      rw [hG, map_mul, map_mul, map_mul, map_pow, hx, mul_pow]
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' le
      rw [Nat.add_sub_cancel]
      refine ⟨(-ν) ^ l * leg m G * (β * z + β' * leg m (R e)), ?_⟩
      linear_combination (tI p ^ l * (-ν) ^ l * leg m G * β) * hz -
        (tI p ^ l * (-ν) ^ l * leg m G * leg m (R e)) * hβ
    · refine ⟨0, fun hle e => ?_⟩
      obtain ⟨G, hG⟩ := dvd_F_of_notMem (p := p) P Δ hle hm
      rw [map_zero, zero_mul, sub_zero, hG, map_mul, map_mul, map_pow, hx, mul_pow]
      exact ((dvd_mul_right _ _).mul_right _).mul_right _
  choose A hA using this
  exact ⟨R, k, v, A, small, hv, hA⟩

theorem c_mem (T : Transport ρ) (k : ℕ) (e e' : d) : (fun i m => T.c (3 * i - m) k e e') ∈ Fam p := by
  refine mem_Fam (T.b + T.b * k) (3 * k) (fun i _ m hm => ?_) fun i _ m _ => ?_
  · have := congrFun (congrFun (T.frob_c (3 * i - (m + 1)) k) e) e'
    rwa [show 3 * i - (m + 1) + 1 = 3 * i - m by omega] at this
  · refine (mat_norm_entry_le _ e e').trans ((T.norm_c _ k).trans (pow_le_pow_p ?_))
    have := Nat.mul_le_mul_right k (Nat.sub_le (3 * i) m)
    nlinarith

theorem Q_mem (T : Transport ρ) (e e' : d) : (fun i m => T.Q (3 * i - m) e e') ∈ Fam p := by
  refine mem_Fam T.b 0 (fun i _ m hm => ?_) fun i _ m _ => ?_
  · have := congrFun (congrFun (T.frob_Q (3 * i - (m + 1))) e) e'
    rwa [show 3 * i - (m + 1) + 1 = 3 * i - m by omega] at this
  · simpa using (mat_norm_entry_le _ e e').trans (T.norm_Q _)

theorem tail_le (T : Transport ρ) {m : ℕ} {g : PadicAbsoluteGaloisGroup₃ p} (hg : ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (T.b + m + 1)) (n : ℕ) :
    ‖star ρ g (T.c m 0) - ∑ k ∈ range n, cyclotomicCharSubOne g ^ k • T.c m k‖ ≤
      ‖cyclotomicCharSubOne g‖ ^ n * (p : ℝ) ^ (T.b + (T.b + m) * n) := by
  have h1 := one_le_p (p := p)
  rw [pow_add, pow_mul]
  refine norm_tail_le (W := Matrix d d (ExtendedRobbaInterval p)) (T.hasSum m g hg) (by positivity) (by positivity)
    (fun k => by rw [← pow_mul, ← pow_add]; exact T.norm_c m k) ?_ n
  calc ‖cyclotomicCharSubOne g‖ * (p : ℝ) ^ (T.b + m) ≤ 𝐪 ^ (T.b + m + 1) * (p : ℝ) ^ (T.b + m + 1) :=
        mul_le_mul hg (pow_le_pow_p (Nat.le_succ _)) (by positivity) (by positivity)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]

theorem norm_vecMul_le {v : d → ExtendedRobbaInterval p} {C : ℝ} (pos : 0 ≤ C) (hv : ∀ e, ‖v e‖ ≤ C) (M : Matrix d d (ExtendedRobbaInterval p))
    (e : d) : ‖(v ᵥ* M) e‖ ≤ C * ‖M‖ :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun e' _ =>
    (norm_mul_le _ _).trans (mul_le_mul (hv e') (mat_norm_entry_le M e' e) (norm_nonneg _) pos)

theorem star_smul (g : PadicAbsoluteGaloisGroup₃ p) (s : ExtendedRobbaInterval p) (Y : Matrix d d (ExtendedRobbaInterval p)) : star ρ g (s • Y) = (g • s) • star ρ g Y := by
  rw [star, star, ← Matrix.smul_mul]
  congr 1
  ext e e'
  simp [smul_mul']

theorem error_eq (g : PadicAbsoluteGaloisGroup₃ p) (C : ℕ → Matrix d d (ExtendedRobbaInterval p)) {P : ℕ} {H h W : ℕ → d → ExtendedRobbaInterval p}
    (hh : ∀ k ≤ P, ∀ e, H k e = tI p ^ k * h k e) (hW : ∀ k < P, ∀ e, conv H C k e = tI p ^ k * W k e) (e : d) :
    ∑ a ∈ range (P + 1), ((fun e => shift (tI p) (P + 1) (h · e) a) ᵥ* star ρ g (tI p ^ a • C 0)) e -
      ∑ a ∈ range (P + 1), (g • tI p ^ a) * shift (tI p) P (W · e) a - cyclotomicCharSubOne g ^ P • conv H C P e =
    ∑ k ∈ range (P + 1), cyclotomicCharSubOne g ^ k •
      (H k ᵥ* (star ρ g (C 0) - ∑ j ∈ range (P + 1 - k), cyclotomicCharSubOne g ^ j • C j)) e := by
  set x := algebraMap ℚ_[p] (ExtendedRobbaInterval p) (cyclotomicCharSubOne g) with hx
  have ht : g • tI p - tI p = x * tI p := by
    rw [smul_period, add_smul, one_smul, add_sub_cancel_left, Algebra.smul_def]
  have s1 : ∀ (k : ℕ) (b : ExtendedRobbaInterval p), cyclotomicCharSubOne g ^ k • b = x ^ k * b := fun k b => by
    rw [Algebra.smul_def, map_pow]
  have s2 : ∀ (k : ℕ) (M : Matrix d d (ExtendedRobbaInterval p)), cyclotomicCharSubOne g ^ k • M = x ^ k • M := fun k M => by
    ext e e'
    exact s1 k _
  have e1 : ∑ a ∈ range (P + 1), (fun e => shift (tI p) (P + 1) (h · e) a) ᵥ* star ρ g (tI p ^ a • C 0) =
      ∑ k ∈ range (P + 1), x ^ k • H k ᵥ* star ρ g (C 0) := by
    simp only [star_smul, vecMul_smul, ← smul_vecMul, ← sum_vecMul, smul_pow']
    congr 1
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_shift _ _ le_rfl, ht]
    exact sum_congr rfl fun k hk => by rw [hh k (Nat.lt_succ_iff.1 (mem_range.1 hk))]; ring
  have e2 : ∑ a ∈ range (P + 1), (g • tI p ^ a) * shift (tI p) P (W · e) a =
      ∑ k ∈ range P, x ^ k * conv H C k e := by
    simp only [smul_pow']
    rw [sum_shift _ _ (Nat.le_succ P), ht]
    exact sum_congr rfl fun k hk => by rw [hW k (mem_range.1 hk)]; ring
  have e3 := congrFun (sum_conv x H C (P + 1)) e
  rw [sum_range_succ] at e3
  rw [← Finset.sum_apply, e1, e2]
  simp only [s1, s2, vecMul_sub, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    mul_sub, sum_sub_distrib] at e3 ⊢
  rw [← e3]
  ring

theorem shift_mem {N : ℕ} {h : ℕ → ℕ → ℕ → ExtendedRobbaInterval p} (mem : ∀ k < N, h k ∈ Fam p) (a : ℕ) :
    shift (tF p) N h a ∈ Fam p :=
  (Fam p).sum_mem fun k hk => (Fam p).mul_mem ((Fam p).mul_mem ((Fam p).pow_mem ((Fam p).neg_mem periodFamily_mem) _)
    (natCast_mem _ _)) (mem k (mem_range.1 hk))

theorem shift_apply (N : ℕ) (h : ℕ → ℕ → ℕ → ExtendedRobbaInterval p) (a i : ℕ) :
    shift (tF p) N h a i i = shift (tI p) N (h · i i) a := by
  simp [shift, Finset.sum_apply, tF_self_eq_period_t]

end IdentityAux

open IdentityAux in
theorem exists_identity (cont : Continuous ρ) (h : ¬ IsDeRhamRepresentation ρ) (Δ₀ : ℕ) : ∃ P Δ b : ℕ, Δ₀ ≤ Δ ∧ Δ ≤ P ∧
    ∀ i, 1 ≤ i → ∃ (Y Q : ℕ → Matrix d d (ExtendedRobbaInterval p)) (u w : ℕ → ℕ → d → ExtendedRobbaInterval p) (R : d → Ainf p) (k : d) (v : ℕ),
      IsSmall (R k - (p : Ainf p) ^ v) ∧ Fintype.card d * v + Δ * i ≤ Fintype.card d * (Δ * i) ∧ Q i * Y i = 1 ∧
      (∀ e e', IsChain (3 * i) ((p : ℝ) ^ (b * i)) (Y · e e') ∧ IsChain (3 * i) ((p : ℝ) ^ (b * i)) (Q · e e')) ∧
      (∀ a e, IsChain (3 * i) ((p : ℝ) ^ (b * i)) (u a · e) ∧ IsChain (3 * i) ((p : ℝ) ^ (b * i)) (w a · e)) ∧
      ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (b * i) → ‖star ρ g (Y i) - Y i‖ ≤ ‖cyclotomicCharSubOne g‖ * (p : ℝ) ^ (b * i) ∧ ∀ e,
        ‖∑ a ∈ range (P + 1), (u a i ᵥ* star ρ g (tI p ^ a • Y i)) e - ∑ a ∈ range (P + 1), (g • tI p ^ a) * w a i e -
          cyclotomicCharSubOne g ^ P • ainfToRobbaInterval p ((∏ j ∈ range (i + 1), ((p : Ainf p) - teichmuller p (pF p ^ p ^ j)) ^ P) * XiProduct p P Δ i * R e)‖ ≤
          ‖cyclotomicCharSubOne g‖ ^ (P + 1) * (p : ℝ) ^ (b * i) := by
  obtain ⟨T⟩ := nonempty_transport cont
  obtain ⟨P, Δ, ω, k₀, S, u, hΔ, le, hω, hdvd, hP, hS⟩ := T.exists_series cont h Δ₀
  obtain ⟨γ, hγ⟩ := exists_leg_congr hω le
  choose R k v A small hv hA using hγ
  have hZ : ∀ (l : ℕ) (e : d), ∃ Z ∈ Fam p, (∀ i, ∀ m ≤ 3 * i, tI p ^ P ∣ Z i m - ainfToRobbaInterval p (A i m) * γ * S l e) ∧
      (l = P → ∀ i, Z i i = leg i (F p P Δ i * R i e)) := by
    intro l e
    by_cases hl : l = P
    · refine ⟨_, leg_mem fun i => F p P Δ i * R i e, fun i m hm => ?_, fun _ i => rfl⟩
      rw [hl, hP, mul_assoc]
      exact hA i m hm e
    · obtain ⟨Z, hZ, h'⟩ := exists_congr P (γ * S l e) A
      exact ⟨Z, hZ, fun i m hm => by rw [mul_assoc]; exact h' i m hm, fun h => absurd h hl⟩
  choose Z Zmem Zdvd ZP using hZ
  let C : ℕ → Matrix d d (ℕ → ℕ → ExtendedRobbaInterval p) := fun l e e' i m => T.c (3 * i - m) l e e'
  let Q : Matrix d d (ℕ → ℕ → ExtendedRobbaInterval p) := fun e e' i m => T.Q (3 * i - m) e e'
  have inv : Q * C 0 = 1 := by
    ext e e' i m
    have := congrFun (congrFun (T.inv (3 * i - m)) e) e'
    rw [Matrix.mul_apply]
    by_cases he : e = e' <;> simpa [Matrix.mul_apply, Finset.sum_apply, Matrix.one_apply, he, C, Q] using this
  obtain ⟨H, hH⟩ := exists_conv C inv Z
  have Hmem : ∀ l ≤ P, ∀ e, H l e ∈ Fam p :=
    mem_of_conv (Fam p).toAddSubgroup inv (fun l a ha e e' => (Fam p).mul_mem ha (c_mem T l e e'))
      (fun a ha e e' => (Fam p).mul_mem ha (Q_mem T e e')) fun l _ e => by rw [hH]; exact Zmem l e
  have hH' : ∀ i m l e, conv (fun l e => H l e i m) (T.c (3 * i - m)) l e = Z l e i m := by
    intro i m l e
    rw [← hH]
    simp [conv, vecMul, dotProduct, Finset.sum_apply, C]
  have Hdvd : ∀ i, ∀ m ≤ 3 * i, ∀ l ≤ P, ∀ e, tI p ^ l ∣ H l e i m := by
    intro i m hm
    obtain ⟨E, hE⟩ := T.change (3 * i - m)
    exact pow_dvd_of_conv (T.inv _) hE hS (α := ainfToRobbaInterval p (A i m) * γ) (h := fun l e => H l e i m)
      fun l _ e => by rw [hH']; exact Zdvd l e i m hm
  have h1 : ∀ l ≤ P, ∀ e, ∃ W ∈ Fam p, ∀ i, 1 ≤ i → H l e i i = tI p ^ l * W i i := fun l hl e =>
    exists_div l (Hmem l hl e) fun i _ m hm => Hdvd i m hm l hl e
  have h2 : ∀ l < P, ∀ e, ∃ W ∈ Fam p, ∀ i, 1 ≤ i → Z l e i i = tI p ^ l * W i i := fun l hl e =>
    exists_div l (Zmem l e) fun i _ m hm => by
      have := dvd_add ((pow_dvd_pow _ hl.le).trans (Zdvd l e i m hm)) ((hdvd l hl e).mul_left (ainfToRobbaInterval p (A i m) * γ))
      rwa [sub_add_cancel] at this
  choose! U Umem hU using h1
  choose! W Wmem hW using h2
  obtain ⟨b₁, hb₁⟩ := exists_uniform (ι := d × d) fun x => c_mem T 0 x.1 x.2
  obtain ⟨b₂, hb₂⟩ := exists_uniform (ι := d × d) fun x => Q_mem T x.1 x.2
  obtain ⟨b₃, hb₃⟩ := exists_uniform_nat (z := fun a e => shift (tF p) (P + 1) (U · e) a) P
    (fun a e => shift_mem (fun l hl => Umem l (Nat.lt_succ_iff.1 hl) e) a) fun a ha e => shift_eq_zero _ _ ha
  obtain ⟨b₄, hb₄⟩ := exists_uniform_nat (z := fun a e => shift (tF p) P (W · e) a) P
    (fun a e => shift_mem (fun l hl => Wmem l hl e) a) fun a ha e => shift_eq_zero _ _ ha.le
  obtain ⟨b₅, hb₅⟩ := exists_uniform_le P Hmem
  obtain ⟨b, l₁, l₂, l₃, l₄, l₅⟩ : ∃ b, b₁ ≤ b ∧ b₂ ≤ b ∧ b₃ ≤ b ∧ b₄ ≤ b ∧
      b₅ + (T.b + (T.b + 3) * (P + 1)) ≤ b :=
    ⟨b₁ + b₂ + b₃ + b₄ + (b₅ + (T.b + (T.b + 3) * (P + 1))), by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨P, Δ, b, hΔ, le, fun i hi => ⟨fun m => T.c (3 * i - m) 0, fun m => T.Q (3 * i - m),
    fun a m e => shift (tF p) (P + 1) (U · e) a i m, fun a m e => shift (tF p) P (W · e) a i m,
    fun e => ((WittVector.frobenius : Ainf p →+* Ainf p) ^ i) (R i e), k i, v i, ?_, hv i, T.inv _,
    fun e e' => ⟨chain_mono (hb₁ i hi (e, e')) l₁, chain_mono (hb₂ i hi (e, e')) l₂⟩,
    fun a e => ⟨chain_mono (hb₃ i hi a e) l₃, chain_mono (hb₄ i hi a e) l₄⟩, fun g hg => ?_⟩⟩
  · have := isSmall_frob_pow (small i) i
    rwa [map_sub, map_pow, map_natCast] at this
  have one := one_le_p (p := p)
  have key : ∀ n ≤ P + 1, b₅ * i + (T.b + (T.b + (3 * i - i) + 1) * n) ≤ b * i := by
    intro n hn
    have a1 : T.b ≤ T.b * i := Nat.le_mul_of_pos_right _ hi
    have a2 : T.b + (3 * i - i) + 1 ≤ (T.b + 3) * i := by rw [add_mul]; omega
    have a3 := Nat.mul_le_mul a2 hn
    have a4 := Nat.mul_le_mul_right i l₅
    nlinarith
  have hg' : ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (T.b + (3 * i - i) + 1) :=
    hg.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ one)
      (by have := key 1 (by omega); omega))
  refine ⟨?_, fun e => ?_⟩
  · have := tail_le T hg' 1
    rw [sum_range_one, pow_zero, one_smul, pow_one] at this
    refine this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_p ?_) (norm_nonneg _))
    have := key 1 (by omega)
    omega
  have err := error_eq (ρ := ρ) g (T.c (3 * i - i)) (P := P) (H := fun l e => H l e i i)
    (h := fun l e => U l e i i) (W := fun l e => W l e i i) (fun l hl e => hU l hl e i hi)
    (fun l hl e => by rw [hH']; exact hW l hl e i hi) e
  rw [hH', ZP P e rfl i] at err
  rw [← frob_pow_F, ← map_mul]
  simp only [shift_apply]
  refine (congrArg norm err).trans_le ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l hl => ?_
  have hl' := Nat.lt_succ_iff.1 (mem_range.1 hl)
  rw [norm_smul, norm_pow]
  calc _ ≤ ‖cyclotomicCharSubOne g‖ ^ l * ((p : ℝ) ^ (b₅ * i) *
        (‖cyclotomicCharSubOne g‖ ^ (P + 1 - l) * (p : ℝ) ^ (T.b + (T.b + (3 * i - i)) * (P + 1 - l)))) :=
        mul_le_mul_of_nonneg_left ((norm_vecMul_le (by positivity)
          (fun e => (hb₅ i hi l hl' e).le i (by omega)) _ e).trans
          (mul_le_mul_of_nonneg_left (tail_le T hg' _) (by positivity))) (by positivity)
    _ = ‖cyclotomicCharSubOne g‖ ^ (l + (P + 1 - l)) * (p : ℝ) ^ (b₅ * i + (T.b + (T.b + (3 * i - i)) * (P + 1 - l))) := by
        rw [pow_add ‖cyclotomicCharSubOne g‖, pow_add (p : ℝ) (b₅ * i)]; ring
    _ ≤ _ := by
        rw [Nat.add_sub_cancel' (hl'.trans (Nat.le_succ P))]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_p ?_) (by positivity)
        have := key (P + 1 - l) (Nat.sub_le _ _)
        rw [add_mul _ 1] at this
        omega

end DeRhamLocal
