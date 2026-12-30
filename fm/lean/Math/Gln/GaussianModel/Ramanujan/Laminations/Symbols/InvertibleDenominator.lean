import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Matrices

noncomputable section

namespace RamanujanBound.Symbols

open TensorProduct Variety Covering

variable {k Λ Γ : Type} [Field k] {X : Variety k} [Group Γ] {C : X.Covering Γ} [Ring Λ] [Algebra k Λ] {p : ℕ} {g : X.G}
  {τ φ ψ : C.Germs (X.A ⊗[k] Λ)}

theorem formal_congr {M : X.Mod} {φ g h} (m : φ ∈ C.formal M g) (e : g = h) : φ ∈ C.formal M h := e ▸ m

theorem one_mem_formal : (1 : C.Germs (X.A ⊗[k] Λ)) ∈ C.formal (X.const Λ) 0 := map_one (constant C (Λ := Λ)) ▸ constant_mem 1

theorem smul_smul_sub_mem {M : Type} [AddCommGroup M] [Module X.A M] {S : Submodule X.A M} {x : X.A} {m n : M} (h : m - x • n ∈ S) (a b : X.A) :
    a • b • m - a • x • b • n ∈ S := by convert S.smul_mem (a * b) h using 1; module

theorem near_of_left {q : Spot C} {j} {x : X.A} (h : ψ * φ - x • 1 ∈ q.near j) (w : C.Germs (X.A ⊗[k] Λ)) (a b y : X.A) :
    x • a • w - b • y • a • ψ - a • ψ * (φ * w - b • y • 1) ∈ q.near j := by
  have (R : Type) [Ring R] [Algebra X.A R] (φ σ w : R) (S : Submodule X.A R) (h : (σ * φ - x • 1) * w ∈ S) :
      x • a • w - b • y • a • σ - a • σ * (φ * w - b • y • 1) ∈ S := by
    convert S.smul_mem (-a) h using 1
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_one, one_mul]; module
  exact this (C.Germs (X.A ⊗[k] Λ)) φ ψ w (q.near j) (near_mul h w)

def UnitValues (g : X.G) (τ : C.Germs (X.A ⊗[k] Λ)) : Prop :=
  ∀ q : Spot C, ∃ x ∈ X.deg g, x ∉ q.pt.ideal ∧ ∃ u, IsUnit u ∧ τ - C.toGerms (x ⊗ₜ u) ∈ q.near 1

theorem exists_jet_inverse {q : Spot C} {x u} (hτ : τ ∈ C.formal (X.const Λ) g) (hx : x ∈ X.deg g) (hu : IsUnit u)
    (h : τ - C.toGerms (x ⊗ₜ u) ∈ q.near 1) (N : ℕ) :
    ∃ σ ∈ C.formal (X.const Λ) (N • g - g), τ * σ - x ^ N • 1 ∈ q.near N ∧ σ * τ - x ^ N • 1 ∈ q.near N := by
  obtain ⟨v, a, b⟩ := isUnit_iff_exists.1 hu
  have right := near_mul h (constant C v)
  have left := mul_near (constant C v) h
  rw [toGerms_tmul] at left right
  rw [sub_mul, smul_mul_assoc, ← map_mul, a, map_one] at right
  rw [mul_sub, mul_smul_comm, ← map_mul, b, map_one] at left
  induction N with
  | zero => exact ⟨0, zero_mem _, mem_near_zero _, mem_near_zero _⟩
  | succ N ih =>
    obtain ⟨σ, m, r, l⟩ := ih
    have (R : Type) [Ring R] [Algebra X.A R] (τ σ v : R) :
        τ * (x • σ - v * (τ * σ - x ^ N • 1)) - x ^ (N + 1) • 1 = -((τ * v - x • 1) * (τ * σ - x ^ N • 1)) ∧
          (x • σ - v * (τ * σ - x ^ N • 1)) * τ - x ^ (N + 1) • 1 = -((v * τ - x • 1) * (σ * τ - x ^ N • 1)) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_one, one_mul]; constructor <;> module
    refine ⟨x • σ - constant C v * (τ * σ - x ^ N • 1), sub_mem (smul_mem_formal hx m (by module)) (mul_mem_formal (h := N • g) (constant_mem v)
      (sub_mem (mul_mem_formal hτ m) (smul_mem_formal (X.pow_mem hx N) one_mem_formal)) (by module)), ?_, ?_⟩
    · rw [(this _ τ σ _).1, add_comm]; exact neg_mem (mul_mem_near right r)
    · rw [(this _ τ σ _).2, add_comm]; exact neg_mem (mul_mem_near left l)

variable [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k] [X.Projective] (B : X.PBasis p X.dim) (r : Twist k Λ p) (a : X.Form)

def dilate (φ : C.Germs (X.A ⊗[k] Λ)) : C.Germs (X.A ⊗[k] Lim Λ (Idx p X.dim)) :=
  columns B r fun e β => B.s.monomial B.u β • a.val ^ (p ^ e - 1) • φ

def pole : X.Form := a * B.s ^ (B.b + X.dim)

variable {a} (hφ : φ ∈ C.formal (X.const Λ) a.deg)

include hφ

omit [CharP k p] [IsAlgClosed k] [X.Projective] in
theorem hasDegree_dilate : HasDegree (p := p) (fun e β => B.s.monomial B.u β • a.val ^ (p ^ e - 1) • φ) (X.dim • B.s.deg + a.deg) :=
  fun e β => smul_mem_formal (B.monomial_mem β) (smul_mem_formal (X.pow_mem a.mem _) hφ (pred_smul_add p e _)) (smul_add ..).symm

variable [C.Small]

theorem dilate_mem : dilate B r a φ ∈ C.formal (X.const _) (pole B a).deg :=
  formal_congr (columns_mem B r (hasDegree_dilate B hφ)) (by simp only [pole, Form.deg_mul, Form.deg_pow]; module)

theorem dilate_sub (hψ : ψ ∈ C.formal (X.const Λ) a.deg) : dilate B r a (φ - ψ) = dilate B r a φ - dilate B r a ψ := by
  simp only [dilate, smul_sub, columns_sub B r (hasDegree_dilate B hφ) (hasDegree_dilate B hψ)]

theorem shift_dilate (γ : Γ) : C.shift γ (dilate B r a φ) = dilate B r a (C.shift γ φ) := (shift_columns B r (hasDegree_dilate B hφ) γ).symm

theorem dilate_change {l : Λ →ₗ[k] Λ} {l' : Lim Λ (Idx p X.dim) →ₗ[k] _} (H : ∀ e x, r.root e (l x) = l (r.root e x))
    (H' : ∀ x : Mats Λ (Idx p X.dim), l' (Lim.mk _ x) = Lim.mk _ fun e => (x e).map l) :
    dilate B r a (change C l φ) = change C l' (dilate B r a φ) := by
  simp only [dilate, ← change_columns B r (hasDegree_dilate B hφ) H H', map_smul]

theorem dilate_constant_mul {m : Λ} (H : ∀ e, r.root e m = m) : dilate B r a (constant C m * φ) = constant C (Lim.const _ m) * dilate B r a φ := by
  rw [constant_mul, constant_mul]
  exact dilate_change B r hφ (by simp [H]) fun x => (map_mul (Lim.mk _) _ x).symm.trans (congrArg _ (by ext; simp))

theorem dilate_mul_constant {m : Λ} (H : ∀ e, r.root e m = m) : dilate B r a (φ * constant C m) = dilate B r a φ * constant C (Lim.const _ m) := by
  rw [mul_constant, mul_constant]
  exact dilate_change B r hφ (by simp [H]) fun x => (map_mul (Lim.mk _) x _).symm.trans (congrArg _ (by ext; simp))

set_option maxHeartbeats 800000 in
theorem exists_inverse [X.Integral] (smooth : X.SmoothAlong C.I) (unit : UnitValues a.deg φ) : ∃ N ∈ C.formal (X.const _) (pole B a).deg,
    dilate B r a φ * N = (pole B a).val ^ 2 • 1 ∧ N * dilate B r a φ = (pole B a).val ^ 2 • 1 := by
  classical
  choose x hx nx u hu val using unit
  choose σ hσ right left using fun q => exists_jet_inverse hφ (hx q) (hu q) (val q)
  let ω (q : Spot C) (j : ℕ) := width p q.pt.ideal * j
  have nx q n : x q ^ n ∉ q.pt.ideal := mt (q.pt.isPrime.mem_of_pow_mem n) (nx q)
  have h₀ : HasDegree (p := p) (fun _ β => B.s.monomial B.u β • (1 : C.Germs (X.A ⊗[k] Λ))) (X.dim • B.s.deg) :=
    fun _ β => smul_mem_formal (B.monomial_mem β) one_mem_formal (add_zero _)
  have h₁ q j e : a.val • σ q (p ^ e * ω q j) ∈ C.formal (X.const Λ) (p ^ e • ω q j • a.deg) := smul_mem_formal a.mem (hσ _ _) (by module)
  have h₂ q j : HasDegree (p := p) (fun e β => B.s.monomial B.u β • a.val • σ q (p ^ e * ω q j)) _ :=
    fun e β => smul_mem_formal (B.monomial_mem β) (h₁ q j e) (smul_add ..).symm
  have pow {v : ∀ e, Idx p X.dim e → C.Germs (X.A ⊗[k] Λ)} {g h z} (hz : z ∈ X.deg h) (hv : HasDegree v g) :
    HasDegree (fun e β => z ^ p ^ e • v e β) (h + g) := fun e β => smul_mem_formal (X.pow_mem hz _) (hv e β) (smul_add ..).symm
  obtain ⟨N, hN, jets⟩ := exists_of_jets (g := (pole B a).deg) (fun q j => ⟨_, _, X.pow_mem (hx q) (ω q j)⟩) (fun q _ => nx q _)
    (fun q j => a.val • columns B r fun e β => B.s.monomial B.u β • a.val • σ q (p ^ e * ω q j)) fun S => by
    let n := (S.sup fun z => ω z.1 z.2) + 1
    have pos e : 0 < p ^ e := pow_pos hp.out.pos e
    choose w hw s using fun e => exists_solution smooth (S.image Prod.fst) (N := p ^ e * n) (Nat.mul_pos (pos e) (Nat.succ_pos _)) (pos e) a.mem hφ
      (fun q => ⟨⟨_, _, X.pow_mem (hx q) _⟩, nx q _, _, left q _⟩) (h₀ e)
    have h₃ : HasDegree (fun e β => a.val • w e β) (a.deg + X.dim • B.s.deg) := fun e β => smul_mem_formal a.mem (hw e β) (by module)
    refine ⟨_, formal_congr (columns_mem B r h₃) (by simp only [pole, Form.deg_mul, Form.deg_pow]; module), fun q j m => ?_⟩
    have h₄ := pow (X.pow_mem (hx q) (ω q j)) h₃
    have h₅ := pow a.mem (h₂ q j)
    rw [← columns_smul B r h₃, ← columns_smul B r (h₂ q j), ← columns_sub B r h₄ h₅]
    rw [← add_assoc, add_comm] at h₅
    refine columns_near B r (fun e β => sub_mem (h₄ e β) (h₅ e β)) (n := ω q j) (c := (S.image Prod.fst).card * n ^ X.dim) le_rfl fun e => ?_
    refine Slight.mul (v := fun β => φ * w e β - a.val ^ p ^ e • B.s.monomial B.u β • 1) (fun κ _ r f b c => ?_) (a.val • σ q (p ^ e * ω q j)) fun β => ?_
    · exact RankLE.mono (s e q (Finset.mem_image_of_mem Prod.fst m) κ r f b fun α _ h => c α _ <| near_mono h <|
        Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Finset.le_sup (f := fun z => ω z.1 z.2) m))) (le_of_eq (by push_cast; ring))
    · rw [← pow_mul']
      exact near_of_left (left q _) _ _ _ _
  have key q j {ψ : ℕ → C.Germs (X.A ⊗[k] Λ)} (m : ∀ n : ℕ, ψ n ∈ C.formal (X.const Λ) (n • a.deg)) (h : ∀ n, ψ n - x q ^ n • 1 ∈ q.near n) :
      columns B r (fun e β => a.val ^ p ^ e • B.s.monomial B.u β • ψ (p ^ e * ω q j)) - a.val • x q ^ ω q j • B.s.val ^ (B.b + X.dim) • 1 ∈ q.near j := by
    have h₃ := pow (X.pow_mem (hx q) (ω q j)) h₀
    have h₄ := pow (v := fun e β => B.s.monomial B.u β • ψ (p ^ e * ω q j)) (g := ω q j • a.deg + X.dim • B.s.deg) a.mem
      fun e β => smul_mem_formal (B.monomial_mem β) (m _) (by module)
    rw [← columns_one B r, ← columns_smul B r h₀, ← columns_smul B r h₃, ← columns_sub B r h₄ (pow a.mem h₃)]
    refine columns_near B r (fun e β => sub_mem (h₄ e β) (pow a.mem h₃ e β)) (n := ω q j) (c := 0) le_rfl fun e => ?_
    rw [zero_div, zero_mul]
    refine .of_near fun β => ?_
    beta_reduce
    rw [← pow_mul']
    exact smul_smul_sub_mem (h _) _ _
  have last (R : Type) [AddCommGroup R] [Module X.A R] (S : Submodule X.A R) {P T o : R} {x : X.A}
      (h : x • P - a.val • B.s.val ^ (B.b + X.dim) • T ∈ S) (h' : T - a.val • x • B.s.val ^ (B.b + X.dim) • o ∈ S) : x • (P - (pole B a).val ^ 2 • o) ∈ S := by
    convert add_mem h (S.smul_mem (pole B a).val h') using 1
    simp only [pole, Form.val_mul, Form.val_pow]; module
  have swap (R : Type) [Ring R] [Algebra X.A R] (φ σ : R) (y : X.A) e :
      a.val ^ (p ^ e - 1) • φ * y • a.val • σ = a.val ^ p ^ e • y • (φ * σ) ∧ a.val • σ * y • a.val ^ (p ^ e - 1) • φ = a.val ^ p ^ e • y • (σ * φ) := by
    simp only [mul_smul_comm, smul_mul_assoc, ← pow_pred_mul p e a.val]; constructor <;> module
  have hc := smul_mem_formal (X.pow_mem (pole B a).mem 2) (one_mem_formal (C := C) (Λ := Lim Λ (Idx p X.dim))) ((add_zero _).trans (two_nsmul _))
  refine ⟨N, hN, eq_of_near (mul_mem_formal (dilate_mem B r hφ) hN) hc fun q j => ?_, eq_of_near (mul_mem_formal hN (dilate_mem B r hφ)) hc fun q j => ?_⟩
  · refine near_cancel (X.pow_mem (hx q) _) (nx q (ω q j)) (last _ _ ?_ (key q j (fun n => mul_mem_formal hφ (hσ q n)) (right q)))
    have := mul_near (dilate B r a φ) (jets q j)
    rw [mul_sub, mul_smul_comm, mul_smul_comm, dilate,
      columns_mul B r (h₂ q j) fun e => smul_mem_formal (X.pow_mem a.mem _) hφ (pred_smul_add p e _)] at this
    simpa only [(swap _ φ _ _ _).1, dilate] using this
  · refine near_cancel (X.pow_mem (hx q) _) (nx q (ω q j)) (last _ _ ?_ (key q j (fun n => mul_mem_formal (hσ q n) hφ) (left q)))
    have := near_mul (jets q j) (dilate B r a φ)
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, dilate, columns_mul B r (hasDegree_dilate B hφ) (h₁ q j)] at this
    simpa only [(swap _ φ _ _ _).2, dilate] using this

attribute [irreducible] dilate

end RamanujanBound.Symbols
