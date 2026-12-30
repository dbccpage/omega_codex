import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.WeilPairingSystem
open Matrix

section roots
variable {k : Type} [Field k] {ℓ : ℕ} [hp : Fact ℓ.Prime]

theorem exists_root_succ [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) (m : ℕ) (z : k) (hz : IsPrimitiveRoot z (ℓ ^ m)) :
    ∃ w : k, IsPrimitiveRoot w (ℓ ^ (m + 1)) ∧ w ^ ℓ = z := by
  have : NeZero ((ℓ ^ (m + 1) : ℕ) : k) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ⟩
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (ℓ ^ (m + 1))
  have h1 : IsPrimitiveRoot (η ^ ℓ) (ℓ ^ m) := hη.pow (pow_pos hp.out.pos _) (pow_succ' ℓ m)
  rcases m with _ | m
  · refine ⟨η, hη, ?_⟩
    rw [pow_zero, IsPrimitiveRoot.one_right_iff] at h1 hz
    rw [h1, hz]
  · obtain ⟨i, -, hi, rfl⟩ := h1.isPrimitiveRoot_iff.1 hz
    refine ⟨η ^ i, hη.pow_of_coprime i ?_, by rw [← pow_mul, ← pow_mul, mul_comm]⟩
    exact Nat.Coprime.pow_right _ ((Nat.coprime_pow_right_iff (Nat.succ_pos m) _ _).1 hi)

theorem exists_roots [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) : ∃ ζ : ℕ → k, ∀ m, IsPrimitiveRoot (ζ m) (ℓ ^ m) ∧ ζ (m + 1) ^ ℓ = ζ m := by
  choose f hf₁ hf₂ using exists_root_succ (k := k) hℓ
  let g : ∀ m : ℕ, {z : k // IsPrimitiveRoot z (ℓ ^ m)} := fun m =>
    Nat.rec (motive := fun m => {z : k // IsPrimitiveRoot z (ℓ ^ m)}) ⟨1, by rw [pow_zero]; exact IsPrimitiveRoot.one⟩
      (fun m z => ⟨f m z.1 z.2, hf₁ m z.1 z.2⟩) m
  exact ⟨fun m => (g m).1, fun m => ⟨(g m).2, hf₂ m (g m).1 (g m).2⟩⟩

def padicPow (m : ℕ) (z : k) (x : ℤ_[ℓ]) : k := z ^ (PadicInt.toZModPow m x).val

theorem pow_eq_pow_iff {N : ℕ} {z : k} (hz : IsPrimitiveRoot z N) (hN : N ≠ 0) (a b : ℕ) : z ^ a = z ^ b ↔ (a : ZMod N) = b := by
  rw [ZMod.natCast_eq_natCast_iff, (hz.isOfFinOrder hN).pow_eq_pow_iff_modEq, ← hz.eq_orderOf]

variable {m : ℕ} {z : k}

theorem padicPow_eq_pow (hz : IsPrimitiveRoot z (ℓ ^ m)) (x : ℤ_[ℓ]) (c : ℕ) : padicPow m z x = z ^ c ↔ PadicInt.toZModPow m x = c := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [padicPow, pow_eq_pow_iff hz (NeZero.ne _), ZMod.natCast_zmod_val]

theorem padicPow_inj (hz : IsPrimitiveRoot z (ℓ ^ m)) (x y : ℤ_[ℓ]) : padicPow m z x = padicPow m z y ↔ PadicInt.toZModPow m x = PadicInt.toZModPow m y := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [padicPow.eq_def m z y, padicPow_eq_pow hz, ZMod.natCast_zmod_val]

theorem padicPow_add (hz : IsPrimitiveRoot z (ℓ ^ m)) (x y : ℤ_[ℓ]) : padicPow m z (x + y) = padicPow m z x * padicPow m z y := by
  have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rw [padicPow.eq_def m z x, padicPow.eq_def m z y, ← pow_add, padicPow_eq_pow hz, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, map_add]

end roots

section padic
variable {ℓ : ℕ} [hp : Fact ℓ.Prime]

theorem exists_limit (c : ℕ → ℕ) (h : ∀ m, (c m : ZMod (ℓ ^ m)) = c (m + 1)) : ∃ x : ℤ_[ℓ], ∀ m, PadicInt.toZModPow m x = c m := by
  have hd : ∀ m, (ℓ : ℤ) ^ m ∣ ((c (m + 1) : ℕ) : ℤ) - (c m : ℕ) := fun m => by
    have := ((ZMod.natCast_eq_natCast_iff _ _ _).1 (h m)).dvd
    rwa [Nat.cast_pow] at this
  refine ⟨_, fun m => (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun m => (c m : ℤ)) ℓ hd m).trans ?_⟩
  exact Int.cast_natCast _

theorem toZModPow_eq_iff (m : ℕ) (x y : ℤ_[ℓ]) : PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔ (ℓ : ℤ_[ℓ]) ^ m ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem toZModPow_eq_iff_norm (m : ℕ) (x : ℤ_[ℓ]) (c : ℕ) : PadicInt.toZModPow m x = c ↔ ‖(x : ℚ_[ℓ]) - c‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖ := by
  rw [← map_natCast (PadicInt.toZModPow (p := ℓ) m) c, toZModPow_eq_iff, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, norm_pow, Padic.norm_p,
    PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem map_smul_of_additive {N : Type} [AddCommGroup N] [Module ℤ_[ℓ] N] (f : N →+ ℤ_[ℓ]) (t : ℤ_[ℓ]) (a : N) : f (t • a) = t • f a := by
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m t)
  have ht : t = (t.appr m : ℤ_[ℓ]) + ((ℓ ^ m : ℕ) : ℤ_[ℓ]) * s := by rw [Nat.cast_pow, ← hs]; ring
  rw [toZModPow_eq_iff]
  refine ⟨f (s • a) - s * f a, ?_⟩
  generalize t.appr m = c at ht
  rw [ht, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_pow]
  ring

theorem eq_matrix {n : ℕ} (B : (Fin n → ℤ_[ℓ]) → (Fin n → ℤ_[ℓ]) → ℤ_[ℓ]) (h₁ : ∀ a a' b, B (a + a') b = B a b + B a' b) (h₂ : ∀ a b b', B a (b + b') = B a b + B a b') (a b) :
    B a b = a ⬝ᵥ (Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)) *ᵥ b := by
  let F : LinearMap.BilinForm ℤ_[ℓ] (Fin n → ℤ_[ℓ]) := LinearMap.mk₂ ℤ_[ℓ] B h₁
    (fun t a b => map_smul_of_additive (AddMonoidHom.mk' (fun a => B a b) fun a a' => h₁ a a' b) t a) h₂
    (fun t a b => map_smul_of_additive (AddMonoidHom.mk' (B a) (h₂ a)) t b)
  have h := Matrix.toBilin'_apply' (LinearMap.BilinForm.toMatrix' F) a b
  rw [Matrix.toBilin'_toMatrix'] at h
  refine h.trans ?_
  congr 2

end padic

structure IsPairing {k M : Type} [Field k] [AddCommGroup M] (R : ℕ → M → M → k → Prop) : Prop where
  existsUnique (N : ℕ) (P Q : M) : (N : k) ≠ 0 → N • P = 0 → N • Q = 0 → ∃! c, R N P Q c
  add_left (N : ℕ) (P P' Q : M) (c c' : k) : (N : k) ≠ 0 → N • P = 0 → N • P' = 0 → N • Q = 0 → R N P Q c → R N P' Q c' → R N (P + P') Q (c * c')
  add_right (N : ℕ) (P Q Q' : M) (c c' : k) : (N : k) ≠ 0 → N • P = 0 → N • Q = 0 → N • Q' = 0 → R N P Q c → R N P Q' c' → R N P (Q + Q') (c * c')
  level (N N' : ℕ) (P Q : M) (c : k) : ((N * N' : ℕ) : k) ≠ 0 → (N * N') • P = 0 → N • Q = 0 → R N (N' • P) Q c → R (N * N') P Q c
  swap (N : ℕ) (P Q : M) (c c' : k) : (N : k) ≠ 0 → N • P = 0 → N • Q = 0 → R N P Q c → R N Q P c' → c * c' = 1
  pow (N : ℕ) (P Q : M) (c : k) : (N : k) ≠ 0 → N • P = 0 → N • Q = 0 → R N P Q c → c ^ N = 1

section pairing
variable {k M : Type} [Field k] [AddCommGroup M] {R : ℕ → M → M → k → Prop} {ℓ : ℕ} [hp : Fact ℓ.Prime]

theorem IsPairing.nsmul_right (h : IsPairing R) {N : ℕ} {P Q : M} {c : k} (hN : (N : k) ≠ 0) (hP : N • P = 0) (hQ : N • Q = 0) (hc : R N P Q c) (j : ℕ) :
    R N P ((j + 1) • Q) (c ^ (j + 1)) := by
  induction j with
  | zero => rwa [zero_add, one_smul, pow_one]
  | succ j ih =>
    rw [succ_nsmul, pow_succ]
    exact h.add_right N P _ Q _ c hN hP (by rw [smul_comm, hQ, smul_zero]) hQ ih hc

theorem IsPairing.exists_exponent (h : IsPairing R) (hℓ : (ℓ : k) ≠ 0) {ζ : ℕ → k} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (ℓ ^ m) ∧ ζ (m + 1) ^ ℓ = ζ m) {P Q : ℕ → M}
    (hP : ∀ m, ℓ ^ m • P m = 0) (hQ : ∀ m, ℓ ^ m • Q m = 0) (hP' : ∀ m, ℓ • P (m + 1) = P m) (hQ' : ∀ m, ℓ • Q (m + 1) = Q m) :
    ∃! x : ℤ_[ℓ], ∀ m, R (ℓ ^ m) (P m) (Q m) (padicPow m (ζ m) x) := by
  have hN : ∀ m, ((ℓ ^ m : ℕ) : k) ≠ 0 := fun m => by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  have h1 : ∀ m, ∃ c : ℕ, R (ℓ ^ m) (P m) (Q m) (ζ m ^ c) := fun m => by
    have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨v, hv, -⟩ := h.existsUnique _ _ _ (hN m) (hP m) (hQ m)
    obtain ⟨c, -, rfl⟩ := (hζ m).1.eq_pow_of_pow_eq_one (h.pow _ _ _ _ (hN m) (hP m) (hQ m) hv)
    exact ⟨c, hv⟩
  choose c hc using h1
  have h2 : ∀ m, (c m : ZMod (ℓ ^ m)) = c (m + 1) := fun m => by
    have e₁ := h.nsmul_right (hN _) (hP _) (hQ _) (hc (m + 1)) (ℓ - 1)
    rw [Nat.sub_add_cancel hp.out.one_le, hQ', ← pow_mul, mul_comm, pow_mul, (hζ m).2] at e₁
    have e₂ : R (ℓ ^ (m + 1)) (P (m + 1)) (Q m) (ζ m ^ c m) := by
      rw [pow_succ]
      refine h.level _ _ _ _ _ (by rw [← pow_succ]; exact hN _) (by rw [← pow_succ]; exact hP _) (hQ m) ?_
      rw [hP']
      exact hc m
    rw [← pow_eq_pow_iff (hζ m).1 (pow_ne_zero _ hp.out.ne_zero)]
    exact (h.existsUnique _ _ _ (hN _) (hP _) (by rw [pow_succ', mul_smul, hQ, smul_zero])).unique e₂ e₁
  obtain ⟨x, hx⟩ := exists_limit c h2
  have h3 : ∀ m, R (ℓ ^ m) (P m) (Q m) (padicPow m (ζ m) x) := fun m => by
    rw [(padicPow_eq_pow (hζ m).1 x _).2 (hx m)]
    exact hc m
  refine ⟨x, h3, fun y hy => PadicInt.ext_of_toZModPow.1 fun m => ?_⟩
  exact (padicPow_inj (hζ m).1 _ _).1 ((h.existsUnique _ _ _ (hN m) (hP m) (hQ m)).unique (hy m) (h3 m))

def IsMatrix {n : ℕ} (R : ℕ → M → M → k → Prop) (p : (Fin n → ℚ_[ℓ]) → M) (ζ : ℕ → k) (Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ]) : Prop :=
  (∀ i j, ‖Ψ i j‖ ≤ 1) ∧ ∀ (m c : ℕ) (a b : Fin n → ℚ_[ℓ]), (∀ i, ‖a i‖ ≤ 1) → (∀ i, ‖b i‖ ≤ 1) → ‖a ⬝ᵥ Ψ *ᵥ b - c‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖ →
    R (ℓ ^ m) (p (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • a)) (p (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • b)) (ζ m ^ c)

theorem IsPairing.matrix (h : IsPairing R) (hℓ : (ℓ : k) ≠ 0) {ζ : ℕ → k} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (ℓ ^ m) ∧ ζ (m + 1) ^ ℓ = ζ m) {n : ℕ}
    (p : (Fin n → ℚ_[ℓ]) →+ M) (hp₀ : ∀ x, (∀ i, ‖x i‖ ≤ 1) → p x = 0) :
    (∃! Ψ, IsMatrix R p ζ Ψ) ∧ ∀ Ψ, IsMatrix R p ζ Ψ → Ψᵀ = -Ψ := by
  have hN : ∀ m, ((ℓ ^ m : ℕ) : k) ≠ 0 := fun m => by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  have hq : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  let u : (Fin n → ℤ_[ℓ]) → ℕ → M := fun a m => p (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • fun i => (a i : ℚ_[ℓ]))
  have hu₀ : ∀ a m, ℓ ^ m • u a m = 0 := fun a m => by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Nat.cast_pow, smul_inv_smul₀ (pow_ne_zero _ hq)]
    exact hp₀ _ fun i => (a i).2
  have hu₁ : ∀ a m, ℓ • u a (m + 1) = u a m := fun a m => by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul, pow_succ', mul_inv, mul_inv_cancel_left₀ hq]
  have hu₂ : ∀ a a' m, u (a + a') m = u a m + u a' m := fun a a' m => by
    rw [← map_add, ← smul_add]
    rfl
  have hB := fun a b => h.exists_exponent hℓ hζ (hu₀ a) (hu₀ b) (hu₁ a) (hu₁ b)
  choose B hB₁ hB₂ using hB
  have hl : ∀ a a' b, B (a + a') b = B a b + B a' b := fun a a' b => (hB₂ _ _ _ fun m => by
    rw [hu₂, padicPow_add (hζ m).1]
    exact h.add_left _ _ _ _ _ _ (hN m) (hu₀ _ _) (hu₀ _ _) (hu₀ _ _) (hB₁ a b m) (hB₁ a' b m)).symm
  have hr : ∀ a b b', B a (b + b') = B a b + B a b' := fun a b b' => (hB₂ _ _ _ fun m => by
    rw [hu₂, padicPow_add (hζ m).1]
    exact h.add_right _ _ _ _ _ _ (hN m) (hu₀ _ _) (hu₀ _ _) (hu₀ _ _) (hB₁ a b m) (hB₁ a b' m)).symm
  have hs : ∀ a b, B a b + B b a = 0 := fun a b => PadicInt.ext_of_toZModPow.1 fun m => by
    rw [map_zero, ← Nat.cast_zero, ← padicPow_eq_pow (hζ m).1, padicPow_add (hζ m).1, pow_zero]
    exact h.swap _ _ _ _ _ (hN m) (hu₀ _ _) (hu₀ _ _) (hB₁ a b m) (hB₁ b a m)
  let Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ] := Matrix.of fun i j => (B (Pi.single i 1) (Pi.single j 1) : ℚ_[ℓ])
  have hΨ : IsMatrix R p ζ Ψ := by
    refine ⟨fun i j => (B _ _).2, fun m c a b ha hb hc => ?_⟩
    obtain ⟨a₀, rfl⟩ : ∃ a₀ : Fin n → ℤ_[ℓ], (fun i => (a₀ i : ℚ_[ℓ])) = a := ⟨fun i => ⟨a i, ha i⟩, rfl⟩
    obtain ⟨b₀, rfl⟩ : ∃ b₀ : Fin n → ℤ_[ℓ], (fun i => (b₀ i : ℚ_[ℓ])) = b := ⟨fun i => ⟨b i, hb i⟩, rfl⟩
    have e : (fun i => (a₀ i : ℚ_[ℓ])) ⬝ᵥ Ψ *ᵥ (fun i => (b₀ i : ℚ_[ℓ])) = (B a₀ b₀ : ℚ_[ℓ]) := by
      rw [eq_matrix B hl hr a₀ b₀]
      simp only [dotProduct, mulVec, Ψ, Matrix.of_apply, PadicInt.coe_sum, PadicInt.coe_mul]
    rw [e, ← toZModPow_eq_iff_norm, ← padicPow_eq_pow (hζ m).1] at hc
    rw [← hc]
    exact hB₁ a₀ b₀ m
  have hU : ∀ Ψ', IsMatrix R p ζ Ψ' → Ψ' = Ψ := fun Ψ' h' => by
    ext i j
    have hone : ∀ i : Fin n, (fun i' => ((Pi.single i 1 : Fin n → ℤ_[ℓ]) i' : ℚ_[ℓ])) = Pi.single i 1 := fun i => by
      funext i'
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> rfl
    have hnorm : ∀ i i' : Fin n, ‖(Pi.single i 1 : Fin n → ℚ_[ℓ]) i'‖ ≤ 1 := fun i i' => by
      rw [← hone]
      exact ((Pi.single i 1 : Fin n → ℤ_[ℓ]) i').2
    have : NeZero ℓ := ⟨hp.out.ne_zero⟩
    refine congrArg Subtype.val (hB₂ (Pi.single i 1) (Pi.single j 1) ⟨Ψ' i j, h'.1 i j⟩ fun m => ?_)
    have e := h'.2 m (PadicInt.toZModPow m ⟨Ψ' i j, h'.1 i j⟩).val _ _ (hnorm i) (hnorm j) (by
      rw [single_one_dotProduct, mulVec_single_one]
      exact (toZModPow_eq_iff_norm m ⟨Ψ' i j, h'.1 i j⟩ _).1 (ZMod.natCast_zmod_val _).symm)
    rw [← hone i, ← hone j] at e
    exact e
  refine ⟨⟨Ψ, hΨ, hU⟩, fun Ψ' h' => ?_⟩
  rw [hU Ψ' h']
  ext i j
  exact eq_neg_of_add_eq_zero_left (congrArg Subtype.val (hs (Pi.single j 1) (Pi.single i 1)))

end pairing

end MainClauses.AbelianCuspForms.WeilPairingSystem
