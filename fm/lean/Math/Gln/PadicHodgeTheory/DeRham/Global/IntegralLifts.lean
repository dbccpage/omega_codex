import Gln.PadicHodgeTheory.DeRham.LocalIdentity.ElementaryModifications

noncomputable section

open Filter
open Real (exp log)

namespace GlobalDeRham

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {k : ℕ} {X Y : WittVector ℓ (DeRhamLocal.PadicAlgClIntegers₃ ℓ)} {a a' : DeRhamLocal.Ainf ℓ}

local notation "bar" => Ideal.Quotient.mk (Ideal.span {(ℓ : DeRhamLocal.PadicAlgClIntegers₃ ℓ)})

def ainfWittLift (k : ℕ) (a : DeRhamLocal.Ainf ℓ) : WittVector ℓ (DeRhamLocal.PadicAlgClIntegers₃ ℓ) :=
  .mk ℓ fun i => (PreTilt.coeff (k - 1) (a.coeff i)).out

def Cong (X Y : WittVector ℓ (DeRhamLocal.PadicAlgClIntegers₃ ℓ)) : Prop := ∀ i, X.coeff i - Y.coeff i ∈ Ideal.span {(ℓ : DeRhamLocal.PadicAlgClIntegers₃ ℓ)}

theorem cong_of_map (h : WittVector.map bar X = WittVector.map bar Y) : Cong X Y := fun i =>
  Ideal.Quotient.eq.1 (congrArg (·.coeff i) h)

theorem map_ainfWittLift (a : DeRhamLocal.Ainf ℓ) : WittVector.map bar (ainfWittLift k a) = WittVector.map (PreTilt.coeff (k - 1)) a :=
  WittVector.ext fun _ => Ideal.Quotient.mk_out _

theorem ainfWittLift_add : Cong (ainfWittLift k (a + a')) (ainfWittLift k a + ainfWittLift k a') :=
  cong_of_map (by rw [map_add, map_ainfWittLift, map_ainfWittLift, map_ainfWittLift, map_add])

theorem ainfWittLift_mul : Cong (ainfWittLift k (a * a')) (ainfWittLift k a * ainfWittLift k a') :=
  cong_of_map (by rw [map_mul, map_ainfWittLift, map_ainfWittLift, map_ainfWittLift, map_mul])

theorem ainfWittLift_intCast (c : ℤ) : Cong (ainfWittLift k (c : DeRhamLocal.Ainf ℓ)) c :=
  cong_of_map (by rw [map_ainfWittLift, map_intCast, map_intCast])

theorem ainfWittLift_galoisAinf (g : DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ) : Cong (ainfWittLift k (DeRhamLocal.galoisAinf g a))
    (WittVector.map (MulSemiringAction.toRingHom (DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ) (DeRhamLocal.PadicAlgClIntegers₃ ℓ) g) (ainfWittLift k a)) :=
  cong_of_map <| by
    rw [map_ainfWittLift]
    exact WittVector.ext fun i => congrArg (DeRhamLocal.modMap ℓ (MulSemiringAction.toRingHom (DeRhamLocal.PadicAbsoluteGaloisGroup₃ ℓ) (DeRhamLocal.PadicAlgClIntegers₃ ℓ) g))
      (Ideal.Quotient.mk_out (PreTilt.coeff (k - 1) (a.coeff i))).symm

theorem ainfWittLift_teichmuller_root (j : ℕ) : Cong (ainfWittLift k (WittVector.teichmuller ℓ (DeRhamLocal.rt j (DeRhamLocal.pF ℓ))))
    (WittVector.teichmuller ℓ ((DeRhamLocal.pRoots ℓ).1 (k - 1 + j))) :=
  cong_of_map <| by
    rw [map_ainfWittLift, WittVector.map_teichmuller, WittVector.map_teichmuller, DeRhamLocal.coeff_root₂]
    rfl

theorem pRoots_pow_eq (n : ℕ) : (DeRhamLocal.pRoots ℓ).1 n ^ ℓ ^ n = ℓ := by
  induction n with
  | zero => simpa using DeRhamLocal.pRoots_zero (p := ℓ)
  | succ n ih => rw [pow_succ', pow_mul, (DeRhamLocal.pRoots ℓ).2 n, ih]

theorem ainfWittLift_sub (h : a - a' ∈ DeRhamLocal.modulus ℓ k) : ∃ U V : WittVector ℓ (DeRhamLocal.PadicAlgClIntegers₃ ℓ),
    Cong (ainfWittLift k a - ainfWittLift k a') (U * ℓ ^ k + V * WittVector.teichmuller ℓ ((DeRhamLocal.pRoots ℓ).1 (k - 1))) := by
  obtain ⟨u, v, e⟩ := Ideal.mem_span_pair.1 h
  refine ⟨ainfWittLift k u, ainfWittLift k v, cong_of_map ?_⟩
  rw [map_sub, map_ainfWittLift, map_ainfWittLift, ← map_sub, ← e]
  simp only [map_add, map_mul, map_pow, map_natCast, map_ainfWittLift, WittVector.map_teichmuller]
  rfl

theorem root_coeff_pow (i : ℕ) : (WittVector.teichmuller ℓ ((DeRhamLocal.pRoots ℓ).1 (k - 1))).coeff i ^ ℓ ^ (k - 1 - i) ∈
    Ideal.span {(ℓ : DeRhamLocal.PadicAlgClIntegers₃ ℓ)} := by
  cases i with
  | zero => rw [WittVector.teichmuller_coeff_zero, Nat.sub_zero, pRoots_pow_eq]; exact Ideal.mem_span_singleton_self _
  | succ i =>
    rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, zero_pow (pow_ne_zero _ hℓ.out.ne_zero)]
    exact zero_mem _

theorem ainfWittLift_sub_coeff_pow_mem_span {c : ℤ} (h : DeRhamLocal.IsSmall (a - (c : DeRhamLocal.Ainf ℓ))) (i : ℕ) :
    ∃ n, (ainfWittLift k a - c).coeff i ^ n ∈ Ideal.span {(ℓ : DeRhamLocal.PadicAlgClIntegers₃ ℓ)} := by
  have pos : (0 : ℝ) < (ℓ : ℝ)⁻¹ ^ ℓ ^ (k - 1) := pow_pos (inv_pos.2 (Nat.cast_pos.2 hℓ.out.pos)) _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (DeRhamLocal.isSmall_iff.1 h i)
  rw [← DeRhamLocal.nrm_pow] at hn
  have e : WittVector.map bar (ainfWittLift k a - (c : WittVector ℓ (DeRhamLocal.PadicAlgClIntegers₃ ℓ))) =
      WittVector.map (PreTilt.coeff (k - 1)) (a - (c : DeRhamLocal.Ainf ℓ)) := by
    rw [map_sub, map_sub, map_ainfWittLift, map_intCast, map_intCast]
  refine ⟨n, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, ← WittVector.map_coeff, e, WittVector.map_coeff, ← map_pow]
  exact DeRhamLocal.nrm_le_iff_coeff.1 hn.le

theorem isSmall_zero : DeRhamLocal.IsSmall (0 : DeRhamLocal.Ainf ℓ) :=
  DeRhamLocal.isSmall_iff.2 fun n => by rw [WittVector.zero_coeff, DeRhamLocal.nrm_eq_zero.2 rfl]; exact one_pos

theorem root_depth_le {K j : ℕ} {u δ t : ℝ} (pos : 0 < δ) (h : exp u / (δ * ℓ ^ j) ≤ t ^ 2 / ℓ) :
    (ℓ : ℝ) ^ (K - 1) * ℓ / (ℓ ^ (K - 1 + j) : ℕ) * exp u ≤ t ^ 2 * δ := by
  have l : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ.out.pos
  rw [div_le_div_iff₀ (by positivity) l] at h
  rw [Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem exists_depth (r : ℕ) {ε : ℝ} (pos : 0 < ε) : ∃ t : ℝ, 0 < t ∧ 0 < t ^ 2 / ℓ ∧
    ∀ k : ℕ, 2 * t * log (ℓ ^ (r * k) : ℕ) ≤ ε * k := by
  have l : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ.out.pos
  have lg := Real.log_natCast_nonneg ℓ
  have c : (0 : ℝ) < 2 * r * log ℓ + 1 := by positivity
  refine ⟨ε / (2 * r * log ℓ + 1), by positivity, by positivity, fun k => ?_⟩
  have e : ε / (2 * r * log ℓ + 1) * (2 * r * log ℓ + 1) = ε := div_mul_cancel₀ _ c.ne'
  have t : 0 ≤ ε / (2 * r * log ℓ + 1) * k := by positivity
  generalize ε / (2 * r * log ℓ + 1) = τ at e t
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, ← e]
  linarith

theorem log_card_ker_mul_le (K j : ℕ) :
    log (Nat.card (AddMonoidHom.mulLeft (((ℓ : ℤ) ^ j : ℤ) : ZMod (ℓ ^ K))).ker) ≤ j * log ℓ := by
  rw [← Real.log_pow, ← Nat.cast_pow (α := ℝ)]
  refine Real.log_le_log (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_le.2 (le_of_eq_of_le ?_
    (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod (ℓ ^ K)) (NeZero.pos (ℓ ^ j)))))
  exact Nat.subtype_card _ (by simp)

theorem log_card_range {A B : Type} [AddCommGroup A] [AddCommGroup B] {f g : A →+ B} (h : f = g) :
    log (Nat.card (f - g).range) ≤ 0 := by simp [h]

theorem half_le {δ u : ℝ} (pos : 0 < δ) (le : δ ≤ exp u / 2) : exp (log δ - u) ≤ 2⁻¹ := by
  rw [Real.exp_sub, Real.exp_log pos, div_le_iff₀ (Real.exp_pos _)]; linarith

theorem intCast_sub_mem (𝒪 : Subring (DeRhamLocal.Ainf ℓ)) (c : ℤ) (K : ℕ) : (c : 𝒪).1 - c ∈ DeRhamLocal.modulus ℓ K := by simp

theorem pow_sub_small (𝒪 : Subring (DeRhamLocal.Ainf ℓ)) (j : ℕ) : DeRhamLocal.IsSmall (((ℓ : 𝒪) ^ j).1 - (ℓ : DeRhamLocal.Ainf ℓ) ^ j) := by
  simpa using isSmall_zero (ℓ := ℓ)

theorem mulLeft_eq_id {N : ℕ} {e : ℤ} (h : e = 1) : AddMonoidHom.mulLeft (e : ZMod N) = .id _ :=
  AddMonoidHom.ext fun z => by simp [h]

theorem hom_congr {R : ℕ → Type} [∀ k, Ring (R k)] {M : Type*} [AddCommGroup M] (f : (∀ k, R k) →+* AddMonoid.End M)
    (one : ∀ e : ℕ → ℤ, (∀ᶠ k in atTop, e k = 1) → ∀ v, f (fun k => e k) v = v) {x x' : ∀ k, R k}
    (h : ∀ᶠ k in atTop, x k = x' k) : f x = f x' := by
  classical
  let e (k : ℕ) : ℤ := if x k = x' k then 1 else 0
  have id : f (fun k => e k) = 1 := AddMonoidHom.ext (one e (h.mono fun k hk => if_pos hk))
  have same : (x * fun k => (e k : R k)) = x' * fun k => (e k : R k) :=
    funext fun k => by by_cases hk : x k = x' k <;> simp [e, hk]
  rw [← mul_one (f x), ← mul_one (f x'), ← id, ← map_mul, ← map_mul, same]

theorem exists_patch {R : ℕ → Type} (p : ∀ k, R k → Prop) (x y : ∀ k, R k) (hx : ∀ᶠ k in atTop, p k (x k))
    (hy : ∀ k, p k (y k)) : ∃ x' : ∀ k, R k, (∀ᶠ k in atTop, x k = x' k) ∧ ∀ k, p k (x' k) := by
  classical
  refine ⟨fun k => if p k (x k) then x k else y k, hx.mono fun k hk => (if_pos hk).symm, fun k => ?_⟩
  by_cases hk : p k (x k) <;> simp [hk, hy]

end GlobalDeRham
