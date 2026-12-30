import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.ShimuraTaniyama

noncomputable section
namespace SteinbergForms.Abelian.Torus.Power
open NumberField Formal
set_option linter.unusedSectionVars false

variable {V ι κ M : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} [A.Algebraic] {α : A.Power κ M} {φ : Qbar →+* Qbar} {P : QPlace} {σ : M →+* Qbar} {i : ι} {β θ : ℕ → Qbar} {r N : ℕ}

variable (α φ P) in
structure Periodic (σ : M →+* Qbar) (r N : ℕ) (θ : ℕ → Qbar) : Prop extends α.Top φ P σ θ where
  field : θ ∈ numbers ℕ
  sub : (fun j => (θ (j + r) - θ j) / P.p ^ N) ∈ α.good φ P σ 0

theorem good_period (o : turn φ r σ = σ) (g : β ∈ α.good φ P σ 0) : (fun j => β (j + r)) ∈ α.good φ P σ 0 := by simpa only [o] using good_shift g r

theorem Periodic.mul (h : α.Periodic φ P σ r N θ) (o : turn φ r σ = σ) (k) : α.Periodic φ P σ (r * k) N θ := ⟨h.1, h.2, by
  induction k with
  | zero => exact good_congr (zero_mem _) (by simp)
  | succ k g => exact good_congr (add_mem g (good_period (turn_mul o k) h.sub)) fun j _ => by simp [mul_add, add_assoc, ← add_div]⟩

theorem Periodic.near (h : α.Periodic φ P σ r N θ) : P.v (θ r - θ 0) ≤ P.v P.p ^ N * P.v (θ 0) := by
  simpa [div_le_iff₀' (pow_pos P.v_p_pos N)] using h.le _ h.sub

variable (H : α.Host P) (s : P.Separates M) (f : P.Frobenius 1 φ)
include H s f

theorem Host.periodic_shift (h : α.Periodic φ P (α.type i) r N θ) {l k} (e : turn φ l (α.type i) = α.type k) : α.Periodic φ P (α.type k) r N fun j => θ (j + l) :=
  ⟨H.top_shift s f h.1 e, numbers_comp h.field _, by simpa only [e, add_right_comm] using good_shift h.sub l⟩

variable (p : 0 < r) (o : turn φ r (α.type i) = α.type i)
include p o

theorem Host.exists_periodic_of_lt (t : α.Top φ P (α.type i) θ) (n : θ ∈ numbers ℕ) (g : β ∈ α.good φ P (α.type i) 0)
    (d : ∀ j, θ (j + r) - θ j = P.p ^ N * β j) {c} (z : P.res c = 0) (e : β 0 = c * θ 0) :
    ∃ θ', α.Periodic φ P (α.type i) r (N + 1) θ' ∧ P.v (θ' 0 - θ 0) ≤ P.v P.p ^ N * P.v (θ 0) := by
  obtain ⟨k, pk, w, l⟩ : ∃ k > 0, (P.p : P.ring) ∣ c ^ P.p ^ (r * k) := by
    obtain ⟨k, l⟩ := NNReal.exists_pow_lt_of_lt_one P.v_p_pos (P.res_eq_zero.1 z)
    refine ⟨k + 1, k.succ_pos, .trans (b := c ^ k) ⟨⟨c ^ k / P.p, P.mem_ring.2 ⟨by simpa using div_le_one_of_le₀ l.le zero_le, fun σ h => ?_⟩⟩,
      Subtype.ext (mul_div_cancel₀ _ P.p_ne_zero).symm⟩ (pow_dvd_pow _ (.trans (by nlinarith) (Nat.lt_pow_self P.prime.one_lt).le))⟩
    simp [(P.mem_ring.1 c.2).2 σ h]
  replace l : c.1 ^ P.p ^ (r * k) = P.p * w := congrArg Subtype.val l
  have m := good_period (turn_mul o k) t.mem
  have a := good_div (sub_mem g (good_scale t.mem c)) (by simp [e]) (Nat.mul_pos p pk)
  have b := good_div (sub_mem (good_scale m (c ^ P.p ^ (r * k))) (nsmul_mem (good_scale m w) P.p)) (by simp [l, mul_assoc]) p
  rw [turn_mul o] at a; rw [o] at b
  refine ⟨_, ⟨H.top_shift s f t (turn_mul o (1 + k)), numbers_comp n _,
    good_congr (add_mem (add_mem (good_period o a) b) (good_period o (good_scale m w))) fun j _ => ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Subring.coe_pow]
    rw [add_right_comm, d, mul_add r, mul_one, ← add_assoc, nsmul_eq_mul, pow_add P.p (j + r), pow_mul']
    field_simp [P.p_ne_zero]; ring
  · simpa using (Periodic.mul (N := N) ⟨t, n, by simpa [d, P.prime.ne_zero]⟩ o (1 + k)).near

theorem Host.exists_periodic_succ (h : α.Periodic φ P (α.type i) r (N + 1) θ) :
    ∃ θ', α.Periodic φ P (α.type i) r (N + 2) θ' ∧ P.v (θ' 0 - θ 0) ≤ P.v P.p ^ (N + 1) * P.v (θ 0) := by
  obtain ⟨c, ec, -⟩ := H.exists_ratio s f h.1 h.sub
  obtain ⟨u, eu, -⟩ := H.exists_ratio s f h.1 (good_period o h.mem)
  obtain ⟨x, z⟩ := IsAlgClosed.exists_root (.C (P.res c) + .C (P.res u) * .X ^ P.p ^ r - .X) fun d => by
    simpa [Polynomial.coeff_X_pow, (Nat.one_lt_pow p.ne' P.prime.one_lt).ne] using Polynomial.coeff_eq_zero_of_degree_lt (n := 1) (d.trans_lt (by simp))
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  have g := good_scale h.mem x
  have l : P.v (P.p ^ (N + 1) * (x * θ 0)) ≤ P.v P.p ^ (N + 1) * P.v (θ 0) := by
    simp only [map_mul, map_pow]; gcongr; exact mul_le_of_le_one_left' (P.v_le x)
  have v := P.v.map_add_eq_of_lt_left (l.trans_lt (mul_lt_of_lt_one_left (P.v.pos_iff.2 (H.top_ne_zero s f h.1)) (pow_lt_one₀ zero_le P.v_lt N.succ_ne_zero)))
  have t := h.of_le (add_mem h.mem (nsmul_mem g (P.p ^ (N + 1)))) (by simpa using v.ge)
  have m := add_mem h.sub (sub_mem (good_period o g) g)
  obtain ⟨w, e, k⟩ := H.exists_ratio s f t m
  obtain ⟨w', e', k'⟩ := H.exists_ratio s f h.1 m
  obtain rfl : w' = c + u * x ^ P.p ^ r - x := Subtype.ext <| mul_right_cancel₀ (H.top_ne_zero s f h.1) <| by
    rw [← e', Pi.add_apply, ec, Pi.sub_apply, eu]; simp; ring
  obtain ⟨θ', a, b⟩ := H.exists_periodic_of_lt s f p o (N := N + 1) t
    (add_mem h.field (nsmul_mem (numbers_mul ⟨{x.1}, fun _ => pow_mem (Subfield.subset_closure (by simp)) _⟩ h.field) _)) m
    (fun j => by simp; field_simp [P.p_ne_zero]; ring) (P.res_eq_zero.2 (k.1 (k'.2 (P.res_eq_zero.1 (by simpa using z))))) e
  simp only [Pi.add_apply, Pi.smul_apply, pow_zero, pow_one] at b
  rw [nsmul_eq_mul, Nat.cast_pow, v] at b
  exact ⟨θ', a, by simpa [← sub_sub] using P.v.map_add_le b l⟩

theorem Host.exists_periodic (N) : ∃ θ, α.Periodic φ P (α.type i) r (N + 1) θ := by
  induction N with
  | succ N h => exact h.elim fun _ h => (H.exists_periodic_succ s f p o h).imp fun _ => And.left
  | zero =>
    obtain ⟨θ, n, t⟩ := H.exists_top s f i
    have t' := H.top_shift s f t o
    obtain ⟨u, e, k⟩ := H.exists_ratio s f t t'.mem
    have z : P.res u ≠ 0 := mt (k.2 ∘ P.res_eq_zero.1) ((H.top_iff s f t'.mem).1 t')
    have q := Nat.sub_pos_of_lt (Nat.one_lt_pow p.ne' P.prime.one_lt)
    obtain ⟨x, h⟩ := IsAlgClosed.exists_pow_nat_eq (P.res u)⁻¹ q
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    have v : P.v x = 1 := (P.v_le x).eq_of_not_lt fun l => by simp [P.res_eq_zero.2 l, q.ne', z.symm] at h
    have g := good_scale t.mem x
    refine (H.exists_periodic_of_lt s f p o (N := 0) (t.of_le g (by simp [v])) (numbers_mul ⟨{x.1}, fun _ => pow_mem (Subfield.subset_closure (by simp)) _⟩ n)
      (sub_mem (good_period o g) g) (by simp) (c := x ^ (P.p ^ r - 1) * u - 1) (by simp [h, z]) ?_).imp fun _ => And.left
    rw [Pi.sub_apply, e, ← pow_sub_one_mul (NeZero.ne _) x.1]; simp; ring

end SteinbergForms.Abelian.Torus.Power
