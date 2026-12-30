import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Statement

set_option autoImplicit false

noncomputable section

open PadicHodge PadicHodge.G Finset
open scoped Nat

namespace MainClauses.ArithmeticGeometry.Ring

namespace EnvelopeA

section
variable {S : Type} [CommRing S]

theorem add_eq {x y : S} {a b : ℕ → S} (ha : ∀ k, (k ! : S) * a k = x ^ k) (hb : ∀ k, (k ! : S) * b k = y ^ k) (n : ℕ) :
    (n ! : S) * ∑ k ∈ antidiagonal n, a k.1 * b k.2 = (x + y) ^ n := by
  rw [mul_sum, Commute.add_pow' (Commute.all _ _)]
  refine sum_congr rfl fun k hk => ?_
  rw [← ha, ← hb, ← mem_antidiagonal.1 hk, ← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add, nsmul_eq_mul]
  push_cast; ring

variable (hc : ∀ n : ℕ, IsLeftRegular (n ! : S))
include hc

theorem mul_eq {x a b c : S} {m n : ℕ} (ha : (m ! : S) * a = x ^ m) (hb : (n ! : S) * b = x ^ n)
    (h : ((m + n)! : S) * c = x ^ (m + n)) : a * b = (m + n).choose m * c := by
  apply (hc m).mul (hc n)
  rw [← Nat.add_choose_mul_factorial_mul_factorial, ← Nat.choose_symm_add, pow_add, ← ha, ← hb] at h
  push_cast at h
  beta_reduce
  linear_combination -h

theorem comp_eq {x a c : S} {m n : ℕ} (hn : n ≠ 0) (ha : (n ! : S) * a = x ^ n)
    (h : ((m * n)! : S) * c = x ^ (m * n)) : (m ! : S) * (Nat.uniformBell m n * c) = a ^ m := by
  apply (hc n).pow m
  rw [← Nat.uniformBell_mul_eq m hn, pow_mul', ← ha, mul_pow] at h
  push_cast at h
  beta_reduce
  linear_combination h

theorem exists_dividedPowers (J : Ideal S) (h : ∀ x ∈ J, ∀ n : ℕ, ∃ s, (n ! : S) * s = x ^ n ∧ (n ≠ 0 → s ∈ J)) :
    Nonempty (DividedPowers J) := by
  classical
  choose! d hd hm using h
  have e : ∀ x ∈ J, ∀ n, (if x ∈ J then d x n else 0) = d x n := fun x hx n => ite_eq_left hx
  refine ⟨⟨fun n x => if x ∈ J then d x n else 0, fun hx => ite_eq_right hx, fun hx => ?_, fun hx => ?_, fun hn hx => ?_,
    fun {n x y} hx hy => ?_, fun {n a x} hx => ?_, fun {m n x} hx => ?_, fun {m n x} hn hx => ?_⟩⟩
  · simpa [hx] using hd _ hx 0
  · simpa [hx] using hd _ hx 1
  · simpa [hx] using hm _ hx _ hn
  · simp only [e _ hx, e _ hy, e _ (J.add_mem hx hy)]
    exact hc n ((hd _ (J.add_mem hx hy) n).trans (add_eq (hd _ hx) (hd _ hy) n).symm)
  · simp only [e _ hx, e _ (J.mul_mem_left a hx)]
    refine hc n ((hd _ (J.mul_mem_left a hx) n).trans ?_)
    beta_reduce
    rw [mul_left_comm, hd _ hx, mul_pow]
  · simp only [e _ hx]
    exact mul_eq hc (hd _ hx m) (hd _ hx n) (hd _ hx _)
  · simp only [e _ hx, e _ (hm _ hx _ hn)]
    exact hc m ((hd _ (hm _ hx _ hn) m).trans (comp_eq hc hn (hd _ hx n) (hd _ hx _)).symm)

end

variable {p : ℕ} [Fact p.Prime]

theorem regular (n : ℕ) : IsLeftRegular (n ! : Acris0 p) := fun _ _ h => fac_cancel h

end EnvelopeA

open EnvelopeA

variable (p : ℕ) [Fact p.Prime]

def gamma (n : ℕ) : Acris0 p := (ex_γ (θ_xi (p := p)) n).choose

variable {p}

theorem gamma_spec (n : ℕ) : (n ! : Acris0 p) * gamma p n = algebraMap _ _ (xi p) ^ n := (ex_γ (θ_xi (p := p)) n).choose_spec

theorem gamma_zero : gamma p 0 = 1 := by simpa using gamma_spec (p := p) 0

theorem gamma_one : gamma p 1 = algebraMap _ _ (xi p) := by simpa using gamma_spec (p := p) 1

theorem gamma_mul (m n : ℕ) : gamma p m * gamma p n = (m + n).choose m * gamma p (m + n) :=
  mul_eq regular (gamma_spec m) (gamma_spec n) (gamma_spec _)

theorem thetaEnv_alg (a : Ainf p) : thetaEnv p (algebraMap _ _ a) = θ p a := thetaAinfP_algebraMap a

theorem thetaEnv_of_fac {s x : Acris0 p} {n : ℕ} (hn : n ≠ 0) (hx : thetaEnv p x = 0) (h : (n ! : Acris0 p) * s = x ^ n) :
    thetaEnv p s = 0 := by
  have := congrArg (thetaEnv p) h
  rw [map_mul, map_pow, hx, zero_pow hn, map_natCast] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero)

theorem thetaEnv_xi : thetaEnv p (algebraMap _ _ (xi p)) = 0 := by rw [thetaEnv_alg, θ_xi]; rfl

theorem thetaEnv_gamma {n : ℕ} (hn : n ≠ 0) : thetaEnv p (gamma p n) = 0 := thetaEnv_of_fac hn thetaEnv_xi (gamma_spec n)

theorem span_gamma : Submodule.span (Ainf p) (Set.range (gamma p)) = ⊤ := by
  set M := Submodule.span (Ainf p) (Set.range (gamma p))
  have hg : ∀ n, gamma p n ∈ M := fun n => Submodule.subset_span ⟨n, rfl⟩
  have hm : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx y hy
    have : M * M ≤ M := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
      beta_reduce
      rw [gamma_mul, ← nsmul_eq_mul]
      exact nsmul_mem (hg _) _
    exact this (Submodule.mul_mem_mul hx hy)
  refine eq_top_iff.2 fun s _ => ?_
  obtain ⟨s, hs⟩ := s
  refine Algebra.adjoin_induction (p := fun x hx => (⟨x, hx⟩ : Acris0 p) ∈ M) ?_ ?_ ?_ ?_ hs
  · rintro y ⟨x, hx, n, e⟩
    obtain ⟨b, rfl⟩ := (xi_dvd x).2 hx
    have : (⟨y, Algebra.subset_adjoin ⟨_, hx, n, e⟩⟩ : Acris0 p) = b ^ n • gamma p n := by
      apply fac_cancel (n := n)
      rw [Algebra.smul_def, mul_left_comm, gamma_spec, map_pow, ← mul_pow, ← map_mul, mul_comm b]
      exact Subtype.ext e
    exact this ▸ M.smul_mem _ (hg n)
  · intro a
    have := M.smul_mem a (hg 0)
    rwa [gamma_zero, ← Algebra.algebraMap_eq_smul_one] at this
  · exact fun x y _ _ a b => M.add_mem a b
  · exact fun x y _ _ a b => hm _ a _ b

theorem exists_sum_gamma (s : Acris0 p) : ∃ c : ℕ →₀ Ainf p, (c.sum fun n a => a • gamma p n) = s :=
  Finsupp.mem_span_range_iff_exists_finsupp.1 (span_gamma (p := p) ▸ Submodule.mem_top)

theorem gamma_induction {P : Acris0 p → Prop} (h : ∀ a n, P (algebraMap (Ainf p) _ a * gamma p n))
    (add : ∀ x y, P x → P y → P (x + y)) (s : Acris0 p) : P s := by
  obtain ⟨c, rfl⟩ := exists_sum_gamma s
  exact sum_induction _ P add (by simpa using h 0 0) fun n _ => by simpa only [Algebra.smul_def] using h _ n

theorem ker_thetaEnv : RingHom.ker (thetaEnv p) = Ideal.span (Set.range fun n => gamma p (n + 1)) := by
  set J := Ideal.span (Set.range fun n => gamma p (n + 1))
  have hg : ∀ n, gamma p (n + 1) ∈ J := fun n => Ideal.subset_span ⟨n, rfl⟩
  have le : J ≤ RingHom.ker (thetaEnv p) := Ideal.span_le.2 (by rintro _ ⟨n, rfl⟩; exact thetaEnv_gamma n.succ_ne_zero)
  have dec : ∀ s : Acris0 p, ∃ a : Ainf p, ∃ j ∈ J, s = algebraMap _ _ a + j := by
    refine gamma_induction (fun a n => ?_) ?_
    · cases n with
      | zero => exact ⟨a, 0, J.zero_mem, by rw [gamma_zero, mul_one, add_zero]⟩
      | succ n => exact ⟨0, _, J.mul_mem_left _ (hg n), by rw [map_zero, zero_add]⟩
    · rintro _ _ ⟨a, i, hi, rfl⟩ ⟨b, j, hj, rfl⟩
      exact ⟨a + b, i + j, J.add_mem hi hj, by rw [map_add]; ring⟩
  refine le_antisymm (fun s hs => ?_) le
  obtain ⟨a, j, hj, rfl⟩ := dec s
  rw [RingHom.mem_ker, map_add, RingHom.mem_ker.1 (le hj), add_zero, thetaEnv_alg] at hs
  obtain ⟨b, rfl⟩ := (xi_dvd a).2 (Subtype.ext hs)
  rw [map_mul, ← gamma_one]
  exact J.add_mem (J.mul_mem_right _ (hg 0)) hj

theorem exists_dpow {s : Acris0 p} (h : thetaEnv p s = 0) (n : ℕ) : ∃ s' : Acris0 p, n ! * s' = s ^ n := by
  rw [← RingHom.mem_ker, ker_thetaEnv] at h
  induction h using Submodule.span_induction generalizing n with
  | mem _ h =>
    obtain ⟨m, rfl⟩ := h
    exact ⟨_, comp_eq regular m.succ_ne_zero (gamma_spec _) (gamma_spec _)⟩
  | zero =>
    cases n with
    | zero => exact ⟨1, by simp⟩
    | succ n => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    choose a ha using hx
    choose b hb using hy
    exact ⟨_, add_eq ha hb n⟩
  | smul a x _ hx =>
    obtain ⟨s, hs⟩ := hx n
    exact ⟨a ^ n * s, by rw [mul_left_comm, hs, smul_eq_mul, mul_pow]⟩

theorem nonempty_dividedPowers : Nonempty (DividedPowers (RingHom.ker (thetaEnv p))) :=
  exists_dividedPowers regular _ fun _ hx n => (exists_dpow hx n).imp fun _ h => ⟨h, fun hn => thetaEnv_of_fac hn hx h⟩

end MainClauses.ArithmeticGeometry.Ring
