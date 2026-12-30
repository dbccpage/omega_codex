import Gln.GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia

namespace LanglandsGroupTheory.Motivic
open GaussianFoundations.Motives NumberField Polynomial Finset MulAction

variable {p : ℕ} {σ τ : GalQ} {𝔓 𝔔 : Ideal (𝓞 Qbar)} {x y : 𝓞 Qbar}

theorem isOpen_stabilizer (x : 𝓞 Qbar) : IsOpen (stabilizer GalQ x : Set GalQ) := by
  convert GalQ.isOpen_apply x x; ext; exact RingOfIntegers.ext_iff

theorem exists_pow_smul (σ : GalQ) (x : 𝓞 Qbar) : ∃ n, σ ^ (n + 1) • x = x := by
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_stabilizer x)
  obtain ⟨n, pos, -, m⟩ := (stabilizer GalQ x).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite σ
  exact ⟨n - 1, by rwa [Nat.sub_add_cancel pos]⟩

theorem frobenius_pow (h : ∀ x, σ • x - x ^ p ∈ 𝔓) (n : ℕ) (x) : σ ^ n • x - x ^ p ^ n ∈ 𝔓 := by
  simp only [← Ideal.Quotient.eq] at h ⊢
  induction n with
  | zero => simp
  | succ n k => rw [pow_succ', mul_smul, h, map_pow, k, ← map_pow, ← pow_mul, ← pow_succ]

theorem root_unique [i : 𝔓.IsPrime] (m : (p : 𝓞 Qbar) ∈ 𝔓) (e : x ^ p - x = y ^ p - y) (h : x - y ∈ 𝔓) : x = y := by
  by_contra ne
  have : ∑ i ∈ range p, x ^ i * y ^ (p - 1 - i) = 1 := mul_right_cancel₀ (sub_ne_zero.2 ne) (by rw [geom_sum₂_mul]; linear_combination e)
  replace := congrArg (Ideal.Quotient.mk 𝔓) this
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast] at m
  simp only [map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, m, zero_mul, map_one, zero_ne_one] at this

theorem exists_root [i : 𝔔.IsPrime] (hp : p.Prime) (m : y ∈ 𝔔) : ∃ x ∈ 𝔔, x ^ p - x = y := by
  let f : (𝓞 Qbar)[X] := X ^ p - (X + C y)
  have monic : f.Monic := monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast hp.one_lt)
  have s : f.Splits := .of_splits_map_of_injective RingOfIntegers.coe_injective (IsAlgClosed.splits _) fun a r =>
    ⟨⟨a, isIntegral_trans (A := 𝓞 Qbar) a ⟨f, monic, (eval_map ..).symm.trans (isRoot_of_mem_roots r)⟩⟩, rfl⟩
  have : f.eval 0 ∈ 𝔔 := by simpa [f, hp.ne_zero]
  rw [s.eval_eq_prod_roots_of_monic monic, i.multiset_prod_mem_iff_exists_mem] at this
  simp only [Multiset.mem_map, exists_exists_and_eq_and] at this
  obtain ⟨x, r, k⟩ := this
  exact ⟨x, by simpa using k, by simpa [f, sub_add_eq_sub_sub, sub_eq_zero] using isRoot_of_mem_roots r⟩

theorem mem_of_frobenius [i : 𝔓.IsPrime] [j : 𝔔.IsPrime] (hp : p.Prime) (m : (p : 𝓞 Qbar) ∈ 𝔔) (frob : ∀ x, σ • x - x ^ p ∈ 𝔓)
    (keeps : ∀ x, τ • x ∈ 𝔔 ↔ x ∈ 𝔔) (fixes : ∀ x : 𝓞 Qbar, τ • x = x → inertia p ≤ stabilizer GalQ x → σ • x = x)
    (un : inertia p ≤ stabilizer GalQ y) (h : y ∈ 𝔓) : y ∈ 𝔔 := by
  have key {a} (t : τ • a = a) (u : ∀ g ∈ inertia p, g • a = a) (mem : a ∈ 𝔔) : a ∈ 𝔓 := by
    obtain ⟨x, k, rfl⟩ := exists_root hp mem
    have := fixes x (root_unique m (by rwa [smul_sub, smul_pow'] at t) (sub_mem ((keeps x).2 k) k)) <|
      (inertia_le (Subgroup.isClosed_of_isOpen _ (isOpen_stabilizer x))).2 fun g h =>
        have ⟨_, _, m, k⟩ := h; root_unique m (by simpa only [smul_sub, smul_pow'] using u g h.mem) (k x)
    exact sub_mem_comm_iff.1 (by simpa only [this] using frob x)
  obtain ⟨n, e⟩ := exists_pow_smul τ y
  by_contra no
  let a := ∏ i ∈ range (n + 1), τ ^ i • y
  have t : τ • a = a := by
    simp only [a, smul_prod', smul_smul, ← pow_succ']
    rw [prod_range_succ, prod_range_succ' (τ ^ · • y), e, pow_zero, one_smul]
  have u g (m : g ∈ inertia p) : g • a = a := (smul_prod' ..).trans <| prod_congr rfl fun i _ => by
    simpa only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] using un ((inertia_normal p).conj_mem' g m (τ ^ i))
  have out : a ∉ 𝔔 := fun k => by
    obtain ⟨i, -, k⟩ := j.prod_mem_iff.1 k
    induction i with
    | zero => exact no (by simpa using k)
    | succ i h => exact h (by rwa [pow_succ', mul_smul, keeps] at k)
  obtain ⟨φ, f⟩ := Arithmetic.exists_frobenius_at hp m
  obtain ⟨l, e⟩ := exists_pow_smul φ a
  obtain ⟨N, eq⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_pow l.succ_ne_zero hp.one_lt)
  have : a ^ (N + 1) - 1 ∈ 𝔔 := (j.mem_or_mem (x := -a) (by convert frobenius_pow f (l + 1) a using 1; rw [e, eq]; ring)).resolve_left (by simpa)
  refine i.one_notMem ?_
  simpa using sub_mem (𝔓.pow_mem_of_mem (show a ∈ 𝔓 from i.prod_mem_iff.2 ⟨0, by simp, by simpa⟩) _ N.succ_pos)
    (key (by rw [smul_sub, smul_pow', t, smul_one]) (fun g m => by rw [smul_sub, smul_pow', u g m, smul_one]) this)

end LanglandsGroupTheory.Motivic
