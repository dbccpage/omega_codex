import Gln.Motives.AbelianVarieties.Model.Tables.SeparatingUnit

noncomputable section
namespace ShtukaTheory.Galois

theorem eq_of_sq {v : AlgebraicPrime} (h : v.p.Prime) (five : 5 ≤ v.p) {x y : Qbar} (e : x ^ 2 = y ^ 2) (u : v.abs y = 1)
    (l : v.abs (x - y) < 1) : x = y := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 e).resolve_right fun k => l.ne ?_
  rw [show x - y = -(((2 : ℕ) : Qbar) * y) by rw [k]; push_cast; ring, v.abs.map_neg, map_mul, u, mul_one]
  exact AlgebraicPrime.abs_natCast_eq_one h fun d => by have := Nat.le_of_dvd two_pos d; omega

theorem exists_fine (H : OpenNormalSubgroup GalQ) {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime ∧ 5 ≤ q)
    (un : ∀ (v : AlgebraicPrime) σ, v.p ∈ A → v.IsInertia σ → σ ∈ H) : ∃ N : OpenNormalSubgroup GalQ, (∀ g ∈ N, g ∈ H) ∧
      (∀ (v : AlgebraicPrime) σ, v.p ∈ A → v.IsInertia σ → σ ∈ N) ∧
      ∀ (u v : AlgebraicPrime) φ ψ, u.p ∈ A → v.p = u.p → u.IsFrob φ → v.IsFrob ψ → φ⁻¹ * ψ ∈ N → ∃ g ∈ H, g • u = v := by
  have prime (q : A) : (AlgebraicPrime.base q).p = q := AlgebraicPrime.base_p (.inr (hA q q.2).1)
  choose α fix unit test using fun q : A => exists_unit (D := H.toSubgroup ⊔ MulAction.stabilizer GalQ (AlgebraicPrime.base q))
    (Subgroup.isOpen_mono le_sup_left H.isOpen) hA (u := AlgebraicPrime.base q) (by rw [prime]; exact q.2)
  choose β hβ using fun q : A => IsAlgClosed.exists_pow_nat_eq (α q) two_pos
  have one (q : A) (v : AlgebraicPrime) (m : v.p ∈ A) : v.abs (β q) = 1 :=
    (pow_eq_one_iff_of_nonneg (v.abs.nonneg _) two_ne_zero).1 (by rw [← map_pow, hβ]; exact unit q v m)
  let M : Subgroup GalQ := H.toSubgroup ⊓ ⨅ q, MulAction.stabilizer GalQ (β q)
  have mem (g) : g ∈ M ↔ g ∈ H ∧ ∀ q, g (β q) = β q := by
    rw [Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  have o : IsOpen (M : Set GalQ) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact H.isOpen.inter (isOpen_iInter_of_finite fun q => stabilizer_isOpen_of_isIntegral (β q))
  have inert (v : AlgebraicPrime) (σ) (m : v.p ∈ A) (i : v.IsInertia σ) : σ ∈ M :=
    (mem σ).2 ⟨un v σ m i, fun q => eq_of_sq i.1 (hA _ m).2
      (by rw [← map_pow, hβ]; exact fix q σ (Subgroup.mem_sup_left (un v σ m i))) (one q v m) (i.abs_lt (one q v m).le)⟩
  have key (q : A) (v : AlgebraicPrime) (φ ψ) (e : v.p = (AlgebraicPrime.base q).p) (a : (AlgebraicPrime.base q).IsFrob φ) (b : v.IsFrob ψ)
      (m : φ⁻¹ * ψ ∈ M) : ∃ g ∈ H, g • AlgebraicPrime.base q = v := by
    have inA {w : AlgebraicPrime} (e : w.p = (AlgebraicPrime.base q).p) : w.p ∈ A := by rw [e, prime]; exact q.2
    have euler {w : AlgebraicPrime} (e : w.p = (AlgebraicPrime.base q).p) :
        w.abs (β q ^ w.p - β q) = w.abs (α q ^ ((AlgebraicPrime.base q).p / 2) - 1) := by
      have odd := Nat.two_mul_div_two_add_one_of_odd
        ((hA _ (inA e)).1.odd_of_ne_two (by have := (hA _ (inA e)).2; omega))
      have : β q ^ w.p - β q = (α q ^ (w.p / 2) - 1) * β q := by
        rw [← hβ, ← pow_mul, sub_mul, ← pow_succ, odd, one_mul]
      rw [this, map_mul, one q w (inA e), mul_one, e]
    have fixed : φ (β q) = β q := eq_of_sq a.1 (hA _ (inA rfl)).2
      (by rw [← map_pow, hβ]; exact fix q φ (Subgroup.mem_sup_right a.smul_eq)) (one q _ (inA rfl))
      (AlgebraicPrime.abs_sub_lt_trans a.1 (a.abs_lt (one q _ (inA rfl)).le)
        ((euler rfl).trans_lt ((test q _ rfl).2 ⟨1, one_mem _, one_smul _ _⟩)))
    have fixed' : ψ (β q) = β q := by
      rw [← mul_inv_cancel_left φ ψ, AlgEquiv.mul_apply, ((mem _).1 m).2 q, fixed]
    have l := b.abs_lt (one q v (inA e)).le
    rw [fixed', v.abs.map_sub, euler e] at l
    obtain ⟨g, hg, rfl⟩ := (test q v e).1 l
    have : H.toSubgroup.Normal := H.isNormal'
    rw [← SetLike.mem_coe, Subgroup.normal_mul] at hg
    obtain ⟨h, hh, s, hs, rfl⟩ := hg
    exact ⟨h, hh, by rw [mul_smul, MulAction.mem_stabilizer_iff.1 hs]⟩
  refine ⟨⟨⟨M.normalCore, isOpen_normalCore o⟩, M.normalCore_normal⟩, fun g hg => ((mem g).1 (M.normalCore_le hg)).1,
    fun v σ m i g => inert (g • v) _ m (i.conj g), fun u v φ ψ m e a b n => ?_⟩
  obtain ⟨k, hk⟩ := AlgebraicPrime.exists_smul_eq u.base_p_p.symm
  obtain ⟨g, hg, e'⟩ := key ⟨u.p, m⟩ (k • v) (k * φ * k⁻¹) (k * ψ * k⁻¹) (e.trans u.base_p_p.symm)
    (by have := a.conj k; rwa [hk] at this) (b.conj k) (by
      have : k * (φ⁻¹ * ψ) * k⁻¹ ∈ M := n k
      convert this using 1
      group)
  refine ⟨k⁻¹ * g * k, H.isNormal'.conj_mem' g hg k, ?_⟩
  rw [mul_smul, mul_smul, hk]
  exact inv_smul_eq_iff.2 e'

end ShtukaTheory.Galois
