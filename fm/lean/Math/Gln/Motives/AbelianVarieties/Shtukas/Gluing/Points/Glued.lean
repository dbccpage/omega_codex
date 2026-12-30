import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Heights
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.NewtonInterpolationJets
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Bezout

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Gluing.Points
open Real Finset MvPolynomial

variable {e m n c b₀ : ℕ} {P : Finset ℕ} {ν G : ℝ}

structure Glued (X : Set (Fin m → Qbar)) (P : Finset ℕ) (y : ℕ → Fin m → ℤ) (b₀ : ℕ) (ν G : ℝ) where
  Q : Finset ℕ
  subset : Q ⊆ P
  nonempty : Q.Nonempty
  b : ℕ
  ne : b ≠ 0
  dvd : b₀ ∣ b
  log_le : log b ≤ ν
  α : ℕ
  prime : α.Prime
  not_dvd : ¬ α ∣ b
  Z : Finset (Fin m → Qbar)
  Z₀ : Finset (Fin m → Qbar)
  cycle : Cycle X Z b
  cycle₀ : Cycle X Z₀ b
  gain : G * sz Z ≤ ν * Q.card
  small : sz Z₀ ≤ ν
  near (v : AlgebraicPrime) : v.p ∈ Q → ∃ z ∈ Z, Close v ν⁻¹ (fun k => y v.p k) z
  deep (v : AlgebraicPrime) : v.p = α → ∀ z ∈ Z, ∃ z₀ ∈ Z₀, Close v (G / ν) z z₀

def Glued.mono {X X' : Set (Fin m → Qbar)} {P' y} (g : Glued X P y b₀ ν G) (hX : X ⊆ X') (hP : P ⊆ P') : Glued X' P' y b₀ ν G :=
  { g with
    subset := g.subset.trans hP
    cycle := { g.cycle with mem := fun z h => hX (g.cycle.mem z h) }
    cycle₀ := { g.cycle₀ with mem := fun z h => hX (g.cycle₀.mem z h) } }

variable {R : Set (MvPolynomial (Fin m) ℤ)} {ξ : Fin e → MvPolynomial (Fin m) ℤ}

theorem Cover.preimage (C : Cover R ξ n c) {X Z b} (h : Cycle X Z b) (hb : b ≠ 0) (d : c ∣ b) :
    ∃ Z', Cycle (zs R) Z' (b ^ (1 + n * e)) ∧ sz Z' ≤ n * (1 + m * (log b + n)) * sz Z ∧ ∀ x ∈ zs R, x ∈ Z' ↔ proj ξ x ∈ Z := by
  classical
  choose s card mem using C.existsFinsetFibreCardLe
  let Z' := {x ∈ Z.biUnion s | x ∈ zs R ∧ proj ξ x ∈ Z}
  have iff (x) : x ∈ Z' ↔ x ∈ zs R ∧ proj ξ x ∈ Z :=
    mem_filter.trans (and_iff_right_of_imp fun h => mem_biUnion.2 ⟨_, h.2, mem _ x h.1 rfl⟩)
  refine ⟨Z', ⟨fun x hx => ((iff x).1 hx).1, fun σ x hx => ?_, fun v hv x hx k => ?_⟩, ?_, fun x p => (iff x).trans (and_iff_right p)⟩
  · rw [iff] at hx ⊢
    exact ⟨fun f hf => by rw [aeval_conj, hx.1 f hf, map_zero], by convert h.stable σ _ hx.2; exact funext fun k => aeval_conj ..⟩
  · rw [iff] at hx
    refine (C.size v k hx.1).trans (exp_le_exp.2 ?_)
    grw [kap_pow, kap_mono hb d, lam_le (kap_nonneg v b) (h.den v hv _ hx.2)]
    push_cast; linarith
  · rw [sz, sz, ← sum_fiberwise_of_maps_to (g := proj ξ) fun x hx => ((iff x).1 hx).2, mul_sum]
    refine sum_le_sum fun z _ => ?_
    have l0 := lam_nonneg (.base 0) z
    refine (sum_le_card_nsmul _ _ ((1 + m * (log b + n)) * (1 + lam (.base 0) z)) fun x hx => ?_).trans ?_
    · obtain ⟨hx', rfl⟩ := mem_filter.1 hx
      have := kap_nonneg (.base 0) c
      grw [lam_le (z := x) (by positivity) fun k => C.size (.base 0) k ((iff x).1 hx').1, kap_mono hb d, kap_infinite base_zero]
      have : 0 ≤ m * n + (1 + m * log b) * lam (.base 0) (proj ξ x) := by positivity
      linarith
    · rw [nsmul_eq_mul, mul_assoc]; gcongr
      exact (card_le_card fun x hx => mem z x ((iff x).1 (mem_filter.1 hx).1).1 (mem_filter.1 hx).2).trans (card z)

theorem Cover.glued (C : Cover R ξ n c) {y : ℕ → Fin m → ℤ} {X} (g : Glued X P (fun p k => eval (y p) (ξ k)) (b₀ * c) ν G)
    (hν : 2 ≤ ν) (hG : 0 < G) (hP : ∀ p ∈ P, p.Prime ∧ ¬ p ∣ c ∧ ∀ f ∈ R, (p : ℤ) ∣ eval (y p) f) :
    Nonempty (Glued (zs R) P y b₀ (ν * (1 + n * e + n * (1 + m * (ν + n)))) G) := by
  have d := dvd_of_mul_left_dvd g.dvd
  obtain ⟨Z, cy, le, mem⟩ := C.preimage g.cycle g.ne d
  obtain ⟨Z₀, cy₀, le₀, mem₀⟩ := C.preimage g.cycle₀ g.ne d
  have n0 := C.n_ne
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + n * e + n * (1 + m * (ν + n)) := ⟨_, rfl⟩
  have k₁ : 1 + n * e ≤ K := hK ▸ le_add_of_nonneg_right (by positivity)
  have k₂ : n * (1 + m * (log g.b + n)) ≤ K := by grw [g.log_le, hK]; exact le_add_of_nonneg_left (by positivity)
  have k₃ : n ≤ K := (le_mul_of_one_le_right n.cast_nonneg (le_add_of_nonneg_right (by positivity))).trans k₂
  have k₀ : 0 ≤ K := n.cast_nonneg.trans k₃
  rw [← hK]
  refine ⟨g.Q, g.subset, g.nonempty, _, pow_ne_zero _ g.ne, dvd_pow (dvd_of_mul_right_dvd g.dvd) (show 1 + n * e ≠ 0 by omega), ?_, g.α, g.prime,
    mt g.prime.dvd_of_dvd_pow g.not_dvd, Z, Z₀, cy, cy₀, ?_, ?_, fun v hv => ?_, fun v hv x hx => ?_⟩
  · rw [Nat.cast_pow, log_pow, mul_comm]; push_cast; gcongr; exact g.log_le
  · have := sz_nonneg g.Z
    grw [le, k₂, mul_left_comm, g.gain]; linarith
  · have := sz_nonneg g.Z₀
    grw [le₀, k₂, g.small, mul_comm]
  · obtain ⟨pr, nd, rel⟩ := hP _ (g.subset hv)
    obtain ⟨z, hz, cl⟩ := g.near v hv
    obtain ⟨x, hx, rfl, cl'⟩ := C.near (x := fun k => y v.p k) (z := z) (Δ := ν⁻¹) pr nd (by positivity) (fun k => AlgebraicPrime.abs_intCast_le pr _)
      (fun f hf => by rw [aeval_int]; exact (abs_le_of_dvd pr (rel f hf)).trans (inv_le_exp pr (by gcongr)))
      (by convert cl using 1; exact funext fun k => aeval_int ..)
    exact ⟨x, (mem x hx).2 hz, close_mono cl' (by rw [mul_inv, div_eq_mul_inv]; gcongr)⟩
  · have pr := hv ▸ g.prime
    have nd := hv ▸ g.not_dvd
    have on := cy.mem x hx
    obtain ⟨z, hz, cl⟩ := g.deep v hv _ ((mem x on).1 hx)
    obtain ⟨x', hx', rfl, cl'⟩ := C.near pr (fun h => nd (h.trans d)) (by positivity)
      (fun k => by simpa [kap_pow, kap_eq_zero pr nd] using cy.den v pr x hx k)
      (fun f hf => by simp [on f hf, exp_nonneg]) cl
    exact ⟨x', (mem₀ x' hx').2 hz, close_mono cl' (by rw [div_div]; gcongr)⟩

theorem cycle_zero (b : ℕ) : Cycle (m := m) .univ {0} b :=
  ⟨by simp, by simp [funext_iff], by simp [exp_nonneg]⟩

theorem sz_zero : sz (m := m) {0} = 1 := by simp [sz, lam]

theorem exists_glued (e : ℕ) : ∃ C : ℝ, ∀ {t α b : ℕ} {P : Finset ℕ} {ν G : ℝ} (y : ℕ → Fin (e + 1) → ℤ), 0 < t → G ≤ t → C ≤ ν →
    b ≠ 0 → log b ≤ ν → α.Prime → ¬ α ∣ b → α ≤ 2 ^ t → (∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ t ∧ ¬ p ∣ α) →
    (∀ u ≠ 0, u.totalDegree ≤ (2 * e + 3) * t ^ 4 → l1 u ≤ 2 ^ ((2 * e + 3) * t ^ 4) → ∃ p ∈ P, u ∉ mx p (y p)) →
    Nonempty (Glued .univ P y b ν G) := by
  let E : ℝ := e + 1
  refine ⟨max (12 * E) ((6 * E) ^ e * (6 * E + E * (6 * E + 2 * E * (7 * e + 15)))), fun {t α b P ν G} y t0 hG hν hb lb pr nd hα hP free => ?_⟩
  classical
  obtain ⟨ν₁, ν₂⟩ := max_le_iff.1 hν
  have ν₀ : 2 ≤ ν := by linarith [show (1 : ℝ) ≤ E by simp [E]]
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ t ^ 4 := ⟨_, rfl⟩
  have w₁ : 2 ^ t ≤ W := hW ▸ Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by simp) t)
  have w₂ : t < W := Nat.lt_two_pow_self.trans_le w₁
  have w₃ : α ^ t ^ 3 ≤ W := by grw [hα, hW, ← pow_mul, ← pow_succ']
  have w₄ : e + 1 + 1 ≤ W ^ (e + 1) := Nat.lt_pow_self (by omega)
  have t24 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right t0 (by simp)
  obtain ⟨Q, sub, card, h⟩ := exists_interpolation y (P := P) (m := α ^ t ^ 3) (n := (e + 1) * t ^ 2) (B := W ^ (2 * e + 3)) (Λ := W)
    (fun p hp => (hP p hp).imp_right (.imp (·.trans w₁) (mt (hP p hp).1.dvd_of_dvd_pow))) (t ^ (2 * e + 5)) fun Q sub card => by
      obtain ⟨u, u0, du, lu, zero⟩ := exists_vanishing y (Q := Q) (k := t ^ 2) (H := W) (fun p hp => (hP p (sub hp)).1.ne_zero) <|
        (prod_le_pow_card _ _ _ fun p hp => (hP p (sub hp)).2.1).trans_lt <|
          (Nat.pow_lt_pow_right (Nat.one_lt_two_pow t0.ne') card).trans_eq (by simp only [hW, ← pow_mul]; congr 1; ring)
      replace lu : l1 u ≤ W ^ (2 * e + 3) := by grw [lu, w₂]; apply le_of_eq; ring
      exact ⟨u, du, lu, zero, free u u0 (du.trans (Nat.mul_le_mul (by omega) t24)) (by rwa [pow_mul', ← hW])⟩
  choose g dg lg jt using fun k => h fun p => X k ^ (2 * (3 * (e + 1) * t ^ 2)) - (X k - C (y p k))
  obtain ⟨D, hD⟩ : ∃ D, D = 3 * (e + 1) * t ^ 2 := ⟨_, rfl⟩
  let g' (k) : MvPolynomial (Fin (e + 1)) ℤ := C ((α ^ t ^ 3 : ℕ) : ℤ) * g k
  have S : IsBoundedPolynomialSystem D (W ^ (7 * e + 15)) g' := by
    refine ⟨by rw [hD]; positivity, by rw [hW]; positivity, fun k => (totalDegree_mul _ _).trans ?_, fun k => (l1_mul _ _).trans ?_⟩
    · have : 0 < (e + 1) * t ^ 2 := by positivity
      rw [totalDegree_C]; linarith [dg k]
    · grw [← monomial_zero', l1_monomial, Int.natAbs_natCast, lg, w₃, w₄, w₂]; apply le_of_eq; ring
  have fin : {z : Fin (e + 1) → Qbar | Sol D g' z}.Finite := S.independent.finite
  have mem (z) : z ∈ fin.toFinset ↔ Sol D g' z := fin.mem_toFinset
  have int (v : AlgebraicPrime) (hv : v.p.Prime) (z hz k) := AlgebraicPrime.abs_le_one hv (S.isIntegral ((mem z).1 hz) k)
  have mp {K : Type} [Field K] [Algebra ℤ K] (σ : Qbar →+* K) (z) : Sol D g' (σ ∘ z) ↔ Sol D g' z :=
    forall_congr' fun k => by rw [← σ.injective.eq_iff]; simp [aeval_eq_sum]
  refine ⟨Q, sub, card_pos.1 (by rw [card]; positivity), b, hb, dvd_rfl, lb, α, pr, nd, fin.toFinset, {0},
    ⟨by simp, fun σ z hz => (mem _).2 ((mp (σ : Qbar →+* Qbar) z).2 ((mem z).1 hz)),
      fun v hv z hz k => (int v hv z hz k).trans (one_le_exp (kap_nonneg ..))⟩,
    cycle_zero b, ?_, by rw [sz_zero]; linarith, fun v hv => ?_, fun v hv z hz => ⟨0, by simp, fun k => ?_⟩⟩
  · obtain ⟨ι, hι⟩ := AlgebraicPrime.exists_complex base_zero
    have lW : log (W ^ (7 * e + 15) : ℕ) ≤ (7 * e + 15) * t ^ 4 := by
      rw [hW]; push_cast; grw [log_pow, log_pow, show log 2 ≤ 1 by linarith [log_two_lt_d9]]; simp
    have eD : 2 * (D : ℝ) = 6 * E * t ^ 2 := by rw [hD]; push_cast; ring
    have pD : (2 * D : ℝ) ^ (e + 1) ≤ (2 * D) ^ e * (6 * E * t ^ 4) := by
      rw [pow_succ, eD]; gcongr _ * (_ * ?_); exact_mod_cast t24
    have a (k) : ∑ z ∈ fin.toFinset, log⁺ ((AlgebraicPrime.base 0).abs (z k)) ≤
        (2 * D) ^ e * (6 * E * t ^ 4) + (2 * D) ^ e * (2 * E * ((7 * e + 15) * t ^ 4)) := by
      have := S.sum_posLog (Z := fin.toFinset.map ⟨(ι ∘ ·), ι.injective.comp_left⟩) (by simp [mp]) k
      grw [lW, pD] at this
      simpa [hι, E] using this
    have a' : (fin.toFinset.card : ℝ) ≤ (2 * D) ^ (e + 1) := by exact_mod_cast S.card_le fun z => (mem z).1
    refine (mul_le_mul_of_nonneg_right hG (sz_nonneg _)).trans ?_
    simp only [sz, lam, sum_add_distrib, sum_const, nsmul_one]
    grw [sum_comm, sum_le_sum fun k _ => a k, a', pD, card, ← ν₂]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, Nat.cast_pow, eD, show (e : ℝ) + 1 = E from rfl]
    apply le_of_eq; generalize E = E; ring
  · have hp := (hP _ (sub hv)).1
    have := Fact.mk hp
    obtain ⟨σ, hσ⟩ := AlgebraicPrime.exists_padic (v := v) rfl
    obtain ⟨z, hz⟩ := hensel fun k => jt k _ hv
    have sol : Sol D g' z := fun k => by
      have := (hz k).2
      simp [g', hD] at this ⊢
      linear_combination -this
    choose x hx using fun k => (S.isIntegral sol k).elim fun f hf => (IsAlgClosed.splits (f.map (Int.castRingHom Qbar))).mem_range_of_isRoot
      (hf.1.map _).ne_zero (i := σ) (x := z k) (by rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map]; convert hf.2; exact Subsingleton.elim _ _)
    obtain rfl : σ ∘ x = z := funext hx
    refine ⟨x, (mem x).2 ((mp σ x).1 sol), close_of hp (by positivity) (fun k => AlgebraicPrime.abs_intCast_le hp _) fun k => ?_⟩
    rw [hσ, map_sub, map_intCast, norm_sub_rev]
    exact (hz k).1.trans (inv_le_exp hp (by gcongr))
  · subst hv
    refine ⟨int v pr z hz k, by simp, le_of_pow_le_pow_left₀ (n := 2 * D) (by linarith [S.D_pos]) (exp_nonneg _) ?_⟩
    rw [Pi.zero_apply, sub_zero, ← map_pow, (mem z).1 hz k, map_mul (aeval z), mul_comm]
    refine abs_mul_le (abs_aeval_le_one pr (int v pr z hz) _) ?_
    simp only [Nat.cast_pow, map_pow, map_natCast]
    grw [AlgebraicPrime.abs_p pr, inv_le_exp pr le_rfl, ← exp_nat_mul, ← exp_nat_mul, exp_le_exp, hG, ← ν₁, hD]
    apply le_of_eq; simp only [E]; push_cast; field_simp; ring

end ShtukaTheory.Gluing.Points
