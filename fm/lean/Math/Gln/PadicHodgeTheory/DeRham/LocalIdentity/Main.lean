import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Identity
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Approximation

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

set_option maxHeartbeats 800000 in
open LocalMainAux Finset WittVector Matrix in
variable (p) in
theorem localIdentity : LocalIdentity p := by
  intro d _ _ ρ cont hρ C₀
  obtain ⟨P, Δ, b, hΔ, hP, H⟩ := exists_identity cont hρ (Fintype.card d * C₀ + 1)
  obtain ⟨c, hc⟩ := exists_chain_t (p := p)
  obtain ⟨N, hN⟩ : ∃ N, N = P + C₀ + 2 * b + 3 * P + 1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (c * P + b) + P * N + 3 * P + (P + C₀) + 2 := ⟨_, rfl⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨P, Δ, (L : ℝ)⁻¹, hP, hΔ, inv_pos.2 L0, fun ε pos le => ?_⟩
  obtain ⟨K₀, hK₀⟩ := exists_large pos
  refine ⟨K₀ + 1, fun K i hK hi σ hσ => ?_⟩
  have big : K + 1 ≤ 2 ^ (i / 2) := hi ▸ hK₀ K (by omega)
  have i1 : 1 ≤ i := by
    by_contra h
    rw [show i / 2 = 0 by omega] at big
    omega
  have hLi : L * i ≤ K := by
    have h₁ : (i : ℝ) ≤ ε * K := hi ▸ Nat.floor_le (by positivity)
    have h₂ : (i : ℝ) ≤ (L : ℝ)⁻¹ * K := h₁.trans (by gcongr)
    rw [le_inv_mul_iff₀ L0] at h₂
    exact_mod_cast h₂
  obtain ⟨n, hn⟩ : ∃ n, n = N * i := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = c * i * P + b * i := ⟨_, rfl⟩
  have Pi : P ≤ P * i := Nat.le_mul_of_pos_right P i1
  have n₁ : n = (P + C₀) * i + 2 * (b * i) + 3 * (P * i) + i := by rw [hn, hN]; ring
  have n₂ : 2 * B + P * n + 3 * (P * i) + (P + C₀) * i + 2 * i ≤ K := by
    refine le_trans (le_of_eq ?_) hLi
    rw [hn, hL, hB]; ring
  have n₃ : P * (n + i) = P * n + P * i := by ring
  have n₄ : P * (i + 1) = P * i + P := by ring
  have n₅ : n * (P + 1) = P * n + n := by ring
  obtain ⟨m₁, hm₁⟩ : ∃ m, K = (P + C₀) * i + (m + B) := ⟨K - (P + C₀) * i - B, by omega⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m, K = P * (n + i) + (m + B + P * (i + 1)) := ⟨K - P * (n + i) - B - P * (i + 1), by omega⟩
  have e₁ : K - (P + C₀) * i = m₁ + B := by omega
  have e₂ : K - P * (n + i) = m₂ + B + P * (i + 1) := by omega
  have f₀ : 3 * i / 2 ≤ K := by omega
  have f₁ : b * i ≤ m₁ ∧ b * i ≤ m₂ ∧ c * i * P ≤ B ∧ b * i ≤ 3 * K ∧ b * i ≤ n ∧ i ≤ 3 * i := by omega
  have f₂ : 1 ≤ n ∧ P * (n + i) ≤ K ∧ (P + C₀) * i ≤ K ∧ K + (b * i + b * i) ≤ m₁ + B + n ∧
      K + b * i ≤ m₂ + B + n * (P + 1) := by omega
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := f₁
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := f₂
  clear n₁ n₂ n₃ n₄ n₅ hm₁ hm₂ hn hL hN hLi Pi hK hK₀
  obtain ⟨Y, Q, u, w, R, k, v, hR, hv, QY, hYQ, huw, id⟩ := H i i1
  obtain ⟨t, ti, ht⟩ := hc (3 * i) i i1
  have hta : ∀ a, IsChain (3 * i) ((p : ℝ) ^ (c * i * P)) fun m => t m ^ min a P := fun a =>
    chain_mono (chain_pow ht _) (by rw [← pow_mul]; exact p_pow_le (Nat.mul_le_mul_left _ (min_le_right ..)))
  have p0 : (0 : ℝ) ≤ (p : ℝ) ^ (b * i) := (pow_pos p_pos _).le
  obtain ⟨S, hS⟩ : ∃ S, S = ainfToRobbaInterval p σ := ⟨_, rfl⟩
  have tr : ∀ {N N' : ℕ} {z : ℕ → ExtendedRobbaInterval p}, IsChain (3 * i) ((p : ℝ) ^ N) z → N ≤ N' →
      ∃ x, IsSmall x ∧ IsApproximationInRobba K x ((p : ExtendedRobbaInterval p) ^ N' * S * z i) := fun h le => by
    rw [hS, hσ]; exact trunc big h le
  have x₁ : ∀ a e e', ∃ x, IsSmall x ∧ IsApproximationInRobba K x ((((p : ExtendedRobbaInterval p) ^ B * S) • tI p ^ min a P • Y i) e e') := by
    intro a e e'
    have := tr (N := B) (chain_mono (chain_mul (hta a) (hYQ e e').1) (by rw [hB, pow_add])) le_rfl
    rwa [ti] at this
  have x₂ : ∀ a, ∃ x, IsSmall x ∧ IsApproximationInRobba K x ((p : ExtendedRobbaInterval p) ^ B * S * tI p ^ min a P) := by
    intro a
    have := tr (hta a) (g₃)
    rwa [ti] at this
  have x₃ : ∀ (a : ℕ) e e', ∃ x, IsSmall x ∧ IsApproximationInRobba K x ((p : ExtendedRobbaInterval p) ^ m₁ * S * if a = 0 then Q i e e' else 0) := by
    intro a e e'
    split_ifs
    · exact tr (hYQ e e').2 (by assumption)
    · exact tr (chain_zero p0) (by assumption)
  have x₄ : ∀ (a : ℕ) e e', ∃ x, IsSmall x ∧
      IsApproximationInRobba K x ((p : ExtendedRobbaInterval p) ^ m₁ * S * if a = 0 then (1 : Matrix d d (ExtendedRobbaInterval p)) e e' else 0) := by
    intro a e e'
    rw [Matrix.one_apply]
    split_ifs
    · exact tr (N := 0) (chain_mono chain_one (pow_zero _).ge) (Nat.zero_le _)
    · exact tr (chain_zero p0) (by assumption)
    · exact tr (chain_zero p0) (by assumption)
  have x₅ : ∀ a e, ∃ x, IsSmall x ∧ IsApproximationInRobba K x ((p : ExtendedRobbaInterval p) ^ m₂ * S * u a i e) := fun a e => tr (huw a e).1 (by assumption)
  have x₆ : ∀ a e, ∃ x, IsSmall x ∧ IsApproximationInRobba K x ((p : ExtendedRobbaInterval p) ^ m₂ * S * w a i e) := fun a e => tr (huw a e).2 (by assumption)
  choose Ψ sΨ aΨ using x₁
  choose s ss as using x₂
  choose h₁ sh₁ ah₁ using x₃
  choose r₁ sr₁ ar₁ using x₄
  choose h₂ sh₂ ah₂ using x₅
  choose r₂ sr₂ ar₂ using x₆
  have nS : ‖S‖ ≤ 1 := hS ▸ norm_toInterval_le_one σ
  have nt : ∀ a, ‖tI p ^ min a P‖ ≤ (p : ℝ) ^ (c * i * P) := fun a => ti ▸ (hta a).le i (by assumption)
  have nY : ‖Y i‖ ≤ (p : ℝ) ^ (b * i) := (mat_norm_le_iff p0).2 fun e e' => (hYQ e e').1.le i (by assumption)
  have nQ : ‖Q i‖ ≤ (p : ℝ) ^ (b * i) := (mat_norm_le_iff p0).2 fun e e' => (hYQ e e').2.le i (by assumption)
  have aΨ' : ∀ g a e e', IsApproximationInRobba K (twistedActionAinf ρ g (Matrix.of (Ψ a)) e e')
      ((p : ExtendedRobbaInterval p) ^ B * g • S * DeRhamLocal.star ρ g (tI p ^ min a P • Y i) e e') := by
    intro g a e e'
    have := IsApproximationInRobba.star (ρ := ρ) (Ψ := Matrix.of (Ψ a)) (aΨ a) g e e'
    rwa [star_smul_apply, smul_mul', smul_p_pow] at this
  have as' : ∀ g a, IsApproximationInRobba K (galoisAinf g (s a)) ((p : ExtendedRobbaInterval p) ^ B * g • S * g • tI p ^ min a P) := by
    intro g a
    have := (as a).gal g
    rwa [smul_mul', smul_mul', smul_p_pow] at this
  refine ⟨n, v, k, R, fun a => Matrix.of (Ψ a), s,
    fun a => Matrix.of fun o e' => o.elim (h₂ a e') fun e => h₁ a e e',
    fun a => Matrix.of fun o e' => o.elim (r₂ a e') fun e => r₁ a e e',
    k₁, k₂, k₃, hR, hv, fun a => ⟨sΨ a, ss a, ?_⟩, fun g hg a => ?_, fun g hg A A' hA hA' => ?_⟩
  · rintro (_ | e) e'
    · exact ⟨sh₂ a e', sr₂ a e'⟩
    · exact ⟨sh₁ a e e', sr₁ a e e'⟩
  · have near : ‖res p (g • S - S)‖ ≤ 𝐪 ^ K := by
      rw [hS, hσ]; exact norm_gal_sigma (by assumption) hg
    have dt : ‖g • tI p ^ min a P - tI p ^ min a P‖ ≤ 𝐪 ^ (3 * K) * (p : ℝ) ^ (c * i * P) :=
      (norm_gal_t_pow g (hg.trans (q_pow_le_one _)) _).trans
        (mul_le_mul hg (nt a) (norm_nonneg _) (pow_pos q_pos _).le)
    have gt : ‖g • tI p ^ min a P‖ ≤ (p : ℝ) ^ (c * i * P) := (norm_smul_I g _).trans_le (nt a)
    refine ⟨fun e e' => ((aΨ' g a e e').sub (aΨ a e e')).mem_res ?_, ((as' g a).sub (as a)).mem_res ?_⟩
    · have gY : ‖DeRhamLocal.star ρ g (Y i) e e'‖ ≤ (p : ℝ) ^ (b * i) :=
        (mat_norm_entry_le _ e e').trans ((DeRhamLocal.norm_star g _).trans_le nY)
      have dY : ‖DeRhamLocal.star ρ g (Y i) e e' - Y i e e'‖ ≤ 𝐪 ^ (3 * K) * (p : ℝ) ^ (b * i) :=
        (mat_norm_entry_le (DeRhamLocal.star ρ g (Y i) - Y i) e e').trans
          ((id g (hg.trans (q_pow_le (by assumption)))).1.trans (mul_le_mul_of_nonneg_right hg p0))
      rw [star_smul_apply]
      refine inv_aux (Z := tI p ^ min a P * Y i e e') nS near ((mul_le gt gY).trans_eq (by rw [hB, pow_add])) ?_
      rw [show g • tI p ^ min a P * DeRhamLocal.star ρ g (Y i) e e' - tI p ^ min a P * Y i e e' =
        (g • tI p ^ min a P - tI p ^ min a P) * DeRhamLocal.star ρ g (Y i) e e' +
          tI p ^ min a P * (DeRhamLocal.star ρ g (Y i) e e' - Y i e e') by ring]
      exact ultra_add ((mul_le dt gY).trans_eq (by rw [hB, pow_add]; ring))
        ((mul_le (nt a) dY).trans_eq (by rw [hB, pow_add]; ring))
    · exact inv_aux nS near (gt.trans (p_pow_le (by assumption)))
        (dt.trans (mul_le_mul_of_nonneg_left (p_pow_le (by assumption)) (pow_pos q_pos _).le))
  · obtain ⟨id₁, id₂⟩ := id g (hg.trans (q_pow_le (by assumption)))
    have ngS : ‖g • S‖ ≤ 1 := (norm_smul_I g S).trans_le nS
    have gS : ainfToRobbaInterval p (galoisAinf g σ) = g • S := by rw [hS, smul_toInterval]
    have mn : ∀ a ∈ range (P + 1), min a P = a := fun a ha => min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 ha))
    rw [e₁, e₂]
    refine ⟨fun e e' => ?_, fun e => ?_⟩
    · have a₀ : IsApproximationInRobba K ((p : Ainf p) ^ (m₁ + B) * σ * galoisAinf g σ * (1 : Matrix d d (Ainf p)) e e')
          ((p : ExtendedRobbaInterval p) ^ (m₁ + B) * S * g • S * (1 : Matrix d d (ExtendedRobbaInterval p)) e e') := by
        have := IsApproximationInRobba.refl K ((p : Ainf p) ^ (m₁ + B) * σ * galoisAinf g σ * (1 : Matrix d d (Ainf p)) e e')
        rw [map_mul, map_mul, map_mul, map_pow, map_natCast, gS, ← hS] at this
        convert this using 2
        simp only [Matrix.one_apply]
        split_ifs <;> simp
      have a₁ : IsApproximationInRobba K (A (some e) e') ((p : ExtendedRobbaInterval p) ^ (m₁ + B) * S * g • S * (Q i * DeRhamLocal.star ρ g (Y i)) e e') := by
        have := IsApproximationInRobba.sum (range (P + 1)) fun a _ => IsApproximationInRobba.sum univ fun f _ => (ah₁ a e f).mul (aΨ' g a f e')
        rw [sum_eq_single 0 (f := fun a => ∑ f, ((p : ExtendedRobbaInterval p) ^ m₁ * S * if a = 0 then Q i e f else 0) * _)
          (fun a _ ha => by simp [ha]) (by simp)] at this
        convert this using 1
        · rw [hA, Matrix.sum_apply]; rfl
        · rw [Matrix.mul_apply, mul_sum]
          refine sum_congr rfl fun f _ => ?_
          rw [if_pos rfl, Nat.zero_min, pow_zero, one_smul]; ring
      have a₂ : IsApproximationInRobba K (A' (some e) e') ((p : ExtendedRobbaInterval p) ^ (m₁ + B) * S * g • S * (1 : Matrix d d (ExtendedRobbaInterval p)) e e') := by
        have := IsApproximationInRobba.sum (range (P + 1)) fun a _ => (as' g a).mul (ar₁ a e e')
        rw [sum_eq_single 0 (f := fun a => _ * ((p : ExtendedRobbaInterval p) ^ m₁ * S * if a = 0 then _ else 0))
          (fun a _ ha => by simp [ha]) (by simp)] at this
        convert this using 1
        · rw [hA', Matrix.sum_apply]; rfl
        · rw [if_pos rfl, Nat.zero_min, pow_zero, smul_one]; ring
      refine ⟨(a₁.sub a₀).mem ?_, (a₂.sub a₀).mem ?_⟩
      · rw [← mul_sub, ← Matrix.sub_apply, ← QY, ← Matrix.mul_sub]
        refine small_aux (n := n) (l := b * i + b * i) nS ngS ((mat_norm_entry_le _ e e').trans ?_) (by assumption)
        exact (mul_le nQ (id₁.trans (mul_le_mul_of_nonneg_right hg p0))).trans_eq (by rw [pow_add]; ring)
      · rw [sub_self, norm_zero]; exact (pow_pos q_pos _).le
    · obtain ⟨F, hF⟩ : ∃ F, F = ∏ j ∈ range (i + 1), ((p : Ainf p) - teichmuller p (pF p ^ p ^ j)) ^ P := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = zW p ((chi p g : ℤ_[p]) - 1) := ⟨_, rfl⟩
      have a₀ : IsApproximationInRobba K ((p : Ainf p) ^ (m₂ + B) * σ * galoisAinf g σ * (y ^ P * (F * XiProduct p P Δ i * R e)))
          ((p : ExtendedRobbaInterval p) ^ (m₂ + B) * S * g • S * cyclotomicCharSubOne g ^ P • ainfToRobbaInterval p (F * XiProduct p P Δ i * R e)) := by
        have := IsApproximationInRobba.refl K ((p : Ainf p) ^ (m₂ + B) * σ * galoisAinf g σ * (y ^ P * (F * XiProduct p P Δ i * R e)))
        rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, gS, ← hS] at this
        convert this using 2
        rw [hy, jI_zW_eq_algebraMap, Algebra.smul_def, map_pow]; rfl
      have a₁ : IsApproximationInRobba K (A none e) ((p : ExtendedRobbaInterval p) ^ (m₂ + B) * S * g • S *
          ∑ a ∈ range (P + 1), (u a i ᵥ* DeRhamLocal.star ρ g (tI p ^ a • Y i)) e) := by
        have := IsApproximationInRobba.sum (range (P + 1)) fun a _ => IsApproximationInRobba.sum univ fun f _ => (ah₂ a f).mul (aΨ' g a f e)
        convert this using 1
        · rw [hA, Matrix.sum_apply]; rfl
        · rw [mul_sum]
          refine sum_congr rfl fun a ha => ?_
          rw [mn a ha, vecMul, dotProduct, mul_sum]
          exact sum_congr rfl fun f _ => by ring
      have a₂ : IsApproximationInRobba K (A' none e) ((p : ExtendedRobbaInterval p) ^ (m₂ + B) * S * g • S *
          ∑ a ∈ range (P + 1), (g • tI p ^ a) * w a i e) := by
        have := IsApproximationInRobba.sum (range (P + 1)) fun a _ => (as' g a).mul (ar₂ a e)
        convert this using 1
        · rw [hA', Matrix.sum_apply]; rfl
        · rw [mul_sum]
          refine sum_congr rfl fun a ha => ?_
          rw [mn a ha]; ring
      have m₀ := ((a₁.sub a₂).sub a₀).mem (by
        rw [← mul_sub, ← mul_sub, hF]
        refine small_aux (n := n * (P + 1)) (l := b * i) nS ngS ((id₂ e).trans ?_) (by assumption)
        rw [pow_mul 𝐪]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hg _) p0)
      have m₁ := (modulus p K).mul_mem_left ((p : Ainf p) ^ (m₂ + B) * σ * galoisAinf g σ * y ^ P * XiProduct p P Δ i * R e)
        (prod_sub_mem K P i)
      rw [← hF] at m₁
      rw [← hy]
      convert (modulus p K).add_mem m₀ m₁ using 1
      rw [pow_add _ (m₂ + B)]
      generalize (p : Ainf p) ^ (m₂ + B) = α
      generalize (p : Ainf p) ^ (P * (i + 1)) = β
      ring

end DeRhamLocal
