import Gln.GaussianModel.LanglandsGroup.Merit.SubspaceFromEquations
import Gln.GaussianModel.LanglandsGroup.Merit.EquationTable
import Gln.GaussianModel.LanglandsGroup.LowPoint.Basic

noncomputable section

namespace LanglandsGroupTheory.SubspaceFromEquations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Integers Maass Maass.Anchored.Displacement Finset Filter Topology

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {M : Cover Θ Z} (S : Low M) {φ ψ : Z → ℝ} {α : Type} {f : α → Z → ℝ} {δ : ℝ}

theorem bump_shift (h : IsBump ψ) (u : Z) : IsBump (Z.shift u ψ) :=
  ⟨fun z => h.nonneg (z * u⁻¹), h.continuous.comp (by fun_prop), h.compact.comp_homeomorph (.mulRight u⁻¹)⟩

theorem mass_shift (u : Z) : mass (Z.shift u ψ) = mass ψ := Z.integral_shift u

theorem eq_of_shift_ne_zero {c : ℝ} (h : ∀ z, φ z ≠ 0 → Z.pos z ∈ Set.Ioo c (c + 1)) (k : ∀ z, ψ z ≠ 0 → Z.pos z ∈ Set.Ioo c (c + 1)) {s t : ℕ} {z}
    (a : Z.shift (Z.real s) φ z ≠ 0) (b : Z.shift (Z.real t) ψ z ≠ 0) : s = t := by
  have a := h _ a
  have b := k _ b
  simp only [Flow.pos_mul, Flow.pos_inv, Flow.pos_real, Set.mem_Ioo] at a b
  have : (s : ℝ) < t + 1 ∧ (t : ℝ) < s + 1 := ⟨by linarith, by linarith⟩
  norm_cast at this
  omega

theorem sup_eq_add (p : 0 ≤ φ) (q : 0 ≤ ψ) (d : ∀ z, φ z ≠ 0 → ψ z = 0) : φ ⊔ ψ = φ + ψ := by
  ext z
  by_cases e : φ z = 0
  exacts [by simpa [e] using q z, by simpa [d z e] using p z]

theorem div_inf (h : IsBump φ) (k : IsBump ψ) (d : ∀ z, φ z ≠ 0 → ψ z = 0) : S.J φ ⊓ S.J ψ = 0 := by
  have := inf_add_sup (S.J φ) (S.J ψ)
  rwa [← S.J_sup h k, sup_eq_add h.nonneg k.nonneg d, S.J_add h k, add_eq_right] at this

variable {S} {w : ℕ}

theorem rk_value (F : Low.Frame M S.𝓔 S.J w) (h : IsBump ψ) (l : mass ψ ≤ w) : w * rk (F.N ψ) = w - mass ψ := by
  simpa [F.T_width] using F.rk_N h.profile l le_rfl

theorem inf_value (F : Low.Frame M S.𝓔 S.J w) (h : ∀ a, IsBump (f a)) (d : ∀ a b z, f a z ≠ 0 → f b z ≠ 0 → a = b) {s : Finset α} (n : s.Nonempty) :
    (s.inf fun a => F.N (f a)) = F.N (∑ a ∈ s, f a) := by
  induction n using Nonempty.cons_induction with
  | singleton a => simp
  | cons a s new _ e =>
    rw [inf_cons, sum_cons, e, ← F.N_sup (h a).profile (IsBump.sum s h).profile, sup_eq_add (h a).nonneg (IsBump.sum s h).nonneg]
    exact fun z ne => (Finset.sum_apply ..).trans (sum_eq_zero fun b m => by_contra fun k => new (d _ _ _ ne k ▸ m))

variable (S) in
theorem exists_equations [HasCopies L] {A B : Type} [Finite A] [Finite B] {Ψ : A → Z → ℝ} (m : Margins S.𝓔 Ψ δ) (bump : ∀ y, IsBump (Ψ y))
    (one : ∀ y, mass (Ψ y) = 1) (δ1 : δ ≤ 1) (y₀ : A) {t : B → Fin (2 ^ m.e) → ℕ} (inj : ∀ b, (t b).Injective) :
    ∃ G T P, IsTable G T P (6 * δ) ∧ ∀ b a y, IsEquation (G b a y) (S.J (Ψ y₀)) (S.J (Z.shift (Z.real (t b a)) (Ψ y))) (1 + 3 * δ) := by
  obtain ⟨F, G, apart, sections⟩ := S.frames two_pos m.w_pos
  have N0 : (0 : ℝ) < m.N := by exact_mod_cast m.N_pos
  have w0 : (0 : ℝ) < m.w := by exact_mod_cast m.w_pos
  have b0 : 0 < mass m.β := by rw [m.mass_β]; positivity
  have Nb : m.N * mass m.β = 1 := by rw [m.mass_β]; field_simp
  have narrow : 1 + mass m.β ≤ (2 : ℕ) := by push_cast; linarith [m.mass_β_le]
  let T := F.T (1 + mass m.β)
  let N (u ψ) := F.N (Z.shift u ψ) ⊓ T
  have off (u ψ) : On G.sitesᶜ (N u ψ) := On.compl (Class.inf _ (F.on_N _) (F.on_T _)) apart.symm
  have rT : 2 * rk T = 1 + mass m.β := F.rk_T (by positivity) narrow
  have rK : 2 * rk (F.K m.β ⊓ T) = 1 := (F.rk_K m.bump_β.profile (by simp) narrow).trans (by simp)
  have rN (u) {ψ} (h : IsBump ψ) (l : mass ψ ≤ 1) : 2 * rk (N u ψ) = 1 + mass m.β - mass ψ :=
    mass_shift (ψ := ψ) u ▸ F.rk_N (bump_shift h u).profile (by rw [mass_shift]; linarith) narrow
  obtain ⟨bdl, height⟩ := F.ht_K m.fin_β (by simp) narrow
  have sec (u y) : IsSection T (F.K m.β ⊓ T) (N u (Ψ y)) (S.J (Z.shift u (m.χ y))) := by
    have e : N u (Ψ y) ⊓ (F.K m.β ⊓ T) = ⊥ := (inf_inf_distrib_right ..).symm.trans <|
      F.inf_eq (bump_shift (bump y) u).profile m.bump_β.profile (by rw [mass_shift, one]) narrow
    refine ⟨Class.inf _ (F.neutral_N _) (F.neutral_T _), eq_of_le_of_rk_le (sup_le inf_le_right inf_le_right) ?_, e,
      S.J_nonneg (bump_shift (m.bump_χ y) u), (F.vanishes m.bump_β (bump_shift (m.bump_χ y) u) (bump_shift (bump y) u) (fun σ τ p q => ?_) ?_ _).le⟩
    · have := rk_sup_add_inf (N u (Ψ y)) (F.K m.β ⊓ T)
      rw [e, rk_bot] at this
      linarith [rN u (bump y) (one y).le, one y]
    · simpa only [Flow.shift, mul_assoc] using m.composes_χ y σ _ p q
    · simp [mass_shift, one]
  choose Γ _ large values using fun y => sections (m.fin y) (by rw [one]; linarith) narrow
  have near (b) : ∃ Q : Partition L (Fin (2 ^ m.e)), Q.In (On G.sites) ∧ (∀ a, rk (Q a) = (Fintype.card (Fin (2 ^ m.e)) : ℝ)⁻¹) ∧
      ∀ y, dist (Q.mix fun a => N (Z.real (t b a)) (Ψ y)) (Γ y) ≤ 3 * (δ * mass m.β / 2) := by
    have thin (a) := bump_shift m.bump_α (Z.real (t b a))
    have short (z) (h : m.α z ≠ 0) : Z.pos z ∈ Set.Ioo (-(1 / 2)) (-(1 / 2) + 1) := by convert abs_lt.1 (m.pos_α h) using 2; norm_num
    have total : mass (∑ a, Z.shift (Z.real (t b a)) m.α) = m.w := by
      simp only [mass, Finset.sum_apply]
      rw [MeasureTheory.integral_finsetSum _ fun a _ => (thin a).profile.integrable, ← m.mass_α]
      simp [mass]
    refine (exists_near_mix (K := fun a => G.N (Z.shift (Z.real (t b a)) m.α)) (fun a => mul_left_cancel₀ w0.ne' ?_) ?_ fun _ => G.on_N _).imp
      fun Q h => ⟨h.1, h.2.1, fun y => h.2.2 (r := mass m.β / 2) (M := fun a => N (Z.real (t b a)) (m.φ y)) (fun _ => off ..) (fun _ => off ..)
        (fun a => inf_le_inf_right _ ?_) (fun a => ?_) (fun a => ?_) (fun _ => values y (m.bump_φ y).profile m.bump_α.profile (m.composes_φ y) _) ?_⟩
    · rw [rk_value G (thin a) (by rw [mass_shift]; exact m.mass_α_lt.le.trans (by exact_mod_cast m.w_pos)), mass_shift, ← m.mass_α]
      simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    · rw [inf_value G thin (fun _ _ _ h k => inj b (eq_of_shift_ne_zero short short h k)) univ_nonempty]
      simpa [total, m.w_pos.ne'] using rk_value G (.sum _ thin) total.le
    · rw [← inf_eq_right, ← F.N_sup (bump_shift (m.bump_φ y) _).profile (bump_shift (bump y) _).profile]
      exact congrArg _ (sup_eq_right.2 fun _ => m.φ_le y _)
    · linarith [rN (Z.real (t b a)) (bump y) (one y).le, one y]
    · have : mass (m.φ y) ≤ 1 := one y ▸ MeasureTheory.integral_mono (m.bump_φ y).profile.integrable (bump y).profile.integrable (m.φ_le y)
      linarith [rN (Z.real (t b a)) (m.bump_φ y) this, m.mass_φ y]
    · have r := F.rk_K (bump y).profile (by rw [one]; linarith) narrow
      have h := (F.ht_K (m.fin y) (by rw [one]; linarith) narrow).2
      rw [one, Nat.cast_ofNat, add_sub_cancel_left] at r h
      have : ht (F.K (Ψ y) ⊓ T) / m.w ≤ δ * mass m.β / 2 := (div_le_iff₀ w0).2 (by linarith [m.wide y])
      linarith [large y]
  obtain ⟨E, R, table, eq⟩ := exists_table (m := 2 * m.N) G.countable (F.neutral_T _) bdl (by push_cast; linear_combination m.N * (rT - rK) + Nb)
    (sec 1 y₀) (fun b a => sec (Z.real (t b a))) (On.compl (Class.inf _ (F.on_K _) (F.on_T _)) apart.symm) (off ..) (fun _ _ _ => off ..) near
  have gap (u y) : ddeg |S.J (Z.shift u (Ψ y)) - S.J (Z.shift u (m.χ y))| ≤ δ := by
    have h := bump_shift (bump y) u
    have k := bump_shift (m.bump_χ y) u
    rw [abs_of_nonneg (sub_nonneg.2 (S.J_mono k h fun _ => m.χ_le y _)), map_sub, S.degree_eq_mass h, S.degree_eq_mass k, mass_shift, mass_shift, one]
    linarith [m.mass_χ y]
  refine ⟨E, R, G.sites, by convert table using 1; push_cast; linear_combination -6 * δ * Nb, fun b a y => (eq b a y).of_near ?_⟩
  have g₀ := gap 1 y₀
  rw [Z.shift_one (φ := Ψ y₀)] at g₀
  have := mul_le_mul_of_nonneg_left (height.trans_le (by simpa using m.error)) N0.le
  rw [mul_left_comm _ (1 + δ), Nb] at this
  push_cast at this ⊢
  linarith [gap (Z.real (t b a)) y]

variable (S) {k : SubField L} {C ε : ℝ} {n : ℕ}

def IsHigh (P : Letters Z) (H : Hard.HardSubspace k C n ε) (a d : ℝ) : Prop :=
  ∃ (t : Fin H.R → ℕ) (X : L.Sub Unit), t.Injective ∧ Bdl X ∧ dist X H.U ≤ a ∧
    ht X + ∑ i, ∑ l, ∑ b, excessLength (S.J (Z.shift (Z.real (t i)) (P.ψ n l b))) X (H.Q.map (fun π => H.word (π i) l) (!b)) ≤ H.R * rk X + d

theorem separate (P : Letters Z) {t : α → ℕ} (inj : t.Injective) :
    Probe.Separate fun p : α × Fin n × Bool => S.J (Z.shift (Z.real (t p.1)) (P.ψ n p.2.1 p.2.2)) := by
  refine ⟨fun _ => S.J_nonneg (bump_shift (P.bump ..) _), fun p q ne => ?_⟩
  refine (congrArg ddeg (div_inf S (bump_shift (P.bump ..) _) (bump_shift (P.bump ..) _) fun z h => by_contra fun k => ne ?_)).trans (map_zero _)
  have e := inj (eq_of_shift_ne_zero (c := 0) (fun _ h => by simpa using P.pos_mem h) (fun _ h => by simpa using P.pos_mem h) h k)
  exact Prod.ext e (Prod.ext_iff.2 (P.disjoint h k (by rw [e])))

theorem isHigh [HasCopies L] {P : Letters Z} (H : Hard.HardSubspace k C n ε) (const : k ≤ constants L) (pos : 0 < n)
    (m : Margins S.𝓔 (P.word (n := n)) δ) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) : IsHigh S P H (2 * ε * m.e + C * √(6 * δ)) (C * (3 * δ) * √H.R) := by
  obtain ⟨t, inj⟩ := exists_injective_nat (Fin H.R × Fin (2 ^ m.e))
  obtain ⟨G, _, _, table, eq⟩ := exists_equations S m P.bump_word (P.mass_word · pos) δ1 default (t := fun i a => t (i, a))
    fun i => inj.comp (Prod.mk_right_injective i)
  have distinct (c : Fin H.R → Fin (2 ^ m.e)) : Function.Injective fun i => t (i, c i) := fun _ _ e => congrArg Prod.fst (inj e)
  have sum (u) (y : Fin n → Bool) : ∑ l, S.J (Z.shift u (P.ψ n l (y l))) = S.J (Z.shift u (P.word y)) := by
    rw [← S.J_sum _ fun _ => bump_shift (P.bump ..) _]
    exact congrArg _ (funext fun z => by simp [Flow.shift, P.word_apply])
  obtain ⟨c, X, h⟩ := exists_of_table H const (Δ := fun i a l b => S.J (Z.shift (Z.real (t (i, a))) (P.ψ n l b))) (δ := 3 * δ) (Fintype.card_fin _)
    table (fun c => separate S P (distinct c)) ((S.degree_eq_mass (P.bump_word default)).trans (P.mass_word _ pos))
    (fun _ _ y => by rw [sum, S.degree_eq_mass (bump_shift (P.bump_word y) _), mass_shift, P.mass_word _ pos]) (by positivity)
    fun i a y => by rw [sum]; exact eq i a y
  exact ⟨_, X, distinct c, h⟩

theorem exists_high [HasCopies L] : ∃ P : Letters Z, ∀ C, ∀ ε > 0, ∃ η > 0, ∀ᶠ n : ℕ in atTop,
    ∀ ⦃k⦄ (H : Hard.HardSubspace k C n (η / Real.log n)), k ≤ constants L → IsHigh S P H ε (ε * √(H.R / n)) := by
  obtain ⟨P, A, margins⟩ := S.moderate
  refine ⟨P, fun C ε ε0 => ?_⟩
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos ε0) (6 * |A|)
  have root (c : ℝ) : ∀ᶠ n : ℕ in atTop, c * √(n : ℝ)⁻¹ < ε / 2 :=
    (tendsto_inv_atTop_nhds_zero_nat.sqrt.const_mul c).eventually_lt_const (by simpa)
  refine ⟨η, η0, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1, root (C * √6), root (C * 3)]
    with n pos (log : 1 ≤ Real.log n) h₁ h₂ k H const
  have δ0 : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  obtain ⟨m, few⟩ := margins n pos _ ⟨δ0, Nat.cast_inv_le_one n⟩
  obtain ⟨t, X, inj, x, near, high⟩ := isHigh S H const pos m δ0.le (Nat.cast_inv_le_one n)
  refine ⟨t, X, inj, x, near.trans ?_, high.trans ?_⟩
  · rw [div_inv_eq_mul, Real.log_mul (by positivity) (by positivity)] at few
    have : (m.e : ℝ) ≤ |A| * (3 * Real.log n) := few.trans (mul_le_mul (le_abs_self A) (by linarith) (by positivity) (abs_nonneg A))
    have e : 2 * (η / Real.log n) * (|A| * (3 * Real.log n)) = 6 * |A| * η := by field_simp; ring
    grw [this, e, Real.sqrt_mul (by norm_num)]
    linarith
  · rw [div_eq_mul_inv (H.R : ℝ), Real.sqrt_mul' _ δ0.le]
    nth_rw 1 [← Real.mul_self_sqrt δ0.le]
    have := mul_le_mul_of_nonneg_right (h₂.trans (half_lt_self ε0)).le (show 0 ≤ √(H.R : ℝ) * √(n : ℝ)⁻¹ by positivity)
    linarith

end LanglandsGroupTheory.SubspaceFromEquations
