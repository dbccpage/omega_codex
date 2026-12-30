import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.GaussResidues

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Finset

theorem discrete_concave {g : ℕ → ℝ} {M k : ℕ} (h : ∀ k, k + 2 ≤ M → g k + g (k + 2) ≤ 2 * g (k + 1)) (l : k ≤ M) :
    (M - k) * g 0 + k * g M ≤ M * g k := by
  have a : ∀ n, n < M → g 0 + n * g (n + 1) ≤ (n + 1) * g n := fun n => by
    induction n with
    | zero => simp
    | succ n i => intro l; push_cast; nlinarith [i (by omega), h n l, n.cast_nonneg (α := ℝ)]
  clear h
  induction M, l using Nat.le_induction with
  | base => simp
  | succ n l i =>
    obtain rfl | p := n.eq_zero_or_pos
    · simp [Nat.le_zero.1 l]
    have p : (0 : ℝ) < n := mod_cast p
    refine le_of_mul_le_mul_left ?_ p
    push_cast; nlinarith [i fun j l => a j (by omega), a n (by omega), k.cast_nonneg (α := ℝ)]

variable [SteinbergRankThree.Datum] {T : Set Cl} {f : ℝ → Cl → ℝ} {π a b : Cl}

def Steps (π : Cl) (T : Set Cl) (f : ℝ → Cl → ℝ) : Prop := ∀ {ι : Type} (s : Finset ι) (α : ι → Cl) (a b x : Cl) (θ θ' B' : ℝ) (θs B : ι → ℝ),
  ‖x‖ ≤ 1 → (∀ i ∈ s, ‖x - α i‖ = 1 ∧ 0 ≤ θs i) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖α i - α j‖ = 1) → 0 ≤ θ' → (#s + 1) * θ = θ' + ∑ i ∈ s, θs i →
  (∀ t, ‖t‖ < ‖π‖⁻¹ → (∀ i ∈ s, ‖π‖ < ‖t - α i‖) → a + b * t ∈ T) → (∀ᶠ t in gaussPoint, a + b * (t / π) ∈ {y ∈ T | B' ≤ f θ' y}) →
  (∀ i ∈ s, ∀ᶠ t in gaussPoint, a + b * (α i + π * t) ∈ {y ∈ T | B i ≤ f (θs i) y}) → B' + ∑ i ∈ s, B i ≤ (#s + 1) * f θ (a + b * x)

theorem steps_of (n : π ≠ 0) (l : ‖π‖ < 1) (h : ∀ a b S, IsStar {t | a + b * t ∈ T} S π → AboveEnds (fun θ t => f θ (a + b * t)) S π) : Steps π T f := by
  classical
  intro ι s α a b x θ θ' B' θs B hx u ap p e inn far near
  have inj : Set.InjOn (α · - x) s := fun i m j m' e => by_contra fun n => by simpa [sub_left_injective e] using ap i m j m' n
  have ex (g : ι → ℝ) : ∃ g' : Cl → ℝ, ∀ i ∈ s, g' (α i - x) = g i :=
    ⟨Function.extend (fun i : s => α i - x) (g ·) 0, fun i m => inj.injective.extend_apply _ _ ⟨i, m⟩⟩
  obtain ⟨⟨θ₁, e₁⟩, B₁, e₂⟩ := And.intro (ex θs) (ex B)
  have far : ∀ᶠ t in gaussPoint, a + b * x + b * (t / π) ∈ {y ∈ T | B' ≤ f θ' y} :=
    ((tendsto_shift (a := π * x) (by grw [norm_mul, hx, l, mul_one])).eventually far).mono fun t h => by convert h using 1; field_simp; ring
  have eq (i t) : a + b * x + b * (α i - x + π * t) = a + b * (α i + π * t) := by ring
  have := h (a + b * x) b (s.image (α · - x)) ⟨n, l, forall_mem_image.2 fun i m => (norm_sub_rev ..).trans (u i m).1,
    forall_mem_image.2 fun i m => forall_mem_image.2 fun j m' n => by simpa using ap i m j m' (by grind), fun t h k => ?_, far.mono fun _ h => h.1,
    forall_mem_image.2 fun i m => (near i m).mono fun t h => by simpa only [Set.mem_ofPred, eq] using h.1⟩ θ θ' B' θ₁ B₁ p
    (forall_mem_image.2 fun i m => e₁ i m ▸ (u i m).2) (by rwa [card_image_of_injOn inj, sum_image inj, sum_congr rfl e₁]) (far.mono fun _ h => h.2)
    (forall_mem_image.2 fun i m => (near i m).mono fun t h => by simpa only [eq, e₁ i m, e₂ i m] using h.2)
  · simpa [card_image_of_injOn inj, sum_image inj, sum_congr rfl e₂] using this
  · rw [Set.mem_ofPred, add_assoc, ← mul_add]
    exact inn _ (ultrametric_norm_add_lt₈ (hx.trans_lt ((one_lt_inv₀ (norm_pos_iff.2 n)).2 l)) h) fun i m => (k _ (mem_image_of_mem _ m)).trans_eq (by congr 1; ring)

theorem Steps.chain (h : Steps π T f) (n : π ≠ 0) (l : ‖π‖ < 1) (pos : ∀ t ∈ T, ∀ θ ≥ 0, 0 ≤ f θ t) {M k : ℕ} {θ θ' A B : ℝ} (p : 0 ≤ θ) (p' : 0 ≤ θ')
    (inn : ∀ t, ‖π‖ ^ M < ‖t‖ → ‖t‖ < 1 → a + b * t ∈ T) (far : ∀ᶠ t in gaussPoint, a + b * t ∈ {y ∈ T | A ≤ f θ y})
    (near : ∀ᶠ t in gaussPoint, a + b * (π ^ M * t) ∈ {y ∈ T | B ≤ f θ' y}) (k₀ : 0 < k) (k₁ : k < M) {x : Cl} (u : ‖x‖ = 1) :
    a + b * (π ^ k * x) ∈ {y ∈ T | A + k / M * (B - A) ≤ f (θ + k / M * (θ' - θ)) y} := by
  have q := norm_pos_iff.2 n
  have M₀ : M ≠ 0 := by omega
  let d (k : ℕ) := θ + k / M * (θ' - θ)
  have dp {k} (l : k ≤ M) : 0 ≤ d k := by
    have : (k / M : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast l) (by simp)
    have : 0 ≤ (k / M : ℝ) := by positivity
    simp only [d]; nlinarith
  have mem {k x} (k₀ : k ≠ 0) (k₁ : k < M) (u : ‖x‖ = 1) : a + b * (π ^ k * x) ∈ T :=
    inn _ (by simpa [u] using pow_lt_pow_right_of_lt_one₀ q l k₁) (by simpa [u] using pow_lt_one₀ q.le l k₀)
  let g (k : ℕ) := if k = 0 then A else if k = M then B else ⨅ x : {x : Cl // ‖x‖ = 1}, f (d k) (a + b * (π ^ k * x))
  have le {k x} (k₀ : k ≠ 0) (k₁ : k < M) (u : ‖x‖ = 1) : g k ≤ f (d k) (a + b * (π ^ k * x)) := by
    simp only [g, k₀, k₁.ne, ite_false]
    exact ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun x => pos _ (mem k₀ k₁ x.2) _ (dp k₁.le)⟩ ⟨x, u⟩ le_rfl
  have ev {k} (k₁ : k ≤ M) : ∀ᶠ t in gaussPoint, a + b * (π ^ k * t) ∈ {y ∈ T | g k ≤ f (d k) y} := by
    obtain rfl | k₀ := eq_or_ne k 0
    · simpa [g, d] using far
    obtain rfl | k₁ := k₁.eq_or_lt
    · simpa [g, d, k₀] using near
    exact gauss_norm.mono fun t u => ⟨mem k₀ k₁ u, le k₀ k₁ u⟩
  have : Nonempty {x : Cl // ‖x‖ = 1} := ⟨x, u⟩
  have c := discrete_concave (g := g) (fun k k₁ => ?_) k₁.le
  · refine ⟨mem k₀.ne' k₁ u, le_trans ?_ (le k₀.ne' k₁ u)⟩
    rw [show g 0 = A from rfl, show g M = B by simp [g, M₀]] at c
    field_simp; linarith
  rw [← div_le_iff₀' two_pos]
  refine le_trans (le_ciInf fun x => ?_) ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)) : g (k + 1) = _).ge
  have := h {()} (fun _ => 0) a (b * π ^ (k + 1)) x (d (k + 1)) (d k) (g k) (fun _ => d (k + 2)) (fun _ => g (k + 2)) x.2.le
    (by simp [x.2, dp k₁]) (by simp) (dp (by omega)) (by simp [d]; ring) (fun t t₁ t₀ => ?_)
    ((ev (k := k) (by omega)).mono fun t h => by convert h using 1; field_simp; ring) fun _ _ => (ev k₁).mono fun t h => by convert h using 1; ring
  · simp only [sum_singleton, card_singleton, Nat.cast_one, mul_assoc] at this; linarith
  have t₀ : ‖π‖ < ‖t‖ := by simpa using t₀
  rw [mul_assoc]; apply inn <;> rw [norm_mul, norm_pow]
  · exact (pow_le_pow_of_le_one q.le l.le k₁).trans_lt (by rw [pow_succ]; gcongr)
  · exact (mul_lt_mul_of_pos_left t₁ (by positivity)).trans_le (by rw [pow_succ, mul_inv_cancel_right₀ q.ne']; exact pow_le_one₀ q.le l.le)

theorem IsStar.one_lt {S} (s : IsStar T S π) : 1 < ‖π‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 s.ne)).2 s.lt

theorem IsStar.mem_of_lt {S} (s : IsStar T S π) (t) (l : ‖t‖ < 1) : t ∈ T :=
  s.inner t (l.trans s.one_lt) fun a m => by rw [norm_sub_rev, ultrametric_norm_sub_eq (s.unit a m ▸ l), s.unit a m]; exact s.lt

theorem Steps.aboveEnds (h : Steps π T f) (pos : ∀ t ∈ T, ∀ θ ≥ 0, 0 ≤ f θ t) {M : ℕ} {S} (s : IsStar T S (π ^ (M + 2))) : AboveEnds f S (π ^ (M + 2)) := by
  intro θ θ' B' θs B p' ps e far near
  have n : π ≠ 0 := by simpa using s.ne
  have q := norm_pos_iff.2 n
  have l : ‖π‖ < 1 := (pow_lt_one_iff_of_nonneg q.le (by omega)).1 (norm_pow π _ ▸ s.lt)
  have p : 0 ≤ θ := nonneg_of_mul_nonneg_right (e ▸ add_nonneg p' (sum_nonneg ps)) (by positivity)
  let N := {x : Cl // ‖x‖ ≤ 1 ∧ ∀ a ∈ S, ‖x - a‖ = 1}
  let o : N := ⟨0, by simpa using s.unit⟩
  have : Nonempty N := ⟨o⟩
  have mem (x : N) : x.1 ∈ T := s.inner _ (x.2.1.trans_lt s.one_lt) fun a m => s.lt.trans_eq (x.2.2 a m).symm
  let A := ⨅ x : N, f θ x
  have le (x : N) : A ≤ f θ x := ciInf_le ⟨0, Set.forall_mem_range.2 fun x => pos _ (mem x) _ p⟩ x
  have ev : ∀ᶠ t in gaussPoint, t ∈ {y ∈ T | A ≤ f θ y} := by
    filter_upwards [gauss_norm, S.eventually_all.2 fun a m => gauss_sub (s.unit a m).le] with t u k using ⟨mem ⟨t, u.le, k⟩, le ⟨t, u.le, k⟩⟩
  obtain ⟨w, ew⟩ : ∃ w : ℝ, w = (1 : ℕ) / (M + 2 : ℕ) := ⟨_, rfl⟩
  have w₀ : 0 < w := by rw [ew]; positivity
  have w₁ : w ≤ 1 := ew ▸ div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
  have ew' : ((M + 1 : ℕ) / (M + 2 : ℕ) : ℝ) = 1 - w := by rw [ew]; push_cast; field_simp; ring
  have E : (0 : ℝ) < #S + 1 := by positivity
  have key : ((#S + 1) * A * (1 - w) + w * (B' + ∑ a ∈ S, B a)) / (#S + 1) ≤ A := le_ciInf fun x => by
    have := h S id 0 1 x θ (θ' + (1 - w) * (θ - θ')) (B' + (1 - w) * (A - B')) (fun a => θ + w * (θs a - θ)) (fun a => A + w * (B a - A)) x.2.1
      (fun a m => ⟨x.2.2 a m, by nlinarith [ps a m]⟩) s.apart (by nlinarith) ?_ (fun t t₁ t₀ => ?_) ?_ fun a m => ?_
    · simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, zero_add, one_mul] at this
      rw [div_le_iff₀ E]; linarith
    · simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]; linear_combination w * e
    · have : ‖π ^ (M + 2)‖ ≤ ‖π‖ := norm_pow π _ ▸ pow_le_of_le_one q.le l.le (by omega)
      simpa using s.inner t (t₁.trans_le (by gcongr; exact norm_pos_iff.2 s.ne)) fun a m => this.trans_lt (t₀ a m)
    · filter_upwards [gauss_norm] with t u
      have := h.chain (a := 0) (b := (π ^ (M + 2))⁻¹) n l pos (M := M + 2) (k := M + 1) (A := B') (B := A) p' p (fun t t₀ t₁ => ?_)
        (by simpa [inv_mul_eq_div] using s.far.and far) (by simpa [n] using ev) (by omega) (by omega) u
      · rwa [ew', show (π ^ (M + 2))⁻¹ * (π ^ (M + 1) * t) = 1 * (t / π) by field_simp; ring] at this
      have g : 1 < ‖(π ^ (M + 2))⁻¹ * t‖ := by simpa [one_lt_inv_mul₀ (pow_pos q _)]
      rw [zero_add]
      exact s.inner _ (by rw [norm_mul, norm_inv]; exact mul_lt_of_lt_one_right (one_pos.trans s.one_lt) t₁) fun a m => by
        rw [ultrametric_norm_sub_eq (s.unit a m ▸ g)]; exact s.lt.trans g
    · filter_upwards [gauss_norm] with t u
      have := h.chain (a := a) (b := 1) n l pos (M := M + 2) (k := 1) (A := A) (B := B a) p (ps a m) (fun t t₀ t₁ => ?_)
        ((tendsto_affine (s.unit a m).le norm_one).eventually ev) (by simpa using (s.near a m).and (near a m)) (by omega) (by omega) u
      · rw [← ew] at this; simpa using this
      rw [one_mul]
      refine s.inner _ ((ultrametric_norm_add_le₇ (s.unit a m).le t₁.le).trans_lt s.one_lt) fun b m' => ?_
      obtain rfl | d := eq_or_ne a b
      · simpa
      · have := s.apart a m b m' d
        rw [add_sub_right_comm, ultrametric_norm_add_eq (this ▸ t₁), this]; exact s.lt
  rw [div_le_iff₀ E] at key
  grw [← show A ≤ f θ 0 from le o]
  exact le_of_mul_le_mul_left (by linarith) w₀

end SteinbergForms.Length
