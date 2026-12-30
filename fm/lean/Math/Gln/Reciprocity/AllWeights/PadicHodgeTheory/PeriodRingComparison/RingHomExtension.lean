import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

open Polynomial TensorProduct

namespace ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime

section
variable {A O T : Type} [CommRing A] [CommRing O] [CommRing T] {p : ℕ}

theorem cancel (tf : ∀ x : T, p * x = 0 → x = 0) {l k : ℕ} {x : T} (h : (p : T) ^ (l + k) ∣ p ^ l * x) : (p : T) ^ k ∣ x := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    obtain ⟨c, hc⟩ := h
    exact ih ⟨c, sub_eq_zero.1 (tf _ (by linear_combination hc))⟩

theorem near_mul {l l' k : ℕ} {y y' a a' : T} (h : (p : T) ^ (l + k) ∣ p ^ l * y - a) (h' : (p : T) ^ (l' + k) ∣ p ^ l' * y' - a') :
    (p : T) ^ (l + l' + k) ∣ p ^ (l + l') * (y * y') - a * a' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  obtain rfl : a = p ^ l * y - p ^ (l + k) * c := by linear_combination -hc
  obtain rfl : a' = p ^ l' * y' - p ^ (l' + k) * c' := by linear_combination -hc'
  exact ⟨y * c' + y' * c - p ^ k * c * c', by ring⟩

theorem near_add {l l' k : ℕ} {y y' a a' : T} (h : (p : T) ^ (l + k) ∣ p ^ l * y - a) (h' : (p : T) ^ (l' + k) ∣ p ^ l' * y' - a') :
    (p : T) ^ (l + l' + k) ∣ p ^ (l + l') * (y + y') - (p ^ l' * a + p ^ l * a') := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', by linear_combination (p : T) ^ l' * hc + (p : T) ^ l * hc'⟩

variable (tf : ∀ x : T, p * x = 0 → x = 0) (haus : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0) {j : A →+* O}
  (dense : ∀ y k, ∃ l a, (p : O) ^ (l + k) ∣ p ^ l * y - j a)
include tf haus dense

theorem ext {F G : O →+* T} (h : ∀ a, F (j a) = G (j a)) (y : O) : F y = G y := by
  refine sub_eq_zero.1 (haus _ fun k => ?_)
  obtain ⟨l, a, near⟩ := dense y k
  have h₁ := _root_.map_dvd F near
  have h₂ := _root_.map_dvd G near
  simp only [map_pow, map_natCast, map_sub, map_mul, h] at h₁ h₂
  exact cancel tf (l := l) (by convert dvd_sub h₁ h₂ using 1; ring)

theorem exists_extend (prec : ∀ x : ℕ → T, (∀ n, (p : T) ^ n ∣ x (n + 1) - x n) → ∃ L, ∀ n, (p : T) ^ n ∣ L - x n) (f : A →+* T)
    (small : ∀ a k, (p : O) ^ k ∣ j a → (p : T) ^ k ∣ f a) : ∃ F : O →+* T, ∀ a, F (j a) = f a := by
  have two {y l l' k a a'} (h : (p : O) ^ (l + k) ∣ p ^ l * y - j a) (h' : (p : O) ^ (l' + k) ∣ p ^ l' * y - j a') :
      (p : T) ^ (l + l' + k) ∣ p ^ l' * f a - p ^ l * f a' := by
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := h'
    simpa using small (p ^ l' * a - p ^ l * a') (l + l' + k) ⟨c' - c, by
      simp only [map_pow, map_natCast, map_sub, map_mul]; linear_combination (p : O) ^ l * hc' - (p : O) ^ l' * hc⟩
  have each (y : O) : ∃ t : T, ∀ k l a, (p : O) ^ (l + k) ∣ p ^ l * y - j a → (p : T) ^ (l + k) ∣ p ^ l * t - f a := by
    choose l a near using dense y
    have (k : ℕ) : (p : T) ^ l k ∣ f (a k) := small _ _ (by simpa using dvd_sub (dvd_mul_right _ y) ((pow_dvd_pow _ le_self_add).trans (near k)))
    choose t ht using this
    obtain ⟨L, hL⟩ := prec t fun k => cancel tf (l := l (k + 1) + l k) (by
      convert two ((pow_dvd_pow _ (Nat.le_succ _)).trans (near (k + 1))) (near k) using 1
      rw [ht, ht]; ring)
    refine ⟨L, fun k l' a' h => cancel tf (l := l k) ?_⟩
    obtain ⟨c, hc⟩ := hL k
    obtain ⟨d, hd⟩ := two (near k) h
    rw [ht] at hd
    exact ⟨c + d, by linear_combination (p : T) ^ (l k + l') * hc + hd⟩
  choose F hF using each
  have uniq {y t} (h : ∀ k, ∃ l a, (p : O) ^ (l + k) ∣ p ^ l * y - j a ∧ (p : T) ^ (l + k) ∣ p ^ l * t - f a) : F y = t := by
    refine sub_eq_zero.1 (haus _ fun k => ?_)
    obtain ⟨l, a, h₁, h₂⟩ := h k
    exact cancel tf (l := l) (by convert dvd_sub (hF y k l a h₁) h₂ using 1; ring)
  have base (a) : F (j a) = f a := uniq fun k => ⟨0, a, by simp, by simp⟩
  refine ⟨⟨⟨⟨F, by simpa using base 1⟩, fun y y' => uniq fun k => ?_⟩, by simpa using base 0, fun y y' => uniq fun k => ?_⟩, base⟩
  all_goals
    obtain ⟨l, a, h⟩ := dense y k
    obtain ⟨l', a', h'⟩ := dense y' k
  · exact ⟨l + l', a * a', by simpa using near_mul h h', by simpa using near_mul (hF _ _ _ _ h) (hF _ _ _ _ h')⟩
  · exact ⟨l + l', p ^ l' * a + p ^ l * a', by simpa using near_add h h', by simpa using near_add (hF _ _ _ _ h) (hF _ _ _ _ h')⟩

end

section
variable {R k B P : Type} [CommRing R] [CommRing k] [CommRing B] [CommRing P] [Algebra R k] [Algebra R B] [Algebra k P]

theorem exists_poly (h : B →+* P) (comm : ∀ c : R, h (algebraMap R B c) = algebraMap k P (algebraMap R k c)) (x : P) :
    ∃ H : k ⊗[R] B[X] →ₐ[k] P, (∀ b, H (1 ⊗ₜ C b) = h b) ∧ H (1 ⊗ₜ X) = x := by
  let _ : Algebra R P := ((algebraMap k P).comp (algebraMap R k)).toAlgebra
  have : IsScalarTower R k P := .of_algebraMap_eq' rfl
  exact ⟨Algebra.TensorProduct.lift (Algebra.ofId k P) (eval₂AlgHom ⟨h, comm⟩ x fun _ => Commute.all _ _) fun _ _ => Commute.all _ _,
    fun b => by simp, by simp⟩

theorem poly_ext {F G : k ⊗[R] B[X] →ₐ[k] P} (c : ∀ b, F (1 ⊗ₜ C b) = G (1 ⊗ₜ C b)) (x : F (1 ⊗ₜ X) = G (1 ⊗ₜ X)) (z) : F z = G z := by
  have all (f : B[X]) : F (1 ⊗ₜ f) = G (1 ⊗ₜ f) :=
    RingHom.congr_fun (Polynomial.ringHom_ext (f := F.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom)
      (g := G.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom) c x) f
  induction z with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a f => rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul, all]

theorem poly_der (H : k ⊗[R] B[X] →ₐ[k] P) (D : P →ₗ[k] P) (leibniz : ∀ a b, D (a * b) = D a * b + a * D b) (c : k)
    (const : ∀ b, D (H (1 ⊗ₜ C b)) = 0) (x : D (H (1 ⊗ₜ X)) = c • 1) (z) :
    D (H z) = c • H (((derivative (R := B)).restrictScalars R).baseChange k z) := by
  have mul (f g : B[X]) : H (1 ⊗ₜ (f * g)) = H (1 ⊗ₜ f) * H (1 ⊗ₜ g) := by rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have all (f : B[X]) : D (H (1 ⊗ₜ f)) = c • H (1 ⊗ₜ derivative f) := by
    induction f using Polynomial.induction_on with
    | C b => simp [const]
    | add f g hf hg => simp [tmul_add, hf, hg]
    | monomial n b ih => rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, tmul_add, map_add, mul _ X, mul _ X, leibniz, ih, x]; simp
  induction z with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul a f =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul, map_smul, map_smul, all, smul_comm]
    rfl

theorem leibniz_baseChange (a b : k ⊗[R] B[X]) : ((derivative (R := B)).restrictScalars R).baseChange k (a * b) =
    ((derivative (R := B)).restrictScalars R).baseChange k a * b + a * ((derivative (R := B)).restrictScalars R).baseChange k b := by
  induction a with
  | zero => simp
  | add a a' h h' => simp only [add_mul, map_add, h, h']; ring
  | tmul x f =>
    induction b with
    | zero => simp
    | add b b' h h' => simp only [mul_add, map_add, h, h']; ring
    | tmul y g => simp [tmul_add]

end

section
variable (B : Type) [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]

def ball : Subring B where
  carrier := {y | ‖y‖ ≤ 1}
  mul_mem' a b := (norm_mul_le ..).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := norm_one.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' := by simp

variable {B} [NormMulClass B] {p : ℕ} (unit : IsUnit (p : B)) (lt : ‖(p : B)‖ < 1)

include unit in
theorem pos : 0 < ‖(p : B)‖ := by
  have := NormOneClass.nontrivial (G := B)
  exact norm_pos_iff.2 unit.ne_zero

include unit in
theorem dvd_iff {k : ℕ} {y : ball B} : (p : ball B) ^ k ∣ y ↔ ‖y.val‖ ≤ ‖(p : B)‖ ^ k := by
  constructor
  · rintro ⟨c, rfl⟩
    simpa using mul_le_of_le_one_right (pow_pos (pos unit) k).le c.2
  · intro h
    obtain ⟨c, hc⟩ := (unit.pow k).dvd (a := y.val)
    rw [hc, norm_mul, norm_pow, mul_le_iff_le_one_right (pow_pos (pos unit) k)] at h
    exact ⟨⟨c, h⟩, Subtype.ext (by simpa using hc)⟩

omit [NormMulClass B] in
include unit in
theorem ball_eq_zero_of_prime_mul_eq_zero (x : ball B) (h : p * x = 0) : x = 0 := Subtype.ext (unit.mul_left_cancel (by simpa using congrArg Subtype.val h))

include unit lt

theorem ball_haus (x : ball B) (h : ∀ n, (p : ball B) ^ n ∣ x) : x = 0 :=
  Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt) fun n => (dvd_iff unit).1 (h n)))

theorem ball_prec [CompleteSpace B] (x : ℕ → ball B) (h : ∀ n, (p : ball B) ^ n ∣ x (n + 1) - x n) : ∃ L, ∀ n, (p : ball B) ^ n ∣ L - x n := by
  have far (n m) (le : n ≤ m) : (p : ball B) ^ n ∣ x m - x n := by
    induction m, le using Nat.le_induction with
    | base => simp
    | succ m le ih => simpa using dvd_add ((pow_dvd_pow _ le).trans (h m)) ih
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => (x n).val) _
    (fun n m le => by rw [dist_eq_norm']; exact (dvd_iff unit).1 (far n m le)) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt))
  exact ⟨⟨L, le_of_tendsto' hL.norm fun n => (x n).2⟩, fun n => (dvd_iff unit).2 (le_of_tendsto (hL.sub_const (x n).val).norm
    ((Filter.eventually_ge_atTop n).mono fun m le => (dvd_iff unit).1 (far n m le)))⟩

omit [NormMulClass B] in
theorem isLocalization_ball : IsLocalization.Away (p : ball B) B := by
  refine IsLocalization.Away.mk _ (by simpa using unit) (fun y => ?_) fun a b h => ⟨0, congrArg _ (Subtype.ext h)⟩
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).const_mul y
  rw [mul_zero] at this
  obtain ⟨n, hn⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 this).eventually_le_const one_pos).exists
  exact ⟨n, ⟨_, hn⟩, by simp; rfl⟩

theorem exists_eq_mul {y : B} (h : ‖y‖ ≤ ‖(p : B)‖) : ∃ c, ‖c‖ ≤ 1 ∧ y = p * c := by
  obtain ⟨c, hc⟩ := (dvd_iff unit (k := 1) (y := ⟨y, h.trans lt.le⟩)).2 (by simpa using h)
  exact ⟨c, c.2, by simpa using congrArg Subtype.val hc⟩

variable {A O T U : Type} [CommRing A] [CommRing O] [CommRing T] [CommRing U]

theorem bounded_ext {j : A →+* O} (dense : ∀ y k, ∃ l a, (p : O) ^ (l + k) ∣ p ^ l * y - j a) {F G : O →+* B} (hF : ∀ z, ‖F z‖ ≤ 1)
    (hG : ∀ z, ‖G z‖ ≤ 1) (h : ∀ a, F (j a) = G (j a)) (z) : F z = G z :=
  congrArg Subtype.val (ext (ball_eq_zero_of_prime_mul_eq_zero unit) (ball_haus unit lt) dense (F := F.codRestrict (ball B) hF) (G := G.codRestrict (ball B) hG)
    (fun a => Subtype.ext (h a)) z)

theorem exists_bounded [CompleteSpace B] {j : A →+* O} (dense : ∀ y k, ∃ l a, (p : O) ^ (l + k) ∣ p ^ l * y - j a)
    (back : ∀ a k, (p : O) ^ k ∣ j a → (p : A) ^ k ∣ a) (f : A →+* B) (le : ∀ a, ‖f a‖ ≤ 1) :
    ∃ F : O →+* B, (∀ z, ‖F z‖ ≤ 1) ∧ ∀ a, F (j a) = f a := by
  obtain ⟨F, hF⟩ := exists_extend (ball_eq_zero_of_prime_mul_eq_zero unit) (ball_haus unit lt) dense (ball_prec unit lt) (f.codRestrict (ball B) le) fun a k h => by
    have := _root_.map_dvd (f.codRestrict (ball B) le) (back a k h)
    rwa [map_pow, map_natCast] at this
  exact ⟨(ball B).subtype.comp F, fun z => (F z).2, fun a => congrArg Subtype.val (hF a)⟩

theorem exists_from_ball (tf : ∀ x : T, p * x = 0 → x = 0) (haus : ∀ x : T, (∀ n, (p : T) ^ n ∣ x) → x = 0)
    (prec : ∀ x : ℕ → T, (∀ n, (p : T) ^ n ∣ x (n + 1) - x n) → ∃ L, ∀ n, (p : T) ^ n ∣ L - x n) (j : A →+* B) (le : ∀ x, ‖j x‖ ≤ 1)
    (near : ∀ (y : B) (k : ℕ), ∃ (l : ℕ) (z : B) (x : A), p ^ l * z = j x ∧ ‖y - z‖ ≤ ‖(p : B)‖ ^ k) (f : A →+* T)
    (small : ∀ x k, ‖j x‖ ≤ ‖(p : B)‖ ^ k → (p : T) ^ k ∣ f x) (κ : T →+* U) (unit' : IsUnit (p : U)) :
    ∃ a : B →+* U, (∀ x, a (j x) = κ (f x)) ∧ (∀ y, ∃ (n : ℕ) (z : T), p ^ n * a y = κ z) ∧
      (∀ (s : B →+* B) (t : A → A) (e : T →+* T) (τ : U →+* U), (∀ y, ‖s y‖ ≤ ‖y‖) → (∀ x, s (j x) = j (t x)) → (∀ x, f (t x) = e (f x)) →
        (∀ z, τ (κ z) = κ (e z)) → ∀ y, a (s y) = τ (a y)) ∧
      ∀ b : T →+* B, (∀ z, ‖b z‖ ≤ 1) → ∃ c : T →+* T, (∀ z, a (b z) = κ (c z)) ∧ ∀ z x, b z = j x → c z = f x := by
  let j₀ := j.codRestrict (ball B) le
  have dense (y : ball B) (k : ℕ) : ∃ l x, (p : ball B) ^ (l + k) ∣ p ^ l * y - j₀ x := by
    obtain ⟨l, z, x, eq, near⟩ := near y.val k
    refine ⟨l, x, (dvd_iff unit).2 ?_⟩
    have : ((p : ball B) ^ l * y - j₀ x).val = p ^ l * (y.val - z) := by rw [mul_sub, eq]; rfl
    rw [this, norm_mul, norm_pow, pow_add]
    gcongr
  obtain ⟨a₀, base⟩ := exists_extend tf haus dense prec f fun x k h => small x k ((dvd_iff unit).1 h)
  have := isLocalization_ball unit lt
  obtain ⟨a, ha⟩ : ∃ a : B →+* U, ∀ y : ball B, a y.val = κ (a₀ y) :=
    ⟨_, IsLocalization.Away.lift_eq (g := κ.comp a₀) (p : ball B) (by rwa [map_natCast])⟩
  refine ⟨a, fun x => (ha (j₀ x)).trans (congrArg _ (base x)), fun y => ?_, fun s t e τ hs comm comm' hτ => ?_, fun b hb =>
    ⟨a₀.comp (b.codRestrict (ball B) hb), fun z => ha ⟨_, hb z⟩, fun z x h => (congrArg a₀ (Subtype.ext h)).trans (base x)⟩⟩
  · obtain ⟨n, z, e⟩ := IsLocalization.Away.surj (p : ball B) y
    refine ⟨n, a₀ z, .trans ?_ ((congrArg a e).trans (ha z))⟩
    simp only [map_mul, map_pow, map_natCast, mul_comm]
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : ball B)) (j := a.comp s) (k := τ.comp a) (RingHom.ext fun y => ?_))
  let s₀ : ball B →+* ball B := s.restrict _ _ fun y hy => (hs y).trans hy
  have := ext tf haus dense (F := a₀.comp s₀) (G := e.comp a₀) (fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply, show s₀ (j₀ x) = j₀ (t x) from Subtype.ext (comm x), base, base, comm']) y
  exact (ha (s₀ y)).trans ((congrArg κ this).trans ((hτ _).symm.trans (congrArg τ (ha y).symm)))

end

end ReciprocityAllWeights.LocalGlobalCompatibility.NormOfPrime
