import Gln.GaussianModel.MaassForms.Variety.Classes

namespace Maass.Cycles
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
open scoped Nat
noncomputable section

section Ring
variable {α A : Type*} [CommRing A]

theorem polarise_le (s : Finset α) (x : α → A) : ∀ n ≤ s.card,
    ∑ t ∈ s.powerset, (-1) ^ (s.card - t.card) * (∑ j ∈ t, x j) ^ n = if n = s.card then n ! * ∏ j ∈ s, x j else 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s h ih =>
    intro n l
    rw [Finset.card_insert_of_notMem h] at l ⊢
    calc _ = ∑ m ∈ .range n, (∑ t ∈ s.powerset, (-1) ^ (s.card - t.card) * (∑ j ∈ t, x j) ^ m) * x a ^ (n - m) * n.choose m := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_powerset_insert h, ← Finset.sum_add_distrib, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t m => ?_
          rw [Finset.mem_powerset] at m
          rw [Finset.card_insert_of_notMem (mt (@m a) h), Finset.sum_insert (mt (@m a) h), Nat.add_sub_add_right, Nat.sub_add_comm (Finset.card_le_card m),
            add_comm (x a), add_pow, Finset.sum_range_succ]
          simp [pow_succ, mul_add, Finset.mul_sum, mul_assoc]
      _ = ∑ m ∈ .range n, (if m = s.card then m ! * ∏ j ∈ s, x j else 0) * x a ^ (n - m) * n.choose m :=
          Finset.sum_congr rfl fun m o => by rw [ih m (by grind)]
      _ = _ := by
          obtain rfl | l := l.eq_or_lt
          · simp [h, Nat.factorial_succ]; ring
          · simp [l.ne]; omega

theorem sum_pow_card (s : Finset α) {x : α → A} (h : ∀ j, x j ^ 2 = 0) :
    (∑ j ∈ s, x j) ^ s.card = s.card ! * ∏ j ∈ s, x j ∧ (∑ j ∈ s, x j) ^ (s.card + 1) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    have e (n) := sq_dvd_add_pow_sub_sub (x a) (∑ j ∈ s, x j) n
    simp only [h, zero_dvd_iff, sub_sub, sub_eq_zero] at e
    simp only [Finset.sum_cons, Finset.prod_cons, Finset.card_cons, add_comm (x a), e]
    simp [ih, pow_succ _ (s.card + 1), Nat.factorial_succ]; ring

variable [Algebra ℝ A] (f : A →ₗ[ℝ] ℝ)

theorem polarise (s : Finset α) (x : α → A) : ∏ j ∈ s, x j = ∑ t ∈ s.powerset, ((-1) ^ (s.card - t.card) / s.card ! : ℝ) • (∑ j ∈ t, x j) ^ s.card := by
  simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  rw [eq_inv_smul_iff₀ (by positivity)]
  simp [Algebra.smul_def, polarise_le]

def null : Ideal A where
  carrier := {a | ∀ c, f (a * c) = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mul]
  smul_mem' b a h c := by simpa [mul_assoc, mul_left_comm] using h (b * c)

abbrev numerical : A →ₐ[ℝ] A ⧸ null f := Ideal.Quotient.mkₐ ℝ _

theorem numerical_eq {a b : A} : numerical f a = numerical f b ↔ ∀ c, f (a * c) = f (b * c) :=
  Ideal.Quotient.eq.trans (forall_congr' fun c => by simp [sub_mul, sub_eq_zero])

theorem hasDerivAt_line (a b c : A) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f ((a + t • b) ^ m * c)) (m * f ((a + t • b) ^ (m - 1) * (b * c))) t := by
  have e (t : ℝ) (m c) : f ((a + t • b) ^ (m + 1) * c) = f ((a + t • b) ^ m * (a * c)) + t * f ((a + t • b) ^ m * (b * c)) := by
    simp [pow_succ, mul_assoc, mul_add, add_mul]
  induction m generalizing c with
  | zero => simpa using hasDerivAt_const ..
  | succ m h =>
    simp only [e]
    refine ((h _).add ((hasDerivAt_id t).mul (h _))).congr_deriv ?_
    cases m <;> simp [e, mul_left_comm a]; ring

@[fun_prop] theorem continuous_line (a b c : A) (m : ℕ) : Continuous fun t : ℝ => f ((a + t • b) ^ m * c) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_line f a b c m t).continuousAt

theorem tendsto_line (a b c : A) (m : ℕ) : Tendsto (fun t : ℝ => f ((a + t • b) ^ m * c)) (𝓝[>] 0) (𝓝 (f (a ^ m * c))) :=
  ((continuous_line f a b c m).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds

end Ring

theorem eq_mul_of_additive {g : ℝ → ℝ} (p : ∀ t ≥ 0, 0 ≤ g t) (a : ∀ s ≥ 0, ∀ t ≥ 0, g (s + t) = g s + g t) {t : ℝ} (q : 0 ≤ t) : g t = t * g 1 := by
  have e (t) (q : 0 ≤ t) (n : ℕ) : g (n * t) = n * g t := by
    induction n with
    | zero => simpa using a 0 le_rfl 0 le_rfl
    | succ n h => simp [add_mul, a (n * t) (by positivity) t q, h]
  have m (s t) (q : 0 ≤ s) (l : s ≤ t) : g s ≤ g t := by grind [a s q (t - s), p (t - s)]
  have o := p 1 zero_le_one
  have b (n : ℕ) : |n * (g t - t * g 1)| ≤ g 1 := by
    have l := Nat.floor_le (a := n * t) (by positivity)
    have u := (Nat.lt_floor_add_one (n * t)).le
    have x := e 1 zero_le_one ⌊n * t⌋₊
    rw [mul_one] at x
    rw [abs_le]
    constructor <;> nlinarith [m _ _ (by positivity) l, m _ _ (by positivity) u, e t q n, a ⌊n * t⌋₊ (by positivity) 1 zero_le_one]
  by_contra h
  obtain ⟨n, l⟩ := exists_lt_nsmul (abs_sub_pos.2 h) (g 1)
  exact l.not_ge (by simpa using b n)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}

theorem exists_linear {V : Type*} [AddCommGroup V] [Module ℝ V] (g : 𝓕.Cl → V) (a : ∀ {ξ η}, Nef ξ → Nef η → g (ξ + η) = g ξ + g η)
    (m : ∀ {t : ℝ} {ξ}, 0 ≤ t → Nef ξ → g (t • ξ) = t • g ξ) : ∃ G : 𝓕.Cl →ₗ[ℝ] V, ∀ ξ, Nef ξ → G ξ = g ξ := by
  obtain ⟨G, e⟩ : ∃ G : 𝓕.Cl → V, ∀ {ξ η}, Nef ξ → Nef η → G (ξ - η) = g ξ - g η := by
    choose α β p q e using Cl.exists_sub (𝓕 := 𝓕)
    refine ⟨fun ξ => g (α ξ) - g (β ξ), fun x y => ?_⟩
    rw [sub_eq_sub_iff_add_eq_add, ← a (p _) y, ← a x (q _), sub_eq_sub_iff_add_eq_add.1 (e _)]
  refine ⟨⟨⟨G, fun ξ η => ?_⟩, fun t ξ => ?_⟩, fun ξ x => by simpa [show g 0 = 0 by simpa using a .zero .zero] using e x .zero⟩ <;>
    obtain ⟨α, β, p, q, rfl⟩ := ξ.exists_sub
  · obtain ⟨γ, δ, r, s, rfl⟩ := η.exists_sub
    rw [e p q, e r s, sub_add_sub_comm, e (p.add r) (q.add s), a p r, a q s, sub_add_sub_comm]
  dsimp
  obtain l | l := le_total 0 t
  · rw [smul_sub, e (p.smul l) (q.smul l), m l p, m l q, e p q, smul_sub]
  · rw [← neg_nonneg] at l
    rw [← neg_smul_neg, neg_sub, smul_sub, e (q.smul l) (p.smul l), m l p, m l q, e p q]; module

abbrev monomial (L : Multiset 𝓕.Cl) : 𝓕.Chow := (L.map Cl.toChow).prod

theorem exists_form (P : Multiset 𝓕.Cl → ℝ) (p : ∀ {ξ L}, Nef ξ → (∀ α ∈ L, Nef α) → 0 ≤ P (ξ ::ₘ L))
    (a : ∀ {ξ η L}, Nef ξ → Nef η → (∀ α ∈ L, Nef α) → P ((ξ + η) ::ₘ L) = P (ξ ::ₘ L) + P (η ::ₘ L)) :
    ∃ f : 𝓕.Chow →ₗ[ℝ] ℝ, ∀ L, (∀ α ∈ L, Nef α) → f (monomial L) = P L := by
  classical
  obtain ⟨b, one, mul⟩ : ∃ b : Module.Basis (Multiset 𝓕.Cl) ℝ (AddMonoidAlgebra ℝ (Multiset 𝓕.Cl)), b 0 = 1 ∧ ∀ ξ L, b {ξ} * b L = b (ξ ::ₘ L) :=
    ⟨AddMonoidAlgebra.basis _ ℝ, by simp [AddMonoidAlgebra.one_def], by simp⟩
  obtain ⟨F, v⟩ : ∃ F : _ →ₗ[ℝ] ℝ, ∀ L, F (b L) = if ∀ α ∈ L, Nef α then P L else 0 := ⟨_, b.constr_basis ℝ _⟩
  have eq {x y} (h : ∀ L, F (x * b L) = F (y * b L)) : numerical F x = numerical F y :=
    (numerical_eq F).2 (LinearMap.congr_fun (b.ext h : F ∘ₗ .mulLeft ℝ x = F ∘ₗ .mulLeft ℝ y))
  obtain ⟨G, g⟩ := exists_linear (fun ξ => numerical F (b {ξ}))
    (fun x y => (eq fun L => by simp only [add_mul, map_add, mul, v, Multiset.forall_mem_cons, x, y, x.add y, true_and]; split_ifs with n; exacts [a x y n, by simp]).trans (map_add ..))
    fun {t ξ} q x => (eq fun L => by
      simp only [smul_mul_assoc, map_smul, mul, v, Multiset.forall_mem_cons, x, x.smul q, true_and]; split_ifs with n
      · simpa using eq_mul_of_additive (g := fun t => P (t • ξ ::ₘ L)) (fun _ q => p (x.smul q) n) (fun _ p _ q => by rw [add_smul, a (x.smul p) (x.smul q) n]) q
      · simp).trans (map_smul ..)
  let f := ((null F).restrictScalars ℝ).liftQ F fun x h => by simpa using h 1
  refine ⟨f ∘ₗ (SymmetricAlgebra.lift G).toLinearMap, fun L n => ?_⟩
  have : SymmetricAlgebra.lift G (monomial L) = numerical F (b L) := by
    induction L using Multiset.induction with
    | empty => simp [one, monomial]
    | cons ξ L ih => rw [Multiset.forall_mem_cons] at n; rw [← mul, map_mul, ← ih n.2, ← g ξ n.1]; simp [monomial, Cl.toChow]
  exact (congrArg f this).trans ((v L).trans (ite_eq_left n))

theorem monomial_induction {P : 𝓕.Chow → Prop} (of : ∀ L, (∀ α ∈ L, Nef α) → P (monomial L)) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (t : ℝ) a, P a → P (t • a)) (c) : P c := by
  suffices ∀ L, (∀ α ∈ L, Nef α) → P (c * monomial L) by simpa [monomial] using this 0
  induction c using SymmetricAlgebra.induction generalizing P with
  | algebraMap t => exact fun L n => Algebra.smul_def t (monomial L) ▸ smul t _ (of L n)
  | ι ξ =>
    obtain ⟨α, β, a, b, rfl⟩ := ξ.exists_sub
    intro L n
    simpa [monomial, sub_eq_add_neg, add_mul, Cl.toChow] using add _ _ (of (α ::ₘ L) (by simpa [a])) (smul (-1) _ (of (β ::ₘ L) (by simpa [b])))
  | mul a b p q => simpa only [mul_assoc] using q (P := fun x => P (a * x)) (p of add smul) (by simp +contextual [mul_add, add]) (by simp +contextual [smul])
  | add a b p q => exact fun L n => add_mul a b _ ▸ add _ _ (p of add smul L n) (q of add smul L n)

@[elab_as_elim] theorem pow_induction {P : 𝓕.Chow → Prop} (pow : ∀ ξ : 𝓕.Cl, Nef ξ → ∀ m : ℕ, P (ξ ^ m)) (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (t : ℝ) a, P a → P (t • a)) (c) : P c := by
  classical
  refine monomial_induction (fun L n => ?_) add smul c
  rw [monomial, ← L.map_univ, ← Finset.prod_eq_multiset_prod, polarise]
  exact Finset.sum_induction _ P add (by simpa using pow 0 .zero 1) fun t _ => smul _ _ <| by
    simpa using pow _ (Nef.sum (s := t) fun j _ => n j Multiset.coe_mem) _

theorem moving_nonneg {c : 𝓕.Chow} (m : Moving c) (f : 𝓕.Chow →ₗ[ℝ] ℝ) (h : ∀ L, (∀ α ∈ L, Nef α) → 0 ≤ f (monomial L)) : 0 ≤ f c := by
  suffices ∀ L, (∀ α ∈ L, Nef α) → 0 ≤ f (c * monomial L) by simpa [monomial] using this 0
  induction m generalizing f with
  | one => simpa
  | @of ξ x => exact fun L n => by simpa [monomial] using h (ξ ::ₘ L) (by simpa [x])
  | add _ _ a b => exact fun L n => by simpa [add_mul] using add_nonneg (a f h L n) (b f h L n)
  | @mul c _ _ _ a b => simpa [mul_assoc] using b (f ∘ₗ .mulLeft ℝ c) (a f h)
  | smul p _ a => exact fun L n => by simpa using mul_nonneg p (a f h L n)

end
end Maass.Cycles
