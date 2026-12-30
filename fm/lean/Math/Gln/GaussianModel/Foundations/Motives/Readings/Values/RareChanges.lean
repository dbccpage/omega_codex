import Gln.GaussianModel.Foundations.Motives.Readings.Values.FiniteSampleSpaces
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Function Finset _root_.GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ : ℕ} {Ω Ω' S : Type}

class Power (ℓ : ℕ) (Ω : Type) : Prop where
  out : ∃ n, Nat.card Ω = ℓ ^ n

instance : Power ℓ (Fin ℓ) := ⟨1, by simp⟩
instance [h : Power ℓ Ω] [k : Power ℓ Ω'] : Power ℓ (Ω × Ω') := let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨a + b, by simp [h, k, pow_add]⟩
instance [h : Power ℓ Ω] [Finite S] : Power ℓ (S → Ω) := let ⟨a, h⟩ := h; ⟨a * Nat.card S, by simp [Nat.card_fun, h, pow_mul]⟩

structure Registers (L : Lin) [World L] (ℓ : ℕ) where
  flag {Ω α : Type} : (Ω → α) → L.SubspaceFlag
  comp {Ω Ω' : Type} [Power ℓ Ω] [Power ℓ Ω'] {h : Ω' → Ω} : Uniform h → ∃ τ : Aut L, ∀ (α) (f : Ω → α), τ • flag (fun x => f (h x)) = flag f
  near : ∀ ε > 0, ∃ C, ∀ {Ω α β : Type} [Power ℓ Ω] {a b : ℕ} {g : Ω → β} {φ : β → α}, Nat.card α = ℓ ^ a → Nat.card β = ℓ ^ b →
    Uniform g → Uniform φ → d2 (flag fun x => φ (g x)) (flag g) ≤ √(b - a) + ε * √b + C

theorem metric_cotype_bound {G : Type} [AddCommGroup G] [Finite S] [Nonempty S] {z : G → L.SubspaceFlag} (move : ∀ p, ∃ τ : Aut L, ∀ q, τ • z (q + p) = z q)
    (g : S → G) {ρ : ℝ} (h : ∀ P : Finset S, d2 (z 0) (z (∑ a ∈ P, g a)) ≤ ρ) {m : ℕ} (c : m ^ 2 ≤ Nat.card S) :
    ∃ a, d2 (z 0) (z (m • g a)) ≤ 4 * ρ := by
  classical
  have := Fintype.ofFinite S
  choose τ move using move
  have pos : 0 ≤ ρ := (d2_nonneg ..).trans (h ∅)
  by_contra! far
  have key (Q : Finset S) : ∃ y c, 0 ≤ c ∧ (Q = ∅ ∨ #Q * ρ ^ 2 < m ^ 2 * c) ∧ ∀ P, Disjoint P Q → d2 y (z (∑ a ∈ P, g a)) ^ 2 + c ≤ ρ ^ 2 := by
    induction Q using Finset.induction with
    | empty => exact ⟨z 0, 0, le_rfl, .inl rfl, fun P _ => by rw [add_zero]; exact pow_le_pow_left₀ (d2_nonneg ..) (h P) 2⟩
    | insert a Q n ih =>
      obtain ⟨y, c, p, l, k⟩ := ih
      replace l : #Q * ρ ^ 2 ≤ m ^ 2 * c := l.elim (fun e => by simp [e]; positivity) le_of_lt
      have near : d2 y (z 0) ≤ ρ := le_of_sq_le_sq (le_of_add_le_of_nonneg_left (k ∅ (by simp)) p) pos
      have pow (i : ℕ) : d2 y (z (i • g a)) ≤ ρ + i * d2 y (τ (g a) • y) := by
        induction i with
        | zero => simpa
        | succ i ih => grw [← d2_aut (τ (g a)), succ_nsmul, move, d2_triangle _ y, ih, d2_comm]; push_cast; linarith
      have : 2 * ρ < m * d2 y (τ (g a) • y) := by linarith [far a, pow m, d2_triangle (z 0) y (z (m • g a)), d2_comm y (z 0)]
      refine ⟨mid y (τ (g a) • y), c + d2 y (τ (g a) • y) ^ 2 / 4, by positivity, .inr (by simp [n]; nlinarith), fun P d => ?_⟩
      rw [disjoint_insert_right] at d
      have := k (insert a P) (by simp [n, d])
      rw [sum_insert d.1, add_comm (g a), ← d2_aut (τ (g a)), move] at this
      grw [d2_comm, d2_mid_sq_le, d2_comm _ y, d2_comm (z _)]; linarith [k P d.2]
  obtain ⟨y, d, p, l, k⟩ := key univ
  replace k := le_of_add_le_of_nonneg_right (k ∅ (by simp)) (sq_nonneg _)
  exact (l.resolve_left univ_nonempty.ne_empty).not_ge (by gcongr; exact_mod_cast c.trans_eq (by simp))

theorem sqrt_le_add {x a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (h : x ≤ a ^ 2 + b ^ 2) : √x ≤ a + b := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

namespace Registers
variable (V : Registers L ℓ)

theorem d2_comp [Power ℓ Ω] [Power ℓ Ω'] {h : Ω' → Ω} (u : Uniform h) {α β} (f : Ω → α) (g : Ω → β) :
    d2 (V.flag fun x => f (h x)) (V.flag fun x => g (h x)) = d2 (V.flag f) (V.flag g) :=
  let ⟨τ, e⟩ := V.comp u; by rw [← d2_aut τ, e, e]

variable [two : Fact (1 < ℓ)] {m : ℕ} {ε : ℝ}

theorem replace [Finite S] [DecidableEq S] [P : Power ℓ S] (o : S) (m0 : 0 < m) (c : m ^ 2 ≤ Nat.card S) (pos : 0 < ε) : ∃ C, ∀ n : ℕ,
    d2 (V.flag fun x : S × (Fin n → Fin ℓ) × (Fin n → Fin ℓ) => x.2.1)
      (V.flag fun x : S × (Fin n → Fin ℓ) × (Fin n → Fin ℓ) => if x.1 = o then x.2.2 else x.2.1) ≤ (8 / √m + ε) * √n + C := by
  have : Nonempty S := ⟨o⟩
  obtain ⟨j, size⟩ := P.out
  obtain ⟨C, near⟩ := V.near (ε / 16) (by positivity)
  refine ⟨8 * (√(j + 1) + ε / 16 * √(j + 1) + C), fun n => ?_⟩
  obtain ⟨b, lt, le⟩ : ∃ b : ℕ, n < m * b ∧ b ≤ n / m + (1 : ℝ) := ⟨n / m + 1, Nat.lt_mul_div_succ n m0, by simpa using Nat.cast_div_le⟩
  obtain ⟨K, hK⟩ := exists_eq' (a' := m * b + n)
  have : NeZero K := ⟨by lia⟩
  have inj {i k : ℕ} (e : (i : ZMod K) = k) (hi : i < K) (hk : k < K) : i = k := by rw [← ZMod.val_cast_of_lt hi, e, ZMod.val_cast_of_lt hk]
  have window {k} (l : k ≤ K) : Uniform fun (x : ZMod K → Fin ℓ) (i : Fin k) => x i.1 := .restrict fun i k e => Fin.ext (inj e (by lia) (by lia))
  let r (p : S → ZMod K) (x : S × (ZMod K → Fin ℓ)) (i : Fin n) := x.2 (i.1 + p x.1)
  have turn (p : S → ZMod K) : Uniform fun x : S × (ZMod K → Fin ℓ) => (x.1, fun i => x.2 (i + p x.1)) :=
    .equiv (.prodCongrRight fun s => (Equiv.addRight (p s)).symm.arrowCongr (.refl _))
  have w := (Uniform.equiv (.refl S)).prod (window (k := n + b) (by nlinarith))
  have close (P : Finset S) : d2 (V.flag (r (∑ a ∈ P, Pi.single a b))) (V.flag fun x : S × (ZMod K → Fin ℓ) => (x.1, fun i : Fin (n + b) => x.2 i.1)) ≤
      √(j + 1) + √n / √m + ε / 16 * (√(j + 1) + 2 * √n) + C := by
    let φ (x : S × (Fin (n + b) → Fin ℓ)) (i : Fin n) := x.2 ⟨i + if x.1 ∈ P then b else 0, by split_ifs <;> lia⟩
    have u : Uniform (r (∑ a ∈ P, Pi.single a b)) := (window (by lia)).comp (Uniform.snd.comp (turn _))
    rw [show r (∑ a ∈ P, Pi.single a b) = fun x => φ (x.1, fun i => x.2 i.1) by ext; simp [r, φ]] at u ⊢
    refine (near (a := n) (b := j + (n + b)) (by simp) (by simp [size, pow_add]) w (w.of_comp u)).trans ?_
    have : n / m ≤ (n : ℝ) := div_le_self n.cast_nonneg (mod_cast m0)
    gcongr <;> refine sqrt_le_add (by positivity) (by positivity) ?_ <;>
      simp [div_pow, mul_pow, Real.sq_sqrt (j.cast_add_one_pos (α := ℝ)).le] <;> linarith [n.cast_nonneg (α := ℝ)]
  obtain ⟨a, l⟩ := metric_cotype_bound (z := fun p => V.flag (r p)) (fun p => (V.comp (turn p)).imp fun τ e q => by simpa [r, add_assoc] using e _ (r q))
    (Pi.single · b) (fun P => (d2_triangle ..).trans (add_le_add (close ∅) ((d2_comm ..).trans_le (close P)))) c
  have u := (Uniform.equiv (Equiv.swap a o)).prod <| (Uniform.equiv (.sumArrowEquivProdArrow ..)).comp <|
    Uniform.restrict (Ω := Fin ℓ) (e := Sum.elim (fun i : Fin n => (i.1 : ZMod K)) fun i : Fin n => ((i + m * b : ℕ) : ZMod K)) <| by
      rintro (i | i) (k | k) e <;> have := inj e (by lia) (by lia) <;> simp <;> lia
  rw [← V.d2_comp u]; convert l using 1
  · congr 2 <;> ext x i
    · simp [r]
    · by_cases e : x.1 = a <;> simp [r, Equiv.swap_apply_eq_iff, e]
  · ring

theorem exists_switch {α β A : Type} [Finite Ω] [Finite α] [Finite β] [Nonempty β] [Finite A] [Nontrivial A] [Finite S] [Finite Ω'] [Nonempty Ω'] (o : S)
    {r : Ω → α} (u : Uniform r) (c : Nat.card Ω = Nat.card (α × Ω')) (d : Nat.card α = Nat.card (β × A × S)) {E : Ω → Prop}
    (rare : pr E ≤ (Nat.card (A × S) : ℝ)⁻¹ ^ 2) : ∃ (φ : α → β) (s : Ω → S), Uniform φ ∧ (Uniform fun x => (s x, φ (r x))) ∧ ∀ x, E x → s x = o := by
  have : Nonempty S := ⟨o⟩
  obtain ⟨e, he⟩ := Uniform.fst.exists_equiv u c.symm
  have pos : 0 < (Nat.card (A × S) : ℝ)⁻¹ := inv_pos.2 (mod_cast Nat.card_pos)
  rw [← Uniform.equiv e E, sq] at rare
  obtain ⟨f, hf⟩ := exists_rare d (Classical.arbitrary _) (le_of_mul_le_mul_left ((markov_mul_pr_le_pr ..).trans rare) pos)
  have (b : β) := exists_rare (Ω' := A × Ω') (p := fun x : (A × S) × Ω' => E (e (f.symm (b, x.1), x.2))) (by simp; ring) o <| by
    refine (markov_pr_le_add_pr _ pos.le).trans ?_
    grw [prob_mono₈ (q := (· = Classical.arbitrary (A × S))) fun t h => by simpa using hf (f.symm (b, t)) h]
    rw [prob_single, ← two_mul, Nat.card_prod, Nat.cast_mul, mul_inv, ← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (mul_inv_le_one_of_le₀ (mod_cast Finite.one_lt_card) (by positivity))
  choose g hg using this
  let θ := e.symm.trans ((f.prodCongr (.refl _)).trans ((Equiv.prodAssoc ..).trans (.prodCongrRight g)))
  refine ⟨fun a => (f a).1, fun x => (θ x).2.2, Uniform.fst.comp (.equiv f), ?_, fun x h => hg _ _ (by simpa)⟩
  convert (Uniform.equiv (.prodComm ..)).comp (((Uniform.equiv (.refl β)).prod .snd).comp (.equiv θ)) using 2 with x
  obtain ⟨x, rfl⟩ := e.surjective x; simp [θ, he]

theorem rare (pos : 0 < ε) : ∃ δ > 0, ∃ C, ∀ {Ω α : Type} [Finite Ω] [Finite α] [Power ℓ Ω] {n : ℕ} {r r' : Ω → α}, Nat.card α = ℓ ^ n →
    Uniform r → Uniform r' → pr (fun x => r x ≠ r' x) ≤ δ → d2 (V.flag r) (V.flag r') ≤ ε * √n + C := by
  obtain ⟨m, small : 8 / √m ≤ _, m0⟩ := (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 8).eventually_le_const
    (u := ε / 8) (by positivity) |>.and (Filter.eventually_gt_atTop 0)).exists
  let S := Fin (m ^ 2) → Fin ℓ
  have := Fin.nontrivial_iff_two_le.2 two.out
  obtain ⟨C, replace⟩ := V.replace (ε := ε / 8) (0 : S) m0 (by simpa [S] using (Nat.lt_pow_self two.out).le) (by positivity)
  obtain ⟨D, near⟩ := V.near (ε / 4) (by positivity)
  refine ⟨(Nat.card (Fin ℓ × S) : ℝ)⁻¹ ^ 2, pow_pos (inv_pos.2 (mod_cast Nat.card_pos)) 2, 2 * (√(m ^ 2 + 1 : ℕ) + D + |C|),
    fun {Ω α} _ _ P n r r' c u u' h => ?_⟩
  suffices ∃ (k : ℕ) (φ : α → Fin k → Fin ℓ), n ≤ k + (m ^ 2 + 1) ∧ Uniform φ ∧
      d2 (V.flag fun x => φ (r x)) (V.flag fun x => φ (r' x)) ≤ 2 * ((ε / 8 + ε / 8) * √n + |C|) by
    obtain ⟨k, φ, l, v, h⟩ := this
    have : √(n - k) ≤ √(m ^ 2 + 1 : ℕ) := Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 (mod_cast l))
    grw [d2_triangle _ (V.flag fun x => φ (r' x)), d2_triangle _ (V.flag fun x => φ (r x)), h, d2_comm,
      near (a := k) (by simp) c u v, near (a := k) (by simp) c u' v]; linarith
  obtain l | l := le_total n (m ^ 2 + 1)
  · have : Nonempty α := (Nat.card_pos_iff.1 (c ▸ Nat.pos_of_neZero _)).1
    exact ⟨0, fun _ => 0, by lia, .of_fibre (by simp [eq_iff_true_of_subsingleton]), by rw [d2_self]; positivity⟩
  obtain ⟨k, e⟩ := exists_add_of_le l
  obtain ⟨w, size⟩ := P.out
  obtain ⟨f, rfl⟩ := exists_add_of_le ((Nat.pow_le_pow_iff_right two.out).1 (c ▸ size ▸ Nat.card_le_card_of_surjective r u.surjective))
  obtain ⟨φ, s, v, i, z⟩ := exists_switch (Ω' := Fin f → Fin ℓ) (β := Fin k → Fin ℓ) (0 : S) u (by simp [size, c, pow_add]) (by simp [c, e, S]; ring) h
  have i' : Uniform fun x => (s x, φ (r' x)) := .of_fibre fun ⟨t, a⟩ => by
    let F (r : Ω → α) t := pr fun x => φ (r x) = a ∧ s x = t
    have off t (n : t ≠ 0) : F r' t = F r t := prob_congr₈ fun x => and_congr_left fun e => by rw [not_not.1 (mt (z x) (e ▸ n))]
    have sum : ∑ t, (F r' t - F r t) = 0 := by simp only [F, sum_sub_distrib, sum_prob_fiber, (v.comp u).fibre, (v.comp u').fibre, sub_self]
    rw [Fintype.sum_eq_single 0 fun t n => sub_eq_zero.2 (off t n), sub_eq_zero] at sum
    rw [← i.fibre (t, a)]; simp only [Prod.mk.injEq, and_comm (a := s _ = t)]
    obtain rfl | n := eq_or_ne t 0; exacts [sum, off t n]
  have half {r : Ω → Fin k → Fin ℓ} (i : Uniform fun x => (s x, r x)) : d2 (V.flag fun x : Ω × (Fin k → Fin ℓ) => r x.1)
      (V.flag fun x : Ω × (Fin k → Fin ℓ) => if s x.1 = 0 then x.2 else r x.1) ≤ (ε / 8 + ε / 8) * √n + |C| :=
    ((V.d2_comp ((Uniform.equiv (.prodAssoc ..)).comp (i.prod (.equiv (.refl _)))) ..).trans_le (replace k)).trans (by gcongr; exacts [by lia, le_abs_self C])
  refine ⟨k, φ, by lia, v, ?_⟩
  rw [← V.d2_comp (Uniform.fst (Ω' := Fin k → Fin ℓ)), two_mul]
  refine (d2_triangle ..).trans (add_le_add (half i) (.trans (le_of_eq ?_) (half i')))
  rw [d2_comm]; congr 2; funext x; split_ifs with n; exacts [rfl, by rw [not_not.1 (mt (z _) n)]]

theorem usually (pos : 0 < ε) : ∃ δ > 0, ∃ C, ∀ {Ω α β : Type} [Finite Ω] [Nonempty Ω] [Finite α] [Finite β] [Power ℓ Ω] {a b : ℕ} {r : Ω → α} {r' : Ω → β} {E : Ω → Prop},
    Nat.card α = ℓ ^ a → Nat.card β = ℓ ^ b → Uniform r → Uniform r' → pr E ≤ δ → (∀ x y, ¬E x → ¬E y → r' x = r' y → r x = r y) →
    d2 (V.flag r) (V.flag r') ≤ √(b - a) + ε * √b + C := by
  obtain ⟨δ, p, C, rare⟩ := V.rare (half_pos pos)
  obtain ⟨D, near⟩ := V.near _ (half_pos pos)
  refine ⟨min (δ / 2) 3⁻¹, by positivity, C + D, fun {Ω α β} _ _ _ _ _ a b r r' E c d u u' small h => ?_⟩
  have : Nonempty α := .map r ‹_›
  have := Fintype.ofFinite β
  obtain ⟨φ, e⟩ := (factorsThrough_iff (f := fun x : {x // ¬E x} => r' x) fun x => r x).1 fun x y => h x y x.2 y.2
  obtain ⟨s, t⟩ := le_min_iff.1 ((prob_mono₈ (p := fun x => r x ≠ φ (r' x)) fun x n => by_contra fun k => n (congrFun e ⟨x, k⟩)).trans small)
  have l : a ≤ b := not_lt.1 fun l => by
    have k := (prob_mono₈ (p := fun x => r x = φ (r' x)) fun x e => ⟨_, e⟩).trans (prob_exists_le_sum fun y x => r x = φ y)
    have : (Nat.card β : ℝ) / Nat.card α ≤ 1 / 2 := (div_le_div_iff₀ (mod_cast Nat.card_pos) two_pos).2 <| by
      rw [c, d, one_mul]; exact_mod_cast (Nat.mul_le_mul_left _ two.out).trans (Nat.pow_le_pow_right two.out.le l)
    simp [u.fibre, ← div_eq_mul_inv] at k this; rw [prob_not₄] at t; linarith
  obtain ⟨f⟩ := (Finite.card_eq (α := β) (β := α × (Fin (b - a) → Fin ℓ))).1 (by rw [d]; simp [c, ← pow_add, l])
  obtain ⟨ψ, v, k⟩ := exists_uniform u u' (Uniform.fst.comp (.equiv f)) φ
  have : √a ≤ √b := by gcongr
  grw [d2_triangle _ (V.flag fun x => ψ (r' x)), rare c u (v.comp u') (by linarith), near c d u' v, this]; linarith

end Registers
end GaussianFoundations.Motives.Readings.Values
