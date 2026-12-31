import Gln.GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.Expansion
import Gln.GaussianModel.MaassForms.HardSubspace.WordCount

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open GaussianFoundations.Cost Kronecker Letters
open Fintype (card)
open Real (log exp)
open scoped ENNReal

section
variable {M N I : Type} [AddCommGroup M] [AddCommGroup N] {S : Set M} {S' : Set N} {b c : ℝ} {x y : M}

def Sums (S : Set M) (b : ℝ) (x : M) : Prop := ∃ l : List M, l.length ≤ b ∧ (∀ y ∈ l, y ∈ S) ∧ l.sum = x

namespace Sums

theorem zero (h : 0 ≤ b) : Sums S b 0 := ⟨[], by simpa⟩

theorem of_mem (h : x ∈ S) : Sums S 1 x := ⟨[x], by simpa⟩

theorem mono {S' : Set M} (h : Sums S b x) (s : S ⊆ S') (l : b ≤ c) : Sums S' c x :=
  h.imp fun _ k => ⟨k.1.trans l, fun y m => s (k.2.1 y m), k.2.2⟩

theorem add (h : Sums S b x) (k : Sums S c y) : Sums S (b + c) (x + y) := by
  obtain ⟨l, a, s, rfl⟩ := h; obtain ⟨l', a', s', rfl⟩ := k
  exact ⟨l ++ l', by simpa using add_le_add a a', List.forall_mem_append.2 ⟨s, s'⟩, by simp⟩

theorem ind (h : Sums S b x) (p : ℝ → M → Prop) (zero : p 0 0) (add : ∀ n z, ∀ y ∈ S, p n z → p (n + 1) (y + z)) : ∃ n ≤ b, p n x := by
  obtain ⟨l, a, s, rfl⟩ := h
  refine ⟨_, a, ?_⟩
  clear a
  induction l with
  | nil => simpa
  | cons y l k => simpa using add _ _ y (s y (by simp)) (k fun z m => s z (by simp [m]))

theorem sum [Fintype I] {f : I → M} (h : ∀ i, Sums S b (f i)) : Sums S (card I * b) (∑ i, f i) := by
  simpa using Finset.sum_hom_rel (s := .univ) (r := Sums S) (f := fun _ => b) (g := f) (zero le_rfl) fun i _ _ => (h i).add

theorem bind (h : Sums S b x) (φ : M → N) (a : ∀ x y, φ (x + y) = φ x + φ y) (hc : 0 ≤ c) (k : ∀ y ∈ S, Sums S' c (φ y)) : Sums S' (b * c) (φ x) := by
  obtain ⟨n, l, h⟩ := h.ind (fun n x => Sums S' (n * c) (φ x)) (by rw [show φ 0 = 0 by simpa using a 0 0]; exact zero (by simp))
    fun n z y m h => by rw [a, add_one_mul, add_comm _ c]; exact (k y m).add h
  exact h.mono subset_rfl (by gcongr)

theorem coeffs [Fintype I] {f : I → M} (h : Sums (.range f) b x) : ∃ a : I → ℤ, (∀ i, |(a i : ℝ)| ≤ b) ∧ x = ∑ i, a i • f i := by
  classical
  obtain ⟨n, l, a, h, e⟩ := h.ind (fun n x => ∃ a : I → ℤ, (∀ i, |(a i : ℝ)| ≤ n) ∧ x = ∑ i, a i • f i) ⟨0, by simp⟩ <| by
    rintro n _ _ ⟨i, rfl⟩ ⟨a, h, rfl⟩
    refine ⟨fun j => a j + if j = i then 1 else 0, fun j => ?_, by simp [add_smul, Finset.sum_add_distrib, add_comm]⟩
    grw [Int.cast_add, abs_add_le, h]; split_ifs <;> simp
  exact ⟨a, fun i => (h i).trans l, e⟩

end Sums
end

variable {ι A A' C R R' R'' J W : Type} [Fintype ι] [DecidableEq ι] {T : Letters ι} {i j k s s' : ℕ} {q b b' x y : ℝ}

abbrev Bob (ι : Type) (k : ℕ) := Matrix (Fin k → ι) (Fin k → ι) ℤ

variable (T s) in
def Phrase (X : Bob ι k) : Prop := ∃ (w : Fin k → Matrix ι ι ℤ) (l : Fin k → ℕ), (∀ t, T.Word (w t) (l t)) ∧ ∑ t, l t ≤ s ∧ X = tensor w

def deal (e : Fin i ⊕ Fin j ≃ Fin k) : (Fin k → A) ≃ (Fin i → A) × (Fin j → A) :=
  (e.symm.arrowCongr (.refl A)).trans (.sumArrowEquivProdArrow ..)

@[simp] theorem deal_apply (e : Fin i ⊕ Fin j ≃ Fin k) (a : Fin k → A) : deal e a = (fun t => a (e (.inl t)), fun t => a (e (.inr t))) := rfl

namespace Phrase

theorem one : Phrase T s (1 : Bob ι k) := ⟨1, 0, fun _ => .one, by simp, by rw [map_one]⟩

theorem mul {X Y : Bob ι k} (h : Phrase T s X) (h' : Phrase T s' Y) : Phrase T (s + s') (X * Y) := by
  obtain ⟨w, l, a, b, rfl⟩ := h; obtain ⟨w', l', a', b', rfl⟩ := h'
  exact ⟨w * w', _, fun t => (a t).append (a' t), by rw [Finset.sum_add_distrib]; omega, by rw [map_mul]⟩

theorem shuffle {X : Bob ι i} {Y : Bob ι j} (h : Phrase T s X) (h' : Phrase T s' Y) (e : Fin i ⊕ Fin j ≃ Fin k) :
    Phrase T (s + s') ((X ⊗ₖ Y).submatrix (deal e) (deal e)) := by
  obtain ⟨w, l, a, b, rfl⟩ := h; obtain ⟨w', l', a', b', rfl⟩ := h'
  exact ⟨Sum.elim w w' ∘ e.symm, Sum.elim l l' ∘ e.symm, by simp [e.surjective.forall, a, a'], by simp [← e.sum_comp]; omega,
    by ext; simp [← e.prod_comp]⟩

theorem count {Z : ℕ} (h : T.mass ≤ Z) (k s : ℕ) : ∃ G : Finset (Bob ι k), G.card ≤ 2 ^ s * Z ^ k ∧ ∀ X, Phrase T s X → X ∈ G := by
  classical
  have fin := ENNReal.finite_const_le_of_tsum_ne_top (ne_top_of_le_ne_top (by simp) h) (ε := 2⁻¹ ^ s) (by simp)
  have anti {l} (h : l ≤ s) : (2⁻¹ : ℝ≥0∞) ^ s ≤ 2⁻¹ ^ l := pow_le_pow_right_of_le_one' (by simp) h
  let L := (Fintype.piFinset fun _ : Fin k => fin.toFinset).filter fun w => ∑ t, (w t).1.2 ≤ s
  refine ⟨L.image fun w => tensor fun t => (w t).1.1, Finset.card_image_le.trans ?_, ?_⟩
  · have : 2⁻¹ ^ s * (L.card : ℝ≥0∞) ≤ Z ^ k := calc
      _ = ∑ _ ∈ L, (2⁻¹ : ℝ≥0∞) ^ s := by simp [mul_comm]
      _ ≤ ∑ w ∈ L, ∏ t, (2⁻¹ : ℝ≥0∞) ^ (w t).1.2 := Finset.sum_le_sum fun w m => by
        rw [Finset.prod_pow_eq_pow_sum]; exact anti (Finset.mem_filter.1 m).2
      _ ≤ (∑ w ∈ fin.toFinset, (2⁻¹ : ℝ≥0∞) ^ w.1.2) ^ k := by
        rw [Finset.sum_pow']; exact Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
      _ ≤ _ := by gcongr; exact (ENNReal.sum_le_tsum _).trans h
    rw [← ENNReal.inv_pow, ENNReal.inv_mul_le_iff (by simp) (by simp)] at this
    exact_mod_cast this
  · rintro _ ⟨w, l, a, b, rfl⟩
    exact Finset.mem_image.2 ⟨fun t => ⟨(w t, l t), a t⟩, Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun t =>
      fin.mem_toFinset.2 (anti ((Finset.single_le_sum (f := l) (by simp) (Finset.mem_univ t)).trans b)), b⟩, rfl⟩

end Phrase

theorem bdd_one [DecidableEq A] (h : 1 ≤ b) : Bdd b (1 : Matrix A A ℤ) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp <;> linarith

theorem bdd_mul [Fintype A] {X : Matrix R A ℤ} {Y : Matrix A C ℤ} (h : Bdd b X) (h' : Bdd b Y) (c : card A ≤ b) : Bdd (b ^ 3) (X * Y) := fun _ _ =>
  (abs_sum_le_card (fun _ => abs_mul_le (h _ _) (h' _ _)) (mul_self_nonneg b) c).trans_eq (by ring)

def cols (f : Matrix R (A × C) ℤ) (a : A) : Matrix R C ℤ := .of fun r y => f r (a, y)

variable (T q b x) in
def Funnel (f : Matrix R (A × (Fin k → ι)) ℤ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P) (s : ℕ) (O : P → Matrix R (Fin k → ι) ℤ), card P ≤ b ∧ 2 ^ s ≤ b ∧ log (card P) + q * s ≤ x ∧
    (∀ u, Bdd b (O u)) ∧ ∀ a, Sums {Y | ∃ (u : P) (X : Bob ι k), Phrase T s X ∧ Bdd b X ∧ Y = O u * X} b (cols f a)

open Classical in
def wrap {K : Type} [CommRing K] [Fintype J] [Fintype W] [Fintype A] [Fintype R] (Y : J → R' → R → Prop) (α : J → W → A → C → Prop) (X : W → Bob ι k)
    (f : Matrix R (A × (Fin k → ι)) K) : Matrix R' (C × (Fin k → ι)) K :=
  .of fun r c => ∑ u, ∑ w, ∑ a, if α u w a c.1 then ∑ y, (∑ r', if Y u r r' then f r' (a, y) else 0) * X w y c.2 else 0

namespace Funnel
variable {f : Matrix R (A × (Fin k → ι)) ℤ}

theorem one_le (h : Funnel T q b x f) : 1 ≤ b := let ⟨_, _, _, _, _, _, h, _⟩ := h; (one_le_pow₀ one_le_two).trans h

theorem mono (h : Funnel T q b x f) (hb : b ≤ b') (hx : x ≤ y) : Funnel T q b' y f := by
  obtain ⟨P, _, n, s, O, h1, h2, h3, h4, h⟩ := h
  exact ⟨P, _, n, s, O, h1.trans hb, h2.trans hb, h3.trans hx, fun u => (h4 u).mono hb, fun a =>
    (h a).mono (fun _ ⟨u, X, p, c, e⟩ => ⟨u, X, p, c.mono hb, e⟩) hb⟩

theorem bdd (h : Funnel T q b x f) (c : card (Fin k → ι) ≤ b) : Bdd (b ^ 4) f := fun r ⟨a, y⟩ => by
  have := h.one_le
  obtain ⟨P, _, _, s, O, -, -, -, o, h⟩ := h
  obtain ⟨n, l, h⟩ := (h a).ind (fun n X => |(X r y : ℝ)| ≤ n * b ^ 3) (by simp) <| by
    rintro n z _ ⟨u, X, -, p, rfl⟩ h
    grw [Matrix.add_apply, Int.cast_add, abs_add_le, h, bdd_mul (o u) p c r y]; linarith
  exact h.trans (by rw [pow_succ' b 3]; gcongr)

theorem one [Fintype A] [DecidableEq A] [Nonempty A] : Funnel T q (card A) (log (card A)) (1 : Arr A (Fin k → ι) A (Fin k → ι) ℤ) := by
  have : (1 : ℝ) ≤ card A := mod_cast Fintype.card_pos
  exact ⟨A, _, ‹_›, 0, cols 1, le_rfl, by rwa [pow_zero], by simp, fun _ _ _ => bdd_one this _ _, fun a =>
    .mono (.of_mem (by exact ⟨a, 1, .one, bdd_one this, by simp⟩)) subset_rfl this⟩

protected theorem wrap [Fintype J] [Nonempty J] [Fintype W] [Fintype A] [Fintype R] (h : Funnel T q b x f) (Y : J → R' → R → Prop) (α : J → W → A → C → Prop)
    {X : W → Bob ι k} (hX : ∀ u w a c, α u w a c → Phrase T s' (X w)) (bX : ∀ w, Bdd b (X w)) (hJ : card J ≤ b) (hW : card (J × W × A) ≤ b) (hR : card R ≤ b)
    (hB : card (Fin k → ι) ≤ b) (hs : 2 ^ s' ≤ b) : Funnel T q (b ^ 3) (x + log (card J) + q * s') (wrap Y α X f) := by
  classical
  have b1 := h.one_le
  have b2 : b * b ≤ b ^ 3 := by nlinarith
  obtain ⟨P, _, _, s, O, h1, h2, h3, h4, h⟩ := h
  let Y' u : Matrix R' R ℤ := .of fun r r' => if Y u r r' then 1 else 0
  refine ⟨J × P, inferInstance, inferInstance, s + s', fun u => Y' u.1 * O u.2, le_trans (by simp; gcongr) b2, le_trans (by rw [pow_add]; gcongr) b2,
    by simp [Real.log_mul]; linarith, fun u => bdd_mul (fun _ _ => by dsimp [Y']; split_ifs <;> simp <;> linarith) (h4 _) hR, fun c => ?_⟩
  have : cols (wrap Y α X f) c = ∑ t : J × W × A, if α t.1 t.2.1 t.2.2 c then Y' t.1 * cols f t.2.2 * X t.2.1 else 0 := by
    ext r y; simp [cols, wrap, Fintype.sum_prod_type, Matrix.sum_apply, apply_ite (fun M : Matrix _ _ ℤ => M r y), Matrix.mul_apply, Y']
  rw [this]
  refine .mono (.sum (b := b * 1) fun ⟨u, w, a⟩ => ?_) subset_rfl (le_trans (by rw [mul_one]; gcongr) b2)
  split_ifs with m
  · refine (h a).bind (fun M => Y' u * M * X w) (by simp [Matrix.mul_add, Matrix.add_mul]) zero_le_one ?_
    rintro _ ⟨p, Z, z, d, rfl⟩
    exact .of_mem ⟨(u, p), _, z.mul (hX _ _ _ _ m), bdd_mul d (bX w) hB, by simp [Matrix.mul_assoc]⟩
  · exact .zero (by linarith)

theorem shuffle [Fintype J] [Nonempty J] {f : Matrix R (A × (Fin i → ι)) ℤ} {g : Matrix R' (A' × (Fin j → ι)) ℤ} (h : Funnel T q b x f)
    (h' : Funnel T q b y g) (hJ : card J ≤ b) (e : J → Fin i ⊕ Fin j ≃ Fin k) (ρ : J → R'' → R × R') (a : J → C → A × A') :
    Funnel T q (b ^ 3) (x + y + log (card J)) (.of fun r (c : C × _) =>
      ∑ u, (f ⊗ₖ g) (ρ u r) (((a u c.1).1, (deal (e u) c.2).1), (a u c.1).2, (deal (e u) c.2).2)) := by
  have b1 := h.one_le
  have b2 : b * b ≤ b ^ 3 := by nlinarith
  obtain ⟨P, _, _, s, O, h1, h2, h3, h4, h⟩ := h
  obtain ⟨P', _, _, s', O', g1, g2, g3, g4, h'⟩ := h'
  let φ u (X : Matrix R (Fin i → ι) ℤ) (Y : Matrix R' (Fin j → ι) ℤ) := (X ⊗ₖ Y).submatrix (ρ u) (deal (e u))
  refine ⟨J × P × P', inferInstance, inferInstance, s + s', fun u => φ u.1 (O u.2.1) (O' u.2.2), by simp [pow_three]; gcongr,
    le_trans (by rw [pow_add]; gcongr) b2, by simp [Real.log_mul]; linarith, fun u _ _ => (abs_mul_le (h4 _ _ _) (g4 _ _ _)).trans b2, fun c => ?_⟩
  rw [show cols _ c = ∑ u, φ u (cols f (a u c).1) (cols g (a u c).2) by ext; rw [Matrix.sum_apply]; rfl]
  refine .mono (.sum (b := b * (b * 1)) fun u => ?_) subset_rfl (by rw [mul_one, pow_three]; gcongr)
  refine (h _).bind (φ u · _) (fun _ _ => by ext; simp [φ, add_mul]) (by linarith) ?_
  rintro _ ⟨p, X, w, d, rfl⟩
  refine (h' _).bind (φ u _) (fun _ _ => by ext; simp [φ, mul_add]) zero_le_one ?_
  rintro _ ⟨p', Y, w', d', rfl⟩
  exact .of_mem ⟨(u, p, p'), _, w.shuffle w' (e u), fun _ _ => (abs_mul_le (d _ _) (d' _ _)).trans b2, by
    simp only [φ, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]⟩

theorem net [Nonempty ι] {f : Arr A (Fin k → ι) A' (Fin k → ι) ℤ} (h : Funnel T q b x f) {Z : ℕ} (hZ : T.mass ≤ Z) (Z0 : 0 < Z) (hq : 0 ≤ q)
    (hB : card (Fin k → ι) ≤ b) (bZ : Z ^ k ≤ b) : Net 1 q 0 (b ^ 6) (x + k * (log (card ι) + q * log Z)) f := by
  classical
  have b1 := h.one_le
  obtain ⟨P, _, _, s, O, h1, h2, h3, h4, h⟩ := h
  obtain ⟨G₀, g1, g2⟩ := Phrase.count hZ k s
  let G := {X : G₀ // Bdd b X.1}
  have : Nonempty G := ⟨⟨1, g2 _ .one⟩, bdd_one b1⟩
  have g1 : (card G : ℝ) ≤ 2 ^ s * Z ^ k := mod_cast (Fintype.card_subtype_le _).trans (by simpa)
  choose α a1 a2 using fun a => ((h a).mono (S' := .range fun u : P × G => O u.1 * u.2.1.1)
    (by rintro _ ⟨u, X, p, d, rfl⟩; exact ⟨⟨u, ⟨X, g2 _ p⟩, d⟩, rfl⟩) le_rfl).coeffs
  have U : HasTwoPartyFactorization b (card G) (.of fun i j => ∑ X : G, α j.1 (i.1, X) * X.1.1 i.2 j.2 : Arr A _ P _ ℤ) :=
    .intro (fun X u a => α a (u, X)) (fun X => X.1.1) rfl (fun _ _ _ => a1 _ _) (fun X => X.2) fun _ _ => rfl
  have V : HasTwoPartyFactorization b (card ((Fin k → ι) × (Fin k → ι))) (.of fun i j => O j.1 i j.2 : Arr P _ A' _ ℤ) :=
    .intro (J := (Fin k → ι) × (Fin k → ι)) (fun g i u => O u (i, g.1) g.2) (fun g i j => if g = (i, j) then 1 else 0) rfl (fun _ _ _ => h4 _ _ _)
      (fun _ _ _ => bdd_one b1 _ _) (by simp)
  refine ⟨_, _, _, _, Fintype.card_pos, Fintype.card_pos, Fintype.card_pos, Fintype.card_pos, ?_,
    (Ladder.intro U V rfl rfl ?_).mono (le_self_pow₀ b1 (by simp)), ?_⟩
  · grw [Fintype.card_prod, Nat.cast_mul, h1, hB, hB, hB, g1, h2, bZ]; linarith
  · ext r ⟨a, y⟩
    refine (congrFun₂ (a2 a) r y).trans ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm.trans (by simp only [mul_left_comm])
  · have := Real.log_le_log (by positivity) g1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    grw [this, Real.log_le_sub_one_of_pos two_pos]
    simp; linarith

end Funnel
end Maass.HardSubspace₂.MatrixWeightRulesCost
