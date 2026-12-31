import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.ThreeCircles
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Operators

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ} {a b : Bop K} {z : P}

theorem IsOper.exists_linearMap {A : σ → (P → Cl) → P → Cl} (h : IsOper A) :
    ∃ B : σ → (P → Cl) →ₗ[Cl] P → Cl, ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → B i f = A i f :=
  let ⟨𝕜, h⟩ := h.linear
  (h.mono fun _ h => Lam.exists_linear <| (eventually_ge_atTop 𝕜).mono fun _ l _ a =>
    ⟨fun _ => (h _ l).add a, fun _ m => (h _ l).smul m a⟩).choice

namespace Jets

variable (J : Jets K P) {X : Type} {𝔉 : Filter (σ × X)} {A : σ → (P → Cl) → P → Cl}

variable (𝔉) in
structure Pairing where
  pull {p : σ → Prop} : (∀ᶠ i in σ.𝒰, p i) → ∀ᶠ x in 𝔉, p x.1
  Rel : (∀ x : σ × X, J.Idx x.1 → Cl) → Bop K → Prop
  zero : Rel 0 0
  add {φ ψ a b} : Rel φ a → Rel ψ b → Rel (φ + ψ) (a + b)
  mul {φ a q} : Rel φ a → Ordinary q → Rel (fun x => q x.1 *ᵥ φ x) (ordOp K J.chart q * a)
  sound {φ a t} : Rel φ a → (∀ᶠ x in 𝔉, ‖φ x‖₊ ≤ size t x.1) → ‖a‖ ≤ (ℓ : ℝ) ^ t
  closed {φ a} : (∀ t, ∃ ψ b, Rel ψ b ∧ (∀ᶠ x in 𝔉, ‖φ x - ψ x‖₊ ≤ size t x.1) ∧ ‖a - b‖ ≤ (ℓ : ℝ) ^ t) → Rel φ a

private theorem ultra {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y w : E} {r} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) (e : w = x + y) : ‖w‖ ≤ r :=
  e ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)

private theorem ultra' {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y w : E} {r} (a : ‖x‖₊ ≤ r) (b : ‖y‖₊ ≤ r) (e : w = x + y) :
    ‖w‖₊ ≤ r := ultra (r := r) a b e

theorem exists_mulVec_le {q : ∀ i, Matrix (J.Idx i) (J.Idx i) Cl} (o : Ordinary q) :
    ∃ c : ℝ, ‖ordOp K J.chart q‖ ≤ (ℓ : ℝ) ^ c ∧ ∀ᶠ i in σ.𝒰, ∀ v, ‖q i *ᵥ v‖₊ ≤ size c i * ‖v‖₊ := by
  obtain ⟨r, p, h⟩ := o.exists_le
  have e := Real.rpow_logb ell_pos_real one_lt_ell_real.ne' p
  refine ⟨_, (norm_ordOp_le _ p.le h).trans e.ge, h.mono fun i h v => pi_nnnorm_le_iff.2 fun u => ?_⟩
  exact Adic.norm_dotProduct_le (r := size _ i) (s := ‖v‖) (by positivity) (by positivity) (by simpa [coe_size_eq_pow, e] using h u) (norm_le_pi_norm v)

theorem exists_pairing {β : Type} (e : Tendsto Prod.fst 𝔉 σ.𝒰) (v : ∀ x : σ × X, β → J.Idx x.1 → Cl) (s : β → Bop K)
    (h : ∀ Y ∈ 𝔉, Spanned J.chart (fun i => (fun x => v (i, x)) '' {x | (i, x) ∈ Y}) s) : ∃ p : J.Pairing 𝔉, ∀ n, p.Rel (v · n) (s n) := by
  classical
  let T (φ : ∀ x : σ × X, J.Idx x.1 → Cl) (a : Bop K) := ∃ q : β →₀ ∀ i, Matrix (J.Idx i) (J.Idx i) Cl, (∀ n, Ordinary (q n)) ∧
    (∀ x, φ x = q.sum fun n m => m x.1 *ᵥ v x n) ∧ a = q.sum fun n m => ordOp K J.chart m * s n
  have z : ordOp K J.chart 0 = 0 := ordOp_zero _
  have base {φ a} (h : T φ a) (t) : ∃ ψ b, T ψ b ∧ (∀ᶠ x in 𝔉, ‖φ x - ψ x‖₊ ≤ size t x.1) ∧ ‖a - b‖ ≤ (ℓ : ℝ) ^ t :=
    ⟨φ, a, h, by simp, by rw [sub_self, norm_zero]; positivity⟩
  refine ⟨⟨e.eventually, fun φ a => ∀ t, ∃ ψ b, T ψ b ∧ (∀ᶠ x in 𝔉, ‖φ x - ψ x‖₊ ≤ size t x.1) ∧ ‖a - b‖ ≤ (ℓ : ℝ) ^ t,
    base ⟨0, fun _ => .zero, by simp⟩, fun h k t => ?_, fun {φ a m} h o t => ?_, fun {φ a t} k l => ?_, fun h t => ?_⟩, fun n => base ?_⟩
  · obtain ⟨⟨φ, a, ⟨q, o, e, f⟩, l, n⟩, ψ, b, ⟨q', o', e', f'⟩, l', n'⟩ := And.intro (h t) (k t)
    refine ⟨φ + ψ, a + b, ⟨q + q', fun n => (o n).add (o' n), by simp [Finsupp.sum_add_index', add_mulVec, e, e'], ?_⟩,
      (l.and l').mono fun _ h => ultra' h.1 h.2 (add_sub_add_comm ..), ultra n n' (add_sub_add_comm ..)⟩
    rw [f, f', Finsupp.sum_of_support_subset _ Finsupp.support_add, Finsupp.sum_of_support_subset q (Finset.subset_union_left (s₂ := q'.support)),
      Finsupp.sum_of_support_subset q' (Finset.subset_union_right (s₁ := q.support)), ← Finset.sum_add_distrib]
    · exact Finset.sum_congr rfl fun n _ => by rw [← add_mul, ← ordOp_add _ (o n) (o' n)]; rfl
    all_goals simp [z]
  · obtain ⟨c, x, y⟩ := J.exists_mulVec_le o
    obtain ⟨ψ, b, ⟨q, o', f, f'⟩, l, n⟩ := h (t - c)
    refine ⟨fun x => m x.1 *ᵥ ψ x, ordOp K J.chart m * b, ⟨m • q, fun n => o.mul (o' n), fun x => ?_, ?_⟩, ?_, ?_⟩
    · rw [Finsupp.sum_smul_index (by simp)]; simp [f, Finsupp.sum, mulVec_sum]
    · rw [Finsupp.sum_smul_index (by simp [z]), f', Finsupp.mul_sum]
      exact Finsupp.sum_congr fun n _ => by rw [← mul_assoc, ← ordOp_mul _ o (o' n)]; rfl
    · filter_upwards [l, e.eventually y] with x l y; grw [← mulVec_sub, y, l, ← size_add, add_sub_cancel]
    · grw [← mul_sub, norm_mul_le, x, n, ← Real.rpow_add ell_pos_real, add_sub_cancel]
  · obtain ⟨ψ, b, ⟨q, o, f, rfl⟩, l', n⟩ := k t
    refine ultra n ((h _ (l.and l')).size_le (fun n _ => o n) 1 (.of_forall fun i => ?_)) (sub_add_cancel ..).symm
    rintro _ ⟨x, ⟨l, l'⟩, rfl⟩; rw [one_mul]
    exact ultra' l ((nnnorm_neg _).trans_le l') (by simp [f, Finsupp.sum])
  · obtain ⟨ψ, b, k, l, n⟩ := h t
    obtain ⟨χ, c, k, l', n'⟩ := k t
    exact ⟨χ, c, k, (l.and l').mono fun _ h => ultra' h.1 h.2 (by simp), ultra n n' (by simp)⟩
  · refine ⟨.single n fun _ => 1, fun m => ?_, by simp, by simp [z, J.chart_one]⟩
    rw [Finsupp.single_apply]; split_ifs; exacts [.one, .zero]

def jetDeterminingPoints : Set P := ⋃ (R : ℕ) (n : ℕ), (J.exists_detects R n).choose

theorem countable_test_points : J.jetDeterminingPoints.Countable := Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Finset.countable_toSet _

variable (A z) in
structure Approx where
  R : ℕ
  S : ℝ → Finset P
  q : ℝ → P → ∀ i, Matrix (J.Idx i) (J.Idx i) Cl
  mem (u : ℝ) : ∀ y ∈ S u, y ∈ J.jetDeterminingPoints
  ord (u : ℝ) (y : P) : Ordinary (q u y)
  le (u : ℝ) (𝕜 : Coef) (t : ℝ) : ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P R) fun _ => size t i, ‖J.jetMap i z (A i f) - J.test (S u) (q u) i f‖₊ ≤ size (t - u) i

theorem nonempty_approx (h : IsOper A) (z) : Nonempty (J.Approx z A) := by
  obtain ⟨B, e⟩ := h.exists_linearMap
  obtain ⟨R₀, m⟩ := exists_region z
  obtain ⟨R, c, b⟩ := h.bound R₀
  suffices ∀ u, ∃ S q, (∀ y ∈ S, y ∈ J.jetDeterminingPoints) ∧ (∀ y, Ordinary (q y)) ∧ ∀ 𝕜 t, ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P (R + 1)) fun _ => size t i,
      ‖J.jetMap i z (A i f) - J.test S q i f‖₊ ≤ size (t - u) i by choose S q a b c using this; exact ⟨_, S, q, a, b, c⟩
  intro u
  obtain ⟨n, l⟩ := exists_nat_ge (c + (u + 1) + Fintype.card (Var P) * (R₀ + 1))
  obtain ⟨S, p, d, C⟩ : ∃ S : Finset P, (∀ y ∈ S, y ∈ J.jetDeterminingPoints) ∧ ∃ d, J.Detects S R d n :=
    ⟨_, fun _ m => Set.mem_iUnion₂.2 ⟨R, n, m⟩, (J.exists_detects R n).choose_spec⟩
  obtain ⟨𝕜, hz, hS, k, -⟩ := ((Coef.eventually_has z).and ((S.eventually_all.2 fun y _ => Coef.eventually_has y).and h.eventually)).exists
  obtain ⟨q, D, o, r⟩ := exists_ordinary (fun i => Sec 𝕜 (region P (R + 1)) fun _ => size (u + 1) i) S (fun y i => J.jetMap i y)
    (fun i => J.jetMap i z ∘ₗ B i) (t := u + 1 - d) (C := 1) <| by
      filter_upwards [e, b, k, C.le (u + 1)] with i e b k w
      refine ⟨size (u + 1) i * size (Fintype.card (Var P) * (↑(R + 1) + 1)) i, fun f a => ⟨fun y m => ⟨J.jetMap_mem a.1 (hS y m) i, ?_⟩, ?_⟩⟩
      · rw [J.jetMap_eq a.1]; exact J.jet_le a (region_mono R.le_succ (C.mem y m))
      rw [LinearMap.comp_apply, e _ _ a.1]; refine ⟨J.jetMap_mem (k.isFn a.1) hz i, fun s => ?_⟩
      grw [J.jetMap_eq (k.isFn a.1), J.jet_le ⟨k.isFn a.1, b _ _ f ⟨a.1, w _ f a s⟩⟩ m, ← size_add, ← size_add, size_le_one]; linarith
  refine ⟨S, q, p, o, fun 𝕜' t => ?_⟩
  obtain ⟨_, x, d⟩ := exists_descends P 𝕜 𝕜'
  filter_upwards [e, r, mul_size_le ((∑ j, ‖x j‖₊) * (D * ℓ)) (show t - (u + 1) < t - u by simp)] with i e r l f a
  rw [← e _ _ a.1]; change ‖(J.jetMap i z ∘ₗ B i - J.test S q i) f‖₊ ≤ _
  obtain ⟨f, k, rfl⟩ := d.of_sec (by simp) a
  grw [map_sum, nnnorm_sum_le, ← l, mul_assoc, Finset.sum_mul]; gcongr with j
  rw [map_smul, nnnorm_smul]; gcongr
  exact linear_le _ (size_pos ..) (fun f m => by simpa [test] using r.2 f m) (by simpa only [← size_add, sub_add_cancel] using k j)

variable {J}

def Approx.value (T : J.Approx z A) (s : P → Bop K) (u : ℝ) : Bop K := ∑ y ∈ T.S u, ordOp K J.chart (T.q u y) * s y

variable (𝔉) in
def IsBounded (F : σ × X → P → Cl) : Prop := ∃ 𝕜, ∀ R, ∃ t, ∀ᶠ x in 𝔉, F x ∈ Sec 𝕜 (region P R) fun _ => size t x.1

variable {F G : σ × X → P → Cl} {s s' : P → Bop K}

theorem IsBounded.isFn (h : IsBounded 𝔉 F) : ∀ᶠ 𝕜 in atTop, ∀ᶠ x in 𝔉, IsFn 𝕜 (F x) :=
  let ⟨𝕜, h⟩ := h; let ⟨_, h⟩ := h 0; (eventually_ge_atTop 𝕜).mono fun _ l => h.mono fun _ h => h.1.mono l

namespace Pairing

variable (p : J.Pairing 𝔉) {φ ψ : ∀ x : σ × X, J.Idx x.1 → Cl}

theorem neg (h : p.Rel φ a) : p.Rel (-φ) (-a) := by simpa [neg_mulVec, J.chart_one, Pi.neg_def] using p.mul h Ordinary.one.neg

theorem near (h : p.Rel φ a) (k : p.Rel ψ b) (l : ∀ᶠ x in 𝔉, ‖φ x - ψ x‖₊ ≤ size t x.1) : ‖a - b‖ ≤ (ℓ : ℝ) ^ t := by
  simp only [sub_eq_add_neg] at l ⊢; exact p.sound (p.add h (p.neg k)) l

theorem sum {E : Finset α} {φ : α → ∀ x : σ × X, J.Idx x.1 → Cl} {a : α → Bop K} (h : ∀ n ∈ E, p.Rel (φ n) (a n)) :
    p.Rel (fun x => ∑ n ∈ E, φ n x) (∑ n ∈ E, a n) := by
  rw [← Finset.sum_fn]; induction E using Finset.cons_induction <;> simp_all [p.zero, p.add]

theorem complete {ψ : ℝ → ∀ x : σ × X, J.Idx x.1 → Cl} {b : ℝ → Bop K} (h : ∀ u, p.Rel (ψ u) (b u))
    (l : ∀ u, ∀ᶠ x in 𝔉, ‖φ x - ψ u x‖₊ ≤ size (t - u) x.1) : ∃ a, Tendsto b atTop (𝓝 a) ∧ p.Rel φ a := by
  have k {u v} (e : u ≤ v) : ‖b v - b u‖ ≤ (ℓ : ℝ) ^ (t - u) := p.near (h v) (h u) <| ((l u).and (l v)).mono fun _ l =>
    ultra' l.1 ((nnnorm_neg _).trans_le (l.2.trans (by gcongr))) (by abel)
  obtain ⟨a, e⟩ := cauchySeq_tendsto_of_complete (u := b) <| Metric.cauchySeq_iff'.2 fun ε e => by
    obtain ⟨u, l⟩ := (tendsto_ell_rpow.eventually_lt_const e).exists
    exact ⟨t - u, fun v e => by grw [dist_eq_norm, k e, sub_sub_cancel]; exact l⟩
  exact ⟨a, e, p.closed fun u => ⟨_, _, h (t - u), by simpa using l (t - u),
    le_of_tendsto (e.sub_const _).norm ((eventually_ge_atTop (t - u)).mono fun _ e => by simpa using k e)⟩⟩

theorem rel_value (T : J.Approx z A) (h : ∀ y ∈ J.jetDeterminingPoints, p.Rel (fun x => J.jetMap x.1 y (F x)) (s y)) (u) :
    p.Rel (fun x => J.test (T.S u) (T.q u) x.1 (F x)) (T.value s u) := by
  simpa [test, Approx.value] using p.sum fun y m => p.mul (h y (T.mem u y m)) (T.ord u y)

theorem exists_limit (T : J.Approx z A) (b : IsBounded 𝔉 F) (h : ∀ y ∈ J.jetDeterminingPoints, p.Rel (fun x => J.jetMap x.1 y (F x)) (s y)) :
    ∃ a, Tendsto (T.value s) atTop (𝓝 a) ∧ p.Rel (fun x => J.jetMap x.1 z (A x.1 (F x))) a :=
  let ⟨𝕜, b⟩ := b; let ⟨t, b⟩ := b T.R
  p.complete (p.rel_value T h) fun u => (b.and (p.pull (T.le u 𝕜 t))).mono fun _ h => h.2 _ h.1

structure Like (F : σ × X → P → Cl) (s : P → Bop K) : Prop where
  bounded : IsBounded 𝔉 F
  rel (z : P) : p.Rel (fun x => J.jetMap x.1 z (F x)) (s z)

theorem lies {F : κ → σ × X → P → Cl} {s : κ → P → Bop K} {Λ} (h : ∀ k, p.Like (F k) (s k)) (l : ∀ᶠ x in 𝔉, (F · x) ∈ Λ x.1) : J.Lies Λ s := fun E q o w => by
  refine (p.sound (p.sum fun n m => p.mul ((h n.1).rel n.2) (o n m)) ?_).trans_eq (Real.rpow_zero _)
  choose 𝕜 k using fun k => (h k).bounded.isFn.exists
  filter_upwards [l, p.pull w, E.eventually_all.2 fun n _ => k n.1] with x l w k
  rw [size_zero, Finset.sum_congr rfl fun n m => by rw [J.jetMap_eq (k n m)]]; exact w _ ⟨_, l, rfl⟩

namespace Like

variable {p}

theorem isIn (h : p.Like F s) {Λ} (l : ∀ᶠ x in 𝔉, F x ∈ Λ x.1) : J.In Λ s :=
  ((p.lies (Λ := fun i => {f | f () ∈ Λ i}) (fun _ => h) l).apply ()).mono (.of_forall fun _ => Set.forall_mem_image.2 fun _ m => m)

theorem bdd (h : p.Like F s) (l : ∀ᶠ x in 𝔉, ∀ z ∈ region P R, ‖F x z‖₊ ≤ size t x.1) : J.Bdd R t s :=
  let ⟨𝕜, k⟩ := h.bounded.isFn.exists; In.bdd (𝕜 := 𝕜) (h.isIn (k.and l))

theorem exists_bdd (h : p.Like F s) (R) : ∃ t, J.Bdd R t s := let ⟨_, b⟩ := h.bounded; (b R).imp fun _ b => h.bdd (b.mono fun _ b => b.2)

protected theorem zero : p.Like (fun _ => 0) 0 := ⟨⟨⊥, fun _ => ⟨0, by simp⟩⟩, fun _ => by simp only [map_zero]; exact p.zero⟩

protected theorem add (h : p.Like F s) (k : p.Like G s') : p.Like (fun x => F x + G x) (s + s') := by
  obtain ⟨⟨𝕜, a⟩, 𝕜', b⟩ := And.intro h.bounded k.bounded
  refine ⟨⟨𝕜 ⊔ 𝕜', fun R => ?_⟩, fun z => by simp only [map_add]; exact p.add (h.rel z) (k.rel z)⟩
  obtain ⟨⟨t, a⟩, u, b⟩ := And.intro (a R) (b R)
  exact ⟨t ⊔ u, (a.and b).mono fun _ h => add_mem (Sec_mono le_rfl (by simp) (sec_enlarge h.1 le_sup_left)) (Sec_mono le_rfl (by simp) (sec_enlarge h.2 le_sup_right))⟩

protected theorem neg (h : p.Like F s) : p.Like (fun x => -F x) (-s) :=
  ⟨by simpa only [IsBounded, neg_mem_iff] using h.bounded, fun z => by simp only [map_neg]; exact p.neg (h.rel z)⟩

protected theorem sub (h : p.Like F s) (k : p.Like G s') : p.Like (fun x => F x - G x) (s - s') := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem eq_of_null (h : p.Like F s) (k : p.Like G s') (l : ∀ R t, ∀ᶠ x in 𝔉, ∀ z ∈ region P R, ‖F x z - G x z‖₊ ≤ size t x.1) : s = s' :=
  funext fun z => sub_eq_zero.1 (apply_eq_zero_of_bdd (s := s - s') (z := z) (level_le.1 le_rfl) fun t => (h.sub k).bdd (l _ t))

theorem unique {s s' : J.Fun} (h : p.Like F s) (k : p.Like F s') : s = s' := DFunLike.ext' (h.eq_of_null k (by simp))

end Like

theorem exists_like (b : IsBounded 𝔉 F) (h : ∀ y ∈ J.jetDeterminingPoints, p.Rel (fun x => J.jetMap x.1 y (F x)) (s y)) :
    ∃ s' : J.Fun, p.Like F s' ∧ ∀ y ∈ J.jetDeterminingPoints, s' y = s y := by
  choose s' _ k using fun z => p.exists_limit (J.nonempty_approx .id z).some b h
  exact ⟨.mk s' (Like.exists_bdd ⟨b, k⟩), ⟨b, k⟩, fun y m => sub_eq_zero.1 (eq_zero_of_forall_rpow fun _ => p.near (k y) (h y m) (by simp))⟩

theorem like_of_rel_test_points {s : J.Fun} (b : IsBounded 𝔉 F) (h : ∀ y ∈ J.jetDeterminingPoints, p.Rel (fun x => J.jetMap x.1 y (F x)) (s y)) : p.Like F s := by
  obtain ⟨s', k, e⟩ := p.exists_like b h
  suffices ⇑s' = s from this ▸ k
  refine funext fun z => sub_eq_zero.1 (apply_eq_zero_of_bdd (J := J) (s := ⇑(s' - s)) (level_le.1 le_rfl) fun t => ?_)
  obtain ⟨u, b⟩ := (s' - s).exists_bdd (level z + 1)
  obtain ⟨n, l⟩ := exists_nat_ge (u - t)
  obtain ⟨c, C⟩ := (J.exists_detects (level z) n).choose_spec
  exact (b.small C fun y m => by simp [e y (Set.mem_iUnion₂.2 ⟨_, n, m⟩)]; positivity).mono le_rfl (by linarith)

end Pairing

theorem Fun.exists_pairing (s : J.Fun) : ∃ (𝔉 : Filter (σ × (P → Cl))) (p : J.Pairing 𝔉), p.Like (·.2) s ∧
    ∀ R t, J.Bdd (R + 1) t s → ∀ᶠ x in 𝔉, x.2 ∈ Sec ⊥ (region P R) fun _ => size t x.1 := by
  let 𝔉 : Filter (σ × (P → Cl)) := comap Prod.fst σ.𝒰 ⊓
    ⨅ e : {e : ℕ × ℝ // J.Bdd (e.1 + 1) e.2 s}, 𝓟 {x | x.2 ∈ Sec ⊥ (region P e.1.1) fun _ => size e.1.2 x.1}
  have k (R t) (h : J.Bdd (R + 1) t s) : ∀ᶠ x in 𝔉, x.2 ∈ Sec ⊥ (region P R) fun _ => size t x.1 :=
    mem_inf_of_right (mem_iInf_of_mem ⟨(R, t), h⟩ (by exact fun _ => id))
  obtain ⟨p, h⟩ := J.exists_pairing (𝔉 := 𝔉) (tendsto_comap.mono_left inf_le_left) (fun x z => J.jetMap x.1 z x.2) s fun Y m => by
    obtain ⟨⟨I, E⟩, ⟨m, f⟩, l⟩ := (((basis_sets _).comap _).inf (hasBasis_iInf_principal_finite _)).mem_iff.1 m
    dsimp only at m f l
    have := s.isIn f.toFinset (R := fun e => e.1.1) (t := fun e => e.1.2) fun e _ => e.2
    refine Spanned.mono this (eventually_of_mem m fun i m => ?_)
    rintro _ ⟨g, ⟨a, b⟩, rfl⟩
    exact ⟨g, l ⟨m, Set.mem_iInter₂.2 fun e m => b e (by simpa)⟩, funext (J.jetMap_eq a i)⟩
  exact ⟨𝔉, p, ⟨⟨⊥, fun R => (s.exists_bdd _).imp (k R)⟩, h⟩, k⟩

end Jets

end SteinbergRankThree.Lam
