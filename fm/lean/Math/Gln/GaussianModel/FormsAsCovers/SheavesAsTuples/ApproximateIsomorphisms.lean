import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.GradingAction

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

variable {L : Lin} {ι X : Type} [Fintype ι] [Fintype X] {η η' : ℝ}

structure IsTuple (p : Op L) (x : ι → Op L) : Prop where
  idem : p * p = p
  left (i) : p * x i = x i
  right (i) : x i * p = x i

omit [Fintype ι] in
theorem Grading.isTuple {A P} (G : Grading (L := L) A P) (a : ι → Op L) : IsTuple G.total fun i => G.gr (a i) := by constructor <;> simp

omit [Fintype ι] in
theorem IsTuple.conj {p α β : Op L} {x : ι → Op L} (t : IsTuple p x) (h : β * α * p = p) : IsTuple (α * p * β) fun i => α * x i * β := by
  have e {y z} (l : p * z = z) : α * y * β * (α * z * β) = α * (y * z) * β := by
    conv_rhs => rw [← l, ← h]
    conv_lhs => rw [← l]
    noncomm_ring
  exact ⟨by rw [e t.idem, t.idem], fun i => by rw [e (t.left i), t.left], fun i => by rw [e t.idem, t.right]⟩

theorem sum_mul_sum_diag {a b : X → Op L} (h : Pairwise fun x y => a x * b y = 0) : (∑ x, a x) * ∑ x, b x = ∑ x, a x * b x := by
  rw [sum_mul_sum]; exact sum_congr rfl fun x _ => Fintype.sum_eq_single x fun _ n => h n.symm

variable [Tensor L] [Complete L] [Products L]

theorem norm_sum_blocks {R : Type} [OpField R] {p p' θ : X → R} (o : OrthogonalIdempotents p) (o' : OrthogonalIdempotents p') (h : ∀ x, p' x * θ x * p x = θ x) :
    ‖∑ x, θ x‖ = ∑ x, ‖θ x‖ := by
  classical
  rw [← funext h]
  induction (univ : Finset X) using Finset.induction with
  | empty => simp
  | insert x s n k =>
    rw [sum_insert n, sum_insert n, ← k]
    exact rank_add_of_blocks (e := p' x) (f := p x) (by simp [← mul_assoc, o'.mul_eq]) (by simp [mul_sum, ← mul_assoc, o'.mul_eq, n])
      (by simp [mul_assoc, o.mul_eq]) (by simp [sum_mul, mul_assoc, o.mul_eq, n])

theorem norm_sum_orth {R : Type} [OpField R] {p : X → R} (o : OrthogonalIdempotents p) : ‖∑ x, p x‖ = ∑ x, ‖p x‖ := norm_sum_blocks o o fun x => by simp [(o.idem x).eq]

namespace NearIso
variable {p p' p'' α β c : Op L} {x x' x'' : ι → Op L}

theorem mono (h : NearIso η p p' x x') (l : η ≤ η') : NearIso η' p p' x x' := h.imp fun _ h => ⟨h.1, h.2.trans l⟩

theorem trans (h : NearIso η p p' x x') (k : NearIso η' p' p'' x' x'') (i : p' * p' = p') : NearIso (η + η') p p'' x x'' := by
  obtain ⟨θ, e, h⟩ := h; obtain ⟨θ', e', k⟩ := k
  have l : p' * θ = θ := by rw [← e]; simp only [← mul_assoc, i]
  have r : θ' * p' = θ' := by rw [← e']; simp only [mul_assoc, i]
  refine ⟨θ' * θ, ?_, ?_⟩
  · rw [l] at e; rw [mul_assoc, r] at e'; rw [← mul_assoc, e', mul_assoc, e]
  have f := rank_frobenius θ' p' θ
  have : ∑ i, ‖θ' * θ * x i - x'' i * (θ' * θ)‖ ≤ ∑ i, (‖θ * x i - x' i * θ‖ + ‖θ' * x' i - x'' i * θ'‖) := sum_le_sum fun i _ =>
    le_of_eq_of_le (congrArg _ (by noncomm_ring)) (norm_add_le_of_le (rank_mul_le_right θ' _) (rank_mul_le_left _ θ))
  rw [l, r] at f; rw [sum_add_distrib] at this; linarith

theorem conj (t : IsTuple p x) (h : β * α * p = p) :
    NearIso 0 p (α * p * β) x (fun i => α * x i * β) ∧ NearIso 0 (α * p * β) p (fun i => α * x i * β) x := by
  have e {z} (l : p * z = z) : β * (α * z) = z := by rw [← l, ← mul_assoc, ← mul_assoc, h]
  have e' {z} y (l : p * z = z) : β * (α * (z * y)) = z * y := e (by rw [← mul_assoc, l])
  have l {z} y (l : p * z = z) : p * (z * y) = z * y := by rw [← mul_assoc, l]
  have a : ‖p‖ ≤ ‖α * p * β‖ := by simpa only [mul_assoc, e t.idem, t.idem] using rank_mul_le_mid β (α * p * β) (α * p)
  have b := rank_mul_le_mid α p β
  refine ⟨⟨α * p, by simp only [mul_assoc, t.idem, e t.idem], ?_⟩, p * β, by simp only [mul_assoc, e' _ t.idem, l _ t.idem], ?_⟩
  · rw [sum_eq_zero fun i _ => by simp [mul_assoc, e t.idem, t.left, t.right]]; linarith [rank_mul_le_left (α * p) β]
  · rw [sum_eq_zero fun i _ => by rw [← mul_assoc (x i), t.right]; simp [mul_assoc, e' _ (t.left i), l _ (t.left i)]]
    rw [mul_assoc] at *; linarith [rank_mul_le_right α (p * β)]

theorem times (h : NearIso η p p' x x') (i : c * c = c) (a : ((p, p'), x, x') ⫫ c) :
    NearIso (η * ‖c‖) (p * c) (p' * c) (fun i => x i * c) fun i => x' i * c := by
  obtain ⟨θ, b, e, h⟩ : ∃ θ, θ ⫫ c ∧ p' * θ * p = θ ∧ (‖p‖ - ‖θ‖) + (‖p'‖ - ‖θ‖) + ∑ i, ‖θ * x i - x' i * θ‖ ≤ η := by
    obtain ⟨θ, e, h⟩ := h
    obtain ⟨g, f, b⟩ := a.exists_copy θ
    simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at f
    refine ⟨_, b, by simpa [f] using congrArg (g • ·) e, ?_⟩
    simpa [smul_sub, f] using (show (‖p‖ - ‖θ‖) + (‖p'‖ - ‖θ‖) + ∑ i, ‖g • (θ * x i - x' i * θ)‖ ≤ η by simpa only [rank_smul] using h)
  simp only [prod_apart] at a
  have m {z} y (a : z ⫫ c) : y * c * (z * c) = y * z * c := by rw [a.commute.symm.mul_mul_mul_comm, i]
  refine ⟨θ * c, by rw [m _ b, m _ a.1.1, e], le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h (norm_nonneg c))⟩
  simp only [m _ b, m _ (a.2.1.apply _), ← sub_mul, ((b.mul (a.2.1.apply _)).sub ((a.2.2.apply _).mul b)).rank_mul, b.rank_mul, a.1.1.rank_mul,
    a.1.2.rank_mul, ← sum_mul, ← add_mul]

theorem sum {p p' : X → Op L} {x x' : X → ι → Op L} (h : ∀ s, NearIso η (p s) (p' s) (x s) (x' s)) (t : ∀ s, IsTuple (p s) (x s))
    (t' : ∀ s, IsTuple (p' s) (x' s)) (o : Pairwise (p · * p · = 0)) (o' : Pairwise (p' · * p' · = 0)) :
    NearIso (Fintype.card X * η) (∑ s, p s) (∑ s, p' s) (fun i => ∑ s, x s i) fun i => ∑ s, x' s i := by
  choose θ e h using h
  have l s : p' s * θ s = θ s := by rw [← e]; simp only [← mul_assoc, (t' s).idem]
  have r s : θ s * p s = θ s := by rw [← e]; simp only [mul_assoc, (t s).idem]
  have m {p a b : X → Op L} (o : Pairwise (p · * p · = 0)) (r : ∀ s, a s * p s = a s) (l : ∀ s, p s * b s = b s) :=
    sum_mul_sum_diag (a := a) (b := b) fun s u n => by beta_reduce; rw [← r, ← l, mul_assoc, ← mul_assoc (p s), o n]; simp
  have O : OrthogonalIdempotents p := ⟨fun s => (t s).idem, o⟩
  have O' : OrthogonalIdempotents p' := ⟨fun s => (t' s).idem, o'⟩
  refine ⟨∑ s, θ s, by simp only [m o' (fun s => (t' s).idem) l, l, m o r fun s => (t s).idem, r], ?_⟩
  simp only [m o r fun s => (t s).left _, m o' (fun s => (t' s).right _) l, ← sum_sub_distrib, norm_sum_orth O, norm_sum_orth O', norm_sum_blocks O O' e]
  refine le_trans ?_ ((sum_le_sum (s := univ) fun s _ => h s).trans (by simp))
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := univ (α := X))]; gcongr; exact norm_sum_le ..

end NearIso

theorem exists_weights (R : Type) [OpField R] {r : X → ℝ} (p : ∀ x, 0 ≤ r x) (one : ∑ x, r x = 1) :
    ∃ q : X → R, CompleteOrthogonalIdempotents q ∧ ∀ x, ‖q x‖ = r x := by
  classical
  suffices ∀ s : Finset X, ∃ q : X → R, OrthogonalIdempotents q ∧ ∀ x, ‖q x‖ = if x ∈ s then r x else 0 by
    obtain ⟨q, o, h⟩ := this univ
    exact ⟨q, ⟨o, (sub_eq_zero.1 (norm_eq_zero.1 (by simp [rank_one_sub o.isIdempotentElem_sum, norm_sum_orth o, h, one]))).symm⟩, by simpa using h⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, ⟨fun _ => .zero, fun _ _ _ => by simp⟩, by simp⟩
  | insert x s n k =>
    obtain ⟨q, o, h⟩ := k
    obtain ⟨e, i, a, b, d⟩ := exists_part (o.isIdempotentElem_sum (s := univ)).one_sub (p x) <| by
      have := sum_le_univ_sum_of_nonneg (s := insert x s) p
      simp [rank_one_sub o.isIdempotentElem_sum, norm_sum_orth o, h]; rw [sum_insert n] at this; linarith
    have u y : q y * e = 0 := by rw [← a, ← mul_assoc]; simp [mul_sub, mul_sum, o.mul_eq]
    have v y : e * q y = 0 := by rw [← b, mul_assoc]; simp [sub_mul, sum_mul, o.mul_eq]
    refine ⟨update q x e, OrthogonalIdempotents.iff_mul_eq.2 fun y z => ?_, fun y => ?_⟩
    · simp only [update_apply]; have := o.mul_eq y z; grind
    · by_cases y = x <;> simp [*]

theorem exists_isometries {S : Set Site} (c : S.Countable) {w : X → Op L} (i : ∀ x, w x * w x = w x) (o : ∀ x, Lies Sᶜ (w x)) (one : ∑ x, ‖w x‖ = 1) :
    ∃ α β : X → Op L, Lies Sᶜ (α, β) ∧ (∀ x, β x * α x = w x) ∧ Pairwise (β · * α · = 0) ∧ ∑ x, α x * β x = 1 := by
  obtain ⟨q, O, r⟩ := exists_weights (Op L) (fun x => norm_nonneg (w x)) one
  choose α β a b d _ _ e using fun x => exists_equivalent (O.idem x) (i x) (r x)
  obtain ⟨g, f, l⟩ := (lies_pi.2 o).exists_copy c (Nominal.lies (α, β))
  refine ⟨g • α, g • β, l, fun x => by simpa [← smul_mul', b] using congrFun f x, fun x y n => ?_, by simp [← smul_mul', ← smul_sum, a, O.complete]⟩
  have : β x * α y = 0 := by rw [← e, ← d, mul_assoc, ← mul_assoc (q x), O.ortho n]; simp
  simp [← smul_mul', this]

theorem exists_idem_off {S : Set Site} (c : S.Countable) {Z : L.Sub Unit} (o : On Sᶜ Z) : ∃ p : Op L, p * p = p ∧ p.range = Z ∧ Lies Sᶜ p := by
  let _ : MulAction Laurent.Sym (L.Sub Unit) := { smul g X := perm g X, one_smul := perm_one, mul_smul := perm_mul }
  obtain ⟨p, i, r⟩ := exists_idem Z
  obtain ⟨g, f, l⟩ := Lies.exists_copy (x := Z) o c (Nominal.lies p)
  exact ⟨g • p, by rw [← smul_mul', i], by rw [Op.range_smul, r]; exact f, l⟩

end FormsAsCovers.Tuples
