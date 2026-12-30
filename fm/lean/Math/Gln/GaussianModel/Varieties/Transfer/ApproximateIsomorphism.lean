import Gln.GaussianModel.Varieties.Transfer.Hilbert
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix Module
open scoped Kronecker
variable {B B' J ι κ ι' κ' ι'' κ'' V W : Type} [CommRing B] [CommRing B'] {r r' : ℝ}

def Small (r : ℝ) (A : Matrix ι κ B) : Prop := ∃ (μ : Type) (_ : Fintype μ) (P : Matrix ι μ B) (Q : Matrix μ κ B), Fintype.card μ ≤ r ∧ P * Q = A

def kron [Fintype V] {ι κ : V → Type} (A : ∀ k, Matrix (ι k) (κ k) B) : Matrix (∀ k, ι k) (∀ k, κ k) B := of fun p q => ∏ k, A k (p k) (q k)

section
variable [Fintype V] [DecidableEq V] {ι κ μ : V → Type} (A : ∀ k, Matrix (ι k) (κ k) B)
theorem kron_mul [∀ k, Fintype (κ k)] (A' : ∀ k, Matrix (κ k) (μ k) B) : kron A * kron A' = kron fun k => A k * A' k := by
  ext; simp [kron, mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
theorem kron_one [∀ k, DecidableEq (ι k)] : kron (fun k => (1 : Matrix (ι k) (ι k) B)) = 1 := by ext; simp [kron, one_apply, Finset.prod_boole, funext_iff]
theorem kron_map (e : B →+* B') : (kron A).map e = kron fun k => (A k).map e := by ext; simp [kron]
end

namespace Small
variable {A A' : Matrix ι κ B}

theorem mono (h : Small r A) (l : r ≤ r') : Small r' A := let ⟨μ, _, P, Q, c, e⟩ := h; ⟨μ, _, P, Q, c.trans l, e⟩
theorem zero : Small 0 (0 : Matrix ι κ B) := ⟨Empty, inferInstance, 0, 0, by simp⟩
theorem card [Fintype ι] : Small (Fintype.card ι) A := by classical exact ⟨ι, _, 1, A, le_rfl, by simp⟩
theorem add : Small r A → Small r' A' → Small (r + r') (A + A') := fun ⟨μ, _, P, Q, c, e⟩ ⟨ν, _, P', Q', c', e'⟩ =>
  ⟨μ ⊕ ν, inferInstance, fromCols P P', fromRows Q Q', by simpa using add_le_add c c', by rw [fromCols_mul_fromRows, e, e']⟩
theorem sum {s : Finset V} {r : V → ℝ} {A : V → Matrix ι κ B} (h : ∀ v, Small (r v) (A v)) : Small (∑ v ∈ s, r v) (∑ v ∈ s, A v) :=
  s.cons_induction zero fun v _ _ k => by simpa using (h v).add k
theorem mul_left [Fintype ι] (G : Matrix ι' ι B) : Small r A → Small r (G * A) := fun ⟨μ, _, P, Q, c, e⟩ => ⟨μ, _, G * P, Q, c, by rw [Matrix.mul_assoc, e]⟩
theorem mul_right [Fintype κ] (H : Matrix κ κ' B) : Small r A → Small r (A * H) := fun ⟨μ, _, P, Q, c, e⟩ => ⟨μ, _, P, Q * H, c, by rw [← Matrix.mul_assoc, e]⟩
theorem submatrix (f : ι' → ι) (g : κ' → κ) : Small r A → Small r (A.submatrix f g) := fun ⟨μ, _, P, Q, c, e⟩ => ⟨μ, _, P.submatrix f id, Q.submatrix id g, c, e ▸ rfl⟩
theorem map (φ : B →+* B') : Small r A → Small r (A.map φ) := fun ⟨μ, _, P, Q, c, e⟩ => ⟨μ, _, P.map φ, Q.map φ, c, by rw [← Matrix.map_mul, e]⟩
theorem kronecker {A' : Matrix ι' κ' B} : Small r A → Small r' A' → Small (r * r') (A ⊗ₖ A') := fun ⟨μ, _, P, Q, c, e⟩ ⟨ν, _, P', Q', c', e'⟩ =>
  ⟨μ × ν, inferInstance, P ⊗ₖ P', Q ⊗ₖ Q', by simpa using mul_le_mul c c' (by simp) (c.trans' (by simp)), by rw [← mul_kronecker_mul, e, e']⟩

variable [Fintype V] [DecidableEq V] {ι κ : V → Type} {A A' : ∀ k, Matrix (ι k) (κ k) B} {r s : V → ℝ}

theorem kron (h : ∀ k, Small (r k) (A k)) : Small (∏ k, r k) (kron A) := by
  choose μ _ P Q c e using h
  exact ⟨∀ k, μ k, inferInstance, Transfer.kron P, Transfer.kron Q, by simp; gcongr; exact c _, by simp [kron_mul, e]⟩

theorem kron_sub (h : ∀ k, Small (r k) (A k - A' k)) (h' : ∀ k, Small (s k) (A' k)) : Small (∏ k, (r k + s k) - ∏ k, s k) (Transfer.kron A - Transfer.kron A') := by
  convert sum (s := .erase .univ fun _ => false) fun t : V → Bool => kron (r := fun k => cond (t k) (r k) (s k)) (A := fun k => cond (t k) (A k - A' k) (A' k))
    fun k => by cases t k; exacts [h' k, h k]
  · simp [← Fintype.prod_sum fun k (t : Bool) => if t then r k else s k]
  · ext p q; simp [Matrix.sum_apply, Transfer.kron, ← Fintype.prod_sum fun k (t : Bool) => (if t then A k - A' k else A' k) (p k) (q k)]

end Small

variable [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype ι''] [Fintype κ''] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {q : J → Matrix ι κ B} {q' : J → Matrix ι' κ' B} {q'' : J → Matrix ι'' κ'' B}

def Below (r : ℝ) (q : J → Matrix ι κ B) (q' : J → Matrix ι' κ' B) : Prop := ∃ G : Matrix ι ι' B, ∀ j, ∃ H : Matrix κ' κ B, Small r (q j - G * q' j * H)

variable (V) in
def copies (q : J → Matrix ι κ B) (j : J) : Matrix (V × ι) (V × κ) B := 1 ⊗ₖ q j

namespace Below

theorem mono (h : Below r q q') (l : r ≤ r') : Below r' q q' := h.imp fun _ h j => (h j).imp fun _ h => h.mono l

theorem trans : Below r q q' → Below r' q' q'' → Below (r + r') q q'' := fun ⟨G, h⟩ ⟨G', h'⟩ => ⟨G * G', fun j => by
  obtain ⟨H, a⟩ := h j; obtain ⟨H', b⟩ := h' j
  exact ⟨H' * H, by simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using a.add ((b.mul_left G).mul_right H)⟩⟩

theorem left (h : Below r q' q'') (k : Below 0 q q') : Below r q q'' := zero_add r ▸ k.trans h
theorem right (h : Below r q q') (k : Below 0 q' q'') : Below r q q'' := add_zero r ▸ h.trans k

theorem of_eq (f : ι → ι') (g : κ → κ') (h : ∀ j a b, q j a b = q' j (f a) (g b)) : Below 0 q q' := by
  classical exact ⟨submatrix 1 f id, fun j => ⟨submatrix 1 id g, by convert Small.zero; ext; simp [mul_apply, one_apply, h]⟩⟩

theorem map (e : B →+* B') : Below r q q' → Below r (fun j => (q j).map e) fun j => (q' j).map e := fun ⟨G, h⟩ =>
  ⟨G.map e, fun j => (h j).elim fun H s => ⟨H.map e, by simpa [Matrix.map_sub] using s.map e⟩⟩

theorem small (h : Below r q q') {j} (s : Small r' (q' j)) : Small (r + r') (q j) :=
  let ⟨G, h⟩ := h; (h j).elim fun H h => by simpa using h.add ((s.mul_left G).mul_right H)

theorem kronecker (p : J → Matrix V V B) : Below r q q' → Below (Fintype.card V * r) (fun j => p j ⊗ₖ q j) fun j => p j ⊗ₖ q' j :=
  fun ⟨G, h⟩ => ⟨1 ⊗ₖ G, fun j => (h j).elim fun H s => ⟨1 ⊗ₖ H, by
    convert (Small.card (A := p j)).kronecker s
    simp only [← mul_kronecker_mul]; ext; simp [mul_sub]⟩⟩

variable (V) in
protected theorem copies : Below r q q' → Below (Fintype.card V * r) (copies V q) (copies V q') := kronecker 1

theorem of_card (l : Fintype.card V ≤ Fintype.card W) : Below 0 (copies V q) (copies W q) :=
  (Function.Embedding.nonempty_of_card_le l).elim fun e => of_eq (Prod.map e id) (Prod.map e id) (by simp [copies, one_apply])

theorem of_mul {m n : ℕ} (l : n * Fintype.card V ≤ m * Fintype.card W) : Below 0 (copies (Fin n) (copies V q)) (copies (Fin m) (copies W q)) := by
  refine ((of_card (q := q) (V := Fin n × V) (W := Fin m × W) (by simpa)).left (of_eq (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm ?_)).right
    (of_eq (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) ?_) <;> simp [copies, one_apply] <;> grind

theorem kron {ι κ ι' κ' : V → Type} [∀ k, Fintype (ι' k)] [∀ k, Fintype (κ' k)] {q : ∀ k, J → Matrix (ι k) (κ k) B} {q' : ∀ k, J → Matrix (ι' k) (κ' k) B} {r s : V → ℝ}
    (h : ∀ k, Below (r k) (q k) (q' k)) (h' : ∀ k j, Small (s k) (q' k j)) : Below (∏ k, (r k + s k) - ∏ k, s k) (fun j => kron (q · j)) fun j => kron (q' · j) := by
  choose G H h using h
  exact ⟨Transfer.kron G, fun j => ⟨Transfer.kron (H · j), by simpa only [kron_mul] using Small.kron_sub (h · j) fun k => ((h' k j).mul_left _).mul_right _⟩⟩

end Below

variable {𝒪 K : Type} [CommRing 𝒪] [IsDedekindDomain 𝒪] [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

theorem rank_rows (A : Matrix ι κ K) : A.rank = finrank K A.vecMulLinear.range := by rw [← rank_transpose, Matrix.rank, mulVecLin_transpose]

theorem rank_add_le (A A' : Matrix ι κ K) : (A + A').rank ≤ A.rank + A'.rank :=
  (Submodule.finrank_mono (mulVecLin_add A A' ▸ LinearMap.range_add_le ..)).trans (Submodule.finrank_add_le_finrank_add_finrank ..)

theorem rank_frobenius (X : Matrix ι' ι K) (A : Matrix ι κ K) (Y : Matrix κ κ' K) : (X * A).rank + (A * Y).rank ≤ A.rank + (X * (A * Y)).rank := by
  have a := nullity A.mulVecLin.range X.mulVecLin
  have b := nullity (A * Y).mulVecLin.range X.mulVecLin
  rw [← LinearMap.range_comp, ← mulVecLin_mul] at a b
  have := Submodule.finrank_mono (inf_le_inf_right X.mulVecLin.ker (mulVecLin_mul A Y ▸ LinearMap.range_comp_le_range Y.mulVecLin A.mulVecLin))
  unfold Matrix.rank; omega

theorem projective (M : Type) [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M] [IsTorsionFree 𝒪 M] : Projective 𝒪 M :=
  have := finitePresentation_of_finite 𝒪 M; Flat.projective_of_finitePresentation

theorem exists_retraction {M N : Type} [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M] [AddCommGroup N] [Module 𝒪 N] [IsTorsionFree 𝒪 N] (φ : M →ₗ[𝒪] N) :
    ∃ p : M →ₗ[𝒪] M, ∀ x, φ (p x) = 0 ∧ (φ x = 0 → p x = x) := by
  have := projective (𝒪 := 𝒪) φ.range
  obtain ⟨s, e⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  exact ⟨.id - s ∘ₗ φ.rangeRestrict, fun x => ⟨(map_sub φ ..).trans (sub_eq_zero.2 congr(($e (φ.rangeRestrict x)).1).symm),
    fun z => by simp [show φ.rangeRestrict x = 0 from Subtype.ext z]⟩⟩

theorem exists_generators (r : ℕ) (M : Type) [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M] [IsTorsionFree 𝒪 M] (l : finrank 𝒪 M ≤ r) :
    ∃ s : Finset M, s.card ≤ r + 1 ∧ ∀ x, x ∈ Submodule.span 𝒪 (s : Set M) := by
  classical
  induction r generalizing M with
  | zero => have := finrank_zero_iff.1 (Nat.le_zero.1 l); exact ⟨∅, by simp [Subsingleton.elim _ (0 : M)]⟩
  | succ r ih =>
  have := projective (𝒪 := 𝒪) M
  obtain _ | _ := subsingleton_or_nontrivial M
  · exact ⟨∅, by simp [Subsingleton.elim _ (0 : M)]⟩
  obtain ⟨x, ne⟩ := exists_ne (0 : M)
  obtain ⟨φ, hφ⟩ := Projective.exists_dual_ne_zero 𝒪 ne
  by_cases! inj : ∀ y, φ y = 0 → y = 0
  · obtain ⟨a, e⟩ := IsDedekindDomain.exists_eq_span_pair (φ.mem_range_self x) hφ
    obtain ⟨y, rfl⟩ : a ∈ φ.range := e.ge (Ideal.subset_span (by simp))
    exact ⟨{x, y}, Finset.card_le_two.trans (by simp), fun z => (Ideal.mem_span_pair.1 (e.le ⟨z, rfl⟩)).elim fun a ⟨b, e⟩ => by
      rw [Finset.coe_pair]; exact Submodule.mem_span_pair.2 ⟨a, b, (injective_iff_map_eq_zero φ).2 inj (by simpa)⟩⟩
  obtain ⟨y, z, ne⟩ := inj
  obtain ⟨ψ, hψ⟩ := Projective.exists_dual_ne_zero 𝒪 ne
  obtain ⟨p, hp⟩ := exists_retraction φ
  obtain ⟨I, e⟩ : (ψ ∘ₗ p).range ∣ Ideal.span {ψ y} := Ideal.dvd_span_singleton.2 ⟨y, congrArg ψ ((hp y).2 z)⟩
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_sup_span_eq (I := I * φ.range) (Ideal.mul_le_inf.trans inf_le_left)
    (mul_ne_zero (by rintro rfl; simp [hψ] at e) fun z => hφ (z.le ⟨x, rfl⟩))
  let θ := ψ y • φ + b • ψ ∘ₗ p
  obtain ⟨v, hv⟩ : ∃ v, θ v = ψ y := by
    have := e.le (Ideal.mem_span_singleton_self _)
    rw [← hb, Ideal.mul_sup, ← mul_assoc, ← e] at this
    obtain ⟨_, a, _, c, e⟩ := Submodule.mem_sup.1 this
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := Ideal.mem_span_singleton_mul.1 a
    obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := Ideal.mem_mul_span_singleton.1 c
    exact ⟨v - p v + p w, Eq.trans (by simp [θ, (hp _).1, (hp _).2 (hp _).1, mul_comm]) e⟩
  have : Nontrivial θ.range := ⟨⟨_, v, hv⟩, 0, fun z => hψ congr(($z).1)⟩
  obtain ⟨s, c, gen⟩ := ih θ.ker (by linarith [θ.ker.finrank_quotient_add_finrank, θ.quotKerEquivRange.finrank_eq, finrank_pos (R := 𝒪) (M := θ.range)])
  refine ⟨insert v (s.image θ.ker.subtype), by grw [Finset.card_insert_le, Finset.card_image_le, c], fun w => ?_⟩
  obtain ⟨a, d⟩ : ψ y ∣ θ w := dvd_add (dvd_mul_right ..) (Ideal.mem_span_singleton.1 (e.ge
    (Ideal.mul_mem_mul_rev (LinearMap.mem_range_self _ w) (hb.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))))))
  rw [Finset.coe_insert, Finset.coe_image]
  exact Submodule.mem_span_insert.2 ⟨a, _, Submodule.apply_mem_span_image_of_mem_span _ (gen ⟨w - a • v, by simp [d, hv, mul_comm]⟩), by simp⟩

local notation:max A "⁺" => Matrix.map A (algebraMap 𝒪 K)

variable (K) in
theorem small_rank (A : Matrix ι κ 𝒪) : Small (A⁺.rank + 1) A := by
  let M := Submodule.span 𝒪 (.range A.row)
  obtain ⟨s, c, gen⟩ := exists_generators (𝒪 := 𝒪) A⁺.rank M (by
    let u := (Algebra.linearMap 𝒪 K).compLeft κ
    have m : M ≤ ((Submodule.span K (.range A⁺.row)).restrictScalars 𝒪).comap u := Submodule.span_le.2 (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨v, li⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank 𝒪 M))
    rw [rank_eq_finrank_span_row]
    simpa using LinearIndependent.fintype_card_le_finrank (R := K) (b := fun i => (⟨u (v i), m (v i).2⟩ : Submodule.span K (.range A⁺.row)))
      (.of_comp (Submodule.subtype _) ((LinearIndependent.iff_fractionRing 𝒪 K).1 (li.map' (u ∘ₗ M.subtype)
        (LinearMap.ker_eq_bot.2 ((IsFractionRing.injective 𝒪 K).comp_left.comp Subtype.val_injective))))))
  choose P e using fun i => Submodule.mem_span_finset'.1 (gen ⟨A i, Submodule.subset_span ⟨i, rfl⟩⟩)
  exact ⟨s, inferInstance, of P, of (·.1.1), by simpa using mod_cast c, ext fun i k => by simpa [mul_apply] using congr(($(e i)).1 k)⟩

variable (𝒪) in
theorem exists_proj (Y : Submodule K (ι → K)) : ∃ e : Matrix ι ι 𝒪, LinearMap.IsProj Y e⁺.vecMulLinear := by
  classical
  let u := (Algebra.linearMap 𝒪 K).compLeft ι
  have : IsTorsionFree 𝒪 (_ ⧸ Y) := .trans_faithfulSMul 𝒪 K _
  obtain ⟨p, hp⟩ := exists_retraction (Y.mkQ.restrictScalars 𝒪 ∘ₗ u)
  obtain ⟨e, rfl⟩ := Matrix.toLinearMapRight'.surjective p
  suffices ∀ x, x ᵥ* e⁺ ∈ Y ∧ (x ∈ Y → x ᵥ* e⁺ = x) from ⟨e, fun x => (this x).1, fun x => (this x).2⟩
  intro x
  obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝒪) x
  choose y h using h
  have a : u y = algebraMap 𝒪 K d • x := funext fun i => (h i).trans (by simp [Algebra.smul_def])
  have b : u (y ᵥ* e) = algebraMap 𝒪 K d • x ᵥ* e⁺ := by rw [← smul_vecMul, ← a]; exact funext (RingHom.map_vecMul _ _ _)
  have n := (IsLocalization.map_units K d).ne_zero
  rw [← Y.smul_mem_iff n, ← Y.smul_mem_iff n (x := x), ← smul_right_inj n, ← a, ← b]
  exact ⟨by simpa using (hp y).1, fun m => congrArg u ((hp y).2 (by simpa))⟩

variable (K) in
theorem small_inverse {a : Matrix ι κ 𝒪} {Q : Matrix ι' κ' 𝒪} {y Φ H} (split : Q * (y : Matrix κ' ι' 𝒪) * Q = Q)
    (onto : (Q - (Φ : Matrix ι' ι 𝒪) * a * (H : Matrix κ κ' 𝒪))⁺.rank ≤ r) (dim : a⁺.rank ≤ Q⁺.rank + r) : Small (3 * r + 1) (a - a * H * (y * Φ * a)) := by
  classical
  refine (small_rank K _).mono (add_le_add_left ?_ _)
  replace split := congr($split⁺)
  simp only [Matrix.map_mul, Matrix.map_sub _ (map_sub _)] at *
  generalize a⁺ = a, Q⁺ = Q, y⁺ = y, Φ⁺ = Φ, H⁺ = H at *
  have x := rank_frobenius (Q * y * Φ) a (1 - H * (y * Φ * a))
  have z := rank_add_le (Q * y * Φ * a * H) (Q * y * (Q - Φ * a * H))
  rw [show Q * y * Φ * (a * (1 - H * (y * Φ * a))) = Q * y * (Q - Φ * a * H) * (y * Φ * a) by simp [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, split],
    Matrix.mul_sub a, Matrix.mul_one, ← Matrix.mul_assoc a] at x
  rw [show Q * y * Φ * a * H + Q * y * (Q - Φ * a * H) = Q by simp [Matrix.mul_sub, ← Matrix.mul_assoc, split]] at z
  grw [rank_mul_le_left _ (y * Φ * a), rank_mul_le_right _ (Q - _)] at x
  grw [rank_mul_le_left _ H, rank_mul_le_right _ (Q - _)] at z
  rify at x z; linarith

end GaussianVarieties.Transfer
