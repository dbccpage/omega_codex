import Mathlib

namespace GaussianVarieties.Fibre
open Module Function

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A)

theorem lead_smul {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (d : M →+ M) (hd : ∀ (f : A) v, d (f • v) = f • d v + D f • v)
    (π : M →ₗ[A] N) {j : ℕ} {v : M} (h : ∀ i < j, π (d^[i] v) = 0) (f : A) : π (d^[j] (f • v)) = f • π (d^[j] v) := by
  induction j generalizing v f with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply, hd, iterate_map_add, map_add, ih fun i l => h (i + 1) (by omega), ih fun i l => h i (by omega), h j (by omega)]
    simp

section
variable (φ : A →ₐ[k] k) {i n : ℕ} {u τ : A}

def Vanishes (i : ℕ) (u : A) : Prop := ∀ l < i, φ (D^[l] u) = 0

def HasOrder (i : ℕ) (u : A) : Prop := Vanishes D φ i u ∧ φ (D^[i] u) ≠ 0

def jet (s : Finset ℕ) : A →ₗ[k] s → k := .pi fun l => φ.toLinearMap ∘ₗ D.toLinearMap ^ l.1

@[simp] theorem jet_apply (s : Finset ℕ) (l : s) : jet D φ s u l = φ (D^[l] u) := by simp [jet, End.pow_apply]

variable {D φ}

theorem Vanishes.lead (h : Vanishes D φ i u) (f : A) : φ (D^[i] (f * u)) = φ f * φ (D^[i] u) :=
  letI := φ.toRingHom.toAlgebra
  lead_smul D (D : A →+ A) (fun f v => by simp [mul_comm]) (Algebra.linearMap A k) h f

theorem Vanishes.mul (h : Vanishes D φ i u) (f : A) : Vanishes D φ i (f * u) := fun l lt => by
  rw [Vanishes.lead fun j m => h j (m.trans lt), h l lt, mul_zero]

theorem Vanishes.lead_succ (h : Vanishes D φ i u) (z : φ τ = 0) : φ (D^[i + 1] (τ * u)) = (i + 1) * φ (D τ) * φ (D^[i] u) := by
  induction i generalizing u with
  | zero => simp [z, mul_comm]
  | succ i ih =>
    rw [iterate_succ_apply, D.leibniz, iterate_map_add, map_add, smul_eq_mul, ih fun l lt => h (l + 1) (by omega), smul_eq_mul, mul_comm u, h.lead]
    simp; ring

theorem HasOrder.mul (h : HasOrder D φ i u) (z : φ τ ≠ 0) : HasOrder D φ i (τ * u) := ⟨h.1.mul τ, by simp [h.1.lead, z, h.2]⟩

theorem HasOrder.succ [CharZero k] (h : HasOrder D φ i u) (z : φ τ = 0) (n : φ (D τ) ≠ 0) : HasOrder D φ (i + 1) (τ * u) :=
  ⟨Nat.forall_lt_succ_right.2 ⟨h.1.mul τ, by simp [h.1.lead, z]⟩, by rw [h.1.lead_succ z]; simp [n, h.2, Nat.cast_add_one_ne_zero]⟩

theorem exists_jet {V : Submodule k A} (h : ∀ i < n, ∃ u ∈ V, HasOrder D φ i u) (c : ℕ → k) : ∃ u ∈ V, ∀ i < n, φ (D^[i] u) = c i := by
  induction n with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨u, m, e⟩ := ih fun i l => h i (by omega)
    obtain ⟨v, m', a, b⟩ := h n (by omega)
    have (t : k) (i) : φ (D^[i] (u + t • v)) = φ (D^[i] u) + t * φ (D^[i] v) := by
      have : D^[i] (t • v) = t • D^[i] v := Commute.iterate_left (g := (t • ·)) (D.map_smul t) i v
      simp [this]
    exact ⟨u + ((c n - φ (D^[n] u)) / φ (D^[n] v)) • v, add_mem m (V.smul_mem _ m'),
      Nat.forall_lt_succ_right.2 ⟨fun i l => by rw [this, a i l, e i l]; simp, by rw [this]; simp [b]⟩⟩

theorem map_jet {V : Submodule k A} (h : ∀ i < n, ∃ u ∈ V, HasOrder D φ i u) : Surjective (jet D φ (.range n) ∘ₗ V.subtype) := fun c =>
  have ⟨u, m, e⟩ := exists_jet h (extend Subtype.val c 0)
  ⟨⟨u, m⟩, funext fun i => by simpa [Subtype.val_injective.extend_apply] using e i (Finset.mem_range.1 i.2)⟩

variable [CharZero k] [IsDomain A] {V : ℕ → Submodule k A} [∀ n, FiniteDimensional k (V n)] [SetLike.GradedMonoid V]

theorem exists_order (dim : ∀ m ≥ n, finrank k (V m) = 3 * m) {z : A} (mz : z ∈ V 1) (hz : φ z ≠ 0) (mτ : τ ∈ V 1) (hτ : φ τ = 0) (dτ : φ (D τ) ≠ 0)
    (l : i ≤ 3 * n) : ∃ u ∈ V (n + 1), HasOrder D φ i u := by
  have up {m u f} (a : f ∈ V 1) (b : u ∈ V m) : f * u ∈ V (m + 1) := mul_comm u f ▸ SetLike.mul_mem_graded b a
  have low (m) : ∀ i ≤ m, ∃ u ∈ V m, HasOrder D φ i u := by
    induction m with
    | zero => exact fun i l => ⟨1, SetLike.one_mem_graded V, by simp [HasOrder, Vanishes, Nat.le_zero.1 l]⟩
    | succ m ih =>
      rintro (_ | i) l
      · exact (ih 0 (by omega)).elim fun u h => ⟨_, up mz h.1, h.2.mul hz⟩
      · exact (ih i (by omega)).elim fun u h => ⟨_, up mτ h.1, h.2.succ hτ dτ⟩
  have zero {u} (m : u ∈ V n) (v : Vanishes D φ (3 * n + 1) u) : u = 0 := by_contra fun ne => by
    let J := jet D φ (.range (3 * n + 1)) ∘ₗ (V (2 * n + n)).subtype
    let f : V (2 * n) →ₗ[k] J.ker := .codRestrict _ ((LinearMap.mulRight k u).restrict fun _ h => SetLike.mul_mem_graded h m)
      fun w => funext fun l => (jet_apply ..).trans (v.mul w l (Finset.mem_range.1 l.2))
    have a := LinearMap.finrank_le_finrank_of_injective (f := f) fun _ _ e => Subtype.ext (mul_right_cancel₀ ne congr(($e).1.1))
    have b := J.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (map_jet fun i l => low _ i (by omega)), dim _ (by omega)] at b
    rw [dim _ (by omega)] at a
    simp at b
    omega
  obtain _ | i := i
  · exact low _ _ (by omega)
  by_contra! no
  have := LinearMap.finrank_le_finrank_of_injective (f := jet D φ (((Finset.range (3 * n + 1)).erase i).erase (i + 1)) ∘ₗ (V n).subtype) <|
    (injective_iff_map_eq_zero _).2 fun u e => Subtype.ext <| zero u.2 fun j => Nat.strong_induction_on j fun j ih lt => by_contra fun ne => by
      have o : HasOrder D φ j u := ⟨fun m h => ih m h (by omega), ne⟩
      have a : j ≠ i := by rintro rfl; exact no _ (up mτ u.2) (o.succ hτ dτ)
      have b : j ≠ i + 1 := by rintro rfl; exact no _ (up mz u.2) (o.mul hz)
      exact ne (by simpa using congr_fun e ⟨j, by simp [a, b, Nat.le_of_lt_succ lt]⟩)
  rw [dim n le_rfl, finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp; omega)] at this
  simp at this
  omega

end

theorem exists_pow_smul_mem [IsAlgClosed k] [Algebra.FiniteType k A] {V : Submodule k A} {n : ℕ} {z : A}
    (h : ∀ φ : A →ₐ[k] k, φ z ≠ 0 → ∀ i < n, ∃ u ∈ V, HasOrder D φ i u) :
    ∃ N, ∀ c : Fin n → A, z ^ N • c ∈ Submodule.span A (.range fun (u : V) (i : Fin n) => D^[i] u) := by
  set S := Submodule.span A (.range fun (u : V) (i : Fin n) => D^[i] u)
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  suffices z ∈ (S.colon .univ).radical from this.imp fun N m c => Submodule.mem_colon.1 m c trivial
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.2 fun M ⟨l, max⟩ => by_contra fun out => ?_
  let _ := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
  let φ : A →ₐ[k] k := (IsAlgClosed.lift : A ⧸ M →ₐ[k] k).comp (Ideal.Quotient.mkₐ k M)
  have ker (a) : φ a = 0 ↔ a ∈ M := (map_eq_zero (IsAlgClosed.lift : A ⧸ M →ₐ[k] k)).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨r, a, b⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := M) (N := S) (N' := ⊤) (P := ⊤) Module.Finite.fg_top le_rfl fun c _ => by
    obtain ⟨u, m, e⟩ := exists_jet (h φ (mt (ker z).1 out)) (extend Fin.val (φ ∘ c) 0)
    rw [← add_sub_cancel (fun i : Fin n => D^[i] u) c, pi_eq_sum_univ (c - _)]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨⟨u, m⟩, rfl⟩) <| sum_mem fun i _ =>
      Submodule.smul_mem_smul ((ker _).1 (by simp [e i i.2, Fin.val_injective.extend_apply])) trivial
  exact M.one_notMem (by simpa using sub_mem (l (Submodule.mem_colon.2 fun c _ => b (Submodule.smul_mem_pointwise_smul c r ⊤ trivial))) a)

theorem sum_iterate_mul {ι : Type} (s : Finset ι) (f u : ι → A) {j : ℕ} (h : ∀ l < j, ∑ a ∈ s, f a * D^[l] (u a) = 0) (i l : ℕ) (le : i + l ≤ j) :
    ∑ a ∈ s, D^[i] (f a) * D^[l] (u a) = (-1) ^ i * ∑ a ∈ s, f a * D^[i + l] (u a) := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    have a := congr(D $((ih l (by omega)).trans (by rw [h _ (by omega), mul_zero] : _ = (0 : A))))
    have b := ih (l + 1) (by omega)
    rw [show i + (l + 1) = i + 1 + l by omega] at b
    simp only [map_sum, D.leibniz, smul_eq_mul, Finset.sum_add_distrib, map_zero, iterate_succ_apply', mul_comm (D^[l] _)] at a b ⊢
    linear_combination a - b

theorem exists_kernel [IsAlgClosed k] [Algebra.FiniteType k A] {V : Submodule k A} {j : ℕ} {z : A}
    (h : ∀ φ : A →ₐ[k] k, φ z ≠ 0 → ∀ i ≤ j, ∃ u ∈ V, HasOrder D φ i u) :
    ∃ (N : ℕ) (s : Finset V) (f : V → A), ∀ i ≤ j, ∑ u ∈ s, D^[i] (f u) * u = if i = j then z ^ N else 0 := by
  obtain ⟨N, m⟩ := exists_pow_smul_mem D (n := j + 1) fun φ n i l => h φ n i (by omega)
  obtain ⟨f, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (m fun i => if i.1 = j then (-1) ^ j else 0)
  replace e (i) (l : i ≤ j) : ∑ u ∈ f.support, f u * D^[i] u = if i = j then z ^ N * (-1) ^ j else 0 := by simpa [Finsupp.sum] using congr_fun e ⟨i, by omega⟩
  refine ⟨N, f.support, f, fun i l => (sum_iterate_mul D _ f Subtype.val (j := j) (fun l lt => by simp [e l lt.le, lt.ne]) i 0 l).trans ?_⟩
  rw [add_zero, e i l]
  split_ifs with c
  · rw [c, mul_left_comm, ← mul_pow]; simp
  · simp

end GaussianVarieties.Fibre
