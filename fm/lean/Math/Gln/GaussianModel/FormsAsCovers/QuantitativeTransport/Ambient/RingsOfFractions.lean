import Gln.GaussianModel.QuaternionForms.Length.Theorems

noncomputable section
namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Matrix

variable {F K ι κ : Type} [OpField F] [OpField K] [Fintype ι] [Fintype κ] {S : Set (F × K)} {x y : F × K}

theorem rk_schur [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι K) (X : Matrix ι κ K) (C : Matrix κ ι K) {σ : κ → K} (u : ∀ k, IsUnit (σ k)) :
    Mx.rk (fromBlocks A (X * diagonal σ) C (diagonal σ)) = Mx.rk (A - X * C) + Fintype.card κ := by
  choose τ a b using fun k => isUnit_iff_exists.1 (u k)
  have a : diagonal σ * diagonal τ = 1 := by simp [a]
  have b : diagonal τ * diagonal σ = 1 := by simp [b]
  rw [← Mx.rk_one (A := K), ← Mx.rk_fromBlocks]
  generalize diagonal σ = D, diagonal τ = E at *
  have le {M N : Matrix (ι ⊕ κ) (ι ⊕ κ) K} (P Q : Matrix _ _ K) (e : P * N * Q = M) : Mx.rk M ≤ Mx.rk N := e ▸ (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
  refine (le (fromBlocks 1 X 0 1) (fromBlocks 1 0 C D) ?_).antisymm (le (fromBlocks 1 (-X) 0 1) (fromBlocks 1 0 (-(E * C)) E) ?_) <;>
    simp [fromBlocks_multiply, ← Matrix.mul_assoc, a, sub_eq_add_neg]

def IsPure (S : Set (F × K)) : Prop := ∀ (ι : Type) [Fintype ι] (a : ι → ι → F × K), (∀ i j, a i j ∈ S) →
  Mx.rk (.of fun i j => (a i j).1) = Mx.rk (.of fun i j => (a i j).2)

variable (S) in
def divided : ℕ → Set (F × K)
  | 0 => S
  | n + 1 => {z | ∃ a ∈ divided n, ∃ c ∈ divided n, ∃ σ ∈ divided n, ∃ x, IsUnit σ ∧ x * σ ∈ divided n ∧ a - x * c = z}

variable (zero : 0 ∈ S) (one : 1 ∈ S)
include zero one

theorem divided_mono : Monotone (divided S) := by
  have step n (h : S ⊆ divided S n) : divided S n ⊆ divided S (n + 1) := fun a m => ⟨a, m, 0, h zero, 1, h one, 0, isUnit_one, by simpa using h zero, by simp⟩
  exact monotone_nat_of_le_succ fun n => step n (n.rec le_rfl fun n h => h.trans (step n h))

theorem IsPure.divided (h : IsPure S) (n) : IsPure (divided S n) := by
  classical
  induction n with
  | zero => exact h
  | succ n ih =>
    intro ι _ z m
    choose a ma c mc σ mσ x u mb e using m
    let M := fromBlocks (of a) (of fun i (k : ι × ι) => if k.1 = i then x k.1 k.2 * σ k.1 k.2 else 0) (of fun (k : ι × ι) j => if k.2 = j then c k.1 k.2 else 0)
      (diagonal fun k => σ k.1 k.2)
    have key {R : Type} [OpField R] (f : F × K →+* R) : Mx.rk (M.map f) = Mx.rk (.of fun i j => f (z i j)) + Fintype.card (ι × ι) := by
      convert rk_schur ((of a).map f) (of fun i (k : ι × ι) => if k.1 = i then f (x k.1 k.2) else 0) (of fun k j => if k.2 = j then f (c k.1 k.2) else 0)
        fun k => (u k.1 k.2).map f using 2
      · ext (_ | _) (_ | _) <;> simp [M, apply_ite f, diagonal_apply]
      · congr 1; ext; simp [← e, mul_apply, Fintype.sum_prod_type]
    refine add_right_cancel ((key (.fst ..)).symm.trans ((ih _ M ?_).trans (key (.snd ..))))
    have := divided_mono zero one n.zero_le zero
    rintro (_ | _) (_ | _) <;> simp [M, diagonal_apply, ite_mem, *]

def fractions : Subring (F × K) :=
  have key {a x c} : (∀ᶠ n in .atTop, a ∈ divided S n) → (∀ᶠ n in .atTop, x ∈ divided S n) → (∀ᶠ n in .atTop, c ∈ divided S n) →
      ∀ᶠ n in .atTop, a - x * c ∈ divided S n := fun p q r => let ⟨n, p, q, r⟩ := (p.and (q.and r)).exists
    Filter.eventually_atTop.2 ⟨n + 1, fun _ l => divided_mono zero one l ⟨a, p, c, r, 1, divided_mono zero one n.zero_le one, x, isUnit_one, by simpa, rfl⟩⟩
  have base {a} (m : a ∈ S) : ∀ᶠ n in .atTop, a ∈ divided S n := .of_forall fun n => divided_mono zero one n.zero_le m
  { carrier := {z | ∀ᶠ n in .atTop, z ∈ divided S n}
    zero_mem' := base zero
    one_mem' := base one
    neg_mem' h := by simpa using key (base zero) h (base one)
    add_mem' h k := by simpa using key h (key (base zero) k (base one)) (base one)
    mul_mem' h k := by simpa using key (base zero) (key (base zero) h (base one)) k }

theorem mem_fractions (m : y ∈ S) (u : IsUnit y) (k : x * y ∈ S) : x ∈ fractions zero one :=
  neg_mem_iff.1 (Filter.eventually_atTop.2 ⟨1, fun _ l => divided_mono zero one l ⟨0, zero, 1, one, y, m, x, u, k, by simp⟩⟩)

theorem subset_fractions (m : x ∈ S) : x ∈ fractions zero one := mem_fractions _ _ one isUnit_one (by simpa)

variable {zero one}

theorem IsPure.norm_eq (h : IsPure S) (m : x ∈ fractions zero one) : ‖x.1‖ = ‖x.2‖ := by
  obtain ⟨n, m⟩ := Filter.Eventually.exists m
  simpa [Mx.rk_unit] using h.divided zero one n Unit _ fun _ _ => m

theorem IsPure.unique (h : IsPure S) (m : x ∈ fractions zero one) (k : y ∈ fractions zero one) (e : x.1 = y.1) : x.2 = y.2 := by
  simpa [e, sub_eq_zero] using (h.norm_eq (sub_mem m k)).symm

end FormsAsCovers.Rate
