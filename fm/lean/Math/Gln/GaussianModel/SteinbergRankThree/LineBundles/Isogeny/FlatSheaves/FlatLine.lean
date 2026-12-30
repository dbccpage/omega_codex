import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.RiemannRoch
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open Function
open scoped UpperHalfPlane
variable {S M N α : Type} [Ring S] [AddCommGroup M] [Module S M] [Module ℂ M] [Fintype α] {τ : ℍ} {Γ : Line S M} {d d' : ℤ} {a c c' : ℂ}
  {φ ψ : ℂ → M} {g : ℂ → ℂ} {y : α → ℂ}

@[irreducible] def Line.T (Γ : Line S M) (c : ℂ) : ℂ → Module.End S M := Classical.epsilon fun T => ∀ φ ∈ Γ 1 c, ∀ z, T z (φ 0) = φ z

open Classical in
def Line.lag [SMulCommClass S ℂ M] (Γ : Line S M) (τ : ℍ) (c : ℂ) (y : α → ℂ) (j : α) (z : ℂ) : Module.End S M :=
  ((∏ i ∈ {j}ᶜ, sigma τ (y j - y i))⁻¹ * ∏ i ∈ {j}ᶜ, sigma τ (z - y i)) • Γ.T (c + ∑ i, y i) (z - y j)

omit [Module ℂ M] in
theorem Line.cast (h : φ ∈ Γ d c) (e : d = d') (k : c = c') : φ ∈ Γ d' c' := e ▸ k ▸ h

theorem Sec.exists_eq_one (τ : ℍ) (h : 2 ≤ d) (c a : ℂ) : ∃ g ∈ Sec τ d c, g a = 1 := by
  simpa using Sec.exists_eval (τ := τ) (y := fun _ : Unit => a) Subsingleton.pairwise (d := d) (by simp; omega) c 1

namespace IsFlat
variable (h : IsFlat τ Γ)
include h

theorem existsUnique (ap : Apart τ y) (c : ℂ) (w : α → M) : ∃! φ, φ ∈ Γ (Fintype.card α) c ∧ ∀ i, φ (y i) = w i := by
  have e := (Fintype.equivFin α).symm
  simpa only [e.surjective.forall, comp] using h.eval c (w ∘ e) (ap.comp e.injective)

theorem eq_zero (m : φ ∈ Γ d c) (ap : Apart τ y) (l : d ≤ Fintype.card α) (z : ∀ i, φ (y i) = 0) : φ = 0 := by
  obtain ⟨n, e⟩ := Int.le.dest l
  ext a
  obtain ⟨b, p⟩ := exists_notMem_of_countable (countable_periods τ)
  have k := Line.cast (h.mul (Sec.pow (sigma_add_mem τ (b - a)) n) m) (by simpa using e) rfl
  simpa [sigma_ne_zero p] using congrFun ((h.existsUnique ap _ 0).unique ⟨k, by simp [z]⟩ ⟨zero_mem _, by simp⟩) a

theorem ext (m : φ ∈ Γ d c) (n : ψ ∈ Γ d c) (ap : Apart τ y) (l : d ≤ Fintype.card α) (z : ∀ i, φ (y i) = ψ (y i)) : φ = ψ :=
  sub_eq_zero.1 (h.eq_zero (sub_mem m n) ap l (by simp [z]))

theorem eq_zero_of_nonpos (m : φ ∈ Γ d c) (l : d ≤ 0) : φ = 0 := h.eq_zero m (y := Empty.elim) Subsingleton.pairwise l nofun

theorem eq_of_countable (m : φ ∈ Γ d c) (n : ψ ∈ Γ d c) {s : Set ℂ} (k : s.Countable) (z : ∀ a ∉ s, φ a = ψ a) : φ = ψ :=
  have ⟨_, ap, p⟩ := exists_apart τ (Fin d.toNat) k
  h.ext m n ap (by simp) fun i => z _ (p i)

theorem T_apply (m : φ ∈ Γ 1 c) (z : ℂ) : Γ.T c z (φ 0) = φ z := by
  unfold Line.T
  refine Classical.epsilon_spec (p := fun T : ℂ → Module.End S M => ∀ φ ∈ Γ 1 c, ∀ z, T z (φ 0) = φ z) ?_ φ m z
  have k (w : M) := h.existsUnique (y := fun _ : Unit => 0) Subsingleton.pairwise c fun _ => w
  let e := LinearEquiv.ofBijective ((LinearMap.proj 0).comp (Γ 1 c).subtype)
    ⟨fun φ ψ e => Subtype.ext ((k (ψ.1 0)).unique ⟨φ.2, fun _ => e⟩ ⟨ψ.2, fun _ => rfl⟩), fun w => have ⟨φ, p, _⟩ := k w; ⟨⟨φ, p.1⟩, p.2 ()⟩⟩
  exact ⟨fun z => .proj z ∘ₗ (Γ 1 c).subtype ∘ₗ e.symm.toLinearMap, fun φ m z => congrArg (·.1 z) (e.symm_apply_apply ⟨φ, m⟩)⟩

theorem T_spec (c : ℂ) (w : M) : (Γ.T c · w) ∈ Γ 1 c ∧ Γ.T c 0 w = w := by
  obtain ⟨φ, ⟨m, e⟩, -⟩ := h.existsUnique (y := fun _ : Unit => 0) Subsingleton.pairwise c fun _ => w
  simpa [← e (), h.T_apply m] using m

theorem T_mem (c : ℂ) (w : M) : (Γ.T c · w) ∈ Γ 1 c := (h.T_spec c w).1

theorem T_zero (c : ℂ) (w : M) : Γ.T c 0 w = w := (h.T_spec c w).2

theorem T_T (c a z : ℂ) (w : M) : Γ.T (c + a) z (Γ.T c a w) = Γ.T c (z + a) w := by simpa using h.T_apply (h.shift (h.T_mem c w) a) z

theorem T_neg (c a : ℂ) (w : M) : Γ.T (c + a) (-a) (Γ.T c a w) = w := by simp [h.T_T, h.T_zero]

theorem T_injective (c a : ℂ) : Injective (Γ.T c a) := LeftInverse.injective (h.T_neg c a)

variable [Algebra ℂ S] [IsScalarTower ℂ S M]

theorem lagrange_mem₂ (c : ℂ) (y : α → ℂ) (j : α) (w : M) : (Γ.lag τ c y j · w) ∈ Γ (Fintype.card α) c := by
  classical
  refine Line.cast (h.mul (Submodule.smul_mem _ _ (prod_sigma_mem τ {j}ᶜ y)) (h.shift (h.T_mem (c + ∑ i, y i) w) (-y j))) ?_ ?_
  · simp [← Finset.card_add_card_compl {j}]
  · simp [← Finset.sum_add_sum_compl {j} y]; ring

theorem lagrangeBasis_apply₂ [DecidableEq α] (ap : Apart τ y) (c : ℂ) (i j : α) (w : M) : Γ.lag τ c y j (y i) w = if i = j then w else 0 := by
  unfold Line.lag; split
  · subst i; rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun i m => sigma_ne_zero (ap (by simpa [eq_comm] using m)))]; simp [h.T_zero]
  · rw [Finset.prod_eq_zero (f := fun k => sigma τ (y i - y k)) (i := i) (by simpa) (by simp)]; simp

theorem sum_lagrange_mem (c : ℂ) (y : α → ℂ) (w : α → M) : (fun z => ∑ j, Γ.lag τ c y j z (w j)) ∈ Γ (Fintype.card α) c := by
  simpa only [Finset.sum_fn] using sum_mem fun j (_ : j ∈ Finset.univ) => h.lagrange_mem₂ c y j (w j)

theorem sum_lagrangeBasis_apply (ap : Apart τ y) (c : ℂ) (w : α → M) (i : α) : ∑ j, Γ.lag τ c y j (y i) (w j) = w i := by classical simp [h.lagrangeBasis_apply₂ ap]

theorem eq_sum_lagrangeBasis (m : φ ∈ Γ d c) (ap : Apart τ y) (e : Fintype.card α = d) (z : ℂ) : φ z = ∑ j, Γ.lag τ c y j z (φ (y j)) :=
  congrFun (h.ext m (Line.cast (h.sum_lagrange_mem c y (φ ∘ y)) e rfl) ap e.ge fun i => (h.sum_lagrangeBasis_apply ap c (φ ∘ y) i).symm) z

theorem exists_lagrange_eq_smul (c : ℂ) (y : α → ℂ) (j : α) :
    ∃ b p q, ∃ g ∈ Sec τ (Fintype.card α - 1) (c - b), ∀ z w, Γ.lag τ c y j z w = g z • Γ.T b z (Γ.T p q w) := by
  classical
  refine ⟨c + ∑ i, y i + -y j, c + ∑ i, y i, -y j, _,
    Submodule.smul_mem _ (∏ i ∈ {j}ᶜ, sigma τ (y j - y i))⁻¹ (Sec.cast (prod_sigma_mem τ {j}ᶜ y) ?_ ?_), fun z w => by rw [h.T_T]; rfl⟩
  · simp [← Finset.card_add_card_compl {j}]
  · simp [← Finset.sum_add_sum_compl {j} y]; ring

theorem exists_sum (m : φ ∈ Γ d c) :
    ∃ (n : ℕ) (b : Fin n → ℂ) (g : Fin n → ℂ → ℂ) (w : Fin n → M), (∀ j, g j ∈ Sec τ (d - 1) (c - b j)) ∧ φ = ∑ j, fun z => g j z • Γ.T (b j) z (w j) := by
  obtain l | l := le_total d 0
  · exact ⟨0, 0, 0, 0, nofun, by simpa using h.eq_zero_of_nonpos m l⟩
  lift d to ℕ using l
  obtain ⟨y, ap, -⟩ := exists_apart τ (Fin d) Set.countable_empty
  choose b p q g k e using h.exists_lagrange_eq_smul c y
  exact ⟨d, b, g, fun j => Γ.T (p j) (q j) (φ (y j)), by simpa using k, funext fun z => by simpa [e] using h.eq_sum_lagrangeBasis m ap (by simp) z⟩

theorem exists_eval (ap : Apart τ y) (l : Fintype.card α ≤ d) (c : ℂ) (w : α → M) : ∃ φ ∈ Γ d c, ∀ i, φ (y i) = w i := by
  obtain rfl | l := l.eq_or_lt
  · exact (h.existsUnique ap c w).exists
  obtain ⟨n, rfl⟩ := Int.le.dest l.le
  obtain ⟨b, p⟩ := exists_notMem_of_countable (Set.countable_iUnion fun i => (countable_periods τ).preimage (add_right_injective (y i)))
  obtain ⟨φ, m, e⟩ := (h.existsUnique ap (c - n * b) fun i => (sigma τ (y i + b) ^ n)⁻¹ • w i).exists
  refine ⟨_, Line.cast (h.mul (Sec.pow (sigma_add_mem τ b) n) m) (by simp) (by simp), fun i => ?_⟩
  simp [e, smul_smul, sigma_ne_zero (τ := τ) (y := y i + b) fun k => p (Set.mem_iUnion.2 ⟨i, k⟩)]

theorem exists_factor (m : φ ∈ Γ d c) (z : φ a = 0) : ∃ ψ ∈ Γ (d - 1) (c + a), ∀ x, φ x = sigma τ (x - a) • ψ x := by
  obtain l | l := le_or_gt d 0
  · exact ⟨0, zero_mem _, by simp [h.eq_zero_of_nonpos m l]⟩
  obtain ⟨y, ap, p⟩ := exists_apart τ (Fin (d - 1).toNat) ((countable_periods τ).preimage (sub_left_injective (b := a)))
  obtain ⟨ψ, n, e⟩ := h.exists_eval ap (d := d - 1) (by simp; omega) (c + a) fun i => (sigma τ (y i - a))⁻¹ • φ (y i)
  refine ⟨ψ, n, congrFun (h.ext m (Line.cast (h.mul (sigma_sub_mem τ a) n) (by simp) (by simp)) (y := (Option.elim · a y)) ?_ (by simp; omega) ?_)⟩
  · rintro (_ | i) (_ | j) k
    exacts [(k rfl).elim, fun k => p j (by simpa using neg_mem k), p i, ap (by simpa using k)]
  · rintro (_ | i)
    · simp [z]
    · simp [e, smul_smul, sigma_ne_zero (p i)]

theorem map_mem [AddCommGroup N] [Module S N] [Module ℂ N] [IsScalarTower ℂ S N] {Γ' : Line S N} (k : IsFlat τ Γ') (f : M →ₗ[S] N)
    (e : ∀ c z w, f (Γ.T c z w) = Γ'.T c z (f w)) (m : φ ∈ Γ d c) : (fun z => f (φ z)) ∈ Γ' d c := by
  obtain ⟨n, b, g, w, p, rfl⟩ := h.exists_sum m
  convert sum_mem fun j (_ : j ∈ Finset.univ) => Line.cast (d' := d) (c' := c) (k.mul (p j) (k.T_mem (b j) (f (w j)))) (by simp) (by simp)
  simp [e]

variable [HasDim S]

theorem finDim [FinMod S M] (d : ℤ) (c : ℂ) : FinDim (Γ d c) :=
  have ⟨y, ap, _⟩ := exists_apart τ (Fin d.toNat) Set.countable_empty
  .of_map (.funLeft S M y) fun _ m z => h.eq_zero m ap (by simp) (congrFun z)

theorem realDim_eq_mul_size [FinMod S M] (d : ℕ) (c : ℂ) : realDim (Γ d c) = d * size S M := by
  obtain ⟨y, ap, -⟩ := exists_apart τ (Fin d) Set.countable_empty
  rw [← realDim_map_eq (f := .funLeft S M y) fun _ m z => h.eq_zero m ap (by simp) (congrFun z),
    (eq_top_iff (a := (Γ d c).map (.funLeft S M y))).2 fun w _ => (h.exists_eval ap (d := d) (by simp) c w).imp fun _ p => ⟨p.1, funext p.2⟩]
  simp [realDim_top_fun]

end IsFlat
