import Gln.GaussianModel.SteinbergRankThree.Generation.PeakSections.BrianconSkoda

namespace SteinbergRankThree.CoordinateGeneration.Global
open Half Filter Finset
open Submodule (span)
open scoped NNReal Pointwise

variable [Datum] {𝕜 : Coef} {P Q ι κ J : Type} [Leaf P] [Leaf Q] [Fintype J] {Y : Set P} {σ τ : ι → P → ℝ≥0} {ω ω' : P → ℝ≥0}

def Tame (𝕜 : Coef) (Y : Set P) (σ : ι → P → ℝ≥0) : Prop :=
  ∃ 𝓡 : Finset (P → ℝ≥0), (∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) ∧ ∀ i, σ i ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0))

namespace Tame

theorem const (h : NefOn 𝕜 Y ω) : Tame 𝕜 Y fun _ : ι => ω := ⟨{ω}, by simpa, fun _ => Submonoid.subset_closure (by simp)⟩

theorem mul : Tame 𝕜 Y σ → Tame 𝕜 Y τ → Tame 𝕜 Y fun i y => σ i y * τ i y := by
  classical
  rintro ⟨A, a, x⟩ ⟨B, b, y⟩
  exact ⟨A ∪ B, forall_mem_union.2 ⟨a, b⟩, fun i => mul_mem (Submonoid.closure_mono (by simp) (x i)) (Submonoid.closure_mono (by simp) (y i))⟩

theorem pow (h : Tame 𝕜 Y σ) (e : ι → ℕ) : Tame 𝕜 Y fun i y => σ i y ^ e i := h.imp fun _ h => ⟨h.1, fun i => pow_mem (h.2 i) _⟩

theorem subset (h : Tame 𝕜 Y σ) {Z} (l : Z ⊆ Y) : Tame 𝕜 Z σ := h.imp fun _ h => ⟨fun ρ m => (h.1 ρ m).subset l, h.2⟩

theorem reindex (h : Tame 𝕜 Y σ) (f : κ → ι) : Tame 𝕜 Y fun i => σ (f i) := h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

theorem prod {ρ : J → P → ℝ≥0} (h : ∀ j, NefOn 𝕜 Y (ρ j)) : Tame 𝕜 Y fun (j : Σ m, Fin m → J) y => ∏ l, ρ (j.2 l) y := by
  classical
  exact ⟨univ.image ρ, by simpa, fun j => by simp only [← prod_fn]; exact prod_mem fun _ _ => Submonoid.subset_closure (by simp)⟩

theorem comp (h : Tame 𝕜 Y σ) {φ : Q → P} (k : IsFn 𝕜 φ) {Z} (l : Set.MapsTo φ Z Y) : Tame 𝕜 Z fun i y => σ i (φ y) := by
  classical
  obtain ⟨A, a, x⟩ := h
  refine ⟨A.image (· ∘ φ), forall_mem_image.2 fun ρ m => (a ρ m).comp k l, fun i => ?_⟩
  refine (Submonoid.closure_le (S := (Submonoid.closure _).comap (MonoidHom.pi fun y => Pi.evalMonoidHom (fun _ => ℝ≥0) (φ y)))).2 ?_ (x i)
  exact fun ρ m => Submonoid.subset_closure (mem_coe.2 (mem_image.2 ⟨ρ, m, rfl⟩))

variable (h : Tame 𝕜 Y σ) (D : Domain 𝕜 Y)
include h D

theorem generate {θ : J → P → Cl} (k : ∀ j, θ j ∈ Sec 𝕜 Y ω') (e : ∀ y ∈ Y, ∃ j, ω y ≤ ‖θ j y‖₊) : ∀ᶠ d : ℕ in atTop, ∀ i n, ∀ ε > (0 : ℝ≥0),
    (Sec 𝕜 Y fun y => σ i y * ω y ^ (d + n)) ≤
      span 𝕜.int (Set.range θ) ^ n * (Sec 𝕜 Y fun y => σ i y * ω' y ^ d) ⊔ Sec 𝕜 Y fun y => ε * (σ i y * ω' y ^ (d + n)) := by
  classical
  obtain ⟨A, a, x⟩ := h
  obtain ⟨s, S⟩ := (Set.finite_range θ).exists_finset_coe
  have K : ∀ g ∈ s, g ∈ Sec 𝕜 Y ω' := fun g m => Set.forall_mem_range.2 k g (S.le m)
  have L (y) (m : y ∈ Y) : ω y ≤ maxNorm s y := (e y m).elim fun j l => le_sup_of_le (f := (‖· y‖₊)) (mem_coe.1 (S.ge ⟨j, rfl⟩)) l
  have U (y) (m : y ∈ Y) : maxNorm s y ≤ ω' y := Finset.sup_le fun g x => (K g x).2 y m
  filter_upwards [D.generate (τ := 1) a (fun g m => (K g m).1) (Set.eqOn_refl ..) ⟨1, by rintro _ ⟨_, _, rfl⟩; rfl⟩] with d G i n ε p
  replace G := G _ (x i) n ε p
  rw [one_mul, S] at G
  exact (Sec_mono le_rfl fun y m => mul_le_mul_right (pow_le_pow_left' (L y m) _) _).trans (G.trans (sup_le_sup
    (mul_le_mul_right (Sec_mono le_rfl fun y m => mul_le_mul_right (pow_le_pow_left' (U y m) _) _) _)
    (Sec_mono le_rfl fun y m => mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' (U y m) _) _) ε)))

theorem monomials {θ : J → P → Cl} (k : ∀ j, θ j ∈ Sec 𝕜 Y ω) (e : ∀ y ∈ Y, ∃ j, ω y ≤ ‖θ j y‖₊) : ∀ᶠ d : ℕ in atTop, ∀ i n, ∀ ε > (0 : ℝ≥0),
    (Sec 𝕜 Y fun y => σ i y * ω y ^ (d + n)) ≤
      (⨆ j : Fin n → J, Sec 𝕜 Y fun y => (∏ l, ‖θ (j l) y‖₊) * (σ i y * ω y ^ d)) ⊔ Sec 𝕜 Y fun y => ε * (σ i y * ω y ^ (d + n)) := by
  refine (h.generate D k e).mono fun d G i n ε p => (G i n ε p).trans (sup_le_sup_right ?_ _)
  rw [← Submodule.le_div_iff_mul_le, Submodule.span_pow, Submodule.span_le]
  intro f m g x
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 m
  choose j e using fun l => (f l).2
  simp only [List.prod_ofFn, ← e]
  exact Submodule.mem_iSup_of_mem j (mul_mem_Sec ⟨mem_Fn.1 (prod_mem fun l _ => mem_Fn.2 (k _).1), by simp⟩ x)

theorem split [Nonempty J] {ν : J → P → ℝ≥0} (o : NefOn 𝕜 Y ω) (k : ∀ j, NefOn 𝕜 Y (ω * ν j)) (l : ∀ j y, ν j y ≤ 1) :
    ∃ d, ∀ i n e g, d + Fintype.card J * n ≤ e → e ≤ g → ∀ ε > (0 : ℝ≥0), (Sec 𝕜 Y fun y => σ i y * ω y ^ g * univ.sup (ν · y) ^ e) ≤
      (⨆ j, Sec 𝕜 Y fun y => σ i y * ω y ^ g * ν j y ^ n) ⊔ Sec 𝕜 Y fun y => σ i y * ω y ^ g * ε := by
  classical
  obtain ⟨A, a, x⟩ := (h.reindex Prod.fst).mul ((const o).pow (Prod.snd : ι × ℕ → ℕ))
  choose s i e using k
  have E : Set.EqOn (maxNorm (univ.biUnion s)) (fun y => ω y * univ.sup (ν · y)) Y := fun y m => by
    simp only [maxNorm, sup_biUnion, NNReal.mul_finset_sup]; exact sup_congr rfl fun a _ => e a m
  have S (g) (m : g ∈ univ.biUnion s) : ∃ j, g ∈ Sec 𝕜 Y (ω * ν j) := by
    obtain ⟨a, -, m⟩ := mem_biUnion.1 m
    exact ⟨a, i a g m, fun z y => e a y ▸ le_sup (f := (‖· z‖₊)) m⟩
  have L (y) : univ.sup (ν · y) ≤ 1 := Finset.sup_le fun j _ => l j y
  have U (y) : univ.sup (ω * ν ·) y ≤ ω y := by simpa using fun j => mul_le_of_le_one_right' (l j y)
  obtain ⟨d, G⟩ := (D.generate (τ := 1) a (fun g m => (S g m).choose_spec.1) E ⟨1, by rintro _ ⟨_, _, rfl⟩; rfl⟩).exists
  refine ⟨d, fun i n e g u v ε p => ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (u.trans v)
  refine (Sec_mono le_rfl fun y _ => ?_).trans ((G _ (x (i, r)) (Fintype.card J * n) ε p).trans (sup_le_sup ?_ (Sec_mono le_rfl fun y _ => ?_)))
  · grw [pow_le_pow_of_le_one zero_le (L y) u]; apply le_of_eq; simp only [one_mul, Pi.mul_apply, Pi.pow_apply]; ring
  · grw [span_pow_le_iSup S, Submodule.iSup_mul]
    refine iSup_mono fun j => Submodule.mul_le.2 fun f x g y => Sec_mono le_rfl (fun y _ => ?_) (mul_mem_Sec x y)
    simp only [one_mul, Pi.mul_apply, Pi.pow_apply]
    grw [L, U, pow_add, pow_add, ← pow_sub_mul_pow _ (Nat.le_mul_of_pos_left n (Fintype.card_pos (α := J)))]; apply le_of_eq; ring
  · simp only [one_mul, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]; grw [L]; apply le_of_eq; ring

end SteinbergRankThree.CoordinateGeneration.Global.Tame
