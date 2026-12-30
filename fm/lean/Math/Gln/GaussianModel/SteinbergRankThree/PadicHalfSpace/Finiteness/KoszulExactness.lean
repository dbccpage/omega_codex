import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.KoszulComplex
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.GradedModules

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter
open Koszul

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {𝓡 : Finset (P → ℝ≥0)} {ω : P → ℝ≥0} {ι : Type} [Fintype ι] {p : ι → P → Cl}

theorem Koszul.mem_of_sup (k : ∀ i, IsFn 𝕜 (p i)) (e : ∀ z ∈ Y, Finset.univ.sup (‖p · z‖₊) = ω z) (i) : p i ∈ Sec 𝕜 Y ω :=
  ⟨k i, fun z m => e z m ▸ Finset.le_sup (f := (‖p · z‖₊)) (Finset.mem_univ i)⟩

theorem Koszul.nefOn_of_sup (k : ∀ i, IsFn 𝕜 (p i)) (e : ∀ z ∈ Y, Finset.univ.sup (‖p · z‖₊) = ω z) : NefOn 𝕜 Y ω :=
  (NefOn.finsetSup fun i _ => (k i).nefOn).congr fun z m => (Finset.sup_apply ..).trans (e z m)

namespace Domain
section
variable [LinearOrder ι] (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) (k : ∀ i, IsFn 𝕜 (p i)) (e : ∀ z ∈ Y, Finset.univ.sup (‖p · z‖₊) = ω z)
include d h k e

theorem exact_step {a b : ℝ≥0} (l : (ℓ : ℝ≥0)⁻¹ * a ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), Koszul.Exact 𝕜 Y (fun _ => ω) p (a • (σ * ω ^ n)) (b • (σ * ω ^ n)) := by
  obtain ⟨C, B⟩ := d.exists_le (nefOn_of_sup k e)
  let M (σ : P → ℝ≥0) := Chain 𝕜 Y (fun _ => ω) (a • σ) ⊓ (Chain 𝕜 Y (fun _ => ω) (b • σ)).comap ((linear p).restrictScalars 𝕜.int)
  have E {σ f} : f ∈ M σ ↔ f ∈ Chain 𝕜 Y (fun _ => ω) (a • σ) ∧ koszul p f ∈ Chain 𝕜 Y (fun _ => ω) (b • σ) := .rfl
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  refine (d.stable h k e M (a * (1 ⊔ C) ^ Fintype.card ι) (fun σ f m S => Sec_mono .rfl (fun z y => ?_) (m.1 S)) fun ρ σ c x f m => ?_).mono
    fun n H σ s f x y => ?_
  · simp only [Finset.prod_const, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_right_comm a _ (σ z)]
    exact mul_le_mul' le_rfl (pow_le_pow (le_sup_of_le_right (B z y)) le_sup_left S.card_le_univ)
  · simp only [E, koszul_smul, ← mul_smul_comm] at m ⊢
    exact m.imp (smul_mem x) (smul_mem x)
  obtain ⟨u, U, g, G, r⟩ := H σ s f ⟨x, y⟩
  refine ⟨∑ i, contract (g i) i, sum_mem fun i _ => by simpa [pow_succ, mul_assoc] using contract_mem (E.1 (G i)).1 i, ?_⟩
  have t : f - koszul p (∑ i, contract (g i) i) = u • f + ∑ i, contract (koszul p (g i)) i := by
    simp only [← koszul_contract, Finset.sum_add_distrib, sub_smul, one_smul] at r
    rw [koszul_sum]; linear_combination r
  rw [t]
  exact add_mem (chain_mono (fun z => (mul_assoc ..).ge.trans (mul_le_mul' l le_rfl)) (smul_mem U x))
    (sum_mem fun i _ => by simpa [pow_succ, mul_assoc] using contract_mem (E.1 (G i)).2 i)

theorem exact : ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ (k : ι → ℕ) (q : ι → P → Cl), ∀ c < (1 : ℝ≥0),
    (∀ i, q i - p i ^ k i ∈ Sec 𝕜 Y (c • ω ^ k i)) → ∀ m : ℕ, Koszul.Exact 𝕜 Y (ω ^ k ·) q (σ * ω ^ n) ((ℓ : ℝ≥0)⁻¹ ^ m • (σ * ω ^ n)) := by
  obtain ⟨b, B, G⟩ := d.gap (𝓡 := {ω}) (by simpa using nefOn_of_sup k e)
  have L : (ℓ : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_lt_ell.le
  let a (j : ℕ) := b ^ j ⊔ (ℓ : ℝ≥0)⁻¹
  have A (j) : a j ≤ 1 := sup_le (pow_le_one' B.le j) L
  have H (j) : ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ (k : ι → ℕ) (q : ι → P → Cl),
      (∀ i, q i - p i ^ k i ∈ Sec 𝕜 Y (b • ω ^ k i)) → Koszul.Exact 𝕜 Y (ω ^ k ·) q (σ * ω ^ n) (a j • (σ * ω ^ n)) := by
    induction j with
    | zero => simp [a, L, Koszul.Exact.refl]
    | succ j H =>
      filter_upwards [H, eventually_forall_ge_atTop.2
        (d.exact_step h k e (a := a j) (b := a (j + 1)) (le_sup_of_le_right (mul_le_of_le_one_right' (A j))))] with n H K σ s κ q c
      refine (H σ s κ q c).trans ((Koszul.Exact.pow (mem_of_sup k e) (fun m => ?_) κ).perturb (α := fun _ => b) c fun z => ?_)
        (fun z => mul_le_of_le_one_left' (A j)) fun z => mul_le_mul' (sup_le_sup_right (pow_le_pow_right_of_le_one' B.le j.le_succ) _) le_rfl
      · simpa [pow_add, mul_assoc] using K (n + m) (by simp) σ s
      · refine (mul_assoc b (a j) _).ge.trans (mul_le_mul' ?_ le_rfl)
        rw [NNReal.mul_sup, ← pow_succ']; exact sup_le_sup_left (mul_le_of_le_one_left' B.le) _
  obtain ⟨j, J⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 ell_pos) B
  refine (H j).mono fun n H σ s κ q c l x m => ?_
  replace H := H σ s κ q fun i => G _ (pow_mem (Submonoid.subset_closure (by simp)) _) c l (x i)
  rw [show a j = _ from sup_eq_right.2 J.le] at H
  induction m with
  | zero => simpa using Koszul.Exact.refl
  | succ m y =>
    refine y.trans ?_ (fun z => mul_le_of_le_one_left' (pow_le_one' L m)) fun z => mul_le_mul' (pow_le_pow_right_of_le_one' L m.le_succ) le_rfl
    simpa only [nnnorm_pow, nnnorm_ell, smul_smul, pow_succ] using H.scale (pow_mem (natCast_mem 𝕜 ℓ) m) (pow_ne_zero m (NeZero.ne _))

end

theorem koszul_exact [LinearOrder ι] (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) {p : ι → P → Cl} (k : ∀ i, IsFn 𝕜 (p i))
    (e : ∀ z ∈ Y, Finset.univ.sup (‖p · z‖₊) = ω z) :
    ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ (k : ι → ℕ) (q : ι → P → Cl) (c : ℝ≥0), c < 1 →
      (∀ i, q i - p i ^ k i ∈ Sec 𝕜 Y (c • ω ^ k i)) →
      let W (m : ℕ) (S : Finset ι) := Sec 𝕜 Y ((ℓ : ℝ≥0)⁻¹ ^ m • (σ * ω ^ (n + ∑ i ∈ S, k i)))
      ∀ (m) (f : Finset ι → P → Cl), (∀ S, f S ∈ W 0 S) → (∀ S, koszul q f S ∈ W m S) →
        ∃ g : Finset ι → P → Cl, (∀ S, g S ∈ W 0 S) ∧ ∀ S, f S - koszul q g S ∈ W m S :=
  (d.exact h k e).mono fun n H σ s κ q c l x m => by
    simp only [pow_add, ← Finset.prod_pow_eq_pow_sum, ← mul_assoc, pow_zero, one_smul, ← smul_mul_assoc _ (σ * ω ^ n)]
    exact H σ s κ q c l x m

end Domain
end SteinbergRankThree.Half
