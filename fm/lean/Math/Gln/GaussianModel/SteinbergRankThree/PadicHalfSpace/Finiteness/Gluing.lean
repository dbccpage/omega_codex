import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.KoszulExactness

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter
open Koszul

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {𝓡 : Finset (P → ℝ≥0)} {ω : P → ℝ≥0} {ι : Type} [Fintype ι]

private theorem domain_le (d : Domain 𝕜 Y) (h : NefOn 𝕜 Y ω) : Domain 𝕜 {z ∈ Y | ω z ≤ 1} := by
  classical
  obtain ⟨R, s, a, rfl⟩ := d
  obtain ⟨t, b, e⟩ := h
  refine ⟨R, s ∪ t, Finset.forall_mem_union.2 ⟨a, b⟩, Set.ext fun z => ?_⟩
  simp only [mem_ofPred_eq, Finset.forall_mem_union, ← and_assoc]
  exact and_congr_right fun m => e m ▸ Finset.sup_le_iff

theorem Domain.glue (d : Domain 𝕜 Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) {θ : ι → P → Cl} (k : ∀ i, IsFn 𝕜 (θ i)) (u : ∀ i, IsFn 𝕜 fun z => (θ i z)⁻¹)
    (v : ∀ i z, θ i z ≠ 0) (e : ∀ z ∈ Y, Finset.univ.sup (‖θ · z‖₊) = ω z) {c : ℝ≥0} (l : c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ (m : ℕ) (f : ι → P → Cl),
      let U (c : ℝ≥0) (i) := {z ∈ Y | c * ω z ≤ ‖θ i z‖₊}
      (∀ i, f i ∈ Sec 𝕜 (U c i) (σ * ω ^ n)) → (∀ i j, f i - f j ∈ Sec 𝕜 (U c i ∩ U c j) ((ℓ : ℝ≥0)⁻¹ ^ m • (σ * ω ^ n))) →
        ∃ g ∈ Sec 𝕜 Y (σ * ω ^ n), ∀ i, g - f i ∈ Sec 𝕜 (U 1 i) ((ℓ : ℝ≥0)⁻¹ ^ m • (σ * ω ^ n)) := by
  let _ : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  refine (d.exact h k e).mono fun n H σ s m f => ?_
  intro U F C
  have w := nefOn_of_sup k e
  have T := mem_of_sup k e
  have L : (ℓ : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_lt_ell.le
  obtain ⟨t, t₁, t₂⟩ := (NefOn.of_closure h s).mul (w.pow n)
  replace H (K : ℕ) := H σ s (fun _ => K) (θ · ^ K) 0 one_pos (by simp) m
  generalize σ * ω ^ n = τ at *
  obtain ⟨a, A⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 ell_pos) l
  let V (i) := {z ∈ Y | (ℓ : ℝ≥0)⁻¹ * ω z ^ a ≤ ‖θ i z‖₊ ^ a}
  have D (i) : Domain 𝕜 (V i) := by
    convert domain_le d (((isFn_natCast ℓ).nefOn.mul (w.pow a)).mul ((u i).nefOn.pow a)) using 1
    ext z; simp [V, mul_inv_le_iff₀ (pow_pos (nnnorm_pos.2 (v i z)) a)]
  have VU (i) : V i ⊆ U c i := fun z x => ⟨x.1, le_of_pow_le_pow_left₀ (n := a) (by rintro rfl; exact A.not_ge L) (by simp)
    (by grw [mul_pow, A]; exact x.2)⟩
  have UV (i) : U 1 i ⊆ V i := fun z x => ⟨x.1, by grw [L, ← x.2]; simp⟩
  choose N g G E using fun i => (D i).dense t₁ (Sec_mono (VU i) (fun z x => (t₂ x.1).ge) (F i)) (pow_pos (inv_pos.2 ell_pos) m)
  replace E (i) : f i - g i ∈ Sec 𝕜 (V i) ((ℓ : ℝ≥0)⁻¹ ^ m • τ) := Sec_mono .rfl (fun z x => mul_le_mul' le_rfl ((F i).2 z (VU i x))) (E i)
  obtain ⟨R, _, -, r⟩ := d
  let M := (R + 1) * Finset.univ.sup N
  obtain ⟨K, off⟩ : ∃ K : ℕ, ∀ i j, θ i ^ K * g j ∈ Sec 𝕜 (Y \ V i) ((ℓ : ℝ≥0)⁻¹ ^ m • τ * ω ^ K) := by
    refine ⟨a * (m + M), fun i j => ⟨((k i).pow _).mul (G j).1, fun z x => ?_⟩⟩
    have b : ‖g j z‖₊ ≤ ℓ ^ M * τ z := ((G j).2 z trivial).trans <| mul_le_mul' (by
      grw [mem_region_iff_height.1 (r ▸ x.1).1, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right' one_lt_ell.le (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))) (t₂ x.1).le
    simp only [Pi.mul_apply, Pi.pow_apply, nnnorm_mul, nnnorm_pow, pow_mul, Pi.smul_apply, smul_eq_mul]
    grw [b, (not_le.1 fun y => x.2 ⟨x.1, y⟩).le]
    have := ell_pos
    apply le_of_eq; simp only [mul_pow, pow_add, inv_pow]; field_simp
  have small (z) : ((ℓ : ℝ≥0)⁻¹ ^ m • τ) z ≤ τ z := mul_le_of_le_one_left' (pow_le_one' L m)
  have res {f ρ} {Z Z' : Set P} (x : f ∈ Sec 𝕜 Z ρ) (s : Z' ⊆ Z) : f ∈ Sec 𝕜 Z' ρ := Sec_mono s (fun _ _ => le_rfl) x
  obtain ⟨b, B, X⟩ := (H K).one (F := fun i => θ i ^ K * g i) (fun i => by
    have x : θ i ^ K * g i ∈ Sec 𝕜 (V i) (τ * ω ^ K) := of_eq (mul_mem_Sec (sub_mem (res (F i) (VU i))
      (Sec_mono .rfl (fun z _ => small z) (E i))) (res (pow_mem_Sec (T i) K) fun _ x => x.1)) (by ring) rfl
    exact ⟨x.1, fun z y => (em _).elim (x.2 z) fun n => ((off i i).2 z ⟨y, n⟩).trans (mul_le_mul' (small z) le_rfl)⟩) fun i j => by
    have o (i j) : θ i ^ K * (θ j ^ K * g j) - θ j ^ K * (θ i ^ K * g i) ∈ Sec 𝕜 (Y \ V i) ((ℓ : ℝ≥0)⁻¹ ^ m • τ * (ω ^ K * ω ^ K)) :=
      of_eq (mul_mem_Sec (sub_mem (off i j) (off i i)) (res (pow_mem_Sec (T j) K) fun _ x => x.1)) (by ring) (mul_assoc ..).symm
    have x : θ i ^ K * (θ j ^ K * g j) - θ j ^ K * (θ i ^ K * g i) ∈ Sec 𝕜 (V i ∩ V j) ((ℓ : ℝ≥0)⁻¹ ^ m • τ * (ω ^ K * ω ^ K)) :=
      of_eq (mul_mem_Sec (sub_mem (sub_mem (res (E i) inter_subset_left) (res (E j) inter_subset_right))
        (res (C i j) (inter_subset_inter (VU i) (VU j)))) (res (mul_mem_Sec (pow_mem_Sec (T i) K) (pow_mem_Sec (T j) K)) fun _ x => x.1.1)) (by ring) rfl
    exact ⟨x.1, fun z y => (em _).elim (fun a => (em _).elim (x.2 z ⟨a, ·⟩) ((sub_mem_comm_iff.1 (o j i)).2 z ⟨y, ·⟩)) ((o i j).2 z ⟨y, ·⟩)⟩
  refine ⟨b, B, fun i => ?_⟩
  suffices x : g i - b ∈ Sec 𝕜 (U 1 i) ((ℓ : ℝ≥0)⁻¹ ^ m • τ) from of_eq (neg_mem (add_mem x (res (E i) (UV i)))) (by ring) rfl
  refine ⟨(G i).1.sub B.1, fun z x => le_of_mul_le_mul_right ?_ (pow_pos (nnnorm_pos.2 (v i z)) K)⟩
  have y := (X i).2 z x.1
  rw [← mul_sub, mul_comm] at y
  simpa [((T i).2 z x.1).antisymm (by simpa using x.2)] using y

end SteinbergRankThree.Half
