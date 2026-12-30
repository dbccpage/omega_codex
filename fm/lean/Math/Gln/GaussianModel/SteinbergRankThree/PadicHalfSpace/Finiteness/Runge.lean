import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.GradedInduction

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter
open scoped Pointwise
open Submodule (span)
open Rees

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {𝓡 : Finset (P → ℝ≥0)} {s : Finset (P → Cl)} {ω : P → ℝ≥0} {R : ℕ}

theorem Rees.monomials (l : region P R ⊆ Y) (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) (k : ∀ g ∈ s, IsFn 𝕜 g) :
    ∃ N : ℕ, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ (n : ℕ) (L : Submodule 𝕜.int (P → Cl)),
      (∀ m, ∀ i ≤ N, n = m + i → ∀ q ∈ (s : Set (P → Cl)) ^ m, ∀ j : ℕ,
        ∀ g ∈ Sec 𝕜 Y fun z => (height z / ℓ ^ R) ^ j * (1 ⊔ height z / ℓ ^ R) ^ N * (σ z * maxNorm s z ^ i), q * g ∈ L) →
      ∀ ε > (0 : ℝ≥0), Sec 𝕜 (region P R) (σ * maxNorm s ^ n) ≤ L ⊔ Sec 𝕜 (region P R) (ε • (σ * maxNorm s ^ n)) := by
  obtain ⟨t, b, M⟩ := exists_isModel_region P 𝕜 R
  let H (z : P) := 1 ⊔ height z / ℓ ^ R
  have one : 1 ≤ H := fun _ => le_sup_left
  have mon {a} (m : a ∈ Algebra.adjoin 𝕜.int t) (L) (h : ∀ j : ℕ, (Sec 𝕜 univ fun z : P => (height z / ℓ ^ R) ^ j) ≤ L) : a ∈ L := by
    refine (Algebra.adjoin_toSubmodule_le _).2 (fun a m => Exists.elim ?_ fun j => @h j a) m
    induction m using Submonoid.closure_induction_right with
    | one => exact ⟨0, isFn_one, by simp⟩
    | mul_right a _ c m h => exact h.elim fun j h => ⟨j + 1, mul_mem_Sec h (b m)⟩
  refine (M.induction l h k (eqOn_refl ..) 1 (fun σ n f => f ∈ tame 𝕜 H Y (σ * maxNorm s ^ n))
    (fun σ n f x => (Eventually.exists x).elim fun j x => Sec_mono l (fun z m => by
      simp [H, div_le_one_of_le₀ (mem_region_iff_height.1 m)]) x) atTop (fun N σ n f => n ≤ N ∧ f ∈ Sec 𝕜 Y (H ^ N * (σ * maxNorm s ^ n)))
    fun _ n _ => (eventually_ge_atTop n).and).exists.imp fun N I σ m n L gen ε p f F => ?_
  obtain ⟨r, fn, e⟩ := (NefOn.of_closure h m).mul (.pow ⟨s, k, eqOn_refl ..⟩ n)
  obtain ⟨u, U, T⟩ := M.dense one (fun a m => mon m _ fun j a h => mem_tame one (n := j)
    (Sec_mono .rfl (fun z _ => (pow_le_pow_left' le_sup_right j).trans (mul_one _).ge) h)) fn ((Sec_congr (e.mono l)).ge F) (lt_min p one_pos)
  have F' : (1 - u) * f ∈ Sec 𝕜 (region P R) (σ * maxNorm s ^ n) :=
    Integral.mul_mem_Sec (sub_mem (one_mem _) (Sec_mono .rfl (fun _ _ => inf_le_right) U)) F
  rw [← sup_right_idem]; refine mem_sup (Sec_mono .rfl (fun _ _ => inf_le_left) U) F ?_
  refine (I σ m n _ (Eventually.mono T fun j h => Sec_mono (subset_univ _) (fun z m => mul_le_mul_right (e m).le _) h) ε p L ?_).elim
    fun u I => mem_sup I.2.1 F' I.2.2
  rintro τ i g ⟨l, G⟩ ρ d rfl y a A c C q Q
  rw [Submodule.span_pow] at Q
  refine Submodule.span_le (p := L.comap (LinearMap.mulRight _ (a * (c * g)))).2 (fun q Q => ?_) Q
  refine mon A ((L.comap (LinearMap.mulLeft _ q)).comap (LinearMap.mulRight _ (c * g))) fun j a A => ?_
  exact gen d i l y q Q j _ (Sec_mono .rfl (fun z _ => le_of_eq (by simp only [Pi.mul_apply, Pi.pow_apply, H]; ring))
    (mul_mem_Sec (Sec_mono (subset_univ _) (fun _ _ => le_rfl) A) (mul_mem_Sec C G)))

theorem runge (𝕜 : Coef) (R : ℕ) : ∃ n : ℕ, ∀ k : ℕ, ∀ f ∈ Integral 𝕜 (region P R),
    ∃ g ∈ Sec 𝕜 univ fun z => (1 ⊔ height z / ℓ ^ R) ^ (k + n), f - g ∈ Sec 𝕜 (region P R) fun z => (height z / ℓ ^ R) ^ k := by
  refine (monomials (𝕜 := 𝕜) (𝓡 := ∅) (s := ∅) (subset_univ (region P R)) (by simp) (by simp)).imp fun n I k f F => ?_
  suffices h : f ∈ (Sec 𝕜 univ fun z => (1 ⊔ height z / ℓ ^ R) ^ (k + n)) ⊔ Sec 𝕜 (region P R) fun z => (height z / ℓ ^ R) ^ k by
    obtain ⟨g, a, h, b, rfl⟩ := Submodule.mem_sup.1 h; exact ⟨g, a, by simpa⟩
  refine sup_le le_rfl (le_sup_of_le_right (Sec_mono .rfl fun z _ => ?_))
    (I 1 (one_mem _) 0 _ ?_ _ (pow_pos (one_div_pos.2 (pow_pos ell_pos R)) k) (by rwa [pow_zero, mul_one]))
  · simp only [pow_zero, mul_one, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; gcongr; simp
  intro m i _ e q Q j g G
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 e.symm
  obtain rfl : q = 1 := Q
  simp only [pow_zero, Pi.one_apply, mul_one, one_mul] at G ⊢
  obtain l | l := le_total j k
  · exact Submodule.mem_sup_left (Sec_mono .rfl (fun z _ => by
      rw [pow_add]; exact mul_le_mul_left (pow_le_pow le_sup_right le_sup_left l) _) G)
  refine Submodule.mem_sup_right (Sec_mono (subset_univ _) (fun z m => ?_) G)
  have b := div_le_one_of_le₀ (mem_region_iff_height.1 m) zero_le
  simpa [b] using pow_le_pow_right_of_le_one' b l

theorem Rees.peaks {C m q} (p : ∀ z, 0 < ω z) (h : ∀ θ ∈ s, IsPeak ω C θ) (Q : q ∈ (s : Set (P → Cl)) ^ m) :
    ∃ r ≤ (1 : P → ℝ≥0), q ∈ Sec 𝕜 Y (r * ω ^ m) ∧ ∀ y z, (r y * r z) ^ C * height z ^ m ≤ ((ℓ * height y) ^ m) ^ C := by
  induction m generalizing q with
  | zero => obtain rfl : q = 1 := Q; exact ⟨1, le_rfl, ⟨isFn_one, by simp⟩, by simp⟩
  | succ m I =>
    obtain ⟨q, Q, θ, T, rfl⟩ := Q
    obtain ⟨r, l, Q, d⟩ := I Q
    have h := h θ T
    refine ⟨r * fun z => ‖θ z‖₊ / ω z, mul_le_one' l fun z => div_le_one_of_le₀ (h.le z) zero_le, ⟨Q.1.mul (h.isFn.mono bot_le), fun z m => ?_⟩, fun y z => ?_⟩
    · simp only [Pi.mul_apply, nnnorm_mul]; grw [Q.2 z m]
      exact le_of_eq (by simp only [Pi.mul_apply, Pi.pow_apply, pow_succ]; field_simp [(p z).ne'])
    convert mul_le_mul' (d y z) (h.decay y z) using 1 <;> simp only [Pi.mul_apply, mul_pow] <;> ring

theorem Ample.runge (h : Ample ω) : ∃ c > (0 : ℝ), ∀ (R : ℕ), ∀ ε > (0 : ℝ≥0), ∃ (R' : ℕ) (K : ℝ≥0), R ≤ R' ∧
    ∀ (𝕜) (Y) (𝓡 : Finset (P → ℝ≥0)), region P R' ⊆ Y → (∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) →
      ∀ᶠ n : ℕ in atTop, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ f ∈ Sec 𝕜 (region P R') (σ * ω ^ n),
        ∃ g ∈ Sec 𝕜 Y fun z => σ z * (ω z * (1 ⊓ K / height z) ^ c) ^ n, f - g ∈ Sec 𝕜 (region P R) (ε ^ n • (σ * ω ^ n)) := by
  obtain ⟨pos, C, h⟩ := h
  refine ⟨((2 * C + 1 : ℕ) : ℝ)⁻¹, by positivity, fun R ε p => ?_⟩
  let K := (ℓ * ℓ ^ R / ε) ^ (2 * C)
  obtain ⟨R', le, big⟩ := ((eventually_ge_atTop R).and
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_ell).eventually_ge_atTop (K ⊔ ℓ ^ R / ε ^ (2 * (2 * C + 1))))).exists
  obtain ⟨s, peak, e⟩ := h R'
  refine ⟨R', K, le, fun 𝕜 Y 𝓡 l h => ?_⟩
  obtain ⟨N, I⟩ := monomials l h fun θ m => (peak θ m).isFn.mono bot_le
  filter_upwards [eventually_ge_atTop (2 * (2 * C + 3) * N)] with n large σ m f F
  suffices h : f ∈ (Sec 𝕜 Y fun z => σ z * (ω z * (1 ⊓ K / height z) ^ ((2 * C + 1 : ℕ) : ℝ)⁻¹) ^ n) ⊔ Sec 𝕜 (region P R) (ε ^ n • (σ * ω ^ n)) by
    obtain ⟨g, a, h, b, rfl⟩ := Submodule.mem_sup.1 h; exact ⟨g, a, by simpa⟩
  refine sup_le le_rfl (le_sup_of_le_right (Sec_mono (region_mono le) fun z m => by simp [e (region_mono le m)]))
    (I σ m n _ ?_ _ (pow_pos p n) (Sec_mono .rfl (fun z m => by simp [e m]) F))
  intro m i small sum q Q j g G
  obtain ⟨r, one, Q, decay⟩ := peaks (𝕜 := 𝕜) (Y := Y) pos peak Q
  let x z := r z * (height z / ℓ ^ R') ^ j * (1 ⊔ height z / ℓ ^ R') ^ N
  have G : q * g ∈ Sec 𝕜 Y (x * (σ * ω ^ n)) := Sec_mono .rfl (fun z _ => by
    simp only [Pi.mul_apply, Pi.pow_apply, x, sum]; grw [show maxNorm s z ≤ ω z from Finset.sup_le fun θ m => (peak θ m).le z]
    exact le_of_eq (by ring)) (mul_mem_Sec Q G)
  have near {z} (b : height z ≤ ℓ ^ R') : x z ≤ r z ∧ x z ≤ (height z / ℓ ^ R') ^ j := by
    have b := div_le_one_of_le₀ b zero_le
    simp only [x, sup_eq_left.2 b, one_pow, mul_one]
    exact ⟨mul_le_of_le_one_right' (pow_le_one' b _), mul_le_of_le_one_left' (one z)⟩
  by_cases! h : ∀ y ∈ region P R, x y ≤ ε ^ n
  · exact Submodule.mem_sup_right (Sec_mono ((region_mono le).trans l) (fun z m => mul_le_mul_left (h z m) _) G)
  obtain ⟨y, o, h⟩ := h
  have o' := mem_region_iff_height.1 (region_mono le o)
  rw [mem_region_iff_height] at o
  have few : 2 * (2 * C + 1) * j < n := lt_of_not_ge fun k => h.not_ge <| (near o').2.trans <| by
    have b : height y / ℓ ^ R' ≤ ε ^ (2 * (2 * C + 1)) := by
      grw [o]; exact (div_le_comm₀ (pow_pos ell_pos _) (pow_pos p _)).2 (le_sup_right.trans big)
    refine le_of_pow_le_pow_left₀ (n := 2 * (2 * C + 1)) (by positivity) zero_le ?_
    grw [← pow_mul', pow_right_comm, ← b]; exact pow_le_pow_right_of_le_one' (div_le_one_of_le₀ o' zero_le) k
  refine Submodule.mem_sup_left (Sec_mono .rfl (fun z _ => ?_) G)
  rw [mul_pow, ← mul_assoc (σ z), mul_comm x]; refine mul_le_mul_right (le_of_pow_le_pow_left₀ (2 * C).succ_ne_zero zero_le ?_) _
  rw [pow_right_comm _ n, NNReal.rpow_inv_natCast_pow _ (2 * C).succ_ne_zero]
  obtain k | k := le_total 1 (K / height z)
  · rw [inf_eq_left.2 k, one_pow]
    exact pow_le_one' ((near (((one_le_div (height_pos z)).1 k).trans (le_sup_left.trans big))).1.trans (one z)) _
  have b : height z / ℓ ^ R' ≤ height z := div_le_self zero_le (one_le_pow₀ one_lt_ell.le)
  have d : r z ^ C * height z ^ m ≤ ((ℓ * ℓ ^ R / ε) ^ n) ^ C := by
    grw [div_pow, div_pow, le_div_iff₀' (by positivity), ← mul_assoc, ← mul_pow, h.le, (near o').1, decay, o]
    gcongr; exacts [one_le_mul one_lt_ell.le (one_le_pow₀ one_lt_ell.le), by omega]
  rw [inf_eq_right.2 k, div_pow, le_div_iff₀ (pow_pos (height_pos z) _)]
  calc _ ≤ (r z * height z ^ j * height z ^ N) ^ (2 * C + 1) * height z ^ n := by dsimp only [x]; gcongr; simpa
    _ = r z * (r z ^ (2 * C) * height z ^ ((2 * C + 1) * (j + N) + n)) := by ring
    _ ≤ 1 * (r z ^ (2 * C) * height z ^ (2 * m)) := by gcongr; exacts [one z, one_le_height z, by linarith]
    _ = (r z ^ C * height z ^ m) ^ 2 := by ring
    _ ≤ _ := by grw [d]; exact le_of_eq (by simp only [K, ← pow_mul]; congr 1; ring)

end SteinbergRankThree.Half
