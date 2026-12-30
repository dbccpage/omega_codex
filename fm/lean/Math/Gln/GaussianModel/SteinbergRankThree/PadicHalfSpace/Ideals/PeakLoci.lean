import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CanonicalWeight

noncomputable section
namespace SteinbergRankThree.Half.Ideals
open scoped NNReal MatrixGroups Topology
open Function Set Filter

variable [Datum] {y z : Hs} {γ δ : GL (Fin 3) ℚ_[ℓ]}

def crest (γ : GL (Fin 3) ℚ_[ℓ]) : Set Hs := {z | ‖peak (γ • z)‖₊ = canon (γ • z) ^ 2}

theorem mem_crest : z ∈ crest γ ↔ ‖slash 2 γ peak z‖₊ = canon z ^ 2 := by
  rw [nnnorm_slash, mul_eq_right₀ (pow_pos (canon_pos _) 2).ne', div_eq_one_iff_eq (pow_pos (canon_pos _) 2).ne']; rfl

theorem mem_crest_mul : z ∈ crest (γ * δ) ↔ δ • z ∈ crest γ := by simp only [crest, mem_ofPred, mul_smul]

theorem exists_crest (z) : ∃ γ, z ∈ crest γ := have ⟨γ, h⟩ := exists_smul_mem_chamber z; ⟨γ.toGL, nnnorm_peak h⟩

theorem height_crest (h : z ∈ crest γ) : height (γ • z) ≤ ℓ := by
  obtain ⟨c, p, k⟩ := peak_decay
  by_contra! l
  exact ((Eq.ge h).trans (k _)).not_gt (mul_lt_of_lt_one_right (pow_pos (canon_pos _) 2)
    (NNReal.rpow_lt_one (inf_le_right.trans_lt ((div_lt_one (height_pos _)).2 l)) p))

theorem spread_crest (h : y ∈ crest γ) (k : z ∈ crest γ) : spread y z ≤ ℓ ^ 4 := by
  grw [← spread_smul γ, spread_le_height, height_crest h, height_crest k]; exact le_of_eq (by ring)

theorem finite_crests (R) : (range fun γ => crest γ ∩ region Hs R).Finite := by
  have l := ell_pos
  refine (((finite_peaks R (ε := (((ℓ : ℝ≥0) ^ R) ^ 3)⁻¹ ^ 2) (by positivity)).image
    fun f => {z | ∃ m, f ⟨z, m⟩ = canon z ^ 2}).insert ∅).subset (range_subset_iff.2 fun γ => (eq_empty_or_nonempty _).imp id fun ⟨z, a, b⟩ => ?_)
  refine ⟨_, ⟨γ, ⟨z, b, ?_⟩, rfl⟩, by ext; simp [mem_crest, and_comm]⟩
  rw [mem_crest.1 a]; gcongr
  exact inv_le_of_inv_le₀ (canon_pos z) (by grw [inv_canon_le, mem_region_iff_height.1 b])

theorem exists_crests (R) : ∃ T : Finset (GL (Fin 3) ℚ_[ℓ]), ∀ z ∈ region Hs R, ∃ γ ∈ T, z ∈ crest γ := by
  obtain ⟨T, -, f, e⟩ := (finite_crests R).exists_subset_finite_image_eq image_univ.ge
  refine ⟨f.toFinset, fun z m => ?_⟩
  obtain ⟨γ, h⟩ := exists_crest z
  obtain ⟨δ, a, b⟩ := e.ge (mem_range_self γ)
  exact ⟨δ, f.mem_toFinset.2 a, (b.ge ⟨h, m⟩).1⟩

theorem finite_apart {ι : Type*} {x : ι → Hs} (h : ∀ i j, spread (x i) (x j) ≤ ℓ ^ 4 → i = j) (R) : {i | x i ∈ region Hs R}.Finite := by
  obtain ⟨T, k⟩ := exists_crests R
  exact (T.finite_toSet.biUnion (t := fun γ => {i | x i ∈ crest γ}) fun γ _ => Subsingleton.finite fun i a j b => h i j (spread_crest a b)).subset
    fun i m => by simpa using k _ m

theorem exists_peak {ε : ℝ≥0} (p : 0 < ε) : ∃ K, ∀ 𝕜 y, ∃ θ ∈ Sec 𝕜 univ (canon ^ 2), ‖θ y‖₊ = canon y ^ 2 ∧
    ∀ z, ε * canon z ^ 2 < ‖θ z‖₊ → spread y z ≤ K := by
  obtain ⟨c, c0, k⟩ := peak_decay
  refine ⟨(ℓ * (ℓ / ε ^ c⁻¹)) ^ 2, fun 𝕜 y => ?_⟩
  obtain ⟨γ, h⟩ := exists_crest y
  have b (z) : ‖slash 2 γ peak z‖₊ ≤ (1 ⊓ ℓ / height (γ • z)) ^ c * canon z ^ 2 := by
    grw [nnnorm_slash, k, mul_div_cancel_left₀ _ (pow_pos (canon_pos _) 2).ne']
  refine ⟨slash 2 γ peak, ⟨by is_fn, fun z _ => (b z).trans (mul_le_of_le_one_left' (NNReal.rpow_le_one inf_le_left c0.le))⟩,
    mem_crest.1 h, fun z l => ?_⟩
  grw [← spread_smul γ, spread_le_height, height_crest h]; gcongr
  rw [le_div_iff₀' (by positivity), ← le_div_iff₀ (height_pos _), NNReal.rpow_inv_le_iff c0]
  grw [(lt_of_mul_lt_mul_right' (l.trans_le (b z))).le, inf_le_right]

theorem exists_unit (γ : GL (Fin 3) ℚ_[ℓ]) : ∃ j : Hs → Cl, (∀ 𝕜, IsFn 𝕜 j ∧ IsInv 𝕜 j) ∧ (∀ z, j z ≠ 0) ∧ ∀ z, canon z = ‖j z‖₊ * canon (γ • z) := by
  have d := γ.det_ne_zero
  refine ⟨fun z => algebraMap _ Cl γ.1.det / z.factor γ ^ 3, fun 𝕜 => ⟨by is_fn, by is_fn⟩, by simp [d], fun z => ?_⟩
  have := nnnorm_ne_zero_iff.2 d
  have := nnnorm_ne_zero_iff.2 (z.factor_ne_zero γ)
  simp only [canon_smul, nnnorm_div, nnnorm_pow, nnnorm_algebraMap']; field_simp

end SteinbergRankThree.Half.Ideals
