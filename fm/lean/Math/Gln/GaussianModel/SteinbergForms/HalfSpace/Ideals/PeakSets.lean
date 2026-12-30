import Gln.GaussianModel.SteinbergForms.HalfSpace.CanonicalWeight

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs
open scoped NNReal MatrixGroups Topology
open Function Set Filter

variable [SteinbergRankThree.Datum] {m : ℕ} {y z : Hs m} {γ δ : GL (Fin (m + 1)) ℚ_[ℓ]}

def crest (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : Set (Hs m) := {z | ‖peak (γ • z)‖₊ = canon (γ • z) ^ peakDeg m}

theorem mem_crest : z ∈ crest γ ↔ ‖slash (peakDeg m) γ peak z‖₊ = canon z ^ peakDeg m := by
  rw [nnnorm_slash, mul_eq_right₀ (pow_pos (canon_pos _) _).ne', div_eq_one_iff_eq (pow_pos (canon_pos _) _).ne']; rfl

theorem mem_crest_mul : z ∈ crest (γ * δ) ↔ δ • z ∈ crest γ := by simp only [crest, mem_ofPred, mul_smul]

theorem exists_crest (z : Hs m) : ∃ γ, z ∈ crest γ := have ⟨γ, h⟩ := exists_smul_mem_chamber z; ⟨γ.toGL, nnnorm_peak h⟩

theorem height_crest (h : z ∈ crest γ) : height (γ • z) ≤ ℓ := by
  obtain ⟨c, p, k⟩ := peak_decay (m := m)
  by_contra! l
  exact ((Eq.ge h).trans (k _)).not_gt (mul_lt_of_lt_one_right (pow_pos (canon_pos _) _)
    (NNReal.rpow_lt_one (inf_le_right.trans_lt ((div_lt_one (height_pos _)).2 l)) p))

theorem spread_crest (h : y ∈ crest γ) (k : z ∈ crest γ) : spread y z ≤ ℓ ^ 4 := by
  grw [← spread_smul γ, spread_le_height, height_crest h, height_crest k]; exact le_of_eq (by ring)

theorem finite_crests (R) : (range fun γ => crest γ ∩ region (Hs m) R).Finite := by
  have l := ell_pos
  refine (((finite_peaks (m := m) R (ε := (((ℓ : ℝ≥0) ^ R) ^ (m + 1))⁻¹ ^ peakDeg m) (by positivity)).image
    fun f => {z | ∃ M, f ⟨z, M⟩ = canon z ^ peakDeg m}).insert ∅).subset (range_subset_iff.2 fun γ => (eq_empty_or_nonempty _).imp id fun ⟨z, a, b⟩ => ?_)
  refine ⟨_, ⟨γ, ⟨z, b, ?_⟩, rfl⟩, by ext; simp [mem_crest, and_comm]⟩
  rw [mem_crest.1 a]; gcongr
  exact inv_le_of_inv_le₀ (canon_pos z) (by grw [inv_canon_le, mem_region_iff_height.1 b])

theorem exists_crests (R) : ∃ T : Finset (GL (Fin (m + 1)) ℚ_[ℓ]), ∀ z ∈ region (Hs m) R, ∃ γ ∈ T, z ∈ crest γ := by
  obtain ⟨T, -, f, e⟩ := (finite_crests (m := m) R).exists_subset_finite_image_eq image_univ.ge
  refine ⟨f.toFinset, fun z M => ?_⟩
  obtain ⟨γ, h⟩ := exists_crest z
  obtain ⟨δ, a, b⟩ := e.ge (mem_range_self γ)
  exact ⟨δ, f.mem_toFinset.2 a, (b.ge ⟨h, M⟩).1⟩

theorem finite_apart {ι : Type*} {x : ι → Hs m} (h : ∀ i j, spread (x i) (x j) ≤ ℓ ^ 4 → i = j) (R) : {i | x i ∈ region (Hs m) R}.Finite := by
  obtain ⟨T, k⟩ := exists_crests (m := m) R
  exact (T.finite_toSet.biUnion (t := fun γ => {i | x i ∈ crest γ}) fun γ _ => Subsingleton.finite fun i a j b => h i j (spread_crest a b)).subset
    fun i M => by simpa using k _ M

theorem exists_peak {ε : ℝ≥0} (p : 0 < ε) : ∃ K, ∀ 𝕜 (y : Hs m), ∃ θ ∈ Sec 𝕜 univ (canon ^ peakDeg m), ‖θ y‖₊ = canon y ^ peakDeg m ∧
    ∀ z, ε * canon z ^ peakDeg m < ‖θ z‖₊ → spread y z ≤ K := by
  obtain ⟨c, c0, k⟩ := peak_decay (m := m)
  refine ⟨(ℓ * (ℓ / ε ^ c⁻¹)) ^ 2, fun 𝕜 y => ?_⟩
  obtain ⟨γ, h⟩ := exists_crest y
  have b (z) : ‖slash (peakDeg m) γ peak z‖₊ ≤ (1 ⊓ ℓ / height (γ • z)) ^ c * canon z ^ peakDeg m := by
    grw [nnnorm_slash, k, mul_div_cancel_left₀ _ (pow_pos (canon_pos _) _).ne']
  refine ⟨slash (peakDeg m) γ peak, ⟨by is_fn, fun z _ => (b z).trans (mul_le_of_le_one_left' (NNReal.rpow_le_one inf_le_left c0.le))⟩,
    mem_crest.1 h, fun z l => ?_⟩
  grw [← spread_smul γ, spread_le_height, height_crest h]; gcongr
  rw [le_div_iff₀' (by positivity), ← le_div_iff₀ (height_pos _), NNReal.rpow_inv_le_iff c0]
  grw [(lt_of_mul_lt_mul_right' (l.trans_le (b z))).le, inf_le_right]

theorem exists_unit (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : ∃ j : Hs m → Cl, (∀ 𝕜, IsFn 𝕜 j ∧ IsInv 𝕜 j) ∧ (∀ z, j z ≠ 0) ∧ ∀ z, canon z = ‖j z‖₊ * canon (γ • z) := by
  have d := γ.det_ne_zero
  refine ⟨fun z => algebraMap _ Cl γ.1.det / z.factor γ ^ (m + 1), fun 𝕜 => ⟨by is_fn, by is_fn⟩, by simp [d], fun z => ?_⟩
  have := nnnorm_ne_zero_iff.2 d
  have := nnnorm_ne_zero_iff.2 (z.factor_ne_zero γ)
  simp only [canon_smul, nnnorm_div, nnnorm_pow, nnnorm_algebraMap']; field_simp

end SteinbergForms.Lam
