import Gln.Reciprocity.FontaineMazur.Traces.Readings.ReadingsAndNoises
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Sample

noncomputable section

open Finset Function Real CatZeroCone EuclideanCone
open scoped RealInnerProductSpace Pointwise

namespace FontaineMazurTheory.Traces.Rep

variable (R : Rep) (P : Points) {n : ℕ} {σ σ' : Type} (S S' : Digits R.ℓ n) {𝒞 : σ → R.Copy}
  {𝒞' : σ' → R.Copy}

def reading (𝒞 : σ → R.Copy) (g : R.Γ) : R.Sample n → σ → ZMod (R.ℓ ^ n) :=
  S.reading fun i => R.read n (𝒞 i) g

theorem sampleReading_apply (𝒞 : σ → R.Copy) (g : R.Γ) (v : R.Sample n) (i : σ) :
    R.reading S 𝒞 g v i = S.top (R.read n (𝒞 i) g v) := rfl

theorem isDual_sampleReading (h : Injective 𝒞) (g : R.Γ) : IsDual (fun i => R.read n (𝒞 i) g)
    fun i => (R.r : ZMod (R.ℓ ^ n))⁻¹ • R.vec n (𝒞 i) g⁻¹ :=
  ⟨by simp, fun ne => by simp [h.ne ne]⟩

theorem isDual_kept (h : Injective 𝒞) (g : R.Γ) :
    IsDual (fun i => (R.r : ZMod (R.ℓ ^ n))⁻¹ • R.read n (𝒞 i) g⁻¹) fun i => R.vec n (𝒞 i) g :=
  ⟨by simp, fun ne => by simp [h.ne ne]⟩

theorem relabel_right_info_reading (b : R.Γ) (𝒞 : σ → R.Copy) (g : R.Γ) :
    P.relabel (R.right n b) (P.info (R.reading S 𝒞 g)) =
      P.info (R.reading S (fun i => 𝒞 i * (R.copy b)⁻¹) (b * g)) :=
  P.relabel_info_eq _ fun x y => by simp [funext_iff, sampleReading_apply, right_apply]

theorem info_top_read (c : R.Copy) (g : R.Γ) :
    (P.info fun v => S.top (R.read n c g v)) = P.info (R.reading S (fun _ : Unit => c) g) :=
  P.info_congr fun x y => by simp [funext_iff, sampleReading_apply]

variable [Fintype σ] [Fintype σ']

def kept (𝒞 : σ → R.Copy) (g : R.Γ) : R.Sample n → R.Sample n :=
  S.kept (fun i => (R.r : ZMod (R.ℓ ^ n))⁻¹ • R.read n (𝒞 i) g⁻¹) fun i => R.vec n (𝒞 i) g

theorem isUniform_sampleReading (h : Injective 𝒞) (g : R.Γ) : IsUniform (R.reading S 𝒞 g) :=
  S.isUniform_coordinateReading (R.isDual_sampleReading h g)

theorem logRange_sampleReading (h : Injective 𝒞) (g : R.Γ) :
    logRange (R.reading S 𝒞 g) = Fintype.card σ * S.logCardTops :=
  S.logRange_coordinateReading (R.isDual_sampleReading h g)

theorem norm_info_reading_sq (h : Injective 𝒞) (g : R.Γ) :
    ‖P.info (R.reading S 𝒞 g)‖ ^ 2 = Fintype.card σ * S.logCardTops := by
  rw [P.norm_info_sq (R.isUniform_sampleReading S h g), R.logRange_sampleReading S h]

theorem mass_info_reading (h : Injective 𝒞) (g : R.Γ) :
    P.mass (P.info (R.reading S 𝒞 g)) = Fintype.card σ * S.logCardTops := by
  rw [P.mass_info_eq_norm_sq, R.norm_info_reading_sq P S h]

theorem isUniform_top_read (c : R.Copy) (g : R.Γ) : IsUniform fun v => S.top (R.read n c g v) :=
  (R.isUniform_sampleReading S (injective_of_subsingleton fun _ : Unit => c) g).congr fun x y => by
    simp [funext_iff, sampleReading_apply]

theorem logRange_top_read (c : R.Copy) (g : R.Γ) :
    (logRange fun v => S.top (R.read n c g v)) = S.logCardTops := by
  rw [logRange_congr (W := R.reading S (fun _ : Unit => c) g) (by simp [funext_iff, sampleReading_apply]),
    R.logRange_sampleReading S (injective_of_subsingleton _)]
  simp

theorem isUniform_kept (h : Injective 𝒞) (g : R.Γ) : IsUniform (R.kept S 𝒞 g) :=
  S.isUniform_kept (R.isDual_kept h g)

theorem norm_noise_sq (h : Injective 𝒞) (g : R.Γ) :
    ‖P.noise (R.kept S 𝒞 g)‖ ^ 2 = Fintype.card σ * (S.k * log R.ℓ) := by
  rw [P.norm_noise_sq (R.isUniform_kept S h g), kept, S.logRange_kept (R.isDual_kept h g),
    sub_sub_cancel]

theorem mass_noise (h : Injective 𝒞) (g : R.Γ) :
    P.mass (P.noise (R.kept S 𝒞 g)) = -(Fintype.card σ * (S.k * log R.ℓ)) := by
  rw [P.mass_noise (R.isUniform_kept S h g), kept, S.logRange_kept (R.isDual_kept h g),
    sub_sub_cancel_left]

theorem relabel_translate_kept (a b : R.Γ) (𝒞 : σ → R.Copy) (g : R.Γ) :
    P.relabel (R.translate n a b).toEquiv (P.info (R.kept S 𝒞 g)) =
      P.info (R.kept S (fun i => R.copy a * 𝒞 i * (R.copy b)⁻¹) (a * g * b⁻¹)) := by
  have (v : R.Sample n) : R.kept S (fun i => R.copy a * 𝒞 i * (R.copy b)⁻¹) (a * g * b⁻¹)
      (R.translate n a b v) = R.translate n a b (R.kept S 𝒞 g v) := by
    simp [kept, Digits.kept, mul_assoc]
  exact P.relabel_info_eq _ fun x y => by simp [this]

theorem relabel_left_kept (a : R.Γ) (𝒞 : σ → R.Copy) (g : R.Γ) :
    P.relabel (R.left n a) (P.info (R.kept S 𝒞 g)) =
      P.info (R.kept S (fun i => R.copy a * 𝒞 i) (a * g)) :=
  (R.relabel_translate_kept P S a 1 𝒞 g).trans (by simp)

theorem relabel_left_noise (a : R.Γ) (𝒞 : σ → R.Copy) (g : R.Γ) :
    P.relabel (R.left n a) (P.noise (R.kept S 𝒞 g)) =
      P.noise (R.kept S (fun i => R.copy a * 𝒞 i) (a * g)) := by
  simp only [Points.noise, P.relabel_coneAdd, P.relabel_neg, relabel_left_kept]

theorem relabel_right_noise (b : R.Γ) (𝒞 : σ → R.Copy) (g : R.Γ) :
    P.relabel (R.right n b) (P.noise (R.kept S 𝒞 g)) =
      P.noise (R.kept S (fun i => 𝒞 i * (R.copy b)⁻¹) (g * b⁻¹)) := by
  simp only [Points.noise, P.relabel_coneAdd, P.relabel_neg]
  exact congrArg (· ∔ _) ((R.relabel_translate_kept P S 1 b 𝒞 g).trans (by simp))

variable {S S'} in
theorem neg_carry_le_inner (le : S'.k ≤ S.k) (h : Injective 𝒞) (h' : Injective 𝒞') (g g' : R.Γ) :
    -(2 * (Fintype.card σ * S.carry (R.trMod n (g' * g) • S'.diff))) ≤
      ⟪P.info (R.reading S 𝒞 g), P.noise (R.kept S' 𝒞' g')⟫ := by
  classical
  refine S.neg_carry_le_inner S' P (R.isDual_sampleReading h g) (R.isDual_kept h' g') le fun x i => ?_
  simp only [Digits.kept, map_sub, sub_sub_cancel, map_sum, map_smul, read_vec, smul_ite,
    _root_.smul_zero]
  by_cases! mem : ∃ j, 𝒞 i = 𝒞' j
  · obtain ⟨j, e⟩ := mem
    simp only [e, h'.eq_iff, sum_ite_eq, mem_univ, if_true]
    exact ⟨_, S'.mem_diff_of_mem (S'.low_mem _), mul_comm ..⟩
  · exact ⟨0, S'.zero_mem_diff, by simp [mem]⟩

end FontaineMazurTheory.Traces.Rep
