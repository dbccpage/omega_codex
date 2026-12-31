import Gln.GaussianModel.RankTwo.Descent.Sides.FlatAuxiliarySystems
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices
import Gln.GaussianModel.RankTwo.Foundations.Cuts.NewtonInequality
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Separation

noncomputable section
namespace RankTwoForms.Descent.Volumes
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Samp Points

section
variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {w : Weight P} {X Z V V' : Samp K P} {t t' v v' x r ε Λ Λ₁ Λ₂ Λ₃ : ℝ}

theorem newton (h : X.HasDoubleCut w V V' t t' x ε) (k : V.RankLE w v) (k' : V'.RankLE w v') (z : Z.RankLE w r)
    (pos : 0 ≤ t ∧ 0 ≤ t' ∧ 0 ≤ v ∧ 0 ≤ v' ∧ 0 ≤ r ∧ 0 ≤ Λ ∧ 0 ≤ Λ₁ ∧ 0 ≤ Λ₂ ∧ 0 ≤ Λ₃) :
    letI L := Λ + t' * v' * Λ₂ + t * v * (Λ₁ + t' * v' * Λ₃)
    x * (Z.hull w Λ + t * (Z * V).hull w Λ₁ + t' * (Z * V').hull w Λ₂ + t * t' * (Z * V * V').hull w Λ₃) ≤ (X * Z).hull w L + 3 * (ε * w.mass) * x * r * L := by
  obtain ⟨t0, t0', v0, v0', r0, l, l₁, l₂, l₃⟩ := pos
  have ⟨x0, e0, _, _⟩ := h.left.generates
  obtain ⟨-, Y, s, c, h⟩ := h
  have s0 := c.pos
  have m0 := w.mass_nonneg
  have a := (c.mul_right z).newton k (Λ + t' * v' * Λ₂) (Λ₁ + t' * v' * Λ₃)
  rw [mul_assoc Y] at a
  have spare : 0 ≤ s * ε * w.mass * x * r * (2 * Λ + t' * v' * Λ₂ + t * v * Λ₁) := by positivity
  refine le_of_mul_le_mul_left ?_ s0
  linear_combination a + h.newton k' z Λ Λ₂ + t * h.newton k' (z.mul k) Λ₁ Λ₃ + s * t * (Λ₁ + t' * v' * Λ₃) * ε * x * r * k.mean_le + spare

def MultGE (X : Samp K P) (w : Weight P) (x μ ε : ℝ) : Prop := x * μ * (w.mass - ε) ≤ X.hull w μ

end

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)
  {F Z : Samp K.Res Q.P} {T : Samp K Q.P} {U U' : Set Lattices.Lat} {p : ℝ × ℝ} {q : Sys Ω × ℝ} {a b b' x r κ α β α' β' ε δ Λ : ℝ}

def blockRank (p : ℝ × ℝ) (a : ℝ) : ℝ := (2 ^ ⌊a / p.1⌋₊)⁻¹

theorem blockRank_pos (p a) : 0 < blockRank p a := by unfold blockRank; positivity

@[simp] theorem blockRank_zero : blockRank p 0 = 1 := by simp [blockRank]

theorem hasRank_block (w p a b) : (Q.blockFibre p a b).HasRank w (blockRank p a * blockRank p b) :=
  .of_forall fun _ => by simp [blocksOf, blocks, blockRank]

theorem block_mul (p a b) : Q.blockFibre p a 0 * Q.blockFibre p 0 b = Q.blockFibre p a b := by simp [Quadrics.blockFibre, blocksOf, blocks]

theorem rankLE_left (w p a) : (Q.blockFibre p a 0).RankLE w (blockRank p a) := by simpa using (hasRank_block Q w p a 0).le

theorem rankLE_right (w p a) : (Q.blockFibre p 0 a).RankLE w (blockRank p a) := by simpa using (hasRank_block Q w p 0 a).le

structure Sides (F : Samp K.Res Q.P) (r κ : ℝ) (U : Set Lattices.Lat) (a : ℝ) (p : ℝ × ℝ) (α β ε : ℝ) : Prop where
  area : MultGE F (Q.above U) r (α * β * κ) ε
  fst : ∀ b ∈ Set.Icc 1 a, MultGE (F * Q.blockFibre p 0 b) (Q.above U) (r * blockRank p b) (α * b * κ) ε
  snd : ∀ b ∈ Set.Icc 1 a, MultGE (F * Q.blockFibre p b 0) (Q.above U) (r * blockRank p b) (β * b * κ) ε
  both : MultGE (F * Q.blockFibre p a 0 * Q.blockFibre p 0 a) (Q.above U) (r * (blockRank p a * blockRank p a)) (a * a * κ) ε

variable {Q}

theorem flat_mult (h : Q.IsFlat q T p a ε) (κ0 : 0 < q.2) (U) (m : b ∈ Set.Icc 1 a) (m' : b' ∈ Set.Icc 1 a) :
    MultGE (T.map red * Q.blockFibre p b 0 * Q.blockFibre p 0 b') (Q.above U) (q.1.rank * (blockRank p b * blockRank p b')) (b * b' * q.2) ε := by
  have k := h.full b ⟨by linarith [m.1], m.2⟩ b' ⟨by linarith [m'.1], m'.2⟩
  have r := ((((h.lattice.hasRank Q.generic).map red).restrict (Q.plane ⁻¹' U)).mul (hasRank_block Q _ p b b')).mean_eq
  have e : (S.prod (blocksOf p b b')).rank = blockRank p b * blockRank p b' := by
    rw [← rank_sysOver S f, ← (Q.isLattice_plain Q.w _).mean_rank Q.generic]; simpa using (hasRank_block Q Q.w p b b').mean_eq
  rw [Quadrics.Full, e, mul_comm q.2] at k
  have z := (deficit_nonneg ..).trans k
  rw [MultGE, mul_assoc (T.map red), block_mul]
  have o := one_le_mul_of_one_le_of_one_le m.1 m'.1
  have k := (deficit_le_of_le _ (Q.w.restrict_le_restrict (Set.preimage_mono (f := Q.plane) U.subset_univ)) (by positivity)).trans k
  rw [deficit, r, rank_sysOver] at k
  linarith [mul_le_mul_of_nonneg_left o z]

theorem rect_iff : Q.HasRect F x U a p α β ε ↔ ∃ e, e * (Q.above U).mass ≤ ε ∧
    F.HasDoubleCut (Q.above U) (Q.blockFibre p a 0) (Q.blockFibre p 0 a) (α / a / blockRank p a) (β / a / blockRank p a) x e := by
  simp [Quadrics.HasRect, blockRank]

theorem sides (h : Q.HasRect F x U a p α β δ) (flat : Q.IsFlat q T p a ε) (κ0 : 0 < q.2) (a1 : 1 ≤ a) (α0 : 0 ≤ α) (β0 : 0 ≤ β) :
    Sides Q (F * T.map red) (x * q.1.rank) q.2 U a p α β (ε + 3 * δ) := by
  obtain ⟨e, small, h⟩ := rect_iff.1 h
  have z := (((flat.lattice.hasRank Q.generic).map red).restrict (Q.plane ⁻¹' U)).le
  rw [rank_sysOver] at z
  have g := h.left.generates
  have ⟨x0, e0, _, _⟩ := g
  have m0 := mul_nonneg e0 (Q.above U).mass_nonneg
  have v0 := blockRank_pos p a
  have r0 := q.1.rank_nonneg
  have ⟨kl, kr⟩ := And.intro (rankLE_left Q (Q.above U) p) (rankLE_right Q (Q.above U) p)
  have ma : a ∈ Set.Icc 1 a := ⟨a1, le_rfl⟩
  have fl {b b'} (m m') := flat_mult (b := b) (b' := b') flat κ0 U m m'
  unfold MultGE at fl
  obtain ⟨t, t0, rfl⟩ : ∃ t ≥ 0, t * blockRank p a * a = α := ⟨α / a / blockRank p a, by positivity, by field_simp⟩
  obtain ⟨t', t0', rfl⟩ : ∃ t ≥ 0, t * blockRank p a * a = β := ⟨β / a / blockRank p a, by positivity, by field_simp⟩
  simp only [mul_div_cancel_right₀ _ v0.ne', mul_div_cancel_right₀ _ (by positivity : a ≠ 0)] at h
  refine ⟨?_, fun b m => ?_, fun b m => ?_, ?_⟩ <;> unfold MultGE
  · have k := h.newton (kl a) (kr a) z (a * a * q.2)
    rw [show t * blockRank p a * (t' * blockRank p a * (a * a * q.2)) = t * blockRank p a * a * (t' * blockRank p a * a) * q.2 by ring] at k
    linear_combination k + x * t * t' * fl ma ma + 3 * x * q.1.rank * t * t' * (blockRank p a * a) ^ 2 * q.2 * small
  · have ⟨_, _⟩ := And.intro m.1 (blockRank_pos p b)
    have k := h.left.newton (kl a) (z.mul (kr b)) 0 (a * b * q.2)
    rw [hull_zero, zero_add, zero_add, mul_right_comm (T.map red)] at k
    simp only [← mul_assoc] at k fl
    linear_combination k + x * t * fl ma m + x * q.1.rank * t * blockRank p a * blockRank p b * a * b * q.2 * (3 * small + m0)
  · have ⟨_, _⟩ := And.intro m.1 (blockRank_pos p b)
    have k := h.right.newton (kr a) (z.mul (kl b)) 0 (a * b * q.2)
    have fl := mul_comm b a ▸ fl m ma
    simp only [hull_zero, zero_add, ← mul_assoc] at k
    linear_combination k + x * t' * fl + x * q.1.rank * t' * blockRank p a * blockRank p b * a * b * q.2 * (3 * small + m0)
  · have k := g.mul_hull_le (Λ := a * a * q.2) ((z.mul (kl a)).mul (kr a))
    simp only [← mul_assoc] at k
    linear_combination k + x * fl ma ma + x * q.1.rank * (blockRank p a * a) ^ 2 * q.2 * (3 * small + 2 * m0)

theorem Sides.newton {Z'} (s : Sides Q Z' r κ U a p α β δ) (i : Z'.IsSub Z) (z : Z.RankLE (Q.above U) r) (h : Q.HasRect F x U a p α' β' ε)
    (le : α' * β + α * β' + α' * β' ≤ Λ) (pos : 0 ≤ r ∧ 0 ≤ κ ∧ 1 ≤ a ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ α' ∧ 0 ≤ β') :
    x * (Z.hull (Q.above U) (Λ * κ) + r * κ * ((α' * β + α * β' + α' * β') * ((Q.above U).mass - δ) - 6 * ε * Λ)) ≤ (F * Z).hull (Q.above U) (2 * Λ * κ) := by
  obtain ⟨r0, κ0, a1, α0, β0, α0', β0'⟩ := pos
  obtain ⟨e, small, h⟩ := rect_iff.1 h
  have ⟨x0, e0, _, _⟩ := h.left.generates
  have m0 := (Q.above U).mass_nonneg
  have v0 := blockRank_pos p a
  have l : 0 ≤ Λ := le_trans (by positivity) le
  obtain ⟨t, t0, rfl⟩ : ∃ t ≥ 0, t * blockRank p a * a = α' := ⟨α' / a / blockRank p a, by positivity, by field_simp⟩
  obtain ⟨t', t0', rfl⟩ : ∃ t ≥ 0, t * blockRank p a * a = β' := ⟨β' / a / blockRank p a, by positivity, by field_simp⟩
  simp only [mul_div_cancel_right₀ _ v0.ne', mul_div_cancel_right₀ _ (by positivity : a ≠ 0)] at h
  have k := Volumes.newton (Λ := Λ * κ) (Λ₁ := β * a * κ) (Λ₂ := α * a * κ) (Λ₃ := a * a * κ) h (rankLE_left ..) (rankLE_right ..) z (by and_intros <;> positivity)
  have price : Λ * κ + t' * blockRank p a * (α * a * κ) + t * blockRank p a * (β * a * κ + t' * blockRank p a * (a * a * κ)) ≤ 2 * Λ * κ := by
    linear_combination κ * le
  have h₁ := le_trans (s.snd a ⟨a1, le_rfl⟩) ((i.mul_right _).hull_le _)
  have h₂ := le_trans (s.fst a ⟨a1, le_rfl⟩) ((i.mul_right _).hull_le _)
  have h₃ := le_trans s.both (((i.mul_right _).mul_right _).hull_le _)
  linear_combination k + (F * Z).hull_mono (Q.above U) price + 3 * e * (Q.above U).mass * x * r * price + x * (t * h₁ + t' * h₂ + t * t' * h₃) +
    6 * x * r * Λ * κ * small

end RankTwoForms.Descent.Volumes
