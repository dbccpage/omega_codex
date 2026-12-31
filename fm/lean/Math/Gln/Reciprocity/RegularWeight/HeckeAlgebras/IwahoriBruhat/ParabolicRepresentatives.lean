import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.LeviWeylGroup

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal StandardIwahori)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup pw dg)
open IntegralDuality.UnitaryBlockComponents (blk Nup LowerBlockUnipotentMaximalIdeal eB blk_val)
open IntegralDuality.LeviWeylRepresentatives (pmU PreservesTwoBlocks IsMinimalLeviCosetReps IsLeftTransversalIn DcS)
open IntegralDuality.IwahoriDiagonalSplitting
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace BlockDiagonalRepresentatives
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {m : ℕ}

theorem blk_mem {x y : GL (Fin m) F} (hx : x ∈ ParahoricUnitGroup w (fun _ : Fin m => 0)) (hy : y ∈ ParahoricUnitGroup w (fun _ : Fin m => 0)) :
    blk (x, y) ∈ ParahoricUnitGroup w (fun _ : Fin (2 * m) => 0) := by
  have Hx := BlockUnipotentConjugation.valuation_entry_le_one_and_inv_of_mem hx
  have Hy := BlockUnipotentConjugation.valuation_entry_le_one_and_inv_of_mem hy
  refine TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.2 ⟨fun i j => ?_, fun i j e => absurd e (lt_irrefl _)⟩
  obtain ⟨s, rfl⟩ := (eB m).surjective i
  obtain ⟨t, rfl⟩ := (eB m).surjective j
  rw [blk_val, BlockUnipotentConjugation.blk_inv, reindex_blockEquiv_apply, reindex_blockEquiv_apply]
  rcases s with s | s <;> rcases t with t | t <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      map_zero]
  · exact ⟨Hx.1 s t, Hx.2 s t⟩
  · exact ⟨zero_le, zero_le⟩
  · exact ⟨zero_le, zero_le⟩
  · exact ⟨Hy.1 s t, Hy.2 s t⟩


theorem sum_eq {M : ℕ} {C : Finset (Equiv.Perm (Fin (2 * m)))} {YK : Finset (GL (Fin (2 * m)) F)}
    {Ya Yb : Finset (GL (Fin m) F)} {Yc : Equiv.Perm (Fin (2 * m)) → Finset (GL (Fin (2 * m)) F)} (hC : IsMinimalLeviCosetReps m C)
    (hYK : IsLeftTransversalIn (ParahoricUnitGroup w fun _ : Fin (2 * m) => 0) (IwahoriPowerDiagonalSubgroup w (2 * m) M) YK) (hYa : IsLeftTransversalIn (ParahoricUnitGroup w fun _ : Fin m => 0) (IwahoriPowerDiagonalSubgroup w m M) Ya)
    (hYb : IsLeftTransversalIn (ParahoricUnitGroup w fun _ : Fin m => 0) (IwahoriPowerDiagonalSubgroup w m M) Yb) (hYc : ∀ c ∈ C, DcS (IwahoriPowerDiagonalSubgroup w (2 * m) M) (pmU c) (Yc c))
    {V : Type} [AddCommGroup V] (Φ : GL (Fin (2 * m)) F → V) (hΦ : ∀ u, ∀ k ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M, Φ (u * k) = Φ u) :
    ∑ y ∈ YK, Φ y = ∑ a ∈ Ya, ∑ b ∈ Yb, ∑ c ∈ C, ∑ h ∈ Yc c, Φ (blk (a, b) * h) := by
  have K1K : ∀ {z : GL (Fin (2 * m)) F}, z ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M → z ∈ ParahoricUnitGroup w (fun _ : Fin (2 * m) => 0) :=
    fun hz => NormFunctor.PermutationDoubleCosets.valuationIwahori_le_blockParahoric_zero hz.1
  have memK : ∀ t ∈ (Ya ×ˢ Yb) ×ˢ C.sigma Yc, blk t.1 * t.2.2 ∈ ParahoricUnitGroup w (fun _ : Fin (2 * m) => 0) := by
    rintro ⟨⟨a, b⟩, ⟨c, h⟩⟩ ht
    simp only [Finset.mem_product, Finset.mem_sigma] at ht
    obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := (hYc c ht.2.1).1 h ht.2.2
    refine mul_mem (blk_mem (hYa.2 a ht.1.1) (hYb.2 b ht.1.2)) ?_
    rw [e]; exact mul_mem (mul_mem (K1K hk₁) (permUnit_mem_integral c)) (K1K hk₂)
  let rep : ∀ t ∈ (Ya ×ˢ Yb) ×ˢ C.sigma Yc, GL (Fin (2 * m)) F := fun t ht => (hYK.1 _ (memK t ht)).exists.choose
  have rep_spec : ∀ t ht, rep t ht ∈ YK ∧ (rep t ht)⁻¹ * (blk t.1 * t.2.2) ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M :=
    fun t ht => (hYK.1 _ (memK t ht)).exists.choose_spec
  have rep_uniq : ∀ t ht y, y ∈ YK → y⁻¹ * (blk t.1 * t.2.2) ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M → rep t ht = y :=
    fun t ht y hy hy' => (hYK.1 _ (memK t ht)).unique (rep_spec t ht) ⟨hy, hy'⟩
  have hR : ∑ a ∈ Ya, ∑ b ∈ Yb, ∑ c ∈ C, ∑ h ∈ Yc c, Φ (blk (a, b) * h) =
      ∑ t ∈ (Ya ×ˢ Yb) ×ˢ C.sigma Yc, Φ (blk t.1 * t.2.2) := by
    rw [Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_sigma]
  rw [hR]
  symm
  refine Finset.sum_bij rep (fun t ht => (rep_spec t ht).1) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, h⟩⟩ ht ⟨⟨a', b'⟩, ⟨c', h'⟩⟩ ht' e
    have hz : (blk (a, b) * h)⁻¹ * (blk (a', b') * h') ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M := by
      have := mul_mem (inv_mem (rep_spec _ ht).2) (rep_spec _ ht').2
      rw [e] at this
      simpa [mul_assoc] using this
    simp only [Finset.mem_product, Finset.mem_sigma] at ht ht'
    obtain ⟨k₁, hk₁, k₂, hk₂, eh⟩ := (hYc c ht.2.1).1 h ht.2.2
    obtain ⟨k₁', hk₁', k₂', hk₂', eh'⟩ := (hYc c' ht'.2.1).1 h' ht'.2.2
    have hw : (pmU c)⁻¹ * (k₁⁻¹ * blk (a⁻¹ * a', b⁻¹ * b') * k₁') * pmU c' ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M := by
      have e2 : (pmU c)⁻¹ * (k₁⁻¹ * blk (a⁻¹ * a', b⁻¹ * b') * k₁') * pmU c' =
          k₂ * ((blk (a, b) * h)⁻¹ * (blk (a', b') * h')) * k₂'⁻¹ := by
        have eb : blk (a⁻¹ * a', b⁻¹ * b') = (blk (a, b))⁻¹ * blk (a', b') := by rw [← map_inv, ← map_mul]; rfl
        rw [eb, eh, eh']; group
      rw [e2]; exact mul_mem (mul_mem hk₂ hz) (inv_mem hk₂')
    have pa := hYa.2 a ht.1.1
    have pb := hYb.2 b ht.1.2
    obtain ⟨rfl, ha, hb⟩ := DiagonalLowerConjugation.core hC ht.2.1 ht'.2.1 hk₁ hk₁' (mul_mem (inv_mem pa) (hYa.2 a' ht'.1.1))
      (mul_mem (inv_mem pb) (hYb.2 b' ht'.1.2)) hw
    have ea : a = a' := (hYa.1 a' (hYa.2 a' ht'.1.1)).unique ⟨ht.1.1, ha⟩ ⟨ht'.1.1, by simp [one_mem]⟩
    have eb : b = b' := (hYb.1 b' (hYb.2 b' ht'.1.2)).unique ⟨ht.1.2, hb⟩ ⟨ht'.1.2, by simp [one_mem]⟩
    subst ea eb
    have hhh : h⁻¹ * h' ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M := by simpa [mul_assoc] using hz
    have ehh : h = h' := ((hYc c ht.2.1).2 k₁' hk₁').unique
      ⟨ht.2.2, by
        have : h⁻¹ * (k₁' * pmU c) = (h⁻¹ * h') * k₂'⁻¹ := by rw [eh']; group
        rw [this]; exact mul_mem hhh (inv_mem hk₂')⟩
      ⟨ht'.2.2, by
        have : h'⁻¹ * (k₁' * pmU c) = k₂'⁻¹ := by rw [eh']; group
        rw [this]; exact inv_mem hk₂'⟩
    subst ehh
    rfl
  · intro y hy
    obtain ⟨c, hc, α, β, hα, hβ, k, hk, k', hk', ey⟩ := MinimalWeylRepresentative.surj (M := M) hC (hYK.2 y hy)
    obtain ⟨a, ⟨ha, ha'⟩, -⟩ := hYa.1 α hα
    obtain ⟨b, ⟨hb, hb'⟩, -⟩ := hYb.1 β hβ
    have hk3 : blk (a⁻¹ * α, b⁻¹ * β) * k ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M := mul_mem ((BlockReindexInvolution.blk_iff _ _).2 ⟨ha', hb'⟩) hk
    obtain ⟨h, ⟨hh, hh'⟩, -⟩ := (hYc c hc).2 _ hk3
    have ht : ((a, b), (⟨c, h⟩ : Σ _ : Equiv.Perm (Fin (2 * m)), GL (Fin (2 * m)) F)) ∈ (Ya ×ˢ Yb) ×ˢ C.sigma Yc := by
      simp only [Finset.mem_product, Finset.mem_sigma]; exact ⟨⟨ha, hb⟩, hc, hh⟩
    refine ⟨_, ht, rep_uniq _ ht y hy ?_⟩
    have e3 : y⁻¹ * (blk (a, b) * h) = (h⁻¹ * (blk (a⁻¹ * α, b⁻¹ * β) * k * pmU c) * k')⁻¹ := by
      have eb : blk (a⁻¹ * α, b⁻¹ * β) = (blk (a, b))⁻¹ * blk (α, β) := by rw [← map_inv, ← map_mul]; rfl
      rw [eb, ey]; group
    rw [e3]; exact inv_mem (mul_mem hh' hk')
  · intro t ht
    have := hΦ (rep t ht) _ (rep_spec t ht).2
    rwa [mul_inv_cancel_left] at this

end BlockDiagonalRepresentatives

theorem bruhatParabolicProperty_holds : BruhatParabolicProperty := by
  intro F Γ _ _ v m M R _ _
  refine ⟨MinimalWeylRepresentative.exists_isMinimalLeviCosetReps m, ?_⟩
  intro C YK Ya Yb Yc hC hYK hYa hYb hYc V _ _ Φ hΦ _
  exact BlockDiagonalRepresentatives.sum_eq hC hYK hYa hYb hYc Φ hΦ

end IntegralDuality
