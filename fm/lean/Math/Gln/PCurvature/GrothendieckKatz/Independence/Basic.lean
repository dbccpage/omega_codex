import Gln.PCurvature.GrothendieckKatz.Model.Coordinates
import Gln.PCurvature.GrothendieckKatz.Model.Exists

noncomputable section

namespace GrothendieckKatz.Independence

variable {k L ι : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {x : Fin d → L}
  {δ : Fin d → Derivation k L L}

theorem exists_fg_coe_eq (𝓜 : Model k L) : ∃ B : Subalgebra ℤ L, B.FG ∧ (𝓜.B : Set L) = B := by
  have := 𝓜.smooth
  have hB : Algebra.FiniteType ℤ 𝓜.B :=
    .trans (S := 𝓜.R) ((Subalgebra.fg_iff_finiteType _).1 𝓜.fg) inferInstance
  exact ⟨_, hB.out.map (𝓜.B.val.restrictScalars ℤ), Set.ext fun z =>
    ⟨fun hz => ⟨⟨z, hz⟩, Algebra.mem_top, rfl⟩, fun ⟨y, _, e⟩ => e ▸ y.2⟩⟩

theorem zeroModP_mul_of_mem {C : Subalgebra ℤ L} (hC : C.FG) {a c : ℕ → L}
    (ha : ∀ p, p.Prime → a p ∈ C) (hc : ZeroModP c) : ZeroModP fun p => a p * c p := by
  obtain ⟨R, p₀, hR, h⟩ := hc
  refine ⟨C ⊔ R, p₀, hC.sup hR, fun p hle hp => ?_⟩
  obtain ⟨r, hr, e⟩ := h p hle hp
  exact ⟨a p * r, Algebra.mul_mem_sup (ha p hp) hr, by simp only [e, mul_left_comm]⟩

variable [CharZero k]

theorem connection_eq_sum [Fintype ι] {A : Derivation k L L → Matrix ι ι L} (hA : IsConnection A)
    (hx : IsTranscendenceBasis k x) (hδ : IsDual x δ) (D : Derivation k L L) :
    A D = ∑ i, D (x i) • A (δ i) := by
  have hsum : D = ∑ i, D (x i) • δ i := by
    ext z
    rw [chain_rule hx hδ D z, ← Derivation.coeFnAddMonoidHom_apply (∑ i, D (x i) • δ i), map_sum]
    simp [mul_comm]
  simp only [← hA.smul]
  exact (congrArg A hsum).trans (map_sum (AddMonoidHom.mk' A hA.add) _ _)

theorem exists_stable_dual [Algebra.EssFiniteType k L] (hx : IsTranscendenceBasis k x)
    (hδ : IsDual x δ) {u : Set L} (hu : u.Finite) :
    ∃ C : Subalgebra ℤ L, C.FG ∧ u ⊆ C ∧ ∀ i, Set.MapsTo (δ i) C C := by
  obtain ⟨𝓜, h𝓜⟩ := exists_model_of_field k (hu.union (Set.finite_range x))
  have := 𝓜.smooth
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let y (i : Fin d) : 𝓜.B := ⟨x i, h𝓜 (.inr ⟨i, rfl⟩)⟩
  obtain ⟨f, hf₀, hf⟩ := Coordinates.exists_annihilatesDifferentials 𝓜.R
    (Coordinates.isAlgebraic_adjoin 𝓜 (x := y) hx)
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := exists_fg_coe_eq 𝓜
  let C := Algebra.adjoin ℤ (insert (f : L)⁻¹ (s : Set L))
  have hle : (𝓜.B : Set L) ⊆ C := hs.subset.trans (Algebra.adjoin_mono (Set.subset_insert _ _))
  have hinv : (f : L)⁻¹ ∈ C := Algebra.subset_adjoin (Set.mem_insert _ _)
  refine ⟨C, Subalgebra.fg_def.2 ⟨_, s.finite_toSet.insert _, rfl⟩,
    fun z hz => hle (h𝓜 (.inl hz)), fun i z hz => ?_⟩
  have hi : ∀ w ∈ Set.range y, δ i w = 0 ∨ δ i w = 1 := by
    rintro _ ⟨j, rfl⟩
    exact (ite_eq_or_eq (i = j) (1 : L) 0).symm.imp (hδ i j).trans (hδ i j).trans
  have hB (w : L) (hw : w ∈ 𝓜.B) : δ i w ∈ C := by
    have h := C.mul_mem hinv (hle (hf.mapsTo_pow_smul hi one_ne_zero hw))
    rwa [pow_one, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (by simpa using hf₀)] at h
  refine (derivation_mem (δ i) (T := C) (fun w hw => ⟨Algebra.subset_adjoin hw, ?_⟩) hz).2
  rcases hw with rfl | hw
  · rw [Derivation.leibniz_inv]
    exact C.mul_mem (C.neg_mem (C.pow_mem hinv 2)) (hB f f.2)
  · exact hB w (hs.superset (Algebra.subset_adjoin hw))

end GrothendieckKatz.Independence
