import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Algebra.Patching.NilpotentTwist
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section
namespace ChangeOfWeight
def SecondBlockUnramified {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) (Q : ℕ → TaylorWilesPrimes q) : Prop :=
  ∀ (i : Fin q) (h : ℕ → G), (∀ n, h n ∈ Ine ((Q n).P i) ⊓ Gal D.F) → (Z.r h).toBlocks₂₂ = 1
namespace T
def RawSecondBlockUnramified : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → ¬ D.pol → (∀ n, (Q n).Ok l n D.F D.L D.T) → SecondBlockUnramified W.pat Q
end T
end ChangeOfWeight
end
end
section

open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace UltrafilterConstancy

theorem exists_eventually_const_ultrafilter {α : Type} [Finite α] (U : Ultrafilter ℕ) (f : ℕ → α) : ∃ a, ∀ᶠ n in (U : Filter ℕ), f n = a := by
  by_contra h
  simp only [not_exists] at h
  have h1 : ∀ a, ∀ᶠ n in (U : Filter ℕ), f n ≠ a := fun a => Ultrafilter.eventually_not.2 (h a)
  have h2 : ∀ᶠ n in (U : Filter ℕ), ∀ a, f n ≠ a := Filter.eventually_all.2 h1
  obtain ⟨n, hn⟩ := h2.exists
  exact hn (f n) rfl

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem good (fd : FiniteDimensional ℚ_[l] E) {U : Ultrafilter ℕ} {P : CompleteNoetherianLocalAlgebra E} {Rn : ℕ → CompleteNoetherianLocalAlgebra E}
    {π : ∀ n, P.R →ₐ[OE E] (Rn n).R} {R : CompleteNoetherianLocalAlgebra E} {L : (∀ n, (Rn n).R) →ₐ[OE E] R.R}
    {π₀ : P.R →ₐ[OE E] R.R} (hπ : ∀ p, π₀ p = L fun n => π n p) (h : IsULim U P Rn π R L) (k : ℕ) :
    ∀ᶠ n in (U : Filter ℕ), ∀ p, π n p ∈ maximalIdeal (Rn n).R ^ k → π₀ p ∈ maximalIdeal R.R ^ k := by
  set J := maximalIdeal P.R ^ k
  have : Finite (P.R ⧸ J) := PolarisedDeformation.ca2.fin_pow fd P k
  have : Finite (Ideal (P.R ⧸ J)) := Finite.of_injective (fun I : Ideal (P.R ⧸ J) => (I : Set (P.R ⧸ J)))
    SetLike.coe_injective
  let I : ℕ → Ideal P.R := fun n => (maximalIdeal (Rn n).R ^ k).comap (π n)
  have hJ : ∀ n, J ≤ I n := by
    intro n
    refine Ideal.map_le_iff_le_comap.1 ?_
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono ((Ideal.map_le_iff_le_comap (f := π n)).2 fun x hx => Ideal.mem_comap.2 (LocalLiftingRing.A.map_max (π n) hx)) k
  have hI : ∀ n, Ideal.comap (Ideal.Quotient.mk J) (Ideal.map (Ideal.Quotient.mk J) (I n)) = I n := by
    intro n
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.2 (hJ n)
  obtain ⟨I₀, hI₀⟩ := exists_eventually_const_ultrafilter U fun n => (I n).map (Ideal.Quotient.mk J)
  filter_upwards [hI₀] with n hn p hp
  have hp' : ∀ᶠ n' in (U : Filter ℕ), π n' p ∈ maximalIdeal (Rn n').R ^ k := by
    filter_upwards [hI₀] with n' hn'
    have : p ∈ I n := hp
    rw [← hI n, hn, ← hn', hI n'] at this
    exact this
  rw [hπ]
  exact (h.iff k _).2 hp'

end UltrafilterConstancy
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.BlockRepresentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem blkMul {A : Type} [CommRing A] (X Y : BlockMatrix₃ m A) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ + X.toBlocks₁₂ * Y.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

def patchedRepUpperBlock (Z : PatchedRingCoordinates D q k) (δ : ℕ → G) : Matrix (Fin m) (Fin m) Z.R.R := (Z.r δ).toBlocks₁₁

theorem block_rep_mul {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) (hLF : Gal D.L ≤ Gal D.F) {δ δ' : ℕ → G}
    (hδ : IsSequenceInSubgroup (Gal D.L) δ) (hδ' : IsSequenceInSubgroup (Gal D.L) δ') : patchedRepUpperBlock Z (δ * δ') = patchedRepUpperBlock Z δ * patchedRepUpperBlock Z δ' := by
  unfold patchedRepUpperBlock
  rw [hA.mul δ δ' (fun n => hLF (hδ n)) (fun n => hLF (hδ' n)), blkMul, (hA.ev δ hδ).1]
  simp

theorem sequence_mul_mem_subgroup {H : Subgroup G} {δ δ' : ℕ → G} (h : IsSequenceInSubgroup H δ) (h' : IsSequenceInSubgroup H δ') : IsSequenceInSubgroup H (δ * δ') :=
  fun n => mul_mem (h n) (h' n)

theorem sequence_inv_mem_subgroup {H : Subgroup G} {δ : ℕ → G} (h : IsSequenceInSubgroup H δ) : IsSequenceInSubgroup H δ⁻¹ := fun n => inv_mem (h n)

def patchedTraceGramMatrix (Z : PatchedRingCoordinates D q k) (c : ℕ → G) (h : Fin m × Fin m → ℕ → G) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) Z.R.R := Matrix.of fun j i => (patchedRepUpperBlock Z (c * (h j * h i))).trace

theorem keyZ {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) (hLF : Gal D.L ≤ Gal D.F)
    {c σ γ : ℕ → G} {h : Fin m × Fin m → ℕ → G} (hc : IsSequenceInSubgroup (Gal D.L) c) (hσ : IsSequenceInSubgroup (Gal D.L) σ)
    (hγ : IsSequenceInSubgroup (Gal D.L) γ) (hh : ∀ i, IsSequenceInSubgroup (Gal D.L) (h i)) :
    (patchedTraceGramMatrix Z c h).det * (patchedRepUpperBlock Z γ).trace = NormFunctor.AdjugateTraceBilinear.adjugateBilinear (patchedTraceGramMatrix Z c h) (fun i => (patchedRepUpperBlock Z (σ⁻¹ * h i)).trace)
      (fun j => (patchedRepUpperBlock Z (c * (h j * (σ * γ)))).trace) := by
  have hσγ : IsSequenceInSubgroup (Gal D.L) (σ * γ) := sequence_mul_mem_subgroup hσ hγ
  have e1 : patchedTraceGramMatrix Z c h = NormFunctor.AdjugateTraceBilinear.twistedTraceGramMatrix (patchedRepUpperBlock Z c) (fun i => patchedRepUpperBlock Z (h i)) := by
    ext j i
    simp only [patchedTraceGramMatrix, NormFunctor.AdjugateTraceBilinear.twistedTraceGramMatrix, Matrix.of_apply]
    rw [block_rep_mul hA hLF hc (sequence_mul_mem_subgroup (hh j) (hh i)), block_rep_mul hA hLF (hh j) (hh i)]
  have e2 : (fun i => (patchedRepUpperBlock Z (σ⁻¹ * h i)).trace) = fun i => (patchedRepUpperBlock Z σ⁻¹ * patchedRepUpperBlock Z (h i)).trace := by
    funext i; rw [block_rep_mul hA hLF (sequence_inv_mem_subgroup hσ) (hh i)]
  have e3 : (fun j => (patchedRepUpperBlock Z (c * (h j * (σ * γ)))).trace) =
      fun j => (patchedRepUpperBlock Z c * (patchedRepUpperBlock Z (h j) * patchedRepUpperBlock Z (σ * γ))).trace := by
    funext j; rw [block_rep_mul hA hLF hc (sequence_mul_mem_subgroup (hh j) hσγ), block_rep_mul hA hLF (hh j) hσγ]
  have e4 : patchedRepUpperBlock Z γ = patchedRepUpperBlock Z σ⁻¹ * patchedRepUpperBlock Z (σ * γ) := by
    rw [← block_rep_mul hA hLF (sequence_inv_mem_subgroup hσ) hσγ, inv_mul_cancel_left]
  rw [e1, e2, e3, e4]
  exact NormFunctor.AdjugateTraceBilinear.keyId _ _ _ _

end ChangeOfWeight.BlockRepresentation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.TraceBallBasis
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

def closedUnitBallSubring₆ (l : ℕ) [Fact l.Prime] : Subring (Ql l) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    show ‖x * y‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by show ‖(1 : Ql l)‖ ≤ 1; simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by show ‖(0 : Ql l)‖ ≤ 1; simp
  neg_mem' {x} hx := by show ‖-x‖ ≤ 1; rw [norm_neg]; exact hx

def openUnitBallIdeal₂ (l : ℕ) [Fact l.Prime] : Ideal (closedUnitBallSubring₆ l) where
  carrier := {x | ‖(x : Ql l)‖ < 1}
  add_mem' {x y} hx hy := by
    show ‖((x + y : closedUnitBallSubring₆ l) : Ql l)‖ < 1
    exact (IsUltrametricDist.norm_add_le_max (x : Ql l) y).trans_lt (max_lt hx hy)
  zero_mem' := by show ‖((0 : closedUnitBallSubring₆ l) : Ql l)‖ < 1; simp
  smul_mem' c {x} hx := by
    show ‖((c * x : closedUnitBallSubring₆ l) : Ql l)‖ < 1
    rw [Subring.coe_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt hx

theorem det_near {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (Ql l))
    (h : ∀ i j, ‖(M - 1) i j‖ < 1) : ‖M.det - 1‖ < 1 := by
  have h1 : ∀ i j, ‖M i j‖ ≤ 1 := fun i j => by
    have e : M i j = (M - 1) i j + (1 : Matrix n n (Ql l)) i j := by simp
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j).le ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  let M' : Matrix n n (closedUnitBallSubring₆ l) := Matrix.of fun i j => ⟨M i j, h1 i j⟩
  have hM : M'.map (closedUnitBallSubring₆ l).subtype = M := by ext i j; rfl
  have hq : M'.map (Ideal.Quotient.mk (openUnitBallIdeal₂ l)) = 1 := by
    ext i j
    simp only [Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, ← map_one (Ideal.Quotient.mk (openUnitBallIdeal₂ l)), Ideal.Quotient.eq]
      show ‖(M i i - 1 : Ql l)‖ < 1
      simpa [Matrix.sub_apply] using h i i
    · rw [Matrix.one_apply_ne hij, Ideal.Quotient.eq_zero_iff_mem]
      show ‖(M i j : Ql l)‖ < 1
      simpa [Matrix.sub_apply, Matrix.one_apply_ne hij] using h i j
  have hd : M'.det - 1 ∈ openUnitBallIdeal₂ l := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, RingHom.map_det, RingHom.mapMatrix_apply, hq]
    simp
  have e : M.det = ((M'.det : closedUnitBallSubring₆ l) : Ql l) := by
    rw [← hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  rw [e]
  exact hd

theorem det_blk_ne (g : BlockMatrix₃ m (Ql l)) (hg : ∀ i j, ‖(g - 1) i j‖ < 1) : g.toBlocks₁₁.det ≠ 0 := by
  intro h0
  have := det_near g.toBlocks₁₁ (fun i j => by
    have := hg (Sum.inl i) (Sum.inl j)
    simpa [Matrix.toBlocks₁₁, Matrix.sub_apply, Matrix.one_apply] using this)
  rw [h0, zero_sub, norm_neg, norm_one] at this
  exact lt_irrefl _ this

theorem tr_conj {K : Type} [Field K] {pol : Prop} {g A B : BlockMatrix₃ m K} (hg : IsIdentityComponentMultiplierOne pol g)
    (hd : g.toBlocks₁₁.det ≠ 0) (h : A * g = g * B) : A.toBlocks₁₁.trace = B.toBlocks₁₁.trace := by
  have h1 : A.toBlocks₁₁ * g.toBlocks₁₁ = g.toBlocks₁₁ * B.toBlocks₁₁ := by
    have e := congrArg Matrix.toBlocks₁₁ h
    rw [BlockRepresentation.blkMul, BlockRepresentation.blkMul, hg.1, hg.2.1] at e
    simpa using e
  have hu : IsUnit g.toBlocks₁₁.det := isUnit_iff_ne_zero.2 hd
  set P := g.toBlocks₁₁
  calc A.toBlocks₁₁.trace = (A.toBlocks₁₁ * P * P⁻¹).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = (P⁻¹ * (A.toBlocks₁₁ * P)).trace := Matrix.trace_mul_comm _ _
    _ = (P⁻¹ * P * B.toBlocks₁₁).trace := by rw [h1, Matrix.mul_assoc]
    _ = B.toBlocks₁₁.trace := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

theorem basis_of {K α : Type} [Field K] (S : Set α) (φ : α → Matrix (Fin m) (Fin m) K)
    (h : Submodule.span K {Y | ∃ g ∈ S, Y = φ g} = ⊤) :
    ∃ g : Fin m × Fin m → α, (∀ i, g i ∈ S) ∧ LinearIndependent K (fun i => φ (g i)) ∧
      Submodule.span K (Set.range fun i => φ (g i)) = ⊤ := by
  obtain ⟨b, hbs, hsp, hli⟩ := exists_linearIndependent K {Y | ∃ g ∈ S, Y = φ g}
  rw [h] at hsp
  have : Finite b := hli.finite
  have := Fintype.ofFinite b
  let bs := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp])
  have hc : Fintype.card b = Fintype.card (Fin m × Fin m) := by
    rw [← Module.finrank_eq_card_basis bs, Module.finrank_matrix]; simp
  let e : Fin m × Fin m ≃ b := (Fintype.equivOfCardEq hc).symm
  have hm : ∀ i, ∃ g ∈ S, (e i : Matrix (Fin m) (Fin m) K) = φ g := fun i => hbs (e i).2
  choose g hgS hg using hm
  refine ⟨g, hgS, ?_, ?_⟩
  · have e2 : (fun i => φ (g i)) = Subtype.val ∘ e := funext fun i => (hg i).symm
    rw [e2]; exact hli.comp e e.injective
  · have hr : (Set.range fun i => φ (g i)) = b := by
      ext Y; constructor
      · rintro ⟨i, rfl⟩; show φ (g i) ∈ b; rw [← hg i]; exact (e i).2
      · intro hY; exact ⟨e.symm ⟨Y, hY⟩, by show φ (g _) = Y; rw [← hg]; simp⟩
    rw [hr, hsp]

end ChangeOfWeight.TraceBallBasis

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.BlockTraceMap
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem trMap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : Matrix (Fin m) (Fin m) R) :
    φ M.trace = (M.map φ).trace := by
  simp [Matrix.trace, map_sum]

theorem patchedRepUpperBlock_one {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) : BlockRepresentation.patchedRepUpperBlock Z 1 = 1 := by
  ext a b
  simp [BlockRepresentation.patchedRepUpperBlock, hA.one, Matrix.toBlocks₁₁, Matrix.one_apply]

theorem gam_ne {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) (hLF : Gal D.L ≤ Gal D.F) (ξ₀ : OPt Z.R)
    {c : ℕ → G} {h : Fin m × Fin m → ℕ → G} (hc : IsSequenceInSubgroup (Gal D.L) c) (hh : ∀ i, IsSequenceInSubgroup (Gal D.L) (h i))
    (hli : LinearIndependent (Ql l) (fun i => ((Z.r (h i)).map ξ₀).toBlocks₁₁.map ((↑) : OE E → Ql l)))
    (hsp : Submodule.span (Ql l)
      (Set.range fun i => ((Z.r (h i)).map ξ₀).toBlocks₁₁.map ((↑) : OE E → Ql l)) = ⊤) :
    ξ₀ (BlockRepresentation.patchedTraceGramMatrix Z c h).det ≠ 0 := by
  set φ : Z.R.R →+* Ql l := (OPt.pt ξ₀ : Z.R.R →+* Ql l) with hφd
  have hφ : ∀ x, φ x = ((ξ₀ x : OE E) : Ql l) := fun x => rfl
  have hH : ∀ i, (BlockRepresentation.patchedRepUpperBlock Z (h i)).map φ = ((Z.r (h i)).map ξ₀).toBlocks₁₁.map ((↑) : OE E → Ql l) :=
    fun i => by ext a b; rfl
  have e1 : (BlockRepresentation.patchedTraceGramMatrix Z c h).map φ =
      NormFunctor.AdjugateTraceBilinear.twistedTraceGramMatrix ((BlockRepresentation.patchedRepUpperBlock Z c).map φ) (fun i => (BlockRepresentation.patchedRepUpperBlock Z (h i)).map φ) := by
    ext j i
    simp only [Matrix.map_apply, BlockRepresentation.patchedTraceGramMatrix, NormFunctor.AdjugateTraceBilinear.twistedTraceGramMatrix, Matrix.of_apply]
    rw [BlockRepresentation.block_rep_mul hA hLF hc (BlockRepresentation.sequence_mul_mem_subgroup (hh j) (hh i)), BlockRepresentation.block_rep_mul hA hLF (hh j) (hh i), trMap,
      Matrix.map_mul, Matrix.map_mul]
  have hmul : (BlockRepresentation.patchedRepUpperBlock Z c).map φ * (BlockRepresentation.patchedRepUpperBlock Z c⁻¹).map φ = 1 := by
    rw [← Matrix.map_mul, ← BlockRepresentation.block_rep_mul hA hLF hc (BlockRepresentation.sequence_inv_mem_subgroup hc), mul_inv_cancel, patchedRepUpperBlock_one hA]
    exact Matrix.map_one φ (map_zero φ) (map_one φ)
  have hu : IsUnit ((BlockRepresentation.patchedRepUpperBlock Z c).map φ) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hmul)
  intro h0
  have h1 : φ (BlockRepresentation.patchedTraceGramMatrix Z c h).det = 0 := by rw [hφ, h0]; rfl
  rw [RingHom.map_det, RingHom.mapMatrix_apply, e1] at h1
  exact NormFunctor.AdjugateTraceBilinear.gam_det_ne _ hu _ (by simpa only [hH] using hli) (by simpa only [hH] using hsp) h1

end ChangeOfWeight.BlockTraceMap

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.AwayFromResidueChar
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

theorem gal_le {F N : Fld} (h : GalOver F N) : Gal N ≤ Gal F :=
  fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h.1 hx)

def InGalOutsideSubextension (L L₁ : Fld) (δ : ℕ → G) : Prop := ∀ n, δ n ∈ Gal L ∧ δ n ∉ Gal L₁

theorem off_gam {L L₁ : Fld} (h1 : Gal L₁ ≤ Gal L) {c a b : ℕ → G} (hc : InGalOutsideSubextension L L₁ c)
    (ha : IsSequenceInSubgroup (Gal L₁) a) (hb : IsSequenceInSubgroup (Gal L₁) b) : InGalOutsideSubextension L L₁ (c * (a * b)) := fun n =>
  ⟨mul_mem (hc n).1 (mul_mem (h1 (ha n)) (h1 (hb n))), fun h => (hc n).2 (by
    have e : c n = (c n * (a n * b n)) * (a n * b n)⁻¹ := by group
    rw [e]; exact mul_mem h (inv_mem (mul_mem (ha n) (hb n))))⟩

theorem off_a {L L₁ : Fld} (h1 : Gal L₁ ≤ Gal L) {σ a : ℕ → G} (hσ : InGalOutsideSubextension L L₁ σ)
    (ha : IsSequenceInSubgroup (Gal L₁) a) : InGalOutsideSubextension L L₁ (σ⁻¹ * a) := fun n =>
  ⟨mul_mem (inv_mem (hσ n).1) (h1 (ha n)), fun h => (hσ n).2 (by
    have e : σ n = a n * ((σ n)⁻¹ * a n)⁻¹ := by group
    rw [e]; exact mul_mem (ha n) (inv_mem h))⟩

theorem off_b {L L₁ : Fld} (hn : GalOver L L₁) {c a σ γ : ℕ → G} (hc : InGalOutsideSubextension L L₁ c)
    (ha : IsSequenceInSubgroup (Gal L₁) a) (hσ : IsSequenceInSubgroup (Gal L) σ) (hγ : IsSequenceInSubgroup (Gal L) γ) (hs : ∀ n, σ n * (γ n * c n) ∉ Gal L₁) :
    InGalOutsideSubextension L L₁ (c * (a * (σ * γ))) := fun n => by
  have h1 : Gal L₁ ≤ Gal L := gal_le hn
  refine ⟨mul_mem (hc n).1 (mul_mem (h1 (ha n)) (mul_mem (hσ n) (hγ n))), fun hx => hs n ?_⟩
  have k1 : c n * a n * (c n)⁻¹ ∈ Gal L₁ := hn.2 _ (hc n).1 _ (ha n)
  have k2 : c n * (σ n * γ n) ∈ Gal L₁ := by
    have e : c n * (σ n * γ n) = (c n * a n * (c n)⁻¹)⁻¹ * (c n * (a n * (σ n * γ n))) := by group
    rw [e]; exact mul_mem (inv_mem k1) hx
  have k3 := hn.2 _ (inv_mem (hc n).1) _ k2
  have e : σ n * (γ n * c n) = (c n)⁻¹ * (c n * (σ n * γ n)) * (c n)⁻¹⁻¹ := by group
  rw [e]; exact k3

end ChangeOfWeight.AwayFromResidueChar

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.GramDeterminantValue
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m}

def valueGramMatrix {A : Type} [CommRing A] (Xo : (ℕ → G) → A) (c : ℕ → G) (h : Fin m × Fin m → ℕ → G) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) A := Matrix.of fun j i => Xo (c * (h j * h i))

def valueGramAdjugateNumerator {A : Type} [CommRing A] (Xo : (ℕ → G) → A) (c : ℕ → G) (h : Fin m × Fin m → ℕ → G) (σ γ : ℕ → G) : A :=
  NormFunctor.AdjugateTraceBilinear.adjugateBilinear (valueGramMatrix Xo c h) (fun i => Xo (σ⁻¹ * h i)) (fun j => Xo (c * (h j * (σ * γ))))

theorem val_det {Z : PatchedRingCoordinates D q k} {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) (φ : Z.R.R →+* S)
    (Xo : (ℕ → G) → A) (P : (ℕ → G) → Prop) (hf : ∀ δ, P δ → f (Xo δ) = φ (BlockRepresentation.patchedRepUpperBlock Z δ).trace)
    {c : ℕ → G} {h : Fin m × Fin m → ℕ → G} (hP : ∀ j i, P (c * (h j * h i))) :
    f (valueGramMatrix Xo c h).det = φ (BlockRepresentation.patchedTraceGramMatrix Z c h).det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext j i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, valueGramMatrix, BlockRepresentation.patchedTraceGramMatrix, Matrix.of_apply]
  exact hf _ (hP j i)

theorem val_num {Z : PatchedRingCoordinates D q k} {U : Ultrafilter ℕ} (hA : Z.A U) (hLF : Gal D.L ≤ Gal D.F)
    {A S : Type} [CommRing A] [CommRing S] (f : A →+* S) (φ : Z.R.R →+* S)
    (Xo : (ℕ → G) → A) (P : (ℕ → G) → Prop) (hf : ∀ δ, P δ → f (Xo δ) = φ (BlockRepresentation.patchedRepUpperBlock Z δ).trace)
    {c σ γ : ℕ → G} {h : Fin m × Fin m → ℕ → G} (hc : IsSequenceInSubgroup (Gal D.L) c) (hσ : IsSequenceInSubgroup (Gal D.L) σ)
    (hγ : IsSequenceInSubgroup (Gal D.L) γ) (hh : ∀ i, IsSequenceInSubgroup (Gal D.L) (h i)) (hP : ∀ j i, P (c * (h j * h i)))
    (hPa : ∀ i, P (σ⁻¹ * h i)) (hPb : ∀ j, P (c * (h j * (σ * γ)))) :
    f (valueGramAdjugateNumerator Xo c h σ γ) = φ (BlockRepresentation.patchedTraceGramMatrix Z c h).det * φ (BlockRepresentation.patchedRepUpperBlock Z γ).trace := by
  rw [← map_mul, BlockRepresentation.keyZ hA hLF hc hσ hγ hh, NormFunctor.AdjugateTraceBilinear.num_map, valueGramAdjugateNumerator, NormFunctor.AdjugateTraceBilinear.num_map]
  congr 1
  · ext j i
    simp only [Matrix.map_apply, valueGramMatrix, BlockRepresentation.patchedTraceGramMatrix, Matrix.of_apply]
    exact hf _ (hP j i)
  · funext i; exact hf _ (hPa i)
  · funext j; exact hf _ (hPb j)

end ChangeOfWeight.GramDeterminantValue

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight.FwD
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem exists_unit_quotient_congr_mod_pow (B : CompleteNoetherianLocalAlgebra E) {ϖ d e₀ t : OE E} {a M : ℕ} {x y : B.R} (hϖ : ‖(ϖ : Ql l)‖ < 1)
    (hde : d * e₀ = ϖ ^ a) (hx : x - algebraMap _ B.R d ∈ spanAlgebraMapPow ϖ (a + M + 1) B.R)
    (hy : y - algebraMap _ B.R (d * t) ∈ spanAlgebraMapPow ϖ (a + M + 1) B.R) :
    ∃ q u : B.R, IsUnit u ∧ x = algebraMap _ B.R d * u ∧ x * q = y ∧
      q - algebraMap _ B.R t ∈ spanAlgebraMapPow ϖ M B.R := by
  obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨b₂, hb₂⟩ := Ideal.mem_span_singleton'.1 hy
  set p := algebraMap (OE E) B.R ϖ with hpdef
  have hp : p ∈ maximalIdeal B.R := B.lam ϖ hϖ
  have hϖ' : p ^ (a + M + 1) = algebraMap _ B.R d * algebraMap _ B.R e₀ * p ^ (M + 1) := by
    rw [← map_mul, hde, hpdef, map_pow, ← pow_add]; ring_nf
  have hm : algebraMap _ B.R e₀ * p ^ (M + 1) * b₁ ∈ maximalIdeal B.R :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hp _ (Nat.succ_pos _)))
  have hu : IsUnit (1 + algebraMap _ B.R e₀ * p ^ (M + 1) * b₁) := by
    by_contra hn
    have h1 : 1 + algebraMap _ B.R e₀ * p ^ (M + 1) * b₁ ∈ maximalIdeal B.R := hn
    exact (maximalIdeal.isMaximal B.R).ne_top (Ideal.eq_top_of_isUnit_mem _ (by
      simpa using Ideal.sub_mem _ h1 hm) isUnit_one)
  obtain ⟨uu, huu⟩ := hu
  have huv : (1 + algebraMap _ B.R e₀ * p ^ (M + 1) * b₁) * ↑uu⁻¹ = 1 := by rw [← huu, Units.mul_inv]
  have ex : x = algebraMap _ B.R d * (1 + algebraMap _ B.R e₀ * p ^ (M + 1) * b₁) := by
    linear_combination -hb₁ + b₁ * hϖ'
  have ey : y = algebraMap _ B.R d * (algebraMap _ B.R t + algebraMap _ B.R e₀ * p ^ (M + 1) * b₂) := by
    rw [map_mul] at hb₂; linear_combination -hb₂ + b₂ * hϖ'
  refine ⟨(algebraMap _ B.R t + algebraMap _ B.R e₀ * p ^ (M + 1) * b₂) * ↑uu⁻¹, _, ⟨uu, huu⟩, ex, ?_, ?_⟩
  · rw [ex, ey]; linear_combination (algebraMap _ B.R d *
      (algebraMap _ B.R t + algebraMap _ B.R e₀ * p ^ (M + 1) * b₂)) * huv
  · refine Ideal.mem_span_singleton'.2 ⟨p * algebraMap _ B.R e₀ * (b₂ - algebraMap _ B.R t * b₁) * ↑uu⁻¹, ?_⟩
    linear_combination (-algebraMap _ B.R t) * huv

theorem spanAlgebraMapPow_le_of_le {ϖ : OE E} {M M' : ℕ} {A : Type} [CommRing A] [Algebra (OE E) A] (h : M ≤ M') :
    spanAlgebraMapPow ϖ M' A ≤ spanAlgebraMapPow ϖ M A :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)

theorem dil_mono {ϖ : OE E} {M M' D₀ : ℕ} {B B' : CompleteNoetherianLocalAlgebra E} {ι : B.R →ₐ[OE E] B'.R} {z₀ : OPt B} {z' : OPt B'}
    (h : DilAt ϖ M' D₀ B B' ι z₀ z') (hM : M ≤ M') : DilAt ϖ M D₀ B B' ι z₀ z' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun b hb => spanAlgebraMapPow_le_of_le hM (h.2.2.2.2.1 b hb), h.2.2.2.2.2⟩

theorem val_ex {ϖ : OE E} (hϖ : Unif ϖ) {d : OE E} (hd : d ≠ 0) : ∃ (a : ℕ) (e₀ : OE E), d * e₀ = ϖ ^ a := by
  have hd0 : (d : Ql l) ≠ 0 := fun h => hd (Subtype.ext h)
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hd0) hϖ.1
  refine ⟨a, ⟨(ϖ : Ql l) ^ a / (d : Ql l), mem_coefficientRing_iff.2 ⟨div_mem (pow_mem ϖ.2.1 a) d.2.1, ?_⟩⟩, Subtype.ext ?_⟩
  · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ ha.le (norm_nonneg _)
  · show (d : Ql l) * ((ϖ : Ql l) ^ a / (d : Ql l)) = ((ϖ ^ a : OE E) : Ql l)
    rw [mul_div_cancel₀ _ hd0]; simp

end ChangeOfWeight.FwD

end
end
