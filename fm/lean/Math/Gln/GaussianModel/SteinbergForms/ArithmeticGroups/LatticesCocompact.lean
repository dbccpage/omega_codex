import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.CocompactLattice
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpecialLinear

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

section

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)} {p : ℕ} [Fact p.Prime]

instance (priority := high) : MeasurableSpace SL(n, ℚ_[p]) := borel _
instance (priority := high) : BorelSpace SL(n, ℚ_[p]) := ⟨rfl⟩
instance : MeasureSpace SL(n, ℚ_[p]) := ⟨Measure.haar⟩
instance : (volume : Measure SL(n, ℚ_[p])).IsHaarMeasure := inferInstanceAs (Measure.haar (G := SL(n, ℚ_[p]))).IsHaarMeasure

instance : (volume : Measure SL(n, ℚ_[p])).IsMulRightInvariant := SteinbergRankThree.Haar.isMulRightInvariant_of_perfect _ SLn.commutator_eq_top

theorem IsLattice.exists_nhds_free {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (f : Gamma B →* H)
    [IsLattice ((NormOneGroup.of (Away S)).prod f)] {C} (h : IsCompact C) :
    ∃ V ∈ 𝓝 (1 : NormOneGroup B (Away S)), ∀ γ g s, g⁻¹ * NormOneGroup.of _ γ * g ∈ V → s⁻¹ * f γ * s ∈ C → γ = 1 := by
  refine ⟨_, eventually_eq (NormOneGroup.of (Away S)) f (φ := fun g => reducedNorm₂ (g.1.1 - 1)) (by fun_prop) (fun g x => ?_) h 1, fun γ g s a b => ?_⟩
  · rw [show (g * x * g⁻¹).1.1 - 1 = g.1.1 * (x.1.1 - 1) * g⁻¹.1.1 by simp [mul_sub, sub_mul]]
    simp only [map_mul, G.reducedNorm₂, one_mul, mul_one]
  · have : reducedNorm₂ (Alg.of (Away S) (γ.1.1 - 1)) = 0 := by simpa using a γ g s rfl b
    rw [reducedNorm_of₂, map_eq_zero, baseReducedNorm_eq_zero, sub_eq_zero] at this
    exact Subtype.ext (Units.ext this)

namespace SplitPrime

variable (P : SplitPrime B p)

abbrev diag : Gamma B →* P.G × SL(n, ℚ_[p]) := P.toG.prod P.toSL

def sl : NormOneGroup B FullAdeleRing ≃ₜ* P.G × SL(n, ℚ_[p]) := P.removed.sl.trans { (Homeomorph.refl _).prodCongr (.funUnique Unit _) with map_mul' _ _ := rfl }

@[simp] theorem sl_apply (x) : P.sl x = (NormOneGroup.map (FullAdeleRing.away _) x, P.full.slAt x) := rfl

instance : IsArith P.diag := ⟨P.sl, by simp⟩
instance : (volume : Measure (P.G × SL(n, ℚ_[p]))).IsHaarMeasure := Measure.prod.instIsHaarMeasure ..
instance : (volume : Measure (P.G × SL(n, ℚ_[p]))).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant

theorem finite {C C'} (h : IsCompact C) (h' : IsCompact C') : {γ | P.toG γ ∈ C ∧ P.toSL γ ∈ C'}.Finite := IsLattice.finite₂ _ _ h h'
theorem cocompact : ∃ C C', IsCompact C ∧ IsCompact C' ∧ ∀ g s, ∃ γ, P.toG γ * g ∈ C ∧ P.toSL γ * s ∈ C' := IsLattice.cocompact₂ _ _

theorem exists_nhds_free {C} (h : IsCompact C) : ∃ V ∈ 𝓝 (1 : P.G), ∀ γ g s, g⁻¹ * P.toG γ * g ∈ V → s⁻¹ * P.toSL γ * s ∈ C → γ = 1 :=
  IsLattice.exists_nhds_free _ h

theorem modulus_unitAddr (δ : Bˣ) : modulus (P.unitAddr δ) = ‖(P.mat δ).det‖⁻¹ := by rw [P.removed.modulus_unitOf, Fintype.prod_unique]; rfl

theorem finite_addr {C C'} (h : IsCompact C) (h' : IsCompact C') : {a | P.addr a ∈ C ∧ P.mat a ∈ C'}.Finite :=
  P.removed.finite h ((Homeomorph.funUnique Unit _).isCompact_preimage.2 h')

theorem exists_compact_mat {V : Set P.Addr} (h : V ∈ 𝓝 0) : ∃ C, IsCompact C ∧ ∀ u s, ∃ a, P.addr a + u ∈ V ∧ P.mat a + s ∈ C :=
  (P.removed.exists_compact_mat h).elim fun _ k => ⟨_, k.1.image (continuous_apply ()), fun u s => (k.2 u fun _ => s).imp fun _ m => ⟨m.1, _, m.2, rfl⟩⟩

theorem exists_compact_addr {V : Set (Mat ℚ_[p])} (h : V ∈ 𝓝 0) : ∃ C, IsCompact C ∧ ∀ u s, ∃ a, P.addr a + u ∈ C ∧ P.mat a + s ∈ V :=
  (P.removed.exists_compact_addr ((continuous_apply ()).tendsto 0 h)).imp fun _ k => ⟨k.1, fun u s => k.2 u fun _ => s⟩

theorem denseRange_addr : DenseRange P.addr := Alg.denseRange_of (by simp)

theorem denseRange_mat : DenseRange P.mat :=
  (Homeomorph.funUnique Unit _).surjective.denseRange.comp P.removed.denseRange_mat (Homeomorph.continuous _)

end SplitPrime

end

variable [Datum]

abbrev removedL : Removed D' lams ℓ (Fin 2) := ⟨atL, lam_injective, mem_places_iff_exists_index⟩

abbrev AllPlacesGroup := G × LocalSL

abbrev Γ.diag : Γ →* AllPlacesGroup := toG.prod toSL

theorem flipGL_involutive : Involutive flipGL := fun s => funext fun i => Units.ext <| show flipMat i (flipMat i (s i)) = _ by
  fin_cases i <;> simp [← Matrix.transpose_nonsing_inv]

theorem flipSL_involutive (i) : Involutive (flipSL i) := fun s => Subtype.ext congr(($(flipGL_involutive fun _ => s.toGL) i).1)

theorem continuous_flipMat (i) : Continuous fun g : GL (Fin n) ℚ_[ℓ] => flipMat i g := by
  fin_cases i
  exacts [Units.continuous_coe_inv.matrix_transpose.congr (by simp), Units.continuous_val]

@[fun_prop] theorem continuous_flipGL : Continuous flipGL := continuous_pi fun i =>
  Units.continuous_iff.2 ⟨(continuous_flipMat i).comp (continuous_apply i), (continuous_flipMat i).comp (f := fun x : LocalGL₂ => (x i)⁻¹) (continuous_apply i).inv⟩

@[fun_prop] theorem continuous_flipSL (i) : Continuous (flipSL i) :=
  continuous_induced_rng.2 ((continuous_flipMat i).comp Matrix.SpecialLinearGroup.continuous_toGL)

def AllPlacesGroup.equiv : NormOneGroup D' FullAdeleRing ≃ₜ* AllPlacesGroup := removedL.sl.trans <|
  equivOfBijective ((MonoidHom.id G).prodMap (.pi fun i => (flipSL i).comp (Pi.evalMonoidHom _ i)))
    (continuous_id.prodMap (.piMap continuous_flipSL)) (bijective_id.prodMap (.piMap fun i => (flipSL_involutive i).bijective))

theorem AllPlacesGroup.equiv_apply (x) : equiv x = (NormOneGroup.map (FullAdeleRing.away lams) x, fun i => flipSL i ((atL i).full.slAt x)) := rfl

instance : IsArith Γ.diag := ⟨AllPlacesGroup.equiv, fun _ => by simp [AllPlacesGroup.equiv_apply]; rfl⟩
instance LocalSL.isHaarMeasure : (volume : Measure LocalSL).IsHaarMeasure := Measure.pi.isHaarMeasure _
instance LocalSL.isMulRightInvariant : (volume : Measure LocalSL).IsMulRightInvariant := Measure.pi.isMulRightInvariant _
instance AllPlacesGroup.isHaarMeasure : (volume : Measure AllPlacesGroup).IsHaarMeasure := Measure.prod.instIsHaarMeasure ..
instance AllPlacesGroup.isMulRightInvariant : (volume : Measure AllPlacesGroup).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant

theorem Γ.finite {C : Set G} {C' : Set LocalSL} (h : IsCompact C) (h' : IsCompact C') : {γ : Γ | toG γ ∈ C ∧ toSL γ ∈ C'}.Finite := IsLattice.finite₂ _ _ h h'

theorem Γ.cocompact : ∃ (C : Set G) (C' : Set LocalSL), IsCompact C ∧ IsCompact C' ∧ ∀ g s, ∃ γ, toG γ * g ∈ C ∧ toSL γ * s ∈ C' := IsLattice.cocompact₂ _ _

theorem Γ.exists_nhds_free {C : Set LocalSL} (h : IsCompact C) : ∃ V ∈ 𝓝 (1 : G), ∀ γ g s, g⁻¹ * toG γ * g ∈ V → s⁻¹ * toSL γ * s ∈ C → γ = 1 :=
  IsLattice.exists_nhds_free _ h

theorem modulus_unitAddr (δ : D'ˣ) : modulus (unitAddr δ) = (∏ i, ‖(matL i δ).det‖)⁻¹ := removedL.modulus_unitOf δ

theorem finite_addr {C C'} (h : IsCompact C) (h' : IsCompact C') : {a | addr a ∈ C ∧ (matL · a) ∈ C'}.Finite := removedL.finite h h'

theorem exists_compact_addr {V : Set (Fin 2 → Mat ℚ_[ℓ])} (h : V ∈ 𝓝 0) : ∃ C, IsCompact C ∧ ∀ u s, ∃ a, addr a + u ∈ C ∧ (matL · a) + s ∈ V :=
  removedL.exists_compact_addr h

theorem exists_compact_matL {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ C, IsCompact C ∧ ∀ u s, ∃ a, addr a + u ∈ V ∧ (matL · a) + s ∈ C :=
  removedL.exists_compact_mat h

theorem denseRange_addr : DenseRange addr := Alg.denseRange_of ⟨_, lam_mem 0⟩
theorem denseRange_otherAlgebraAddr : DenseRange otherAlgebraAddr := agree.surjective.denseRange.comp (Alg.denseRange_of ⟨_, lam_mem 0⟩) (IsModuleTopology.continuous_of_linearMap agree.toLinearMap)
theorem denseRange_matL : DenseRange fun a i => matL i a := removedL.denseRange_mat

theorem cocompact_units : ∃ (C : Set Addrˣ) (C' : Set LocalGL₂), IsCompact C ∧ IsCompact C' ∧
    ∀ h (s : LocalGL₂), modulus h * ∏ i, ‖(flipGL s i).1.det‖ = 1 → ∃ δ, unitAddr δ * h ∈ C ∧ unitMat δ * s ∈ C' := by
  obtain ⟨C, c, k⟩ := Full.cocompact_units (B := D')
  refine ⟨_, _, c.image (map_continuous removedL.units).fst, c.image (continuous_flipGL.comp (map_continuous removedL.units).snd), fun h s e => ?_⟩
  obtain ⟨x, q⟩ := removedL.units.surjective (h, flipGL s)
  refine (k x (by rwa [removedL.modulus_eq, q])).imp fun δ m => ⟨⟨_, m, ?_⟩, _, m, ?_⟩ <;> simp only [comp_apply, map_mul, q, Removed.units_unitOf, Prod.snd_mul, flipGL_involutive s] <;> rfl

end SteinbergForms
