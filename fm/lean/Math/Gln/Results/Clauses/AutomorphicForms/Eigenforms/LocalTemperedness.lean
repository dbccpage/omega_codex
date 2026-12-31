import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Steps
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.LocalConverse
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Eigen
open CharactersWithLocalConditions (Fld)
open AutomorphicComparison (Rp GLv)

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {ρ : Rp H} {B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ}

theorem orbit_locallyConstant (hs : SymplecticTransfer.Smooth ρ.π) (y : ρ.Y) : IsLocallyConstant fun g => ρ.π g y :=
  (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun h => g⁻¹ * h) ⁻¹' {h | ρ.π h y = y}, (hs y).preimage (by fun_prop), by simp, fun h hh => by
    have e : ρ.π (g⁻¹ * h) y = y := hh
    calc ρ.π h y = ρ.π g (ρ.π (g⁻¹ * h) y) := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      _ = ρ.π g y := by rw [e]⟩

theorem exists_average (hs : SymplecticTransfer.Smooth ρ.π) {J : Subgroup H} (hJ : IsCompact (J : Set H)) (z : ρ.Y) : ∃ (w : ρ.Y) (N : ℕ), N ≠ 0 ∧
    (∀ j ∈ J, ρ.π j w = w) ∧ ∀ l : ρ.Y →ₗ[ℂ] ℂ, (∀ j ∈ J, l (ρ.π j z) = l z) → l w = N * l z := by
  classical
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have fin : (Set.range fun j : J => ρ.π j z).Finite := ((orbit_locallyConstant hs z).comp_continuous continuous_subtype_val).range_finite
  have mem (u : ρ.Y) : u ∈ fin.toFinset ↔ ∃ j ∈ J, ρ.π j z = u := by simp
  have mv (j : H) (hj : j ∈ J) (u : ρ.Y) (hu : u ∈ fin.toFinset) : ρ.π j u ∈ fin.toFinset := by
    obtain ⟨i, hi, rfl⟩ := (mem u).1 hu
    exact (mem _).2 ⟨j * i, J.mul_mem hj hi, by rw [map_mul, Module.End.mul_apply]⟩
  refine ⟨∑ u ∈ fin.toFinset, u, fin.toFinset.card, (Finset.card_pos.2 ⟨z, (mem _).2 ⟨1, J.one_mem, by simp⟩⟩).ne', fun j hj => ?_, fun l hl => ?_⟩
  · rw [map_sum]
    refine Finset.sum_nbij' (ρ.π j) (ρ.π j⁻¹) (mv j hj) (mv _ (J.inv_mem hj)) (fun u _ => ?_) (fun u _ => ?_) fun _ _ => rfl
    · rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    · rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  · rw [map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨i, hi, rfl⟩ := (mem u).1 hu
    exact hl i hi

theorem exists_vector_local (ad : SymplecticTransfer.Admis ρ.π) (hB : RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) {K : Subgroup H} (Ko : IsOpen (K : Set H)) (Kc : IsCompact (K : Set H))
    {l : Module.Dual ℂ ρ.Y} (hl : IsOpen {h | ρ.π.dual h l = l}) : ∃ y, ∀ z, l z = B z y := by
  let S : Subgroup H :=
    { carrier := {h | ρ.π.dual h l = l}
      one_mem' := by
        show ρ.π.dual 1 l = l
        rw [map_one, Module.End.one_apply]
      mul_mem' := fun {a b} (ha : ρ.π.dual a l = l) (hb : ρ.π.dual b l = l) => by
        show ρ.π.dual (a * b) l = l
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} (ha : ρ.π.dual a l = l) => by
        show ρ.π.dual a⁻¹ l = l
        calc ρ.π.dual a⁻¹ l = ρ.π.dual a⁻¹ (ρ.π.dual a l) := by rw [ha]
          _ = l := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have Jo : IsOpen ((S ⊓ K : Subgroup H) : Set H) := hl.inter Ko
  have Jc : IsCompact ((S ⊓ K : Subgroup H) : Set H) := Kc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ Jo) fun _ h => h.2
  obtain ⟨W, fd, hW⟩ := ad.2 _ Jo
  let F : Submodule ℂ ρ.Y := Representation.invariants (ρ.π.comp (S ⊓ K).subtype)
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => hW y fun j hj => hy ⟨j, hj⟩
  obtain ⟨y, hy, e⟩ := RamanujanSelberg.LocalConverseAbstract.riesz B hB.2.2 F l
  refine ⟨y, fun z => ?_⟩
  obtain ⟨w, N, N0, fw, hw⟩ := exists_average ad.1 Jc z
  have e₁ := hw l fun j hj => by
    have h : ρ.π.dual j⁻¹ l = l := (S.inv_mem hj.1 :)
    have h' : l (ρ.π j⁻¹⁻¹ z) = l z := LinearMap.congr_fun h z
    rwa [inv_inv] at h'
  have e₂ : B w y = N * B z y := hw (B.flip y) fun j hj => by
    have h : ρ.π j y = y := hy ⟨j, hj⟩
    show B (ρ.π j z) y = B z y
    rw [← hB.1 j z y, h]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 N0) (by rw [← e₁, ← e₂, e w fun j => fw j.1 j.2])

omit [IsTopologicalGroup H] in
theorem smooth_flip (hs : SymplecticTransfer.Smooth ρ.π) (hB : RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) (y : ρ.Y) : IsOpen {h | ρ.π.dual h (B.flip y) = B.flip y} := by
  have mv (h : H) (z : ρ.Y) : B (ρ.π h⁻¹ z) y = B z (ρ.π h y) := by
    rw [← hB.1 h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  convert hs y using 2
  refine funext fun h => propext ⟨fun e => ?_, fun e => LinearMap.ext fun z => ?_⟩
  · by_contra ne
    have p := hB.2.2 _ (sub_ne_zero.2 ne)
    have e' : B (ρ.π h⁻¹ (ρ.π h y - y)) y = B (ρ.π h y - y) y := LinearMap.congr_fun e _
    rw [mv] at e'
    rw [(B _).map_sub, e', sub_self] at p
    exact lt_irrefl _ p
  · show B (ρ.π h⁻¹ z) y = B z y
    rw [mv, e]

omit [IsTopologicalGroup H] in
theorem norm_scalar (g : ρ.Good) (hB : RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) {h : H} {c : ℂ} (e : ρ.π h = c • 1) : ‖c‖ = 1 := by
  have := g.2.1
  obtain ⟨a, a0⟩ := exists_ne (0 : ρ.Y)
  have p : B a a ≠ 0 := fun z => by simpa [z] using hB.2.2 a a0
  have h₁ := hB.1 h a a
  rw [e, LinearMap.smul_apply, Module.End.one_apply, B.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h₁
  have h₂ := congrArg norm (mul_right_cancel₀ p (h₁.trans (one_mul _).symm))
  rw [norm_mul, Complex.norm_conj, norm_one] at h₂
  nlinarith [norm_nonneg c]
end

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : RamanujanSelberg.Pl K} {ρ : Rp (GLv (Fin n) v)} {B : ρ.Y →ₗ[ℂ] ρ.Y →ₗ⋆[ℂ] ℂ}

theorem mem_coeffs (g : ρ.Good) (hB : RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) (c : GLv (Fin n) v → ℂ) :
    c ∈ WeightedShifting.coeffs (F := v.adicCompletion K) ρ.π ↔ ∃ y y', c = fun h => B (ρ.π h y) y' := by
  have := (LocalHarmonicAnalysis.Jac.glD v (Fin n)).tg
  constructor
  · rintro ⟨y, l, hl, rfl⟩
    obtain ⟨y', e⟩ := exists_vector_local (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π g.1 g.2) hB SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact hl
    exact ⟨y, y', funext fun h => e _⟩
  · rintro ⟨y, y', rfl⟩
    exact ⟨y, B.flip y', smooth_flip g.1 hB y', rfl⟩

theorem almostL2_iff (centre : St_centre) (pos : 0 < n) (g : ρ.Good) (hB : RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) (y y' : ρ.Y) :
    IsAlmostSquareIntegrable (fun h : GLv (Fin n) v => B (ρ.π h y) y') ↔ ∀ a : GLv (Fin n) v, RamanujanSelberg.L2e fun h : GLv (Fin n) v => B (ρ.π h y) (ρ.π a⁻¹ y') := by
  have := (LocalHarmonicAnalysis.Jac.glD v (Fin n)).tg
  have : ProperSpace (v.adicCompletion K) := SymplecticTransfer.fvProper v
  have : CharZero (v.adicCompletion K) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have small : ∃ t : (v.adicCompletion K)ˣ, ‖t.val‖ < 1 := ⟨SymplecticTransfer.unif v, by rw [SymplecticTransfer.norm_unif]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)⟩
  have cont : Continuous fun h : GLv (Fin n) v => B (ρ.π h y) y' := ((orbit_locallyConstant g.1 y).comp fun u => B u y').continuous
  refine (centre (v.adicCompletion K) small n _ pos cont fun z h => ?_).trans (forall_congr' fun a => ?_)
  · obtain ⟨c, e⟩ := (LocalHarmonicAnalysis.Jac.glD v (Fin n)).schur g.1 g.2 (ρ.π (GeneralLinearGroup.scalar (Fin n) z)) fun h => by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (Units.ext (Matrix.scalar_commute z.val (fun _ => Commute.all _ _) h.val).eq)
    rw [map_mul, Module.End.mul_apply, e, LinearMap.smul_apply, Module.End.one_apply, B.map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul,
      norm_scalar g hB e, one_mul]
  · have e : (fun h : GLv (Fin n) v => B (ρ.π (a * h) y) y') = fun h => B (ρ.π h y) (ρ.π a⁻¹ y') := funext fun h => by
      rw [← hB.1 a⁻¹, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]
    rw [← e]
    exact Iff.rfl

theorem casselman_iff (centre : St_centre) (pos : 0 < n) (g : ρ.Good) (u : ∃ B, RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) :
    RamanujanSelberg.CasselmanExponentBound₂ ρ ↔ ∀ c ∈ WeightedShifting.coeffs (F := v.adicCompletion K) ρ.π, IsAlmostSquareIntegrable c := by
  obtain ⟨B, hB⟩ := u
  have ad := LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v ρ.π g.1 g.2
  refine ⟨fun jb c hc => ?_, fun h => (RamanujanSelberg.casselmanCriterionConverse_holds K n v ρ B g ad hB).1 fun y y' => ?_⟩
  · obtain ⟨y, y', rfl⟩ := (mem_coeffs g hB c).1 hc
    exact (almostL2_iff centre pos g hB y y').2 fun a => RamanujanSelberg.l2F K n v ρ B ad jb hB.1 hB.2.1 hB.2.2 _ _
  · have := (almostL2_iff centre pos g hB y y').1 (h _ ((mem_coeffs g hB _).2 ⟨y, y', rfl⟩)) 1
    rwa [inv_one, map_one, Module.End.one_apply] at this
end

theorem bounded_iff {x : WeilDeligneTheory.Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} {ψ} (pos : 0 < n) (g : ρ.Good) (u : ∃ B, RamanujanSelberg.IsInvariantInnerProduct₂ ρ B) (psi : WeilDeligneTheory.GoodPsi x ψ)
    (gen : AutomorphicRepresentationsGL.Generic ρ ψ) : (∀ a ∈ AutomorphicRepresentationsGL.rec' x _ ρ, a.2 = 0) ↔ RamanujanSelberg.CasselmanExponentBound₂ ρ := by
  obtain ⟨B, hB⟩ := u
  have p : 0 < LocalHarmonicAnalysis.LinkedSegments.dm (LocalHarmonicAnalysis.LinkedSegments.cl ρ) := by rwa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, Fintype.card_fin]
  obtain ⟨M, hM⟩ := (AutomorphicTensorProduct.genericClassSegments_holds x ψ _ psi p ((BaseChangeAndInduction.generic_class_iff_generic g).2 gen)).1
  obtain ⟨r, b, c, e, eM, hX⟩ := TotallyRealFunctoriality.exists_segments_reciprocity_eq_sum LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal hM ρ rfl
  have ex : AutomorphicTensorProduct.Ex (LocalHarmonicAnalysis.LinkedSegments.cl ρ) 0 := fun z => by rw [norm_scalar g hB (BaseChangeAndInduction.cc_spec g z), mul_zero, Real.rpow_zero]
  have mem : (∀ a ∈ AutomorphicRepresentationsGL.rec' x _ ρ, a.2 = 0) ↔ ∀ i, (b i).2 = 0 := by
    rw [e]
    refine ⟨fun h i => h _ (Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, Multiset.mem_singleton_self _⟩), fun h a ha => ?_⟩
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
    rw [Multiset.mem_singleton.1 hi]
    exact h i
  refine mem.trans ((TotallyRealFunctoriality.tempered_iff_exponents_eq_zero hM eM hX).symm.trans ⟨fun ⟨_, s, h⟩ => RamanujanSelberg.TemperedCasselmanBound₂.casselmanExponentBound_of_tempered g (RamanujanSelberg.TemperedCasselmanBound₂.tmp pos g s h), fun jb => ⟨M, hM, RamanujanSelberg.SegmentExponentVanishing.segment_exponent_zero_of_casselmanBound pos g jb ex hM⟩⟩)

theorem s_local : St_local := fun centre k _ _ pos v _ g u =>
  ⟨bounded_iff (x := WeilDeligneTheory.ptV k v) pos g u (WeilDeligneTheory.F.psi_good _), casselman_iff centre pos g u⟩

end MainClauses.ArithmeticGeometry.Eigen
