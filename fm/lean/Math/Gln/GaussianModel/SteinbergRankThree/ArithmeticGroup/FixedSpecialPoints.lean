import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.FixedPoints
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.PairAction
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.CanonicalWeight
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Chamber

namespace SteinbergRankThree

open Half Hs NumberField
open scoped Pointwise

variable [Datum]

theorem Γ.eq_one_of_mem_bot {γ : Γ} (h : γ.1.1 ∈ (⊥ : Subalgebra E D)) : γ = 1 := by
  obtain ⟨a, e⟩ := Algebra.mem_bot.1 h
  have n := Γ.divisionReducedNorm_eq_one γ
  rw [← e, divisionReducedNorm_algebraMap] at n
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have f := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  obtain rfl : a = 1 := f.injective (Odd.pow_injective (n := 3) (by decide) (by simpa using congrArg f n))
  exact Subtype.ext (Units.ext (by simpa using e.symm))

theorem Special.finite_mem_field {δ : D} (h : δ ∉ (⊥ : Subalgebra E D)) : {x : Special | δ ∈ x.pt.field}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot ((monic_poly δ).map embE).ne_zero).biUnion
    (t := fun β => {x : Special | ∃ a, x.incl a = δ ∧ x.emb a = β}) fun β r => Set.Subsingleton.finite ?_).subset fun x m => ?_
  · rintro x ⟨a, rfl, rfl⟩ y k
    obtain ⟨δ, m, i⟩ := x.exists_inert
    have : Inert (x.incl a) := ⟨h, fun b c => i.2 b ((x.mem_field_iff m i.1).1 ((x.mem_field_iff a.2 h).2 c))⟩
    exact (this.existsUnique_special (x.eval₂_poly a)).unique ⟨a, rfl, rfl⟩ k
  · exact Set.mem_biUnion ((Polynomial.eval_map ..).trans (x.eval₂_poly ⟨δ, m⟩)) ⟨⟨δ, m⟩, rfl, rfl⟩

theorem CMPoint.exists_compact_fixed {C : Set G} (c : IsCompact C) : ∃ (s : Finset CMPoint) (C' : Set G), IsCompact C' ∧
    ∀ (y : CMPoint), ∀ g ∈ C, g ≠ 1 → G.toGt g • y = y → ∃ x ∈ s, ∃ h ∈ C', G.toGt h • x = y := by
  obtain ⟨A, B, a, b, cover⟩ := Γ.cocompact
  obtain ⟨S, k, proper⟩ := Half.exists_isCompact 1
  have f := ((Γ.finite ((a.mul c).mul a.inv) ((b.mul k).mul b.inv)).inter_of_left {1}ᶜ).biUnion
    fun γ m => Special.finite_mem_field (mt Γ.eq_one_of_mem_bot m.2)
  refine ⟨(f.image Special.point).toFinset, A⁻¹, a.inv, fun y g m n e => ?_⟩
  obtain ⟨h, x, rfl⟩ : ∃ (h : G) (x : Special), G.toGt h⁻¹ • x.point = y := by
    obtain ⟨u, x, rfl⟩ := y.exists_eq
    obtain ⟨δ, h, e⟩ := mem_Gt.1 u⁻¹.2
    refine ⟨h, δ⁻¹ • x, ?_⟩
    rw [Special.point_smul, ← mul_smul, map_inv, map_inv, ← mul_inv_rev, show toGt δ * G.toGt h = u⁻¹ from Subtype.ext e, inv_inv]
  obtain ⟨s, r⟩ := exists_smul_mem_chamber x.pt
  obtain ⟨γ, p, q⟩ := cover h s⁻¹
  have t : G.toGt (Γ.toG γ * h)⁻¹ • (γ.1 • x).point = G.toGt h⁻¹ • x.point := by
    rw [Special.point_smul, ← mul_smul]; congr 1; exact Subtype.ext (by simp)
  replace r : (Γ.toSL γ * s⁻¹)⁻¹ • (γ.1 • x).pt ∈ region Hs 1 := by
    rw [Special.pt_smul, show unitMat γ = (Γ.toSL γ).toGL from Units.ext rfl, ← Hs.sl_smul, ← mul_smul]; simpa using chamber_subset r
  refine ⟨_, (Set.Finite.mem_toFinset _).2 ⟨γ.1 • x, ?_, rfl⟩, _, Set.inv_mem_inv.2 p, t⟩
  rw [← t, ← inv_smul_eq_iff, ← map_inv, inv_inv, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, Special.smul_point_eq_iff] at e
  generalize Γ.toG γ * h = h', Γ.toSL γ * s⁻¹ = s', γ.1 • x = x' at e p q r
  obtain ⟨δ, fix, e⟩ := e
  replace e : unitAddr δ = (h' * g * h'⁻¹).1 := congrArg Subtype.val e
  lift δ to Γ using unitAddr_mem_G.1 (e ▸ Subtype.prop _)
  replace e : Γ.toG δ = h' * g * h'⁻¹ := Subtype.ext e
  refine Set.mem_biUnion (x := δ) ⟨⟨e ▸ Set.mul_mem_mul (Set.mul_mem_mul p m) (Set.inv_mem_inv.2 p), ?_⟩, ?_⟩ fix
  · convert Set.mul_mem_mul (Set.mul_mem_mul q (proper (s'⁻¹ * Γ.toSL δ * s') _ r ?_)) (Set.inv_mem_inv.2 q) using 1
    · group
    · rwa [mul_smul, smul_inv_smul, mul_smul, Hs.sl_smul (Γ.toSL δ), ← show unitMat δ = (Γ.toSL δ).toGL from Units.ext rfl, Hs.mem_field_iff.1 fix]
  · rintro rfl; exact n (by simpa using e.symm)

end SteinbergRankThree
