import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Volume
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeMean

namespace SteinbergForms

open NumberField Filter Topology MeasureTheory Function
open scoped MatrixGroups Pointwise

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

instance Full.noncompactSpace : NoncompactSpace (Full B) := ⟨fun h =>
  Set.infinite_of_injective_forall_mem (algebraMap F B).injective (by simp) (Full.finite h)⟩

theorem Full.minkowski : ∃ C : Set (Full B), IsCompact C ∧
    ∀ f : Full B →+ Full B, Continuous f → (∀ s, volume (f '' s) = volume s) → ∃ δ : Bˣ, Alg.of FullAdeleRing δ.1 ∈ f '' C := by
  obtain ⟨C, c, k⟩ := cocompact_add (B := B)
  have := Cyclic.countable B
  obtain ⟨S, -, s, l⟩ := isOpen_univ.exists_lt_isCompact (μ := (volume : Measure (Full B))) (r := volume C) (by simpa using c.measure_lt_top)
  refine ⟨S + -S, s.add s.neg, fun f t v => ?_⟩
  by_contra! no
  let P (a : B) := C ∩ (-Alg.of FullAdeleRing a + ·) ⁻¹' (f '' S)
  have d : Pairwise (Disjoint on P) := fun a b ne => Set.disjoint_left.2 fun u ⟨_, x, p, e⟩ ⟨_, y, q, e'⟩ =>
    no (.mk0 (-a + b) fun e => ne (neg_add_eq_zero.1 e))
      ⟨x + -y, Set.add_mem_add p (Set.neg_mem_neg.2 q), by simp only [map_add, map_neg, e, e', Units.val_mk0]; abel⟩
  refine l.not_ge ?_
  calc volume S ≤ volume (⋃ a : B, (Alg.of FullAdeleRing a + ·) ⁻¹' P a) := (v S).ge.trans <| measure_mono fun u m =>
        Set.mem_iUnion.2 ((k u).imp fun a p => ⟨p, by rwa [Set.mem_preimage, neg_add_cancel_left]⟩)
    _ ≤ ∑' a, volume (P a) := (measure_iUnion_le _).trans_eq (tsum_congr fun _ => measure_preimage_add ..)
    _ = volume (⋃ a, P a) := (measure_iUnion d fun _ => c.measurableSet.inter (measurable_const_add _ (s.image t).measurableSet)).symm
    _ ≤ _ := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)

theorem Full.cocompact_units : ∃ C : Set (Full B)ˣ, IsCompact C ∧ ∀ h, modulus h = 1 → ∃ δ, Alg.unitOf FullAdeleRing δ * h ∈ C := by
  obtain ⟨X, x, k⟩ := minkowski (B := B)
  have f := (Full.finite (x.mul x)).preimage Units.val_injective.injOn
  refine ⟨_, isCompact_units_inv x (x.mul (f.image fun a => (Alg.unitOf FullAdeleRing a)⁻¹.1).isCompact), fun h e => ?_⟩
  obtain ⟨a, u, m, (i : u * h⁻¹.1 = _)⟩ := k (.mulRight h⁻¹.1) (continuous_mul_const _) fun s => (Addr.volume_mul_right h⁻¹ s).trans (by simp [e])
  obtain ⟨b, v, m', (j : h.1 * v = _)⟩ := k (.mulLeft h.1) (continuous_const_mul _) fun s => (Addr.volume_mul_left h s).trans (by simp [e])
  exact ⟨a, by simpa [← i], (h⁻¹ * Alg.unitOf FullAdeleRing b).1, by simpa [← j], _, ⟨a * b, ⟨u, m, v, m', by simp [← i, ← j, mul_assoc]⟩, rfl⟩,
    by simp [mul_assoc, -val_unitAddr]⟩

instance Full.isLattice : IsLattice (NormOneGroup.of (B := B) FullAdeleRing) where
  injective _ _ e := Subtype.ext (Units.ext ((Alg.of (B := B) FullAdeleRing).injective (congrArg (·.1.1) e)))
  finite h := ((Full.finite (h.image (Units.continuous_val.comp continuous_subtype_val))).preimage
    (Units.val_injective.comp Subtype.val_injective).injOn).subset fun _ m => ⟨_, m, rfl⟩
  cocompact := by
    obtain ⟨C, c, k⟩ := cocompact_units (B := B)
    let r (a : F) := (invFun (fun δ : Bˣ => baseReducedNorm δ.1) a)⁻¹
    have f := (FullAdeleRing.finite (c.image (continuous_reducedNorm₃.comp Units.continuous_val))).image r
    refine ⟨_, isClosed_G.isClosedEmbedding_subtypeVal.isCompact_preimage ((f.image (Alg.unitOf FullAdeleRing)).isCompact.mul c), fun g => ?_⟩
    obtain ⟨δ, p⟩ := k g (by simp)
    have m : r (baseReducedNorm δ.1) * δ ∈ Gamma B := by
      rw [Gamma, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact Units.ext (invFun_eq (f := fun δ : Bˣ => baseReducedNorm δ.1) ⟨δ, rfl⟩)
    exact ⟨⟨_, m⟩, _, ⟨_, ⟨baseReducedNorm δ.1, ⟨_, p, by simp⟩, rfl⟩, rfl⟩, _, p, by simp [mul_assoc]⟩

class IsArith {X : Type} [Group X] [TopologicalSpace X] (d : Gamma B →* X) : Prop where
  exists_equiv : ∃ e : NormOneGroup B FullAdeleRing ≃ₜ* X, ∀ γ, e (NormOneGroup.of FullAdeleRing γ) = d γ

instance : IsArith (NormOneGroup.of (B := B) FullAdeleRing) := ⟨.refl _, fun _ => rfl⟩

instance {X : Type} [Group X] [TopologicalSpace X] (d : Gamma B →* X) [a : IsArith d] : IsLattice d := a.exists_equiv.elim fun e h => .map _ e h

end SteinbergForms
