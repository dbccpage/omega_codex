import Gln.GaussianModel.Foundations.Moduli.Tripod.Main
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Swaps
import Gln.GaussianModel.Foundations.Moduli.Integers.Fields
import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Complements
import Gln.GaussianModel.Foundations.Lines.Main

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Galois Places Tripod SmoothCurve
variable {L Φ Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Φ] [Tensor Ω] {c : SmoothCurve L} {x : c.Valued Φ} {y : c.Valued Ω}

variable (Φ) in
theorem exists_exactSwaps : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (_ : SitedFieldEmbedding Φ Ω), (⊤ : SubField Φ).Rich → (⊤ : Class Ω).ExactSwaps := by
  obtain ⟨Ω, _, _, Λ, _⟩ := Nullstellensatz.exists_fUltra (hyperfilter ℕ) fun _ => Φ
  refine ⟨Ω, _, ‹_›, Λ.diagonal, fun rich g R r f ι _ X => ?_⟩
  obtain ⟨Θ, o, k, t⟩ := Nullstellensatz.Correction.exists_swap Λ rich r f X
  have top : packBase Θ = ⊤ := eq_of_le_of_rk_le le_top (by simp [k.rk_base])
  obtain ⟨θ, e, -⟩ := (Limit.carries_iff (G := Θ) (X := (⊤ : Ω.Sub Unit)) (Y := ⊤)).1
    ⟨by simp [k.packs.map_fst, top], k.target, k.functional, k.injective, rfl⟩
  exact ⟨Θ, trivial, o, Limit.carries_iff.2 ⟨θ, e, fun x => by simp [← t, mem_turn, e, ← funext_iff]⟩⟩

namespace SmoothCurve

theorem SamePoint.sameType (h : c.SamePoint x y) : c.SameType y x := fun _ _ _ _ a b => by
  obtain ⟨F, j, h⟩ := h
  rw [← (h a).2, ← (h b).2]; exact j.exc_apply_apply (h a).1 (h b).1

theorem SameType.samePoint [Complete Ω] (h : c.SameType y x) : c.SamePoint x y :=
  SpecZ.exists_emb_of_type (P := c.field) (x.restrict bot_le bot_le le_rfl) (y.restrict bot_le bot_le le_rfl) fun {_ _ X Y} a b => by
    have := h a b
    rwa [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, x.rk_eq a, y.rk_eq a, sub_right_inj] at this

variable (x) in
theorem exists_rich_sameType : ∃ (K : Lin) (_ : Tensor K) (y : c.Valued K), (⊤ : SubField K).Rich ∧ c.SameType y x := by
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := Galois.exists_complete Φ
  obtain ⟨y, same⟩ : ∃ y : c.Valued Ω, c.SameType y x := ⟨_, c.sameType_extend j x⟩
  let N := sInf {N : SubField Ω | ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, c.Alg X → N (y X)}
  have mem ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (a : c.Alg X) : N (y X) := SubField.sInf_apply.2 fun _ h => h a
  have rich : N.Rich := ⟨fun ι _ _ => let ⟨_, p, k⟩ := c.C.ample.packing ι; ⟨_, c.isPacking_value y k p, mem (y.le k)⟩,
    c.swaps_values (fun _ : Unit => y) y (fun _ _ _ _ _ => rfl) (fun _ _ _ k => mem (y.le k)) fun _ h => sInf_le (h ())⟩
  refine ⟨N.lin, inferInstance, (PPoint.ofPEmb N.toLin.toPartialRankEmbedding le_rfl N.toLin.map_perm).comp y (fun _ _ _ k => mem (y.le k)) mem,
    .of_image N.incl (show N.incl.range.Rich from N.range_incl.symm ▸ rich), fun _ _ _ _ a b => (N.toLin.exc_apply_apply (mem a) (mem b)).trans (same a b)⟩

end SmoothCurve

theorem sameLine [Complete Ω] {A A' : Lines.Flags Ω} {q : ℝ} (a : A.IsLine) (a' : A'.IsLine) (p : 0 < q) (g : A.HasGraph (A'.rescale q)) :
    IsomorphicLines A (A'.rescale q) :=
  have := A'.proposition42.rescale p; ⟨g, (A.proposition42.isomorphic · g)⟩

namespace Tripod.Moved

theorem of_sameType (m : Moved c x) (h : c.SameType y x) : Moved c y := ⟨h.isRegular m.1, m.2.imp fun _ => .imp_right h.free⟩

variable [Converges]

theorem exists_isTangent_rich (m : Moved c x) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding Φ Ω) (A : Lines.Flags Ω),
    ((⊤ : SubField Φ).Rich → (⊤ : SubField Ω).Rich) ∧ A.unit = 1 ∧ c.IsTangent (c.extend j x) A :=
  let ⟨_, _, _, j, swaps⟩ := exists_exactSwaps Φ
  let ⟨Ω, _, _, j', A, a, made⟩ := (m.extend j).exists_tangent
  ⟨Ω, _, _, j'.comp j, A, fun r => made.rich (swaps r), made.unit, a⟩

theorem hasTangent (m : Moved c x) : HasTangent c x where
  exists_line :=
    let ⟨_, _, y, r, same⟩ := c.exists_rich_sameType x
    let ⟨Ω, _, _, j, A, rich, a⟩ := (m.of_sameType same).exists_isTangent_rich
    ⟨Ω, _, _, _, A, rich r, ((c.sameType_extend j y).trans same).samePoint, a⟩
  enlarge h := (m.of_sameType h.sameType).exists_isTangent_rich
  rescale h a a' := sameLine a.1 a'.1 (Real.exp_pos _) (((m.of_sameType h.sameType).isTangent_shift a _).1 a').2
  converse h a l g := ((m.of_sameType h.sameType).isTangent_shift a _).2 ⟨l, g⟩

end Tripod.Moved

theorem SmoothCurve.IsRegular.corollary62 [Converges] (r : c.IsRegular x) : HasTangentOfPeriodsNeTop c x where
  tangent h := (Moved.of_ne_top r h).hasTangent
  length := PrimePowers.out c r
  char p h s a := sameLine a.1 a.1 (mod_cast p.pos) (hasChar_of_hasLength (s.sameType.isRegular r) a p (s.sameType.periods ▸ h)).2

variable (c) in
theorem SmoothCurve.theorem4 [Converges] [InfinitelyMany] : CurveModuliProperties c :=
  ⟨inferInstance, fun v => (c.isRegular_place v).corollary62, fun _ r => r.corollary62, InfinitelyMany.out c⟩

end GaussianFoundations.Moduli
