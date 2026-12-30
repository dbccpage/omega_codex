import Gln.GaussianModel.Foundations.Moduli.Tripod.Tangent

noncomputable section
namespace GaussianFoundations.Moduli.SpecZ
open Filter Galois Tripod
open Lines (Flags)
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {I J K : Type} {ι : I → Type} {κ : J → Type} {μ : K → Type}
  [∀ i, Finite (ι i)] [∀ i, Finite (κ i)] [∀ i, Finite (μ i)] {l : Filter I} {l' : Filter J} {l'' : Filter K} {U : ∀ i, Rough Ω (ι i)}
  {V : ∀ i, Rough Ω (κ i)} {W : ∀ i, Rough Ω (μ i)} {q ε : ℝ}

variable (l l' U V) in
structure Tied : Prop where
  packings : (⊤ : SubField Ω).HasPackings
  left : Same l l U U
  right : Same l' l' V V
  same : Same l l' U V

namespace Tied

theorem symm (h : Tied l l' U V) : Tied l' l V U := ⟨h.1, h.right, h.left, h.same.symm⟩

theorem rescale (h : Tied l l' U V) (p : 0 < q) : Tied l l' (fun i => (U i).rescale q) fun i => (V i).rescale q :=
  ⟨h.1, h.left.rescale p, h.right.rescale p, h.same.rescale p⟩

theorem swap (h : Tied l l' U fun i => (V i).rescale q) (p : 0 < q) : Tied l' l V fun i => (U i).rescale q⁻¹ := by
  simpa [p.ne'] using (h.rescale (inv_pos.2 p)).symm

variable [Tripod.Theory]

theorem trans [l'.NeBot] (h : Tied l l' U V) (k : Tied l' l'' V W) : Tied l l'' U W :=
  ⟨h.1, h.left, k.right, .trans h.1 h.left h.right k.right h.same k.same⟩

theorem map (h : Tied l l' U V) (j : SitedFieldEmbedding Ω Ω') : Tied l l' (fun i => (U i).map (j ·)) fun i => (V i).map (j ·) :=
  ⟨(h.1.image j).mono le_top, (Same.map_iff j).2 h.left, (Same.map_iff j).2 h.right, (Same.map_iff j).2 h.same⟩

theorem exists_line [l.NeBot] (h : Tied l l' U V) : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (A : Flags Ω'),
    A.IsLine ∧ Tied l atTop (fun i => (U i).map (j ·)) (truncate A) := by
  obtain ⟨Ω', _, _, j, A, a, -, k⟩ := Tripod.HasLimits.out l U h.1 h.left
  replace h := h.map j
  exact ⟨Ω', _, _, j, A, a, h.1, h.left, cauchy_truncate A, .symm <| .of_frequently h.1 (cauchy_truncate A) h.left fun ε p n =>
    (n.curry.and (k ε p)).exists.elim fun _ m => (m.1.and m.2).exists.elim fun _ m => m.1 m.2.symm⟩

theorem exists_rescale [l.NeBot] [l'.NeBot] {p m n : ℕ} (prime : p.Prime) (a : 1 < (p : ℝ) ^ m) (b : 1 < (p : ℝ) ^ n)
    (h : Tied l l U fun i => (U i).rescale (p ^ m)) (k : Tied l' l' V fun i => (V i).rescale (p ^ n)) :
    ∃ q > 0, Tied l l' U fun i => (V i).rescale q := by
  obtain ⟨_, _, _, j, A, line, u⟩ := h.exists_line
  obtain ⟨Φ, _, _, j', B, _, v⟩ := (k.map j).exists_line
  have := ((Lines.Theory.out _).isLine_map j').2 line
  replace u : Tied l atTop (fun i => ((U i).map (j ·)).map (j' ·)) (truncate (A.map j')) := funext (Truncations.map j' A) ▸ u.map j'
  have char (A : Flags Φ) [A.IsLine] {n : ℕ} (a : 1 < (p : ℝ) ^ n) (h : Tied atTop atTop (truncate A) fun F => (truncate A F).rescale (p ^ n)) :
      A.HasChar p := by
    obtain ⟨p', n', c, e⟩ := (Lines.Theory.out Φ).period a ((hasGraph_rescale_iff (one_pos.trans a)).2 h.same)
    rwa [prime_eq prime c.1 a e]
  obtain ⟨q, pos, g⟩ := (Lines.Theory.out Φ).same (char (A.map j') a (u.symm.trans (((h.map j).map j').trans (u.rescale (one_pos.trans a)))))
    (char B b (v.symm.trans (((k.map j).map j').trans (v.rescale (one_pos.trans b)))))
  exact ⟨q, pos, h.1, h.left, k.left.rescale pos, (Same.map_iff j).1 <| (Same.map_iff j').1
    (u.trans (.trans ⟨u.1, u.right, v.right.rescale pos, (hasGraph_rescale_iff pos).1 g⟩ (v.rescale pos).symm)).same⟩

theorem exists_close (p : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃I J α β : Type⦄ ⦃ι : I → Type⦄ ⦃κ : J → Type⦄ [∀ i, Finite (ι i)]
    [∀ i, Finite (κ i)] [Finite α] [Finite β] ⦃l : Filter I⦄ ⦃l' : Filter J⦄ [l.NeBot] [l'.NeBot] ⦃U : ∀ i, Rough Ω (ι i)⦄ ⦃V : ∀ i, Rough Ω (κ i)⦄
    ⦃X : Rough Ω α⦄ ⦃Y : Rough Ω β⦄, Tied l l' U V → X.Close δ X → Y.Close δ Y → (∀ᶠ i in l, X.Close δ (U i)) → (∀ᶠ i in l', Y.Close δ (V i)) →
      X.Close ε Y := by
  obtain ⟨δ, d, outer⟩ := Transitive.out ε p
  obtain ⟨η, e, inner⟩ := Transitive.out δ d
  have m := lt_min d e
  refine ⟨_, m, fun Ω _ _ I J α β ι κ _ _ _ _ l l' _ _ U V X Y h x y a b => ?_⟩
  obtain ⟨i, c, ⟨a, u⟩, b, v⟩ := ((h.same η e).and ((a.and (h.left.self e)).prod_mk (b.and (h.right.self m)))).exists
  exact outer _ _ _ _ _ _ _ h.1 (x.mono m inf_le_left) (v.mono m inf_le_left) (y.mono m inf_le_left)
    (inner _ _ _ _ _ _ _ h.1 (x.mono m inf_le_right) u (v.mono m inf_le_right) (a.mono m inf_le_right) c) (b.mono m inf_le_left).symm

end Tied
end GaussianFoundations.Moduli.SpecZ
