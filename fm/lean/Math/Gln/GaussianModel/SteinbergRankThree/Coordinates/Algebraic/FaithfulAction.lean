import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.GenericPointsDense

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

variable [Datum] {σ : Scale} {K K' M : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor K'] [Complete K'] [IsRich K'] [Tensor M] {P' : Type}
  [MulAction 𝔾 P'] {S : Surface K 𝔾 Lam.Point} {S' : Surface K' 𝔾 P'} {e : S.Ext S'} {v : S'.Var} {p : Pattern M} {Q : Set (Reader M)} {j : SitedFieldEmbedding M K}

theorem generic_inf_neBot (f : Lam.frames K ⊆ S.frames) (L : Lam.Label K Hs Γ G) (g : G) : (generic Hs ⊓ S.generic.comap (Lam.place g)).NeBot := by
  refine inf_neBot_iff.2 fun s m t ⟨t', n, l⟩ => ?_
  obtain ⟨z, -⟩ := exists_vertex
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has z).exists
  obtain ⟨y, -, -, r, p, d⟩ := mem_generic.1 m 𝕜 z k 1 one_pos
  obtain ⟨_, ⟨x, a, rfl⟩, b⟩ := ((frequently_place f L g y p).and_eventually n).exists
  exact ⟨x, d a, l b⟩

theorem eq_one_of_scalar {g : G} {a : E} (h : g.1.1 = addr (algebraMap E D a)) : g = 1 := by
  have c : a ^ 3 = 1 := (algebraMap E Scal).injective (by simpa [h] using G.reducedNorm₂ g)
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace E) := inferInstance
  have f := NumberField.InfinitePlace.embedding_of_isReal (NumberField.IsTotallyReal.isReal w)
  obtain rfl : a = 1 := f.injective ((by decide : Odd 3).strictMono_pow.injective (by simpa using congr(f $c)))
  exact Subtype.ext (Units.ext (by simpa using h))

variable (h : Presents S) (f : Lam.frames K ⊆ S.frames) (L : Lam.Label K Hs Γ G) (u : e.Under v) (r : p.ReadBy Q) (b : (p.map j).Basic)
include h f L u r b

theorem Presents.exists_value_ne {g : Addrˣ} (n : ∀ a : E, g.1 ≠ addr (algebraMap E D a)) :
    ∃ q ∈ Q, ∃ k, e.value v (((q.map j).translate k).translate g).atPoint ≠ e.value v ((q.map j).translate k).atPoint := by
  have := generic_inf_neBot f L 1
  obtain ⟨q, m, k, t⟩ := r.exists_coord b (g := 1) (g' := g) (by simpa using n) (generic Hs ⊓ S.generic.comap (Lam.place 1)) inf_le_left
  refine ⟨q, m, k, fun i => t (.mono_left ?_ inf_le_right)⟩
  simpa [i, Function.comp_def, Reader.coord] using
    ((h.hasValue u ((q.map j).translate k)).tendsto_dist (h.hasValue u (((q.map j).translate k).translate g))).comp (tendsto_comap (f := Lam.place 1))

theorem Presents.exists_act_ne {g : G} (n : g ≠ 1) :
    ∃ q ∈ Q, ∃ k, v.act (G.toGt g) (e.value v ((q.map j).translate k).atPoint) ≠ e.value v ((q.map j).translate k).atPoint := by
  simp only [h.act_value u]
  exact h.exists_value_ne f L u r b fun _ i => n (inv_eq_one.1 (eq_one_of_scalar (g := g⁻¹) i))

end SteinbergRankThree.Coordinates
