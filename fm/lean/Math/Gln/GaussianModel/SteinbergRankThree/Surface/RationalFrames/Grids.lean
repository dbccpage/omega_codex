import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' I J : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {c : I → P}

variable (S) in
def HasGrids (c : I → P) : Prop := ∀ ψ : Profile G, tsupport ψ ⊆ S.nhd → ∃ δ > 0, ∃ w, ∀ t > 0, ∀ T ∈ S.frames, t * w ≤ T.width →
  ∃ (n : ℕ) (x : Fin n → I), δ * (T.width / t) ^ 2 ≤ n ∧ T.unit * (n * (t • ψ).area) ≤ exc T.space (univ.inf fun j => T.K (c (x j)) (t • ψ))

theorem HasGrids.of_comp (f : J → I) (h : S.HasGrids (c ∘ f)) : S.HasGrids c := fun ψ s =>
  have ⟨δ, p, w, k⟩ := h ψ s; ⟨δ, p, w, fun t q T m l => have ⟨n, x, a⟩ := k t q T m l; ⟨n, f ∘ x, a⟩⟩

theorem HasGrids.full [IsRich Ω] (h : S.HasGrids c) : S.full.HasGrids c := fun ψ s => by
  obtain ⟨δ, p, w, k⟩ := h ψ s
  refine ⟨δ, p, w, fun t q U ⟨T, m, h⟩ l => ?_⟩
  obtain ⟨n, x, a, b⟩ := k t q T m (l.trans_eq h.width)
  refine ⟨n, x, h.width ▸ a, ?_⟩
  rwa [← le_div_iff₀' U.unit_pos, h.excess_div_unit_eq_of_isCopy₂ (.finsetInf fun j _ => .K ⟨(), rfl, rfl⟩ (c (x j)) (t • ψ)), le_div_iff₀' T.unit_pos]

theorem Ext.hasGrids (e : S.Ext S') (f : S'.frames = e.frame '' S.frames) (h : S.HasGrids c) : S'.HasGrids (e.pt ∘ c) := fun ψ s => by
  obtain ⟨δ, p, w, k⟩ := h ψ (e.nhd_eq ▸ s)
  refine ⟨δ, p, w, fun t q => f ▸ Set.forall_mem_image.2 fun T m => ?_⟩
  simpa only [Function.comp, e.width_eq m, e.unit_eq m, e.space_eq m, e.K_eq m, ← Hom.map_finsetInf, Emb.excess_hom_eq] using k t q T m

end SteinbergRankThree.Surface
