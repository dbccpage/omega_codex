import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.JetLayers.DiagonalLayer

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T q : Frame Ω G P} {E : Profile G} {N A : Ω.Sub Unit} {ε : ℝ}

theorem thin_le_hull_jets (m : T ∈ v.frames) (m' : q ∈ v.frames) (f : S.Fits T E) (f' : S.Fits q E) (z : E ≠ 0) (x : (sys N A).Over v.const v.field)
    (n : On T.sitesᶜ N) (a : On T.sitesᶜ A) (e : 0 < ε) : ∀ᶠ α in thin G, ∀ M : Sys Ω, M.Over v.const v.field → ∀ Λ ≥ 0, ∀ c,
      (∀ g ∈ tsupport E, c ≤ (M * moved v g (sys N A)).hull v.const Λ) →
        c - ε * Λ ≤ (M * (v.pad q α * sys (T.space ⊓ N) (v.jets T E A))).hull v.const Λ := by
  obtain ⟨cn, ca, p⟩ := Sys.over_sys.1 x
  obtain ⟨R, r, n', a'⟩ := Sys.exists_sites N A
  wlog d : Disjoint q.sites (T.sites ∪ R) generalizing q
  · obtain ⟨g, d, -⟩ := Frame.exists_moves (T.countable.union r) fun _ : Unit => q
    simpa only [v.pad_move] using this (v.move_mem m' (g ())) (f'.move _) (d ())
  obtain ⟨d, d'⟩ := Set.disjoint_union_right.1 d
  have o {X : Ω.Sub Unit} (t : On T.sitesᶜ X) (r : On R X) : On (q.sites ∪ T.sites)ᶜ X := Set.compl_union .. ▸ On.inter (On.compl r d') t
  have b : v.dom T A := ⟨ca, a⟩
  have j : exc (T.space ⊓ N) (v.jets T E A) = T.unit * E.area * exc N A := by
    rw [← v.excess_jets_jets m f (v.dom_const cn n) b, v.jets_const m f cn n, Frame.mark, exc, exc, sup_right_comm,
      sup_of_le_right (v.K_le_jets T E A), Lin.Sub.pow_unit, sup_comm, inf_comm]
  filter_upwards [Layers.area_mul_le_raw_diagonal_layer v m m' f f' d cn ca (o n n') (o a a') (mul_pos e p), S.thin_fits f'.mem, thin_ne_zero] with α k fa za M y Λ l c h
  replace k := k M y.source Λ l (c * (exc N A * M.rank)) fun g s => by
    have h := h g s
    rw [moved, Sys.map_sys _ (v.const_le cn) ca, mul_comm] at h
    change c ≤ (sys (v.act g N) (v.act g A) * M).hull v.const Λ at h
    rwa [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, PartialRankEmbedding.exc_apply_apply _ (v.const_le cn) ca, le_div_iff₀ (mul_pos p y.pos), v.act_const g cn] at h
  have := Divisor.area_pos.2 z
  have := Divisor.area_pos.2 za
  have := q.unit_pos
  have := T.unit_pos
  have := y.pos
  rw [Sys.hull_eq_div, Surface.Var.pad, Sys.rank_mul, Sys.rank_mul, Sys.rank_sys, Sys.rank_sys, j, S.exc_K fa, le_div_iff₀ (by positivity), mul_comm M,
    sys_mul_of_disjoint (Set.disjoint_union_right.2 ⟨d, d'⟩) q.on_space (q.on_K ..) (Class.inf _ (On.inl T.on_space) (On.inr n')) (v.on_jets m f b a'),
    ← inf_assoc]
  linarith

end SteinbergRankThree.Picard.Modules
