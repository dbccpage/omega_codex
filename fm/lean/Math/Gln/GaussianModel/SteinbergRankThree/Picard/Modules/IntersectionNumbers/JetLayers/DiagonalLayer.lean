import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.JetLayers.ThinLayer
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

namespace SteinbergRankThree.Picard.Modules.Layers

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset MeasureTheory

variable {G : HaarGroup} {B C E α : Profile G}

theorem area_lt_add (B : Profile G) (z : C ≠ 0) : B.area < (B + C).area := by
  refine (lt_add_of_pos_right _ (Divisor.area_pos.2 z)).trans_le ?_
  rw [Divisor.area, Divisor.area, ← integral_add B.integrable_sq C.integrable_sq]
  refine integral_mono (B.integrable_sq.add C.integrable_sq) (B + C).integrable_sq fun g => ?_
  simp only [Divisor.add_apply]; nlinarith [mul_nonneg (B.nonneg g) (C.nonneg g)]

theorem layer_induction {p : Profile G → Prop} (a : p 0)
    (h : ∀ᶠ α : Profile G in thin G, ∀ u ∈ tsupport E, ∀ B C, B ≤ C → C ≤ B + α.about u → C ≤ E → B.area < C.area → p B → p C) : p E := by
  obtain ⟨n, α, u, k, e⟩ := E.exists_cells (h.and thin_ne_zero)
  suffices ∀ s : Finset (Fin n), p (∑ i ∈ s, (α i).about (u i)) from e ▸ this _
  refine Finset.cons_induction (by simpa) fun i s m ih => ?_
  have l := (sum_le_sum_of_subset (f := fun i => (α i).about (u i)) (s.cons i m).subset_univ).trans e.le
  rw [sum_cons, add_comm] at l ⊢
  refine (k i).1.1 _ (subset_tsupport _ (k i).2.ne') _ _ le_self_add le_rfl l (area_lt_add _ ?_) ih
  rw [← Divisor.area_pos, Divisor.area_about]; exact Divisor.area_pos.2 (k i).1.2

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T q : Frame Ω G P} {N A D J J' X Y : Ω.Sub Unit} {M : Sys Ω} {ε η Λ : ℝ}

theorem excess_mark_sup_eq_mul (f : S.Fits q α) (x : On q.sitesᶜ X) (y : On q.sitesᶜ Y) :
    exc (q.mark v.pt α X) (q.K v.pt α ⊔ Y) = q.unit * α.area * exc X Y := by
  rw [← S.excess_mark₂ f v.pt x y, q.excess_mark_right _ _ (q.mark_le ..), Lin.Sub.pow_unit, sup_comm]

theorem raw_le_diagonal_layer {R : Set Site} {Z : Ω.Sub Unit} (f : S.Fits q α) (r : q.sites ⊆ R) (cd : v.const D) (cn : v.const N) (cz : v.const Z)
    (cm : v.const M.source) (l : 0 ≤ Λ) (dz : D ≤ Z) (jj : J ≤ J') (xj : X ≤ J') (x : On q.sitesᶜ X) (y : On q.sitesᶜ Y) (j : On q.sitesᶜ J)
    (od : On R D) (oy : On R Y) (n : On Rᶜ N) (a : On Rᶜ A) (h : dist (D ⊔ q.K v.pt α) (q.mark v.pt α X) ≤ η) :
    (sys (Z ⊓ N) (q.K v.pt α ⊔ J') * M).raw v.const Λ + (sys N A * M).raw v.const Λ * (q.unit * α.area * exc X Y) ≤
      (sys (Z ⊓ N) (q.K v.pt α ⊔ J) * M).raw v.const Λ + Λ * M.rank * (3 * η + q.unit * α.area * exc (J ⊓ X) (Y ⊔ A)) := by
  have z := M.rank_nonneg
  have d₁ : exc D (q.mark v.pt α X) ≤ η := (excess_mono₃ le_sup_left le_rfl).trans ((excess_le_dist₂ ..).trans h)
  have d₂ : exc (q.mark v.pt α X) (D ⊔ q.K v.pt α) ≤ η := (excess_le_dist₂ ..).trans (by rwa [dist_comm])
  have e₁ : exc D (q.K v.pt α ⊔ J') ≤ η := by
    refine (excess_mono₃ le_rfl ?_).trans d₁
    rw [Frame.mark, Lin.Sub.pow_unit]; exact sup_le_sup_left (inf_le_left.trans xj) _
  have e₂ : exc (D ⊓ N ⊓ (q.K v.pt α ⊔ J)) (q.K v.pt α ⊔ Y ⊔ A) ≤ η + q.unit * α.area * exc (J ⊓ X) (Y ⊔ A) := by
    have e : q.mark v.pt α (J ⊓ X) = q.mark v.pt α X ⊓ (q.K v.pt α ⊔ J) := by
      rw [Frame.mark_inf _ _ j x, q.mark_eq (A := J), inf_assoc, inf_of_le_right (a := q.space.pow _) (q.mark_le v.pt α), Lin.Sub.pow_unit,
        inf_comm, sup_comm]
    rw [← excess_mark_sup_eq_mul v f (Class.inf _ j x) (Class.sup _ y (On.mono a (Set.compl_subset_compl.2 r))), sup_assoc]
    refine (excess_triangle₄ _ (q.mark v.pt α (J ⊓ X)) _).trans (add_le_add ?_ le_rfl)
    grw [e, excess_inf_inf, excess_self₃, add_zero, inf_le_left, d₁]
  have e₃ : q.unit * α.area * exc X Y ≤ η + exc D (q.K v.pt α ⊔ Y) := by
    grw [← excess_mark_sup_eq_mul v f x y, excess_triangle₄ _ (D ⊔ q.K v.pt α), d₂, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left (a := q.K v.pt α)), add_zero]
  have h₁ := Sys.mul_add_quot (Class.inf _ cd cn) l (inf_le_inf_right N dz) (q.K v.pt α ⊔ J) M
  have h₂ := Sys.mul_le_quot_add l (Class.inf _ cz cn) cm (q.K v.pt α ⊔ J') D
  have h₃ := Sys.unnormalizedHull_mul_mono (k := v.const) l (le_refl (Z ⊓ N)) (sup_le_sup (sup_le_sup_left jj (q.K v.pt α)) (inf_le_left : D ⊓ N ≤ D)) M
  have h₄ := Sys.mul_le_add_inf (Class.inf _ cd cn) cm l (q.K v.pt α ⊔ Y ⊔ A) (q.K v.pt α ⊔ J)
  have c : v.const (sys N A * M).source := Sys.source_mem_mul (Sys.source_mem_sys.2 cn) cm
  have h₅ := Sys.unnormalizedHull_le_mul (Y := sys D (q.K v.pt α ⊔ Y)) v.rich c (Sys.source_mem_sys.2 cd) l
  rw [mul_comm (sys N A * M), ← mul_assoc, sys_mul od (Class.sup _ (On.mono (q.on_K ..) r) oy) n a, Sys.rank_sys] at h₅
  have h₆ : (sys N A * M).raw v.const Λ ≤ Λ * M.rank := by
    grw [Sys.raw_le_mul_rank c l, Sys.rank_mul, (sys N A).rank_le_size, Sys.size_le_one, one_mul]
  grw [e₁] at h₂
  grw [e₂] at h₄
  linarith [mul_le_mul_of_nonneg_left e₃ (Sys.unnormalised_nonneg (X := sys N A * M) (k := v.const) l), mul_le_mul_of_nonneg_right h₆ (dist_nonneg.trans h)]

variable [IsRich Ω]

theorem area_mul_le_raw_diagonal_layer (m : T ∈ v.frames) (m' : q ∈ v.frames) (f : S.Fits T E) (f' : S.Fits q E) (d : Disjoint q.sites T.sites) (cn : v.const N)
    (ca : v.field A) (n : On (q.sites ∪ T.sites)ᶜ N) (a : On (q.sites ∪ T.sites)ᶜ A) (e : 0 < ε) :
    ∀ᶠ α : Profile G in thin G, ∀ M : Sys Ω, v.const M.source → ∀ Λ ≥ 0, ∀ c, (∀ g ∈ tsupport E, c ≤ (sys N (v.act g A) * M).raw v.const Λ) →
      (c - ε * (Λ * M.rank)) * (q.unit * α.area * (T.unit * E.area)) ≤
        (sys (q.space ⊓ T.space ⊓ N) (q.K v.pt α ⊔ v.jets T E A) * M).raw v.const Λ := by
  have b : v.dom T A := ⟨ca, On.mono a (Set.compl_subset_compl.2 Set.subset_union_right)⟩
  refine layer_induction (p := fun B => ∀ᶠ α : Profile G in thin G, ∀ M : Sys Ω, v.const M.source → ∀ Λ ≥ 0, ∀ c,
    (∀ g ∈ tsupport E, c ≤ (sys N (v.act g A) * M).raw v.const Λ) → (c - ε * (Λ * M.rank)) * (q.unit * α.area * (T.unit * B.area)) ≤
      (sys (q.space ⊓ T.space ⊓ N) (q.K v.pt α ⊔ v.jets T B A) * M).raw v.const Λ)
    (.of_forall fun _ _ _ _ l _ _ => by simpa using Sys.unnormalised_nonneg l) ?_
  filter_upwards [eventually_thin_excess_jets_le v m b (half_pos e)] with β k u s B C bc cb ce lt ih
  replace k := k u B C (f.mono ce) bc cb
  have fb := f.mono (bc.trans ce)
  have fb' := f'.mono (bc.trans ce)
  have := q.unit_pos
  have := T.unit_pos
  have := sub_pos.2 lt
  filter_upwards [ih, S.thin_fits f'.mem,
    (v.spans_K m' m d fb' fb).thin_dist m' (ε := ε / 6 * q.unit * (T.unit * (C.area - B.area))) (by positivity)] with α ih fa t M cm Λ l c h
  simp only [Lin.Sub.pow_unit] at k t
  have o ψ : On q.sitesᶜ (T.K v.pt ψ) := On.compl (T.on_K ..) d
  have w := raw_le_diagonal_layer v fa Set.subset_union_left (v.const_D m' m d fb' fb) cn (Class.inf _ (v.const_space m') (v.const_space m)) cm l (q.D_le T B)
    (le_sup_left.trans (v.jets_of_le m (f.mono ce) b bc).ge) (by simpa using v.K_le_jets T B A) (o B) (o C)
    (On.mono (v.on_jets m (f.mono ce) b a) (Set.union_subset d.subset_compl_left (Set.compl_subset_compl.2 Set.subset_union_left)))
    (q.on_D T B) (On.inr (T.on_K ..)) n (Jets.on_emb (v.act u) ca a) t
  have := M.rank_nonneg
  have := α.area_nonneg
  have l : 0 ≤ Λ := l
  grw [k, S.excess_kernel_kernel (f.mono ce) _ bc, ← h u s] at w
  linarith [ih M cm Λ l c h]

end SteinbergRankThree.Picard.Modules.Layers
