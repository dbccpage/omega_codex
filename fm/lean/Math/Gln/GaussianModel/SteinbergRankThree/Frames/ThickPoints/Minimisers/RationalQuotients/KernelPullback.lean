import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.RationalQuotients.ErrorDistribution
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.NarrowProduct
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.ConstantMaps

namespace SteinbergRankThree.Surface.Var.IsNarrow
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass _root_.SteinbergRankThree.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {ψ β : Profile G} {U X : Set Site} {A C N Q J C₀ K Y Δ : Ω.Sub Unit} {D σ : ℝ → Ω.Sub Unit} {η : ℝ}

theorem _root_.SteinbergRankThree.Count.rises_floor (v : S.Var) (ψ : Profile G) (w : ℝ) (J) : Monotone fun τ => v.floor (τ * (ψ.area / w ^ 2)) J :=
  fun _ _ l => v.floor_mono le_rfl (mul_le_mul_of_nonneg_right l (div_nonneg ψ.area_nonneg (sq_nonneg w)))

theorem _root_.SteinbergRankThree.Count.le_share {B} (f : S.Fits T β) (p : 0 ≤ η) (sub : T.sites ⊆ X) (oQ : On (X \ T.sites) Q) (oA : On Xᶜ A) (o₀ : On Xᶜ C₀)
    (size : rk C₀ ≤ exc ⊤ A) (gen : exc ⊤ (C₀ ⊔ A) ≤ η * exc ⊤ A) (l : B ≤ T.space ⊓ (Q ⊓ C₀))
    (large : exc (T.space ⊓ (Q ⊓ C₀)) B ≤ 3 * η * (rk T.space * rk (Q ⊓ C₀)))
    (a : (1 - η) * (T.unit * β.area * rk (Q ⊓ C₀)) ≤ β.area / T.width ^ 2 * exc (T.space ⊓ (Q ⊓ C₀)) B + exc B (T.K v.pt β)) :
    (1 - 5 * η) * (T.unit * β.area * rk Q * exc ⊤ A) ≤ exc B (T.K v.pt β ⊔ A) := by
  have o : On T.sitesᶜ (Q ⊓ C₀) := by sites
  have o' : On Xᶜᶜ Q := by sites
  have r : rk (Q ⊓ C₀) = rk C₀ * rk Q := by simpa [inf_comm] using excess_inf_eq_mul_rk₂ o₀ (Class.bot _) o'
  have s := excess_sub_mono l (le_sup_left (a := T.K v.pt β) (b := A))
  rw [excess_inf_eq_mul_rk₂ T.on_space (T.on_K ..) o, Maass.excess_inf_sup_of_on_compl₂ T.on_space (T.on_K ..) o (by sites), S.exc_K f, r, inf_comm Q, excess_inf_eq_mul_rk₂ o₀ oA o'] at s
  rw [excess_sup_right_eq_sub₂ le_top] at gen
  have := β.area_nonneg; have := rk_nonneg Q; have := T.unit_pos; have := T.width_pos
  grw [large, T.rk_space, r, show β.area / T.width ^ 2 * (3 * η * (T.unit * T.width ^ 2 * (rk C₀ * rk Q))) =
    3 * η * (T.unit * β.area * rk Q * rk C₀) by field_simp] at a
  linear_combination a + s + T.unit * β.area * rk Q * gen + 4 * η * (T.unit * β.area * rk Q) * size

variable (h : v.IsNarrow (η ^ 2) T ψ β U C N D) (e : S.IsCell ψ) (q : v.const Q) (oC : On U C) (oQ : On (X \ T.sites) Q) (d : Disjoint X U)
include h e q oC oQ d

theorem integral_floor_le (w : ψ.area ≤ T.width ^ 2) : ∫ τ in 0..1, exc (D τ ⊓ Q) (v.floor (τ * (ψ.area / T.width ^ 2)) J) ≤
    T.width ^ 2 / ψ.area * exc (T.space ⊓ (T.K v.pt β ⊔ C) ⊓ Q) J := by
  have := e.pos; have := h.mono; have := T.on_space; have := T.on_K v.pt β
  grw [← v.integral_excess_floor_floor_le, ← integral_div_le ((one_le_div e.pos).2 w) (v.monotone_floor _) (v.monotone_floor _)]
  simp only [div_div_eq_mul_div, mul_div_assoc]
  refine integral_le (fun τ => excess_mono₃ ?_ le_rfl) (by rises) (rises_floor ..) (rises_floor ..) (rises_floor ..)
  rcases lt_or_ge (τ * (ψ.area / T.width ^ 2)) 1 with l | l
  · rw [v.floor_inf q (by sites) l]; exact inf_le_inf_right _ (h.le_floor τ)
  simp [v.floor_of_one_le l]

variable (m : T ∈ v.frames) (c : v.field C) (j : v.field J)
include m c j

theorem integral_shade_le : ∫ τ in 0..1, exc (D τ ⊓ Q) (v.shade ψ τ J) ≤
    exc (T.space ⊓ (T.K v.pt β ⊔ C) ⊓ Q) J + η ^ 2 * (T.unit * β.area * exc ⊤ C) * rk Q := by
  have a : v.field (T.space ⊓ (T.K v.pt β ⊔ C)) := Class.inf _ (v.const_le (v.const_space m)) (Class.sup _ (v.field_K m β) c)
  have o : On (T.sites ∪ U) (T.space ⊓ (T.K v.pt β ⊔ C)) := by sites [T.on_space, T.on_K v.pt β]
  have o' : On (T.sites ∪ U)ᶜ Q := by sites
  have b := v.field.inf a (v.const_le q); have := rk_nonneg Q
  grw [← h.shade, ← v.integral_excess_shade_shade_le e b j]
  generalize T.space ⊓ (T.K v.pt β ⊔ C) = A at *
  have := h.mono; have := v.monotone_shade e a; have := v.monotone_shade e b; have := v.monotone_shade e j
  refine integral_le_add fun τ => ?_
  rw [← excess_inf_eq_mul_rk₂ (h.on τ) (v.on_shade e a o τ) o', add_comm]
  refine (excess_triangle₄ _ (v.shade ψ τ (A ⊓ Q)) _).trans (add_le_add ?_ le_rfl)
  rcases lt_or_ge τ 1 with l | l
  · have := v.shade_inf_pow e a q ⟨_, o, o'⟩ l
    rw [pow_unit] at this
    grw [this, excess_inf_le₂, excess_eq_zero₂.2 inf_le_right, add_zero]
  exact excess_mono₃ le_rfl (by simp [v.shade_of_one_le e b l])

variable (w : ψ.area ≤ T.width ^ 2) (b : β ≠ 0) (p : 0 < η) (one : η ≤ 1) (u : (X ∪ U).Countable) (sub : T.sites ⊆ X) (pos : 0 < exc ⊤ C)
  (oJ : On (X ∪ U) J) (near : exc (T.space ⊓ (T.K v.pt β ⊔ C) ⊓ Q) J ≤ η ^ 2 * (T.unit * β.area * exc ⊤ C) * rk Q) (c₀ : v.const C₀)
  (o₀ : On (X ∪ U)ᶜ C₀)
include w b p one u sub pos oJ near c₀ o₀

theorem exists_large (oK : On Uᶜ K) : ∃ B ≤ T.space ⊓ (Q ⊓ C₀), v.const B ∧ On Uᶜ B ∧
    exc (T.space ⊓ (Q ⊓ C₀)) B ≤ 3 * η * (rk T.space * rk (Q ⊓ C₀)) ∧
      ∫ τ in 0..1, exc B (v.floor (τ * (ψ.area / T.width ^ 2)) J ⊓ v.shade ψ τ J ⊔ K) ≤
        (1 + η) * (β.area / ψ.area * exc ⊤ C) * exc (T.space ⊓ (Q ⊓ C₀)) K + 2 * η * (T.unit * β.area * exc ⊤ C) * rk Q * rk C₀ := by
  have := e.pos; have := Divisor.area_pos.2 b; have := rk_nonneg Q; have := rk_nonneg C₀; have := rk_nonneg (Q ⊓ C₀); have := T.unit_pos
  have := rk_nonneg T.space; have := h.mono; have := rises_floor v ψ T.width J; have := v.monotone_shade e j; have oN := h.on_source
  have sq : η ^ 2 ≤ η := by nlinarith
  have fl := h.integral_floor_le e q oC oQ d w (J := J); have sh := h.integral_shade_le e q oC oQ d m c j
  grw [near] at fl sh
  have r : rk (Q ⊓ C₀) = rk Q * rk C₀ := by simpa using excess_inf_eq_mul_rk₂ (N := Q) (A := ⊥) (by sites) (by sites) o₀
  have mul (τ) {Z} (z : On (X ∪ U) Z) : exc (D τ ⊓ (Q ⊓ C₀)) Z = exc (D τ ⊓ Q) Z * rk C₀ := by
    rw [← inf_assoc, excess_inf_eq_mul_rk₂ (by sites [h.on τ]) z o₀]
  obtain ⟨R, cR, oR⟩ := exists_on C₀
  obtain ⟨B, l, k, o, large, small⟩ := Count.exists_large v.rich (N := N ⊓ (Q ⊓ C₀)) (u := β.area / ψ.area * exc ⊤ C)
    (D := fun τ => D τ ⊓ (Q ⊓ C₀) ⊓ v.floor (τ * (ψ.area / T.width ^ 2)) J) (e := 2 * η ^ 2 * (rk T.space * rk (Q ⊓ C₀))) (u.union cR) (by rises)
    (fun τ => v.const.inf (v.const.inf (h.const τ) (v.const.inf q c₀)) (v.const_floor ..))
    (fun τ => by sites [h.on τ, v.on_floor oJ (τ * (ψ.area / T.width ^ 2))]) (v.const.inf h.const_source (v.const.inf q c₀)) (by sites) oK
    (by positivity) (by positivity) p.le fun B l o => by
      refine (integral_le_add fun τ => (excess_cut_le₂ l inf_le_right ..).trans_eq (congrArg _ (mul τ (v.on_floor oJ _)))).trans ?_
      grw [h.free (v.const.inf q c₀) (by sites) o, fl, r, T.rk_space]
      apply le_of_eq; ring
  refine ⟨B, l.trans (inf_le_inf_right _ h.le), k, o, ?_, ?_⟩
  · grw [excess_triangle₄ _ (N ⊓ (Q ⊓ C₀)), excess_inf_le₂, excess_eq_zero₂.2 inf_le_right, excess_inf_eq_mul_rk₂ T.on_space oN (by sites), h.large, sq]
    refine le_of_mul_le_mul_left ?_ p; linarith
  grw [← excess_mono₃ (inf_le_inf_right (Q ⊓ C₀) h.le) (le_refl K), ← small,
    ← show ∫ τ in 0..1, exc (D τ ⊓ Q) (v.shade ψ τ J) ≤ 2 * η * (T.unit * β.area * exc ⊤ C) * rk Q by grw [sh, sq]; linarith]
  refine integral_le_add fun τ => (excess_sup_le_add ..).trans (add_le_add le_rfl ?_)
  grw [← mul τ (v.on_shade e j oJ τ), excess_inf_le₂, excess_eq_zero₂.2 inf_le_right, zero_add]
  exact excess_mono₃ inf_le_left le_rfl

theorem exists_spanning {t : ℝ} (ht : T.unit * β.area * exc ⊤ C * rk Q * exc ⊤ A = t) (f : S.Fits T β) (oA : On (X ∪ U)ᶜ A) (oY : On (X ∪ U)ᶜ Y)
    (oΔ : On ((X ∪ U) \ T.sites)ᶜ Δ) (cΔ : v.const Δ) (le : Δ ≤ T.space) (size : rk C₀ ≤ exc ⊤ A) (gen : exc ⊤ (C₀ ⊔ A) ≤ η * exc ⊤ A)
    (sec : exc Δ (T.K v.pt β ⊔ A) ≤ η * exc ⊤ A * (T.unit * β.area))
    (cut : exc (C₀ ⊓ T.space) (Δ ⊔ Y ⊓ T.space) ≤ (1 + η) * exc ⊤ A * (T.unit * ψ.area))
    (own : ∀ {B}, v.const B → (1 - η) * (T.unit * β.area * rk (Q ⊓ C₀)) ≤ β.area / T.width ^ 2 * exc (T.space ⊓ (Q ⊓ C₀)) B + exc B (T.K v.pt β))
    (mono : Monotone σ) (holds : ∫ τ in 0..1, exc (Y ⊓ T.space ⊓ Q) (σ τ) ≤ η * t)
    (keep : ∀ B ≤ T.space ⊓ Q, v.const B → On Uᶜ B → |(∫ τ in 0..1, exc B (σ τ)) - exc B (T.K v.pt β ⊔ A) * exc ⊤ C| ≤ η * t) :
    ∃ B ≤ T.space ⊓ Q, ∃ K, (1 - 6 * η) * t ≤ ∫ τ in 0..1, exc B (σ τ) ∧ ∫ τ in 0..1, exc K (σ τ) ≤ 3 * η * t ∧
      ∫ τ in 0..1, exc B (v.floor (τ * (ψ.area / T.width ^ 2)) J ⊓ v.shade ψ τ J ⊔ K) ≤ (1 + 5 * η) * t := by
  have := e.pos; have := Divisor.area_pos.2 b; have := rk_nonneg Q; have := T.unit_pos; have := exc_nonneg ⊤ A
  have off {Z : Ω.Sub Unit} {V} (z : On (X ∪ U)ᶜ Z) (s : V ⊆ X ∪ U) : On Vᶜ Z := On.mono z (Set.compl_subset_compl.2 s)
  have frame {Z : Ω.Sub Unit} (z : On T.sites Z) : On ((X ∪ U) \ T.sites)ᶜ Z := On.mono z fun _ a b => b.2 a
  have oQ' : On ((X ∪ U) \ T.sites)ᶜᶜ Q := On.mono oQ fun _ a b => b ⟨.inl a.1, a.2⟩
  have oZ := Class.inf _ (off oY Set.sdiff_subset) (frame T.on_space)
  obtain ⟨B, l, k, o, large, small⟩ := h.exists_large e q oC oQ d m c j w b p one u sub pos oJ near c₀ o₀ <|
    Class.inf _ (On.mono (Class.sup _ oΔ oZ) fun _ a b => a ⟨.inr b, fun c => d.subset_compl_right (sub c) b⟩)
      (On.mono oQ fun _ a => d.subset_compl_right a.1)
  have l' : B ≤ T.space ⊓ Q := l.trans (inf_le_inf_left _ inf_le_left)
  subst ht
  refine ⟨B, l', _, ?_, ?_, small.trans ?_⟩
  · linear_combination (abs_le.1 (keep B l' k o)).1 +
      exc ⊤ C * le_share f p.le sub oQ (off oA Set.subset_union_left) (off o₀ Set.subset_union_left) size gen l large (own k)
  · have a := (abs_le.1 (keep (Δ ⊓ Q) (inf_le_inf_right _ le) (v.const.inf cΔ q) (Class.inf _
      (On.mono oΔ fun _ a b => a ⟨.inr b, fun c => d.subset_compl_right (sub c) b⟩) (On.mono oQ fun _ a => d.subset_compl_right a.1)))).2
    rw [excess_inf_eq_mul_rk₂ oΔ (Class.sup _ (frame (T.on_K ..)) (off oA Set.sdiff_subset)) oQ'] at a
    rw [Indep.sup_inf ⟨_, oΔ, oQ'⟩ ⟨_, oZ, oQ'⟩]
    have s := integral_le_add (c := 1) fun τ => (excess_sup_le₂ (Δ ⊓ Q) (Y ⊓ T.space ⊓ Q) (σ τ)).trans (add_le_add le_rfl (mul_one _).ge)
    linear_combination s + a + holds + rk Q * exc ⊤ C * sec
  grw [inf_comm Q, ← inf_assoc, inf_comm _ C₀, excess_inf_le₂, excess_eq_zero₂.2 inf_le_right,
    excess_inf_eq_mul_rk₂ (Class.inf _ (off o₀ Set.sdiff_subset) (frame T.on_space)) (Class.sup _ oΔ oZ) oQ', cut, size,
    ← show (1 + η) ^ 2 + 2 * η ≤ 1 + 5 * η by nlinarith only [p, one]]
  apply le_of_eq; field_simp; ring

end SteinbergRankThree.Surface.Var.IsNarrow
