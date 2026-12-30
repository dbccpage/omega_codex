import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.NearlyGenericPoints
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.RegularValues

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Finset Fibre RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {F : Lin} [Tensor F] [Complete F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var)

def Tame [SmallTileData G] (A : F.Sub Unit) (δ : ℝ) : Prop := ∀ t : Finset (Question v), ∀ᶠ t' : Finset (Question v) in atTop, ∀ᶠ B in faithful v.const,
  ∀ (y : B.Rat) (w : B.Arc) (Y), w.centre.gap y A ≤ δ → Answers t' y.type Y → Answers t w.centre.type Y

theorem eventually_isPair (t) : ∀ᶠ B in faithful v.const, ∀ (y : B.Rat) (w : B.Arc), v.IsPair t (fun X => w.j (y.x X)) fun X => w.x X := by
  have : ∀ᶠ B in faithful v.const, ∀ X ∈ t.1, ∀ Y ∈ t.1, v.const X → v.const Y → (t.2 : ℕ) * (exc X Y - exc (B.c X) (B.c Y)) ≤ 1 := by
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    exact fun X _ Y _ x y => (((tendsto_excess_faithful x y).const_sub _).const_mul _).eventually_le_const (by simp)
  refine this.mono fun B h y w => ⟨(w.j.toPoint.comp y.x).isValue, w.x.isValue, fun c => by rw [y.const c, w.const c], fun X m Y n a b => ?_⟩
  rw [← w.trivial, red.rk_eq, w.j.rk_eq, y.const a, y.const b]
  simpa [exc, b] using h X m Y n a b

variable {v} [IsRich F]

theorem exists_tame (h : v.HasContacts) : ∃ (_ : SmallTileData G) (A : _), ∃ δ > 0, Tame v A δ := by
  classical
  obtain ⟨V, n, h⟩ := h
  obtain ⟨ψ, z, s⟩ := (thin_ne_zero.and (thin_support n)).exists
  obtain ⟨w, h⟩ := h ψ z s
  obtain ⟨T, m, w⟩ := (v.fresh_mem.and (v.fresh_wide w)).exists
  have a := mul_pos T.unit_pos (area_pos.2 z)
  let slim : SmallTileData G := ⟨V, n, T.width / ψ.peak⟩
  suffices key : ∀ q : Question v, ∀ᶠ t : Finset (Question v) in atTop, ∀ᶠ B in faithful v.const,
      ∀ (y : B.Rat) (w : B.Arc) (Y), w.centre.gap y (T.K v.pt ψ) ≤ T.unit * ψ.area / 4 → Answers t y.type Y → q.Holds w.centre.type Y from
    ⟨slim, _, _, by positivity, fun t => (t.eventually_all.2 fun q _ => key q).mono fun _ h => (t.eventually_all.2 h).mono
      fun B h y w Y g a q m => h q m y w Y g a⟩
  intro q
  obtain ⟨x, fills⟩ := q.fills
  obtain ⟨η, e, room⟩ := exists_pos_mul_lt (sub_pos.2 fills) (q.n * 2)
  let Q (u : G) : Question v := { q with g := q.g * u, δ := q.δ - q.n * 2 * η, fills := ⟨x, by linarith⟩ }
  obtain ⟨net, -, cover⟩ := (ψ.hasCompactSupport.isCompact.inv.mul ψ.hasCompactSupport.isCompact).elim_nhds_subcover
    (fun g => {u | ∀ j, dist ((Q u).K j) ((Q g).K j) < η}) fun g _ => eventually_all.2 fun j =>
      Metric.tendsto_nhds.1 (((q.T.continuous_K_smul v.pt (q.α j)).comp (continuous_const_mul q.g)).tendsto g) η e
  obtain ⟨c, p, gap⟩ := (h T m w).gap (Set.finite_range q.K).isCompact
    (Set.range_subset_iff.2 fun j => ⟨q.T, q.mem, q.g, _, (q.thin j).1, (q.thin j).2, rfl⟩) e
  obtain ⟨k, gap⟩ := gap.exists
  filter_upwards [eventually_ge_atTop (net.image Q)] with t big
  filter_upwards [eventually_isPair v k] with B pair y w Y near answers
  obtain ⟨θ, pos, near⟩ : ∃ θ > 0, excMod θ (w.j (y.x (T.K v.pt ψ))) (w.x (T.K v.pt ψ)) ≤ T.unit * ψ.area / 2 := by
    by_contra! far
    exact w.ord_ne_zero.2 (near.trans_lt (show _ < T.unit * ψ.area / 2 by linarith)) (le_zero_iff.1 (w.ord_le_iff.2 fun θ p =>
      (ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.2 (far θ p).le))).le))
  obtain ⟨u, mem, gap⟩ := gap _ _ _ (pair y w) θ pos near
  obtain ⟨g, mem, close⟩ := Set.mem_iUnion₂.1 (cover mem)
  have each (j : Fin q.n) : y.type ((Q g).K j, q.sub Y) ≤ w.centre.type (q.K j, q.sub Y) + 2 * η := by
    have one : exc (w.centre.j (y.x ((Q u).K j))) (w.centre.x (q.K j)) ≤ η := by
      have := gap _ ⟨j, rfl⟩
      rw [v.act_K_smul _ _ q.mem] at this; exact (red_le_excMod ..).trans this
    have two := excess_triangle₄ (w.centre.j (q.sub Y)) (w.centre.x (q.K j)) (w.centre.j (y.x ((Q u).K j)))
    rw [excess_swap₂ _ (w.centre.x _), w.centre.j.excess_hom_eq] at two
    simp only [w.centre.j.rk_eq, w.centre.x.rk_eq, y.x.rk_eq, Question.K, Q, S.rk_K (q.fits j)] at two
    have three := (abs_le.1 ((y.toPt.abs_type_sub _ _ (q.sub Y)).trans (close j).le)).1
    simp only [Rat.type_toPt] at three; simp only [Rat.type, Pt.type, Question.K, Q] at one three ⊢; linarith
  refine (answers _ (big (mem_image_of_mem Q mem))).trans ((add_le_add le_rfl (sum_le_sum fun j _ => each j)).trans_eq ?_)
  simp only [Q, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end SteinbergRankThree.Gauss.Lists
