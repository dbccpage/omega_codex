import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.CellDependence
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {ι : Type} [Finite ι] {Y A : Ω.Sub ι} {E E' φ : Profile G} {T : Frame Ω G P}

theorem jets_sup_cells (m : T ∈ v.frames) (f : S.Fits T E) (f' : S.Fits T E') (a : v.dom T A) :
    v.jets T (E ⊔ E') A = v.jets T E A ⊓ v.jets T E' A := by
  have g := f.sup f'
  have i := f.mono (inf_le_left (b := E'))
  have r : rk (T.K v.pt (E ⊔ E')) + rk (T.K v.pt (E ⊓ E')) = rk (T.K v.pt E) + rk (T.K v.pt E') := by
    rw [S.rk_K f, S.rk_K f', S.rk_K g, S.rk_K i]; linear_combination -T.unit * E.area_sup_add_inf E'
  have k : T.K v.pt E ⊔ T.K v.pt E' = T.K v.pt (E ⊓ E') := eq_of_le_of_rk_le (sup_le (T.K_anti _ inf_le_left) (T.K_anti _ inf_le_right)) <| by
    rw [T.K_sup] at r; linarith [rk_sup_add_inf (T.K v.pt E) (T.K v.pt E')]
  have l : v.jets T (E ⊓ E') A ≤ v.jets T E A ⊔ v.jets T E' A := by
    grw [v.jets_of_le m f a inf_le_left, ← k, Lin.Sub.pow_sup, v.K_le_jets T E A, v.K_le_jets T E' A, sup_left_idem]
  refine eq_of_le_of_rk_le (le_inf (le_sup_left.trans (v.jets_of_le m g a le_sup_left).ge) (le_sup_left.trans (v.jets_of_le m g a le_sup_right).ge)) ?_
  have h := rk_sup_add_inf (v.jets T E A) (v.jets T E' A)
  replace l := rk_mono l
  simp only [v.rk_jets m f a, v.rk_jets m f' a, v.rk_jets m g a, v.rk_jets m i a, rk_pow, S.rk_K f, S.rk_K f', S.rk_K g, S.rk_K i,
    eq_sub_of_add_eq (E.area_sup_add_inf E')] at h l ⊢
  linarith

theorem area_mul_acts_sup_add_inf (e : tsupport E ⊆ S.nhd) (e' : tsupport E' ⊆ S.nhd) (a : v.field A) (Y) :
    (E ⊔ E').area * v.acts (E ⊔ E') Y A + (E ⊓ E').area * v.acts (E ⊓ E') Y A ≤ E.area * v.acts E Y A + E'.area * v.acts E' Y A := by
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits e, v.fresh_fits e', v.fresh_dom a, v.fresh_off Y] with T m f f' a y
  refine le_of_mul_le_mul_left ?_ T.unit_pos
  simp only [mul_add, ← mul_assoc]
  simp only [← v.excess_jets_eq_acts m f a y, ← v.excess_jets_eq_acts m f' a y, ← v.excess_jets_eq_acts m (f.sup f') a y,
    ← v.excess_jets_eq_acts m (f.mono (inf_le_left (b := E'))) a y, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (v.jets_le T _ A)]
  rw [v.jets_sup_cells m f f' a, inf_inf_distrib_left]
  linarith [rk_sup_add_inf (Y ⊓ v.jets T E A) (Y ⊓ v.jets T E' A), rk_mono (sup_le
    (inf_le_inf_left Y (le_sup_left.trans (v.jets_of_le m f a inf_le_left).ge)) (inf_le_inf_left Y (le_sup_left.trans (v.jets_of_le m f' a inf_le_right).ge)))]

theorem shearer (e : tsupport E ⊆ S.nhd) (a : v.field A) {K : Set G} (k : IsCompact K) (n : ∀ᶠ x in 𝓝ˢ K, E.peak ≤ φ x) {w : G → ℝ} (i : Integrable w)
    (h : ∀ g : G, (E ⊓ φ.about g).area * v.acts (E ⊓ φ.about g) Y A ≤ w g) : volume.real K * (E.area * v.acts E Y A) ≤ ∫ g, w g := by
  have := Adelic.AdelicHaarMeasure.invInvariant (volume : Measure G)
  let F (D : Profile G) := D.area * v.acts D Y A
  obtain ⟨O, o, s, n⟩ := eventually_nhdsSet_iff_exists.1 n
  obtain ⟨V, m, s⟩ := compact_open_separated_mul_left k o s
  obtain ⟨N, α, x, q, u⟩ := E.exists_sup_about m
  have key (r : Finset (Fin N)) : ∃ f : G → ℝ, Integrable f ∧ ∫ g, f g = volume.real K * F (r.sup fun j => (α j).about (x j)) ∧
      ∀ g : G, f g ≤ F ((r.sup fun j => (α j).about (x j)) ⊓ φ.about g) := by
    induction r using Finset.cons_induction with
    | empty => exact ⟨0, integrable_zero .., by simp [F], by simp [F]⟩
    | cons j r z ih =>
      have c := (Divisor.tsupport_subset ((Finset.sup_mono (r.cons j z).subset_univ).trans u.le)).trans e
      rw [Finset.sup_cons] at c ⊢
      generalize (r.sup fun j => (α j).about (x j)) = D at c ih ⊢
      have inside (g : G) (m : x j * g⁻¹ ∈ K) : (α j).about (x j) ≤ φ.about g := Divisor.le_def.2 fun y => by
        simp only [Divisor.about_group_apply]
        obtain z | z := eq_or_ne (α j (y * (x j)⁻¹)) 0
        · exact z.trans_le (φ.nonneg _)
        exact ((α j).le_peak _).trans ((q j).2.trans (n _ (s ⟨_, (q j).1 (subset_tsupport _ z), _, m, by group⟩)))
      generalize (α j).about (x j) = β at c inside ⊢
      replace c {X : Profile G} (l : X ≤ β ⊔ D) := (Divisor.tsupport_subset l).trans c
      obtain ⟨f, i, t, l⟩ := ih
      have m : MeasurableSet ((x j * ·) ⁻¹' K)⁻¹ := (k.measurableSet.preimage (measurable_const_mul _)).inv
      have vol : volume ((x j * ·) ⁻¹' K)⁻¹ = volume K := by rw [Measure.measure_inv, measure_preimage_mul]
      have i' := (integrableOn_const (C := F (β ⊔ D) - F D) (vol.trans_ne k.measure_ne_top)).integrable_indicator m
      refine ⟨_, i.add i', ?_, fun g => ?_⟩
      · rw [integral_add' i i', t, integral_indicator_const _ m, Measure.real, Measure.real, vol, smul_eq_mul]; ring
      grw [Pi.add_apply, l g]
      by_cases b : g ∈ ((x j * ·) ⁻¹' K)⁻¹
      · have h : F _ + F _ ≤ F _ + F _ := v.area_mul_acts_sup_add_inf (c (inf_le_left (b := φ.about g))) (c le_sup_right) a Y
        have := inside g b
        rw [show (β ⊔ D) ⊓ φ.about g ⊔ D = β ⊔ D by order, show (β ⊔ D) ⊓ φ.about g ⊓ D = D ⊓ φ.about g by order] at h
        rw [Set.indicator_of_mem b]; linarith
      · have l : D ⊓ φ.about g ≤ (β ⊔ D) ⊓ φ.about g := inf_le_inf_right _ le_sup_right
        rw [Set.indicator_of_notMem b, add_zero]
        obtain z | z := l.eq_or_lt
        · rw [z]
        exact v.area_mul_acts_mono ⟨c inf_le_left, z.ne_zero⟩ a l Y
  obtain ⟨f, j, t, l⟩ := key .univ
  rw [u] at t l
  exact t.ge.trans (integral_mono j i fun g => (l g).trans (h g))

end SteinbergRankThree.Surface.Var
