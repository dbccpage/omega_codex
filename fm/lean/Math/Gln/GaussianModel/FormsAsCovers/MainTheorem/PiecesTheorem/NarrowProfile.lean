import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.ShallowSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.BandCoverGroups

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open Grand.Volume (Exact)
open FormsAsCovers.Close (flow)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [Graph.IsGauss (Fld n)] {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)}

theorem Weight.eventually_of_narrow {J ι : Type} {l : Filter ι} (p : Weight Λ) {f : ι → C(flow Λ, ℝ)} {c : ℝ} {U : J → Set ℝ} (o : ∀ j, IsOpen (U j))
    (cover : (flow Λ).pos '' tsupport p.ψ ⊆ ⋃ j, U j) (h : ∀ j (q : Weight Λ) (u : ℝ → ℝ), Continuous u → tsupport u ⊆ U j → (∀ z, q.ψ z = p.ψ z * u ((flow Λ).pos z)) →
      ∀ᶠ i in l, ∫ z, q.ψ z * f i z ≤ c) : ∀ᶠ i in l, ∫ z, p.ψ z * f i z ≤ c := by
  have k := p.compact.image (flow Λ).continuous_pos
  obtain ⟨s, cover⟩ := k.elim_finite_subcover U o cover
  obtain ⟨u, sub, sum, unit, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact (fun i => o (s.equivFin.symm i)) k
    (cover.trans (Set.iUnion₂_subset fun z m => Set.subset_iUnion_of_subset (s.equivFin ⟨z, m⟩) (by simp)))
  let φ j z := p.ψ z * u j ((flow Λ).pos z)
  have cont j : Continuous (φ j) := p.2.mul (by fun_prop)
  have nonneg j : 0 ≤ φ j := fun z => mul_nonneg (p.nonneg z) (unit j _).1
  have int j (g : C(flow Λ, ℝ)) : Integrable fun z => φ j z * g z := ((cont j).mul g.2).integrable_of_hasCompactSupport p.compact.mul_right.mul_right
  have total (g : C(flow Λ, ℝ)) : ∫ z, p.ψ z * g z = ∑ j, ∫ z, φ j z * g z := by
    rw [← integral_finsetSum _ fun j _ => int j g]; congr 1 with z
    by_cases e : p.ψ z = 0
    exacts [by simp [φ, e], by simpa [φ, Finset.mul_sum, Finset.sum_mul] using congr(p.ψ z * $((sum ⟨z, subset_tsupport _ e, rfl⟩).symm) * g z)]
  have each j : ∀ᶠ i in l, ∫ z, φ j z * f i z ≤ (∫ z, φ j z) * c := by
    obtain e | pos := (integral_nonneg (μ := volume) (nonneg j)).eq_or_lt
    · simp [Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg (nonneg j) (by simpa using int j 1)).1 e.symm) (cont j) continuous_const]
    exact (h _ ⟨fun z => (∫ z, φ j z)⁻¹ * φ j z, by fun_prop, p.compact.mul_right.mul_left, fun z => mul_nonneg (inv_pos.2 pos).le (nonneg j z),
      (integral_const_mul ..).trans (inv_mul_cancel₀ pos.ne')⟩ ((∫ z, φ j z)⁻¹ * u j ·) (by fun_prop) (tsupport_mul_subset_right.trans (sub j)) fun _ => mul_left_comm ..).mono fun i => by
        simp [mul_assoc, integral_const_mul, inv_mul_le_iff₀ pos]
  filter_upwards [eventually_all.2 each] with i le
  grw [total, Finset.sum_le_sum fun j _ => le j, ← Finset.sum_mul, show ∑ j, ∫ z, φ j z = 1 by simpa [p.total] using (total 1).symm, one_mul]

theorem eventually_small (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] {C α η θ γ : ℝ} (a : α ∈ Set.Ioc 0 1) (one : 1 ≤ C) (pos : 0 < η) (gp : 0 < γ)
    (fine : (4 * C + 1) * θ ≤ η) (tiny : 6 * C * η ≤ α) : ∀ᶠ ε in 𝓝[>] 0,
    ∀ {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω} [Exact k] [Wild k]
      {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {H : ContainsCurveConstants R k σ} {p : Weight Λ} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}
      {closed : IsClosure k k} {J : Type} [Countable J] {𝒮 : Ultrafilter J} [Unbounded (𝒮 : Filter J)] {V : ℕ → Tuple (trueTame H p.zone count apart 𝒮)} {F : ℕ → CoverField L}
      [∀ n, IsCover (F n)] {O : ∀ n, (tames H p.zone count apart closed 𝒮).Over (V n) (F n)} {t : ∀ n, (V n).Test C} {β : ℕ → _} {κ : ℕ → _ → ℝ} {f : ℕ → C(flow Λ, ℝ)} {D},
      Emb k₀ k.lin → AreDeterminedTests _ t ι η (α / 192) → (∀ c : ((H.banded p.zone).ground count apart).Cell 𝒮, Tendsto (κ · c.slow) atTop (𝓝 0)) →
      (∀ n : ℕ, TupleDeficitBounds ι (O n) (t n) n η θ γ ε α (β n) fun N => (H.banded p.zone).mean (f n <| p.graph ·) N - κ n N) →
      (∀ i, ∀ᶠ j in atTop, (V j).group ≤ (V i).group) → (haveI := (tames H p.zone count apart closed 𝒮).isNormal; Exhaust (O · |>.closure) t (α / 4)) → (∀ n z, p.ψ z ≠ 0 → |f n z| ≤ D) →
      ∀ᶠ n in atTop, ∫ z, p.ψ z * f n z ≤ 9 * α := by
  filter_upwards [towerLevels k₀ ι a one pos gp fine tiny] with ε main L' Ω _ _ _ _ _ _ R k _ _ σ H p rows shared count apart closed J _ 𝒮 _ V F _ O t β κ f D e robust fades S nested exhaust le
  by_contra bad
  obtain ⟨j, large, anti⟩ := exists_seq_of_forall_finset_exists _ (fun i j => i < j ∧ (V j).group ≤ (V i).group) fun s _ =>
    ((not_eventually.1 bad).and_eventually (s.eventually_all.2 fun i _ => (eventually_gt_atTop i).and (nested i))).exists
  have late : Tendsto j atTop atTop := StrictMono.tendsto_atTop fun _ _ l => (anti _ _ l).1
  obtain ⟨i, small⟩ := main (V := (V <| j ·)) (F := (F <| j ·)) (O := (O <| j ·)) (t := (t <| j ·)) e (fun k s r =>
    let ⟨a, m, h⟩ := robust k (s.image j) r; ⟨(a <| j ·), (m <| j ·), fun n _ c π e X Y Z Z' R T U m few mem =>
      h (j <| n ·) c π e X Y Z Z' R T U m few (Finset.mem_image_of_mem _ <| mem ·)⟩) (tendsto_natCast_atTop_atTop.comp late) (κ := (κ <| j ·)) (fades · |>.comp late)
    (S <| j ·) (antitone_nat_of_succ_le fun i => (anti _ _ i.lt_succ_self).2)
    (fun U m => late.eventually (exhaust U m)) (fun _ => Continuous.measurable (by fun_prop))
    fun i => p.graph_mem (isClosed_le (f (j i)).2.abs continuous_const) (le _)
  exact large i ((p.integral_graph (f _).2).symm.trans_le small.le)

end FormsAsCovers.Summit.Prime
