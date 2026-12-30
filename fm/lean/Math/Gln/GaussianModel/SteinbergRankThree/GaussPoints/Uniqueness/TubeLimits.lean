import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Bezout
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Separation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {H : Type} [Group H] [TopologicalSpace H] {ρ : Translations k H}
  {l l' : Filter B.Rat} {A : F.Sub Unit} {δ δ' : ℝ} {O O' : Set H} {ζ : B.Pt} {C C' : Set (B.Test → ℝ)} {h : H}

variable (ρ O ζ) in
def _root_.SteinbergRankThree.Gauss.Translations.orbit : Set (B.Test → ℝ) := (ρ.onType · ζ.type) '' O

theorem isCompact_orbit (c : IsCompact O) : IsCompact (ρ.orbit O ζ) := c.image (ζ.continuous_onType ρ)

theorem orbit_subset : ρ.orbit O ζ ⊆ .range Pt.type := Set.image_subset_iff.2 fun u _ => ⟨ζ.move ρ u, rfl⟩

variable (l A δ C) in
def Tends : Prop := ∀ N ∈ 𝓝ˢ C, ∀ᶠ y in l, ∀ z z' : B.Pt, z.gap y A ≤ δ → z.type ≤ z'.type → z'.type ∈ N

theorem Tends.mono (t : Tends l A δ C) (d : δ' ≤ δ) (s : C ⊆ C') : Tends l A δ' C' := fun N m =>
  (t N (nhdsSet_mono s m)).mono fun _ h z z' g => h z z' (g.trans d)

theorem Steady.mono (s : Steady l A δ) (le : l' ≤ l) (d : δ' ≤ δ) : Steady l' A δ' := fun t ε p =>
  ((s t ε p).filter_mono le).mono fun _ h z z' g => h z z' (g.trans d)

theorem Single.tends (one : Single ρ l A δ O) (s : Steady l A δ) (c : IsCompact O) (t : Tendsto Rat.type l (𝓝 ζ.type)) :
    Tends l A δ (ρ.orbit O ζ) := fun N m => by
  classical
  by_contra bad
  have : ∃ᶠ p : (Finset (F.Sub Unit) × ℕ) × B.Rat in atTop ×ˢ l, ∃ (z z' : B.Pt) (u : H), u ∈ O ∧ z.gap p.2 A ≤ δ ∧ z.type ≤ z'.type ∧ z'.type ∉ N ∧
      ∀ C ∈ p.1.1, z.gap (p.2.move ρ u) C ≤ 1 / (p.1.2 + 1) := fun h => by
    obtain ⟨j, h⟩ := h.curry.exists
    refine bad ?_
    filter_upwards [h, one j.1 (1 / (j.2 + 1)) (by positivity)] with y h o z z' g le
    by_contra n
    obtain ⟨u, m, x⟩ := o z g
    exact h ⟨z, z', u, m, g, le, n, x⟩
  have := frequently_iff_neBot.1 this
  obtain ⟨𝒱, le⟩ := @Ultrafilter.exists_le _ _ this
  rw [le_inf_iff, le_principal_iff] at le
  have : Nonempty B.Pt := ⟨ζ⟩
  obtain ⟨z, h⟩ := Eventually.choice le.2
  obtain ⟨z', h⟩ := h.choice
  obtain ⟨u, h⟩ := h.choice
  obtain ⟨g, mem, lim⟩ := c.ultrafilter_le_nhds' (𝒱.map u) (h.mono fun _ h => h.1)
  have snd := tendsto_snd.mono_left le.1
  have fst := tendsto_fst.mono_left le.1
  rw [← prod_atTop_atTop_eq] at fst
  have a := tendsto_pi_nhds.1 (tendsto_onType ρ (z := fun p : _ × B.Rat => p.2.toPt) (g := u) (t.comp snd) lim)
  have : Tendsto (fun p => (z' p).type) 𝒱 (𝓝 (ρ.onType g ζ.type)) := tendsto_pi_nhds.2 fun t => by
    refine ((a t).congr_dist (f₂ := fun p => (z p).type t) (squeeze_zero' (by simp) ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp fst.snd))).congr_dist
      (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)
    · filter_upwards [h, fst.fst.eventually_ge_atTop {t.1}] with p h m
      rw [dist_comm]; exact ((z p).abs_type_sub_gap (p.2.move ρ (u p)) t.1 t.2).trans (h.2.2.2.2 _ (by simpa using m))
    · filter_upwards [h, snd.eventually (s t ε p)] with p h s
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg dist_nonneg, Real.dist_eq, abs_le]
      constructor <;> linarith [s _ _ h.2.1 h.2.2.1, h.2.2.1 t]
  obtain ⟨p, x, y⟩ := (h.and (this (mem_nhdsSet_iff_forall.1 m _ ⟨g, mem, rfl⟩))).exists
  exact x.2.2.2.1 y

theorem Pt.gap_le_move (z : B.Pt) (y : B.Rat) : z.gap y A ≤ z.gap (y.move ρ h) A + exc A (ρ.toAction h A) :=
  (z.gap_le y _ A).trans (add_le_add le_rfl (y.x.excess_spec_le ..))

theorem Steady.move (s : Steady l A δ) (d : δ' + exc A (ρ.toAction h A) ≤ δ) : Steady (l.map (·.move ρ h)) A δ' := fun t ε p =>
  eventually_map.2 <| (s t ε p).mono fun y x z z' g => x z z' (by linarith [z.gap_le_move (ρ := ρ) (A := A) (h := h) y])

theorem Single.move (s : Single ρ l A δ O) (p : 0 < δ') (d : δ' + exc A (ρ.toAction h A) ≤ δ)
    (free : ∀ y : B.Rat, ∀ u ∈ O, exc (y.x A) (y.x (ρ.toAction (u * h⁻¹) A)) ≤ 2 * δ' → u * h⁻¹ ∈ O') :
    Single ρ (l.map (·.move ρ h)) A δ' O' := fun 𝒜 ε e => eventually_map.2 <| by
  classical
  filter_upwards [s (insert A 𝒜) _ (lt_min e p)] with y x z g
  obtain ⟨u, m, x⟩ := x z (by linarith [z.gap_le_move (ρ := ρ) (A := A) (h := h) y])
  have eq (C : F.Sub Unit) : ρ.toAction h (ρ.toAction (u * h⁻¹) C) = ρ.toAction u C := by rw [← Action.mul_apply, inv_mul_cancel_right]
  refine ⟨_, free (y.move ρ h) u m ?_, fun C m => ?_⟩
  · have := (abs_le.1 (z.abs_type_sub_gap (y.move ρ u) A ((y.move ρ h).x A))).1
    rw [Rat.move_x _ _ _ (ρ.toAction _ A), eq]
    change (y.move ρ u).type (A, (y.move ρ h).x A) ≤ _; linarith [x A (by simp), min_le_right ε δ']
  · simpa only [Pt.gap, Rat.move_x, eq] using (x C (by simp [m])).trans (min_le_left ..)

theorem IsGauss.eventually (g : IsGauss ρ A δ O ζ) {N} (m : N ∈ 𝓝ˢ (ρ.orbit O ζ)) : ∀ᶠ τ in 𝓝 ζ.type,
    ∀ z : B.Pt, z.type = τ → ∀ (w : z.fibre.Pt) (w' : B.Pt), w.gap z.rat A ≤ δ → (z.down w).type ≤ w'.type → w'.type ∈ N := by
  by_contra bad
  rw [not_eventually] at bad; push Not at bad
  obtain ⟨S, h, bad⟩ : ∃ S : Set (B.Test → ℝ), (∀ τ : S, ∃ z : B.Pt, z.type = τ ∧ ∃ (w : z.fibre.Pt) (w' : B.Pt), w.gap z.rat A ≤ δ ∧
    (z.down w).type ≤ w'.type ∧ w'.type ∉ N) ∧ ∃ᶠ τ in 𝓝 ζ.type, τ ∈ S := ⟨_, fun τ => τ.2, bad⟩
  choose z e w w' gap le n using h
  obtain ⟨𝒱, lim⟩ := @Ultrafilter.exists_le _ _ (mem_closure_iff_comap_neBot.1 (mem_closure_iff_frequently.2 bad))
  have hl (ι) [Finite ι] (X : F.Sub ι) : HasLim fun i => (z i).x X := .point (X := fun _ => X) fun i => (z i).x
  have hj (Y : B.κ.Sub Unit) : HasLim fun i => (z i).j Y := .point (X := fun _ => Y) fun i => (z i).j.toPoint
  let v : (Pt.ulim 𝒱 z).fibre.Pt :=
    { κ := FieldUltraproduct 𝒱 fun i => (w i).κ, j := .uprod 𝒱 fun i => (w i).j, x := .ulim 𝒱 fun i => (w i).x
      const {_ _ X} m := .trans (congrArg (ulim 𝒱) (funext fun i => (w i).const m)) (SitedFieldEmbedding.uprod_ultralimit (fun i => (w i).j) fun i => (z i).x X).symm }
  have key (A) (Y : ∀ i, (z i).κ.Sub Unit) [HasLim Y] : Tendsto (fun i => (w i).type (A, Y i)) 𝒱 (𝓝 (v.type (A, ulim 𝒱 Y))) := by
    have : HasLim fun i => (w i).j (Y i) := .point (X := Y) fun i => (w i).j.toPoint
    have : HasLim fun i => (w i).x A := .point (X := fun _ => A) fun i => (w i).x
    have := tendsto_exc_ultralimit 𝒱 (fun i => (w i).j (Y i)) fun i => (w i).x A
    rwa [← SitedFieldEmbedding.uprod_ultralimit (fun i => (w i).j) Y] at this
  obtain ⟨u, mem, eq⟩ := g (.ulim 𝒱 z) (tendsto_nhds_unique (Pt.tendsto_type_ultralimit 𝒱 z) (by simpa only [e] using tendsto_iff_comap.2 lim)) v (.ulim 𝒱 w')
    (le_of_tendsto' (key A fun i => (z i).x A) gap)
    fun t => le_of_tendsto_of_tendsto' (key t.1 fun i => (z i).j t.2) (tendsto_pi_nhds.1 (Pt.tendsto_type_ultralimit 𝒱 w') t) fun i => le i t
  obtain ⟨i, h⟩ := Filter.nonempty_of_mem (mem_map.1 (Pt.tendsto_type_ultralimit 𝒱 w' (mem_nhdsSet_iff_forall.1 m _ ⟨u, mem, eq.symm⟩)))
  exact n i h

theorem IsGauss.tends (g : IsGauss ρ A δ O ζ) (t : Tendsto Rat.type l (𝓝 ζ.type)) : Tends l A δ (ρ.orbit O ζ) := fun _ m =>
  (t.eventually (g.eventually m)).mono fun y h z =>
    h y.toPt rfl { κ := z.κ, j := z.j, x := z.x, const {_ _ X} m := by rw [z.const m, ← y.const m]; rfl }

end SteinbergRankThree.Gauss.Fibre
