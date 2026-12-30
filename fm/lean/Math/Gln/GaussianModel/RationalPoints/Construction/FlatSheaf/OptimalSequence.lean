import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SlopesAlongProbes
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.CombinedSequences

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {W : Stages c U I} {𝒰 : Ultrafilter I} {B : ℝ≥0∞}

theorem IsFlat.neutral (h : W.IsFlat 𝒰 B) : W.Neutral 𝒰 := h.isWeaklyFlat_of_isFlat.neutral

theorem Has.exists_fin {X : W.Family ι} (h : W.Has X) {ε : I → ℝ} (p : ∀ n, 0 < ε n) : ∃ Y, W.Fin Y ∧ ∀ n, (W n).dist (Y n) (X n) ≤ ε n := by
  obtain ⟨Q, pos⟩ := Mixture.exists_positive U
  choose δ hδ small using fun n => exists_pos_mul_lt (p n) ((W n).sum fun _ => 1)
  have one n j : ∃ Y, On W.sites Y ∧ (W n j).Fin Y ∧ dist Y (X n j) ≤ 1 * δ n := by
    have := hδ n
    obtain ⟨A, a, near⟩ := Vars.exists_fin_near (h.has n j).sh (half_pos (hδ n))
    obtain ⟨A, a, near⟩ : ∃ A, (W n j).Fin A ∧ dist A (X n j) ≤ δ n / 2 := ⟨_, (W n j).fin_induced fun _ => a _, by
      rw [← (h.has n j).induced_eq]; grw [dist_sup_sup, dist_inf_inf]; simpa using near.le⟩
    obtain ⟨b, hb, big⟩ := exists_pos_lt_mul (half_pos (hδ n)) ((W n j).mix Q A - Q.eval fun x => -(Nat.card ι * (W n j).defect x))
    obtain ⟨Y, o, s⟩ := Piece.exists_smooths pos hb.le (W.subset n j) W.countable (W.on_lo n j) (W.on_hi n j) (h.on n j)
    have low : _ ≤ (W n j).mix Q Y := Q.eval_mono s.fin.le_ht
    exact ⟨Y, o, s.fin, le_of_mul_le_mul_left (by linear_combination s.le a + b * near + big.le + low) hb⟩
  choose Y o f d using one
  exact ⟨Y, .of f o, fun n => ((W n).sum_le (d n)).trans (((W n).sum_mul_const ..).trans_le (small n).le)⟩

theorem IsWeaklyFlat.exists_best [Unbounded (𝒰 : Filter I)] (h : W.IsWeaklyFlat 𝒰) (sw : c.C.HasSwaps) {X : W.Family ι} (has : W.Has X) :
    ∃ (Y : W.Family ι) (V : Submodule ℝ U), IsProbeSpace V ∧ W.Fin Y ∧ Tendsto (fun n => (W n).dist (Y n) (X n)) 𝒰 (𝓝 0) ∧ W.BestOn 𝒰 Y V ∧
      ∀ (x) (X' : W.Family ι) (C), W.Fin X' → Tendsto (fun n => (W n).dist (X' n) (X n)) 𝒰 (𝓝 0) → (∀ᶠ n in 𝒰, (W n).ht x (X' n) ≤ C) → x ∈ V := by
  classical
  let Near (Y X : W.Family ι) := Tendsto (fun n => (W n).dist (Y n) (X n)) 𝒰 (𝓝 0)
  have trans {A Y X} (a : Near A Y) (b : Near Y X) : Near A X :=
    squeeze_zero (fun _ => Stage.dist_nonneg ..) (fun n => (W n).dist_triangle _ (Y n) _) (by simpa using a.add b)
  let Bounded (P : Mixture U) := ∃ Y C, W.Fin Y ∧ Near Y X ∧ ∀ᶠ n in 𝒰, (W n).mix P (Y n) ≤ C
  have join (s : Finset U) (m : ∀ x ∈ s, Bounded (.dirac x)) : Bounded (∑ x ∈ s, .dirac x) := by
    induction s using Finset.induction with
    | empty =>
      obtain ⟨ε, p, t, -⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun _ _ => True) (by simp)
      obtain ⟨Y, f, d⟩ := has.exists_fin p
      exact ⟨Y, 0, f, squeeze_zero (fun _ => Stage.dist_nonneg ..) d t, by simp [Stage.mix]⟩
    | insert x s new ih =>
      obtain ⟨⟨A, _, a, d, b⟩, m⟩ := Finset.forall_mem_insert .. |>.1 m
      obtain ⟨Y, _, y, d', b'⟩ := ih m
      simp only [Stage.mix, Mixture.eval_dirac] at b
      obtain ⟨E, K, e, t, l⟩ := h.combine h.neutral sw y a (trans d' (d.congr fun _ => Stage.dist_comm ..)) b' b
      exact ⟨E, K + K, e, trans t d', l.mono fun n l => by rw [Finset.sum_insert new, Stage.mix, Mixture.eval_add, Mixture.eval_dirac]; exact add_le_add l.2 l.1⟩
  obtain ⟨s, sub, gen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℝ) {x | Bounded (.dirac x)}).1 (IsNoetherian.noetherian _)
  obtain ⟨A, C, a, near, bound⟩ := join s sub
  let V : Submodule ℝ U := Probe.span (s : Set U)
  have probes : IsProbeSpace V := ⟨inferInstance, fun z _ => Probe.shift_mem_span z⟩
  let b (x : s) : V := ⟨x, Probe.subset_span x.2⟩
  have pos : Mixture.Positive (forms V) (∑ i, .dirac (b i)) := Mixture.positive_sum <| top_unique fun x _ => by
    obtain ⟨y, m, e⟩ := Probe.span_le (U := (Probe.span (Set.range b)).map V.subtype) (fun x m => ⟨b ⟨x, m⟩, Probe.subset_span ⟨_, rfl⟩, rfl⟩)
      (by rintro z _ ⟨y, m, rfl⟩; exact ⟨_, Probe.shift_mem_span z m, rfl⟩) x.2
    exact Subtype.ext e ▸ m
  obtain ⟨Q, pos₀⟩ := Mixture.exists_positive U
  obtain ⟨g, p⟩ := Form.exists_posDef U
  have d := p.comap (f := .subtype V) Subtype.val_injective
  obtain ⟨Y, y, t, best⟩ := (h.restricts sw (.subtype V) pos pos₀ d).exists_best (B := C) h.neutral pos pos₀ d a
    (by simpa [b, Finset.sum_attach s Mixture.dirac] using bound)
  refine ⟨Y, V, probes, y, trans t near, fun q r => ?_, fun x X' C f t l =>
    Submodule.span_le.2 Probe.subset_span (gen ▸ Submodule.subset_span ⟨X', C, f, t, by simpa [Stage.mix] using l⟩)⟩
  obtain ⟨D, le⟩ := Cut.exists_form_le r g
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt one_pos D
  obtain ⟨t, ht, best⟩ := best ε hε
  refine ⟨t * D, best.mono fun n best x m => ?_⟩
  have le := (le_abs_self _).trans (le x)
  have best : (W n).price x (Y n) (t * g x) ≤ ε * g x := best ⟨x, m⟩
  have := r.nonneg x
  exact (y.price_stageDegreeExcess_antitone n x (by linear_combination t * le)).trans (best.trans (by linear_combination ε * le + q x * small.le))

end GaussianFoundations.Points.Construction.Flat.Stages
