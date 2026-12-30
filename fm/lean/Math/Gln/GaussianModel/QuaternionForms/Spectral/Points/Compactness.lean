import Gln.GaussianModel.QuaternionForms.Spectral.Points.Values
import Gln.GaussianModel.QuaternionForms.Spectral.Baire.RegularMeasures

noncomputable section
namespace QuaternionForms.Pt
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' R R' R'' : Type} [VField E] [VField E'] [NRing R] [NRing R'] [NRing R''] {x x' : Pt R} {a b : R} {s s' c c' : ℝ} {α : Type*}

theorem isEmbedding_lenTo : IsEmbedding (Pt.lenTo (R := R)) := ⟨⟨rfl⟩, fun _ _ => Pt.ext⟩
instance t2 : T2Space (Pt R) := isEmbedding_lenTo.t2Space

private theorem exists_limit (U : Ultrafilter (Pt R)) : ∃ x : Pt R, ↑U ≤ 𝓝 x ∧ ∀ a, LawTo U (fun y : Pt R => y a) (x a) :=
  let ⟨_, _, Λ, _⟩ := exists_lim U Pt.Field
  ⟨(Λ.hom hom).pt, by simpa [Tendsto] using Λ.tendsto_pt hom, fun a => (Λ.lawTo_hom hom a).congr (by simp) fun _ => rks_pt _⟩

instance compact : CompactSpace (Pt R) := ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ => (exists_limit U).imp fun _ h => ⟨trivial, h.1⟩⟩

theorem lawTo_nhds (x : Pt R) (a : R) : LawTo (𝓝 x) (fun y : Pt R => y a) (x a) :=
  have k (U : Ultrafilter (Pt R)) (l : ↑U ≤ 𝓝 x) : LawTo U (fun y : Pt R => y a) (x a) := by
    obtain ⟨y, t, h⟩ := exists_limit U
    obtain rfl := tendsto_nhds_unique (f := id) t l
    exact h a
  ⟨fun p => mem_iff_ultrafilter.2 fun U l => (k U l).lt p, fun p q => mem_iff_ultrafilter.2 fun U l => (k U l).gt p q⟩

theorem tendsto_iff {f : α → Pt R} {l : Filter α} : Tendsto f l (𝓝 x) ↔ ∀ s a, Tendsto (fun i => (f i).lenTo s a) l (𝓝 (x.lenTo s a)) := by
  simp only [isEmbedding_lenTo.tendsto_nhds_iff, tendsto_pi_nhds, comp_apply]

theorem continuous_iff [TopologicalSpace α] {f : α → Pt R} : Continuous f ↔ ∀ s a, Continuous fun i => (f i).lenTo s a := by
  simp only [isEmbedding_lenTo.continuous_iff, continuous_pi_iff, comp_apply]

@[fun_prop] theorem continuous_lenTo (s : ℝ) (a : R) : Continuous fun x : Pt R => x.lenTo s a := continuous_iff.1 continuous_id s a

theorem continuous_lenTo₂ (a : R) : Continuous fun p : Pt R × ℝ => p.1.lenTo p.2 a :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 (fun x => by simpa using lipschitz_lenTo (x a)) (continuous_lenTo · a)

@[fun_prop] theorem continuous_comap (φ : R →ᵣ R') : Continuous (comap φ) := continuous_iff.2 fun s a => continuous_lenTo s (φ a)
@[fun_prop] theorem measurable_comap (φ : R →ᵣ R') : Measurable (comap φ) := (continuous_comap φ).measurable

theorem lowerSemicontinuous_len (a : R) : LowerSemicontinuous fun x : Pt R => x.len a :=
  lowerSemicontinuous_iSup fun _ => (ENNReal.continuous_ofReal.comp (continuous_lenTo _ a)).lowerSemicontinuous

theorem lowerSemicontinuous_rank (a : R) : LowerSemicontinuous fun x : Pt R => ‖x a‖ := fun x _ => (x.lawTo_nhds a).eventually_lt_rank
theorem upperSemicontinuous_rks (s : ℝ) (a : R) : UpperSemicontinuous fun x : Pt R => rks s (x a) := fun x _ => (x.lawTo_nhds a).lt

theorem upperSemicontinuous_v (a : R) : UpperSemicontinuous fun x : Pt R => v (x a) :=
  upperSemicontinuous_iff_isClosed_preimage.2 fun _ => isClosed_iff_ultrafilter.2 fun x _ l => ((x.lawTo_nhds a).mono l).le_v

theorem eventually_lt_rks (l : s < s') (h : c < rks s (x a)) : ∀ᶠ y : Pt R in 𝓝 x, c < rks s' (y a) := (x.lawTo_nhds a).gt l h

theorem isClosed_within (s s' : ℝ) (a : R) : IsClosed {x : Pt R | Within s s' (x a)} :=
  isClosed_iff_ultrafilter.2 fun x _ l => ((x.lawTo_nhds a).mono l).within

theorem isClosed_hom_eq (a b : R) : IsClosed {x : Pt R | x.hom a = x.hom b} := by
  convert (upperSemicontinuous_v (a - b)).isClosed_preimage ⊤ using 1
  ext; simp [sub_eq_zero]

theorem baire_len (a : R) : Baire fun x : Pt R => x.len a :=
  Measurable.iSup fun _ => ENNReal.measurable_ofReal.comp (continuous_lenTo _ a).baire

theorem baire_rks (s : ℝ) (a : R) : Baire fun x : Pt R => rks s (x a) := by
  let := baire (Pt R)
  rcases lt_or_ge s 0 with p | p
  · simp only [fun x : Pt R => rks_eq_zero_of_le (r := 0) (x.hom a).v_nonneg p]; exact measurable_const
  refine measurable_of_tendsto_metrizable' (f := fun r x => 1 - (x.lenTo r a - x.lenTo s a) / (r - s)) (𝓝[>] s)
    (fun r => Continuous.baire (by fun_prop)) (tendsto_pi_nhds.2 fun x => ?_)
  refine tendsto_const_nhds.squeeze' ((tendsto_rks_right s (x a)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with r (l : s < r)
  · rw [le_sub_comm, div_le_iff₀' (sub_pos.2 l)]; simpa only [lenTo_hom] using lenTo_sub_le p l.le (x a)
  · rw [sub_le_comm, le_div_iff₀' (sub_pos.2 l)]; simpa only [lenTo_hom] using le_lenTo_sub p l.le (x a)

theorem baire_rank (a : R) : Baire fun x : Pt R => ‖x a‖ :=
  let := baire (Pt R); measurable_of_tendsto_metrizable' atTop (baire_rks · a) (tendsto_pi_nhds.2 fun x => tendsto_rks_atTop (x a))

theorem baire_v (a : R) : Baire fun x : Pt R => v (x a) := by
  let := baire (Pt R)
  refine measurable_of_Ici fun t => ?_
  convert MeasurableSet.iInter fun q : ℚ => .iInter fun _ : ((q : ℝ) : EReal) < t => baire_rks q a (measurableSet_singleton 0) using 1
  ext x
  simp only [mem_iInter, mem_preimage, mem_Ici]
  refine ⟨fun h q l => rks_eq_zero (l.trans_le h), fun h => le_of_not_gt fun l => ?_⟩
  obtain ⟨q, i, j⟩ := EReal.exists_rat_btwn_of_lt l
  exact i.not_ge (le_v_of_rks (h q j))

@[fun_prop] theorem measurable_len (a : R) : Measurable fun x : Pt R => x.len a := (baire_len a).borel

theorem tendsto_pt {y : α → R →ᵣ 𝒪 E} {y₀ : R →ᵣ 𝒪 E} {l : Filter α} (h : ∀ a, TendstoM (fun i => (y i a : E)) l (y₀ a)) :
    Tendsto (fun i => (y i).pt) l (𝓝 y₀.pt) := tendsto_iff.2 fun s a => (h a).lenTo s

variable {ι : 𝒪 E →ᵣ R} {K K' : Set (Pt R)}

theorem isClosed_above (ι : 𝒪 E →ᵣ R) : IsClosed (above ι) := isClosed_singleton.preimage (continuous_comap ι)

theorem mem_above : x ∈ above ι ↔ ∀ s (c : 𝒪 E), rks s (x (ι c)) = rks s (c : E) :=
  ⟨fun (h : x.comap ι = _) s c => by rw [← rks_comap, h]; simp, fun h => ext_rks (by simp [h])⟩

@[simp] theorem comap_mem_above {φ : R →ᵣ R'} {x : Pt R'} : x.comap φ ∈ above ι ↔ x ∈ above (φ.comp ι) := (.rfl)

theorem pt_mem_above {y : R →ᵣ 𝒪 E'} : y.pt ∈ above ι ↔ ∃ j : E →ᵥ E', y.comp ι = j.int := by
  refine ((y.comp ι).pt_eq_iff_depth (.id (𝒪 E))).trans ?_
  rw [NHom.depth_id]
  exact ⟨fun h => (NHom.exists_vHom _ h).imp fun _ => .symm, fun ⟨j, e⟩ => e ▸ j.depth_int⟩

theorem exists_ground (h : x ∈ above ι) : ∃ j : E →ᵥ x.Field, x.hom.comp ι = j.int := pt_mem_above.1 (by simpa)
theorem len_of_above (h : x ∈ above ι) (c : 𝒪 E) : x.len (ι c) = QuaternionForms.len (c : E) := by rw [← len_comap, show x.comap ι = _ from h]; simp
theorem v_of_above (h : x ∈ above ι) (c : 𝒪 E) : v (x (ι c)) = v (c : E) := by rw [← v_comap, show x.comap ι = _ from h]; simp

theorem within_of_above (h : x ∈ above ι) {c : 𝒪 E} : Within s s' (x (ι c)) ↔ Within s s' (c : E) := by
  rw [← within_comap, show x.comap ι = _ from h]; simp

theorem anchored_above (ι : 𝒪 E →ᵣ R) : Anchored (above ι) := fun _ _ p l =>
  let ⟨a, w⟩ := exists_within E l; ⟨ι (.mk a (le_v_of_le w.le p)), fun _ h => (within_of_above h).2 w⟩

theorem Anchored.mono (h : Anchored K) (l : K' ⊆ K) : Anchored K' := fun s s' p q => (h s s' p q).imp fun _ w x m => w x (l m)

theorem Anchored.closure (h : Anchored K) : Anchored (closure K) := fun s s' p q =>
  (h s s' p q).imp fun a w _ m => closure_minimal w (isClosed_within s s' a) m

theorem Anchored.preimage (h : Anchored K) (φ : R →ᵣ R') : Anchored (comap φ ⁻¹' K) := fun s s' p q =>
  let ⟨a, w⟩ := h s s' p q; ⟨φ a, fun x m => (within_comap φ x).1 (w _ m)⟩

theorem lenTo_scale (p : 0 < c) : (x.scale c).lenTo s a = c * x.lenTo (s / c) a := by
  have h : ∃ y : Pt R, ∀ s a, y.lenTo s a = c * x.lenTo (s / c) a :=
    ⟨((Rescale.int _ c).comp x.hom).pt, by simp [(Rescale.scales x.Field p).lenTo_map]⟩
  rw [scale, dite_eq_left h, h.choose_spec]

theorem scale_eq_pt (p : 0 < c) : x.scale c = ((Rescale.int _ c).comp x.hom).pt := by
  ext; simp [lenTo_scale p, (Rescale.scales x.Field p).lenTo_map]

theorem len_scale (p : 0 < c) : (x.scale c).len a = .ofReal c * x.len a := by rw [scale_eq_pt p]; simp [(Rescale.scales x.Field p).len_map]
theorem rks_scale (p : 0 < c) : rks s (x.scale c a) = rks (s / c) (x a) := by rw [scale_eq_pt p]; simp [(Rescale.scales x.Field p).rks_map]
theorem v_scale (p : 0 < c) : v (x.scale c a) = c * v (x a) := by rw [scale_eq_pt p]; simp [(Rescale.scales x.Field p).v_map]

theorem within_scale (p : 0 < c) : Within s s' (x.scale c a) ↔ Within (s / c) (s' / c) (x a) := by
  rw [scale_eq_pt p]; simp [(Rescale.scales x.Field p).within_iff]

@[simp] theorem scale_one : x.scale 1 = x := by ext; simp [lenTo_scale]

theorem scale_scale (p : 0 < c) (p' : 0 < c') : (x.scale c').scale c = x.scale (c * c') := by
  ext; simp [lenTo_scale, p, p', mul_assoc, div_div]

theorem comap_scale (p : 0 < c) (φ : R' →ᵣ R) : (x.scale c).comap φ = (x.comap φ).scale c := by ext; simp [lenTo_scale p]

theorem continuous_scale (p : 0 < c) : Continuous (scale c : Pt R → Pt R) :=
  continuous_iff.2 fun s a => by simp only [lenTo_scale p]; fun_prop

theorem continuousOn_scale : ContinuousOn (fun p : ℝ × Pt R => p.2.scale p.1) {p | 0 < p.1} := by
  simp only [isEmbedding_lenTo.continuousOn_iff, continuousOn_pi]
  exact fun s a => (continuousOn_fst.mul ((continuous_lenTo₂ a).comp_continuousOn (continuousOn_snd.prodMk
    ((continuousOn_const (c := s)).div continuousOn_fst fun _ => ne_of_gt)))).congr fun _ p => lenTo_scale p

end QuaternionForms.Pt
