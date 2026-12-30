import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Origin

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Green
open scoped ENNReal PowerSeries

variable {F E E' D R R' κ : Type} [VField F] [VComplete F] [VField E] [VField E'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [NRing R] [NRing R'] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {S : Scaling F D} (Δ : Disc S) {B C P Q : Profile D} {σ : D} {s r : ℝ} {a : Pair F}

namespace Disc

section
variable (x y : Point c) {p : Pt R}

theorem greenAt_comap (φ : R →ᵣ R') (p : Pt R') : Δ.greenAt x y (p.comap φ) = Δ.greenAt (x.map φ) (y.map φ) p := by
  simp only [PreDisc.greenAt, Pt.comap_comap]; congr 2; exact NHom.ext fun a => (pair_map φ x y a).symm

theorem greenAt_pt (φ : R →ᵣ 𝒪 E) : Δ.greenAt x y φ.pt = Δ.green (x.map φ) (y.map φ) := Δ.greenAt_comap x y φ (NHom.id _).pt
theorem greenAt_point_eq_green (φ : R →ᵣ 𝒪 E) : Δ.GAt P x y φ.pt = Δ.G P (x.map φ) (y.map φ) := by rw [PreDisc.GAt, greenAt_pt]; rfl
theorem greenAt_eq : Δ.greenAt x y p = Δ.green (x.map p.hom) (y.map p.hom) := by rw [← greenAt_pt, p.pt_hom]
theorem greenAt_eq_green_map : Δ.GAt P x y p = Δ.G P (x.map p.hom) (y.map p.hom) := by rw [← greenAt_point_eq_green, p.pt_hom]
theorem greenAt_comap₂ (φ : R →ᵣ R') (p : Pt R') : Δ.GAt P x y (p.comap φ) = Δ.GAt P (x.map φ) (y.map φ) p := by rw [PreDisc.GAt, greenAt_comap]; rfl

theorem greenAt_scale (h : 0 < s) : Δ.greenAt x y (p.scale s) = ENNReal.ofReal s • Δ.greenAt x y p := by
  have d : (Rescale.int p.Field s).depth = .ofReal s := (Rescale.scales _ h).depth_int
  rw [Pt.scale_eq_pt h, ← Pt.comap_pt, greenAt_comap, greenAt_pt, Δ.green_map _ (by simp [d, h]) (by simp [d]), d, greenAt_eq]

theorem greenAt_scale₂ (h : 0 < s) : Δ.GAt P x y (p.scale s) = .ofReal s * Δ.GAt P x y p := by simp [PreDisc.GAt, Δ.greenAt_scale x y h]

theorem isPotential_greenAt (K : Set (Pt R)) : IsPot K (Δ.GAt P x y) := by
  obtain ⟨a, l, u, -⟩ := Valued.Depth.exists_len_one (E := F)
  have t (x : Point c) : IsPot univ x.depthAt := (IsPot.len (x a)).congr fun p _ => by
    simpa [l] using! NHom.len_depth (x := (x.map p.hom).hom) (.inr u)
  obtain ⟨A, mono, step, le, lim⟩ := P.exists_seq_inside
  choose f _ h using fun n => Δ.exists_eqn (step (2 * n)) ()
  refine ((IsPot.of_pos (u := Δ.GAt P x y) isClosed_univ ((t x).min (t y)) (Potential.of_seq (fun n p => p.lenTo n (x.pair y (f n)))
    (fun n => .lenTo _ _) fun p ⟨_, d⟩ => ?_)).congr fun p _ => indicator_apply_eq_self.2 fun d => ?_).mono (subset_univ K)
  swap
  · rw [greenAt_eq_green_map, G_of_depth]; simpa [or_iff_not_imp_left, pos_iff_ne_zero] using! d
  obtain ⟨d, d'⟩ := lt_min_iff.1 d
  simp only [greenAt_eq_green_map, ← Pt.lenTo_hom, ← pair_map]
  have up n {Q} (l : A (2 * n + 1) ⋐ Q) := (lenTo_le_len n _).trans (Δ.len_le_G (h n).spans l d.ne' d'.ne')
  have low {n : ℕ} {r : ℝ} (o : 0 ≤ r) (l : r ≤ n) (k : .ofReal r ≤ Δ.G (A (2 * n)) (x.map p.hom) (y.map p.hom)) :=
    (lenTo_eq_self o (le_trans (by simp) ((EReal.coe_ennreal_le_coe_ennreal_iff.2 k).trans (Δ.G_le_v (h n).vanishes)))).ge.trans (lenTo_mono _ l)
  refine ⟨monotone_nat_of_le_succ fun n => low (lenTo_nonneg ..) ((lenTo_le n.cast_nonneg _).trans (by simp)) (up n (step _)),
    (iSup_le fun n => up n (le _)).antisymm (ENNReal.le_of_forall_nnreal_lt fun r k => ?_)⟩
  obtain ⟨n, k, l⟩ := ((lim.eventually (Profile.lowerSemicontinuous_lintegral _ P r k)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (r : ℝ))).exists
  rw [← ENNReal.ofReal_coe_nnreal] at k ⊢
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (low r.2 l (k.le.trans (Δ.G_mono (mono (by omega))))))

theorem lowerSemicontinuous_greenAt : LowerSemicontinuous (Δ.GAt P x y) := (Δ.isPotential_greenAt x y _).lowerSemicontinuous
theorem baire_greenAt : Baire (Δ.GAt P x y) := (Δ.isPotential_greenAt x y _).baire

theorem continuousAt_greenAt (d : x.depthAt p ≠ 0) (d' : y.depthAt p ≠ 0) (h : ∀ σ ∈ frontier {σ | 0 < P σ}, ¬x.EqAt (S.move σ y) p) :
    ContinuousAt (Δ.GAt P x y) p := by
  refine continuousAt_iff_lower_upperSemicontinuousAt.2 ⟨Δ.lowerSemicontinuous_greenAt x y p, fun r l => ?_⟩
  have l := (Δ.greenAt_eq_green_map x y).symm.trans_lt l
  have c := Profile.continuousAt_lintegral (P := P) (isOpen_ne (S := S) d' (x.map p.hom)) (fun K s c => Δ.green_lt_top c s) fun σ m k =>
    h σ ⟨closure_mono (fun _ => Profile.pos_iff.2) m, fun i => l.ne_top (Δ.G_pole d' k (interior_subset i :))⟩ k
  obtain ⟨Q, i, l⟩ := (P.frequently_outside.and_eventually (c.eventually (gt_mem_nhds l))).exists
  obtain ⟨f, k, m⟩ := exists_le_lower Δ i (x.map p.hom) (y.map p.hom)
  rw [← (spec Δ d d').2, pair_map] at m
  filter_upwards [Pt.upperSemicontinuous_v (x.pair y f) p r (((v_le_ell _).trans_eq (ell_eq_len (𝒪.v_nonneg _))).trans_lt (mod_cast m.trans_lt l))] with q l
  rw [greenAt_eq_green_map]; exact EReal.coe_ennreal_lt_coe_ennreal_iff.1 ((Δ.G_le_v k).trans_lt (by rwa [pair_map]))

end

theorem G_boundary (P : Profile D) {ε : ℝ} (h : 0 < ε) : ∃ δ > 0, ∀ (E : Type) [VField E] (e : Const F →ᵣ 𝒪 E) (x y : Point e),
    x.depth ≤ .ofReal δ * y.depth → Δ.G P x y ∈ Icc (.ofReal (P.mass - ε) * x.depth) (.ofReal (P.mass + ε) * x.depth) := by
  obtain rfl | n := eq_or_ne P 0
  · exact ⟨1, one_pos, by simp [h.le]⟩
  let X := ConfigurationRing.var F (0 : Fin 2); let Y := ConfigurationRing.var F (1 : Fin 2)
  obtain ⟨N, l⟩ := exists_subset_nhds_of_compactSpace (V := fun N : ℕ => {p | X.depthAt p = 1 ∧ N ≤ Y.depthAt p})
    (U := Δ.GAt P X Y ⁻¹' Icc (.ofReal (P.mass - ε)) (.ofReal (P.mass + ε)))
    (Antitone.directed_ge fun _ _ l _ => And.imp_right (le_trans (mod_cast l)))
    (fun N => (isClosed_eq X.continuous_depthAt continuous_const).and (isClosed_le continuous_const Y.continuous_depthAt)) <| mem_nhdsSet_iff_forall.2 fun p m => by
      have o := (mem_iInter.1 m 0).1
      have t : Y.depthAt p = ∞ := top_unique (ENNReal.iSup_natCast ▸ iSup_le fun N => (mem_iInter.1 m N).2)
      refine Δ.continuousAt_greenAt X Y (by simp [o]) (by simp [t]) (fun σ _ k => ?_) ?_
      · simpa [o, t, (expPosition_pos σ).not_ge] using show X.depthAt p = (S.move σ Y).depthAt p from congrArg Point.depth k
      rw [greenAt_eq_green_map, Δ.G_origin_right t, show (X.map p.hom).depth = 1 from o]
      have := Profile.mass_pos.2 n
      apply Icc_mem_nhds <;> rw [mul_one, ENNReal.ofReal_lt_ofReal_iff] <;> linarith
  refine ⟨(N + 1 : ℝ)⁻¹, by positivity, fun E _ e x y k => ?_⟩
  obtain d | d | ⟨t, p, d⟩ := Valued.Depth.three x.depth
  · simp [G_of_depth Δ (.inl d), d]
  · rw [Δ.G_origin_right (by by_contra n; exact ne_top_of_le_ne_top (by finiteness) k d)]; constructor <;> gcongr <;> linarith
  have o : ENNReal.ofReal t⁻¹ * x.depth = 1 := by rw [d, ← ENNReal.ofReal_mul (by positivity)]; simp [p.ne']
  have := @l ((x.pair y).pt.scale t⁻¹)
  simp only [mem_ofPred_eq, mem_preimage, Point.depthAt_scale _ (inv_pos.2 p), Δ.greenAt_scale₂ _ _ (inv_pos.2 p), X, Y, depthAt_pair] at this
  obtain ⟨a, b⟩ := this ⟨o, by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.mul_le_iff_le_inv (by simp; positivity) (by simp)] at k
    change _ ≤ _ * y.depth
    grw [← k, mul_left_comm, o]; simp [ENNReal.ofReal_add]⟩
  have e : Δ.G P x y = .ofReal t⁻¹ * Δ.GAt P X Y (x.pair y).pt * x.depth := by
    rw [mul_right_comm, o, one_mul, PreDisc.GAt, PreDisc.greenAt, show X.pair Y = .id _ from ConfigurationRing.hom_ext (by simp) (by simp [X, Y])]; rfl
  rw [e]; constructor <;> gcongr

end Disc
end QuaternionForms
