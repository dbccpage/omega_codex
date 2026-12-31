import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.LatticeMeasure
import Gln.GaussianModel.QuaternionForms.Disc.Equation.TheoremsPart02

noncomputable section
namespace QuaternionForms.Green
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries

variable {F E D R R' κ : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing R']
  {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {S : Scaling F D} {P Q : Profile D} {σ : D} {s : ℝ} {a b : Pair F} {x y : Point e}

theorem separated {a b : 𝒪 E} (h : a ∣ b) (p : a ⫫ b) (s) : rks s (a : E) = 1 ∨ rks s (b : E) = 0 := by
  have := (IsRow.of_divides (𝒪.coe_divides.2 h)).rks_eq (by apart) s
  exact (mul_eq_zero.1 (show (rks s (a : E) - 1) * rks s (b : E) = 0 by linarith)).imp_left sub_eq_zero.1

theorem mem_support {ι : D → Pt R} (h : Continuous ι) (k : σ ∈ tsupport P) (m : ℕ) : ι σ ∈ (((m + 1 : ℝ≥0∞)⁻¹ • P.measure).map ι).support := by
  rw [← P.support_measure, Measure.mem_support_iff_forall] at k
  exact (Measure.mem_support_iff_forall _).2 fun U n => lt_of_lt_of_le (by simpa using k _ (h.continuousAt n)) (Measure.le_map_apply h.aemeasurable U)

theorem isOpen_ne (d : y.depth ≠ 0) (x : Point e) : IsOpen {σ | x ≠ S.move σ y} := by
  simpa only [ev_injective.ne_iff] using isOpen_ne_fun (continuous_const (y := (ev x).pt)) (continuous_ev S d)

theorem thin_singular (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (h : ∀ σ ∈ tsupport P, x ≠ S.move σ y) : ∀ᶠ α : Profile D in Profile.thin 1, ∀ r r' : ℝ≥0∞,
    (r • P.measure).map (fun σ => (ev (S.move σ y)).pt) ⟂ₘ (r' • α.measure).map fun σ => (ev (S.move σ x)).pt := by
  have k := (P.isCompact_tsupport.image (continuous_ev S d')).isClosed
  filter_upwards [Profile.thin_subset ((k.isOpen_compl.preimage (continuous_ev S d)).mem_nhds (x := 1)
    fun ⟨σ, m, i⟩ => h σ m (by simpa using (ev_injective i).symm))] with α l r r'
  refine ⟨_, k.measurableSet.compl, ?_, ?_⟩
  · exact (mem_ae_map_iff (continuous_ev S d').aemeasurable k.measurableSet).2
      (Measure.ae_smul_measure (P.ae_pos.mono fun σ p => mem_image_of_mem _ (Profile.mem_tsupport p)) r)
  · exact (mem_ae_map_iff (continuous_ev S d).aemeasurable k.measurableSet.compl).2
      (Measure.ae_smul_measure (α.ae_pos.mono fun σ p => l (Profile.mem_tsupport p)) r')

theorem pair_map (φ : R →ᵣ R') (x y : Point c) (a) : (x.map φ).pair (y.map φ) a = φ (x.pair y a) := by
  rw [← NHom.comp_apply]; congr 1; exact ConfigurationRing.hom_ext (by simp) (by simp)

theorem pair_swap (x y : Point c) (a) : y.pair x ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0) a) = x.pair y a := by
  rw [← NHom.comp_apply]; congr 1; exact ConfigurationRing.hom_ext (by simp) (by simp)

theorem depth_map {E' : Type} [VField E'] (φ : 𝒪 E →ᵣ 𝒪 E') (h : φ.depth ≠ 0) (x : Point e) : (x.map φ).depth = φ.depth * x.depth :=
  x.hom.depth_comp φ (.inr h)

variable [VComplete F] (Δ : Disc S)

def atO : Pair F →ᵣ 𝒪 F := (Point.id F).pair (Δ.residue.origin _)

abbrev red (P : Profile D) : RIdeal (Const F)⟦X⟧ := Δ.ker P (Δ.residue.origin (.id _))

theorem pair_origin (h : y.depth = ∞) (a) : x.pair y a = x (atO Δ a) := by
  rw [← NHom.comp_apply, Δ.residue.depth_eq_top_iff.1 h]; congr 1; exact ConfigurationRing.hom_ext (by simp [atO]) (by simp [atO])

omit [VComplete F] in
@[simp] theorem red_comp (h : ConstResidue F) : h.red.comp (𝒪.ofConst F) = .id _ := NHom.ext (by simp)

theorem series_origin : ∀ᶠ a in far, (Δ.residue.origin (.id _)).hom.series (Δ.pair a) = Δ.act (atO Δ a) := by
  refine far_pair (((Δ.residue.origin (.id _)).hom.series.toRingHom.comp Δ.pair.toRingHom).eqLocus (Δ.act.toRingHom.comp (atO Δ).toRingHom)) ?_ ?_
  · filter_upwards [far_apart (Δ.frames 0)] with a p
    simp [atO, Δ.pair_fst p, Δ.actOver_apply]
  · filter_upwards [far_apart (Δ.frames 0), far_apart Δ.frame] with a p q
    simp [atO, Δ.pair_snd p, Δ.const (NHom.apart _ q)]

theorem ker_eq_push (c : Const F →ᵣ R) : Δ.ker P (Δ.residue.origin c) = RIdeal.push c.series (red Δ P) := Δ.ker_map (Δ.residue.origin (.id _)) c

theorem basis_red [Fintype κ] {p : κ → Const F} {b} (h : IsConstBasis (Δ.ker P (Δ.residue.origin (𝒪.ofConst F))) p b) : IsBasisMod C (red Δ P) p b where
  idem i := by simpa using congrArg Δ.residue.red (h.idem i)
  mul i := by simpa using congrArg Δ.residue.red.series (h.mul i)
  span f := by
    obtain ⟨r, m⟩ := h.span ((𝒪.ofConst F).series f)
    have : Δ.ker P (Δ.residue.origin (𝒪.ofConst F)) ≤ RIdeal.pull Δ.residue.red.series (red Δ P) := by rw [ker_eq_push, RIdeal.push_le]; simp
    exact ⟨fun i => Δ.residue.red (r i), by simpa using this m⟩
  free r m i := by
    simpa using congrArg Δ.residue.red (h.free (fun i => 𝒪.ofConst F (r i)) (by rw [ker_eq_push]; simpa using RIdeal.mem_push (φ := (𝒪.ofConst F).series) m) i)

theorem sub_zero' : P - 0 = P := by ext; simp

theorem rk_red : SRk ⊤ (red Δ P) = .ofReal P.mass := by
  obtain ⟨m, p, b, -, B⟩ := exists_basis Δ.toPreDisc P
  have d : (Δ.residue.origin (𝒪.ofConst F)).depth ≠ 0 := by rw [ConstResidue.depth_origin]; simp
  have := Δ.rk_ker (P := 0) (Q := P) d
  rw [Δ.ker_zero, rk_basis (B F _ _ d), sub_zero'] at this
  exact (rk_basis (basis_red Δ (B F _ _ d))).trans this

theorem len_le_mass_of_spans (h : Δ.Spans P a) : len (atO Δ a : F) ≤ .ofReal P.mass := by
  obtain ⟨g, o, p⟩ := far_copy ((series_origin Δ).and (far_apart Δ.frames)) a
  rw [← len_smul g, ← 𝒪.coe_smul, ← map_smul, len_eq_iSup, ← rk_red Δ]
  refine iSup_le fun n => ?_
  rw [← Δ.rk_order_sup (NHom.apart _ (Δ.apart_frame p)) n.cast_nonneg, ← o]
  exact SRk.anti_right (le_sup_of_le_right ((PreDisc.spans_smul.2 h).ker_le p _))

theorem mass_le_len_of_vanishes (h : Δ.Vanishes P a) (w : Within 0 s (atO Δ a : F)) : .ofReal P.mass ≤ len (atO Δ a : F) := by
  obtain ⟨g, o, p⟩ := far_copy ((series_origin Δ).and (far_apart Δ.frames)) a
  rw [← len_smul g, ← 𝒪.coe_smul, ← map_smul, ← rk_red Δ, ← Δ.rk_eq (NHom.apart _ (Δ.apart_frame p)) ⟨s, by simpa using w.smul g⟩, ← o]
  exact SRk.anti_right (img_le.2 ((PreDisc.vanishes_smul.2 h).mem_ker p _))

theorem compare_of_dvd (φ : Pair F →ᵣ 𝒪 E) (h : Δ.Spans Q b) (k : Δ.Vanishes Q a) {p : Pair F → Prop} (f : ∀ᶠ a in far, p a)
    (d : ∀ a b, p a → p b → Δ.Spans Q b → Δ.pair b ∣ Δ.pair a → φ b ∣ φ a) (s) : rks s (φ b : E) = 1 ∨ rks s (φ a : E) = 0 := by
  obtain ⟨g, p, q⟩ := far_copy (f.and (far_apart Δ.frames)) a
  obtain ⟨g', p', q', r⟩ := far_copy (f.and ((far_apart Δ.frames).and (far_apart (g • a)))) b
  simpa using separated (d _ _ p p' (by simpa) (mem_img.1 (h g' q' (k g q)))) (by apart) s

theorem compare_origin (h : Δ.Spans Q b) (k : Δ.Vanishes Q a) (t : y.depth = ∞) (s) : rks s (x.pair y b : E) = 1 ∨ rks s (x.pair y a : E) = 0 := by
  refine compare_of_dvd Δ _ h k ((series_origin Δ).and (far_hom (far_apart Δ.frame) (atO Δ))) (fun a b ⟨o, p⟩ ⟨o', p'⟩ _ d => ?_) s
  have d := o ▸ o' ▸ map_dvd (Δ.residue.origin (.id _)).hom.series d
  obtain ⟨γ, -, q, r⟩ := exists_isRow_apart (𝒪.coe_apart p') (𝒪.coe_apart p)
  let u := atO Δ b + atO Δ a * 𝒪.ofConst F γ
  have l : u ∣ atO Δ b := 𝒪.coe_divides.1 r.left
  have i : img (Δ.act (atO Δ b)) = img (Δ.act u) := img_eq_img.2 ⟨map_dvd _ l, by simpa [u] using d.mul_right _⟩
  rw [pair_origin Δ t, pair_origin Δ t]
  refine map_dvd _ ((Pt.dvd_of_rks_eq l (rks_eq_of_lenTo (by simp) u.2 fun s n => ?_)).trans (𝒪.coe_divides.1 r.right))
  rw [← ENNReal.ofReal_eq_ofReal_iff (by simp) (by simp), ← Δ.rk_order_sup p' n.le, i, Δ.rk_order_sup (by unfold u; apart) n.le]

theorem pair_eq_zero (h : Δ.Vanishes P a) (m : σ ∈ tsupport P) (y : Point c) : (S.move σ y).pair y a = 0 := by
  have d : (Point.id F).depth = 1 := NHom.depth_id
  obtain ⟨n, τ, J, j, μ⟩ := exists_lattice Δ.toPreDisc P (d ▸ one_ne_zero) (d ▸ ENNReal.one_ne_top)
  obtain ⟨f, -, w⟩ := j.exists_vector
  obtain ⟨g, ⟨w, q⟩, o, p⟩ := far_copy ((far_hom (w.and (far_apart τ)) (snd (.id F))).and ((action_snd Δ.toSeriesSpace (.id F)).and (far_apart Δ.frames))) a
  have := Act.eq_of_support (μ ▸ mem_support (continuous_ev S (d ▸ one_ne_zero)) m n) q zero_apart <| by
    rw [← w 0, o, (j.eq_zero _).2 (RIdeal.mul_mem (by simpa using h g p) f)]; simp
  rw [Pt.hom_pt_inj, ev_snd, map_zero, map_smul, smul_eq_zero_iff_eq] at this
  rw [pair_move, this, map_zero]

theorem len_jets [VComplete E] (P) (d : x.depth ≠ 0) (t : x.depth ≠ ∞) (y : Point e) :
    ∀ᶠ a in far, SLen ⊤ (Δ.ker P x ⊔ img (y.hom.series (Δ.pair a))) = ∫⁻ σ, len ((S.move σ x).pair y a : E) ∂P.measure := by
  obtain ⟨n, τ, J, j, μ⟩ := exists_lattice Δ.toPreDisc P d t
  filter_upwards [far_hom (j.len_eq.and (far_apart τ)) (snd y), action_snd Δ.toSeriesSpace y] with a ⟨l, p⟩ o
  rw [← o, l, Act.len_pad p, μ, lintegral_map (by fun_prop) (continuous_ev S d).measurable]
  simp [ENNReal.mul_inv_cancel_left]

theorem compare_finite [VComplete E] (h : Δ.Spans Q b) (k : Δ.Vanishes Q a) (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (t : x.depth ≠ ∞) (t' : y.depth ≠ ∞) (s) :
    rks s (x.pair y b : E) = 1 ∨ rks s (x.pair y a : E) = 0 := by
  by_cases! n : ∃ σ ∈ tsupport Q, x = S.move σ y
  · obtain ⟨σ, m, rfl⟩ := n; simp [pair_eq_zero Δ k m]
  obtain ⟨α, pos, sing⟩ := ((Profile.frequently_thin_pos 1).and_eventually (thin_singular d d' n)).exists
  obtain ⟨m, τ, J, j, μ⟩ := exists_lattice Δ.toPreDisc α d t
  obtain ⟨m', τ', J', j', μ'⟩ := exists_lattice Δ.toPreDisc Q d' t'
  obtain ⟨f, -, w⟩ := j.exists_vector
  have := hasConst_ext e
  refine compare_of_dvd Δ _ h k ((far_hom ((j.isUnit_pad j' (μ ▸ μ' ▸ sing _ _)).and (w.and (j.act.and (far_apart τ)))) (snd y)).and
    ((action_snd Δ.toSeriesSpace y).and (far_apart Δ.frames))) (fun a b ⟨⟨_, w, _, p⟩, o, _⟩ ⟨⟨u, _, i, p'⟩, o', q⟩ h ⟨r, k⟩ => ?_) s
  rw [← ev_snd, ← ev_snd, ← S.move_one x]
  exact (Pt.hom_pt_dvd _).1 <| Act.dvd_of_support (μ ▸ mem_support (continuous_ev S d) (Profile.mem_tsupport pos) m) p p' (u (le_sup_of_le_left (o' ▸ h.ker_le q y)))
    ⟨_, by rw [← w 0, o, k, map_mul y.hom.series, ← o', mul_assoc, i]⟩

theorem compare (h : Δ.Spans Q b) (k : Δ.Vanishes Q a) (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (s) :
    rks s (x.pair y b : E) = 1 ∨ rks s (x.pair y a : E) = 0 := by
  by_cases t' : y.depth = ∞
  · exact compare_origin Δ h k t' s
  by_cases t : x.depth = ∞
  · simpa only [pair_swap] using compare_origin (x := y) Δ (Δ.spans_swap h) k.swap t s
  obtain ⟨E', _, _, j, -⟩ := exists_scalars E
  have i (x : Point e) : (x.map j.int).depth = x.depth := by rw [depth_map] <;> simp
  simpa [pair_map] using compare_finite Δ h k ((i x).trans_ne d) ((i y).trans_ne d') ((i x).trans_ne t) ((i y).trans_ne t') s

theorem exists_ne_zero (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (n : ∀ σ ∈ tsupport P, x ≠ S.move σ y) : ∃ a, Δ.Vanishes P a ∧ x.pair y a ≠ 0 := by
  obtain ⟨Q, l, sub⟩ := Profile.exists_inside_subset (isOpen_ne (S := S) d' x) n
  obtain ⟨f, -, h⟩ := Δ.exists_eqn l ()
  have o {x y : Point e} {Q f} (h : Δ.Spans Q f) (t : x.depth ≠ ∞) (t' : y.depth = ∞) : x.pair y f ≠ 0 := by
    rw [pair_origin Δ t', map_ne_zero_iff _ (x.hom.depth_ne_top_iff.1 t)]
    intro z; simpa [z] using len_le_mass_of_spans Δ h
  by_cases t : x.depth = ∞ <;> by_cases t' : y.depth = ∞
  · obtain rfl : P = 0 := Profile.tsupport_eq_empty.1 <| eq_empty_of_forall_notMem fun σ m => n σ m <| by
      rw [Δ.residue.depth_eq_top_iff.1 t, Δ.residue.depth_eq_top_iff.1 t']; simp
    exact ⟨1, by simp [PreDisc.Vanishes], by simp⟩
  · exact ⟨f, h.vanishes, pair_swap x y f ▸ o (Δ.spans_swap h.spans) t' t⟩
  · exact ⟨f, h.vanishes, o h.spans t t'⟩
  obtain ⟨E', _, _, φ, -⟩ := exists_scalars E
  have i (x : Point e) : (x.map φ.int).depth = x.depth := by rw [depth_map] <;> simp
  obtain ⟨α, pos, fit, sing⟩ := ((Profile.thin_ne_zero 1).and (l.thin_left.and (thin_singular (S := S) (P := Q) (i x ▸ d) (i y ▸ d') fun σ m k =>
    sub m (Point.ext fun a => φ.int.depth_ne_top_iff.1 (by simp) (congrArg (·.hom a) k))))).exists
  obtain ⟨m, τ, J, j, μ⟩ := exists_lattice Δ.toPreDisc α (i x ▸ d) (i x ▸ t)
  obtain ⟨m', τ', J', j', μ'⟩ := exists_lattice Δ.toPreDisc Q (i y ▸ d') (i y ▸ t')
  by_contra! z
  obtain ⟨g, u⟩ := far_copy (j.isUnit_pad j' (μ ▸ μ' ▸ sing _ _)) 0
  have u := isUnit_iff_rank.1 (u (le_sup_of_le_right (Δ.ker_le_of_vanishes fit.fits fun a h => by rw [pair_map, z a h, map_zero])))
  have : τ.measure univ = 0 := by rw [Act.measure_univ]; simpa [Act.rank_pad] using u
  rw [μ, Measure.map_apply (continuous_ev S (i x ▸ d)).measurable .univ] at this
  simp [(Profile.mass_pos.2 pos).not_ge] at this

end QuaternionForms.Green
