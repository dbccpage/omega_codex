import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.Flat
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.CommutingTranslations
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.Main
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.CommonFunctions

noncomputable section
namespace SteinbergForms.Canonical.Folding.Flats
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors

section
variable [SteinbergRankThree.Datum] {d : ℕ} [d.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre d K} {X : Target Y} {O : Set X.G} {U : Set Site} {N : ℕ} {w u : Width} {ε ρ t : ℝ}
  {B : Y.Pt → K.Sub Unit} {κ : Y.Pt → SteinbergRankThree.Bop K} {s : Scales}

theorem Flat.exists_line (h : Flat X O U N w ((s.chart Y).weight fun _ => ρ) ((s.chart Y).weight w) ε ρ t B κ) {v t'} (l : ρ ≤ v) (k : t + ρ ≤ t') :
    ∃ (A : _) (ℓ : Line X U A (w + fun _ => ε) (1 / N) ε), (∀ j, (ℓ.χ j).supp ⊆ O) ∧ IsExpr X A ∧ B ≤ A ∧
      Base Y A (Divisor.deg (s.div (n := d) fun _ => v)) (Divisor.deg (s.div (n := d) w)) κ ∧ 1 - 2 * ρ ≤ N * (Y.gauss.mean fun y => exc ⊤ (A y)) ∧
      N * (Y.gauss.mean fun y => gens (ball t') ((κ y).lattice ⊔ sub (A y))) ≤ ρ := by
  obtain ⟨A, ℓ, -, o, expr, le, near⟩ := h.lined
  rw [le_div_iff₀' (Nat.cast_pos.2 h.pos)] at near
  refine ⟨A, ℓ, o, expr, le, ((h.sect.mono h.sect.off ℓ.fam le_rfl le).weaken (fun i => ?_) fun _ => ?_).base, ?_,
    le_trans (mul_le_mul_of_nonneg_left (Weight.mono _ fun y => gens_mono (ball_le_ball k) (sup_le_sup_left (sub.mono (le y)) _)) N.cast_nonneg) h.lower⟩
  · simpa [Scales.div] using! mul_le_mul_of_nonneg_left l (s.pos i).le
  · simp [Scales.div, Chart.weight]
  have := Y.gauss.mean.mono fun y => (h.rank y).1.trans (mul_le_mul_of_nonneg_left (excess_triangle₄ ⊤ (A y) (B y)) N.cast_nonneg)
  rw [mean_const, Weight.const_mul, Weight.map_add] at this; linarith

theorem Flat.isFlat (h : Flat X O U N w ((s.chart Y).weight fun _ => ρ) ((s.chart Y).weight w) ε ρ t B κ) {Θ} (p : 0 ≤ Θ) (l : t ≤ Θ) (a : ρ ≤ ε) (b : Θ * ρ ≤ ε) :
    (s.chart Y).IsFlat N t ε w B κ where
  reads := h.sect.fam.reads
  base := (h.sect.weaken (fun i => mul_le_mul_of_nonneg_left a (s.pos i).le) le_rfl).base
  rank := (Y.gauss.mean.mono fun y => (abs_of_nonpos (sub_nonpos.2 (h.rank y).2)).trans_le (by linarith [(h.rank y).1])).trans (mean_const _ ε).le
  lower := le_trans (mul_le_mul_of_nonneg_left (Y.gauss.mean.mono fun y => gens_mono (ball_le_ball (by linarith)) le_rfl) N.cast_nonneg) (h.lower.trans a)
  upper := h.upper.trans a
  short := by
    grw [← b, ← h.upper, mul_left_comm, ← Y.gauss.mean.const_mul (c := Θ)]
    refine mul_le_mul_of_nonneg_left (Y.gauss.mean.mono_ae (h.sect.ae.mono fun y i => ?_)) N.cast_nonneg
    exact (dep_eq i _).trans_le (len_le_mul_gens p (le_sup_of_le_left (((twist Θ).mono i).trans (by simpa using ball_le_ball (K := K) (ι := Unit) l))))

end

section
variable {d : ℕ} [d.AtLeastTwo] {G : DimGroup} {Φ ι : Type} [Group Φ] [TopologicalSpace Φ] {E Ω : Lin} [Tensor E] [Complete E] [Tensor Ω] [Complete Ω] [IsRich Ω]
  {𝓕 : Functions G Φ E Ω} {𝓜 : 𝓕.Framed} {l : Leg d 𝓜} (h : AreFlat fun _ : Bool => l)
set_option linter.unusedSectionVars false
include h

theorem AreFlat.deep : letI := l.datum; Deep l.X l.s := fun k pk ε pε => by
  let := l.datum
  obtain ⟨Θ, p, h⟩ := h (fun _ => k) (fun _ => pk) _ (mul_pos pε pk) _ fun _ => univ_mem
  refine ⟨Θ + ε * k, by positivity, fun η pη S cS => ?_⟩
  obtain ⟨ρ, pρ, a, b⟩ := ((eventually_le_nhds (mul_pos pε pk)).and (eventually_le_nhds (div_pos pη three_pos))).exists_gt
  obtain ⟨N, U, B, -, off, h⟩ := h ρ pρ S cS
  obtain ⟨t, le, κ, h⟩ := h true
  obtain ⟨A, ℓ, -, expr, -, base, rank, lower⟩ := h.exists_line a (add_le_add le a)
  have pos := (Nat.cast_pos (α := ℝ)).2 h.pos
  refine ⟨U, A, 1 / N, κ, off, ⟨by positivity, ⟨{ ℓ with width_le := ℓ.width_le.trans fun _ => by simp [add_mul] }⟩, h.sect.on, base⟩, expr, ?_⟩
  rw [Weight.map_add, Weight.map_sub, mean_const, mul_one_div, le_div_iff₀' pos]; linarith [mul_one_div_cancel pos.ne']

theorem AreFlat.cores : letI := l.datum; Cores.Flats l.X l.s := by
  let := l.datum
  have key {O U N w ε ρ t B κ v a b} (h : Flat l.X O U N w (l.weight fun _ => ρ) (l.weight w) ε ρ t B κ) (p : 0 < ρ) (x : ρ ≤ v) (y : t + ρ ≤ b) (z : ρ ≤ ε / 2)
      (e : a = t ∨ a = 0) : ∃ A, Cores.IsFlat l.X l.s U O N w v ε a b A κ := by
    obtain ⟨A, ℓ, o, expr, le, base, rank, lower⟩ := h.exists_line x y
    refine ⟨A, ⟨{ ℓ with rk_le := ℓ.rk_le.trans (by gcongr; linarith) }, o⟩, expr, h.sect.on, base, by linarith, by linarith,
      le_trans (mul_le_mul_of_nonneg_left (Weight.mono_ae _ (h.sect.ae.mono fun q i => ?_)) N.cast_nonneg) (h.upper.trans (by linarith))⟩
    obtain rfl | rfl := e
    exacts [gens_anti _ (sup_le_sup_left (sub.mono (le q)) _), (gens_of_le (le_sup_of_le_left i)).trans_le (gens_nonneg ..)]
  refine ⟨fun w pw ε p O o S cS => ?_, fun k pk ε p => ?_⟩
  · obtain ⟨N, U, B, -, off, h⟩ := (h w pw ε p _ fun _ => o).choose_spec.2 _ (half_pos p) S cS
    obtain ⟨t, -, κ, h⟩ := h true
    obtain ⟨A, h⟩ := key (b := t + ε) h (half_pos p) (half_le_self p.le) (by linarith) le_rfl (.inl rfl)
    exact ⟨U, N, t, A, κ, off, h⟩
  obtain ⟨Θ, -, h⟩ := h (fun _ => k) (fun _ => pk) ε p _ fun _ => univ_mem
  refine ⟨Θ + ε / 2, fun v pv S cS => ?_⟩
  obtain ⟨N, U, B, -, off, h⟩ := h _ (lt_min pv (half_pos p)) S cS
  obtain ⟨t, le, κ, h⟩ := h true
  obtain ⟨A, h⟩ := key h (lt_min pv (half_pos p)) inf_le_left (add_le_add le inf_le_right) inf_le_right (.inr rfl)
  exact ⟨U, N, A, κ, off, h⟩

end

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Canonical.Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [IsRich E'] [IsRich Fn] [𝓜.S.Generating] [𝓜.S.Smooth]
set_option linter.unusedSectionVars false

section
variable [SteinbergRankThree.Datum] {A : Approach X 𝒱} (L : A.Limit) (s : Φ)

theorem faithful : Faithful (L.coverings s) (L := L.fibre) (L.gauss.twist s (.refl _)).val (L.const s) where
  field := 𝓜.field_eq
  eq x B := (L.val_coverings s x B).symm
  const x _ _ B m := by
    obtain ⟨B, rfl⟩ := 𝓕.const.range_apply.1 (𝓜.const_eq ▸ m)
    exact ((L.gauss.twist s (.refl _)).val_const x B).trans (L.const_eq s B).symm
  rank f B := le_of_forall_sub_le fun ε p => by
    obtain ⟨t, pt, h⟩ := L.test_flow s f B p
    have one : 𝓕.Fr (fun _ => 0) = 1 := by simpa using! 𝓕.Fr_add 0 0
    refine (mean_const L.fibre.gauss.mean _).ge.trans (Weight.mono_ae _ ((h 0).mono fun y h => ?_))
    rw [one, Action.one_apply] at h; exact h.trans (test_le_rk_map _ _ (mul_pos pt (Real.exp_pos 0)))

abbrev leg : Leg n 𝓜 :=
  ⟨L.target s, ⟨(L.chart s).scale, A.swap, (L.chart s).scale_pos⟩, _, (faithful L s).shows, fun γ g => ∀ i, Mixing ((L.coverings s).map i) γ g⟩

theorem supplies {N Z ℛ} (mem : N ∈ 𝓜.v.frames) (one : N.width = 1) (const : 𝓜.v.const Z) (compl : IsCompl N.space Z)
    (h : ∀ s, Tight 𝓜 L.𝒰 (L.coverings s).map (fun i => L.c * A.M (L.π i)) (A.widths s) N ℛ) : (leg L s).Supplies N Z ℛ := fun w pw e pe => by
  filter_upwards [h (𝓕.Fr (Real.log <| w ·) * s) Z const compl e pe, Cell.thin_ne_zero, 𝓜.S.thin_fits (𝓜.v.subset mem)] with ψ ⟨a, θ, p, h⟩ z fit
  refine ⟨a, θ, p, h.mono fun r h J _ _ g γ pγ mix => ?_⟩
  have point (s i y) (B : Fn.Sub Unit) : Canonical.Map.point ((L.coverings s).map i) y B = (A.fibre (L.π i)).map y (𝓕.act s B) :=
    (Mapping.emb_onField ..).trans congr($(A.map_mapping ..) B)
  have width : A.widths (𝓕.Fr (Real.log <| w ·) * s) N.width = (leg L s).weight w := funext fun k => (A.width_eq _ k).trans <| by
    simp [one, 𝓕.scale_mul, 𝓕.scale_Fr, Real.exp_log (pw _), Chart.weight]; ring
  have k := spread (L.coverings s) L.fibre (B := 𝓕.act (𝓕.Fr ((fun _ => r) + (Real.log <| w ·))) (N.K 𝓜.v.pt ψ ⊔ Z)) (𝓜.field_eq ▸ trivial)
    (.trans (by rw [excess_of_ge₂ le_top, excess_of_ge₂ le_top, Emb.rk_eq]) (excess_top_twigKernel_sup_eq_area compl fit)) (mul_pos N.unit_pos (Cell.area_pos.2 z)) (mul_pos p (Real.exp_pos r)) (by positivity) pe.1.le mix
    (a := Real.exp r • a) (w := (Real.exp r * (1 - e)) • (leg L s).weight w) (by simpa only [point, width, 𝓕.Fr_add, Action.mul_apply] using h)
  simp only [L.val_coverings, mul_div_cancel₀ γ (show (5 : ℝ) ≠ 0 by simp)] at k
  exact k

variable {S : Finset (Ideles.Place F)} {H : Subgroup LeafGroup} (h : Usable S H) (mem : A.G.c.𝔭.place ∈ S)
include h mem

theorem Usable.lift {g} (k : g ∈ H) (i) : letI := ((L.coverings s).map i).action; ∃ x, (((L.coverings s).map i).φ.act (x, 1))⁻¹ = g := by
  obtain ⟨x, e⟩ := h.lifts mem (h.conj (X.L.proj s).1.2⁻¹ (inv_mem k))
  refine ⟨x, inv_eq_iff_eq_inv.2 ((A.act_mapping ..).trans ?_)⟩
  rw [ContinuousMulEquiv.symm_apply_eq, X.ext.scaling_eq]; exact e

theorem Usable.mixing {γ} (p : 0 < γ) : ∃ (k : ℕ) (g : Fin (k + 1) → 𝔾c), (∀ j, g j ∈ H) ∧ ∀ i, Mixing ((L.coverings s).map i) γ g := by
  obtain ⟨k, x, inside, mix⟩ := h.mixes mem (half_pos p)
  refine ⟨k, fun j => ((𝓕.scaling s).aut.symm (Filling.Map.toModel A.G.c (x j, 1)))⁻¹, fun j => inv_mem (X.ext.scaling_eq s ▸ h.conj (X.L.proj s).1.2 (inside j)),
    fun i => ⟨x, fun _ => congrArg _ (A.act_mapping ..), fun E f m t pt => ?_⟩⟩
  have := (A.fibre (L.π i)).stationary.mixes (A.fibre _).irreducible mix p 1 0 E f m 0 t
  simp only [(A.fibre (L.π i)).Y.toric.vertex_zero, sub_zero, abs_of_nonneg pt] at this
  simp only [Finset.expect_eq_sum_div_card, Finset.card_fin, Nat.cast_succ]; exact this

end

theorem both {d : Bool → SteinbergRankThree.Datum} {A : ∀ p, letI := d p; Approach X 𝒱} (L : ∀ p, letI := d p; (A p).Limit) (s : Bool → Φ) :
    AreFlat fun p => letI := d p; leg (L p) (s p) := by
  classical
  obtain ⟨N, mem, one⟩ := 𝓜.v.exists_frame (w := 1) fun _ => one_pos
  obtain ⟨Z, const, compl⟩ : ∃ Z, 𝓜.v.const Z ∧ IsCompl N.space Z := by
    obtain ⟨B, e⟩ := 𝓕.const.range_apply.1 (𝓜.const_eq ▸ 𝓜.v.const_space mem)
    obtain ⟨Z, c⟩ := Laurent.exists_isCompl_of_richOperatorField IsRich.out B
    exact ⟨𝓕.const Z, 𝓜.const_eq.ge (𝓕.const.range_self Z), e ▸ .of_eq (by rw [← Hom.map_inf, c.inf_eq_bot]; simp) (by rw [← Hom.map_sup, c.sup_eq_top]; simp)⟩
  refine areFlat mem one const compl scales_le (fun p => letI := d p; supplies _ _ mem one const compl ((L p).tight · mem one.ge))
    (fun _ => frequently_tiled nonempty_level) fun γ pγ => ?_
  obtain ⟨H, use, comm⟩ := exists_usable (Finset.univ.image fun p => letI := d p; (A p).G.c.𝔭.place)
  have lift (p) {q} (g) := letI := d p; (use q).lift (L p) (s p) (g := g) (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩)
  choose k g inside mix using fun p => letI := d p; (use p).mixing (L p) (s p) (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩) pγ
  refine ⟨_ × _, inferInstance, inferInstance, fun j => g true j.1 * g false j.2, fun _ => by simp [(use _).real (inside ..)], Bool.forall_bool.2 ⟨fun i => ?_, fun i => ?_⟩⟩
  · exact letI := d false; (mix false i).mul (fun j => lift _ _ (inside true j) i) (.refl _)
  rw [funext fun j : _ × _ => (comm _ (inside true j.1) _ (inside false j.2)).eq]
  exact letI := d true; (mix true i).mul (fun j => lift _ _ (inside false j) i) (.prodComm ..)

theorem deep [SteinbergRankThree.Datum] {A : Approach X 𝒱} (L : A.Limit) (s) : Deep (L.target s) (leg L s).s := (both (d := fun _ => ‹_›) (fun _ => L) fun _ => s).deep

theorem cores [SteinbergRankThree.Datum] {A : Approach X 𝒱} (L : A.Limit) (s) : Cores.Flats (L.target s) (leg L s).s := (both (d := fun _ => ‹_›) (fun _ => L) fun _ => s).cores

theorem flats {R : Bool → TransportedApproach X 𝒱} {L : ∀ p, (R p).Limit} (G : TransportedApproach.Ground L) (k : TransportedApproach.Linked R) : (Twigs.of (G.carries k)).Flats := fun w pw δ pδ S cS => by
  obtain ⟨Θ, pΘ, h⟩ := both (d := (R · |>.datum)) L (R · |>.s) w pw δ pδ _ fun _ => univ_mem
  obtain ⟨N, U, B, cU, off, h⟩ := h _ (lt_min pδ (div_pos pδ pΘ)) S cS
  choose t le κ h using h
  refine ⟨N, U, fun p x => (L p).gauss.val x B, cU, off, ⟨(G.mem k B).pow _, fun p => ?_⟩, fun p => ?_⟩ <;> let := (R p).datum
  · have pos := (Nat.cast_pos (α := ℝ)).2 (h p).pos
    exact ⟨((leg (L p) (R p).s).shows.approx B).pow, (h p).lined.isLine (by rw [mul_one_div_cancel pos.ne']; linarith) ((mul_div_cancel₀ _ pos.ne').trans_le inf_le_left)⟩
  exact ⟨t p, κ p, fun y => ⟨(h p).sect.fam.on y, (h p).sect.on y⟩, (h p).isFlat pΘ.le (le p) inf_le_left ((le_div_iff₀' pΘ).1 inf_le_right)⟩

end SteinbergForms.Canonical.Folding.Flats
