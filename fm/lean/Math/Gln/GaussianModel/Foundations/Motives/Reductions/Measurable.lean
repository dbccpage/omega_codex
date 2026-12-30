import Gln.GaussianModel.Foundations.Motives.Reductions.LocalVolume
import Gln.GaussianModel.Foundations.Ultralimits.Product

noncomputable section
namespace GaussianFoundations.Motives
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {ι κ Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  (v : Ω → L.Place) (a : Ω → ℝ)

namespace Local

def Normal (Z : ∀ ω, (Loc (v ω) (a ω)).Sub ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (t : κ → Ω → ℝ) (f : Mat κ ι),
  (∀ k, Measurable (t k)) ∧ ∀ ω, 0 < a ω → Z ω = (redAt _ _ X ⊓ box fun k => twistAt _ _ (t k ω)).map f

variable {v a} in
theorem Normal.fibre (m : Measurable a) (g : Mat ι κ) {Z : ∀ ω, (Loc (v ω) (a ω)).Sub ι} {Y : ∀ ω, (Loc (v ω) (a ω)).Sub κ} :
    Normal v a Z → Normal v a Y → Normal v a fun ω => Z ω ⊓ (Y ω).comap g := by
  rintro ⟨α, _, X, t, f, h, e⟩ ⟨β, _, X', t', f', h', e'⟩
  refine ⟨_, inferInstance, (X.prod X').map (.pair (1 : Mat _ (α ⊕ β)) (f'.comp .snd - (g.comp f).comp .fst)),
    fun k ω => Sum.elim (Sum.elim (t · ω) (t' · ω)) (fun _ => a ω) k, (f.comp .fst).comp .fst, by simp [*], fun ω p => ?_⟩
  dsimp only; rw [e ω p, e' ω p, redAt_graph_inf_box _ p, Lin.Sub.map_map, Lax.map_prod]
  ext x
  simp only [Lin.Sub.mem_map, mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero, mem_box,
    Sum.forall, Mat.pair_app, Sum.elim_inl, Sum.elim_inr, Mat.one_app]
  exact ⟨fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [h, e, h', e']⟩,
    fun ⟨z, ⟨⟨x, t⟩, k⟩, e⟩ => ⟨⟨_, ⟨x.1, t.1⟩, e⟩, _, ⟨x.2, t.2⟩, e ▸ k⟩⟩

def Spliced (Z : ∀ ω, (Loc (v ω) (a ω)).Sub ι) : Prop := Measurable v → Measurable a → ∀ ε > 0,
  ∃ (B : ℕ → ∀ ω, (Loc (v ω) (a ω)).Sub ι) (n : {ω // 0 < a ω} → ℕ), (∀ k, Normal v a (B k)) ∧ Measurable n ∧ ∀ ω, dist (Z ω.1) (B (n ω) ω.1) ≤ ε

variable {v a} {Z : ∀ ω, (Loc (v ω) (a ω)).Sub ι} {Y : ∀ ω, (Loc (v ω) (a ω)).Sub κ}

theorem Normal.spliced (h : Normal v a Z) : Spliced v a Z := fun _ _ _ p => ⟨fun _ => Z, 0, fun _ => h, measurable_const, by simp [p.le]⟩

theorem spliced_redAt (X : L.Sub ι) : Spliced v a fun _ => redAt _ _ X :=
  Normal.spliced ⟨ι, ‹_›, X, 0, 1, fun _ => measurable_const, fun ω p => by simp [twistAt_eq_top p]⟩

theorem Spliced.fibre (g : Mat ι κ) (z : Spliced v a Z) (y : Spliced v a Y) : Spliced v a fun ω => Z ω ⊓ (Y ω).comap g := fun hv ha ε p => by
  obtain ⟨B, n, b, m, d⟩ := z hv ha _ (half_pos p); obtain ⟨B', n', b', m', d'⟩ := y hv ha _ (half_pos p)
  refine ⟨_, fun ω => (n ω).pair (n' ω), fun k => (b k.unpair.1).fibre ha g (b' k.unpair.2),
    (measurable_of_countable (Function.uncurry Nat.pair)).comp (m.prodMk m'), fun ω => (dist_inf_inf ..).trans ?_⟩
  simp only [Nat.unpair_pair]; linarith [d ω, d' ω, dist_comap_le g (Y ω.1) (B' (n' ω) ω.1)]

theorem measurable_splice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : ℕ → α → β} {n : α → ℕ} (h : ∀ k, Measurable (f k)) (m : Measurable n) :
    Measurable fun x => f (n x) x := (measurable_from_prod_countable_right (f := Function.uncurry f) h).comp (m.prodMk measurable_id)

end Local
open Local

def Meas : Families fun ω => Loc (v ω) (a ω) where
  Mem := Spliced v a
  top := by simpa using fun {ι} [Finite ι] => spliced_redAt (v := v) (a := a) (⊤ : L.Sub ι)
  inf z y := by simpa using z.fibre 1 y
  comap {_ _ _ _ f _} y := by simpa using (spliced_redAt ⊤).fibre f y
  map {_ _ _ _ g _} z hv ha ε p := by
    obtain ⟨B, n, b, m, d⟩ := z hv ha ε p
    refine ⟨fun k ω => (B k ω).map g, n, fun k => ?_, m, fun ω => (dist_map_le ..).trans (d ω)⟩
    obtain ⟨κ, _, X, t, f, h, e⟩ := b k
    exact ⟨κ, ‹_›, X, t, g.comp f, h, fun ω p => by simp only [e ω p, Lin.Sub.map_map]⟩

namespace Meas
variable {v a} {Z Y : ∀ ω, (Loc (v ω) (a ω)).Sub ι} {μ : Measure Ω}

protected theorem redAt (X : L.Sub ι) : Meas v a fun _ => redAt _ _ X := spliced_redAt X

protected theorem twistAt {t : Ω → ℝ} (m : Measurable t) : Meas v a fun ω => twistAt (v ω) (a ω) (t ω) :=
  Normal.spliced (Z := fun ω => twistAt (v ω) (a ω) (t ω)) ⟨Unit, inferInstance, ⊤, fun _ => t, 1, fun _ => m, fun ω _ => by
    rw [Lin.Sub.map_one, Lax.map_top, top_inf_eq, box_const, pow_unit]⟩

protected theorem box {Q : ∀ ω, ι → (Loc (v ω) (a ω)).Sub Unit} (h : ∀ i, Meas v a (Q · i)) : Meas v a fun ω => box (Q ω) :=
  (Meas v a).inter fun i => (Meas v a).comap (h i)

theorem congr (z : Meas v a Z) (e : ∀ ω, 0 < a ω → Z ω = Y ω) : Meas v a Y := fun hv ha ε p =>
  let ⟨B, n, b, m, d⟩ := z hv ha ε p; ⟨B, n, b, m, fun ω => e _ ω.2 ▸ d ω⟩

theorem measurable_rk_pos (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) : Measurable fun ω : {ω // 0 < a ω} => rk (Z ω.1) := by
  choose B n b m d using fun k : ℕ => z hv ha (1 / (k + 1)) (by positivity)
  refine measurable_of_tendsto_metrizable (f := fun k ω => rk (B k (n k ω) ω.1)) (fun k => measurable_splice (f := fun j ω => rk (B k j ω.1)) (fun j => ?_) (m k))
    (tendsto_pi_nhds.2 fun ω => tendsto_const_nhds.congr_dist <|
      squeeze_zero (fun _ => dist_nonneg) (fun k => (abs_rk_sub_le ..).trans (d k ω)) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨κ, _, X, t, f, h, e⟩ := b k j
  have E (ω : {ω // 0 < a ω}) := rk_map_redAt_inf_box (v := v ω.1) (t := fun i => min (a ω.1) (max 0 (t i ω.1))) X ω.2 (by simp [ω.2.le]) f
  simp only [fun ω : {ω // 0 < a ω} => twistAt_clamp (v := v ω.1) ω.2, ← fun ω : {ω // 0 < a ω} => e ω.1 ω.2] at E
  simp only [fun ω => (eq_inv_mul_iff_mul_eq₀ ω.2.ne').2 (E ω)]
  refine Measurable.mul (by fun_prop) (.sub (by fun_prop) (measurable_locVol _ (by fun_prop) (measurable_pi_iff.2 ?_)))
  rintro (i | i) <;> dsimp <;> fun_prop

theorem measurable_dist_pos (z : Meas v a Z) (y : Meas v a Y) (hv : Measurable v) (ha : Measurable a) :
    Measurable fun ω : {ω // 0 < a ω} => dist (Z ω.1) (Y ω.1) := by
  simp only [dist_eq_rk]; exact (measurable_rk_pos ((Meas v a).sup z y) hv ha).sub (measurable_rk_pos ((Meas v a).inf z y) hv ha)

theorem measurable_rk_ite (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) : Measurable fun ω => if 0 < a ω then rk (Z ω) else 0 :=
  Measurable.dite (s := {ω | 0 < a ω}) (measurable_rk_pos z hv ha) (measurable_const (a := 0)) (measurableSet_lt measurable_const ha)

theorem measurable_rk (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) (p : ∀ ω, 0 < a ω) : Measurable fun ω => rk (Z ω) := by
  simpa [p] using measurable_rk_ite z hv ha

theorem aemeasurable_rk (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) (p : ∀ᵐ ω ∂μ, 0 < a ω) : AEMeasurable (fun ω => rk (Z ω)) μ :=
  ⟨_, measurable_rk_ite z hv ha, p.mono fun ω p => by simp [p]⟩

theorem integrable_rk [IsFiniteMeasure μ] (z : Meas v a Z) (hv : Measurable v) (ha : Measurable a) (p : ∀ᵐ ω ∂μ, 0 < a ω) :
    Integrable (fun ω => rk (Z ω)) μ :=
  .of_mem_Icc 0 (Nat.card ι) (aemeasurable_rk z hv ha p) (.of_forall fun _ => ⟨rk_nonneg _, rk_le_card _⟩)

theorem integrable_dist [IsFiniteMeasure μ] (z : Meas v a Z) (y : Meas v a Y) (hv : Measurable v) (ha : Measurable a) (p : ∀ᵐ ω ∂μ, 0 < a ω) :
    Integrable (fun ω => dist (Z ω) (Y ω)) μ := by
  simp only [dist_eq_rk]; exact (integrable_rk ((Meas v a).sup z y) hv ha p).sub (integrable_rk ((Meas v a).inf z y) hv ha p)

private theorem of_near {Z : ℕ → ∀ ω, (Loc (v ω) (a ω)).Sub ι} (z : ∀ k, Meas v a (Z k))
    (h : Measurable v → Measurable a → ∀ ε > 0, ∃ k : {ω // 0 < a ω} → ℕ, Measurable k ∧ ∀ ω, dist (Y ω.1) (Z (k ω) ω.1) ≤ ε) : Meas v a Y := fun hv ha ε p => by
  choose B n b m d using fun k => z k hv ha _ (half_pos p)
  obtain ⟨k, hk, l⟩ := h hv ha _ (half_pos p)
  refine ⟨fun j => B j.unpair.1 j.unpair.2, fun ω => (k ω).pair (n (k ω) ω), fun _ => b _ _,
    (measurable_of_countable (Function.uncurry Nat.pair)).comp (hk.prodMk (measurable_splice m hk)), fun ω => ?_⟩
  simpa using (dist_triangle ..).trans (add_le_add (l ω) (d (k ω) ω))

theorem splice {I : Type*} [Countable I] {Z : I → ∀ ω, (Loc (v ω) (a ω)).Sub ι} (z : ∀ i, Meas v a (Z i)) {n : Ω → I}
    (m : ∀ i, MeasurableSet (n ⁻¹' {i})) : Meas v a fun ω => Z (n ω) ω := by
  obtain _ | _ := isEmpty_or_nonempty I
  · exact congr (Meas v a).top fun ω => isEmptyElim (n ω)
  obtain ⟨f, s⟩ := exists_surjective_nat I
  choose g e using s
  let _ : MeasurableSpace I := ⊤
  exact of_near (fun k => z (f k)) fun _ _ ε p => ⟨fun ω => g (n ω.1),
    (measurable_from_top.comp (measurable_to_countable' m)).comp measurable_subtype_coe, by simp [e, p.le]⟩

theorem of_tendsto {Z : ℕ → ∀ ω, (Loc (v ω) (a ω)).Sub ι} (z : ∀ k, Meas v a (Z k)) (h : ∀ ω, 0 < a ω → Tendsto (Z · ω) atTop (𝓝 (Y ω))) :
    Meas v a Y := of_near z fun hv ha ε p => by
  have e (ω : {ω // 0 < a ω}) : ∃ k, dist (Y ω.1) (Z k ω.1) ≤ ε := by
    simpa [dist_comm] using ((h _ ω.2).eventually (Metric.closedBall_mem_nhds _ p)).exists
  refine ⟨_, measurable_find e fun k => measurableSet_le ?_ measurable_const, fun ω => Nat.find_spec (e ω)⟩
  exact measurable_of_tendsto_metrizable (fun j => measurable_dist_pos (z j) (z k) hv ha) (tendsto_pi_nhds.2 fun ω => (h _ ω.2).dist tendsto_const_nhds)

theorem redAt_of {X : Ω → L.Sub ι} (m : StronglyMeasurable X) : Meas v a fun ω => redAt _ _ (X ω) :=
  of_tendsto (fun k => splice (I := (m.approx k).range) (fun B => Meas.redAt B.1) (n := fun ω => ⟨m.approx k ω, by simp⟩) fun B => by
    simpa [preimage, Subtype.ext_iff] using (m.approx k).measurableSet_fiber B.1) fun ω _ => ((redAt _ _).continuous.tendsto _).comp (m.tendsto_approx ω)

variable {D : PrimeDivisors L Nat.Primes} {p : Nat.Primes} {Δ : ℝ} {Z Y : ∀ v : L.Place, (Loc v (Δ * D.ord p v)).Sub ι}

theorem integrable_rk_over (z : Meas (fun v => v) (fun v => Δ * D.ord p v) Z) (q : 0 < Δ) : Integrable (fun v => rk (Z v)) (Integers.placesOver D p) :=
  integrable_rk z measurable_id ((measurable_order _).const_mul _) ((ae_liesOver D p).mono fun _ h => mul_pos q h.pos)

theorem integrable_dist_over (z : Meas (fun v => v) (fun v => Δ * D.ord p v) Z) (y : Meas (fun v => v) (fun v => Δ * D.ord p v) Y) (q : 0 < Δ) :
    Integrable (fun v => dist (Z v) (Y v)) (Integers.placesOver D p) :=
  integrable_dist z y measurable_id ((measurable_order _).const_mul _) ((ae_liesOver D p).mono fun _ h => mul_pos q h.pos)

end Meas

theorem RegularPlace.imAt_sheaf_inf_ideals {v : L.Place} {a b : ℝ} (r : RegularPlace v) (h : IsLayer b 0 a) {V : ι → L.Div} {t : ι → ℝ}
    (o : ∀ i, HasOrder v (V i) (t i)) (l : ∀ i, t i ≤ b) {X : L.Sub ι} (x : Bdl X) :
    imAt v a (sheaf X ⊓ ideals V) = layerAt v h (redAt v b X ⊓ box fun i => twistAt v b (t i)) := by
  rw [← r.layerAt_imAt h, r.imAt_inf_ideals h.pos' o l, imAt_sheaf _ _ x]

theorem Meas.imAt {v : Ω → L.Place} {a} {F : L.Sheaf ι} {P} (h : images P F) : Meas v a fun _ => imAt _ _ F := by
  obtain ⟨κ, _, X, f, -, x, rfl⟩ := h
  simpa only [imAt_map, imAt_sheaf _ _ x] using (Meas v a).map (f := f) (Meas.redAt X)

end GaussianFoundations.Motives
