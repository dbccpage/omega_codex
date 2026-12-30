import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Limit
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameLimit

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations.Galois Maass Filter Topology Far Finset MeasureTheory
open GaussianFoundations hiding red
open GaussianFoundations.Laurent (lin)
open GaussianFoundations.Integers (constants)
open QuaternionForms (VField Lim)

section

variable {k Ω : Lin} [Sited k] [Tensor Ω] {B Λ I ι : Type} [Finite ι] (e : Formula k B Λ ι)

theorem gap_eq_counts (j : SitedFieldEmbedding k Ω) (T) (X : Ω.Sub ι) : e.gap j T X - e.domain.value j T - e.kernel.value j T =
    rk X + rk (e.rel.comap .inr) - 2 * rk ((j e.rel ⊓ X.comap .snd).comap .inr) - 2 * solCount e.frame ((j e.rel ⊓ X.comap .snd).map .fst) (e.kernels T) := by
  let f : Formula Ω B Λ ι := ⟨e.toLayout, j e.rel ⊓ X.comap .snd⟩
  obtain ⟨g, a, b, c⟩ := ((e.eventually_gap j T X).and ((e.eventually_rank j T).and (f.eventually_rank (.id Ω) T))).exists
  have val : f.eval (.id Ω) T g = X ⊓ e.eval j T g := by ext; simp [f, Formula.eval, Lin.Sub.Rel]; tauto
  have ker : f.kernel.value (.id Ω) T = e.kernel.value j T := congrArg (solCount e.frame · (e.kernels T)) (by ext; simp [f])
  rw [val, Formula.rank, ker] at c
  rw [← a, dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm _ X, b, c, Formula.rank]
  simp only [RankTest.value, f, SitedFieldEmbedding.id_apply]; ring

variable (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)] (j : ∀ i, SitedFieldEmbedding k (K i)) (T : ∀ i, B → Λ → (K i).Sub Unit) [∀ b l, HasLim (T · b l)]

theorem tendsto_value (t : RankTest k B Λ) : Tendsto (fun i => t.value (j i) (T i)) 𝒰 (𝓝 (t.value (.ulim 𝒰 j) fun b l => ulim 𝒰 (T · b l))) :=
  tendsto_solutionCount_ulim 𝒰 t.frame (j · t.coeff) fun i => t.kernels (T i)

theorem tendsto_gap (X : ∀ i, (K i).Sub ι) [HasLim X] :
    Tendsto (fun i => e.gap (j i) (T i) (X i)) 𝒰 (𝓝 (e.gap (.ulim 𝒰 j) (fun b l => ulim 𝒰 (T · b l)) (ulim 𝒰 X))) := by
  have h {Ω : Lin} [Tensor Ω] := gap_eq_counts (Ω := Ω) e
  simp only [sub_eq_iff_eq_add] at h
  simp only [h]
  refine (((((tendsto_rk_ultralimit 𝒰 X).add_const _).sub (.const_mul _ ?_)).sub (.const_mul _ ?_)).add (tendsto_value ..)).add (tendsto_value ..)
  · simpa using tendsto_rk_ultralimit 𝒰 fun i => (j i e.rel ⊓ (X i).comap .snd).comap .inr
  · simpa using tendsto_solutionCount_ulim 𝒰 e.frame (fun i => (j i e.rel ⊓ (X i).comap .snd).map .fst) fun i => e.kernels (T i)

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} {ι : Type} [Finite ι] {ε : ℝ}

theorem eventually_card_lt (ψ : ContinuousProfile n) (p : bulk ψ < ε) : ∀ᶠ g in recedingFilter n, #(vectors g ψ) / density g < ε := by
  have l := (ENNReal.lt_ofReal_iff_toReal_lt ψ.hasCompactSupport.isCompact.measure_ne_top).2 p
  simp only [ψ.hasCompactSupport.isCompact.measure_eq_biInf_integral_hasCompactSupport, iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff'] at l
  obtain ⟨f, c, s, one, pos, l, -⟩ := l
  let χ : ContinuousProfile n := ⟨⟨f, c⟩, s⟩
  refine ((tendsto_finsum χ).eventually_lt_const l).mono fun g h => (div_le_div_of_nonneg_right ?_ (density_pos g).le).trans_lt h
  have one t (m : t ∈ vectors g ψ) : χ (address g t) = 1 := one (subset_tsupport _ (mem_vectors.1 m))
  rw [finsum_eq_sum_of_support_subset (s := vectors g χ) _ fun _ => mem_vectors.2, cast_card, ← sum_congr rfl one]
  exact sum_le_sum_of_subset_of_nonneg (fun t m => by simp [one t m]) fun _ _ _ => pos _

variable [HasField n]

def Low (p : Nat.Primes) (g : GL (Fin n) 𝔸) (l : Cond n) : Prop := ∀ t ∈ vectors g l.1, Mirror.IsLow p t

structure IsDisc {p} (𝕜 : Residue (matrices L) p) {E : Type} [VField E] (j : SitedFieldEmbedding 𝕜.k (lin E)) (x : FarPoint n) (s : ℝ) (T : FarModel (lin E) n) : Prop where
  moves (θ w l) : Low p x.g l → dist (red θ (T w l)) (red θ (j (𝕜.pointModel x s w l))) ≤ 2 * θ * (#(vectors x.g l.1) / density x.g / w)
  special (t : RankTest 𝕜.k Pos (Cond n)) {ε : ℝ} : (∀ a, Low p x.g (t.label a)) → 0 < ε →
    ∃ᶠ β in directions x.g, t.value (.id _) (𝕜.pointModel ⟨x.g, β⟩ s) ≤ t.value j T + ε

variable (m : Mirror (matrices L) n) {E : m.I → Type} [∀ i, VField (E i)] {F : Type} [VField F] (Λ : Lim m.𝒰 E F) {j : ∀ i, SitedFieldEmbedding (m.𝕜 i).k (lin (E i))}
  {x : m.I → FarPoint n} {T : ∀ i, FarModel (lin (E i)) n}

instance instHasLimIUnitPointModel𝕜Scale (w l) : HasLim fun i => (m.𝕜 i).pointModel (x i) (m.scale i) w l :=
  .of_on (levels (matrices L)).finite.countable fun i => ((m.𝕜 i).point.toPPoint ⊤).on trivial (on_ultralimit (.of_forall fun _ => (levels _).on_model))

variable (j x T) in
structure Discs : Prop where
  lifts (i) : (m.𝕜 i).Lifts (m.c i).g (m.c i).α (x i)
  disc (i) : IsDisc (m.𝕜 i) (j i) (x i) (m.scale i) (T i)
  hasLim (w l) : HasLim (T · w l)

variable {m}

variable (T) in
abbrev limModel : FarModel (lin F) n := fun w l => limPoint Λ (ulim m.𝒰 (T · w l))

namespace Discs

variable (d : Discs m j x T)
include d

theorem tendsto_recedingFilter : Tendsto (fun i => (x i).g) m.𝒰 (recedingFilter n) :=
  fun _ s => (m.tendsto_g.eventually (Mirror.eventually_of_agree s)).mono fun i h => h _ _ (d.lifts i).agree

theorem low (l : Cond n) : ∀ᶠ i in m.𝒰, Low (m.p i) (x i).g l := (m.tendsto_cofinite.eventually (Mirror.eventually_isLow_of_compact l.1.hasCompactSupport)).mono
  fun i h t k => h _ t (d.lifts i).agree.2 (subset_tsupport _ (mem_vectors.1 k))

theorem most {P : FarPoint n → Prop} (h : ∀ᶠ y in generic (matrices L) n, P y) : ∀ᶠ i in m.𝒰, ∀ᶠ β in directions (x i).g, P ⟨(x i).g, β⟩ :=
  (tendsto_stableRecedingFilter.2 ⟨d.tendsto_recedingFilter, .of_forall fun i => (d.lifts i).linear.stable⟩).eventually (eventually_most _ h)

theorem alike (w) : Alike (m.model w) fun l => ulim m.𝒰 fun i => (m.𝕜 i).pointModel (x i) (m.scale i) w l := by
  suffices h : ∀ s : Finset (Cond n), ∀ ε > 0, ∀ᶠ i in m.𝒰,
      Akin (0 + ε) (fun l : s => (m.𝕜 i).farModel (m.c i).g (m.c i).α (m.scale i) w l) fun l => (m.𝕜 i).pointModel (x i) (m.scale i) w l from
    ⟨.of_finset fun s ε p => Mirror.below_ultralimit ((h s ε p).mono fun _ => Akin.le), .of_finset fun s ε p => Mirror.below_ultralimit ((h s ε p).mono fun _ => Akin.ge)⟩
  intro s ε pos
  filter_upwards [eventually_all.2 fun l : s => d.low l,
    (m.tendsto_cofinite.prodMk m.tendsto_g).eventually (eventually_all.2 fun l : s => Mirror.eventually_dist_farModel (matrices L) w l.1 pos)] with i low near
  refine ((Akin.of_dist fun s => near s _ (d.lifts i).agree (m.𝕜 i) (m.c i).α (m.scale i)).trans ?_).mono (add_comm ε 0).le
  have z := mul_pos (m.scale_pos i) (mul_pos w.2 (density_pos (x i).g))
  have e (k : ℕ) : ((x i).model (matrices L)).scale ((m.p i : ℕ) ^ k * m.scale i).log w =
      (x i).frame ((levels (matrices L)).frame ((m.p i : ℕ) ^ k * (m.scale i * (w * density (x i).g)))).toActs w := by
    rw [FarPoint.model_scale, Real.exp_log (mul_pos (pow_pos (Nat.cast_pos.2 (m.p i).2.pos) _) (m.scale_pos i)), mul_assoc]
  simp only [Residue.pointModel, e, FarPoint.frame, Residue.farModel]
  exact ((m.𝕜 i).alike_lim _ _ z (by rw [mul_left_comm, Ordinary.Levels.scale_width _ z]) _ _ _ fun s t k => ⟨(m.𝕜 i).norm_natCast_le _,
    Mirror.has_site (d.lifts i).has (low s t k)⟩).akin

theorem le_value (t : FarTest L n) : genericCount (matrices L) t ≤ t.value (.ulim m.𝒰 fun i => (j i).comp (m.𝕜 i).neutral) fun w l => ulim m.𝒰 (T · w l) := by
  have := d.hasLim
  refine le_of_forall_pos_le_add fun ε p => ge_of_tendsto ((tendsto_value ..).add_const ε) ?_
  filter_upwards [d.most ((tendsto_count _ t).eventually_const_lt (sub_lt_self _ (half_pos p))), eventually_all.2 fun a => d.low (t.label a)] with i h low
  obtain ⟨β, a, b⟩ := (((d.disc i).special ⟨t.toLayout, (m.𝕜 i).neutral t.coeff⟩ low (half_pos p)).and_eventually h).exists
  have : _ ≤ t.value ((j i).comp (m.𝕜 i).neutral) (T i) + ε / 2 := ((m.𝕜 i).count_le_pointModel ⟨(x i).g, β⟩ (m.scale i) t).trans a
  linarith

theorem emb_values (h : IsGeneric (matrices L) (.ulim m.𝒰 fun i => (j i).comp (m.𝕜 i).neutral) fun w l => ulim m.𝒰 (T · w l)) {X} {Y : ℝ → L.Sub ι}
    (v : Sht.HasValues X fun x : FarPoint n => Y (density x.g)) {S : Set Site} (c : S.Countable) (o : ∀ r, On S (Y r)) :
    h.emb X = SitedFieldEmbedding.uprod m.𝒰 j (m.isGeneric.emb X) := by
  have := d.hasLim
  let Z i := (m.𝕜 i).codeValue (m.scale i) (Y (density (x i).g))
  have : HasLim Z := .of_on c fun i => ((m.𝕜 i).point.toPPoint ⊤).on trivial (on_ultralimit <| .of_forall fun _ => (frob L _).toPPoint.on (v.mem _) (o _))
  rw [show m.isGeneric.emb X = ulim m.𝒰 Z by simp [m.emb_values v c fun _ => o _, Z, (d.lifts _).agree.density_eq], SitedFieldEmbedding.uprod_ultralimit]
  refine h.emb_eq_of_le fun e => le_of_forall_pos_le_add fun ε p => ?_
  rw [← sub_le_sub_iff_right (genericCount (matrices L) e.domain), ← sub_le_sub_iff_right (genericCount (matrices L) e.kernel)]
  conv_lhs => rw [← h e.domain, ← h e.kernel]
  refine le_of_tendsto (((tendsto_gap ..).sub (tendsto_value ..)).sub (tendsto_value ..)) ?_
  filter_upwards [d.most ((((v.tendsto e).sub (tendsto_count _ e.domain)).sub (tendsto_count _ e.kernel)).eventually_lt_const
    (lt_add_of_pos_right _ (half_pos p))), eventually_all.2 fun a => d.low (e.label a)] with i k low
  obtain ⟨β, a, b⟩ := (((d.disc i).special ⟨e.toLayout, ((m.𝕜 i).neutral e.rel ⊓ (Z i).comap .snd).map .fst⟩ low (half_pos (half_pos p))).and_eventually k).exists
  have u := gap_eq_counts e ((j i).comp (m.𝕜 i).neutral) (T i) (j i (Z i))
  rw [SitedFieldEmbedding.comp_apply, ← Hom.map_comap, ← Hom.map_inf, ← Hom.map_comap, ← Hom.map_map, Emb.rk_eq, Emb.rk_eq] at u
  simp only [RankTest.value, SitedFieldEmbedding.id_apply] at a
  linarith [(m.𝕜 i).gap_codeValue_le ⟨(x i).g, β⟩ (m.scale i) v e, gap_eq_counts e (m.𝕜 i).neutral ((m.𝕜 i).pointModel ⟨(x i).g, β⟩ (m.scale i)) (Z i)]

variable {J : SitedFieldEmbedding m.field (lin F)} (exact : Exact J) (val : ∀ {ι : Type} [Finite ι] (X : m.field.Sub ι), J X = limPoint Λ (SitedFieldEmbedding.uprod m.𝒰 j X))
include exact val

theorem exists_limit [NeZero n] : ∃ h : IsGeneric (matrices L) (J.comp m.const) (limModel Λ T), Exact h.emb ∧
    (∀ (θ) {ι : Type} [Finite ι] (X : Lin.Sub _ ι), dist (red θ (h.emb X)) (red θ (J (m.isGeneric.emb X))) ≤ 2 * halfModulus₂ θ X) ∧
    ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z →
      h.emb (Sht.leg₁ L n Z) = J (m.isGeneric.emb (Sht.leg₁ L n Z)) ∧ h.emb (Sht.leg₂ L n Z) = J (m.isGeneric.emb (Sht.leg₂ L n Z)) := by
  have := d.hasLim
  have centre := m.isGeneric.of_alike d.alike
  have lossless := exact.lossless m.const fun w l => ulim m.𝒰 fun i => (m.𝕜 i).pointModel (x i) (m.scale i) w l
  have moves : Moves (limModel Λ T) fun w l => J (ulim m.𝒰 fun i => (m.𝕜 i).pointModel (x i) (m.scale i) w l) := fun θ w l => by
    simp only [val, SitedFieldEmbedding.uprod_ultralimit]
    have := θ.2; have := w.2
    refine ge_of_tendsto (x := 𝓝[>] bulk l.1) (((tendsto_id.div_const w.1).const_mul _).mono_left inf_le_left) (eventually_nhdsWithin_of_forall fun c p =>
      le_of_tendsto (tendsto_dist_red ..) (((d.tendsto_recedingFilter.eventually (eventually_card_lt l.1 p)).and (d.low l)).mono fun i ⟨h, low⟩ => ((d.disc i).moves θ w l low).trans ?_))
    dsimp only [id]; gcongr
  have ov : (limPoint Λ).Over (.ulim m.𝒰 fun i => (j i).comp (m.𝕜 i).neutral) (J.comp m.const) := ⟨by simp [val]⟩
  have a (t : FarTest L n) := t.value_le_point ov fun w l => ulim m.𝒰 (T · w l)
  have b (t : FarTest L n) := (moves.value_le lossless t).trans_eq (centre.map J t)
  have h : IsGeneric (matrices L) (J.comp m.const) (limModel Λ T) := fun t => (b t).antisymm ((d.le_value t).trans (a t))
  have h' : IsGeneric (matrices L) _ _ := fun t => ((a t).trans (b t)).antisymm (d.le_value t)
  have l := moves.lossless lossless (h.sameCounts (centre.map J))
  refine ⟨h, l.exact (exact.comp _) h, fun θ ι _ X => ?_, fun {ι _ Z} z => ?_⟩
  · rw [m.isGeneric.emb_alike X centre d.alike, ← centre.emb_map]; exact l.dist_le (exact.comp _) h lossless _ moves X
  obtain ⟨S, c, o⟩ := Site.exists_large (eventually_on Z)
  rw [h'.emb_point _ ov h, h'.emb_point _ ov h, val, val, d.emb_values h' (Y := fun _ => Z) (Sht.hasValues_leg₁ n z) c fun _ => o,
    d.emb_values h' (Y := fun r => frob L r.log Z) (Sht.hasValues_leg₂ n z) c fun _ => (frob L _).toPPoint.on (legField_le_closure L n z) o]
  exact ⟨rfl, rfl⟩

end Discs

theorem isContact_limit [NeZero n] {x' T'} (exact : ∀ i, Exact (j i)) (d : Discs m j x T) (d' : Discs m.symm j x' T') :
    ∃ (c : SitedFieldEmbedding (Const L) (lin F)) (h : IsGeneric (matrices L) c (limModel Λ T)) (h' : IsGeneric (matrices L) c (limModel Λ T')),
      IsContact h.emb (h'.emb.comp (mirror L n)) ∧ (limPoint Λ).Over (.ulim m.𝒰 fun i => (j i).comp (m.𝕜 i).neutral) c := by
  obtain ⟨J, exact, val⟩ := exists_exact_lim Λ exact
  replace val {ι : Type} [Finite ι] (X : m.field.Sub ι) : J X = limPoint Λ (SitedFieldEmbedding.uprod m.𝒰 j X) := by obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; simp [val]
  obtain ⟨h, a, near, legs⟩ := d.exists_limit Λ exact val
  obtain ⟨h', a', near', legs'⟩ := d'.exists_limit (m := m.symm) Λ exact val
  have e {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : J (m.symm.isGeneric.emb (mirror L n X)) = J (m.isGeneric.emb X) := by rw [← m.emb_apply, mirror_eq, mirror_mirror]
  refine ⟨_, h, h', ⟨a, a'.comp _, by simp, fun z => ?_, fun z => ?_, fun θ _ _ X => ?_⟩, ⟨by simp [val]⟩⟩
  · rw [SitedFieldEmbedding.comp_apply, (legs z).1, ← e, mirror_leg₁ z]; exact (legs' z).2.symm
  · rw [SitedFieldEmbedding.comp_apply, (legs z).2, ← e, mirror_leg₂ z]; exact (legs' z).1.symm
  · exact (dist_triangle_right ..).trans (add_le_add (near θ X) (by rw [← e]; exact near' θ (mirror L n X)))

end FormsAsCovers.Blur.Contact
