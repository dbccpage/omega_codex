import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.InvertibleTest
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.InvertibleSections
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.EigenvaluePlaces

noncomputable section
namespace FormsAsCovers.Blur.Sound
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory 𝔸 Matrix Equation
open FormsAsCovers.Blur.True (Polarised)
open QuaternionForms hiding red ulim Profile
open Maass (Profile)
open Curves (V)
open Grand.Variety (late od)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {K σ 𝔾 : Type} [OpField K] [Fintype σ] {d t : ℕ} [NeZero d]
  {X : Polarised K σ d} {j : Op (Sht (matrices L) n) →ₒ X.F} {W δ η : ℝ} {Θ : AddChar ℝ X.Lim} {α₀ : Profile (FarGroup n)}

theorem Law.sum {R ι : Type} [Sections R] {Θ : AddChar ℝ R} (P : Law Θ) {s : ι → R} (m : ∀ i, s i ∈ sec R t) (S : Finset ι) :
    ∀ᵐ x ∂P.μ, P.val x t (∑ i ∈ S, s i) = ∑ i ∈ S, P.val x t (s i) := by
  induction S using Finset.cons_induction with
  | empty => simpa using P.rank_le (t := t) (zero_mem _)
  | cons i S _ h => filter_upwards [h, P.add (m i) (sum_mem (t := S) fun i _ => m i) t.cast_nonneg] with x a b; simp [a, b]

theorem Law.const {R : Type} [Sections R] {Θ : AddChar ℝ R} (P : Law Θ) {c s : R} (h : c ∈ consts R) (m : s ∈ sec R t) :
    ∀ᵐ x ∂P.μ, 0 ≤ v (P.val x 0 c) ∧ P.val x t (c * s) = P.val x 0 c * P.val x t s := by
  simpa using (P.moderate.choose_spec 0 le_rfl c (const_mem h)).1.and (P.mul (const_mem h) m)

theorem rks_tensor_le {E : Type} [VField E] {a : E} (int : 0 ≤ v (Variety.ev a)) (s : E) : rks η (Variety.ev a * od s) ≤ ‖a‖ * rks η s := by
  obtain ⟨b, -, deep, rank⟩ := exists_le_v_rank η s
  have zero : rks η (Variety.ev a * od b) = 0 := ((rks_int_mul_le int ..).trans_eq ((rks_smul ..).trans deep)).antisymm (rks_nonneg ..)
  rw [← rank, ← sub_add_cancel (od s) (od b), mul_add, rks_add_of_rks_eq_zero zero, ← map_sub]
  exact (rks_le_rank ..).trans_eq ((Variety.evenEmbedding_apart_oddEmbedding ..).rank_mul.trans (congrArg₂ _ (rank_smul ..) (rank_smul ..)))

namespace MeasuredChart
variable (C : MeasuredChart X j W t δ)

def IsSound {E : Type} [VField E] (val : X.Lim → E) (η : ℝ) : Prop := Measure.pi (fun _ : Fin C.k => C.ν)
  {a | ∀ c : Fin C.k → E, (∀ i, 0 ≤ v (c i)) → rks η (∑ i, c i * val (C.p (C.cell (a i)))) ≤ 1 - δ} ≤ .ofReal δ

theorem sound (P : Law Θ) (p : 0 < δ) : ∀ᵐ x ∂P.μ, 1 - δ * δ ≤ rks η (P.val x t C.test) → C.IsSound (P.val x t) η := by
  have even (a) : Variety.ev (C.π a).1 ∈ consts X.Lim := CField.smul_const _ (C.π a).2
  have odd (a) : od (∑ l, (C.c a l).1 * C.p (a l)) ∈ sec X.Lim t := copy_mem _ (C.column_mem a)
  filter_upwards [P.sum (fun a => const_mul_mem (even a) (odd a)) .univ, ae_all_iff.2 fun a => P.const (even a) (odd a),
    ae_all_iff.2 fun a => P.rank_le (const_mem (C.π a).2), ae_all_iff.2 fun a => P.sum (fun l => const_mul_mem (C.c a l).2 (C.mem (a l))) .univ,
    ae_all_iff.2 fun a => ae_all_iff.2 fun l => P.const (C.c a l).2 (C.mem (a l))] with x sum mul rank sum' mul' big
  let _ : MeasurableSpace C.ι := ⊤
  let μ := Measure.pi fun _ : Fin C.k => C.ν
  have mc : Measurable fun x : Fin C.k → V n => C.cell ∘ x := measurable_pi_iff.2 fun l => (measurable_to_countable' C.measurable).comp (measurable_pi_apply l)
  let bad := {a : Fin C.k → C.ι | ∀ c : Fin C.k → P.Field x, (∀ i, 0 ≤ v (c i)) → rks η (∑ i, c i * P.val x t (C.p (a i))) ≤ 1 - δ}
  have move (j t s) : P.val x t (moveHom j s) = moveHom j (P.val x t s) := map_move j _ (P.copy x t) s
  have each (a) : rks η (P.val x t (Variety.ev (C.π a).1 * od (∑ l, (C.c a l).1 * C.p (a l)))) ≤ (μ.map (C.cell ∘ ·)).real {a} • (1 - δ * bad.indicator 1 a) := by
    obtain ⟨int, e⟩ := mul a
    rw [Variety.ev, move] at int
    rw [e, Variety.ev, od, move, move]
    refine (rks_tensor_le int _).trans (mul_le_mul ((rank a).trans ((C.weight a).trans_eq ?_)) ?_ (rks_nonneg ..) measureReal_nonneg)
    · rw [map_measureReal_apply mc .of_discrete, show (C.cell ∘ ·) ⁻¹' {a} = Set.univ.pi fun l => C.cell ⁻¹' {a l} by ext; simp [funext_iff]]
      simp [μ, Measure.real]
    by_cases b : a ∈ bad
    · simpa only [sum', (mul' a _).2, Set.indicator_of_mem b, Pi.one_apply, mul_one] using b _ fun l => (mul' a l).1
    · simp [b]
  rw [test, sum] at big
  have := big.trans ((rks_sum_le ..).trans ((Finset.sum_le_sum fun a _ => each a).trans (integral_fintype .of_finite).ge))
  rw [integral_sub .of_finite .of_finite, integral_const, integral_const_mul, integral_indicator_one .of_discrete, map_measureReal_apply mc .univ, Set.preimage_univ,
    probReal_univ, one_smul, map_measureReal_apply mc .of_discrete, sub_le_sub_iff_left, mul_le_mul_iff_right₀ p] at this
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) p.le).2 this

end MeasuredChart

variable [Group 𝔾] [A : X.Acts 𝔾] [Nonempty σ]

variable (X j 𝔾) in
def ByLabels : Prop := ∀ γ : 𝔾, ∃ g ∈ linearGL n, absDet g = 1 ∧ ∀ a, A.hom γ (j a) = j (Op.mapHom (Sht.act _ g).toHom a)

set_option maxHeartbeats 600000 in
theorem exists_countable_ae_isSound {c : ℝ} (hom : X.geometry.Uniform (ℕ → 𝔾) c) (labels : ByLabels 𝔾 X j) (ratios : HasLineRatios X j) (deg : ∀ t ≥ 0, Θ t ∈ sec X.Lim t)
    (smooth : α₀ ∈ Base.smooth n) (pos : 0 < α₀.mass) (W₀ : 0 < W) (δ₀ : 0 < δ) : ∃ t > 0, ∀ U ∈ 𝓝 0, ∀ B, IsCompact B → ∀ P : Law Θ, ∀ η > 0,
      ∃ 𝓒 : Set (MeasuredChart X j W t δ), 𝓒.Countable ∧ (∀ C ∈ 𝓒, C.Good α₀ U B) ∧ ∀ᵐ x ∂P.μ, ∃ C ∈ 𝓒, C.IsSound (P.val x t) η := by
  obtain ⟨γ, γ₀, one, low⟩ : ∃ γ > 0, γ ≤ 1 ∧ γ ≤ δ * δ := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨t, t₀, kit⟩ := exists_chart_one_sub_le_norm_test (ε := γ / 4) ratios smooth pos W₀ δ₀ (by positivity)
  obtain ⟨sym, strong⟩ := X.symmetric 𝔾
  obtain ⟨w, hall⟩ := exists_hall strong X.ample (deg t t.cast_nonneg) (Θ.val_isUnit _) (by positivity) γ₀ one
  obtain ⟨T, large⟩ := exists_nat_ge (c * (t + w))
  let H (U B) := {τ | ∃ s ∈ MeasuredChart.test '' {C : MeasuredChart X j W t δ | C.Good α₀ U B}, IsHall s τ t w γ}
  have mono {U U' B B'} (u : U ⊆ U') (b : B' ⊆ B) : H U B ⊆ H U' B' := fun _ ⟨s, ⟨C, g, e⟩, h⟩ => ⟨s, ⟨C, ⟨⟨g.1.1, g.1.2.trans u⟩, far_mono g.2 b le_rfl⟩, e⟩, h⟩
  let 𝓕 : Filter X.Lim := ⟨{S | ∃ U ∈ 𝓝 0, ∃ B, IsCompact B ∧ H U B ⊆ S}, ⟨_, univ_mem, _, isCompact_empty, Set.subset_univ _⟩,
    fun ⟨U, u, B, b, l⟩ s => ⟨U, u, B, b, l.trans s⟩, fun ⟨_, u, _, b, l⟩ ⟨_, u', _, b', l'⟩ => ⟨_, inter_mem u u', _, b.union b',
      Set.subset_inter ((mono Set.inter_subset_left Set.subset_union_left).trans l) ((mono Set.inter_subset_right Set.subset_union_right).trans l')⟩⟩
  have inv (a : 𝔾) : Tendsto (Function.const ℕ a • ·) 𝓕 𝓕 := by
    obtain ⟨g, lin, det, comm⟩ := labels a
    rintro S ⟨U, u, B, b, l⟩
    refine ⟨(g.1 *ᵥ ·) ⁻¹' U, (𝔸.mulEquiv g).continuous.tendsto' 0 0 (mulVec_zero g.1) u, (g⁻¹.1 *ᵥ ·) '' B, b.image (𝔸.mulEquiv g⁻¹).continuous, ?_⟩
    rintro τ ⟨_, ⟨C, good, rfl⟩, h⟩
    obtain ⟨C', e, k⟩ := C.exists_act a lin det comm
    exact l ⟨_, ⟨C', k _ _ _ good, e⟩, h.act sym _ _ (True.termwise_const (A.hom a))⟩
  refine ⟨t, t₀, fun U u B b P η η₀ => ?_⟩
  obtain ⟨S, sub, count, ae⟩ := P.exists_sound strong X.ample deg (S := MeasuredChart.test '' {C : MeasuredChart X j W t δ | C.Good α₀ U B}) (δ := γ) (Set.image_subset_iff.2 fun C _ => C.test_mem)
    (Nat.one_le_cast.2 t₀) w.cast_nonneg T.cast_nonneg η₀ fun m => by
      have := generates_of_delay hom (w := t + w) (t := T + 2⁻¹ ^ m) (𝓕 := 𝓕) (ρ := γ / 2) (S := H U B)
      push_cast at this
      refine this (by positivity) (large.trans (le_add_of_nonneg_of_le (by positivity) (le_add_of_nonneg_right (by positivity))))
        ⟨U, u, B, b, fun _ ⟨_, _, h⟩ => h.1⟩ inv (half_pos γ₀) (fun S ⟨U, u, B, b, l⟩ => ?_) ⟨U, u, B, b, le_rfl⟩
      obtain ⟨C, good, big⟩ := kit U u B b
      obtain ⟨τ, rank, h⟩ := hall _ C.test_mem big
      exact ⟨τ, h.1, rank, (h.delay.and C.exists_delay).mono fun k ⟨h, C', e, g⟩ => l ⟨_, ⟨C', show C'.Good α₀ U B from g ▸ good, e⟩, h⟩⟩
  choose f good e using fun s : S => sub s.2
  have := count.to_subtype
  refine ⟨_, Set.countable_range f, Set.forall_mem_range.2 good, ?_⟩
  filter_upwards [ae, ae_all_iff.2 fun s => (f s).sound (η := η) P δ₀] with x ⟨s, m, l⟩ h
  exact ⟨_, ⟨⟨s, m⟩, rfl⟩, h _ (by rw [e]; exact (sub_le_sub_left low 1).trans l)⟩

variable (S : Diagonal.Square L n) {𝓖 : Setting L n}

variable (X j) in
structure Link where
  hom : X.F →ₒ S.F₁
  fixed (a : Op (Sht (matrices L) n)) : hom (j a) = S.fixed a
  sec {t : ℝ} {s : X.Lim} : s ∈ sec X.Lim t → UltraPower.map late hom s ∈ S.sec₁ t
  Θ : AddChar ℝ X.Lim
  deg : ∀ t ≥ 0, Θ t ∈ Blur.sec X.Lim t
  theta (t : ℝ) : UltraPower.map late hom (Θ t) = S.Θ t

namespace Link
variable {S} (ℓ : Link X j S) {ι : S.F₁ →ₒ S.F} (side : ι ∈ [S.y, S.x])

include side in
theorem function {t : ℝ} {s} (m : s ∈ S.sec₁ t) :
    Skoda.IsFunction S (UltraPower.map late ι (S.Θ (-t) * s)) ∧ (0 ≤ t → S.theta (t, t) * UltraPower.map late ι (S.Θ (-t) * s) ∈ S.sec (t, t)) := by
  obtain ⟨D, le, mem, e⟩ : ∃ D, (0 ≤ t → D ≤ (t, t)) ∧ UltraPower.map late ι s ∈ S.sec D ∧ UltraPower.map late ι (S.Θ (-t)) = S.theta (-D) := by
    obtain rfl | rfl := List.mem_pair.1 side
    exacts [⟨(t, 0), fun p => ⟨le_rfl, p⟩, m.1, by simp [Diagonal.Square.theta]⟩, ⟨(0, t), fun p => ⟨p, le_rfl⟩, m.2, by simp [Diagonal.Square.theta]⟩]
  rw [map_mul, e]
  exact ⟨Skoda.isFunction_of_mem mem, fun p => by simpa [← sub_eq_add_neg] using S.mul_mem (Skoda.theta_mem (sub_nonneg.2 (le p))) mem⟩

@[reducible] def law (P : Skoda.Places S 𝓖) : Law ℓ.Θ where
  Index := P.Index
  μ := P.μ
  Field := P.Field
  val x t s := valueAt P x ι t (UltraPower.map late ℓ.hom s)
  one x := by simp [valueAt, P.one]
  theta x a t s := by simp only [valueAt, map_mul _ (ℓ.Θ a), ℓ.theta, ← mul_assoc, ← S.Θ.map_add_eq_mul, neg_add_rev, neg_add_cancel_right]
  copy x t g s := by simp only [valueAt, ← P.copy, ← map_smul, smul_mul', S.Θ_scalar]
  add a b _ := by simpa only [valueAt, map_add, mul_add] using P.add (function side (ℓ.sec a)).1 (function side (ℓ.sec b)).1
  mul {t t' s s'} a b := (P.mul (function side (ℓ.sec a)).1 (function side (ℓ.sec b)).1).mono fun x => .trans <| by
    rw [← map_mul, (True.IsScalar.commute ⟨S.Θ.val_isUnit (-t'), (S.Θ_scalar · _)⟩ _).symm.mul_mul_mul_comm, ← S.Θ.map_add_eq_mul, ← neg_add, ← map_mul]; rfl
  rank_le a := (P.rank_le (function side (ℓ.sec a)).1).mono fun x l => l.trans (by rw [OpHom.rank_map, rank_unit_mul (S.Θ.val_isUnit _), OpHom.rank_map])
  measurable _ _ := P.measurable _
  moderate := P.moderate.imp fun C h t p s m => by
    have := h.2 t p _ ((function side (ℓ.sec m)).2 p)
    rw [Skoda.theta_mul, neg_add_cancel, Skoda.theta_zero, one_mul] at this
    exact this.imp_right fun l u => l ((Skoda.isUnit_theta _).mul (((S.Θ.val_isUnit _).mul (u.map _)).map _))

theorem exists_chart (C : MeasuredChart X j W t δ) {R : Set Site} (count : R.Countable) : ∃ C' : Chart S W t δ, C'.α = C.α ∧ Disjoint C'.sites R ∧
    ∀ (P : Skoda.Places S 𝓖) x η, C.IsSound ((ℓ.law side P).val x t) η → C'.IsSound (valueAt P x ι t) C.ν η := by
  obtain ⟨Z, c, lies⟩ := exists_lies C.p
  obtain ⟨g, away⟩ := Site.exists_disjoint (C.T.countable.union c) count
  refine ⟨{ C with
    T := C.T.move g, full := ⟨(Sht.line _ n).move_mem C.full.mem g, C.full.width, by simp [C.full.top]⟩
    p := fun i => UltraPower.map late ℓ.hom (g • C.p i), mem := fun i => ℓ.sec (copy_mem g (C.mem i)), finite := inferInstance
    sites := g '' (C.T.sites ∪ Z), countable := (C.T.countable.union c).image g, subset := Set.image_mono Set.subset_union_left
    lies := fun i => (OpHom.lies_iff _).2 (((Lies.apply lies i).mono Set.subset_union_right).image g)
    kills := fun i e le => ?_ }, rfl, away.symm, fun P x η h => ⟨C.k, C.fits, le_trans (measure_mono ?_) h⟩⟩
  · obtain ⟨q, u, ker, small⟩ := C.kills i
    have zero : S.fixed (g • q) * e = 0 := by
      have := le.trans (S.emb.mono (((perm g).mono ker).trans (Op.ker_smul ..).ge)) (show (fun _ => e) ∈ ran e from Submodule.mem_span_singleton_self _)
      rw [← Op.ker_map, Op.mem_ker] at this
      exact (DFunLike.congr_fun (toOp_ofOp (Op.mapHom S.emb.toHom (g • q))) e).trans this
    rw [← rank_smul g, ← (UltraPower.map late ℓ.hom).rank_map] at small
    refine le_trans (le_of_eq (congrArg _ ?_)) ((rank_mul_le_left _ (UltraPower.diag late e)).trans small)
    rw [smul_add, smul_mul', ← map_smul, ← map_smul, map_add, map_mul, UltraPower.map_diag, ℓ.fixed, add_mul, mul_assoc, ← map_mul (UltraPower.diag late), zero]; simp
  intro a bad c int
  have := bad (g • c ·) fun i => (int i).trans (v_smul ..).ge
  have copy := (ℓ.law side P).copy x t g
  dsimp only [law] at copy this ⊢
  simpa only [copy, ← smul_mul', ← Finset.smul_sum, rks_smul] using this

end Link

theorem hasFrames {S} (ℓ : Link X j S) {c : ℝ} (hom : X.geometry.Uniform (ℕ → 𝔾) c) (labels : ByLabels 𝔾 X j) (ratios : HasLineRatios X j) : HasFrames S 𝓖 := by
  obtain ⟨α₀, smooth, pos⟩ : ∃ α₀ ∈ Base.smooth n, 0 < α₀.mass := by
    obtain ⟨ψ, e, -⟩ := Maass.Divisor.exists_disjoint (0 : Maass.Divisor (FarGroup n) (V n)) 0 zero_le_two
    obtain ⟨χ, m, l⟩ := Base.dense_smooth ψ 1 one_pos
    have := Maass.Divisor.mass_mono (le_tsub_add (a := χ) (b := ψ))
    exact ⟨χ, m, by rw [Maass.Divisor.mass_add] at this; linarith [(χ - ψ).mass_nonneg]⟩
  obtain ⟨U, cpt, u⟩ := exists_compact_mem_nhds (0 : V n)
  refine ⟨α₀, U, cpt, (eventually_gt_atTop 0).frequently.mono fun W W₀ δ δ₀ => ?_⟩
  obtain ⟨t, t₀, h⟩ := exists_countable_ae_isSound hom labels ratios ℓ.deg smooth pos W₀ δ₀
  refine ⟨t, by positivity, fun B b R count ι side P η η₀ => ?_⟩
  obtain ⟨𝓒, c, good, ae⟩ := h U u B b (ℓ.law side P) η η₀
  choose f same away sound using fun C : MeasuredChart X j W t δ => ℓ.exists_chart (𝓖 := 𝓖) side C count
  exact ⟨f '' 𝓒, c.image f, Set.forall_mem_image.2 fun C m => ⟨same C ▸ (good C m).1, away C⟩,
    ae.mono fun x ⟨C, m, s⟩ => ⟨_, ⟨C, m, rfl⟩, _, (good C m).2, sound C P x η s⟩⟩

end FormsAsCovers.Blur.Sound
