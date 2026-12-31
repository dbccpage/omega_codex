import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.HallIdeal
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.NoCommonZero
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Torsion
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Rigidity.OverlapLabel
import Gln.GaussianModel.AllRanks.Variety.SystemProducts

noncomputable section
namespace FormsAsCovers.Blur.Sound
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology MeasureTheory
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open scoped ENNReal Pointwise

theorem le_v_of_hall {E : Type} [VField E] {τ σ u b b' : E} {η r : ℝ} (eq : od τ = ev σ * b + ev u * b') (small : rks η σ + ‖u‖ < 1) (le : r ≤ v b) : (η + r : ℝ) ≤ v τ := by
  have same (j) (a : E) : v (moveHom j a) = v a := v_smul ..
  obtain ⟨a, deep, -, rank⟩ := exists_le_v_rank η σ
  obtain ⟨e, int, i, fix, -, r₁⟩ := exists_idem_image u
  obtain ⟨f, int', i', fix', -, r₂⟩ := exists_idem_image ((1 - e) * (σ - a))
  let l : 𝒪 E := (1 - .mk f int') * (1 - .mk e int)
  have big : 0 < rks 0 (l : E) := by
    have := rks_sylvester 0 0 (1 - f) (1 - e)
    rw [rks_idem (IsIdempotentElem.one_sub i) le_rfl, rks_idem (IsIdempotentElem.one_sub i') le_rfl, rank_one_sub i, rank_one_sub i', add_zero] at this
    change 0 < rks 0 ((1 - f) * (1 - e)); linarith [rank_mul_le_right (1 - e) (σ - a)]
  have kill : l * u = 0 := by change (1 - f) * (1 - e) * u = 0; rw [mul_assoc, one_sub_mul e, fix]; simp
  have kill' : l * σ = l * a := by rw [← sub_eq_zero, ← mul_sub]; change (1 - f) * (1 - e) * _ = 0; rw [mul_assoc, one_sub_mul f, fix', sub_self]
  have key : (η + r : ℝ) ≤ v (ev (l : E) * od τ) := by
    simp only [eq, mul_add, ← mul_assoc, ← map_mul, kill, kill', map_zero, zero_mul, add_zero]
    exact le_v_mul ((deep.trans (v_le_mul_left l.v_nonneg _)).trans (same ..).ge) le
  obtain ⟨q, lt⟩ := exists_lt_nsmul big 1
  obtain ⟨c, c', sum⟩ := Rigid.exists_sum_eq (p := 1) (nsmul_eq_mul q (rks 0 (l : E)) ▸ lt.le) (by simp)
  rw [← same TestsBoundedBy.odd, ← one_mul (moveHom _ τ), ← map_one (ev.comp (𝒪.incl E).toRingHom), ← sum, map_sum, Finset.sum_mul]
  refine le_v_sum fun j _ => ?_
  change _ ≤ v (ev ((c j : E) * l * c' j) * od τ)
  rw [map_mul, map_mul, (commute_evenEmbedding_oddEmbedding ..).right_comm, mul_assoc (ev _) (ev _)]
  exact Valued.Basic.le_v_mid ((c j).v_nonneg.trans (same ..).ge) key ((c' j).v_nonneg.trans (same ..).ge)

variable {R 𝔾 : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {Y : Geometry R} {Θ : AddChar ℝ R} {σ τ s : R} {t w δ η T : ℝ}

variable (Θ) in
structure Law where
  Index : Type
  [space : MeasurableSpace Index]
  μ : Measure Index
  Field : Index → Type
  [valued : ∀ x, VField (Field x)]
  val (x : Index) (t : ℝ) : R → Field x
  one (x) : val x 0 1 = 1
  theta (x : Index) (a t : ℝ) (s : R) : val x (a + t) (Θ a * s) = val x t s
  copy (x : Index) (t : ℝ) (g : 𝔖) (s : R) : val x t (g • s) = g • val x t s
  add {t : ℝ} {s s' : R} : s ∈ sec R t → s' ∈ sec R t → 0 ≤ t → ∀ᵐ x ∂μ, val x t (s + s') = val x t s + val x t s'
  mul {t t' : ℝ} {s s' : R} : s ∈ sec R t → s' ∈ sec R t' → ∀ᵐ x ∂μ, val x (t + t') (s * s') = val x t s * val x t' s'
  rank_le {t : ℝ} {s : R} : s ∈ sec R t → ∀ᵐ x ∂μ, ‖val x t s‖ ≤ ‖s‖
  measurable (t : ℝ) (s : R) (r : ℝ) : Measurable fun x => rks r (val x t s)
  moderate : ∃ C : ℝ, ∀ t ≥ 0, ∀ s ∈ sec R t, (∀ᵐ x ∂μ, (-(C * t) : ℝ) ≤ v (val x t s)) ∧ (IsUnit s → ∫⁻ x, len (val x t s) ∂μ ≤ .ofReal (C * t))

attribute [instance] Law.space Law.valued

theorem IsHall.mul (h : IsHall σ τ t w δ) {c} (const : c ∈ consts R) (m : s ∈ sec R T) : IsHall σ (c * τ * s) t (w + T) δ := by
  obtain ⟨deg, u, y, small, b, sb, b', sb', eq⟩ := h
  have mem {b} (h : b ∈ sec R w) : od c * b * od s ∈ sec R (w + T) := mul_mem_sec (const_mul_mem (CField.smul_const _ const) h) (copy_mem _ m)
  refine ⟨add_assoc t w T ▸ mul_mem_sec (const_mul_mem const deg) m, u, y, small, _, mem sb, _, mem sb', ?_⟩
  simp only [map_mul, eq, mul_add, add_mul, ← mul_assoc, (commute_evenEmbedding_oddEmbedding ..).eq]

namespace Law
variable (P : Law Θ)

theorem hall (x : σ ∈ sec R t) (h : IsHall σ τ t w δ) (p : 0 ≤ t + w) :
    ∃ b ∈ sec R w, ∀ᵐ x ∂P.μ, rks η (P.val x t σ) < 1 - δ → ∀ r : ℝ, r ≤ v (P.val x w b) → (η + r : ℝ) ≤ v (P.val x (t + w) τ) := by
  obtain ⟨-, u, y, small, b, sb, b', sb', eq⟩ := h
  have x' : ev σ ∈ sec R t := copy_mem _ x
  have y' : ev u ∈ sec R t := copy_mem _ y
  refine ⟨b, sb, ?_⟩
  filter_upwards [P.add (mul_mem_sec x' sb) (mul_mem_sec y' sb') p, P.mul x' sb, P.mul y' sb', P.rank_le y] with x add mul mul' rank bad r le
  have move (j t s) : P.val x t (moveHom j s) = moveHom j (P.val x t s) := map_move j _ (P.copy x t) s
  rw [← eq, mul, mul', ev, od, move, move, move] at add
  exact le_v_of_hall add (by linarith) le

theorem cancel {ν β : ℕ → R} (m : s ∈ sec R t) (p : 0 ≤ t) (narrow : ∀ n, ν n ∈ sec R (2⁻¹ ^ n)) (unit : ∀ n, IsUnit (ν n)) (deg : ∀ n, β n ∈ sec R (t + 2⁻¹ ^ n))
    (near : ∀ n, ‖s * ν n - β n‖ ≤ 2⁻¹ ^ n) : ∀ᵐ x ∂P.μ, ∀ r : ℝ, (∀ n, r ≤ v (P.val x (t + 2⁻¹ ^ n) (β n))) → r ≤ v (P.val x t s) := by
  obtain ⟨C, mod⟩ := P.moderate
  have geom : Summable fun n => (2⁻¹ : ℝ) ^ n := summable_geometric_of_lt_one (by simp) (by norm_num)
  have lim (γ : ℚ) : ∀ᵐ x ∂P.μ, ∑' n, ENNReal.ofReal (γ * (1 - rks γ (P.val x (2⁻¹ ^ n) (ν n)))) < ∞ := by
    have meas (n) := (((P.measurable (2⁻¹ ^ n) (ν n) γ).const_sub 1).const_mul (γ : ℝ)).ennreal_ofReal
    refine ae_lt_top (.tsum meas) (ne_top_of_le_ne_top (geom.mul_left C).tsum_ofReal_ne_top ((lintegral_tsum fun n => (meas n).aemeasurable).trans_le ?_))
    exact ENNReal.tsum_le_tsum fun n => (lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (mul_le_lenTo ..)).trans (lenTo_le_len ..)).trans
      ((mod _ (by positivity) _ (narrow n)).2 (unit n))
  have diff (n) := sub_mem (mul_mem_sec m (narrow n)) (deg n)
  filter_upwards [ae_all_iff.2 lim, ae_all_iff.2 fun n => P.add (diff n) (deg n) (by positivity), ae_all_iff.2 fun n => P.mul m (narrow n),
    ae_all_iff.2 fun n => P.rank_le (diff n)] with x lim add mul rank r le
  refine le_v_iff_rks.2 fun q lt => (rks_nonneg ..).eq_or_lt.elim Eq.symm fun pos => ?_
  obtain ⟨γ, γ₀, gap⟩ := exists_rat_btwn (sub_pos.2 lt)
  obtain ⟨n, a, b⟩ := (((ENNReal.tendsto_atTop_zero_of_tsum_ne_top (lim γ).ne).eventually_lt_const (ENNReal.ofReal_pos.2 (mul_pos γ₀ (half_pos pos)))).and
    (geom.tendsto_atTop_zero.eventually_lt_const (half_pos pos))).exists
  have := rks_sylvester q γ (P.val x t s) (P.val x (2⁻¹ ^ n) (ν n))
  rw [← mul, ← sub_add_cancel (s * ν n) (β n), add, rks_add_of_rks_eq_zero (rks_eq_zero_of_le (le n) (by linarith))] at this
  grw [rks_le_rank (q + γ), rank, near] at this
  linarith [lt_of_mul_lt_mul_left (ENNReal.ofReal_lt_ofReal_iff'.1 a).1 γ₀.le]

variable (strong : Y.Strong 𝔾) (ample : Y.Ample) (deg : ∀ t ≥ 0, Θ t ∈ sec R t)
include strong ample deg

theorem _root_.FormsAsCovers.Blur.Sound.exists_fraction {H : Set R} {ε : ℝ} (p : 0 < ε) (m : s ∈ sec R t) (gen : Y.G (Y.Γ (t + ε)) (span Y.toSpace H T) = 0) :
    ∃ ν ∈ sec R ε, IsUnit ν ∧ ∃ β ∈ AddSubmonoid.closure (consts R * H * sec R T : Set R), ‖s * ν - β‖ ≤ ε := by
  obtain ⟨v, v₀, d, vol⟩ := ample.volume
  have len : 0 < Y.len (Y.Γ ε) := by rw [vol _ p]; positivity
  obtain ⟨F, lt⟩ := exists_finset Y.G (Y.finite _) (gen.trans_lt (ENNReal.ofReal_pos.2 (mul_pos p len)))
  obtain ⟨τ, sτ, big, b, sb, eq⟩ := Blur.exists_factor strong len p.le ((Y.G.mono_left (Y.im_le m ε)).trans lt.le)
  obtain ⟨c, const, small, unit⟩ := exists_complete (Θ (-ε) * τ)
  refine ⟨τ + Θ ε * c, add_mem sτ (mul_const_mem (deg _ p.le) const), by simpa [mul_add, ← mul_assoc, ← Θ.map_add_eq_mul] using (Θ.val_isUnit ε).mul unit, s * τ,
    eq ▸ sum_mem fun j _ => AddSubmonoid.subset_closure (Set.mul_mem_mul (Set.mul_mem_mul j.1.1.2 j.1.2.2) (sb j)), ?_⟩
  grw [mul_add, add_sub_cancel_left, rank_mul_le_right, rank_mul_le_right, small, rank_unit_mul (Θ.val_isUnit _)]; linarith

theorem exists_sound {S : Set R} (sub : S ⊆ sec R t) (one : 1 ≤ t) (w₀ : 0 ≤ w) (T₀ : 0 ≤ T) (pos : 0 < η)
    (gen : ∀ n : ℕ, Y.G (Y.Γ (t + w + (T + 2⁻¹ ^ n))) (span Y.toSpace {τ | ∃ σ ∈ S, IsHall σ τ t w δ} (T + 2⁻¹ ^ n)) = 0) :
    ∃ C ⊆ S, C.Countable ∧ ∀ᵐ x ∂P.μ, ∃ σ ∈ C, 1 - δ ≤ rks η (P.val x t σ) := by
  let bad := ae P.μ ⊓ countableGenerate ((fun σ => {x | rks η (P.val x t σ) < 1 - δ}) '' S)
  have ae {p : P.Index → Prop} (h : ∀ᵐ x ∂P.μ, p x) : ∀ᶠ x in bad, p x := h.filter_mono inf_le_left
  have step (r : ℝ) (h : ∀ s ∈ sec R (t + w + T), ∀ᶠ x in bad, r ≤ v (P.val x (t + w + T) s)) (s) (m : s ∈ sec R (t + w + T)) :
      ∀ᶠ x in bad, (η + r : ℝ) ≤ v (P.val x (t + w + T) s) := by
    choose ν narrow unit β mem near using fun n => exists_fraction strong ample deg (by positivity) m (add_assoc (t + w) T _ ▸ gen n)
    have all (n) : β n ∈ sec R (t + w + T + 2⁻¹ ^ n) ∧ ∀ᶠ x in bad, (η + r : ℝ) ≤ v (P.val x (t + w + T + 2⁻¹ ^ n) (β n)) := by
      refine AddSubmonoid.closure_induction ?_ ⟨zero_mem _, ae ((P.rank_le (zero_mem _)).mono fun x z => by rw [norm_le_zero_iff.1 (z.trans_eq norm_zero)]; simp)⟩
        (fun _ _ _ _ a b => ⟨add_mem a.1 b.1, by filter_upwards [a.2, b.2, ae (P.add a.1 b.1 (by positivity))] with x a b e using e ▸ le_v_add a b⟩) (mem n)
      rintro _ ⟨_, ⟨c, const, τ, ⟨σ, x, hall⟩, rfl⟩, b, sb, rfl⟩
      replace hall := hall.mul const sb
      obtain ⟨b, sb, le⟩ := P.hall (η := η) (sub x) hall (by positivity)
      have e : t - 2⁻¹ ^ n + (w + (T + 2⁻¹ ^ n)) = t + w + T := by ring
      have := h _ (e ▸ mul_mem_sec (deg _ (sub_nonneg.2 ((pow_le_one₀ (by simp) (by norm_num)).trans one))) sb)
      simp only [← e, P.theta] at this
      simp only [add_assoc]
      exact ⟨hall.1, by filter_upwards [this, ae le, mem_inf_of_right (CountableGenerateSets.basic ⟨σ, x, rfl⟩)] with x a b c using b c r a⟩
    filter_upwards [eventually_countable_forall.2 fun n => (all n).2, ae (P.cancel m (by positivity) narrow unit (fun n => (all n).1) near)] with x a b using b _ a
  obtain ⟨C, mod⟩ := P.moderate
  have all (N : ℕ) : ∀ s ∈ sec R (t + w + T), ∀ᶠ x in bad, (N • η - C * (t + w + T) : ℝ) ≤ v (P.val x (t + w + T) s) := by
    induction N with
    | zero => rw [zero_smul, zero_sub]; exact fun s m => ae (mod _ (by positivity) s m).1
    | succ N h => rw [succ_nsmul', add_sub_assoc]; exact step _ h
  obtain ⟨N, lt⟩ := exists_lt_nsmul pos (C * (t + w + T))
  obtain ⟨A, full, B, mem, le⟩ := mem_inf_iff_superset.1 (all N _ (deg _ (by positivity)))
  obtain ⟨𝓒, l, count, inter⟩ := mem_countableGenerate_iff.1 mem
  choose! f m e using l
  refine ⟨f '' 𝓒, Set.image_subset_iff.2 m, count.image _, mem_of_superset full fun x a => by_contra fun no => lt.not_ge ?_⟩
  have := le ⟨a, inter fun U u => (e u).le (lt_of_not_ge fun h => no ⟨_, ⟨U, u, rfl⟩, h⟩)⟩
  have val := P.theta x (t + w + T) 0 1
  rw [add_zero, mul_one, P.one] at val
  rwa [Set.mem_ofPred_eq, val, v_one, EReal.coe_nonpos, sub_nonpos] at this

end Law
end FormsAsCovers.Blur.Sound
