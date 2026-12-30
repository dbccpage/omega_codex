import Gln.GaussianModel.RankTwo.SignComparison.Cuts.SharpCutExistence
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles
import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddingLemmaFamily

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology

theorem incl_of_sub {Ω : Lin} [Tensor Ω] {k : SubField Ω} {G R : Sys Ω} {ε : ℝ} (h : G.IsSub k R) (e : 0 ≤ ε) (l : R.rank ≤ (1 + ε) * G.rank) : Sys.Incl k ε G R := by
  have := h.rank_le
  obtain ⟨C, N, A, -, le, rfl, rfl⟩ := h
  simp only [Sys.rank_sys] at l this
  exact Sys.incl_sys le (by simpa using mul_nonneg e (exc_nonneg N A)) (by linear_combination l + ε * this)

theorem incl_of_mul {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X G R : Sys Ω} {ε : ℝ} (h : (G * X).IsSub V.const R) (g : G.Over V.const V.field) (e : 0 ≤ ε)
    (l : R.rank ≤ (1 + ε) * (G * X).rank) : Sys.Incl V.const (2 * ε) X R :=
  ((Sys.incl_mul V.rich V.swaps X g).trans (mul_comm G X ▸ incl_of_sub h e l) le_rfl).mono (by simp)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {R T X Y Z : ∀ n, Sys (Ω n)} {a b : Fin 2 → ℝ} {c d δ ε : ℝ}

variable (𝓕) in
def Enters (X Y : ∀ n, Sys (Ω n)) : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Embeds (𝓕.const n) ε (X n) (Y n)

theorem Enters.passes_back (h : Enters 𝓕 Y R) (y : 𝓕.Line Y) (r : 𝓕.Rational R) (le : NumLe (𝓕.cls R) (𝓕.cls Y)) (δ0 : 0 < δ) (pos : 0 < ε) :
    ∃ O b, 𝓕.Box O b ∧ (∀ i, b i < δ) ∧ ∀ᶠ n in 𝓕.𝒰, Passes (𝓕.const n) ε (R n) (Y n * O n) := by
  obtain ⟨e, e0 : 0 < e, e1, e2⟩ := (eventually_mem_nhdsWithin.and <| (near (f := fun e => e) (g := fun _ => 1 / 8) (by simp)).and (near (f := (9 * ·)) (g := fun _ => ε) (by simpa))).exists
  obtain ⟨F, f⟩ := 𝓕.exists_box (a := fun _ => δ / 2) fun _ => by positivity
  have o := f.even.over; have p := y.mul f.line; have q := r.mul f.even.rational
  obtain ⟨μ, μ0, flat⟩ : ∃ μ > 0, 𝓕.hull F μ = μ := ⟨∏ _ : Fin 2, δ / 2, by positivity, by rw [f.hull_eq (by positivity), min_self]⟩
  have full {Λ} (l : 0 ≤ Λ) := p.hull_eq l
  have less : 𝓕.vol (𝓕.cls (R * F)) ≤ 𝓕.vol (𝓕.cls (Y * F)) := by
    have : NumLe (𝓕.cls (R * F)) (𝓕.cls (Y * F)) := by rw [cls_mul r f.even.rational, cls_mul y.rational f.even.rational]; exact le.add (.refl _)
    simp only [vol_eq_dot]; linarith [this (.cls (R * F)), this (.cls (Y * F)), dot_comm (𝓕.cls (R * F)) (𝓕.cls (Y * F))]
  generalize 𝓕.vol (𝓕.cls (Y * F)) = v at full less
  have ge : μ ≤ v := (flat.ge.trans ((mul_comm F Y ▸ covers_mul o y.over).hull_le p.over o μ0.le)).trans ((full μ0.le).trans_le (min_le_left ..))
  have v0 := μ0.trans_le ge
  obtain ⟨Λ, big, few⟩ := ((eventually_ge_atTop v).and ((tendsto_id.const_mul_atTop e0).eventually_ge_atTop (v + e * μ / 2))).exists
  have l := v0.le.trans big
  have covers : 𝓕.Covers R Y := fun ε p => by
    filter_upwards [h _ (half_pos p), y.over, r.over] with n h y r using (h.covers (𝓕.term n).rich y r).mono (by linarith)
  have top : 𝓕.hullOver .univ (R * F) Λ < v + e * μ / 2 := by
    have := hull_sub_le q v0 big ((price_hull_le_parameter₂ q.over v0.le).antisymm (by simpa [full v0.le] using (covers.mul_right o).hull_le q.over p.over v0.le))
    grw [volume_eq_vol (.cls _), less, sub_self] at this
    rw [hullOver_univ q.over l]; linarith [mul_pos e0 μ0]
  obtain ⟨T, thin, top⟩ := ((eventually_width_le_of_mem .univ (show 0 < δ / 4 by positivity)).and ((tendsto_hullOver .univ q.over l).eventually_lt_const top)).exists
  have κ := T.unit_pos .univ
  have low {X Λ c} (x : 𝓕.Over X) (l : 0 ≤ Λ) (h : c < 𝓕.hull X Λ) :=
    Stable.eventually_le_hull (T.over.mul x) κ l ((hullOver_univ x l ▸ h).trans_le (T.hullOver_le _ x l))
  refine ⟨_, _, f.mul T.box, fun i => by have := thin i (Finset.mem_univ i); simp only [Pi.add_apply]; linarith, ?_⟩
  filter_upwards [Stable.eventually_hull_le (T.over.mul q.over) κ l top, low (c := v - e * μ / 2) p.over l (by simp [full l, big, e0, μ0]),
    low (c := (1 - e) * μ) o μ0.le (by linarith [mul_pos e0 μ0]), h (e * μ / Λ) (div_pos (mul_pos e0 μ0) (v0.trans_le big)), o.mul T.over, y.over, r.over] with n top low flat h o y r
  simp only [Pi.mul_apply, mul_comm (T.sys n), mul_assoc (Y n), mul_assoc (R n), id] at top low flat o few ⊢
  replace κ := κ n; have l := v0.trans_le big; have rich := (𝓕.term n).rich
  generalize F n * T.sys n = O at *; generalize T.unit .univ n = u at *
  refine (passes_of r.pos fun K s d C sol share s0 s1 d0 d1 => ?_).mono e2.le
  refine ((sol.mul_right o.source).back (s := (1 - e) * s) (μ := μ * u) (Λ := Λ * u) (ε := e) (h.mul_right O) rich (y.mul o) (r.mul o) (𝓕.term n).le (by positivity) (by grw [ge, big]) ?_
    (by linear_combination top + u * few) (by linarith only [top, low]) (le_of_eq (by field)) (mul_nonneg (by linarith only [e1]) s0) (by linear_combination s1 + mul_nonneg e0.le s0) d0 d1 e1.le).mono
    (by linear_combination e * s1) (by linarith only [e0])
  have := o.pos; have := r.pos
  grw [mul_comm C, ← Sys.unnormalizedHull_le_mul rich o.source sol.isSub.source (by positivity), o.raw_eq_rank_mul_hull, ← share, ← flat, Sys.rank_mul]; apply le_of_eq; ring

variable (𝓕) in
structure Square (X : ∀ n, Sys (Ω n)) (c : ℝ) : Prop where
  line : 𝓕.Line X
  dot (ξ) : 𝓕.dot ξ (𝓕.cls X) = c * 𝓕.dot ξ 𝓕.rulings

theorem square_of_box (x : 𝓕.Box X fun _ => c) : Square 𝓕 X c := ⟨x.line, by simp [x.cls_eq, rulings, mul_add]⟩

namespace Square

theorem mul (x : Square 𝓕 X c) (y : Square 𝓕 Y d) : Square 𝓕 (X * Y) (c + d) :=
  ⟨x.line.mul y.line, by simp [cls_mul x.line.rational y.line.rational, x.dot, y.dot, add_mul]⟩

theorem even (x : Square 𝓕 X c) : 𝓕.Even X fun _ => c := by
  convert x.line.even with i
  simpa [dot_ruling, degree_cls x.line.rational] using (x.dot (𝓕.ruling (i - 1))).symm

theorem embeds (x : Square 𝓕 X c) (e : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in (𝓕.term n).pads ((c + ε) * 𝓕.unit n), Sys.Embeds (𝓕.const n) ε (X n) p.1 :=
  x.even.embeds (by rw [Fin.prod_univ_two, x.line.hull_eq (mul_self_nonneg c), vol_eq_dot, x.dot, dot_comm, x.dot]; simp [← mul_assoc]) (by simpa) e

theorem passes (x : Square 𝓕 X c) (y : Square 𝓕 Y c) (δ0 : 0 < δ) (e : 0 < ε) : ∃ O b, 𝓕.Box O b ∧ (∀ i, b i < δ) ∧ ∀ᶠ n in 𝓕.𝒰, Passes (𝓕.const n) ε (X n) (Y n * O n) := by
  obtain ⟨V, v, left, right⟩ : ∃ V, (𝓕.Box V fun _ => c) ∧ Enters 𝓕 X V ∧ Enters 𝓕 Y V := by
    obtain ⟨ε, p, lim, h⟩ := exists_slow_pos fun ε e => ((x.embeds e).and (y.embeds e)).mono fun n h =>
      have := (𝓕.term n).pads_neBot (mul_pos (add_pos_of_nonneg_of_pos (x.even.nonneg 0) e) (𝓕.unit_pos n))
      (h.1.and (h.2.and ((𝓕.term n).pads_isPad ∅ _ (lt_min e (mul_pos e (𝓕.unit_pos n)))))).exists
    obtain ⟨V, h⟩ := skolem.1 h
    obtain ⟨B, b⟩ := skolem.1 (h.mono fun _ h => h.2.2.box)
    refine ⟨fun n => (V n).1, box_of_factors (even_of_isBox (V := B) (d := fun n _ => c + ε n) (fun _ => by simpa using lim.const_add c) fun δ d => by
      filter_upwards [b, lim.eventually_le_const d] with n b l using b.1.mono (min_le_of_right_le (mul_le_mul_of_nonneg_right l (𝓕.unit_pos n).le)) (min_le_of_left_le l))
      (b.mono fun _ h => h.2), fun δ d => ?_, fun δ d => ?_⟩ <;> filter_upwards [h, lim.eventually_le_const d] with n h l
    exacts [h.1.mono (by linarith), h.2.1.mono (by linarith)]
  obtain ⟨O, b, o, l, h⟩ := right.passes_back y.line v.even.rational (fun ξ _ => by rw [y.dot, (square_of_box v).dot]) δ0 (half_pos e)
  refine ⟨O, b, o, l, ?_⟩
  filter_upwards [h, left (ε / 6) (by positivity), x.line.over] with n h l x using ((passes_of_embeds l (𝓕.term n).rich x.pos (by positivity)).trans h).mono (by linarith)

end Square

theorem cls_le_of_covers {L} {ε : I → ℝ} (x : 𝓕.Rational X) (l : 𝓕.Rational L) (p : ∀ n, 0 < ε n) (lim : Tendsto ε 𝓕.𝒰 (𝓝 0))
    (h : ∀ᶠ n in 𝓕.𝒰, Low (𝓕.term n) (𝓕.unit n) (ε n)⁻¹ d (R n) ∧ ∃ T, Low (𝓕.term n) (𝓕.unit n) (ε n)⁻¹ (3 * ε n) T ∧ Sys.Covers (𝓕.const n) (ε n) (X n * L n * T) (R n * L n)) :
    𝓕.Rational R ∧ 𝓕.cls R ≤ 𝓕.cls X := by
  have r := (rational_of_low p lim tendsto_const_nhds (h.mono fun _ h => h.1)).1
  obtain ⟨T, h⟩ := skolem.1 (h.mono fun _ h => h.2)
  have ⟨t, z⟩ := rational_of_low p lim (lim.const_mul 3) (h.mono fun _ h => h.1)
  have := Covers.cls_le (fun δ d => by filter_upwards [h, lim.eventually_le_const d] with n h using h.2.mono) ((x.mul l).mul t) (r.mul l)
  rw [cls_mul (x.mul l) t, cls_mul x l, cls_mul r l, cls_eq_zero (X := T) fun i => (deg_nonneg T i).antisymm' (by simpa using z i)] at this
  exact ⟨r, by simpa using this⟩

theorem exists_rational_common_incl (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (roots : Growth.HasRoots 𝓕 (X * Z) a) (s : Square 𝓕 (X * Z) c) (s' : Square 𝓕 (Y * Z) c) :
    ∃ R, 𝓕.Rational R ∧ 𝓕.cls R ≤ 𝓕.cls Y ∧ 𝓕.Incl X R ∧ 𝓕.Incl Y R := by
  have l := s.line.rational
  obtain ⟨d, deg⟩ := Finite.exists_le (𝓕.deg (Y * (X * Z)))
  have term (ε) (e0 : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, ε ≤ 1 → ∃ R, (Low (𝓕.term n) (𝓕.unit n) ε⁻¹ (3 * (d + 2) + 2) R ∧ ∃ T, Low (𝓕.term n) (𝓕.unit n) ε⁻¹ (3 * ε) T ∧
      Sys.Covers (𝓕.const n) ε (Y n * (X * Z) n * T) (R * (X * Z) n)) ∧ Sys.Incl (𝓕.const n) (2 * ε) (X n) R ∧ Sys.Incl (𝓕.const n) (2 * ε) (Y n) R := by
    refine eventually_imp_distrib_left.2 fun e1 => ?_
    obtain ⟨σ, σ0, η, η0, Λ, big, T, T', t, t', small, solutionsNearlyGenerate₂⟩ := exists_solutionsNearlyGenerate roots e0 e1
    obtain ⟨O, b, o, thin, pass⟩ := ((square_of_box t).mul s).passes ((square_of_box t).mul s') e0 (half_pos η0)
    have w := (t.mul o).even
    filter_upwards [solutionsNearlyGenerate₂ _ (half_pos η0), pass, eventually_low (Λ := Λ) (d := d + 2) ((y.mul l).mul w.rational) (le_trans (by positivity) big)
        fun i => by rw [deg_mul (y.mul l) w.rational, w.deg_eq, Pi.add_apply]; linarith [deg i, thin i],
      eventually_low (Λ := ε⁻¹) (d := 3 * ε) (w.rational.mul t') (by positivity) fun i => by rw [deg_mul w.rational t', w.deg_eq, Pi.add_apply]; linarith [small i, thin i],
      x.over, y.over, o.even.over, t.even.over, l.over, s'.line.over] with n ⟨K, _, _, sol, solutionsNearlyGenerate₂⟩ pass low tiny x y o t l l'
    obtain ⟨G, g, gs⟩ := sol.mono (s' := σ) (e' := η) (by linarith) (by linarith)
    obtain ⟨C, c, cs⟩ := (pass sol).mono (s' := σ) (e' := η) (by linarith) (by linarith)
    have e₁ : T n * (X * Z) n * O n * Y n = (Y * (X * Z) * (T * O)) n := by simp only [Pi.mul_apply]; ac_rfl
    have e₂ : (T * (Y * Z)) n * O n * X n = (Y * (X * Z) * (T * O)) n := by simp only [Pi.mul_apply]; ac_rfl
    have mul {C X : Sys (Ω n)} (h : σ * X.rank ≤ C.rank) (Y) : σ * (X * Y).rank ≤ (C * Y).rank := by simpa [mul_assoc] using mul_le_mul_of_nonneg_right h Y.rank_nonneg
    obtain ⟨R, left, right, rank, r, covers⟩ := solutionsNearlyGenerate₂ (.refl _) low (e₂ ▸ c.mul_right x.source) (e₁ ▸ (g.mul_right o.source).mul_right y.source) (e₁ ▸ mul (mul gs _) _)
    exact ⟨R, ⟨r, _, tiny, by simpa only [sysMap_id, Pi.mul_apply, mul_assoc] using covers⟩,
      incl_of_mul left (c.isSub.over ((t.mul l').mul o) ((mul_pos σ0 ((t.mul l').mul o).pos).trans_le cs)) e0.le (by grw [rank, ← e₂, mul cs]),
      incl_of_mul right ((g.isSub.over (t.mul l) ((mul_pos σ0 (t.mul l).pos).trans_le gs)).mul o) e0.le (by grw [rank, ← e₁, mul (mul gs _)])⟩
  obtain ⟨ε, p, lim, h⟩ := exists_slow_pos term
  obtain ⟨R, h⟩ := skolem.1 ((lim.eventually_le_const one_pos).mp h)
  have ⟨r, le⟩ := cls_le_of_covers y l p lim (h.mono fun _ h => h.1)
  refine ⟨R, r, le, fun δ d => ?_, fun δ d => ?_⟩ <;> filter_upwards [h, lim.eventually_le_const (half_pos d)] with n h l
  exacts [h.2.1.mono (by linarith), h.2.2.mono (by linarith)]

theorem passes_of_squares (x : 𝓕.Rational X) (y : 𝓕.Line Y) (roots : Growth.HasRoots 𝓕 (X * Z) a) (s : Square 𝓕 (X * Z) c) (s' : Square 𝓕 (Y * Z) c)
    (t : 𝓕.Box T fun _ => d) (lt : d < δ) (e : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in (𝓕.term n).pads (δ * 𝓕.unit n), Passes (𝓕.const n) ε (T n * X n) (Y n * p.1) := by
  obtain ⟨R, r, le, left, right⟩ := exists_rational_common_incl x y.rational roots s s'
  have q := t.even.rational
  obtain ⟨O, b, o, thin, back⟩ := Enters.passes_back (Y := T * Y) (R := T * R) (fun ε e => (right.mul_left q.over ε e).mono fun _ h => h.embeds) (t.line.mul y) (q.mul r)
    (.of_le (by simpa [cls_mul q r, cls_mul q y.rational])) (sub_pos.2 lt) (half_pos e)
  have w := t.mul o
  have p : 0 < ε / 12 := by positivity
  filter_upwards [back, left.mul_left q.over _ p, q.over.mul x.over, w.even.over.mul y.over, w.even.embeds (z := δ)
    (by rw [w.hull_eq (Finset.prod_nonneg fun i _ => w.even.nonneg i), min_self]) (fun i => lt_sub_iff_add_lt'.1 (thin i)) p] with n back left x y h
  refine h.mono fun P h => ?_
  have := passes_of_embeds (h.mul_right (Y n)) (𝓕.term n).rich y.pos p.le
  rw [mul_comm P.1, Pi.mul_apply, mul_right_comm] at this
  exact (((passes_of_embeds left.embeds (𝓕.term n).rich x.pos p.le).trans back).trans this).mono (by linarith)

end RankTwoForms.Same.Cuts
