import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AlmostRegularSubquotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularModule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Shear (tw sec twAdd twZero natural_sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

section
variable {r a b N : ℕ} {C : ℝ} {l : Stage r} {σ : Stability l.Cx} {X O : l.Cx} {M : l.Mod} {y : Axes.Form l.𝒜} (w : IsWindow l.A l.h a b N C σ) {c : l.G} {V : Spaces l.c.R}
  {v : V ⟶ (coh 0 X).obj c} (T : Robustness.Ranks.Sub σ (At _ _ c) (Q := X) v) (s : Spans σ (At _ _ c) T.w)
include s

theorem span_kill (x : σ.above (-(1 / 5)) X) (turn : σ.Turns σ.toSlicing (tw l.𝔸 l.c.R y.g).obj (1 / 2)) (z : v ≫ (coh 0 X).act c (c + y.g) y.x = 0) : sec y.cen y.g T.A = 0 := by
  have := pi_gt_three
  have z : T.i ≫ sec y.cen y.g X = 0 := s (turn.above x).mono _ <| by
    obtain ⟨ι, act⟩ := exists_twist X (rfl : c + y.g = _)
    rw [Functor.map_comp, reassoc_of% T.fac]
    exact zero_of_comp_mono ι.hom ((Category.assoc ..).trans ((_ ≫= act y.cen).trans z))
  obtain ⟨_, t⟩ : ∃ q, IsTri ((tw l.𝔸 l.c.R y.g).map T.i) (q : _ ⟶ (tw l.𝔸 l.c.R y.g).obj T.Z) := ⟨_, T.tri.map _⟩
  exact t.cancel_left (T.below.perp ((turn.above T.above).shift (-1) (θ := 1 / 2))) (by rw [← natural_sec, z, zero_comp])

include w in
theorem span_unit (nef : y.g ∈ l.A.nef) (f : T.A ⟶ O) (j : O ⟶ X) (fac : f ≫ j = T.i) (o : σ.above (-(1 / 5)) (cone (sec y.cen y.g O))) (u : M ⟶ coh 0 T.A)
    (k : M.obj c ⟶ V) [Epi k] (eq : u.app c = k ≫ T.w) (_ : Epi (M.act (c - y.g) c y.x)) : IsIso (sec y.cen y.g T.A) := by
  have := pi_gt_three
  have low : σ.below (-(7 / 4)) (cone (sec y.cen y.g T.A)) := σ.below_iff.2 fun W above p => by
    have e := twAdd (neg_add_cancel y.g) W ≪≫ twZero rfl W
    obtain ⟨q, h⟩ := (tw l.𝔸 l.c.R y.g).map_surjective (toCone _ ≫ p ≫ e.inv)
    obtain rfl : q = 0 := s (above_tw (w.up nef) above) _ <| by
      obtain ⟨ι, act⟩ := exists_twist ((tw l.𝔸 l.c.R (-y.g)).obj W) (sub_add_cancel c y.g)
      have z : q ≫ sec y.cen y.g _ = 0 := by rw [natural_sec, h, ← Category.assoc, (tri_cone _).zero, zero_comp]
      refine zero_of_epi_comp k (((reassoc_of% eq) _).symm.trans (zero_of_epi_comp (M.act (c - y.g) c y.x) (((u ≫ cohMap q).comm ..).trans ((_ ≫= (act y.cen).symm).trans ?_))))
      simpa using congr(u.app _ ≫ (cohMap $z).app (c - y.g) ≫ ι.hom)
    exact (tri_cone _).cancel_right ((T.below.shift 1 (θ := -(7 / 4))).perp above) ((zero_of_comp_mono e.inv (by simpa using h.symm)).trans comp_zero.symm)
  obtain ⟨d, t⟩ := (tri_cone (sec y.cen y.g T.A)).inv
  replace low := low.shift (-1) (θ := π - 7 / 4)
  have x : d ≫ f = 0 := (tri_cone (sec y.cen y.g O)).cancel_left (low.perp (o.shift (-1) (θ := π - 7 / 4))) (by
    rw [Category.assoc, natural_sec, ← Category.assoc, t.zero, zero_comp, zero_comp])
  have z : d = 0 := T.tri.cancel_left (low.perp (T.above.shift (-1) (θ := π - 7 / 4))) ((d ≫= fac.symm).trans (by rw [← Category.assoc, x, zero_comp, zero_comp]))
  obtain ⟨g, e⟩ := t.desc (𝟙 T.A) (by simp [z])
  exact isIso_of_split g (.inl e)

end

set_option maxHeartbeats 800000 in
theorem exists_loose (r K : ℕ) [NeZero r] : ∃ b ≥ 1, ∀ᶠ N : ℕ in atTop, ∀ l : Stage r, l.κ.Small l.A ((N : ℝ)⁻¹ • l.h) → (∀ y ∈ l.κ.unit, l.h - y.g ∈ l.A.nef) →
    ∀ {X : l.Cx} {M : l.Mod} (φ : M ⟶ coh 0 X) [Mono φ],
    Clean l.A (N • l.h) 0 X.obj → (∀ n ∈ Icc 1 N, (∀ y ∈ l.κ.unit, Epi (M.act (n • l.h - y.g) (n • l.h) y.x)) ∧ ∀ y ∈ l.κ.kill, M.act (n • l.h) (n • l.h + y.g) y.x = 0) →
    (∀ y ∈ l.κ.unit, kernelLengthOnImage y.g y.x φ ((b : ℕ) • l.h) ≤ 0) → ∃ (F : l.Cx) (Z : l.Mod) (j : Z ⟶ M) (u : Z ⟶ coh 0 F), Clean l.A (K • l.h) 0 F.obj ∧
      (∀ c, K • l.h - c ∈ l.A.nef → IsIso (j.app c) ∧ Mono (u.app c)) ∧ (∀ y ∈ l.κ.kill, sec y.cen y.g F = 0) ∧ (∀ y ∈ l.κ.unit, IsIso (sec y.cen y.g F)) ∧
      ∀ ⦃m θ η : ℝ⦄, (∀ n ∈ Icc 1 N, len (M.obj (n • l.h)) ≤ m) → θ ∈ Set.Icc 0 1 → 0 ≤ η → (∀ s ∈ l.κ.U, s ∈ l.𝒜 (θ • l.h) → kernelLengthOnImage (θ • l.h) s φ (b • l.h) ≤ η) →
        l.κ.gauge l.h θ F ≤ N * (η + θ * m) := by
  obtain ⟨C₀, _, -, -, sharp⟩ := Frame.exists_sharp r
  obtain ⟨a, big⟩ := exists_gt (r + 4 + K)
  obtain ⟨b₀, o, P, -, -, window⟩ := exists_window r (a := a) (by omega)
  obtain ⟨C, window, one⟩ := ((window C₀).and (eventually_ge_atTop 1)).exists
  obtain ⟨b, late, q, D, D1, near⟩ := exists_near r (p := P + 1) (by omega)
  have := cost_twist_constant_pos r 1; have := Frame.slope_pos r; have := weight_pos r; have := pi_gt_three
  obtain ⟨W, hW⟩ : ∃ W, W = cost r 1 * ((r + 1) * (1 + 2 * D * weight r)) := ⟨_, rfl⟩
  have W0 : 0 < W := hW ▸ by positivity
  obtain ⟨E, e₁, e₂⟩ := exists_ge_ge (408000 * C ^ 2 * (r + 1) ^ (b + 1)) ((100 * C ^ 2 * Frame.slope r + 10 * C * (1 + cost r 1) + 1) * (C * W))
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  refine ⟨b, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (a + b + q + r + 3), large (2 * C), large (2 * C * E)] with N l₀ l₁ l₂ l small tiny X M φ _ clean rules inj
  obtain ⟨σ₀, sharp⟩ := sharp l.toCase _ l.ample
  have w := window l.toCase l.moves sharp; have st := steady l.moves sharp (o • l.h)
  generalize σ₀.comap (tw l.𝔸 l.c.R (o • l.h)) = σ at w st
  have nef := l.ample.nef; have order := w.order
  obtain ⟨𝔸, _, e⟩ : ∃ (𝔸 : Axes l.𝒜 r) (_ : Same l.𝔸 𝔸), 𝔸.h = l.h := ⟨l.ample.axes, inferInstance, rfl⟩
  replace near := @near l.toCase 𝔸 _
  rw [e] at near
  obtain ⟨O, j, o, rest, inside, last, near⟩ := near l.ample φ (clean.mono (nef_sub nef))
  have above {X : l.Cx} (x : Clean l.A ((P + 1) • l.h) 0 X.obj) := w.above_of fun n m => x (nef_sub nef ((mem_Icc.1 m).2.trans P.le_succ))
  obtain ⟨T, s⟩ := exists_span w (above (clean.mono (nef_sub nef))) (φ.app (a • l.h))
  obtain ⟨f, fac⟩ := (tri_cone j).lift T.i (s (above rest).mono _ (by rw [Functor.map_comp, reassoc_of% T.fac]; exact inside _ (nef_sub nef)))
  obtain ⟨Z, k, u, eq, top, -, iso⟩ := w.restrict T
  replace iso {c} (m : a • l.h - c ∈ l.A.nef) := iso c m ((w.clean T.above.mono).zero_earlier l.ample (by omega) (φ ≫ cohMap T.q) (nef_sub nef order.2.1) T.kill m)
  have ker {g t η} (pos : 0 ≤ η) (le : kernelLengthOnImage g t φ (b • l.h) ≤ η) (n) (m : n ∈ Icc 1 P) : kernelLengthOnImage g t (𝟙 (coh 0 O)) (n • l.h) ≤ (r + 1) ^ (b + 1) * η := by
    rw [mem_Icc] at m
    have := mono_of_zero (c := n • l.h) (tri_cone j) (rest (nef_sub nef) _ (by simp))
    refine le_trans ?_ (descend (x := fun n => kernelLengthOnImage g t (cohMap j) (n • l.h)) (b := b) (c := r + 1) (by simp) pos (fun n u v y h ih => ?_) m.1 (by omega))
    · simp only [Robustness.Ranks.kernelLengthOnImage, rank_of_mono ((cohMap j).app (n • l.h))]
      exact sub_le_sub (rank_le_src _) (by simpa using rank_comp_le_left ((coh 0 O).act (n • l.h) (n • l.h + g) t) ((cohMap j).app _))
    obtain rfl | v := v.eq_or_lt
    · exact ((kernelLengthOnImage_mono last).trans (le.trans h)).trans (le_mul_of_one_le_left (pos.trans h) (by simp))
    grw [kernelLength_le_mul_shift 𝔸 (cohMap j) fun i _ => clean (by rw [e, ← add_smul]; exact nef_sub nef), e, ← succ_nsmul, ih _ n.lt_succ_self v]
  refine ⟨T.A, Z, k, u, (w.clean (T.tri.isExt.above₁ (above (clean.mono (nef_sub nef))).mono T.above)).mono (by
    rw [smul_smul]; exact nef_sub nef (le_trans (by omega) (Nat.le_mul_of_pos_left b₀ (by omega)))), fun c m => ?_, fun y m => ?_, fun y m => ?_, fun m θ η bound mem pos thick => ?_⟩
  · have := iso (nef_trans (nef_sub nef) m)
    exact ⟨this, mono_of_mono_fac (h := k.app c ≫ φ.app _) congr(($eq).app c).symm⟩
  · refine span_kill T s (above (clean.mono (nef_sub nef))) (w.turns_kill (small.mono nef (inv_anti₀ (by positivity) l₁)) m) ?_
    exact (φ.comm ..).symm.trans (by rw [(rules a (mem_Icc.2 (by omega))).2 y m, zero_comp])
  · have := iso (nef_sub nef le_rfl); have := iso (c := a • l.h - y.g) (by simpa using small.2 y m); have := (rules a (mem_Icc.2 (by omega))).1 y m
    refine span_unit w T s (small.2 y m) f j fac (w.above_of fun n i => ?_) u (k.app _) top
      ((epi_comp_iff_of_isIso _ (k.app (a • l.h))).1 (by rw [k.comm]; infer_instance))
    have z := ker le_rfl (inj y m) n i
    rw [mem_Icc] at i
    obtain ⟨ι, act⟩ := exists_twist O (rfl : n • l.h + y.g = _)
    have : Mono ((coh 0 O).act (n • l.h) (n • l.h + y.g) y.cen) := (mono_iff_rank _).2 ((rank_le_src _).antisymm (by simpa [Robustness.Ranks.kernelLengthOnImage] using! z))
    exact zero_of_mono (tri_cone _) (mono_of_mono_fac (act y.cen)) (o (nef_sub nef)) fun j neg => (cohomologyLength_twist₂ ..).trans
      (o (by convert add_mem (nef_sub nef i.2) (tiny y m) using 1; module) j neg)
  replace bound n (u : 1 ≤ n) (v : n ≤ N) := bound _ (mem_Icc.2 ⟨u, v⟩)
  have m0 := (len_nonneg _).trans (bound 1 le_rfl (by omega))
  have cut := σ.cuts (1 / 5) O
  have light : size l.h (σ.lo (1 / 5) O) ≤ C * (W * m) := by
    have k := near (weight r * m) fun n k => ⟨by
      rw [mem_Icc] at k
      grw [koszulHomologyLength_le₂, sum_le_card_nsmul _ _ m fun j l => by rw [mem_range] at l; rw [e, ← add_smul]; exact bound _ (by omega) (by omega)]
      simp [weight, mul_assoc], by rw [rank_of_mono]; exact le_add_of_nonneg_right (by positivity)⟩
    grw [(one_mul _).ge.trans (w.cut cut.isExt cut.below.mono cut.above).size, ← (isSize_size l.h).iso (twAdd (add_neg_cancel l.h) O ≪≫ twZero rfl O),
      size_tw nef (K := 1) (Dom.refl nef).neg.congr, size_eq_sum, sum_le_card_nsmul _ _ ((1 + 2 * D * weight r) * m) fun n m => ?_]
    · simp only [hW, card_range, nsmul_eq_mul, Nat.cast_succ]; linarith only
    rw [mem_range] at m
    obtain ⟨h₁, h₂⟩ := k (n + 1) (mem_Icc.2 (by omega))
    rw [show Tests.Mods.row ((tw _ _ l.h).obj O) (n • l.h) = Tests.Mods.row O ((n + 1) • l.h) by rw [succ_nsmul]; exact Tests.Mods.row_tw ..]
    rw [irreg] at h₁; rw [rank_of_mono] at h₂; linarith only [h₁, h₂, bound (n + 1) (by omega) (by omega)]
  obtain ⟨g, lift⟩ := (σ.isTri (1 / 5) O).lift f (T.below.perp cut.above le_rfl _)
  have gap : σ.above (-(7 / 4)) (cone g) := (ext_comp lift).above₁ ((ext_comp fac).above₁ (T.above.of_iso T.tri.coneIso.symm) (above rest))
    (cut.above.of_iso (σ.isTri (1 / 5) O).coneIso.symm)
  have θ0 := mem.1; have := mul_nonneg θ0 (size_nonneg l.h (σ.lo (1 / 5) O))
  have thin : thin l.κ.U l.h (θ • l.h) (σ.lo (1 / 5) O) ≤
      408000 * C ^ 2 * (r + 1) ^ (b + 1) * η + (100 * C ^ 2 * Frame.slope r + 10 * C * (1 + cost r 1)) * (θ * size l.h (σ.lo (1 / 5) O)) := by
    have dom : Dom l.A (θ • l.h) (θ • l.h) := (Dom.refl nef).smul θ0
    obtain le | le := le_total (C * θ) (1 / 10)
    · exact thin_le_of (by positivity) fun t u d => (w.loss_low st o θ0 le dom (ker pos (thick t u d))).trans (by
        linarith only [show 0 ≤ 10 * C * (1 + cost r 1) * (θ * size l.h (σ.lo (1 / 5) O)) by positivity])
    refine (thin_le_size nef (K := 1) (dom.of_le nef mem.2) ..).trans ?_
    linarith only [mul_le_mul_of_nonneg_right le (mul_nonneg (show 0 ≤ 1 + cost r 1 by positivity) (size_nonneg l.h (σ.lo (1 / 5) O))),
      show 0 ≤ 408000 * C ^ 2 * (r + 1) ^ (b + 1) * η + 100 * C ^ 2 * Frame.slope r * (θ * size l.h (σ.lo (1 / 5) O)) by positivity]
  grw [Kind.gauge_below mem nef (w.cut (ext_cone g) T.below.mono gap), ← l₂, mul_assoc _ E]
  gcongr
  grw [Kind.gauge, thin, light]
  linarith only [mul_le_mul_of_nonneg_right e₁ pos, mul_le_mul_of_nonneg_right e₂ (mul_nonneg θ0 m0)]

end FormsAsCovers.Summit.Generic
