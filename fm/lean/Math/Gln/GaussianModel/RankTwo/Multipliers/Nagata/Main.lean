import Gln.GaussianModel.RankTwo.Multipliers.Nagata.SmallVolume
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.CommonSubsystems
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.MultiplicityBound
import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChangeHulls

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub SubsystemClass Varieties Nagata

namespace Nagata
variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {F G U : ℕ → Sys (Fun K.k)} {s t v w σ δ θ ρ Λ : ℝ} {m q : ℕ} {l : Fin q → ℕ}
  (h : O.Small B) (top : Tendsto u 𝒩 atTop) (room : Room O B l ((m : ℝ) • (fam K u).cls G) v w) (g : (fam K u).NormLe G s) (m0 : 0 < m) (s0 : 0 < s) (t0 : 0 < t)
  (δ0 : 0 < δ) (θ0 : 0 < θ) (small : (12 * t + vanishingVolumeConst * s * √m) * w < θ * (δ * v))

theorem eventually_cls_le_smul_rulings₂ (t0 : 0 < t) : ∀ᶠ T : (fam K u).Pad in (fam K u).late .univ, (fam K u).cls T.sys ≤ t • (fam K u).rulings :=
  (eventually_width_le_of_mem .univ t0).mono fun T h => cls_box_le T.box (by simpa using h)

include h top room g m0 s0 t0 δ0 θ0 small

theorem hull_le {Y : ℕ → SubsystemClass (Fun (K.upow (tower q)).k)} (y : (K.upow (tower q)).OverSub Y) (e : ∀ᶠ n in 𝒩, up (K.diag _) (G ^ m * U) n = (Y n).whole)
    (share : Tendsto (fun n => (Y n).share) 𝒩 (𝓝 σ)) (err : ∀ i, O.error (K.centres q i) B (l i • u) Y ≤ 0) (r : (fam K u).Rational U)
    (thin : (fam K u).cls U ≤ (2 * t) • (fam K u).rulings) (p : 0 ≤ Λ) : σ * (fam (K.upow (tower q)) u).hull (fun n => (Y n).sub) Λ ≤ σ * ((1 + δ) ^ 3 * v / 2) + θ * Λ := by
  obtain rfl | σ0 := (ge_of_tendsto' share fun _ => share_nonneg _).eq_or_lt
  · simp; positivity
  have v0 := room.pos
  have w0 := ((Nef.cls G).smul m.cast_nonneg).total_nonneg.trans_lt room.deg
  obtain ⟨c, eq⟩ := exists_changes (K.diag (tower q)) u
  have ry := rational_sub y (rational_up _ ((g.1.pow m).mul r)) e share σ0
  grw [ry.hull_le_of_vol (v := (1 + δ) ^ 3 * v / 2) (by positivity) (div_pos θ0 σ0) p (fun _ => Jets.tendsto_hullIn_map c ry.over) (c.eventually_isPad₂ _)]
  · apply le_of_eq; field_simp
  filter_upwards [eventually_cls_le_smul_rulings₂ t0] with T late Z τ sub lim big
  rw [eq] at sub lim
  have o := over_up (K.diag (tower q)) T.over
  obtain ⟨W, w⟩ : ∃ W : ℕ → SubsystemClass _, ∀ᶠ n in 𝒩, (W n).Over (K.upow _).S.V.const (K.upow _).S.V.field ∧ W n ≤ Y n * full (up (K.diag _) T.sys n) ∧ (W n).sub = Z n := by
    refine Eventually.choice (r := fun n (W : SubsystemClass _) => W.Over _ _ ∧ W ≤ Y n * full (up (K.diag _) T.sys n) ∧ W.sub = Z n) ?_
    filter_upwards [sub, y, o] with n s y o
    exact exists_below (y.mul (over_full.2 o)) (by rwa [SubsystemClass.sub_mul, sub_full, mul_comm])
  have ez := w.mono fun _ h => h.2.2
  have big := (div_le_iff₀ σ0).1 big
  refine (vol_le (U := U * T.sys) h top room (w.mono fun _ h => h.1) ?_ ((lim.mul share).congr' ?_) (θ0.trans_le big) s0 δ0 (fun i => ?_) g (r.mul T.rational) m0 ?_).imp
    (·.of_eventuallyEq ez) (cls_congr (𝓕 := fam _ u) ez ▸ ·)
  · filter_upwards [w, e] with n w e
    rw [whole_eq_of_le w.2.1, whole_mul, whole_full, ← e, ← mul_assoc, map_mul]; rfl
  · filter_upwards [w, ry.over, o] with n w y o
    have := y.pos
    have := o.pos
    simp only [SubsystemClass.share, whole_eq_of_le w.2.1, w.2.2, whole_mul, whole_full, Sys.rank_mul]; field_simp
  · grw [O.error_mono _ B _ (w.mono fun _ h => h.1) ((y.and o).mono fun _ h => h.1.mul (over_full.2 h.2)) (w.mono fun _ h => h.2.1), O.error_mul_full _ B _ y o, err]
  · grw [← big, cls_mul r T.rational, (fam K u).nef_rulings.dot_mono (add_le_add thin late)]
    simp only [map_add, map_smul, dot_rulings_self, smul_eq_mul]; linarith

theorem eventually_generates₂ (f : (fam K u).Box F fun _ => t) (thick : ∀ i, 0 < l i ∧ l i * O.degree B < m * s) (ρ0 : 0 < ρ)
    (c : Counts u (m * s) ρ (up (K.diag (tower q)) (F * G ^ m)) (up (K.diag _) (G ^ m)))
    (few : σ * ((1 + δ) ^ 3 * v / 2) + θ * (fam K u).vol ((m : ℝ) • (fam K u).cls G) + (5 * q + 1) * ρ < v / 2) :
    ∀ᶠ T : (fam K u).Pad in (fam K u).late .univ, O.Generates (K.diag _) (K.centres q) B u l σ (T.sys * (F * G ^ m)) := by
  let L := K.upow (tower q)
  let d := K.diag (tower q)
  have tame := f.even.normLe.mul (g.pow m)
  filter_upwards [eventually_cls_le_smul_rulings₂ t0, eventually_isPad_up d, eventually_all.2 fun i => colength_le_weight_mul_sq h (K.centres q i) top (thick i).1 ⟨_, tame⟩ (g.1.pow m) c (thick i).2 ρ0]
    with T thin pad late N A b eq off apart
  choose p p0 null length using fun i => late i N A (b i) eq (off i)
  have o : (fam L u).Over fun n => sys (N n) (A n) := funext eq ▸ over_up d (T.over.mul tame.1.over)
  let J i n := (b i n).relations (N n) (A n) (p i n)
  have on (i n S) (x : On S (N n)) (y : On S (A n)) : On (S ∪ (b i n).sites) (J i n) :=
    on_minimiser (p0 i n) (Class.inf _ (On.inl x) (On.inr (by simpa using (b i n).on_source))) (Class.sup _ (On.inl y) (On.inr (by simpa using (b i n).on_kernel)))
  have j (i) : L.OverSub _ := o.mono fun n o => (b i n).over_relations o (off i n) (p0 i n)
  refine ⟨J, on, fun i => ⟨j i, null i⟩, ?_⟩
  let P n i := Fun.map d.emb (b i n).trivial
  let D n i := Fun.map d.emb (b i n).kernel
  let Z n i := (b i n).vanishing (N n) (J i n)
  let Y n := common (N n) (A n) (P n) (D n) (Z n)
  have a : ∀ᶠ n in 𝒩, Apart (L := L) (fun i => (b i n).sites) (N n) (A n) (P n) (D n) (Z n) := o.mono fun n o => by
    refine ⟨apart n, (off · n), fun i => by simpa [P, D] using And.intro (b i n).on_trivial (b i n).on_kernel, fun {i k} ne => ?_, o,
      fun i => by simpa only [SitedFieldEmbedding.sysMap_sys] using! (fixed_map d (b i n).null.1).isOver, fun i => by simpa [P, D] using (b i n).exc_trivial_kernel, fun i => (b i n).over_sections o (off i n) (p0 i n)⟩
    exact Class.inf _ (Class.inf _ (off k n).1 (by simpa using On.compl (b i n).on_trivial (apart n ne))) (Class.sup _ (Class.inf _ (off k n).1 (On.compl (b i n).on_hamming (apart n ne)))
      (Set.union_eq_left.2 (apart n ne).subset_compl_left ▸ on i n _ (off k n).1 (off k n).2))
  have y : L.OverSub Y := a.mono fun _ a => a.isOver_common
  have Q : Null u fun n => ∏ i, sys (b i n).trivial (b i n).kernel :=
    .of_terms (.of_forall fun n => ⟨.prod fun i _ => (b i n).null.1, (Surf.cls_prod fun i _ => (b i n).null.1).trans (Finset.sum_eq_zero fun i _ => (b i n).null.2)⟩)
  have whole : ∀ᶠ n in 𝒩, up d T.sys n * (up d (F * G ^ m) * up d fun n => ∏ i, sys (b i n).trivial (b i n).kernel) n = (Y n).whole :=
    a.mono fun n a => (a.whole.trans (by simp [eq, up_apply, P, D, d, mul_assoc])).symm
  generalize (fun n => ∏ i, sys (b i n).trivial (b i n).kernel) = R at Q whole
  have share := (fam L u).tendsto_lim (y.mono fun n y => ⟨share_nonneg (Y n), y.share_le_one⟩)
  set Λ := (fam K u).vol ((m : ℝ) • (fam K u).cls G) with vol
  have l0 : 0 ≤ Λ := have n := (Nef.cls (𝓕 := fam K u) G).smul m.cast_nonneg; (volume_nonneg n).trans_eq (volume_eq_vol n)
  have hi := hull_le (U := T.sys * F * R) h top room g m0 s0 t0 δ0 θ0 small y (whole.mono fun n e => by simp only [← e, map_mul, Pi.mul_apply]; ac_rfl) share
    (fun i => (le_of_tendsto_of_tendsto (O.tendsto_error _ B _ y) (O.tendsto_error _ B _ (a.mono fun _ a => a.part i)) (a.mono fun _ a => a.share_le _ i)).trans
      ((Origin.Copy.error_sections (b i) h (tendsto_thick top (thick i).1) o (off i) (p0 i)).trans (O.error_le _ B _ (j i) (null i)))) ((T.rational.mul f.even.rational).mul Q.1)
    (by grw [cls_mul (T.rational.mul f.even.rational) Q.1, cls_mul T.rational f.even.rational, Q.cls, thin, cls_box_le f fun _ => le_rfl]; apply le_of_eq; module) l0
  have ox := over_up d tame.1.over
  have lo := ((covers_mul ox (Q.up d).1.over).hull_le (ox.mul (Q.up d).1.over) ox l0).trans <|
    pad.hull_le_sub (K := fun n => (Y n).sub) (c := ∑ i, (O.weight B * l i ^ 2 + 5 * ρ)) (ox.mul (Q.up d).1.over) l0 (by
      filter_upwards [whole, a, y, eventually_all.2 length] with n e a y length
      refine e ▸ ⟨⟨_, _, _, y.part, y.le, rfl, rfl⟩, (div_le_iff₀ y.whole.pos).1 (a.colength_le.trans ?_)⟩
      exact (Finset.sum_le_sum fun i _ => length i).trans (Finset.sum_mul ..).ge) (share.congr' (whole.mono fun n e => by simp only [e]; rfl))
  have one : (fam L u).cls (fun _ => (1 : Sys _) ^ 0) = 0 := cls_one
  have many := (abs_le.1 (c (k := fun _ => 0) (c := 0) .one (by simp) (by rw [one, map_zero]; positivity) l0)).1
  rw [one, add_zero, vol_eq_dot, dot_up d (g.1.pow m) (g.1.pow m), ← vol_eq_dot, cls_pow g.1, min_self, show (fun _ : ℕ => (1 : Sys (Fun L.k)) ^ 0) = 1 from rfl, mul_one] at many
  have v0 := room.pos
  filter_upwards [a, share.eventually_const_lt (u := σ) (lt_of_mul_lt_mul_right (a := (1 + δ) ^ 3 * v / 2) (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at lo
    linarith [room.square, vol.trans (vol_eq_dot _)]) (by positivity))] with n a big
  rw [SubsystemClass.share, lt_div_iff₀ a.isOver_common.whole.pos, a.whole, Sys.rank_mul, show Sys.rank (∏ i, _) = ∏ i, Sys.rank _ from map_prod (MonoidHom.mk ⟨Sys.rank, Sys.rank_one⟩ Sys.rank_mul) ..] at big
  simp only [Y, common, sub_subsystemClassMk, Sys.rank_sys, a.trivial] at big
  exact le_trans (by simp [P]) (big.le.trans (excess_mono₃ le_rfl le_sup_left))

end Nagata

theorem Nagata.exists_exponent : ∃ C : ℕ, ∀ {q ε : ℝ}, 1 ≤ q → 0 < ε → ε ≤ 1 / 2 →
    ∃ e, 0 < e ∧ e ≤ 1 ∧ 432 * q * rateConst * e ≤ ε ^ 2 ∧ 3 ≤ e ^ 2 * (q / ε) ^ C ∧ 480 * (12 + vanishingVolumeConst) < ε ^ 4 * (q / ε) ^ C := by
  have r := rateConst_pos
  obtain ⟨C, h⟩ := pow_unbounded_of_one_lt (max (3 * (432 * (rateConst + 1)) ^ 2) (480 * (12 + vanishingVolumeConst))) one_lt_two
  refine ⟨C + 4, fun {q ε} q1 e0 e1 => ?_⟩
  obtain ⟨a, b⟩ := max_lt_iff.1 (h.trans_le (pow_le_pow_left₀ two_pos.le (show 2 ≤ q / ε by rw [le_div_iff₀ e0]; linarith) C))
  refine ⟨ε ^ 2 / (432 * q * (rateConst + 1)), by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity), by field_simp; linarith, ?_, b.trans_le ?_⟩
  · grw [pow_add, ← a]; field_simp; nlinarith
  · rw [pow_add, div_pow q ε 4]; field_simp; exact one_le_pow₀ q1

theorem Origin.exists_generates : ∃ C : ℕ, ∀ {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {F G : ℕ → Sys (Fun K.k)} {s t ε τ : ℝ} {q m : ℕ} {l : Fin q → ℕ},
    letI 𝓕 := K.S.V.family.scale u
    O.Small B → Tendsto u (hyperfilter ℕ) atTop → 𝓕.NormLe G s → 𝓕.Box F (fun _ => t) → 0 < s → 0 < ε → ε ≤ 1 / 2 → ε ≤ τ → 0 < q →
    (q / ε) ^ C * s ≤ t → (q / ε) ^ C * t ≤ m * s → (∀ i, 0 < l i ∧ 8 * O.degree B * l i ≤ τ * (m * s)) →
    2 * O.weight B * ∑ i, (l i : ℝ) ^ 2 + τ * (m * s) ^ 2 ≤ m ^ 2 * 𝓕.dot (𝓕.cls G) (𝓕.cls G) →
    ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, O.Generates (K.diag _) (K.centres q) B u l (1 - ε) (T.sys * F * G ^ m) := by
  refine exists_exponent.imp fun C big K O B u F G s t ε τ q m l h top g f s0 ε0 ε1 τ0 q0 lo hi thick margin => ?_
  have q1 : (1 : ℝ) ≤ q := mod_cast q0
  obtain ⟨e, e0, e1, rate, large, crowd⟩ := big q1 ε0 ε1
  have R0 : 0 < (q / ε) ^ C := by positivity
  generalize (q / ε) ^ C = R at *
  have t0 := (mul_pos R0 s0).trans_le lo
  have w0 := (mul_pos R0 t0).trans_le hi
  have m0 : 0 < m := Nat.cast_pos.1 (pos_of_mul_pos_left w0 s0.le)
  let ξ := (m : ℝ) • (fam K u).cls G
  let v := (fam K u).dot ξ ξ - 2 * O.weight B * ∑ i, (l i : ℝ) ^ 2
  have left : τ * (m * s) ^ 2 ≤ v := by simp only [v, ξ, map_smul, LinearMap.smul_apply, smul_eq_mul]; linarith
  have left' : ε * (m * s) ^ 2 ≤ v := by grw [τ0, left]
  have v0 : 0 < v := left'.trans_lt' (by positivity)
  have deg : (fam K u).dot (fam K u).rulings ξ < 2 * (m * s) := by
    rw [map_smul, dot_rulings_cls g.1, mul_left_comm]; exact mul_lt_mul_of_pos_left (deg_lt g s0) (by positivity)
  have sq : (fam K u).dot ξ ξ ≤ 2 * (m * s) ^ 2 := by
    linarith [two_mul_dot_self_le ξ, pow_le_pow_left₀ ((Nef.cls G).smul m.cast_nonneg).total_nonneg deg.le 2]
  have τ2 : τ ≤ 2 := le_of_mul_le_mul_right (left.trans ((sub_le_self _ (by have := h.weight_pos; positivity)).trans sq)) (by positivity)
  have r := rateConst_pos
  simp only [mul_assoc _ F]
  refine eventually_generates₂ (δ := ε / 30) (θ := ε ^ 2 / 8) h top ⟨v0, deg, rfl, fun i => ?_⟩ g m0 s0 t0 (by positivity) (by positivity) ?_ f
    (fun i => ⟨(thick i).1, by linarith [(thick i).2, mul_le_mul_of_nonneg_right τ2 w0.le]⟩) (ρ := rateConst * e * (m * (2 * s + s)) ^ 2) (by positivity) ?_ ?_
  · rw [le_div_iff₀ (by positivity)]; linear_combination left + m * s * (thick i).2
  · have root : R ≤ √m := Real.le_sqrt_of_sq_le (le_of_mul_le_mul_right (by linear_combination R * lo + hi) s0)
    have c0 : 0 ≤ vanishingVolumeConst := by have := quotientConst_pos; unfold vanishingVolumeConst; positivity
    refine lt_of_mul_lt_mul_left ?_ R0.le
    linear_combination 24 * (m * s) * hi + 2 * (m * s) * vanishingVolumeConst * s * (√m * root + Real.mul_self_sqrt m.cast_nonneg) + (m * s) ^ 2 / 240 * crowd + R * ε ^ 3 / 240 * left'
  · rw [map_mul, map_pow]
    exact counts top (normLe_up _ g) (box_up _ f) s0 e0 e1 m0 (by linear_combination s * large + e ^ 2 * lo) (by linear_combination 3 * t * large + 3 * e ^ 2 * hi + 8 * t0.le)
  · have cube : (1 - ε) * (1 + ε / 30) ^ 3 < 1 - ε / 2 := by linarith [pow_pos ε0 2, pow_pos ε0 3, pow_pos ε0 4]
    rw [vol_eq_dot]
    linear_combination v / 2 * cube + ε ^ 2 / 16 * sq + (m * s) ^ 2 / 8 * rate + 9 * rateConst * e * (m * s) ^ 2 * q1 + ε / 4 * left'

end RankTwoForms
