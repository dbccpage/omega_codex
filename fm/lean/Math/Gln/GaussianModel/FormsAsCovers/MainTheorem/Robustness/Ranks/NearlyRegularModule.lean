import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.Kernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.AmbientComplex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {r : ℕ}

structure IsBare (l : Stage r) (𝔸 : Axes l.𝒜 r) (K N : ℕ) (M : l.Mod) (Q : l.Cx) : Prop where
  kill (y : Axes.Form l.𝒜) : Dom l.A ((N : ℝ)⁻¹ • l.h) y.g → (∀ n ∈ Icc 1 N, M.act (n • l.h) (n • l.h + y.g) y.x = 0) → sec y.cen y.g Q = 0
  size_ray {m : ℝ} : (∀ n ∈ Icc 1 N, len (M.obj (n • l.h)) ≤ m) → size l.h Q ≤ N * m
  loss_ray {δ η m : ℝ} {g} (s) (f : l.G → ℝ) : 0 ≤ δ → δ ≤ 1 → 0 ≤ η → Dom l.A (δ • l.h) g → (∀ n ∈ Icc 1 N, len (M.obj (n • l.h)) ≤ m) →
    (∀ n k : ℕ, n + 3 ≤ N → letI c := (n + 2) • l.h + k • g; (k * δ ≤ 1 → 0 ≤ f c ∧ len (M.obj c) + f c ≤ m) ∧
      ((k + 1 : ℕ) * δ ≤ 1 → len (M.obj (c + g)) + f (c + g) ≤ rank (M.act c (c + g) s) + η + f c)) → loss l.h g s Q ≤ N * (η + δ * m)
  three : 3 ≤ N
  near : ∃ (Z : l.Mod) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q), ∀ c ∈ l.A.nef, K • l.h - c ∈ l.A.nef → IsIso (u.app c) ∧ ∀ η : ℝ,
    (∀ n < N, koszulHomologyLength₃ 𝔸 M ((n + 1) • l.h) ≤ η ∧ koszulHomologyLength₃ 𝔸 M (c + n • l.h) ≤ η) → isoError (v.app c) + irreg Q c ≤ N * η

theorem IsBare.size {l : Stage r} {𝔸 K N M Q} (q : IsBare l 𝔸 K N M Q) {m : ℝ} (bound : ∀ c ∈ l.window N, len (M.obj c) ≤ m) : size l.h Q ≤ N * m :=
  q.size_ray fun _ k => bound _ (nsmul_between l.ample.nef k)

theorem IsBare.loss {l : Stage r} {𝔸 K N M Q} (q : IsBare l 𝔸 K N M Q) {δ η m : ℝ} {g} (s) (p₀ : 0 ≤ δ) (p₁ : δ ≤ 1) (d : Dom l.A (δ • l.h) g)
    (bound : ∀ c ∈ l.window N, len (M.obj c) ≤ m) (thick : ∀ c ∈ l.window N, c + g ∈ l.window N → len (M.obj (c + g)) ≤ rank (M.act c (c + g) s) + η) :
    loss l.h g s Q ≤ N * (η + δ * m) := by
  have nef := l.ample.nef; have := q.three
  have mem {n k : ℕ} (a : n + 3 ≤ N) (b : k * δ ≤ 1) : (n + 2) • l.h + k • g ∈ l.window N := mem_between (dom_nsmul nef d b)
  refine q.loss_ray s 0 p₀ p₁ ?_ d (fun _ k => bound _ (nsmul_between nef k)) fun n k a => ⟨fun b => by simpa using bound _ (mem a b),
    fun b => by simpa using thick _ (mem (k := k) a (by push_cast at b; linarith)) (by rw [add_assoc, ← succ_nsmul]; exact mem a b)⟩
  linarith only [thick _ (nsmul_between (n := 2) nef (mem_Icc.2 (by omega))) (mem_between (one_smul ℝ l.h ▸ d.of_le nef p₁)), rank_le_tgt (M.act (2 • l.h) (2 • l.h + g) s)]

def Stage.Covers (l : Stage r) (N : ℕ) (M : l.Mod) (θ η : ℝ) : Prop := ∀ s ∈ l.κ.U, s ∈ l.𝒜 (θ • l.h) →
  ∀ c ∈ l.window N, c + θ • l.h ∈ l.window N → len (M.obj (c + θ • l.h)) ≤ rank (M.act c (c + θ • l.h) s) + η

namespace IsBare
variable {l : Stage r} {𝔸 : Axes l.𝒜 r} {K N : ℕ} {M : l.Mod} {Q : l.Cx} {θ η m : ℝ} (q : IsBare l 𝔸 K N M Q) (bound : ∀ c ∈ l.window N, len (M.obj c) ≤ m)
include q bound

theorem thin_le (mem : θ ∈ Set.Icc 0 1) (η0 : 0 ≤ η) (k : l.Covers N M θ η) : thin l.κ.U l.h (θ • l.h) Q ≤ N * (η + θ * m) :=
  thin_le_of (by linarith [mul_nonneg mem.1 ((size_nonneg ..).trans (q.size bound)), mul_nonneg N.cast_nonneg η0]) fun s u v =>
    q.loss s mem.1 mem.2 (.refl (l.A.nef.smul_mem mem.1 l.ample.nef)) bound (k s u v)

theorem has (none : l.κ.unit = ∅) (small : l.κ.Small l.A ((N : ℝ)⁻¹ • l.h)) (kill : ∀ y ∈ l.κ.kill, ∀ n ∈ Icc 1 N, M.act (n • l.h) (n • l.h + y.g) y.x = 0)
    (thick : ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, l.Covers N M θ ε) : l.κ.Has l.h Q := by
  refine ⟨tendsto_order.2 ⟨fun _ p => .of_forall fun _ => p.trans_le (thin_nonneg ..), fun ε p => ?_⟩, fun y k => q.kill y (small.1 y k) (kill y k), by simp [none]⟩
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt p N
  filter_upwards [thick η η0, Icc_mem_nhdsGT one_pos,
    nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun θ : ℝ => N * (η + θ * m)) (by fun_prop) 0 _ (by simp)).eventually_lt_const lt)] with θ k mem lt
  exact (q.thin_le bound mem η0.le k).trans_lt lt

end IsBare

theorem exists_rough (r K P : ℕ) [NeZero r] : ∃ b > P, ∃ q, ∃ D ≥ 1, ∀ (i : Frame.Case r) (𝔸) [Same i.𝔸 𝔸], IsAmple i.A 𝔸.h → ∀ M,
    ∃ (X O : i.𝔸.Mod i.c.R) (Z Z' : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 X) (j : O ⟶ X) (u' : Z' ⟶ M) (v' : Z' ⟶ coh 0 O),
      Clean i.A (((r + 2) * (b + 3)) • 𝔸.h) 0 X.obj ∧ Clean i.A (P • 𝔸.h) 0 O.obj ∧ (∀ c, (b + 3) • 𝔸.h - c ∈ i.A.nef → IsIso (u.app c)) ∧
      (∀ c, P • 𝔸.h - c ∈ i.A.nef → IsIso (u'.app c) ∧ Mono ((cohMap j).app c)) ∧ (cohMap j).app (b • 𝔸.h) ≫ cokernel.π (v.app _) = 0 ∧
      ∀ η, (∀ n ∈ Icc 1 q, koszulHomologyLength₃ 𝔸 M (n • 𝔸.h) ≤ η) →
        (∀ n ∈ Icc 1 P, irreg O (n • 𝔸.h) ≤ D * η ∧ len ((coh 0 O).obj (n • 𝔸.h)) ≤ len (M.obj (n • 𝔸.h)) + D * η) ∧
        ∀ c ∈ i.A.nef, K • 𝔸.h - c ∈ i.A.nef → (∀ n ≤ q, koszulHomologyLength₃ 𝔸 M (c + n • 𝔸.h) ≤ η) → isoError (v'.app c) + irreg O c ≤ D * η := by
  obtain ⟨p, C₂, one₂, convex⟩ := exists_convex r K
  obtain ⟨P', hP⟩ : ∃ P', P' = P + K + p + r + 2 := ⟨_, rfl⟩
  obtain ⟨b, hb, q₁, C₁, one₁, near⟩ := exists_near r (p := P') (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = (r + 2) * (b + 3) + b + q₁ + r + 3 := ⟨_, rfl⟩
  obtain ⟨q, ambient⟩ := exists_ambient r L
  obtain ⟨E, hE⟩ : ∃ E : ℝ, (r + 2) ^ q = E := ⟨_, rfl⟩
  have one : 1 ≤ E := hE ▸ one_le_pow₀ (by norm_cast; omega)
  have big : C₁ * E ≤ 3 * (C₂ * (C₁ * E)) := by grw [← one₂.le]; linarith only [show 0 ≤ C₁ * E by positivity]
  refine ⟨b, by omega, L + q, 3 * (C₂ * (C₁ * E)), (one_le_mul_of_one_le_of_one_le one₁ one).trans big, fun i 𝔸 _ ample M => ?_⟩
  have nef := ample.nef
  obtain ⟨X, Z, u, v, x, iso, late⟩ := ambient i ample M
  obtain ⟨O, j, o, rest, inside, last, near⟩ := near i 𝔸 ample v (x.mono (nef_sub nef))
  obtain ⟨Z', ι, ψ, -, part⟩ := exists_part (tri_cone j) v
  replace part c m := part c (rest m _ (by simp)) (inside c m)
  have iso' c m : IsIso ((ι ≫ u).app c) := IsIso.comp_isIso' (part c m).1 (iso c (nef_trans (nef_sub nef) m))
  refine ⟨X, O, Z, Z', u, v, j, ι ≫ u, ψ, x.mono (nef_sub nef), o.mono (nef_sub nef), fun c m => iso c (nef_trans (nef_sub nef) m),
    fun c m => ⟨iso' c (nef_trans (nef_sub nef) m), mono_of_zero (tri_cone j) (rest (nef_trans (nef_sub nef) m) _ (by simp))⟩, last, fun η reg => ?_⟩
  have pos := koszulHomologyLength_nonneg₂.trans (reg 1 (mem_Icc.2 (by omega)))
  have ker {c} (m : c ∈ i.A.nef) (l : L • 𝔸.h - c ∈ i.A.nef) (reg : ∀ k < q, koszulHomologyLength₃ 𝔸 M (c + k • 𝔸.h) ≤ η) : len (M.obj c) ≤ rank (v.app c) + E * η := by
    have := iso c l; have := late (c + q • 𝔸.h) (by simpa)
    have k := rank_down (kernel.ι v ≫ u) reg (n := q) (by
      rw [GrMod.comp_app, zero_of_comp_mono (v.app (c + q • 𝔸.h)) (GrMod.congr_app (kernel.condition v) _)]; simpa) le_rfl
    rw [GrMod.comp_app, rank_comp_mono, hE] at k
    have e : len (Z.obj c) = rank ((kernel.ι v).app c) + rank (v.app c) := len_of_exact ((GrMod.exact_iff _).1 (ShortComplex.exact_kernel v) c)
    linarith only [k, e, len_congr (asIso (u.app c))]
  have same {Z c} (f : Z ⟶ M) (l : ∀ k < r + 2, IsIso (f.app (c + k • 𝔸.h))) : koszulHomologyLength₃ 𝔸 Z c ≤ koszulHomologyLength₃ 𝔸 M c := by
    simpa using (defect_le_add_of_isoError_le (η := 0) f fun k m => have := l k m; (isoError_of_isIso _).le).1
  replace near := near (E * η) fun n m => by
    rw [mem_Icc] at m
    have := iso (n • 𝔸.h) (nef_sub nef)
    exact ⟨(same u fun k _ => iso _ (by rw [← add_smul]; exact nef_sub nef)).trans ((reg n (mem_Icc.2 (by omega))).trans (le_mul_of_one_le_left pos one)),
      (len_le_of_mono (u.app _)).trans (ker (nsmul_mem nef n) (nef_sub nef) fun k _ => add_smul n k 𝔸.h ▸ reg _ (mem_Icc.2 (by omega)))⟩
  refine ⟨fun n m => ?_, fun c m l ray => ?_⟩
  · obtain ⟨h₁, h₂⟩ := near n (Icc_subset_Icc_right (by omega) m)
    have := iso (n • 𝔸.h) (nef_sub nef (by rw [mem_Icc] at m; omega))
    exact ⟨by grw [h₁, ← big, mul_assoc], by grw [h₂, ← big, rank_le_src, len_le_of_mono (u.app (n • 𝔸.h)), mul_assoc]⟩
  have le {k p} (z : K + k ≤ p) : p • 𝔸.h - (c + k • 𝔸.h) ∈ i.A.nef := by convert add_mem l (nef_sub nef z) using 1; module
  have up : E * η ≤ C₁ * (E * η) := le_mul_of_one_le_left (by positivity) one₁
  replace ker n (z : n ≤ p) : len (Z'.obj (c + n • 𝔸.h)) ≤ rank (ψ.app (c + n • 𝔸.h)) + C₁ * (E * η) := by
    have := iso' _ (le (k := n) (by omega))
    grw [(part _ (le (by omega))).2, len_le_of_mono ((ι ≫ u).app (c + n • 𝔸.h)),
      ker (add_mem m (nsmul_mem nef n)) (le (by omega)) fun k _ => by rw [add_assoc, ← add_smul]; exact ray _ (by omega), ← up]
  have k := convex i 𝔸 ample (η := C₁ * (E * η)) ψ (o.mono (nef_sub nef)) m l
    (fun n m => by rw [(part _ (nef_sub nef (by rw [mem_Icc] at m; omega))).2]; exact near n (Icc_subset_Icc_right (by omega) m)) fun n z =>
    ⟨(same (ι ≫ u) fun k _ => iso' _ (by rw [add_assoc, ← add_smul]; exact le (by omega))).trans ((ray n (by omega)).trans ((le_mul_of_one_le_left pos one).trans up)), ker n z⟩
  replace ker := ker 0 p.zero_le
  rw [zero_smul, add_zero] at ker
  rw [isoError_eq]; linarith only [k.1, k.2, ker, le_mul_of_one_le_left (show 0 ≤ C₁ * (E * η) by positivity) one₂]

set_option maxHeartbeats 800000 in
theorem exists_bare (r K : ℕ) [NeZero r] : ∀ᶠ N : ℕ in atTop, ∀ (l : Stage r) (𝔸) [Same l.𝔸 𝔸], 𝔸.h = l.h → ∀ M, ∃ Q, IsBare l 𝔸 K N M Q := by
  obtain ⟨C₀, _, -, -, sharp⟩ := Frame.exists_sharp r
  obtain ⟨a, ha⟩ : ∃ a, a = K + r + 2 := ⟨_, rfl⟩
  obtain ⟨b₀, o, P, -, -, window⟩ := exists_window r (a := a) (by omega)
  obtain ⟨C, window, one⟩ := ((window C₀).and (eventually_ge_atTop 1)).exists
  obtain ⟨b, hb, q, D, D1, rough⟩ := exists_rough r K (P + 1)
  have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r K; have := Frame.slope_pos r; have := weight_pos r; have := Real.pi_gt_three
  obtain ⟨W, hW⟩ : ∃ W, W = cost r 1 * ((r + 1) * (1 + 2 * D * weight r)) := ⟨_, rfl⟩
  have W0 : 0 < W := hW ▸ by positivity
  obtain ⟨E, e₁, e₂⟩ := exists_ge_ge (C ^ 2 * W) (100 * C ^ 4 * Frame.slope r * W + C ^ 2 * W + 816000 * C ^ 3 * (r + 1) ^ 2)
  have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [eventually_ge_atTop (b + q + r + 3), large (2 * C), large (C ^ 2 * W), large (E * (1 + 10 * C * (1 + cost r 1))),
    large ((1 + 435 * cost r K * C ^ 2) * D)] with N l₀ l₁ l₂ l₃ l₄ l 𝔸 _ e M
  obtain ⟨σ₀, sharp⟩ := sharp l.toCase _ l.ample
  have w := window l.toCase l.moves sharp; have st := steady l.moves sharp (o • l.h)
  generalize σ₀.comap (tw l.𝔸 l.c.R (o • l.h)) = σ at w st
  have nef := l.ample.nef; have order := w.order
  replace rough := rough l.toCase 𝔸
  rw [e] at rough
  obtain ⟨X, O, Z, Z', u, v, j, u', v', x, o, iso, early, last, near⟩ := rough l.ample M
  have above := w.above_of fun n m => o (nef_sub nef ((mem_Icc.1 m).2.trans P.le_succ))
  have row := w.isRow (nef_sub nef order.2.1); have cut := σ.isCut (1 / 5) O; have band := above.between_lo (1 / 5)
  obtain ⟨T, s⟩ := row.exists_span w.complete band.mono (𝟙 _)
  have rest : σ.above (-(7 / 4)) (cone (T.i ≫ σ.loι (1 / 5) O)) := (ext_comp rfl).above₂ (T.above.of_iso T.tri.coneIso.symm) (cut.3.mono.of_iso cut.1.coneIso.symm)
  have first := w.cut T.tri.isExt T.below.mono T.above
  have light {m} (bound : ∀ n ∈ Icc 1 N, len (M.obj (n • l.h)) ≤ m) : 0 ≤ m ∧ size l.h (σ.lo (1 / 5) O) ≤ C * (W * m) := by
    replace bound n (u : 1 ≤ n) (v : n ≤ N) := bound _ (mem_Icc.2 ⟨u, v⟩)
    have k := (near (weight r * m) fun n k => by
      rw [mem_Icc] at k
      grw [koszulHomologyLength_le₂, sum_le_card_nsmul _ _ m fun j l => by rw [mem_range] at l; rw [e, ← add_smul]; exact bound _ (by omega) (by omega)]
      simp [weight, mul_assoc]).1
    refine ⟨(len_nonneg _).trans (bound 1 le_rfl (by omega)), ?_⟩
    grw [(one_mul _).ge.trans (w.cut cut.cuts.1 cut.2.mono cut.3).size, ← (isSize_size l.h).iso (Shear.twAdd (add_neg_cancel l.h) O ≪≫ Shear.twZero rfl O),
      size_tw nef (K := 1) (Dom.refl nef).neg.congr, size_eq_sum, sum_le_card_nsmul _ _ ((1 + 2 * D * weight r) * m) fun n m => ?_]
    · simp only [hW, card_range, nsmul_eq_mul, Nat.cast_succ]; linarith only
    rw [mem_range] at m
    obtain ⟨h₁, h₂⟩ := k (n + 1) (mem_Icc.2 (by omega))
    rw [show Tests.Mods.row ((tw _ _ l.h).obj O) (n • l.h) = Tests.Mods.row O ((n + 1) • l.h) by rw [succ_nsmul]; exact Tests.Mods.row_tw ..]
    rw [irreg] at h₁; linarith only [h₁, h₂, bound (n + 1) (by omega) (by omega)]
  refine ⟨T.A, fun y d z => ?_, fun k => ?_, fun {δ η m g} t f p₀ p₁ η0 d bound thick => ?_, by omega, ?_⟩
  · replace d := d.of_le nef (inv_anti₀ (by positivity) l₁)
    have turn := (w.turns (by positivity) d).mono (ε' := 1 / 2) (by field_simp; rfl)
    replace d : Dom l.A l.h y.g := one_smul ℝ l.h ▸ d.of_le nef (inv_le_one_of_one_le₀ (by linarith only [one]))
    have := iso _ (mem_between (n := b) d).2; have := (early _ (mem_between (n := a) d).2).2
    have zero {Y W : l.Cx} (f : Y ⟶ W) c : (cohMap (f ≫ sec y.cen y.g W)).app c = 0 ↔ (cohMap f).app c ≫ (coh 0 W).act c (c + y.g) y.x = 0 := by
      obtain ⟨ι, act⟩ := exists_twist W (rfl : c + y.g = _)
      rw [← Preadditive.IsIso.comp_right_eq_zero _ ι.hom, cohMap_comp, GrMod.comp_app, Category.assoc, act]
    obtain ⟨k, fac⟩ := cokernel.desc' (v.app (b • l.h)) ((coh 0 X).act _ (b • l.h + y.g) y.x) <| by
      rw [← v.comm, zero_of_comp_mono (u.app (b • l.h + y.g)) ((u.comm ..).trans ((_ ≫= z b (mem_Icc.2 (by omega))).trans comp_zero)), zero_comp]
    have k := Clean.rank_le (Y := (tw _ _ y.g).obj X) (b := b • l.h) (fun c m j p => (cohomologyLength_twist₂ ..).trans (x (by
      convert add_mem (add_mem m d.2) (nsmul_mem nef (3 * r + 5)) using 1; module) j p)) (nsmul_mem nef a) (nef_sub nef) (j ≫ sec y.cen y.g X)
    rw [(zero j (b • l.h)).2 (by rw [← fac, reassoc_of% last, zero_comp]), RamanujanBound.rank_zero, mul_zero, (rank_nonneg _).ge_iff_eq', RamanujanBound.rank_eq_zero_iff, zero, ← (cohMap j).comm] at k
    have z := s (turn.above above).mono ((T.i ≫ σ.loι (1 / 5) O) ≫ sec y.cen y.g O) ((_ ≫= (zero ..).2 ((_ ≫= zero_of_comp_mono _ k).trans comp_zero)).trans comp_zero)
    exact ((tri_cone (T.i ≫ σ.loι (1 / 5) O)).map (tw _ _ y.g)).cancel_left (T.below.perp ((turn.above rest).shift (-1) (θ := 1 / 5))) (by rw [← Shear.natural_sec, z, zero_comp])
  · have := (light k).1
    grw [(one_mul _).ge.trans first.size, (light k).2, ← l₂]; linarith only
  · obtain ⟨m0, k⟩ := light bound
    grw [← l₃]
    refine w.loss_of_narrow (le_trans (by positivity) e₁) η0 m0 (by grw [(one_mul _).ge.trans first.size, k, ← e₁]; linarith only) (fun δ p₀ wide le d => ?_) p₀ p₁ d
    have p₁ : δ ≤ 1 := by nlinarith only [one, le, p₀]
    have top := kernelLengthOnImage_le (b := b) (s := t) (η := η) (m := m) (f := f) l.ample v (x.mono (nef_sub nef (by nlinarith only))) p₀ p₁ d
      (fun k m => ((thick b k (by omega)).1 (le_trans (by gcongr) m)).imp_right (le_trans (have := iso _ (mem_between (n := b + 2) (dom_nsmul nef d m)).2; add_le_add (len_le_of_mono (u.app _)) le_rfl)))
      fun k m => by
        have := iso _ (mem_between (n := b + 2) (dom_nsmul (n := k) nef d (by push_cast at m; linarith only [m, p₀]))).2
        have := iso ((b + 2) • l.h + k • g + g) (by rw [add_assoc, ← succ_nsmul]; exact (mem_between (n := b + 2) (dom_nsmul nef d m)).2)
        grw [len_le_of_mono (u.app (_ + g)), (thick b k (by omega)).2 (le_trans (by gcongr) m), ← rank_epi_comp (u.app _), ← u.comm, rank_comp_mono]
    grw [(one_mul _).ge.trans (first.loss t p₀.le p₁ d), w.loss_low (η := (r + 1) * ((r + 1) * (η + 2 * δ * m))) st o p₀.le le d fun n m => ?_, k, ← e₂]
    · linarith only [show 0 ≤ C ^ 4 * Frame.slope r * W * η by positivity, show 0 ≤ C ^ 2 * W * η by positivity, show 0 ≤ C ^ 3 * (r + 1) ^ 2 * η by positivity]
    rw [mem_Icc] at m
    have := (early (n • l.h) (nef_sub nef)).2
    have := (early (n • l.h + g) (by convert add_mem (nef_sub nef m.2) (d.of_le nef p₁).2 using 1; module)).2
    have later := kernelLength_le_mul_shift (g := g) (s := t) (c := n • l.h) (l.ample.add (nef_sub (m := n + 1) (n := b) nef)).axes (cohMap j) fun k p => x <| by
      convert add_mem (nef_sub (m := k) (n := r + 2) (nef_sub (m := n) (n := b) nef)) (nsmul_mem nef ((r + 1) * n + 3 * (r + 2))) using 1; rw [IsAmple.axes_h]; module
    rw [IsAmple.axes_h, show n • l.h + (l.h + (b • l.h - (n + 1) • l.h)) = b • l.h by module] at later
    grw [← top, ← kernelLengthOnImage_mono last, ← later, kernelLengthOnImage, kernelLengthOnImage, ← (cohMap j).comm, rank_comp_mono _ ((cohMap j).app _), rank_of_mono ((cohMap j).app _)]; simp
  obtain ⟨Y, ι, ψ, comm, part⟩ := exists_part (tri_cone (T.i ≫ σ.loι (1 / 5) O)) v'
  have zero : (cohMap (toCone (T.i ≫ σ.loι (1 / 5) O))).app (a • l.h) = 0 := by
    have := row.epi cut.1 cut.3; have := epi_of_epi_fac T.fac
    exact zero_of_epi_comp ((At _ _ (a • l.h)).map T.i ≫ (At _ _ (a • l.h)).map (σ.loι (1 / 5) O)) (by simpa using app_comp_app (tri_cone (T.i ≫ σ.loι (1 / 5) O)) (a • l.h))
  refine ⟨Y, ι ≫ u', ψ, fun c m p => ?_⟩
  have le : a • l.h - c ∈ l.A.nef := nef_trans (nef_sub nef) p
  obtain ⟨i, -⟩ := part c (w.clean rest.mono (nef_trans (by rw [smul_smul]; exact nef_sub nef (order.2.1.trans (Nat.le_mul_of_pos_left _ (by omega)))) le) _ (by simp))
    ((_ ≫= (w.clean rest.mono).zero_earlier l.ample (by omega) _ (nef_sub nef order.2.1) zero le).trans comp_zero)
  refine ⟨IsIso.comp_isIso' i (early c (nef_trans (nef_sub nef) p)).1, fun η k => ?_⟩
  have pos := koszulHomologyLength_nonneg₂.trans (k 0 (by omega)).1
  obtain ⟨ray, near⟩ := near η fun n m => by rw [mem_Icc] at m; exact Nat.sub_add_cancel m.1 ▸ (k (n - 1) (by omega)).1
  have h₁ := row_le nef (K := K) ((Dom.of_nef m p).congr (e' := rfl)) (cone (T.i ≫ σ.loι (1 / 5) O))
  grw [w.le_mass, w.quot_le (η := D * η) (tri_cone _) T.below above.mono rest (fun n m => (ray n (Icc_subset_Icc_right P.le_succ m)).1) (by rw [zero, RamanujanBound.rank_zero]; positivity)] at h₁
  have h₂ := isoError_left_le (ψ.app c) ((cohMap (T.i ≫ σ.loι (1 / 5) O)).app c)
  grw [← GrMod.comp_app, ← comm, GrMod.comp_app, isoError_comp_le, isoError_of_isIso (ι.app c), isoError_le_row (tri_cone _)] at h₂
  grw [← l₄]
  linarith only [h₁, h₂, near c m p fun n _ => (k n (by omega)).2, (irreg_near (ext_cone (T.i ≫ σ.loι (1 / 5) O)) c).2]

end FormsAsCovers.Summit.Robustness.Ranks
