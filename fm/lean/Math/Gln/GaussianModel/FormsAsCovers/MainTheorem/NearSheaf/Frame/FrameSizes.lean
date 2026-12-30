import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Frame.NearBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.FrameVolumes

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Top

open Grand Grand.Limit Filter Topology Main Fibres Products.Lat Products.First
open Real (exp exp_pos)

variable {G : Given} {C : Choices G} {Q : Fin 2 → C.T.P → ℝ} {H : (convex C.Top).Convex} (F : C.Frame Q H) {𝒰 : Filter ℕ} {M : ℕ → ℕ} {u c δ : ℝ}

def scales (n : F.ι) : Scales :=
  ⟨F.N n, F.N' n, legUnit * ⌈exp (F.L n / 9)⌉₊ * F.N n, (F.pos n).1, (F.pos n).2.1, mul_pos (mul_pos legUnit_pos (by positivity)) (F.pos n).1⟩

theorem le_scales (n) : exp (F.L n / 9) * F.N n ≤ (scales F n).w := mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (le_legUnit (Nat.cast_nonneg _))) (F.pos n).1.le

theorem tendsto_scales : Tendsto (scales F) F.frame.𝒰 large :=
  have inv {a b : F.ι → ℝ} (p : ∀ n, 0 < a n / b n) (h : Tendsto (fun n => a n / b n) F.frame.𝒰 (𝓝 0)) : Tendsto (fun n => b n / a n) F.frame.𝒰 atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨h, .of_forall p⟩).inv_tendsto_nhdsGT_zero.congr fun _ => inv_div ..
  tendsto_large.2 ⟨(F.lim.mono_right curry_le_prod).snd, inv (fun n => div_pos (F.pos n).1 (F.pos n).2.1) F.between.1,
    tendsto_atTop_mono (fun n => div_le_div_of_nonneg_right (le_scales F n) (F.pos n).2.1.le) (inv (fun n => div_pos (F.pos n).2.1 (mul_pos (exp_pos _) (F.pos n).1)) F.between.2)⟩

abbrev sizesOf (p : 0 < u) := ((sizes C).comap (tendsto_scales F)).times p

theorem le_on {p : 0 < u} {f v} (h : (sizes C).AsymptoticallyLe f v) : (sizesOf F p).AsymptoticallyLe (f <| scales F ·) v := fun ε q => (tendsto_scales F).eventually (h ε q)

variable (C) in
theorem eventually_total : ∀ᶠ x in large, letI D := ∑ i, (1 : ℝ) • parts C i x; C.top.Pseudo (D - majorant) ∧ x.N • C.pencils + x.w • C.slow ∘ C.place 0 ≤ D := by
  refine (eventually_large 2).mono fun x l => ?_
  have a := (plus_legs C).1.2; have b := (plus_legs C).2.2
  have le : majorant ∘ C.place 0 + majorant ∘ C.place 1 + (x.N • C.pencils + x.w • C.slow ∘ C.place 0) ≤ ∑ i, (1 : ℝ) • parts C i x := by
    have := add_nonneg a b
    simp only [Fin.sum_univ_four, parts, Matrix.cons_val, lines, one_smul]
    grw [← l.2.1]; any_goals exact le_sup_right
    exact fun q => le_of_eq (by simp only [Choices.pencils, Choices.points, Choices.farPoints, Pi.add_apply, Pi.smul_apply, Pi.sup_apply, Function.comp, smul_eq_mul, Pi.zero_apply]; ring)
  refine ⟨(Model.Pseudo.sum (s := .univ) fun j _ => pseudo_abs C ((boxes C).unit j)).mono (le_trans (fun q => ?_) (sub_le_sub_right le _)),
    (le_add_of_nonneg_left fun _ => (add_pos (majorant_pos _) (majorant_pos _)).le).trans le⟩
  have z := Finset.sum_nonneg (s := .univ) fun j _ => le_max_right (unit C j q) 0
  have e : C.pencils q = legs C q + ∑ j, max (unit C j q) 0 := by simp [Fin.sum_univ_six, Choices.pencils, Choices.points, unit, Choices.nearLine]; ring
  have m : majorant q = majorant (C.place 0 q) + majorant (C.place 1 q) + ∑ j, |unit C j q| := by simp [Fin.sum_univ_six, Line.majorant_eq, Twin.majorant_eq, unit]; ring
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.abs_apply, Pi.sup_apply, Pi.zero_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, e, m]
  grw [← a q, ← b q, ← l.1]; all_goals first | exact x.pos.1.le | exact x.pos.2.2.le | (dsimp; linarith)

theorem le_rest (p : 0 < u) : (sizesOf F p).AsymptoticallyLe (F.frame.rest ·) 0 := ((sizesOf F p).le_sum 1).small fun δ z => by
  obtain ⟨k, pk, le⟩ := exists_majorant H.2
  have third : 0 < δ / 3 := by positivity
  filter_upwards [(tendsto_scales F).eventually (eventually_total C), (F.lim.mono_right curry_le_prod).fst.eventually (F.pad.small _ third),
    (F.small.mul_const k).eventually_le_const ((zero_mul k).trans_lt third)] with n ⟨a, b⟩ ⟨tiny, wall⟩ small
  have pN := (F.pos n).1.le; have pc := (F.pos n).2.2.le
  refine ((a.smul (c := 2 * (δ / 3)) (by positivity)).add (wall.smul pN)).mono fun q => ?_
  rw [F.rest]
  change 2 * (δ / 3) * ((∑ i, (1 : ℝ) • parts C i (scales F n)) q - _) + _ ≤ δ * (∑ i, (1 : ℝ) • parts C i (scales F n)) q - _
  generalize ∑ i, (1 : ℝ) • parts C i (scales F n) = D at b
  replace b := b q; replace tiny := tiny q; replace le := le_of_abs_le (le q); have := majorant_pos q
  have more := mul_le_mul_of_nonneg_right (le_scales F n) ((plus_legs C).2.2 q)
  dsimp [scales] at b tiny le more ⊢
  linear_combination δ / 3 * (b + more) + tiny + F.c n * le + small * majorant q

theorem plus_rest (n) : IsPlus (F.frame.rest n).1 := F.rest n ▸ .add (.add ⟨(F.pad.isConvex _).1, (F.pad.nonneg _).1⟩ (.smul ⟨(F.pad.isConvex _).2, (F.pad.nonneg _).2⟩ (F.pos n).1.le))
  (.smul ⟨H.2, F.frame.big.2⟩ (F.pos n).2.2.le)

theorem plus_edge (n) : IsPlus (F.N' n • F.edge (F.L n)) := .smul (F.edge_le.choose_spec.2 _).1 (F.pos n).2.1.le

theorem IsReady.size_lens (ready : IsReady C) (i) : (sizes C).O (lens C i ·.N') (half i) := by
  obtain ⟨A, -, k, pk, pseudo, -, c, pc, le⟩ := ready.base
  refine ((size_fixed C i (exists_round C).choose_spec.1.1).add ((size_base C i pk pseudo (half_nonneg i) (by fin_cases i <;> rfl)).add ((size_abs C i).smul pc))).of_le
    (.of_forall fun x q => add_le_add_right ((mul_le_mul_of_nonneg_left (le _) x.pos.2.1.le).trans_eq (by dsimp; ring)) _)

theorem deg_ray (n) : (F.frame.deg ray n).1 = F.frame.two.deg n + F.frame.round n + F.frame.rest n := by simp [Products.Bridges.deg_eq, ray]

theorem IsReady.eventually_fits (ready : IsReady C) {k K : ℝ} (pk : 0 < k) (pK : 0 < K) : ∀ᶠ c in atTop, ∀ {Q H} {F : C.Frame Q H} {𝒰 M u} (p : 0 < u), (∀ i, IsPlus (Q i)) →
    (∀ i, C.total.AtMost (C.fast + C.slow) (Q i) (k • majorant)) → IsStandardFrame F 𝒰 M → (∀ L, C.top.Pseudo (K • legs C - F.edge L)) → (sizesOf F p).Fits c := by
  filter_upwards [eventually_ge_atTop 4, (tendsto_id.atTop_div_const three_pos).eventually
    (eventually_all.2 fun i => (le_polytope C i pk).and (.and (size_lines C i) ((ready.size_lens i).add ((Sizes.self (i := 2) (half_nonneg i) (by fin_cases i <;> rfl)).smul pK))))]
    with c two each Q H F 𝒰 M u p plus most ours edge
  have both (i) := le_on F (p := p) (((each i).1 _ (plus i) (most i)).add (each i).2.1)
  have nonneg (i n) := (((plus i).pull (lifting C i).pulls).add (plus_lines C i (scales F n))).2
  refine ⟨by linarith, fun i n => ?_, ((both 1).of_le (.of_forall (F.one · |>.le))).mono ?_,
    ((((sizesOf F p).le_self 2).smul legUnit_pos.le).of_le (.of_forall fun n => ((F.fast n).trans (mul_smul ..)).trans_le
      (smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (plus_legs C).2.2) (F.pos n).2.1.le) legUnit_pos.le))).mono ?_,
    ((((sizesOf F p).le_self 3).smul zero_le_four).of_le (.of_forall fun n => ?_)).mono ?_,
    ((((both 0).add (le_on F (each 0).2.2)).add (le_rest F p)).of_pseudo (.of_forall fun n =>
      ((edge (F.L n)).smul (F.pos n).2.1.le).mono (le_of_eq (by rw [deg_ray, F.two, ours.round]; simp only [parts, Matrix.cons_val, lines, scales]; module)))).mono ?_⟩
  · cases i
    exacts [(nonneg 1 n).trans (F.one n).ge, (nonneg 0 n).trans (F.two n).ge, ((plus_legs C).1.smul (mul_pos legUnit_pos (F.pos n).2.1).le).2.trans (F.fast n).ge,
      ((plus_legs C).2.smul (mul_nonneg (mul_nonneg legUnit_pos.le (Nat.cast_nonneg _)) (F.pos n).1.le)).2.trans (F.slow n).ge, 
      ((plus_lens C 0 (F.pos n).2.1.le).add (plus_edge F n)).2.trans (ours.round n).ge, (plus_rest F n).2]
  on_goal 3 =>
    refine (F.slow n).trans_le ((smul_le_smul_of_nonneg_right ?_ (plus_legs C).2.2).trans_eq (mul_smul ..))
    exact le_mul_of_one_le_left (scales F n).pos.2.2.le (show (1 : ℝ) ≤ 4 by simp)
  all_goals intro i; fin_cases i <;> simp [half] <;> linarith [legUnit_mem.2]

variable {F}

theorem isFull [C.HasGrids] {p : 0 < u} (fits : (sizesOf F p).Fits c) (ours : IsStandardFrame F 𝒰 M) (cQ : ∀ i, IsConvex (Q i)) {k : ℝ} (big : ∀ i, C.total.IsBig (Q i + k • (C.fast + C.slow)))
    (chart : ∀ n, (C.top.chart n).H ∘ C.top.val n ∈ Deg H) : F.frame.IsFull := by
  obtain ⟨κ, pκ, low⟩ := exists_share C cQ big
  have pc := one_pos.trans_le fits.large
  have eq (f n) : F.frame.deg (Products.Bridges.point 1 1 f 1 0) n = F.frame.one.deg n + F.frame.two.deg n + (f : ℝ) • F.frame.fast.deg n + F.frame.slow.deg n := by simp [Products.Bridges.deg_eq]
  replace low : ∀ᶠ n in F.frame.𝒰, κ / u * (sizesOf F p).unit n ≤ C.top.vol (F.frame.deg (Products.Bridges.point 1 1 1 1 0) n) := ((tendsto_scales F).eventually low).mono fun n l => by
    refine le_trans ?_ (Free.vol_mono _ (Divisors.add_mem (Divisors.add_mem (Divisors.add_mem (F.frame.one.isConvex n) (F.frame.two.isConvex n)) ((plus_legs C).1.smul (F.pos n).2.1.le).1)
      ((plus_legs C).2.smul (scales F n).pos.2.2.le).1) (F.frame.convex_deg ..) ?_)
    · rw [F.one, F.two, ← mul_assoc, div_mul_cancel₀ _ p.ne']; exact l
    simp only [eq, NNRat.cast_one, one_smul, Submodule.coe_add, F.slow, F.fast]
    exact add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_right (le_legUnit (F.pos n).2.1.le) (plus_legs C).1.2)) le_rfl
  have small {g v} (le : (sizesOf F p).AsymptoticallyLe (F.frame.deg g ·) v) (z : v 2 = 0 ∨ v 3 = 0) (ε) (q : ε > 0) : ∀ᶠ n in F.frame.𝒰, C.top.vol (F.frame.deg g n) ≤ ε * C.top.vol (F.frame.deg 1 n) := by
    filter_upwards [low, (le.mono le_sup_left).vol le_sup_right (F.frame.convex_deg g) (x := ε * (κ / u)) (lt_of_eq_of_lt (b := 0) (by obtain z | z := z <;> simp [z]) (by positivity))] with n a b
    exact b.trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left (a.trans (Free.vol_mono _ (F.frame.convex_deg ..) (F.frame.convex_deg ..) (fits.deg_le (fun i => by cases i <;> simp) n))) q.le))
  obtain ⟨x, top⟩ : ∃ x, ∀ᶠ n in F.frame.𝒰, C.top.vol (F.frame.deg 1 n) ≤ x * (sizesOf F p).unit n := ⟨_, fits.le_one.vol (fun _ => by positivity) (F.frame.convex_deg 1) (lt_add_one _)⟩
  choose r pr le using fun i => exists_majorant (cQ i)
  have := pr 0; have := pr 1
  refine { chart := chart _, nonneg n := ⟨fits.nonneg .one n, fits.nonneg .two n, fits.nonneg .slow n⟩, zero := ours.zero, share := ⟨|x| / (κ / u), ?_⟩, slow := ?_, fast := ?_ }
  · filter_upwards [low, top] with n a b
    rw [eq, NNRat.cast_one, one_smul] at a
    have := (sizesOf F p).pos n
    grw [b, ← a, ← le_abs_self]; exact le_of_eq (by field_simp)
  · rw [show Function.update (1 : Point) .slow 0 = apex 1 0 + (1 : ℚ≥0) • ray from funext fun i => by cases i <;> simp [apex, ray]]; exact small (fits.le_apex 1 0 1) (by simp)
  have each (i n) : Q i ∘ C.place i + lines C i (scales F n) ≤ (r i + 1) • (majorant ∘ C.place i + lines C i (scales F n)) := fun q => (add_le_add
    ((le_of_abs_le (le i _)).trans (mul_le_mul_of_nonneg_right (by simp) (majorant_pos _).le)) (le_mul_of_one_le_left ((plus_lines ..).2 q) (by simpa using pr i))).trans_eq (mul_add ..).symm
  simpa only [eq, NNRat.cast_zero, zero_smul, add_zero] using small (g := Products.Bridges.point 1 1 0 1 0) ((((((sizesOf F p).le_self 1).smul (c := r 1 + 1) (by positivity)).add
    (((sizesOf F p).le_self 0).smul (c := r 0 + 1) (by positivity))).add fits.slow).of_le (.of_forall fun n => by
      rw [eq, NNRat.cast_zero, zero_smul, add_zero]; exact add_le_add_left (add_le_add ((F.one n).trans_le (each 1 n)) ((F.two n).trans_le (each 0 n))) _)) (by simp)

theorem IsReady.eventually_layer (ready : IsReady C) {A : C.FilterPositions} (S : Support A) : ∀ᶠ c in atTop, ∀ᶠ H in polars C.Top, ∀ {Q} (F : C.Frame Q H) {u} (p : 0 < u), ∀ δ ∈ Set.Ioc 0 1, ∃ h g R,
    (sizesOf F p).Layer c δ h g R ∧ ∀ n, (h n).1 = lens C 1 (F.N' n) + F.frame.rest n ∧ (R n).1 = (δ * F.N' n) • S.R (F.L n) ∧ IsConvex (g n - R n).1 := by
  obtain ⟨⟨B, plus, k, pk, pseudo, le, -⟩, r, pr, bound⟩ := And.intro ready.base S.bounded
  replace plus := plus.pull (lifting C 0).pulls
  have z : (0 : Fin 4 → ℝ) ≤ Pi.single 2 1 := by simp
  filter_upwards [eventually_ge_atTop 0, (tendsto_id.atTop_div_const four_pos).eventually (.and (ready.size_lens 1) (.and (size_base C 0 pk pseudo z rfl)
    (.and ((Sizes.self (S := sizes C) (i := 2) z rfl).smul pr) (eventually_all.2 (size_near C)))))] with c pc ⟨first, base, legs, near⟩
  filter_upwards [eventually_deg (frame_pulls C 1 (exists_round C).choose_spec.1.1), eventually_deg (frame_pulls C 1 (plus_wall C).1), eventually_deg plus.1,
    eventually_countable_forall.2 fun L => (eventually_deg (S.plus L).1.1).and (eventually_deg (S.plus L).2)] with H m₁ m₂ m₃ m Q F u p δ o
  have pN (n) := (F.pos n).2.1.le; have pd (n) := mul_nonneg o.1.le (pN n)
  have pick {u : F.ι → C.Top → ℝ} (m : ∀ n, u n ∈ Deg H) : ∃ v : F.ι → Deg H, ∀ n, (v n).1 = u n := ⟨(⟨_, m ·⟩), fun _ => rfl⟩
  obtain ⟨h, eh⟩ := pick (u := fun n => lens C 1 (F.N' n) + F.frame.rest n) fun n => add_mem (add_mem m₁ (Submodule.smul_mem _ _ m₂)) (F.frame.rest n).2
  obtain ⟨g, eg⟩ := pick fun n => Submodule.smul_mem _ (δ * F.N' n) (m (F.L n)).1
  obtain ⟨R, eR⟩ := pick fun n => Submodule.smul_mem _ (δ * F.N' n) ((Submodule.sub_mem_iff_right _ (m (F.L n)).1).1 (m _).2)
  obtain ⟨V, eV⟩ := pick fun n => Submodule.smul_mem _ (F.N' n) m₃
  refine ⟨h, g, R, ⟨o, fun n => ?_, ?_, ?_, V, ?_, fun n => ?_⟩, fun n => ⟨eh n, eR n, ?_⟩⟩ <;> simp only [Submodule.coe_sub, eh, eg, eR, eV]
  · exact ⟨(plus_lens C 1 (pN n)).add (plus_rest F n), (S.plus _).1.smul (pd n)⟩
  · exact ((le_on F first).add (le_rest F p)).mono fun i => by fin_cases i <;> simp [half] <;> linarith [legUnit_mem.2]
  · refine (((le_on F (p := p) (((base.add (near 0)).add (near 1)).add legs)).smul o.1.le).of_pseudo (.of_forall fun n => ((bound (F.L n)).smul (pd n)).mono fun q => ?_)).mono
      (smul_le_smul_of_nonneg_left (fun i => by simp only [Pi.add_apply, Pi.smul_apply]; fin_cases i <;> simp [half] <;> linarith [legUnit_mem.2]) o.1.le)
    have := mul_le_mul_of_nonneg_left (max_le ((neg_le_abs _).trans (le (C.place 0 q))) (plus.2 q)) (pd n)
    have twist := mul_le_mul_of_nonneg_left (S.twist (F.L n) q) (pd n)
    simp [parts, scales] at this twist ⊢; linarith
  · exact (le_on F base).mono fun i => by fin_cases i <;> simp; linarith
  · exact ⟨(plus.smul (pN n)).1, (plus.smul (pN n)).2,
      (smul_le_smul_of_nonneg_left ((S.le _).1.trans (sup_le ((S.le _).2.trans fun _ => le_of_abs_le (le _)) plus.2)) (pd n)).trans_eq (mul_smul ..)⟩
  rw [← smul_sub]; exact Divisors.smul_mem (pd n) (S.plus _).2

end FormsAsCovers.Summit.Near.Top
