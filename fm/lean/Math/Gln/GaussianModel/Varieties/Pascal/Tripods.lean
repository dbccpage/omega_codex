import Gln.GaussianModel.Varieties.Pascal.LinesWithUnits
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.TripodCloseness
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Matching.Line.Main

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory RankTwoForms.Planes Set
open Maass (Scale AllFields)
open Maass.Reduction.ValuationRanks.Valuations (ord le_of_ae_near)
open RankTwoForms.Integers.Pascal (coord)

variable {Ω Ω' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {V : Rough Ω ι} {i : ι} {ε δ : ℝ}

structure Starts (V : Rough Ω ι) (i : ι) : Prop where
  zero : V.zero = ⊥
  unit : V.unit = 1
  one : V.A 1 = (⊤ : Ω.Sub Unit).map (coord i)

open Classical in
def fold (m : Mark) : Mark := (m.1.map fun b => if b = 0 then 0 else 1, m.2)

theorem fold_eq {m} (h : m ∈ tripod) : fold m = m := by obtain ⟨o, t⟩ := m; obtain rfl | rfl | rfl := h <;> simp [fold]

def stepOf (V : Rough Ω ι) (m : Mark) : Ω.Sub ι := open Classical in m.1.elim (V.A m.2) fun b => if b = 0 then V.x m.2 else V.m m.2

def first (V : Rough Ω ι) (i : ι) (m : Mark) : Ω.Sub Unit := (stepOf V m).comap (coord i)

theorem stepOf_map (f : Ω.Sub ι → Ω'.Sub ι) (m) : stepOf (V.map f) m = f (stepOf V m) := by obtain ⟨_ | _, _⟩ := m <;> simp [stepOf, Rough.map, apply_ite f]

theorem stepOf_mem {C : Class Ω} (h : V.In C) (m) : C (stepOf V m) := by obtain ⟨_ | _, t⟩ := m <;> simp [stepOf, apply_ite C.Mem, h.2 t]

theorem first_map {C : Class Ω} (h : V.In C) (f : PHom C Ω') (m) : first (V.map (f ·)) i m = f (first V i m) := by rw [first, stepOf_map, first, f.map_comap _ (stepOf_mem h m)]

theorem coord_app [DecidableEq ι] (i : ι) (y : Unit → Ω.M) : (coord i).app y = Pi.single i (y ()) := by ext; simp [coord, Function.extend_def, Pi.single_apply, eq_comm]; rfl

theorem mem_map_coord {X : Ω.Sub Unit} {x} : x ∈ X.map (coord i) ↔ (fun _ => x i) ∈ X ∧ ∀ k ≠ i, x k = 0 := by
  classical
  simp only [Lin.Sub.mem_map, coord_app]
  exact ⟨by rintro ⟨y, m, rfl⟩; simp_all, fun h => ⟨_, h.1, by ext; grind⟩⟩

theorem tens_coord (X Y : Ω.Sub Unit) (j : κ) : (X.map (coord i)).tens (Y.map (coord j)) = (X ⊓ Y).map (coord (i, j)) := by
  have a : (fun _ => 0) ∈ X := zero_mem X; have b : (fun _ => 0) ∈ Y := zero_mem Y
  ext x; simp [-Lin.Sub.mem_map, mem_map_coord]
  refine ⟨fun h => ⟨⟨(h.1 j).1, (h.2 i).1⟩, by grind⟩, fun h => ⟨fun k => ?_, fun k => ?_⟩⟩
  · by_cases k = j <;> simp_all
  · by_cases k = i <;> simp_all

variable [Tensor Ω] [Tensor Ω']

theorem rk_coord (X : Ω.Sub Unit) : rk (X.map (coord i)) = rk X := by classical exact rk_map_eq (by simp [coord_app, funext_iff, Unique.forall_iff, Pi.single_apply])

theorem starts_inf (s : Starts V i) (Y) : V.A 1 ⊓ Y = (Y.comap (coord i)).map (coord i) := by rw [s.one, ← map_inf_comap, top_inf_eq]

theorem starts_map (s : Starts V i) (x : Spec Ω Ω') : Starts (V.map (x ·)) i :=
  ⟨by simp [Rough.map, s.zero], s.unit, (congrArg (x ·) s.one).trans (eq_of_le_of_rk_le (by simpa using x.map_le ⊤ (coord i)) (by simp [rk_coord])).symm⟩

theorem rk_first (s : Starts V i) (h : V.Near δ) (p : δ ∈ Ioc 0 1) (m) : |rk (first V i m) - m.1.elim (clamp m.2) fun _ => 1 - clamp m.2| ≤ δ := by
  have k {t} (l : t ≤ 1) := h.rk_step p.1 (l.trans (one_le_inv_iff₀.2 p))
  have ⟨a, b⟩ := le_inf_iff.1 (h.le 1)
  simp only [s.zero, s.unit, excess_bot₂, div_one] at k
  rw [first, ← rk_coord (i := i), ← starts_inf s]
  obtain ⟨_ | x, t⟩ := m <;> simp only [stepOf, Option.elim]
  · convert k (min_le_left 1 t) 0 0 using 3; exacts [by rw [h.step_A, h.mono.map_inf], by grind [clamp]]
  rw [show 1 - clamp t = max (1 - max t 0) 0 by grind [clamp]]; split
  · simpa [Rough.step, inf_eq_left.2 (inf_le_left.trans b)] using k le_rfl t 0
  · simpa [Rough.step, inf_eq_left.2 a] using k le_rfl 0 t

theorem dist_first (s : Starts V i) (x : Spec Ω Ω') (h : V.Near δ) (k : (V.map (x ·)).Near δ) (p : δ ∈ Ioc 0 1) (m) : dist (x (first V i m)) (first (V.map (x ·)) i m) ≤ 2 * δ := by
  rw [dist_of_le (by rw [first, first, stepOf_map]; exact x.comap_le ..), x.rk_eq]
  linarith [(abs_le.1 (rk_first s h p m)).1, (abs_le.1 (rk_first (starts_map s x) k p m)).2]

theorem alike_of_close (pos : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] ⦃ι κ : Type⦄ [Finite ι] [Finite κ] ⦃V : Rough Ω ι⦄ ⦃V' : Rough Ω κ⦄ ⦃i j⦄,
    Starts V i → Starts V' j → V.Close δ V' → Alike ε (first V i) (first V' j) := by
  obtain ⟨c, c0, c1, thin⟩ := ((eventually_le_nhds one_pos).and (eventually_le_nhds (div_pos pos four_pos))).exists_gt
  obtain ⟨k, k0, fine⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (322 : ℝ)).eventually_le_const (u := ε / 2 * c) (by positivity))).exists
  have small : (k : ℝ)⁻¹ ∈ Ioc 0 1 := ⟨by positivity, Nat.cast_inv_le_one k⟩
  have d := lt_min (Tripod.tolerance_pos₂ two_pos k0) small.1
  refine ⟨_, d, fun Ω _ _ ι κ _ _ V V' i j s s' h => ?_⟩
  obtain ⟨g, S, -, o, o', -⟩ := h.graph
  suffices Alike ε (first V i) (first (V'.map (perm g ·)) j) by
    rw [← Alike.along_right (e := g.toEmbedding)]; convert this; simp [along_perm, first, stepOf_map]
  replace s' := starts_map s' (perm g).toSpec; replace h := h.perm 1 g
  simp only [perm_one, Rough.map_id, Emb.toSpec_apply] at h s'
  generalize V'.map (perm g ·) = V' at *
  have h' := h.mono d (min_le_left ..)
  obtain ⟨K, a, b, near⟩ := RankTwoForms.Integers.Pascal.Units.exists_step (SitedFieldEmbedding.id Ω).toPoint s.zero s'.zero s.unit s'.unit o o' k0 h' h'.left h'.right ⟨c0.le, c1⟩
  change rk (tens _ _ ⊓ K) ≤ _ at a b
  rw [← inf_eq_right.2 (h.right.mono c1)] at a near; rw [← inf_eq_right.2 (h.left.mono c1)] at b near
  simp only [starts_inf s, starts_inf s'] at a b near
  simp only [s.one, s'.one, tens_coord, ← map_inf_comap, rk_coord, top_inf_eq, inf_top_eq] at a b near
  have link m : linkError c (K.comap (coord (i, j))) (first V i (none, c)) (first V' j (none, c)) (first V i m) (first V' j m) ≤ ε * c := by
    have p := rk_first s (h.mono d (min_le_right ..)).left small (none, c); have q := rk_first s' (h.mono d (min_le_right ..)).right small (none, c)
    have r := (dist_comap_le (coord (i, j)) _ _).trans (near m.2 (stepOf V m, stepOf V' m) (by obtain ⟨_ | _, _⟩ := m <;> simp [stepOf]; grind))
    have e (X : Ω.Sub Unit) : (X.map (coord (i, j)) ⊔ K).comap (coord (i, j)) = X ⊔ K.comap (coord (i, j)) := by ext; simp [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']
    rw [e, e, inf_comm (Lin.Sub.comap _ (V.A c))] at r; simp only [Option.elim, clamp, min_eq_left c1, max_eq_right c0.le] at p q
    exact (add_le_add (add_le_add (add_le_add_three p q b) a) r).trans (by linear_combination fine + 2 * c * thin)
  have apart m m' : Indep (first V i m) (first V' j m') := On.indep_compl (Class.comap _ (stepOf_mem o m)) (Class.comap _ (stepOf_mem o' m'))
  exact ⟨.of_link (apart · _) (apart _ · |>.symm) c0 link,
    .of_link (D := K.comap (coord (i, j))) (apart (none, c) · |>.symm) (apart · (none, c)) c0 fun m => (link m).trans_eq' (by rw [linkError, dist_comm, linkError]; ring)⟩

open RankTwoForms.Integers.Pascal hiding Starts step

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {M : Width τ} [M.Linear] (F : Frame W M)

theorem exists_first [Nonempty κ] : ∃ i, Starts (Matching.line κ F 1) i ∧ ∀ m, first (Matching.line κ F 1) i m = step F.toActs (fold m) := by
  obtain ⟨i, s, h⟩ := Matching.starts_line (κ := κ) F
  have valid := Matching.valid_line (κ := κ) F one_pos
  refine ⟨i, ⟨s.1, s.2, s.3⟩, fun ⟨o, t⟩ => ?_⟩
  replace h {t} (m : t ∈ Icc 0 1) : first (Matching.line κ F 1) i (o, t) = step F.toActs (fold (o, t)) := by
    cases o <;> simp only [first, stepOf, fold, step, Option.elim, Option.map] <;> (try split) <;> simp [h t m]
  generalize Matching.line κ F 1 = V at h valid ⊢
  have key {A : Type} [PartialOrder A] [BoundedOrder A] {f : ℝ → A} (m : Monotone f) (a : f 0 = ⊥) (b : f 1 = ⊤) : f t = f (clamp t) := by
    obtain l | l := le_total t 0
    · simpa [clamp, l, a] using m l
    obtain k | k := le_total t 1
    · simp [clamp, l, k]
    simpa [clamp, k, b] using m k
  refine .trans ?_ ((h (clamp_mem t)).trans (step_clamp_eq_step F ..))
  have ends o t := And.intro (rk_eq_zero (a := step F.toActs (o, t))).1 (eq_of_le_of_rk_le (le_top (a := step F.toActs (o, t))))
  cases o
  · exact key (f := (first V i ⟨none, ·⟩)) (fun _ _ l => comap_mono _ (valid.mono l)) ((h (by simp)).trans ((ends ..).1 (by simp [rk_step, clamp])))
      ((h (by simp)).trans ((ends ..).2 (by simp [rk_step, clamp])))
  refine key (A := (L.Sub Unit)ᵒᵈ) (f := (first V i ⟨some _, ·⟩)) (fun _ _ l => comap_mono _ ?_) ((h (by simp)).trans ((ends ..).2 (by simp [rk_step, clamp])))
    ((h (by simp)).trans ((ends ..).1 (by simp [rk_step, clamp])))
  simp only [stepOf, Option.elim]; split; exacts [valid.anti_x l, valid.anti_m l]

variable [Sheaves L] [Places L] {p : Nat.Primes} {v : L.Place} (o : 0 < ord (W.splitting.div p) v)
include o

theorem nonpos_of_mean {u : L.Place → ℝ} {C} (c : Continuous u) (m : ∀ v, u v ∈ Icc 0 C) (h : ∫ v, u v ∂placesOver W.splitting.toPrimeDivisors p ≤ 0) : u v ≤ 0 := by
  have z := (integral_eq_zero_iff_of_nonneg (fun v => (m v).1) (.of_mem_Icc _ _ c.aemeasurable (.of_forall m))).1 (h.antisymm (integral_nonneg fun v => (m v).1))
  have k : ContinuousAt (ord (W.splitting.div p)) v := (ENNReal.continuousAt_toReal (ENNReal.toReal_pos_iff.1 o).2.ne).comp (by fun_prop)
  refine le_of_ae_near (k.eventually_const_lt o) ?_ c continuous_const
  filter_upwards [(ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 z.le, RankTwoForms.ae_ord_eq_order (W.splitting.div p)] with v z e pos
  exact z (ENNReal.ofReal_pos.2 (e ▸ pos)).ne'

theorem near_val {c} (q : 0 < ε) (m : c ∈ Ioc 0 (ε * Nat.card κ)) : ((Matching.line κ F c).map (val v ·)).Near ε := by
  have div : PosDiv (W.splitting.div p) := ⟨W.splitting.div_nonneg p, W.splitting.divisorDegree_div p ▸ one_pos⟩
  have inf {X Y : L.Sub κ} (h : ∀ θ > (0 : ℝ), rk (red (θ • W.splitting.div p) X ⊓ red _ Y) ≤ rk (X ⊓ Y)) : val v (X ⊓ Y) = val v X ⊓ val v Y := by
    have := nonpos_of_mean o (u := fun v => dist X Y - dist (val v X) (val v Y)) (C := dist X Y) (by fun_prop) (by simp [Spec.dist_le]) <| by
      rw [integral_sub (by simp) (.of_mem_Icc 0 (dist X Y) (continuous_dist_val X Y).aemeasurable (by simp [Spec.dist_le])), integral_const, integral_placesOver]
      simpa using ge_of_tendsto (b := dist X Y) (tendsto_distAt div.1 X Y) <| eventually_mem_nhdsWithin.mono fun θ q => by
        simp only [W.splitting.divisorDegree_div, distAt_eq (div.smul q), dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq]; linarith [h θ q]
    simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at this
    exact eq_of_le_of_rk_le ((val v).inf_le ..) (by rw [Spec.rk_eq]; linarith)
  have key (t a e) {θ : ℝ} (q : 0 < θ) : let V := Matching.line κ F c; let φ := red (θ • W.splitting.div p)
      rk (φ (V.A t) ⊓ φ (V.x a) ⊓ φ (V.m e)) = rk (V.A t ⊓ V.x a ⊓ V.m e) := by
    have := fact_infty (W := W) (div.smul q).1 le_rfl
    simp [-AllFields.splitting_div, Matching.line, F.red_kernel, Matching.rk_steps]
  refine Matching.near_of_rk F _ q m fun t a e => ?_
  rw [inf fun θ q => (key t a e q).le.trans' (rk_mono (inf_le_inf_right _ ((red _).inf_le ..))), inf fun θ q => ?_]
  have : (Matching.line κ F c).m 0 = ⊤ := by simp [Matching.line, Matching.clamp_eq, Matching.kernel_zero, F.polys_eq_top le_rfl]
  simpa only [this, Lax.map_top, inf_top_eq] using (key t a 0 q).le

theorem val_line (Λ : Levels W) {l} (q : 0 < l) : (Matching.line κ (Λ.frame ((p : ℕ) * l)) 1).map (val v ·) = (Matching.line κ (Λ.frame l) 1).map (val v ·) := by
  have div : PosDiv (W.splitting.div p) := ⟨W.splitting.div_nonneg p, W.splitting.divisorDegree_div p ▸ one_pos⟩
  have pos := Real.log_pos (x := p) (mod_cast p.2.one_lt)
  have key (y : ℤ) {t a} (n : 0 ≤ a) (k : a ≤ t) (c : t ≤ (Nat.card κ : ℝ)) : val v ((Λ.frame ((p : ℕ) * l)).kernel κ t y a) = val v ((Λ.frame l).kernel κ t y a) := by
    rw [eq_comm, ← dist_le_zero]
    refine nonpos_of_mean o (u := fun v => dist (val v _) (val v _)) (by fun_prop) (fun v => ⟨dist_nonneg, (val v).dist_le ..⟩) ?_
    rw [integral_placesOver]
    refine le_of_tendsto_of_tendsto (tendsto_distAt div.1 _ _) (tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (f := fun θ => 2 * (θ / Real.log p / l)) (by fun_prop) 0 0 (by simp))) (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => ?_)
    simpa only [W.splitting.divisorDegree_div, one_mul] using Λ.distAt_kernel_le p y q (div.smul z) n (div_pos z pos).le k c (by rw [div_mul_cancel₀ _ pos.ne'])
  have a := @key 0; have b := @key 1
  push_cast at a b
  simp [Matching.line, Rough.map, a, b]

end GaussianVarieties.Pascal
