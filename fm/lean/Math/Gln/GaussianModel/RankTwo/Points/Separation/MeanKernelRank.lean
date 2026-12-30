import Gln.GaussianModel.RankTwo.Points.FixedPoints.Main
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.SequencesInLargeSets
import Gln.GaussianModel.RankTwo.Points.Skew.GenericFibres
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic

noncomputable section
namespace RankTwoForms.Points.Separate
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Lin.Sub Filter Topology Finset ValuedField Stable
open scoped Classical

theorem measurable_pick {X T : Type} [MeasurableSpace X] [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T] {f : T → X → ℝ} {t : X → T}
    (h : ∀ t, Measurable (f t)) (m : Measurable t) : Measurable fun x => f (t x) x :=
  (measurable_from_prod_countable_left (f := fun x : X × T => f x.2 x.1) h).comp (measurable_id.prodMk m)

section
variable {K : Lin} {P : Type} {n k : ℕ}

def meet (A : P → K.Sub Unit) (V : Fin n → Set P) (z : Fin n → P) : K.Sub Unit := univ.inf fun j => if z j ∈ V j then A (z j) else ⊤

variable {A : P → K.Sub Unit}

@[simp] theorem le_meet {V : Fin n → Set P} {z C} : C ≤ meet A V z ↔ ∀ j, z j ∈ V j → C ≤ A (z j) := by
  simp only [meet, Finset.le_inf_iff, mem_univ, forall_const]; exact forall_congr' fun j => by split <;> simp [*]

variable [Ranked K]

variable (A) in
def Matches (w v : Weight P) (V : Set P) (ε : ℝ) : Prop := ∀ C, |(w fun z => V.indicator 1 z * exc C (A z)) - v fun z => V.indicator 1 z * exc C (A z)| ≤ ε

theorem abs_meet_sub_le {w v : Weight P} [w.IsMean] [v.IsMean] [v.IsFinite] {V : Fin n → Set P} {ε} (h : ∀ j, Matches A w v (V j) ε) (C) :
    |(w.pow n fun z => rk (C ⊓ meet A V z)) - v.pow n fun z => rk (C ⊓ meet A V z)| ≤ n * ε := by
  induction n generalizing C with
  | zero => simp
  | succ n H =>
  let B (y) := if y ∈ V 0 then A y else ⊤
  have e (y z) : C ⊓ meet A V (Fin.cons y z) = C ⊓ B y ⊓ meet A (Fin.tail V) z :=
    eq_of_forall_le_iff fun _ => by by_cases m : y ∈ V 0 <;> simp [B, m, Fin.forall_fin_succ, Fin.tail, and_assoc]
  simp only [Weight.pow_succ_apply, e, Nat.cast_succ, add_one_mul]
  refine (abs_sub_le ..).trans (add_le_add (w.abs_sub_le_const fun y => H (V := Fin.tail V) (fun _ => h _) (C ⊓ B y)) ?_)
  rw [Weight.IsFinite.comm (v.pow n) w, Weight.IsFinite.comm (v.pow n) v]
  refine Weight.abs_sub_le_const _ fun z => ?_
  have r (D y) : rk (D ⊓ B y) = rk D - (V 0).indicator 1 y * exc D (A y) := by by_cases m : y ∈ V 0 <;> simp [B, m, excess_eq_rank_sub_rank_inf₂]
  simpa [inf_right_comm C (B _), r, abs_sub_comm] using h 0 (C ⊓ meet A (Fin.tail V) z)

theorem excess_sup_eq_sub₃ {α : Type} [Fintype α] [Nonempty α] (C) (a : α → K.Sub Unit) :
    exc C (univ.sup a) = exc (C.comap (sumMat α)) (.sigma a) - exc (ker (sumMat α)) (.sigma a) := by
  have s : (⊤ : K.Sub _).map (sumMat α) = ⊤ := by simpa [sigma_top, sup_const] using (sup_eq_map_sum fun _ : α => (⊤ : K.Sub Unit)).symm
  have p := rk_exact (sumMat α) (C.comap (sumMat α) ⊔ .sigma a); have q := rk_exact (sumMat α) (ker (sumMat α) ⊔ .sigma a)
  rw [inf_eq_right.2 (le_sup_of_le_left fun _ m => by simp_all)] at p
  rw [Lin.Sub.map_sup, ← sup_eq_map_sum] at p q
  simp [Lin.Sub.map_comap_eq, s] at p q; unfold exc; linarith

theorem exists_rk_inf_sup_eq (k) (t : Fin n → Prop) : ∃ (M : Mat _ (Subtype t ⊕ Unit)) (N : Mat _ (Subtype t)) (r : ℝ), ∀ {K : Lin} [Ranked K] (a : Fin n × Fin k → K.Sub Unit),
    rk (univ.inf fun j => if t j then univ.sup fun i => a (j, i) else ⊤) = r + rk ((Lin.Sub.sigma a).map M) - rk ((Lin.Sub.sigma a).map N) := by
  by_cases! h : ∀ j, ¬t j
  · exact ⟨0, 0, 1, by simp [h]⟩
  obtain ⟨o, h⟩ := h
  let s (j) : Mat (Σ _ : Fin n × Fin k, Unit) Unit := .of fun x _ => ∑ i, x ⟨(j, i), ()⟩
  let N : Mat (Σ _ : Fin n × Fin k, Unit) (Subtype t) := .of fun x j => ∑ i, x ⟨(j, i), ()⟩ - ∑ i, x ⟨(o, i), ()⟩
  refine ⟨.pair N (s o), N, 0, fun a => ?_⟩
  have e : (univ.inf fun j => if t j then univ.sup fun i => a (j, i) else ⊤) = (Lin.Sub.sigma a ⊓ ker N).map (s o) := by
    ext v; simp only [mem_finsetInf, mem_univ, forall_const, sup_eq_map_sum]; constructor
    · intro m
      have this (j : Fin n) : ∃ x ∈ Lin.Sub.sigma fun i => a (j, i), t j → ∑ i, x ⟨i, ()⟩ = v () := by
        by_cases c : t j
        · obtain ⟨x, i, rfl⟩ := ite_eq_left c ▸ m j; exact ⟨x, i, by simp [sumMat]⟩
        · exact ⟨0, zero_mem _, (absurd · c)⟩
      choose x m e using this
      exact ⟨fun c => x c.1.1 ⟨c.1.2, c.2⟩, ⟨mem_sigma.2 fun c => mem_sigma.1 (m c.1) c.2, by simp +contextual [N, funext_iff, e, h]⟩, by simp [s, e o h]⟩
    · rintro ⟨x, ⟨m, z⟩, rfl⟩ j
      split_ifs with c
      exacts [⟨fun c => x ⟨(j, c.1), c.2⟩, mem_sigma.2 fun i => mem_sigma.1 m (j, i), funext fun _ => by simpa [N, s, sumMat, sub_eq_zero] using congrFun z ⟨j, c⟩⟩, trivial]
  have p := rk_exact (s o) (Lin.Sub.sigma a ⊓ ker N); have q := rk_exact N (.sigma a); have r := rk_exact (.pair N (s o)) (.sigma a)
  rw [show Lin.Sub.sigma a ⊓ ker (.pair N (s o)) = .sigma a ⊓ ker N ⊓ ker (s o) by ext; simp [funext_iff, and_assoc]] at r
  rw [e]; linarith

end

variable {τ : Scale} {L Ω K : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}
  {Y : Coordinate W} (R : S.Realises Y) (F : Far W) [Sited K] {n k : ℕ} (u : Fin k → Member) (V : Fin n → Set Lattices.Lat) {θ : ℝ}

theorem definable_value {F : Far W} (m) : F.limit.Definable (F.value Y.toRules · m) :=
  ValuedLimit.IsLim.definable ⟨fun i z => Y.member (far (F.p i) z) m, _, Y.countable, fun _ _ => Y.on _, rfl⟩

variable (S Y) in
abbrev kernel (x : Point F.K K) (z : F.Pt) : K.Sub Unit := x (prodKer S u (F.value Y.toRules z))

variable (S Y) in
def room (x : Point F.K K) (w : Weight F.Pt := F.w) : ℝ := w.pow n fun z => rk (meet (kernel S Y F u x) (F.plane ⁻¹' V ·) z)

variable (S Y) in
abbrev block (z : Fin n → F.Pt) := blockOf (fun y : Fin n × Member => F.value Y.toRules (z y.1) y.2) (fun a : Fin n × Fin k => place S a.2) fun a => (a.1, u a.2)

include R

theorem rk_kernel (x : Point F.K K) (z) : rk (kernel S Y F u x z) = 1 - (1 / 2) ^ k :=
  (x.rk_eq _).trans (rk_prodKer S u (fun _ => R.sites_eq ▸ F.on_member ..) fun _ => F.rk_member ..)

theorem kernel_red (z) : kernel S Y F u red z = univ.sup fun i => red (perm (place S i) (F.value Y.toRules z (u i))) := by
  simpa only [red.map_perm] using! (Skew.red_prodKer (S := S) u ⟨F.value Y.toRules z, fun _ => R.sites_eq ▸ F.on_member .., fun _ => F.rk_member ..⟩).symm

theorem kernel_redMod (p : 0 < θ) (z) : kernel S Y F u (redMod θ) z = univ.sup fun i => redMod θ (perm (place S i) (F.value Y.toRules z (u i))) := by
  refine (eq_of_le_of_rk_le (Finset.sup_le fun i m => (redMod θ).mono (le_sup (f := fun i => perm (place S i) (F.value Y.toRules z (u i))) m)) ?_).symm
  have := rk_map_red_le_test (sumMat _) (.sigma fun i => perm (place S i) (F.value Y.toRules z (u i))) p
  rwa [test_eq_rk, Lax.map_sigma, Lax.map_sigma, ← sup_eq_map_sum, ← sup_eq_map_sum, ← kernel_red R, rk_kernel R, ← rk_kernel R F u (redMod θ) z] at this

theorem exists_test (t : Fin n → Prop) : ∃ (M : Mat _ (Subtype t ⊕ Unit)) (N : Mat _ (Subtype t)) (r : ℝ), ∀ (F : Far W) (u : Fin k → Member) (z : _ → F.Pt),
    (fun j => F.plane (z j) ∈ V j) = t →
    rk (meet (kernel S Y F u red) (F.plane ⁻¹' V ·) z) = r + rk ((red (block S Y F u z)).map M) - rk ((red (block S Y F u z)).map N) ∧
    ∀ θ > 0, rk (meet (kernel S Y F u (redMod θ)) (F.plane ⁻¹' V ·) z) = r + test θ M (block S Y F u z) - test θ N (block S Y F u z) := by
  obtain ⟨M, N, r, h⟩ := exists_rk_inf_sup_eq k t
  refine ⟨M, N, r, ?_⟩
  rintro F u z rfl
  refine ⟨?_, fun θ p => ?_⟩
  · simp only [blockOf, Lax.map_sigma, ← h, meet, kernel_red R]; rfl
  · simp only [test_eq_rk _ _ p, blockOf, Lax.map_sigma, ← h, meet, kernel_redMod R F u p]; rfl

theorem room_scale {f} (h : ∀ {ι : Type} [Finite ι] (e : PointExpr S.const.lin ι n), F.Symmetric Y.toRules f e) {c} (p : 0 < c) :
    room S Y F (u · * .of c c) V red = room S Y F u V red := by
  refine Weight.congr_ae _ ((h (.block (fun a : Fin n × Fin k => place S a.2) fun a => (a.1, u a.2))).scale.mono fun z h => ?_)
  obtain ⟨M, N, r, e⟩ := exists_test R (k := k) V fun j => F.plane (z j) ∈ V j
  replace h : SameReducedTests c (block S Y F u z) (block S Y F (u · * .of c c) z) := by simpa only [PointExpr.value_block] using! h c p
  simp only [(e F _ z rfl).1, h.rk_map_red]

variable {V} (m : ∀ j, MeasurableSet (V j))
include m

theorem tendsto_room {c : ℝ} (p : 0 < c) : Tendsto (fun N : ℕ => room S Y F u V (redMod (c * (1 / (N + 1))))) atTop (𝓝 (room S Y F u V red)) := by
  choose M N r e using exists_test R (k := k) V
  have o (N : ℕ) : 0 < c * (1 / (N + 1)) := by positivity
  have t := tendsto_nhdsWithin_iff (s := Set.Ioi 0).2 ⟨mul_zero c ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c, .of_forall o⟩
  refine (F.isLimit_w.pow n).tendsto_apply (C := 1) (F := fun z => rk (meet (kernel S Y F u red) (F.plane ⁻¹' V ·) fun j => (z · j)))
    (f := fun (N : ℕ) z => rk (meet (kernel S Y F u (redMod (c * (1 / (N + 1))))) (F.plane ⁻¹' V ·) fun j => (z · j))) (fun a => ?_)
    (fun _ _ => (abs_of_nonneg (rk_nonneg _)).trans_le (rk_le_one _)) fun z => ?_
  all_goals simp only [fun z => (e _ F u z rfl).1, fun z N => (e _ F u z rfl).2 _ (o N)]
  · have d : F.limit.Definable fun z : F.I → Fin n → G × Motives.Qbar => block S Y F u fun j => (z · j) :=
      .sigma fun a => ((definable_value (Y := Y) (u a.2)).comp fun _ (z : Fin n → G × Motives.Qbar) => z a.1).perm _
    have i : Measurable fun (z : F.I → Fin n → G × Motives.Qbar) j => F.plane (z · j) ∈ V j := measurable_pi_iff.2 fun j =>
      (measurable_mem.2 (m j)).comp (F.measurable_plane.comp (Loeb.measurable_map F.𝒰 fun _ (z : Fin n → G × Motives.Qbar) => z j))
    exact measurable_pick (fun t => ((d.measurable_test (M t) (o a)).const_add (r t)).fun_sub (d.measurable_test (N t) (o a))) i
  · exact (((tendsto_test_zero _ _).const_add _).sub (tendsto_test_zero _ _)).comp t

theorem exists_fixed {s} (h : FixedOn Y.toRules s) (pos : 0 < k) {a b ε : ℝ} (p : 0 < a) (q : 0 < b) (e : 0 < ε) : ∃ ν : Weight G, ν.IsMean ∧ ν.IsFinite ∧
    ∀ F ∈ s, ∀ θ ∈ Set.Icc a b, ∀ j, Matches (kernel S Y F u (redMod θ)) F.w (ν.map fun g _ => (g, 0)) (F.plane ⁻¹' V j) ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (b / a * 2)
  obtain ⟨ν, _, _, h⟩ := h u (fun j => (V j).indicator 1) (fun j => measurable_one.indicator (m j)) (fun _ => (Bdd.const 1).indicator _) q d
  refine ⟨ν, ‹_›, ‹_›, fun F mem θ i j C => le_trans (b := b / a * (δ + δ)) ?_ (by linarith)⟩
  have o := p.trans_le i.1; have : Nonempty (Fin k) := ⟨0, pos⟩
  obtain ⟨X, x⟩ := Fixed.exists_deeper F Y.toRules (.refl _) (place S) u (C.comap (sumMat _)) o i.2
  obtain ⟨X', x'⟩ := Fixed.exists_deeper F Y.toRules (.refl _) (place S) u (ker (sumMat _)) o i.2
  have eq (z) : (F.plane ⁻¹' V j).indicator 1 z * exc C (kernel S Y F u (redMod θ) z) =
      b / θ * ((V j).indicator 1 (F.plane z) * F.testOf Y.toRules (place S) u X z - (V j).indicator 1 (F.plane z) * F.testOf Y.toRules (place S) u X' z) := by
    rw [kernel_redMod R F u o, excess_sup_eq_sub₃, ← Lax.map_sigma]
    exact (congrArg ((V j).indicator 1 (F.plane z) * ·) (congrArg₂ (· - ·) (x z) (x' z))).trans (by simp; ring)
  have plane (g : G) : F.plane (fun _ => (g, 0)) = g := tendsto_const_nhds.limUnder_eq
  simp only [eq, Weight.const_mul, Weight.map_sub, Weight.map_apply, plane]
  grw [← mul_sub, abs_mul, sub_sub_sub_comm, abs_sub, h F mem, h F mem, abs_of_pos (div_pos q o), ← i.1]

variable {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [H : Q.HasMembers Y]

omit R m in
theorem exists_taylor {κ : Type} [Finite κ] (M : Mat _ κ) (g : Fin n → G) (p : 0 < θ) :
    ∃ r, ∀ (F : Far W) c, F.HasUnit Q c → test (c * θ) M (block S Y F u fun j _ => (g j, 0)) = r := by
  have key (g : G) (m : Member) (p : RayPrime) : Y.member (far p (g, 0)) m = Y.fn (Anchor.mirror g) m.mirror p.frob := by
    rw [← Square.HasMembers.mirror_fn Y _ _ Q, RayPrime.frob, Square.HasMembers.mirror_fn_position Y _ _ Q]; simp [far_zero]
  let A (t) := Lin.Sub.sigma fun a : Fin n × Fin k => perm (place S a.2) (Y.fn (Anchor.mirror (g a.1)) (u a.2).mirror t)
  have a : Q.IsFn Θ.field A := .sigma fun _ => (H.isFn ..).toIsFn.perm _
  refine ⟨Q.taylor θ 0 A fun _ => ker M, fun F c h => ?_⟩
  have := h.excMod_eq (ξ := 0) (σ := fun i => (F.p i).frob) (Legs.isGaloisExt_self _) a (.const (X := ker M) (by in_class)) (by simp) (mul_pos h.pos p)
  simp only [A, ← key, mul_div_cancel_left₀ _ h.pos.ne'] at this
  refine .trans (tendsto_nhds_unique ?_ (h.tendsto_reductionRankModulo _ _ p)) this
  simpa only [ValuedLimit.lim_sigma, ValuedLimit.lim_perm] using!
    h.tendsto_test (fun i => Lin.Sub.sigma fun a : Fin n × Fin k => perm (place S a.2) (Y.member (far (F.p i) (g a.1, 0)) (u a.2))) M p

theorem room_eq {s} (h : FixedOn Y.toRules s) (pos : 0 < k) {F F' : Far W} {c c'} (a : F ∈ s) (a' : F' ∈ s) (b : F.HasUnit Q c) (b' : F'.HasUnit Q c') :
    room S Y F u V red = room S Y F' u V red := by
  refine tendsto_nhds_unique (tendsto_room R F u m b.pos) ((tendsto_room R F' u m b'.pos).congr fun N => eq_of_forall_dist_le fun ε e => ?_)
  have p : (0 : ℝ) < 1 / (N + 1) := Nat.one_div_pos_of_nat
  generalize (1 / (N + 1) : ℝ) = θ at p
  have o := mul_pos b.pos p; have o' := mul_pos b'.pos p
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) n
  obtain ⟨ν, _, _, h⟩ := exists_fixed R u m h pos (lt_min o o') (lt_max_of_lt_left (c := c' * θ) o) d
  replace h (F) (a : F ∈ s) (t) (i : t ∈ Set.uIcc (c * θ) (c' * θ)) :
      dist (room S Y F u V (redMod t)) (room S Y F u V (redMod t) (ν.map fun g _ => (g, 0))) ≤ ε / 2 := by
    simpa only [top_inf_eq] using! (abs_meet_sub_le (h F a t i) ⊤).trans small.le
  refine (dist_triangle_right ..).trans ((add_le_add (h F' a' _ ⟨min_le_right .., le_max_right ..⟩) ?_).trans_eq (add_halves ε))
  convert h F a _ ⟨min_le_left .., le_max_left ..⟩ using 2
  have plane (F : Far W) (g : G) : F.plane (fun _ => (g, 0)) = g := tendsto_const_nhds.limUnder_eq
  simp only [room, pow_map]; congr 1; ext g
  obtain ⟨M, N, r, e⟩ := exists_test R (k := k) V fun j => ↑(g j) ∈ V j
  obtain ⟨⟨_, x⟩, _, y⟩ := And.intro (exists_taylor (S := S) (Y := Y) (Q := Q) u M g p) (exists_taylor (S := S) (Y := Y) (Q := Q) u N g p)
  exact ((e F' u (fun j _ => (g j, 0)) (by simp only [plane])).2 _ o').trans <| .trans (by rw [x _ _ b, x _ _ b', y _ _ b, y _ _ b'])
    ((e F u (fun j _ => (g j, 0)) (by simp only [plane])).2 _ o).symm

end RankTwoForms.Points.Separate
