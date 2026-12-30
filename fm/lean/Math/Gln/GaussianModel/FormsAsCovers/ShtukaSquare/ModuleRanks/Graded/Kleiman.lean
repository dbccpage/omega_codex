import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.DirectImages
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.TranslateSum
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Hypotheses

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {Ω H : Type} [Group H] [Fintype Ω]
variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M} [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 1600000

variable (M) in
abbrev actsOf (ι : H →* 𝔾) : M.X.Acts H :=
  ⟨(M.acts.hom <| ι ·), fun s => by rw [map_one, M.acts.one], fun _ _ s => by rw [map_mul, M.acts.mul], (M.acts.const <| ι ·), (M.acts.above <| ι ·)⟩

def MultiplesLengthLe (𝔞 𝔟 : Gens (𝕊).R) (𝓓 : Set (ℝ × ℝ)) (e : ℝ≥0∞) : Prop :=
  ∀ A ⊆ mult 𝕊 𝔞, A.Countable → ∀ᶠ j in fast, ∀ D ∈ 𝓓, (𝕊).space₂.excess (gens (moved (fastSubsequence j) A)) 𝔟 D ≤ e

structure IsSolid (𝔞 : Gens (𝕊).R) : Prop extends Spans 𝕊 𝔞 where
  drifts : MultiplesLengthLe 𝔞 𝔞 .univ 0

theorem Spans.solid {𝔞 : Gens (𝕊).R} (h : Spans 𝕊 𝔞) (k : Stays 𝔞) : IsSolid 𝔞 := ⟨h, fun _ sub count => (fastSubsequence_mult sub count k).mono fun _ z D _ => (z D).le⟩

theorem IsSolid.eventually_excess_moved_le {𝔞 : Gens (𝕊).R} {A} (h : IsSolid 𝔞) (sub : A ⊆ mult 𝕊 𝔞) (fin : A.Finite) :
    ∀ᶠ j in fast, ∀ D, (𝕊).space₂.excess 𝔞 (gens (moved (fastSubsequence j) A)) (deg D) ≤ (𝕊).space₂.excess 𝔞 (gens A) (deg D) :=
  excess_subsequence_le ((h.drifts A sub fin.countable).mono fun _ z D => nonpos_iff_eq_zero.1 (z D trivial)) h.subset sub fin

structure DirectImageDegrees.IsTight (a : DirectImageDegrees Q mem) (w : ℚ) (𝔞 𝔟 𝔠 : Gens (𝕊).R) (e : ℝ≥0∞) : Prop where
  subset : 𝔞 ⊆ all (𝕊).sec
  off : ∀ p ∈ 𝔞, Lies (Set.range spare)ᶜ p.2
  low : ∀ p ∈ 𝔞, cond a.y p.1.2 p.1.1 ≤ w
  le : mult 𝕊 𝔞 ⊆ mult 𝕊 𝔠
  rel : IsSolid 𝔟
  top : IsSolid 𝔠
  near : MultiplesLengthLe 𝔞 (𝔞 ∪ 𝔟) (a.D '' a.𝓣) e

theorem eventually_fastSubsequence {y ν τ t 𝓢 Φ Z} (h : IsDirect Q mem y ν τ 𝓢 Φ) (le : t ≤ τ) (sub : Z ⊆ 𝓢.all) (count : Z.Countable) : ∀ᶠ j in fast, ∃ k ∈ consts M.X.Lim, ∀ A ⊆ Z, ∀ B ⊆ Z, ∀ T,
    (𝕐).G (idealInDegree 𝕐 (moved (fastSubsequence j) (img y Φ t A)) T) (idealInDegree 𝕐 (moved (k * ·) (img y Φ t B)) T) ≤
      .ofReal (ν / M.X.tower.v) * (𝕊).space₂.excess (gens (moved (fastSubsequence j) A)) (gens B) (deg (both y t T)) ∧
    (𝕐).G (idealInDegree 𝕐 (moved (k * ·) (img y Φ t B)) T) (idealInDegree 𝕐 (moved (fastSubsequence j) (img y Φ t A)) T) ≤
      .ofReal (ν / M.X.tower.v) * (𝕊).space₂.excess (gens B) (gens (moved (fastSubsequence j) A)) (deg (both y t T)) := by
  filter_upwards [h.fastSubsequence sub count, (eventually_countable_ball count).2 fun p m => fastSubsequence_mem (D := p.1) (Graded.mem_of_le h.le (sub m))] with j conj secs
  obtain ⟨Φ', h', same⟩ := h.extend (𝔞 := moved (fastSubsequence j) Z) (Set.image_subset_iff.2 secs) (count.image _)
  have new := (Set.subset_union_right.trans Set.subset_union_left).trans (Graded.subset_closure (F := 𝓢.all ∪ moved (fastSubsequence j) Z ∪ onto Q mem (!y) (sections M.X.Lim).all))
  obtain ⟨k, conj⟩ := conj _ _ h' new
  obtain ⟨g, e⟩ := exists_move_eq odd (k t)⁻¹.1.1
  refine ⟨od (k t)⁻¹.1.1, Set.mem_of_eq_of_mem e (CField.smul_const g (k t)⁻¹.1.2), fun A a B b T => ?_⟩
  have eA : idealInDegree 𝕐 (moved (fastSubsequence j) (img y Φ t A)) T = (idealInDegree 𝕐 (img y Φ' t (moved (fastSubsequence j) A)) T).map ((𝕐).act (od (k t)⁻¹.1.1)) := by
    have := (conj_img (t := t) (y := y) (k := k) (A := A) (Φ := fun a b f => fastSubsequence j (Φ a b f)) (Φ' := fun a b f => Φ' a b (fastSubsequence j f)) fun _ _ _ m => conj (a m)).2 T
    simp only [img, moved, Set.image_image, Prod.map, id] at this ⊢
    refine .trans ?_ (congrArg _ this.symm)
    refine .trans ?_ ((𝕐).times_mul ..)
    rw [← map_mul, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one, map_one, Space.times_one]
  have eB : img y Φ t B = img y Φ' t B := Set.image_congr fun p m => congrArg _ (same _ _ _ (Graded.mem_sub (sub (b m)) _)).symm
  rw [eA, eB, idealInDegree_moved_mul]
  exact ⟨(Gauge.map_le ..).trans (excess_idealInDegree_image h' le ((Set.image_mono a).trans new) (fun _ m => Graded.subset_closure (.inl (.inl (sub (b m))))) T).le,
    (Gauge.map_le ..).trans (excess_idealInDegree_image h' le (fun _ m => Graded.subset_closure (.inl (.inl (sub (b m))))) ((Set.image_mono a).trans new) T).le⟩

theorem exists_turned {y ν τ 𝓢 Φ} (h : IsDirect Q mem y ν τ 𝓢 Φ) (g : 𝔾) : ∃ 𝓢' Φ', IsDirect Q mem y ν τ 𝓢' Φ' ∧ moved (turn Q mem (g, g)) 𝓢.all ⊆ 𝓢'.all ∧
    ∀ t A, img y Φ' t (moved (turn Q mem (g, g)) A) = moved (shift M g) (img y Φ t A) := by
  refine ⟨𝓢.comap (.id _) (turn Q mem (g, g)).symm.toRingHom, fun a b f => shift M g (Φ a b ((turn Q mem (g, g)).symm f)), h.map (fun _ => (g, g)) (Graded.le_iff.2 fun p m => ?_)
    fun a b f m => ⟨_, m, (termwise_const ..).trans ((turn_eq ..).symm.trans (RingEquiv.apply_symm_apply ..)), by cases y <;> exact termwise_const ..⟩,
    Set.image_subset_iff.2 fun p m => Set.mem_of_eq_of_mem (s := (𝓢.sec p.1 : Set (𝕊).R)) ((turn Q mem (g, g)).symm_apply_apply p.2) m, fun t A => ?_⟩
  · have := turn_mem (D := deg p.1) (f := (turn Q mem (g, g)).symm p.2) (g, g) (Graded.mem_of_le h.le m)
    rwa [RingEquiv.apply_symm_apply] at this
  · simp only [img, moved, Set.image_image, Prod.map, id, RingEquiv.symm_apply_apply]

theorem excess_turn (g) {𝔞 : Gens (𝕊).R} {A} (h : 𝔞 ⊆ all (𝕊).sec) (k : A ⊆ (𝕊).graded.all) (D) :
    (𝕊).space₂.excess (𝔞.map (turn Q mem g)) (gens (moved (turn Q mem g) A)) D = (𝕊).space₂.excess 𝔞 (gens A) D := by
  rw [← (turn_respects g).excess h (gens_subset k)]; simp only [Gens.map, gens, Set.image_image]; rfl

theorem Spans.turn {𝔞 : Gens (𝕊).R} (h : Spans 𝕊 𝔞) (g) : Spans 𝕊 (𝔞.map (turn Q mem g)) := ⟨(turn_respects g).subset h.1, fun D => nonpos_iff_eq_zero.1 <|
  ((𝕊).space₂.excess_mono subset_rfl (Set.image_mono (turn_mult g subset_rfl))).trans ((excess_turn g h.1 (mult_subset h.1) D).trans (h.2 D)).le⟩

theorem mult_turn (g) (𝔞 : Gens (𝕊).R) : mult 𝕊 (𝔞.map (turn Q mem g)) ⊆ moved (turn Q mem g) (mult 𝕊 𝔞) := fun p m => by
  refine ⟨(p.1, turn Q mem g⁻¹ p.2), mult_mono ?_ (turn_mult g⁻¹ subset_rfl ⟨p, m, rfl⟩), Prod.ext rfl (by rw [map_inv]; exact RingEquiv.apply_symm_apply ..)⟩
  rw [Gens.map_map, ← map_mul, inv_mul_cancel, map_one]; exact Set.image_subset_iff.2 fun _ => id

theorem MultiplesLengthLe.turn {𝔞 𝔟 : Gens (𝕊).R} {𝓓 e} (h : MultiplesLengthLe 𝔞 𝔟 𝓓 e) (a : 𝔞 ⊆ all (𝕊).sec) (b : 𝔟 ⊆ all (𝕊).sec) (g) :
    MultiplesLengthLe (𝔞.map (turn Q mem g)) (𝔟.map (turn Q mem g)) 𝓓 e := fun A inside count => by
  obtain ⟨A, sub, rfl⟩ := Set.subset_image_iff.1 (inside.trans (mult_turn g 𝔞))
  replace count := Set.countable_of_injective_of_countable_image (Function.injective_id.prodMap (Layer.turn Q mem g).injective).injOn count
  filter_upwards [h A sub count, (eventually_countable_ball count).2 fun p m => fastSubsequence_mem (D := p.1) (mult_subset a (sub m)),
    (eventually_countable_ball count).2 fun p _ => jump_map (fun _ => Q.hom g) fun _ => p.2] with j le secs e D m
  refine le_of_eq_of_le (.trans (congrArg (fun A => (𝕊).space₂.excess (gens A) _ D) (?_ : _ = moved (Layer.turn Q mem g) (moved (fastSubsequence j) A))) ?_) (le D m)
  · simp only [Set.image_image]
    exact Set.image_congr fun p m => congrArg (Prod.mk p.1) ((congrArg _ (turn_eq g p.2)).trans ((e p m).trans ((termwise_const ..).trans (turn_eq g _).symm)))
  · rw [← (turn_respects g).excess (gens_subset (A := moved (fastSubsequence j) A) (Set.image_subset_iff.2 secs)) b]; simp only [Gens.map, gens, Set.image_image]; rfl

theorem IsSolid.turn {𝔞 : Gens (𝕊).R} (h : IsSolid 𝔞) (g) : IsSolid (𝔞.map (turn Q mem g)) := ⟨h.1.turn g, h.2.turn h.subset h.subset g⟩

theorem DirectImageDegrees.IsTight.turn {a : DirectImageDegrees Q mem} {w 𝔞 𝔟 𝔠 e} (h : a.IsTight w 𝔞 𝔟 𝔠 e) (g) : a.IsTight w (𝔞.map (turn Q mem g)) (𝔟.map (turn Q mem g)) (𝔠.map (turn Q mem g)) e :=
  ⟨(turn_respects g).subset h.subset, Set.forall_mem_image.2 fun p m => (h.off p m).of fun c e => (turn_copy g c p.2).symm.trans (congrArg (Layer.turn Q mem g) e), Set.forall_mem_image.2 h.low,
    (mult_turn g 𝔞).trans (turn_mult g h.le), h.rel.turn g, h.top.turn g, by rw [← Gens.map_union]; exact h.near.turn h.subset (Set.union_subset h.subset h.rel.subset) g⟩

theorem DirectImageDegrees.kleiman (ι : H →* 𝔾) {C : ℝ} (hom : letI := Formula.sequences M ι; M.X.geometry.Uniform (ℕ → H) C) (a : DirectImageDegrees Q mem) {w₀ T₀ : ℚ} (pw : 0 ≤ w₀) (lt : w₀ < a.w)
    (lt₀ : a.w < T₀) (room : ∀ T ∈ a.𝓣, a.w < T ∧ C * (T₀ - a.w) < T - a.w) {𝔞 𝔟 𝔠 : Ω → Gens (𝕊).R} {e : Ω → ℝ≥0∞} (h : ∀ ω, a.IsTight w₀ (𝔞 ω) (𝔟 ω) (𝔠 ω) (e ω))
    {r : ℝ} (pr : 0 < r) (count : ∑ ω, (𝕊).space₂.excess (𝔞 ω) (𝔟 ω) (a.D T₀) ≤ .ofReal (r * (T₀ - a.w) ^ (𝕊).d)) {ε : ℝ≥0∞} (pε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → H), let F (𝔞 : Ω → Gens (𝕊).R) (x : I × Ω) := (𝔞 x.2).map (turn Q mem (ι (g x.1), ι (g x.1)))
      a.NearlyGeneratedBy (F 𝔞) (F 𝔟) (F 𝔠) (Fintype.card I * .ofReal (r * a.ν / (𝕊).vol)) (Fintype.card I * (a.c * ∑ ω, e ω + ε)) := by
  let _ := actsOf M ι
  have pv := M.X.tower.v_pos
  obtain ⟨η, pη, tiny⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 4 * Fintype.card Ω * a.c + 2 * .ofReal (r * a.ν / (𝕊).vol) + 2) (by finiteness) pε.ne'
  have pη' := ENNReal.coe_pos.2 pη
  obtain ⟨δ, pδ, low, fits⟩ : ∃ δ : ℚ, 0 < δ ∧ (w₀ : ℝ) ≤ a.w - δ - δ ∧ ∀ T ∈ a.𝓣, C * (T₀ - (a.w - δ - δ)) < T - (a.w - δ - δ) ∧ Narrow 𝕐 (T - (a.w - δ)) δ η ∧ Narrow 𝕐 (T - a.w) δ η := by
    suffices ∀ᶠ δ : ℝ in 𝓝 0, (w₀ : ℝ) ≤ a.w - δ - δ ∧ ∀ T ∈ a.𝓣, C * (T₀ - (a.w - δ - δ)) < T - (a.w - δ - δ) ∧ Narrow 𝕐 (T - (a.w - δ)) δ η ∧ Narrow 𝕐 (T - a.w) δ η from
      ((Rat.continuous_coe_real.tendsto' 0 0 Rat.cast_zero).eventually this).exists_gt
    exact ((Continuous.tendsto (by fun_prop) _).eventually_const_le (by simpa)).and <| a.𝓣.eventually_all.2 fun T m =>
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using (room T m).2)).and <|
      ((Continuous.tendsto' (f := fun δ : ℝ => (T - (a.w - δ), δ)) (by fun_prop) 0 _ (by simp)).eventually (eventually_narrow M.X (T - a.w) pη')).and
        ((Continuous.tendsto (f := fun δ : ℝ => ((T : ℝ) - a.w, δ)) (by fun_prop) 0).eventually (eventually_narrow M.X (T - a.w) pη'))
  obtain ⟨w, ew⟩ : ∃ w, a.w = w + δ + δ := ⟨a.w - δ - δ, by ring⟩
  have cast : (a.w : ℝ) - δ - δ = w := by rw [ew]; push_cast; ring
  rw [cast] at low fits
  have up {T} (l : a.w < T) : (w : ℝ) < T := Rat.cast_lt.2 (by linarith)
  choose B mB cB zB using fun ω => (h ω).rel.exists_dense
  choose C' mC cC zC using fun ω => (h ω).top.exists_dense
  have zA (ω T) (m : T ∈ a.𝓣) : (𝕊).space₂.excess (𝔞 ω) (gens {f ∈ mult 𝕊 (𝔞 ω) | second a.y f.1 = w}) (a.D T) = 0 := excess_eq_zero_iff.2 fun p k => by
    by_cases z : 0 < (a.D T - p.1).1 ∧ 0 < (a.D T - p.1).2; swap; simp [im, Γ_eq_bot Q mem z]
    have le := ((h ω).low p k).trans low
    rw [DirectImageDegrees.D] at z ⊢; generalize a.y = y at z le ⊢; cases y
    · obtain ⟨b, b₁, b₂⟩ := exists_rat_btwn (sub_pos.1 z.2)
      exact raise k ((h ω).off p k) (w := (w, b)) ⟨le, b₁.le⟩ (up (room T m).1) b₂ fun _ m => ⟨m.1, congrArg Prod.fst m.2⟩
    · obtain ⟨b, b₁, b₂⟩ := exists_rat_btwn (sub_pos.1 z.1)
      exact raise k ((h ω).off p k) (w := (b, w)) ⟨b₁.le, le⟩ b₂ (up (room T m).1) fun _ m => ⟨m.1, congrArg Prod.snd m.2⟩
  obtain ⟨θ, pθ, slack⟩ : ∃ θ > (0 : ℝ≥0), .ofReal (r * (T₀ - a.w) ^ (𝕊).d) + θ * (Fintype.card Ω : ℝ≥0∞) < .ofReal (r * (T₀ - w) ^ (𝕊).d) := by
    simp only [← lt_tsub_iff_left]
    have p := sub_pos.2 (up lt₀)
    refine ENNReal.exists_nnreal_pos_mul_lt (by simp) (tsub_pos_of_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (sub_lt_sub_left (Rat.cast_lt.2 (by linarith)) _) (sub_nonneg.2 (Rat.cast_le.2 lt₀.le)) (NeZero.ne _)) pr))).ne'
  obtain ⟨F, near⟩ := (eventually_all.2 fun ω => (eventually_finset (h ω).rel.subset (zB ω (both a.y a.t T₀)) (ENNReal.coe_pos.2 pθ)).and <| a.𝓣.eventually_all.2 fun T m =>
    (eventually_finset (h ω).subset (zA ω T m) pη').and (eventually_finset (h ω).rel.subset (zB ω (both a.y a.t T)) pη')).exists
  let A (ω) := {f ∈ mult 𝕊 (𝔞 ω) | second a.y f.1 = w} ∩ F
  have fin (Z : Set ((ℚ × ℚ) × (𝕊).R)) (F : Finset ((ℚ × ℚ) × (𝕊).R)) : (Z ∩ F).Finite := F.finite_toSet.inter_of_right _
  have mA (ω) : A ω ⊆ mult 𝕊 (𝔞 ω) := fun _ m => m.1.1
  have cZ (ω) := ((fin _ F : (A ω).Finite).countable.union (cB ω)).union (cC ω)
  obtain ⟨Φ, 𝓢, direct, sub⟩ := a.exists_direct (Set.iUnion_subset fun ω => Set.union_subset (Set.union_subset ((mA ω).trans (mult_subset (h ω).subset))
    ((mB ω).trans (mult_subset (h ω).rel.subset))) ((mC ω).trans (mult_subset (h ω).top.subset))) (Set.countable_iUnion cZ)
  rw [Set.iUnion_subset_iff] at sub
  have pν : 0 < a.ν := direct.comes.pos
  have sA (ω) : A ω ⊆ A ω ∪ B ω ∪ C' ω := fun _ m => .inl (.inl m)
  have sB (ω) (F : Finset ((ℚ × ℚ) × (𝕊).R)) : B ω ∩ F ⊆ A ω ∪ B ω ∪ C' ω := fun _ m => .inl (.inr m.1)
  have sC (ω) (F : Finset ((ℚ × ℚ) × (𝕊).R)) : C' ω ∩ F ⊆ A ω ∪ B ω ∪ C' ω := fun _ m => .inr m.1
  obtain ⟨I, _, _, g, cert⟩ := exists_certificate_kleiman (M.X.symmetric H).1 (M.X.symmetric H).2 (C := C) hom (sub_pos.2 (up lt₀)) (𝓣 := a.𝓣) (fun T m => (fits T m).1.le)
    (A := fun ω => img a.y Φ a.t (A ω)) (B := fun ω => img a.y Φ a.t (B ω ∩ F)) (r := r * a.ν / (𝕊).vol) rfl (fun _ => (fin ..).image _) (fun _ => (fin ..).image _)
    (fun ω p m => have e : p.1 = w := m.elim fun _ k => k.2 ▸ k.1.1.2; ⟨e, e ▸ img_mem direct ((sA ω).trans (sub ω)) p m⟩) (fun ω => img_mem direct ((sB ω F).trans (sub ω))) (by
      simp only [fun ω => excess_idealInDegree_image direct a.le ((sA ω).trans (sub ω)) ((sB ω F).trans (sub ω)), ← Finset.mul_sum]
      rw [M.X.len_Γ (sub_pos.2 (up lt₀)), show r * a.ν / (𝕊).vol * (M.X.tower.v * ((T₀ : ℝ) - w) ^ ((2 * frank n - 2) * Fintype.card Unit)) =
        a.ν / M.X.tower.v * (r * (T₀ - w) ^ (2 * frank n - 2)) by rw [show (𝕊).vol = M.X.tower.v * M.X.tower.v from rfl, Fintype.card_unit, mul_one]; field_simp, ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top (lt_of_le_of_lt ?_ slack)
      refine (Finset.sum_le_sum fun ω _ => (excess_le_of_left_eq_zero (excess_gens_eq_zero_of_subset_mult (mA ω) _)).trans ((excess_triangle₂ ..).trans (add_le_add le_rfl (near ω).1))).trans ?_
      rw [Finset.sum_add_distrib]; exact add_le_add count (by simp [mul_comm])) (NNReal.coe_pos.2 pη)
  obtain ⟨𝓤, ζ, pζ, single⟩ := Cert.single M.X (g := fun x : I × Ω => g x.1) (δ := δ) (ζ := η) cert (pw.trans (Rat.cast_le.1 low)) pδ
    (fun T m => by simpa only [ew, Rat.cast_add, add_sub_cancel_right] using (fits T m).2) pη'
  obtain ⟨F', deep, top⟩ := ((eventually_ge_atTop F).and (eventually_all.2 fun ω => 𝓤.eventually_all.2 fun T _ =>
    eventually_finset (h ω).top.subset (zC ω (both a.y a.t T)) (ENNReal.div_pos pζ.ne' (b := a.c) ENNReal.ofReal_ne_top))).exists
  obtain ⟨m, cert⟩ := (single (fun x => img a.y Φ a.t (A x.2)) (fun x => img a.y Φ a.t (B x.2 ∩ F)) (fun x => img a.y Φ a.t (C' x.2 ∩ F')) (fun x => a.c * (e x.2 + (η + η)))
    (fun _ => a.c * η) (by
      have this {Z : Ω → Set _} {F : Finset ((ℚ × ℚ) × (𝕊).R)} (l : ∀ ω, Z ω ∩ F ⊆ A ω ∪ B ω ∪ C' ω) (x : I × Ω) :=
        And.intro ((fin (Z x.2) F).image fun p => (second a.y p.1, Φ (both a.y a.t 0 - p.1) (both a.y a.t 0) p.2)) (img_mem (t := a.t) direct ((l x.2).trans (sub _)))
      simp only [List.forall_mem_cons]; exact ⟨this sA, this (sB · F), this sA, this (sB · F), this (sC · F'), by simp⟩) fun ⟨_, ω⟩ => by
      filter_upwards [eventually_fastSubsequence direct a.le (sub ω) (cZ ω), (h ω).near _ (mA ω) (fin ..).countable,
        (h ω).rel.eventually_excess_moved_le (Set.inter_subset_left.trans (mB ω)) (fin _ F),
        (h ω).top.eventually_excess_moved_le (Set.inter_subset_left.trans (mC ω)) (fin _ F')] with j ⟨k, const, le⟩ small x y
      exact ⟨k, const, fun T m => (le _ (sA ω) _ (Set.union_subset (sA ω) (sB ω F)) T).1.trans' (by simp only [img, Set.image_union]; rfl) |>.trans <| mul_le_mul_right
          (((excess_triangle₂ ..).trans (add_le_add (small _ ⟨T, m, rfl⟩) (by rw [gens, Set.image_union]; exact (excess_union_le₂ ..).trans (add_le_add ((near ω).2 T m).1 ((near ω).2 T m).2))))) _,
        fun T m => (le _ (sB ω F) _ (sB ω F) T).2.trans (mul_le_mul_right ((excess_le_of_left_eq_zero (excess_gens_eq_zero_of_subset_mult (Set.inter_subset_left.trans (mB ω)) _)).trans ((x _).trans ((near ω).2 T m).2)) _),
        fun T m => (le _ (sC ω F') _ (sA ω) T).2.trans <|
          (mul_le_mul_right ((excess_le_of_left_eq_zero (excess_gens_eq_zero_of_subset_mult ((mA ω).trans (h ω).le) _)).trans ((y _).trans (top ω T m))) _).trans ENNReal.mul_div_le⟩).exists
  choose 𝓢' Φ' direct' sub' eq using fun x : I × Ω => exists_turned direct (ι (g x.1 m))
  let φ (x : I × Ω) := turn Q mem (ι (g x.1 m), ι (g x.1 m))
  have holds := DirectImageDegrees.holds_of_each (a := a) (A := fun x => moved (φ x) (A x.2)) (B := fun x => moved (φ x) (B x.2 ∩ F)) (C := fun x => moved (φ x) (C' x.2 ∩ F')) direct'
    (fun x => by simp only [← Set.image_union]; exact (Set.image_mono ((Set.union_subset (Set.union_subset (sA _) (sB _ F)) (sC _ F')).trans (sub _))).trans (sub' x))
    (fun x => by simp only [← Set.image_union]; exact (((fin ..).union (fin ..)).union (fin ..)).countable.image _) (by simp only [DirectImageDegrees.At, φ, eq, ew]; exact cert)
  refine ⟨I, ‹_›, ‹_›, (g · m), (holds.nearlyGeneratedBy_of_gap_le (η := ∑ _ : I × Ω, η) id (fun x => (spans_of (h _).subset (h _).off).turn _) (fun x => (h _).rel.1.turn _)
    (fun x => turn_mult _ (Set.inter_subset_left.trans (mB _))) (fun x => turn_mult _ (Set.inter_subset_left.trans (mC _))) fun T mT => gap_id.trans_le <|
      Finset.sum_le_sum fun x _ => ((𝕊).space₂.excess_mono subset_rfl Set.subset_union_left).trans <|
        (excess_turn _ (h _).subset ((mA _).trans (mult_subset (h _).subset)) _).trans_le ((near _).2 T mT).1).mono le_rfl ?_⟩
  have one : (η : ℝ≥0∞) ≤ Fintype.card I * η := le_mul_of_one_le_left' (Nat.one_le_cast.2 Fintype.card_pos)
  refine (add_le_add le_rfl (add_le_add (add_le_add le_rfl one) le_rfl)).trans (le_trans (le_of_eq ?_) (mul_le_mul_right (add_le_add le_rfl tiny.le) _))
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_coe_nnreal, Fintype.card_prod, Nat.cast_mul]
  ring

end FormsAsCovers.Blur.ModuleRanks.Layer
