import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.SubsequentialLimits
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.PresentedSheaves
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ShtukaSquare
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.Equations

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open Gens (all)
open scoped ENNReal NNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

def deg : ℚ × ℚ →+ ℝ × ℝ := ((Rat.castHom ℝ).prodMap (Rat.castHom ℝ)).toAddMonoidHom

theorem deg_apply (D : ℚ × ℚ) : deg D = ((D.1 : ℝ), (D.2 : ℝ)) := rfl

abbrev gens {R : Type} (A : Set ((ℚ × ℚ) × R)) : Gens R := Prod.map deg id '' A

def spare : Site ↪ Site := odd.trans (odd.trans odd)

theorem lies_ev {R : Type} [OpField R] (s : R) {Z : Set Site} (h : Z ⊆ .range odd) : Lies Zᶜ (ev s) :=
  (lies_move even (Nominal.lies s)).mono (by rintro _ ⟨a, -, rfl⟩ m; obtain ⟨b, e⟩ := h m; exact FormsAsCovers.Blur.True.even_ne_odd _ _ e.symm)

theorem lies_times {R : Type} [OpField R] {x y : R} {Z : Set Site} (a : Lies Z x) (b : Lies Z y) : Lies Z (x * y) :=
  (lies_prod.2 ⟨a, b⟩).of fun g e => (smul_mul' g x y).trans (congrArg (fun p : R × R => p.1 * p.2) e)

theorem spare_subset : Set.range spare ⊆ .range odd := Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩

section
variable (S : Square L n) {𝔞 𝔟 𝔠 : Gens S.R} {A B : Set ((ℚ × ℚ) × S.R)} {D : ℝ × ℝ} {ε : ℝ≥0∞}

def mult (𝔞 : Gens S.R) : Set ((ℚ × ℚ) × S.R) := {f | Lies (Set.range spare)ᶜ f.2 ∧ ∃ p ∈ 𝔞, ∃ s ∈ S.sec (deg f.1 - p.1), p.2 * s = f.2}

structure Spans (𝔞 : Gens S.R) : Prop where
  subset : 𝔞 ⊆ all S.sec
  zero (D : ℝ × ℝ) : S.space₂.excess 𝔞 (gens (mult S 𝔞)) D = 0

variable {S}

theorem excess_triangle₂ (𝔞 𝔟 𝔠 : Gens S.R) (D) : S.space₂.excess 𝔞 𝔠 D ≤ S.space₂.excess 𝔞 𝔟 D + S.space₂.excess 𝔟 𝔠 D := S.G.triangle ..

theorem excess_le_of_left_eq_zero (h : S.space₂.excess 𝔞 𝔟 D = 0) : S.space₂.excess 𝔞 𝔠 D ≤ S.space₂.excess 𝔟 𝔠 D := by simpa [h] using excess_triangle₂ 𝔞 𝔟 𝔠 D
theorem excess_le_of_right_eq_zero (h : S.space₂.excess 𝔟 𝔠 D = 0) : S.space₂.excess 𝔞 𝔠 D ≤ S.space₂.excess 𝔞 𝔟 D := by simpa [h] using excess_triangle₂ 𝔞 𝔟 𝔠 D

theorem excess_union_le₂ (𝔞 𝔞' 𝔟 𝔟' : Gens S.R) (D) : S.space₂.excess (𝔞 ∪ 𝔞') (𝔟 ∪ 𝔟') D ≤ S.space₂.excess 𝔞 𝔟 D + S.space₂.excess 𝔞' 𝔟' D := by
  simp only [Space₂.excess, Space₂.ideal_union]; exact S.G.sup_sup ..

theorem excess_eq_zero_iff : S.space₂.excess 𝔞 𝔟 D = 0 ↔ ∀ p ∈ 𝔞, S.G (S.im p.2 (D - p.1)) (S.space₂.ideal S.Γ 𝔟 D) = 0 := by
  rw [Space₂.excess, Space₂.ideal]; simp only [Gauge.iSup_eq_zero]; rfl

theorem excess_eq_zero_of_multiples (h : ∀ f ∈ 𝔞, ∃ p ∈ 𝔟, ∃ s ∈ S.sec (f.1 - p.1), p.2 * s = f.2) (D) : S.space₂.excess 𝔞 𝔟 D = 0 :=
  S.G.eq_zero <| S.space₂.ideal_le_iff.2 fun f m ξ x => by
    obtain ⟨p, m, s, k, e⟩ := h f m
    rw [← e, mul_smul]; exact S.space₂.smul_mem_ideal m (by simpa using S.smul_mem k x)

theorem excess_gens_eq_zero_of_subset_mult (h : A ⊆ mult S 𝔞) (D) : S.space₂.excess (gens A) 𝔞 D = 0 := excess_eq_zero_of_multiples (Set.forall_mem_image.2 fun _ m => (h m).2) D

theorem mult_mono (h : 𝔞 ⊆ 𝔟) : mult S 𝔞 ⊆ mult S 𝔟 := fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨h k.1, k.2⟩⟩

theorem mult_mul (h : 𝔟 ⊆ all S.sec) : mult S (𝔞.mul 𝔟) ⊆ mult S 𝔞 := by
  rintro f ⟨l, _, ⟨p, a, q, b, rfl⟩, s, m, e⟩
  exact ⟨l, p, a, q.2 * s, by simpa [← sub_sub] using S.mul_mem (h b) m, by rw [← e, mul_assoc]⟩

theorem mult_subset (h : 𝔞 ⊆ all S.sec) : mult S 𝔞 ⊆ S.graded.all := fun f ⟨_, p, m, s, k, e⟩ => show f.2 ∈ S.sec (deg f.1) by simpa [e] using S.mul_mem (h m) k

theorem gens_subset (h : A ⊆ S.graded.all) : gens A ⊆ all S.sec := Set.image_subset_iff.2 h

theorem eventually_finset (h : 𝔞 ⊆ all S.sec) (z : S.space₂.excess 𝔞 (gens A) D = 0) (p : 0 < ε) :
    ∀ᶠ F : Finset ((ℚ × ℚ) × S.R) in atTop, S.space₂.excess 𝔞 (gens (A ∩ F)) D ≤ ε := by
  classical
  rw [Space₂.excess, Space₂.ideal.eq_1 _ _ (gens A), iSup_image, iSup_subtype'] at z
  obtain ⟨F, lt⟩ := exists_finset_near S.G (S.space₂.len_ne_top (S.space₂.isSub_Γ.ideal_le h)) (z.trans_lt p)
  filter_upwards [eventually_ge_atTop (F.image Subtype.val)] with F' le
  refine le_trans (S.G.anti_right (iSup_le fun f => Submodule.map_le_iff_le_comap.2 fun ξ m => ?_)) lt.le
  exact S.space₂.smul_mem_ideal (Set.mem_image_of_mem _ (Set.mem_inter f.1.2 (le (Finset.mem_image_of_mem Subtype.val f.2)))) m

theorem exists_dense (h : 𝔞 ⊆ all S.sec) (A : Set ((ℚ × ℚ) × S.R)) :
    ∃ B ⊆ A, B.Countable ∧ ∀ D, S.space₂.excess 𝔞 (gens A) (deg D) = 0 → S.space₂.excess 𝔞 (gens B) (deg D) = 0 := by
  choose! F le using fun D (k : ℕ) z => (eventually_finset (A := A) (D := deg D) (ε := (k : ℝ≥0∞)⁻¹) h z (by simp)).exists
  refine ⟨⋃ (D) (k), A ∩ F D k, by simp, Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => (Finset.countable_toSet _).mono Set.inter_subset_right, fun D z => ?_⟩
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun k =>
    (S.space₂.excess_mono subset_rfl (Set.image_mono (Set.subset_iUnion₂ (s := fun D k => A ∩ F D k) D k))).trans (le D k z))

theorem Spans.exists_dense (h : Spans S 𝔞) : ∃ B ⊆ mult S 𝔞, B.Countable ∧ ∀ D, S.space₂.excess 𝔞 (gens B) (deg D) = 0 := by
  simpa only [h.zero, true_imp_iff] using Layer.exists_dense h.1 (mult S 𝔞)

theorem Spans.union (h : Spans S 𝔞) (k : Spans S 𝔟) : Spans S (𝔞 ∪ 𝔟) := ⟨Set.union_subset h.1 k.1, fun D => nonpos_iff_eq_zero.1 <|
  (S.space₂.excess_mono subset_rfl (Set.union_subset (Set.image_mono (mult_mono Set.subset_union_left)) (Set.image_mono (mult_mono Set.subset_union_right)))).trans <|
    (excess_union_le₂ ..).trans (add_nonpos (h.2 D).le (k.2 D).le)⟩

theorem excess_le_excess_of_length_eq (h : 𝔞 ⊆ all S.sec) (b : S.space₂.excess 𝔟 𝔞 D = 0) (e : S.space₂.excess 𝔠 ∅ D ≤ S.space₂.excess 𝔟 ∅ D) : S.space₂.excess 𝔞 𝔟 D ≤ S.space₂.excess 𝔞 𝔠 D := by
  have swap : S.space₂.excess 𝔞 𝔟 D + S.space₂.excess 𝔟 ∅ D = S.space₂.excess 𝔟 𝔞 D + S.space₂.excess 𝔞 ∅ D := S.G.swap (by simp) (by simp)
  rw [b, zero_add] at swap
  exact ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (S.space₂.len_ne_top (S.space₂.isSub_Γ.ideal_le h)) (excess_le_of_left_eq_zero (𝔠 := ∅) b))
    (swap.trans_le ((excess_triangle₂ _ 𝔠 ..).trans (add_le_add le_rfl e)))

end

open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground)
open scoped FormsAsCovers.Blur.True
variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} (Q : HodgeSquare M) [NeZero (2 * frank n - 2)] {γ : ℕ → V}
  (mem : ∀ i, (γ i).1 ∈ thetas n)
local notation "𝕊" => Q.square mem
set_option maxHeartbeats 1000000

theorem algebra : IsAlgebra (𝕊).sec :=
  ((Q.isSquare.hasImage_prod (X := M.X)).fewer (𝒮' := (𝕊).sec) (fun _ => inf_le_left) (𝕊).mul_mem (𝕊).copy_mem (Q.mem_sec₁ mem · |>.2)).algebra

theorem len_Γ (D : ℝ × ℝ) : (𝕊).G ((𝕊).Γ D) ⊥ = .ofReal (Q.tower.len (HodgeSquare.deg D)) := Q.tower.Rk_Γ _

theorem Γ_eq_bot {D : ℝ × ℝ} (h : ¬(0 < D.1 ∧ 0 < D.2)) : (𝕊).Γ D = ⊥ := Q.tower.Γ_eq_bot fun p => h ⟨p 0, p 1⟩

theorem generates : (𝕊).Generates := fun E pE D a b => by
  have x := (hasImage Q mem).generate₂ (E.1 + D.1) pE.2 b
  have y := (Q.isSquare.hasImage_swap (X := M.X) Q.isSquare_flip).generate₂ D.2 pE.1 a
  rw [Space₂.excess, Space₂.ideal_unit]
  refine (𝕊).G.zero_trans x ((𝕊).G.iSup_eq_zero.2 fun s => nonpos_iff_eq_zero.1 (le_trans ((𝕊).G.anti_right ?_) (((𝕊).G.map_le ((𝕊).act ((𝕊).snd s.1)) ..).trans y.le)))
  refine Submodule.map_le_iff_le_comap.2 (iSup_le fun s' => Submodule.map_le_iff_le_comap.2 fun ξ m => ?_)
  have := (𝕊).space₂.smul_mem_ideal (X := (𝕊).Γ) (D := E + D) (𝔞 := .of E fun s : (𝕊).sec E => s) (ξ := ξ)
    ⟨⟨(𝕊).snd s.1 * (𝕊).fst s'.1, by simpa using (𝕊).mul_mem (Q.mem_sec₁ mem s.2).2 (Q.mem_sec₁ mem s'.2).1⟩, rfl⟩ (by rw [add_sub_cancel_left]; exact m)
  dsimp only at this; erw [mul_smul] at this; exact this

variable {Q mem} {𝔞 𝔟 : Gens (Q.square mem).R} {A : Set ((ℚ × ℚ) × (Q.square mem).R)} {D E : ℝ × ℝ} {f f' : (Q.square mem).R}

theorem raise {p} (m : p ∈ 𝔞) (off : Lies (Set.range spare)ᶜ p.2) {w : ℚ × ℚ} (le : p.1 ≤ deg w) (a : w.1 < D.1) (b : w.2 < D.2) (sub : {f ∈ mult 𝕊 𝔞 | f.1 = w} ⊆ A) :
    (𝕊).G ((𝕊).im p.2 (D - p.1)) ((𝕊).space₂.ideal (𝕊).Γ (gens A) D) = 0 := by
  have gen := generates Q mem (deg w - p.1) (sub_nonneg.2 le) (D - deg w) (sub_pos.2 a) (sub_pos.2 b)
  replace gen := (((𝕊).space₂.keeps_move (algebra Q mem) even).excess_eq (𝔞 := {(0, 1)}) (𝔟 := .of (deg w - p.1) fun s : (𝕊).sec (deg w - p.1) => s.1)
    (Set.singleton_subset_iff.2 (𝕊).one_mem) (Set.range_subset_iff.2 fun s => s.2) _).trans gen
  rw [Set.image_singleton, Prod.map_apply, map_one,
    id, Space₂.excess, Space₂.ideal_unit, sub_add_sub_cancel'] at gen
  refine nonpos_iff_eq_zero.1 (le_trans ((𝕊).G.anti_right (Submodule.map_le_iff_le_comap.2 ((𝕊).space₂.ideal_le_iff.2 ?_))) (((𝕊).G.map_le ((𝕊).act p.2) ..).trans gen.le))
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ξ x
  have := (𝕊).space₂.smul_mem_ideal (X := (𝕊).Γ) (D := D) (𝔞 := gens A) (ξ := ξ)
    ⟨(w, p.2 * ev s.1), sub ⟨⟨lies_times off (lies_ev _ spare_subset), p, m, _, move_mem' _ s.2, rfl⟩, rfl⟩, rfl⟩ (by simpa using x)
  dsimp only [Prod.map, id] at this; erw [mul_smul] at this; exact this

theorem spans_of (h : 𝔞 ⊆ all (𝕊).sec) (off : ∀ p ∈ 𝔞, Lies (Set.range spare)ᶜ p.2) : Spans 𝕊 𝔞 := ⟨h, fun D => excess_eq_zero_iff.2 fun p m => by
  by_cases z : 0 < (D - p.1).1 ∧ 0 < (D - p.1).2; swap; simp [im, Γ_eq_bot Q mem z]
  obtain ⟨a, a₁, a₂⟩ := exists_rat_btwn (sub_pos.1 z.1); obtain ⟨b, b₁, b₂⟩ := exists_rat_btwn (sub_pos.1 z.2)
  exact raise m (off p m) (w := (a, b)) ⟨a₁.le, b₁.le⟩ a₂ b₂ fun _ => And.left⟩

theorem spans_rels (U) : Spans 𝕊 ((𝕊).rels U) := by
  have sub : moved ev ((𝕊).rels U) ⊆ (𝕊).rels U := Set.image_subset_iff.2 fun _ m => ⟨move_mem' _ m.1, m.2.move _⟩
  refine ⟨rels_subset, fun D => nonpos_iff_eq_zero.1 <| ((𝕊).space₂.excess_mono subset_rfl (Set.image_mono (mult_mono sub))).trans <|
    (excess_le_of_right_eq_zero ((spans_of (sub.trans rels_subset) (Set.forall_mem_image.2 fun _ _ => lies_ev _ spare_subset)).2 D)).trans <|
    (excess_le_excess_of_length_eq (𝔠 := (𝕊).rels U) rels_subset ((𝕊).G.eq_zero ((𝕊).space₂.ideal_mono sub)) ?_).trans ((𝕊).G.self _).le⟩
  simpa only [Set.image_empty] using! (((𝕊).space₂.keeps_move (algebra Q mem) even).excess_eq (rels_subset (A := U)) (Set.empty_subset _) D).ge

variable (Q mem) in
def origin (D : ℝ × ℝ) : (𝕊).R := (Q.square fun _ => mem 0).theta D

theorem origin_add (D E) : origin Q mem (D + E) = origin Q mem D * origin Q mem E := (theta_mul («S» := Q.square fun _ => mem 0) ..).symm
theorem origin_comm (D) (f : (𝕊).R) : Commute (origin Q mem D) f := theta_comm («S» := Q.square fun _ => mem 0) ..
theorem origin_zero : origin Q mem 0 = 1 := show (Q.square fun _ => mem 0).theta 0 = 1 by simp [theta]
theorem origin_mem (p : 0 ≤ D) : origin Q mem D ∈ (𝕊).sec D := Q.theta_mem (fun _ => mem 0) (fun _ => mem 0) p.1 p.2
theorem origin_poly (D) : origin Q mem D ∈ (𝕊).poly := (𝕊).poly.mul_mem (Pair.fst_mem _) (Pair.snd_mem _)

theorem origin_move (J D) : move J (origin Q mem D) = origin Q mem D := by
  obtain ⟨g, e⟩ := exists_move_eq J (origin Q mem D)
  exact e.trans (show g • (Q.square fun _ => mem 0).theta D = (Q.square fun _ => mem 0).theta D by simp only [theta, smul_mul', ← map_smul, Square.Θ_scalar])

theorem fastSubsequence_origin (D) : ∀ᶠ j in fast, fastSubsequence j (origin Q mem (deg D)) = origin Q mem (deg D) := by
  suffices ∃ a, origin Q mem (deg D) = UltraPower.diag late a from this.elim fun _ e => e ▸ fastSubsequence_diag _
  have this (t : ℚ) : HodgeSquare.theta M (fun _ => γ 0) t = UltraPower.diag late (M.x (t • γ 0)) :=
    congrArg (UltraPower.mk late) (funext fun i => congrArg (fun t : Unit → ℚ => M.x (t () • γ 0)) (FormsAsCovers.Blur.True.approx_rat (fun _ => t) i))
  refine ⟨Q.y (M.x (D.1 • γ 0)) * Q.x (M.x (D.2 • γ 0)), ?_⟩
  change UltraPower.map late Q.y (HodgeSquare.theta M _ D.1) * UltraPower.map late Q.x (HodgeSquare.theta M _ D.2) = UltraPower.diag late (_ * _ : Q.F)
  simp only [this, UltraPower.map_diag, map_mul]

theorem fastSubsequence_mem {D} (m : f ∈ (𝕊).sec (deg D)) : ∀ᶠ j in fast, fastSubsequence j f ∈ (𝕊).sec (deg D) := by
  obtain ⟨a, poly, e⟩ := Pair.mem_poly.1 ((𝕊).poly_mem m)
  filter_upwards [(hasJumps Q.tower).mem (D := deg D) (x := fun _ => f) ⟨D, rfl⟩ fun _ => m.1, jump_mk fun _ => a] with j x y
  exact ⟨x, (Pair.mem_poly (P := (𝕊).toPair)).2 ⟨_, fun i => poly (j i), y.symm.trans (by rw [e])⟩⟩

def speed (j : ℕ → ℕ) (D : ℝ × ℝ) (f : (𝕊).R) : (𝕊).R := origin Q mem D * fastSubsequence j (origin Q mem (-D) * f)

theorem speed_rat (D) (f : (𝕊).R) : ∀ᶠ j in fast, speed j (deg D) f = fastSubsequence j f := by
  filter_upwards [fastSubsequence_origin (Q := Q) (mem := mem) (-D), jump_mul (fun _ => origin Q mem (-deg D)) fun _ => f] with j a b
  rw [map_neg, fastSubsequence] at a
  rw [speed, fastSubsequence, b, a, ← mul_assoc, ← origin_add, add_neg_cancel, origin_zero, one_mul]

theorem speed_mul (D E) (f f' : (𝕊).R) : ∀ᶠ j in fast, speed j (D + E) (f * f') = speed j D f * speed j E f' := by
  filter_upwards [jump_mul (fun _ => origin Q mem (-D) * f) fun _ => origin Q mem (-E) * f'] with j e
  rw [speed, neg_add, origin_add, origin_add, (origin_comm (-E) f).mul_mul_mul_comm, fastSubsequence, e]; exact (origin_comm ..).mul_mul_mul_comm ..

theorem speed_mem (m : f ∈ (𝕊).sec D) : ∀ᶠ j in fast, speed j D f ∈ (𝕊).sec D := by
  filter_upwards [eventually_countable_forall.2 fun w : {w // D ≤ deg w} => (speed_rat w (origin Q mem (deg w - D) * f)).and
    (fastSubsequence_mem (D := w) (f := origin Q mem (deg w - D) * f) (by simpa using (𝕊).mul_mem (origin_mem (sub_nonneg.2 w.2)) m))] with j h
  replace h (w) (l : D ≤ deg w) : speed j D f * origin Q mem (deg w - D) ∈ (𝕊).sec (deg w) := by
    refine Set.mem_of_eq_of_mem (.trans ?_ (h ⟨w, l⟩).1) (h ⟨w, l⟩).2
    rw [← (origin_comm ..).eq]; simp only [speed, ← mul_assoc, ← origin_add]; congr 4 <;> abel
  generalize speed j D f = g at h
  have inv (E) : origin Q mem E * origin Q mem (-E) = 1 := by rw [← origin_add, add_neg_cancel, origin_zero]
  have near {P : ℝ × ℝ → Prop} (h : ∀ᶠ E in 𝓝 D, P E) : ∃ w, D ≤ deg w ∧ P (deg w) := by
    obtain ⟨ε, p, h⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨a, a₁, a₂⟩ := exists_rat_btwn (lt_add_of_pos_right D.1 p); obtain ⟨b, b₁, b₂⟩ := exists_rat_btwn (lt_add_of_pos_right D.2 p)
    exact ⟨(a, b), ⟨a₁.le, b₁.le⟩, h (max_lt (abs_lt.2 ⟨by rw [deg_apply]; linarith, by rw [deg_apply]; linarith⟩) (abs_lt.2 ⟨by rw [deg_apply]; linarith, by rw [deg_apply]; linarith⟩))⟩
  refine ⟨fun t => Q.tower.mem_𝒜.2 (fun t => Q.tower.saturated_Γ _ ?_) t, ?_⟩; swap
  · obtain ⟨w, l, -⟩ := near (.of_forall fun _ => trivial)
    exact Set.mem_of_eq_of_mem (show g = _ by rw [mul_assoc, inv, mul_one]) ((𝕊).poly.mul_mem ((𝕊).poly_mem (h w l)) (origin_poly (-(deg w - D))))
  obtain ⟨T, rfl⟩ : ∃ T, HodgeSquare.deg T = t := ⟨(t 0, t 1), by ext i; fin_cases i <;> rfl⟩
  rw [← map_add]
  change (𝕊).G ((𝕊).im g T) ((𝕊).Γ (D + T)) = 0
  refine nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
  have cont : Continuous fun E : ℝ × ℝ => ENNReal.ofReal (Q.tower.len (HodgeSquare.deg T) - Q.tower.len (HodgeSquare.deg (T - (E - D)))) := by
    refine ENNReal.continuous_ofReal.comp (continuous_const.sub (Q.tower.continuous_len.comp ?_)); simp only [HodgeSquare.deg, AddMonoidHom.mk'_apply]; fun_prop
  obtain ⟨w, l, small⟩ := near ((cont.tendsto D).eventually_le_const (u := ε) (by simpa))
  have le : (𝕊).im (origin Q mem (deg w - D)) (T - (deg w - D)) ≤ (𝕊).Γ T := by simpa using im_le (origin_mem (Q := Q) (mem := mem) (sub_nonneg.2 l)) (T - (deg w - D))
  refine le_trans ((𝕊).G.anti_right ?_) (((𝕊).G.map_le ((𝕊).act g) _ ((𝕊).im (origin Q mem (deg w - D)) (T - (deg w - D)))).trans (le_trans ?_ small))
  · exact (im_mul ..).ge.trans ((im_le (h w l) _).trans (congrArg _ (by abel)).le)
  rw [ENNReal.ofReal_sub _ (Q.tower.len_nonneg _), ← len_Γ Q mem, ← len_Γ Q mem, ← (𝕊).G.add_of_le le bot_le]
  refine ENNReal.le_sub_of_add_le_right ((𝕊).finite _) (add_le_add le_rfl ?_)
  simpa only [Submodule.map_bot] using! ((𝕊).G.map_eq (f := (𝕊).act (origin Q mem (deg w - D)))
    (fun a b e => by simpa [← mul_smul, (origin_comm (-_) _).eq, inv, -neg_sub] using congrArg (origin Q mem (-(deg w - D)) • ·) e) ((𝕊).Γ (T - (deg w - D))) ⊥).ge

def Stays (𝔞 : Gens (𝕊).R) : Prop := ∀ p ∈ 𝔞, ∀ᶠ j in fast, (p.1, speed j p.1 p.2) ∈ 𝔞

theorem nearly_speed {U θ ε} (h : (𝕊).Nearly U θ ε f) (D) : ∀ᶠ j in fast, (𝕊).Nearly U θ ε (speed j D f) :=
  (nearly_fastSubsequence _ (h.mul_left (origin_poly (-D)))).mono fun _ k => k.mul_left (origin_poly D)

theorem stays_rels (U) : Stays ((𝕊).rels U) := fun _ m => (speed_mem m.1).and (nearly_speed m.2 _)

theorem speed_move (J D) (f : (𝕊).R) : ∀ᶠ j in fast, speed j D (move J f) = move J (speed j D f) := by
  have e (D) (f : (𝕊).R) : origin Q mem D * move J f = move J (origin Q mem D * f) := by rw [← moveHom_apply _ (_ * _), map_mul, moveHom_apply, origin_move]; rfl
  filter_upwards [jump_move J fun _ => origin Q mem (-D) * f] with j k
  rw [speed, e, fastSubsequence, k, e]; rfl

theorem stays_eqns (J U θ D) : Stays (.at D (move J '' (𝕊).eqns U θ D)) := by
  rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
  filter_upwards [speed_mem m.1, nearly_speed m.2 D, speed_move J D f] with j a b c
  exact ⟨_, ⟨_, ⟨a, b⟩, c.symm⟩, rfl⟩

theorem stays_one : Stays (.at 0 {1} : Gens (𝕊).R) := by
  rintro _ ⟨_, rfl, rfl⟩
  filter_upwards [speed_rat 0 (1 : (𝕊).R), fastSubsequence_diag (1 : (𝕊).F)] with j a b
  rw [map_zero] at a; rw [map_one] at b
  exact ⟨_, a.trans b, rfl⟩

theorem Stays.mul (h : Stays 𝔞) (k : Stays 𝔟) : Stays (𝔞.mul 𝔟) := Set.forall_mem_image2.2 fun p a q b => by
  filter_upwards [h p a, k q b, speed_mul p.1 q.1 p.2 q.2] with j a b c
  exact ⟨_, a, _, b, congrArg _ c.symm⟩

theorem Stays.union (h : Stays 𝔞) (k : Stays 𝔟) : Stays (𝔞 ∪ 𝔟) := fun p m => m.elim (fun m => (h p m).mono fun _ => .inl) fun m => (k p m).mono fun _ => .inr

theorem fastSubsequence_mult (sub : A ⊆ mult 𝕊 𝔞) (count : A.Countable) {𝔟 : (ℕ → ℕ) → Gens (𝕊).R} (h : ∀ p ∈ 𝔞, ∀ᶠ j in fast, (p.1, speed j p.1 p.2) ∈ 𝔟 j) :
    ∀ᶠ j in fast, ∀ D, (𝕊).space₂.excess (gens (moved (fastSubsequence j) A)) (𝔟 j) D = 0 := by
  refine Eventually.mono ?_ fun j => excess_eq_zero_of_multiples
  simp only [Set.forall_mem_image]
  refine (eventually_countable_ball count).2 fun f m => ?_
  obtain ⟨-, p, m, s, k, e⟩ := sub m
  filter_upwards [h p m, speed_mem k, speed_mul p.1 (deg f.1 - p.1) p.2 s, speed_rat f.1 f.2] with j a b c d
  exact ⟨_, a, _, b, c.symm.trans (by rw [add_sub_cancel, e, d]; rfl)⟩

theorem excess_subsequence_le (h : ∀ᶠ j in fast, ∀ D, (𝕊).space₂.excess (gens (moved (fastSubsequence j) A)) 𝔞 D = 0) (secs : 𝔞 ⊆ all (𝕊).sec) (sub : A ⊆ mult 𝕊 𝔞) (fin : A.Finite) :
    ∀ᶠ j in fast, ∀ D, (𝕊).space₂.excess 𝔞 (gens (moved (fastSubsequence j) A)) (deg D) ≤ (𝕊).space₂.excess 𝔞 (gens A) (deg D) := by
  have := fin.fintype
  have m := sub.trans (mult_subset secs)
  filter_upwards [h, eventually_countable_forall.2 fun D =>
    (hasJumps Q.tower).tendsto (a := fun p : A => deg p.1.1) (x := fun p _ => p.1.2) (D := deg D) ⟨D, rfl⟩ (fun _ => ⟨_, rfl⟩) fun p _ => (m p.2).1] with j zero lim D
  refine excess_le_excess_of_length_eq secs (zero _) ((ENNReal.ofReal_toReal ((𝕊).space₂.len_ne_top ((𝕊).space₂.isSub_Γ.ideal_le (gens_subset m)))).ge.trans (ENNReal.ofReal_le_of_le_toReal ?_))
  simp only [Space₂.excess, Space₂.ideal, iSup_image, iSup_emptyset]
  rw [iSup_subtype', iSup_subtype']
  exact (tendsto_nhds_unique tendsto_const_nhds (lim D)).le

attribute [irreducible] speed

end FormsAsCovers.Blur.ModuleRanks.Layer
