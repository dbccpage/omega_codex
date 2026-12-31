import Gln.Reciprocity.FontaineMazur.Zeros.PowersOfCurve.Jets
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

open MetricLattice Finset

namespace FontaineMazurTheory.Zeros

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {G : Ground Λ} {Q : Form K} {ι : Type} [Countable ι]
  [DecidableEq ι] {E : ι → ι → Pt K → ℝ} {β A B e : ℝ} {s : Finset ι} {j : ι} {P P' D D' : ι → Pt K → ℝ} {Ψ : Pt K → ℝ}
  (C : Curves G Q ι)

namespace RiemannRoch

theorem sections_le {U T : G.Sub} {a : ℝ} (h : SlopesLE Bundle.Sub.deg ⊥ T a) (fin : U.FinDeg) (le : U ≤ T)
    (nonneg : 0 ≤ e + a) : sections ⊥ U e ≤ (e + a) * val U :=
  slopeExcess_le (.bot fin) fun X hX _ sub => by
    have := h.bound hX bot_le (sub.trans le)
    rw [Bundle.val_bot] at this ⊢
    linarith [mul_le_mul_of_nonneg_left (val_mono sub) nonneg]

theorem slopesLE_inf {X : ι → G.Sub} {a : ι → ℝ} (own : ∀ j, G.IsSupportedOnFactors {j} (X j))
    (h : ∀ j ∈ s, SlopesLE Bundle.Sub.deg ⊥ (X j) (a j)) : SlopesLE Bundle.Sub.deg ⊥ (s.inf X) (∑ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => exact .of_neutral .top
  | insert j s out ih =>
    have rest : G.IsSupportedOnFactors {j}ᶜ (s.inf X) := .finsetInf fun l hl => (own l).mono (by simpa using (ne_of_mem_of_not_mem hl out).symm)
    have := (G.split {j}).slopesLE_bot (h j (mem_insert_self ..)) (ih fun l hl => h l (mem_insert_of_mem hl))
    rw [(own j).left, rest.right] at this
    rwa [inf_insert, sum_insert out]

variable (β) in
def Without (χ : Euler Q E) (s : Finset ι) : Prop :=
  ∀ ⦃P⦄, Ample Q β 0 0 s P 0 → val (C.space E s P 0) = χ.rank s fun l => 1 - deg (P l)

variable (β) in
def With (χ : Euler Q E) (s : Finset ι) : Prop :=
  ∀ ⦃A B P D e⦄, Ample Q β A B s P D → #s * B < e → sections ⊥ (C.space E s P D) e = χ.chi s P D e

def prune (E : ι → ι → Pt K → ℝ) (j : ι) (t : Finset ι) (i l : ι) : Pt K → ℝ :=
  if (i = j → l ∈ t) ∧ (l = j → i ∈ t) then E i l else 0

omit [DecidableEq ι] in
theorem space_congr_edges {E' : ι → ι → Pt K → ℝ} (h : ∀ i ∈ s, ∀ l ∈ s, E' i l = E i l) :
    C.space E' s P D = C.space E s P D :=
  congrArg (· ⊓ _) (inf_congr rfl fun i hi => inf_congr rfl fun l hl => by rw [h i hi l hl])

omit [DecidableEq ι] in
theorem le_space_zero {X : G.Sub} : X ≤ C.space E s 0 0 ↔ ∀ i ∈ s, ∀ l ∈ s, X ≤ C.link i l (E i l) := by
  simp [Curves.space, C.copy_zero_eq_top, C.far_zero]

variable {C} {χ : Euler Q E} (hE : Edges Q β E)
include hE

omit [Countable ι] in
theorem edges_prune (j : ι) (t : Finset ι) : Edges Q β (prune E j t) where
  pos := hE.pos
  bounded i l := by unfold prune; split_ifs; exacts [hE.bounded i l, .zero hE.pos.le hE.pos.le]
  symm i l := by
    simp only [prune, and_comm (a := l = j → i ∈ t), apply_ite reflect, reflect_zero, hE.symm i l]
  loop i := by simp [prune, hE.loop]

theorem jets_le (ih : With β C χ (s.erase j)) (h : Ample Q β A B s P D) (hj : j ∈ s) (he : #s * B < e)
    (hΨ : IsTestDivisor Ψ) (bounded : Bounded Q A B (D j + Ψ)) {S : G.Sub} (hS : S = C.old j (P j) ⊓ C.far j (D j + Ψ)) :
    sections S (C.space E s P D ⊔ S) e ≤ χ.chi s P D e - χ.chi s P (D + Pi.single j Ψ) e := by
  simpa using C.sections_jets_le (Z := ⊤) hE χ h hj he hΨ bounded hS (C.space_le hj) Ground.on_top (C.finDeg_space hE h) .top
    (fun x => C.finDeg_space hE (h.fibre hE hj x)) (C.leads_far hE h hj) {()} (fun _ => 1) (fun _ => P) (fun _ _ => rfl)
    fun x e' he' => by simpa using (ih (h.fibre hE hj x) he').le

theorem excess_mono (ih : ∀ j ∈ s, With β C χ (s.erase j)) (h : Ample Q β A B s P D) (he : #s * B < e)
    (hD' : ∀ l, Bounded Q A B (D' l)) (le : D ≤ D') :
    sections ⊥ (C.space E s P D) e - χ.chi s P D e ≤ sections ⊥ (C.space E s P D') e - χ.chi s P D' e := by
  have same : ∀ l ∈ s, P l = P l ∧ D' l = s.piecewise D' D l := fun l hl => by simp [hl]
  rw [C.space_congr same, χ.chi_congr_on same]
  refine raise_between (p := fun F => _ ≤ sections ⊥ (C.space E s P F) e - χ.chi s P F e) h.bounded hD' le le_rfl
    fun j hj F Ψ hΨ hF hF' before => before.trans ?_
  have ample : Ample Q β A B s P F := ⟨h.test, hF, h.room⟩
  have slight : IsSlight (F j + Ψ) := by simpa using Ample.isSlight_base ⟨h.test, hF', h.room⟩ hE hj
  have jets := jets_le hE (ih j hj) ample hj he hΨ (by simpa using hF' j) rfl
  have finS := (C.degGE_zero_copy j (P j)).finDeg.inf (C.finDeg_far j slight)
  have fin := C.finDeg_space hE ample
  rw [C.space_add_far hj (hF j).toIsTestDivisor hΨ.nonneg slight]
  unfold sections at jets ⊢
  linarith [slopeExcess_le_add Bundle.Sub.deg (.bot (fin.inf finS)) ⟨inf_le_left, fin.inf finS, fin⟩ (-e),
    slopeExcess_le_of_inf_eq Bundle.Sub.deg fin ⟨le_sup_right, finS, fin.sup finS⟩ le_sup_left rfl (-e)]

theorem sections_le_of_nearlyNull (dim : Without β C χ s) (h : Ample Q β A B s P D) (he : #s * B < e) {η : ℝ} (pos : 0 < η)
    (null : ∀ l, NearlyNull Q η (D l)) : sections ⊥ (C.space E s P D) e ≤
      (e - ∑ l ∈ s, wt (D l)) * (χ.rank s fun l => 1 - deg (P l) - deg (D l)) + #s * η := by
  have slopes := slopesLE_inf (s := s) (fun l => C.on_far l (D l)) fun l hl => C.slopesLE_far l (h.isSlight_base hE hl) (null l)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at slopes
  have room : 0 ≤ e - ∑ l ∈ s, wt (D l) := by
    have := sum_le_card_nsmul s _ _ fun l _ => (h.bounded l).wt_le
    rw [nsmul_eq_mul] at this
    linarith
  have small : 0 ≤ #s * η := by positivity
  have rank : val (C.space E s P D) ≤ χ.rank s fun l => 1 - deg (P l) - deg (D l) := by
    refine (C.val_far_le s C.degGE_inf_link h.test fun l hl => h.isSlight_base hE hl).trans_eq ?_
    simpa [Curves.space, C.far_zero, (h.test _).deg_add (h.bounded _).toIsTestDivisor, sub_sub] using dim h.specialise
  have one : val (C.space E s P D) ≤ 1 := (val_mono le_top).trans_eq G.dim_eq
  linarith [sections_le (e := e) slopes (C.finDeg_space hE h) (Finset.le_inf fun l hl => (C.space_le hl).trans inf_le_right)
    (by linarith), mul_le_mul_of_nonneg_left rank room, mul_le_mul_of_nonneg_left one small]

theorem with_base (ih : ∀ j ∈ s, With β C χ (s.erase j)) (dim : Without β C χ s) : With β C χ s := by
  intro A B P D e h he
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_) ?_
  · obtain ⟨δ, δpos, rfl⟩ : ∃ δ > 0, (#s + 1) * δ = ε := ⟨ε / (#s + 1), by positivity, by field_simp⟩
    obtain ⟨η, ηpos, cycles⟩ := χ.le_degree s (fun l => 1 - deg (P l)) A B δ δpos
    choose D' le bounded null using fun l => (h.bounded l).exists_nearlyNull (lt_min ηpos δpos)
    have weaken {θ} (le : min η δ ≤ θ) (l) : NearlyNull Q θ (D' l) := fun x => (null l x).trans (by gcongr)
    have mono := excess_mono hE ih h he bounded le
    rw [Euler.chi.eq_1 χ s P D'] at mono
    linarith [cycles D' fun l => ⟨bounded l, weaken (min_le_left ..) l⟩,
      sections_le_of_nearlyNull hE dim ⟨h.test, bounded, h.room⟩ he δpos (weaken (min_le_right ..))]
  · have zero : Ample Q β A B s P 0 :=
      ⟨h.test, fun l => .zero (h.degree_nonneg l) ((wt_nonneg (h.bounded l).nonneg).trans (h.bounded l).wt_le), h.room⟩
    have mono := excess_mono hE ih zero he h.bounded fun l => (h.bounded l).nonneg
    rw [χ.chi_of_zero (D := 0) fun _ _ => rfl, ← dim h.old] at mono
    have neutral : (C.space E s P 0).DegGE 0 := C.degGE_space
    have : _ ≤ sections ⊥ (C.space E s P 0) e := le_slopeExcess Bundle.Sub.deg (-e) neutral.finDeg bot_le le_rfl
    rw [Bundle.val_bot, Bundle.Sub.deg_bot] at this
    linarith [neutral.le]

theorem to_base (C : Curves G Q ι) (h : Ample Q β 0 0 s P 0) (hj : j ∈ s) :
    Ample Q β β β (s.erase j) P (E j) ∧ #(s.erase j) * β < 1 - deg (P j) ∧
      (C.farFlag j (P j) 0).Leads 1 (C.space E s P 0) (C.space E (s.erase j) P (E j)) :=
  ⟨by simpa [left_one] using h.fibre hE hj 1, by linarith [h.room_erase hj hj, hE.pos],
    by simpa [left_one] using C.leads_far hE h hj 1⟩

theorem val_le_rank (ih : With β C χ (s.erase j)) (h : Ample Q β 0 0 s P 0) (hj : j ∈ s) :
    val (C.space E s P 0) ≤ χ.rank s fun l => 1 - deg (P l) := by
  obtain ⟨ample, he, leads⟩ := to_base hE C h hj
  rw [χ.rank_eq_chi hj, ← ih ample he]
  exact C.val_le_of_leads (h.test j) (by linarith [mul_nonneg (#(s.erase j)).cast_nonneg hE.pos.le]) C.degGE_space
    ((C.space_le hj).trans inf_le_left) (C.finDeg_space hE ample) leads

theorem chi_le_val_prune (ih : ∀ l ∈ s.erase j, With β C χ ((s.erase j).erase l)) (dim : Without β C χ (s.erase j))
    (h : Ample Q β 0 0 s 0 0) (hj : j ∈ s) {t : Finset ι} (sub : t ⊆ s.erase j) :
    χ.chi (s.erase j) 0 (prune E j t j) 1 ≤ val (C.space (prune E j t) s 0 0) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [χ.chi_of_zero (by simp [prune]), one_mul, ← dim (to_base hE C h hj).1.old]
    refine val_mono ((le_space_zero C).2 fun i hi l hl => ?_)
    unfold prune
    split_ifs with kept
    · exact (le_space_zero C).1 le_rfl i (by grind) l (by grind)
    · simp [C.link_zero]
  | insert l t out before =>
    obtain ⟨hl, sub⟩ := insert_subset_iff.1 sub
    have ne := ne_of_mem_erase hl
    obtain ⟨ample, he, leads⟩ := to_base (edges_prune hE j t) C h hj
    rw [space_congr_edges C (s := s.erase j) (E := E) (E' := prune E j t) fun i hi m hm => if_pos (by grind)] at leads
    have zero : prune E j t j l = 0 := if_neg (by grind)
    have cost := C.relVal_link_le_of_leads ne.symm ((hE.bounded j l).isSlight (by simpa using h.add_lt_one hE hj))
      C.degGE_space (C.finDeg_space hE ample) leads
    have jets := jets_le (e := 1) (S := C.far l (E j l)) hE (ih l hl) ample hl (by simpa [deg_zero] using he)
      (hE.bounded j l).toIsTestDivisor (by simpa [zero] using hE.bounded j l) (by simp [zero, C.copy_zero_eq_top])
    have row : prune E j (insert l t) j = prune E j t j + Pi.single l (E j l) := by
      funext m
      by_cases hm : m = l <;> simp [prune, hm, out, ne, ne.symm]
    have le : C.space (prune E j t) s 0 0 ⊓ C.link j l (E j l) ≤ C.space (prune E j (insert l t)) s 0 0 := by
      refine (le_space_zero C).2 fun i hi m hm => ?_
      by_cases new : i = j ∧ m = l ∨ i = l ∧ m = j
      · rw [show prune E j (insert l t) i m = E i m from if_pos (by grind)]
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := new
        · exact inf_le_right
        · rw [hE.symm m i, C.link_reflect]; exact inf_le_right
      · rw [show prune E j (insert l t) i m = prune E j t i m from if_congr (by grind) rfl rfl]
        exact (le_space_zero C).1 inf_le_left i hi m hm
    rw [row]
    unfold relVal at cost
    linarith [before sub, val_mono le]

theorem rank_le_val_add (dim : Without β C χ (s.erase j)) (h : Ample Q β 0 0 s P 0) (hj : j ∈ s) (hΨ : IsTestDivisor Ψ)
    (before : (χ.rank s fun l => 1 - deg (P l)) ≤ val (C.space E s P 0)) :
    (χ.rank s fun l => 1 - deg ((P + Pi.single j Ψ : ι → Pt K → ℝ) l)) ≤ val (C.space E s (P + Pi.single j Ψ) 0) := by
  have cost := C.relVal_jets_le (Z := ⊤) (r := χ.rank (s.erase j) fun l => 1 - deg (P l) - deg (E j l)) (h.test j) hΨ rfl
    ((C.space_le hj).trans inf_le_left) Ground.on_top (C.baseCurveFlag_leads_space_erase hE h hj) fun x => by
      simpa [(h.test _).deg_add ((hE.bounded j _).toIsTestDivisor.left x), deg_left, sub_sub] using
        (dim (h.fibre hE hj x).specialise).le
  rw [top_sup_eq, inf_top_eq, relVal_sup_eq_of_le le_rfl, relVal] at cost
  rw [C.space_add_single_eq_inf hj (h.test j) hΨ, χ.rank_congr (e' := (fun l => 1 - deg (P l)) - Pi.single j (deg Ψ))
    fun l _ => by by_cases hl : l = j <;> simp [hl, (h.test j).deg_add hΨ, sub_sub], χ.rank_sub_single hj]
  linarith

theorem without_base (ih : ∀ t ⊂ s, Without β C χ t ∧ With β C χ t) : Without β C χ s := by
  intro P h
  obtain rfl | ⟨j, hj⟩ := s.eq_empty_or_nonempty
  · simp [Curves.space, χ.rank_empty]
  refine le_antisymm (val_le_rank hE (ih _ (erase_ssubset hj)).2 h hj) ?_
  have ample (t : Finset ι) : Ample Q β 0 0 s (t.piecewise P 0) 0 :=
    ⟨fun l => t.piecewise_cases _ _ _ (h.test l) .zero, h.bounded, fun l hl => by
      have : deg (t.piecewise P 0 l) ≤ deg (P l) := by by_cases mem : l ∈ t <;> simp [mem, deg_zero, deg_nonneg (h.test l).nonneg]
      linarith [h.room l hl]⟩
  suffices ∀ t ⊆ s, (χ.rank s fun l => 1 - deg (t.piecewise P 0 l)) ≤ val (C.space E s (t.piecewise P 0) 0) by
    refine (χ.rank_congr fun l hl => ?_).trans_le ((this s subset_rfl).trans_eq (congrArg _ (C.space_congr fun l hl => ?_))) <;>
      simp [hl]
  intro t sub
  induction t using Finset.induction_on with
  | empty =>
    have whole : ∀ i ∈ s, ∀ l ∈ s, prune E j (s.erase j) i l = E i l := fun i hi l hl => by
      by_cases loop : i = l
      · simp [prune, loop, hE.loop]
      · exact if_pos (by grind)
    have := chi_le_val_prune hE (fun l hl => (ih _ ((erase_ssubset hl).trans (erase_ssubset hj))).2)
      (ih _ (erase_ssubset hj)).1 (by simpa using ample ∅) hj subset_rfl
    rw [space_congr_edges C whole, χ.chi_congr_on (P' := 0) fun l hl => ⟨rfl, whole j hj l (mem_of_mem_erase hl)⟩] at this
    rw [χ.rank_eq_chi hj]
    simpa [deg_zero] using this
  | insert l t out before =>
    obtain ⟨hl, sub⟩ := insert_subset_iff.1 sub
    rw [piecewise_insert_eq_add _ _ out]
    exact rank_le_val_add hE (ih _ (erase_ssubset hl)).1 (ample t) hl (by simpa using h.test l) (before sub)

theorem both (C : Curves G Q ι) (χ : Euler Q E) (s : Finset ι) : Without β C χ s ∧ With β C χ s := by
  induction s using Finset.strongInduction with
  | H s ih => exact ⟨without_base hE ih, with_base hE (fun j hj => (ih _ (erase_ssubset hj)).2) (without_base hE ih)⟩

end RiemannRoch

theorem Curves.sections_space (hE : Edges Q β E) (χ : Euler Q E) (h : Ample Q β A B s P D) (he : #s * B < e) :
    sections ⊥ (C.space E s P D) e = χ.chi s P D e := (RiemannRoch.both hE C χ s).2 h he

theorem Curves.val_space (hE : Edges Q β E) (χ : Euler Q E) (h : Ample Q β 0 0 s P 0) :
    val (C.space E s P 0) = χ.rank s fun l => 1 - deg (P l) := (RiemannRoch.both hE C χ s).1 h

end FontaineMazurTheory.Zeros
