import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Main
import Gln.GaussianModel.Foundations.Motives.FlagAutomorphisms
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField
import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Motives.Recurrence.Frames

noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Flag Filter Topology Set

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {E E' X : α} (h : IsCompl E E')
include h

theorem rk_grade (X : α) : rk (X ⊓ E ⊔ (X ⊔ E) ⊓ E') = rk X := by
  have a := rk_sup_add_inf (X ⊔ E) E'
  have b := rk_sup_add_inf E E'
  have c := rk_sup_add_inf (X ⊓ E) ((X ⊔ E) ⊓ E')
  rw [(h.disjoint.mono inf_le_right inf_le_right).eq_bot, rk_bot] at c
  simp only [sup_assoc, h.sup_eq_top, sup_top_eq, h.inf_eq_bot, rk_bot] at a b
  linarith [rk_sup_add_inf X E]

def grade : Flag.Map α α :=
  .ofRk (fun X => X ⊓ E ⊔ (X ⊔ E) ⊓ E') (fun _ _ _ => by dsimp only; gcongr) (by simp [h.sup_eq_top]) (rk_grade h)

theorem grade_apply (X) : grade h X = X ⊓ E ⊔ (X ⊔ E) ⊓ E' := rfl
theorem isSpec_grade : (grade h).IsSpec := ⟨rk_grade h⟩

theorem grade_eq_self (e : rk X ≤ rk (X ⊓ E) + rk (X ⊓ E')) : grade h X = X := by
  rw [← rk_sup_add_inf, (h.disjoint.mono inf_le_right inf_le_right).eq_bot, rk_bot, add_zero] at e
  refine (eq_of_le_of_not_lt ?_ fun l => (rk_strictMono l).ne' (rk_grade h X)).symm
  exact (eq_of_le_of_not_lt (by simp) fun l => (rk_strictMono l).not_ge e).ge.trans (by gcongr; simp)

theorem grade_inf (c : X ≤ E ∨ E ≤ X) (Y) : grade h (Y ⊓ X) = grade h Y ⊓ X := by
  have := RankLattice.isModular (α := α)
  obtain l | l := c
  · rw [grade_eq_self h (by simp [inf_assoc, l]), ← inf_eq_right.2 l, ← inf_assoc, ← inf_assoc, grade_apply, sup_inf_assoc_of_le _ inf_le_right]
    simp [inf_assoc, h.symm.inf_eq_bot]
  · rw [grade_apply, grade_apply, sup_inf_assoc_of_le _ (inf_le_right.trans l), inf_right_comm _ E', sup_comm Y, sup_inf_assoc_of_le _ l]
    simp [inf_assoc, l, sup_comm]

variable [CompleteSpace α] {y z w w' : Flag α}

omit h in
theorem add_cancel (o : w + w' = 0) (a : 0 ≤ pair y w + pair y w') (b : 0 ≤ pair z w + pair z w') : y + (z + w) + w' = y + z := by
  have n := norm_opposite o
  have p := pair_opposite o
  have up (x : Flag α) := pair_add_pair_nonpos o x
  have one : z + w + w' = z := d2_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm (by
    have := le_pair_add_left (z + w) w' z
    have := up (z + w)
    have := pair_add_self z w
    have := pair_add_self w z
    simp only [d2_sq, Flag.norm_add_sq, n, add_comm w z, Flag.pair_comm] at *
    linarith) (sq_nonneg _)
  refine d2_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm ?_ (sq_nonneg _)
  have low (x : Flag α) : pair y x + pair z x + pair w x ≤ pair (y + (z + w)) x := by linarith [le_pair_add_left y (z + w) x, le_pair_add_left z w x]
  have h₁ := one ▸ le_pair_add_left (z + w) w' y
  have h₂ := le_pair_add_right (y + (z + w) + w') y z
  have h₃ := le_pair_add_left (y + (z + w)) w'
  have := h₃ y; have := h₃ z; have := low y; have := low z; have := low w; have := up (y + (z + w))
  simp only [d2_sq, Flag.norm_add_sq, n, pair_self, Flag.pair_comm] at *
  linarith

theorem ind_opposite : ind E + (ind E').shift (-1) = 0 := by
  have := rk_sup_add_inf E E'
  refine add_eq (fun a b => ?_) (by simp [h.sup_eq_top, h.inf_eq_bot] at this ⊢; linarith)
  simp only [ind_apply, shift_apply, Flag.zero_apply]
  split_ifs <;> first | linarith | simp [h.inf_eq_bot]

theorem pair_grade (y : Flag α) : 0 ≤ pair (y.map (grade h)) (ind E) + pair (y.map (grade h)) ((ind E').shift (-1)) := by
  have := (y.map (grade h)).integrates_mean.le (((y.map (grade h)).integrates_meanOn E).add ((y.map (grade h)).integrates_meanOn E')) fun t => by
    have a := rk_sup_add_inf E E'
    have b : rk (grade h (y t)) ≤ rk (grade h (y t) ⊓ E) + rk (grade h (y t) ⊓ E') :=
      (rk_mono (sup_le_sup (le_inf le_sup_left inf_le_right) (le_inf le_sup_right inf_le_right))).trans (rk_sup_le ..)
    rw [h.sup_eq_top, h.inf_eq_bot, rk_bot] at a
    rw [map_apply]; split_ifs <;> linarith
  simp only [pair_shift_right, pair_ind]; linarith

omit h [CompleteSpace α] [RankLattice α] in
theorem isLat_comparable : IsLat fun X : α => X ≤ E ∨ E ≤ X :=
  ⟨by simp, by simp, by rintro a b (p | p) (q | q) <;> simp [inf_le_of_left_le, inf_le_of_right_le, *],
    by rintro a b (p | p) (q | q) <;> simp [le_sup_of_le_left, le_sup_of_le_right, *]⟩

omit h in
theorem add_comparable (s : z.In fun X => X ≤ E ∨ E ≤ X) (x : X ≤ E ∨ E ≤ X) (c : ℝ) : (z + c • ind X).In fun X => X ≤ E ∨ E ≤ X :=
  s.add (.smul (fun t => by rw [ind_apply]; split_ifs <;> simp [x]) isLat_comparable c) isLat_comparable (isClosed_Iic.union isClosed_Ici)

theorem d2_grade_le (s : z.In fun X => X ≤ E ∨ E ≤ X) {c : ℝ} (p : 0 ≤ c) (y y' : Flag α) :
    d2 (y.map (grade h) + z) (y'.map (grade h) + z) ≤ d2 (y + (z + c • ind E)) (y' + (z + c • ind E)) := by
  have fix {z : Flag α} (s : z.In fun X => X ≤ E ∨ E ≤ X) t : grade h (z t) = z t := by simpa using grade_inf h (s t) ⊤
  have s' := add_comparable s (.inl le_rfl) c
  have par (y : Flag α) : 0 ≤ pair (y.map (grade h)) (c • ind E) + pair (y.map (grade h)) (c • (ind E').shift (-1)) := by
    simpa only [pair_smul_right _ _ p, mul_add] using mul_nonneg p (pair_grade h y)
  have e (y : Flag α) : y.map (grade h) + z = (y + (z + c • ind E)).map (grade h) + c • (ind E').shift (-1) := by
    rw [(isSpec_grade h).scales.map_add fun a b => by rw [fix s', grade_inf h (s' b)], show (z + c • ind E).map (grade h) = z + c • ind E from Flag.ext (fix s'),
      add_cancel (by simp [← Flag.smul_add _ _ p, ind_opposite h]) (par y) ((show z.map (grade h) = z from Flag.ext (fix s)) ▸ par z)]
  grw [e, e, d2_add_le, (isSpec_grade h).d2_le]

end

variable {L : Lin} [World L] {G : L.SubspaceFlag → L.SubspaceFlag}

inductive IsGrading : (L.SubspaceFlag → L.SubspaceFlag) → Prop
  | id : IsGrading id
  | step {E E' : L.Sub Unit} (h : IsCompl E E') : Neutral E → Neutral E' → IsGrading (·.map (grade h))
  | comp {G G'} : IsGrading G → IsGrading G' → IsGrading (G ∘ G')

theorem IsGrading.d2_le (g : IsGrading G) (y z) : d2 (G y) (G z) ≤ d2 y z := by
  induction g generalizing y z with
  | id => rfl
  | step h => exact (isSpec_grade h).d2_le y z
  | comp _ _ a b => exact (a ..).trans (b ..)

theorem IsGrading.height_le (g : IsGrading G) (y) : (G y).height ≤ y.height := by
  induction g generalizing y with
  | id => rfl
  | @step E E' h n n' =>
    refine MeasureTheory.lintegral_mono fun t => ?_
    grw [map_apply, grade_apply, eheight_sup_le, eheight_inf_le _ E', eheight_eq_zero.2 n', add_zero, eheight_inf_add_sup, eheight_eq_zero.2 n, add_zero]
  | comp _ _ a b => exact (a _).trans (b _)

theorem exists_grading [HasCopies L] {R : L.SubspaceFlag} {S : Set Site} (c : S.Countable) (n : R.In (Neutral ·)) (o : R.In (On Sᶜ ·)) {ε : ℝ} (e : 0 < ε) :
    ∃ G, IsGrading G ∧ ∀ y y' : L.SubspaceFlag, y'.In (On S ·) → d2 (G y) y' ≤ d2 (y + R) (y' + R) + ε := by
  obtain ⟨R', fin, near, -, -, m⟩ := exists_isFinite R (half_pos e)
  suffices (∀ t, R'.In fun X => X ≤ R' t ∨ R' t ≤ X) ∧ ∃ G, IsGrading G ∧ ∀ y y' : L.SubspaceFlag, y'.In (On S ·) → d2 (G y) y' ≤ d2 (y + R') (y' + R') by
    refine this.2.imp fun G g => ⟨g.1, fun y y' o => ?_⟩
    grw [g.2 y y' o, d2_triangle _ (y + R), d2_triangle (y + R) (y' + R), d2_add_add_le y y, d2_add_add_le y' y', d2_comm R, near]
    simp only [d2_self]; linarith
  replace n := m _ (isLat_class _) n
  replace o := m _ (isLat_class _) o
  refine fin.induction (p := fun z => (∀ t, z.In fun X => X ≤ R' t ∨ R' t ≤ X) ∧ ∃ G, IsGrading G ∧
      ∀ y y' : L.SubspaceFlag, y'.In (On S ·) → d2 (G y) y' ≤ d2 (y + z) (y' + z))
    (fun a => ⟨fun _ t => by rw [const_apply]; split_ifs <;> simp, _, .id, fun y y' _ => by simpa using d2_add_le (y.shift a) (y'.shift a) (const (-a))⟩)
    fun z a p t ⟨s, G, g, l⟩ => ⟨fun u => add_comparable (s u) ((le_total u t).imp (R'.antitone ·) (R'.antitone ·)) a, ?_⟩
  obtain ⟨E, e⟩ := (Integers.constants L).exists_incl (n t)
  obtain ⟨E', h⟩ := Laurent.exists_isCompl_of_richOperatorField
    (.of_image (Integers.constants L).incl (Integers.rich (Integers.constants L).range_incl.ge)) E
  obtain ⟨U, sub, cU, u⟩ := On.exists_countable (o t)
  obtain ⟨σ, fix, off⟩ := Motives.Recurrence.exists_move cU c (subset_compl_iff_disjoint_right.1 sub) ((Integers.constants L).incl E')
  replace h : IsCompl (R' t) (perm σ ((Integers.constants L).incl E')) := by
    rw [← On.fixed u fix, ← e]
    exact .of_eq (by simp only [← Hom.map_inf, h.inf_eq_bot]; simp) (by simp only [← Hom.map_sup, h.sup_eq_top]; simp)
  refine ⟨_, g.comp (.step h (n t) ((neutral_perm σ).2 ((Integers.constants L).range_incl.le (Galois.SitedFieldEmbedding.range_self _ E')))), fun y y' on => ?_⟩
  have : y'.map (grade h) = y' := Flag.ext fun u => grade_eq_self h (by
    have f := factors_on (L := L) (disjoint_compl_right (a := S))
    rw [f.rk_inf (on u) (o t), f.rk_inf (on u) off, ← mul_add, ← rk_sup_add_inf, h.sup_eq_top, h.inf_eq_bot]; simp)
  exact (l _ y' on).trans (by simpa only [this] using d2_grade_le h (s t) p.le y y')

theorem exists_corrected {I : Type*} {A : ℕ → I → L.SubspaceFlag} {e : ℕ → ℝ} (t : Tendsto e atTop (𝓝 0))
    (h : ∀ a, ∃ G, IsGrading G ∧ ∀ i, d2 (G (A (a + 1) i)) (A a i) + e (a + 1) ≤ e a) :
    ∃ (C : I → L.SubspaceFlag) (G : ℕ → L.SubspaceFlag → L.SubspaceFlag), G 0 = id ∧ (∀ a, IsGrading (G a)) ∧ ∀ a i, d2 (G a (A a i)) (C i) ≤ e a := by
  choose g is h using h
  let G (a : ℕ) : L.SubspaceFlag → L.SubspaceFlag := a.rec id fun a G => G ∘ g a
  have is a : IsGrading (G a) := a.rec .id fun a i => i.comp (is a)
  have key i a : ∀ b ≥ a, d2 (G b (A b i)) (G a (A a i)) ≤ e a - e b := Nat.le_induction (by simp) fun b _ l =>
    (d2_triangle _ _ _).trans ((add_le_add ((is b).d2_le (g b (A (b + 1) i)) _) l).trans (by linarith [h b i]))
  choose C c using fun i => exists_converges (y := fun a => G a (A a i)) fun ε p => by
    obtain ⟨N, c⟩ := Metric.cauchySeq_iff.1 t.cauchySeq ε p
    exact ⟨N, fun m k => (key i N m k).trans_lt (lt_of_abs_lt (c _ le_rfl m k))⟩
  exact ⟨C, G, rfl, is, fun a i => by
    simpa [d2_comm] using le_of_tendsto_of_tendsto ((c i).d2 (.const _)) (t.const_sub (e a)) (eventually_atTop.2 ⟨a, key i a⟩)⟩

end GaussianFoundations.SlidingFunctions.RecurrentFamily
