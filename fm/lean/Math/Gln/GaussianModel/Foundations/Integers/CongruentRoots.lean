import Gln.GaussianModel.Foundations.Integers.Covers
import Gln.GaussianModel.Foundations.Integers.LocalDistance
import Gln.GaussianModel.Foundations.Places.QuotientProducts
import Gln.GaussianModel.Foundations.Galois.NormalBasis.ConjugateSums

noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology MeasureTheory Places Sheaf Galois Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Z : Flow} {a b : ℝ} {S : Set Site}

private theorem conv_Iic (μ ν : Measure ℝ≥0∞) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a b : ℝ≥0∞) :
    μ.real (Iic a) * ν.real (Iic b) + μ.real (Iic 0) * (ν.real (Iic (a + b)) - ν.real (Iic b)) +
      (μ.real (Iic (a + b)) - μ.real (Iic a)) * ν.real (Iic 0) ≤ (μ ∗ ν).real (Iic (a + b)) := by
  rw [← measureReal_sdiff (Iic_subset_Iic.2 le_add_self) measurableSet_Iic, ← measureReal_sdiff (Iic_subset_Iic.2 le_self_add) measurableSet_Iic]
  simp only [← measureReal_prod_prod]
  rw [← measureReal_union (by simp [Set.disjoint_prod, Set.disjoint_left]; grind) (by measurability),
    ← measureReal_union (by simp [Set.disjoint_left]; rintro x y (h | h) <;> simp_all <;> grind) (by measurability), Measure.conv,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  refine measureReal_mono ?_
  rintro ⟨x, y⟩ ((h | h) | h)
  all_goals simp at h ⊢
  exacts [add_le_add h.1 h.2, by simp [h], by simp [h]]

def localExcess (v : L.Place) (a : ℝ) (X Y : L.Sub ι) : ℝ := sumRk v a X Y - rk Y

theorem localExcess_nonneg (v a) (X Y : L.Sub ι) : 0 ≤ localExcess v a X Y :=
  sub_nonneg.2 (by simpa using (rk_mono le_sup_right).trans (le_sumRk v a X Y))

theorem localExcess_le (v a) (X Y X' Y' : L.Sub ι) : localExcess v a X Y ≤ localExcess v a X' Y' + (exc X X' + exc Y' Y) := by
  unfold localExcess; linarith [sumRk_le_add v a X Y X' Y', excess_swap₂ Y Y']

@[elab_as_elim] theorem off_induction {p : L.Sub ι → Prop} (s : S.Countable) (X) (o : On Sᶜ X) (c : IsClosed {X | p X}) (h : ∀ X, Bdl X → On Sᶜ X → p X) : p X := by
  refine (Metric.mem_of_closed' c).2 fun ε e => ?_
  obtain ⟨T, sub, t, o⟩ := On.exists_countable o
  obtain ⟨Y, b, l⟩ := Degrees.dense.exists_dist_lt X e
  obtain ⟨U, u, d, y⟩ := exists_on_union T Y
  obtain ⟨g, fix, k⟩ := exists_copy t u s d
  exact ⟨perm g Y, h _ (Invariant.bdl_perm g b) (On.mono (On.copy y fix) (union_subset sub k.subset_compl_left)), by rwa [← On.fixed o fix, Emb.dist_eq]⟩

private theorem localExcess_mul_le_of_finiteHeight (v) (ha : 0 ≤ a) (hb : 0 ≤ b) {X Y : L.Sub ι} {X' Y' : L.Sub κ} (x : On S X) (y : On S Y) (x' : On Sᶜ X') (y' : On Sᶜ Y')
    (bX : Bdl X) (bY : Bdl Y) (bX' : Bdl X') (bY' : Bdl Y') :
    localExcess v a X Y * localExcess v b X' Y' ≤ localExcess v (a + b) (X.tens X') (Y.left κ ⊔ Y'.right ι) := by
  have i := On.indep_compl y y'
  have j := On.indep_compl x x'
  replace x := lies_sheaf x; replace y := lies_sheaf y; replace x' := lies_sheaf x'; replace y' := lies_sheaf y'
  have f := (Lies S).sup x y
  have g := (Lies Sᶜ).sup x' y'
  have le : (sheaf X ⊔ sheaf Y) ⊠ (sheaf X' ⊔ sheaf Y') ⊔ (sheaf Y).left κ ⊔ (sheaf Y').right ι ≤ sheaf (X.tens X') ⊔ sheaf (Y.left κ ⊔ Y'.right ι) := by
    rw [sup_product ⟨S, x, g⟩ ⟨S, y, g⟩, product_sup ⟨S, x, x'⟩ ⟨S, x, y'⟩, sheaf_product_sheaf j bX bX', sheaf_left_sup_right i bY bY']
    have := product_le_left (sheaf Y) (sheaf X' ⊔ sheaf Y')
    have := product_le_right (sheaf X) (sheaf Y')
    order
  have t := tail_anti le v (a + b)
  rw [tail_product_sup ⟨S, f, g⟩ ⟨S, y, g⟩ ⟨S, f, y'⟩ bY bY' le_sup_right le_sup_right] at t
  have e {ι : Type} [Finite ι] (F : L.Sheaf ι) a : (law F v).real (Iic (.ofReal a)) = Nat.card ι - tail F v a := by
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, law_real_univ, tail]
  have h := conv_Iic (law (sheaf X ⊔ sheaf Y) v) (law (sheaf X' ⊔ sheaf Y') v) (.ofReal a) (.ofReal b)
  rw [← law_product ⟨S, f, g⟩, ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_zero] at h
  have u := mul_nonneg (localExcess_nonneg v 0 X Y) (sub_nonneg.2 (antitone_tail (sheaf X' ⊔ sheaf Y') v (le_add_of_nonneg_left ha : b ≤ _)))
  have w := mul_nonneg (localExcess_nonneg v 0 X' Y') (sub_nonneg.2 (antitone_tail (sheaf X ⊔ sheaf Y) v (le_add_of_nonneg_right hb : a ≤ _)))
  simp (disch := in_class) only [e, localExcess, sumRk_eq, rk_left_sup_right i] at *
  linarith

theorem localExcess_mul_le (v) (ha : 0 ≤ a) (hb : 0 ≤ b) {X Y : L.Sub ι} {X' Y' : L.Sub κ} (c : S.Countable) (x : On S X) (y : On S Y) (x' : On Sᶜ X')
    (y' : On Sᶜ Y') : localExcess v a X Y * localExcess v b X' Y' ≤ localExcess v (a + b) (X.tens X') (Y.left κ ⊔ Y'.right ι) := by
  refine off_induction c X' x' (by unfold localExcess; apply isClosed_le <;> fun_prop) fun X' bX' x' => ?_
  refine off_induction c Y' y' (by unfold localExcess; apply isClosed_le <;> fun_prop) fun Y' bY' y' => ?_
  obtain ⟨T, s, c, o⟩ := On.exists_countable_family (X := fun b => cond b X' Y') (Bool.forall_bool.2 ⟨y', x'⟩)
  rw [subset_compl_comm] at s
  refine off_induction c X (On.mono x s) (by unfold localExcess; apply isClosed_le <;> fun_prop) fun X bX x => ?_
  refine off_induction c Y (On.mono y s) (by unfold localExcess; apply isClosed_le <;> fun_prop) fun Y bY y => ?_
  exact localExcess_mul_le_of_finiteHeight v ha hb x y (by simpa using o true) (by simpa using o false) bX bY bX' bY'

variable [Theory] [HasCopies L] {Θ : Theta L} (N : Cover Θ Z)

private theorem exists_power {A Y : L.Sub ι} (a : N.field A) (y : N.field Y) (s : Finset Z) : ∃ (κ : Type) (_ : Finite κ) (P Q : L.Sub κ),
    N.field P ∧ N.field Q ∧ (∀ g, ∀ k ∈ s, N.act g A ≤ N.act k Y → N.act g P ≤ Q) ∧ ∀ v z z', ∀ a ≥ 0,
      ∏ k ∈ s, localExcess v a (N.act z A) (N.act (k * z') Y) ≤ localExcess v (s.card * a) (N.act z P) (N.act z' Q) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, ⊤, ⊥, by simp, by simp, by simp, fun v _ _ _ _ => by simpa [localExcess] using le_sumRk (ι := Unit) v 0 ⊤ ⊥⟩
  | cons k s n ih =>
    obtain ⟨κ, _, P, Q, p, q, le, h⟩ := ih
    obtain ⟨S, c, oA, oY, oP, oQ⟩ := Site.exists_large ((eventually_on A).and ((eventually_on Y).and ((eventually_on P).and (eventually_on Q))))
    obtain ⟨π, d⟩ := Site.exists_disjoint c c
    have p' := N.field.perm_mem π p
    have q' := N.field.perm_mem π q
    have y' := N.act.mem k y
    refine ⟨_, inferInstance, A.tens (perm π P), (N.act k Y).left κ ⊔ (perm π Q).right ι, by in_class, by in_class, fun g j m l => ?_, fun v z z' t pos => ?_⟩
    · rw [PHom.map_tens _ a p', PartialFieldEmb.map_perm _ _ p]
      obtain rfl | m := Finset.mem_cons.1 m
      · exact inf_le_left.trans (le_sup_of_le_left (by gcongr))
      · exact inf_le_right.trans (le_sup_of_le_right (by gcongr; exact le g j m l))
    · rw [Finset.prod_cons, Finset.card_cons, Nat.cast_succ, add_one_mul, add_comm, PHom.map_tens _ a p', PHom.map_sup _ (by in_class) (by in_class),
        PHom.map_left _ y', PHom.map_right _ q', PartialFieldEmb.map_perm _ _ p, PartialFieldEmb.map_perm _ _ q, N.act.apply_apply _ _ y]
      refine (mul_le_mul_of_nonneg_left ?_ (localExcess_nonneg ..)).trans (localExcess_mul_le v pos (by positivity) c (N.act.on _ a oA) (N.act.on _ y oY)
        (On.compl (On.image (N.act.on _ p oP) π) d) (On.compl (On.image (N.act.on _ q oQ) π) d))
      simpa only [localExcess, sumRk_perm, Emb.rk_eq] using h v z z' t pos

theorem Cover.exists_between {P Q : L.Sub ι} (p : N.field P) (q : N.field Q) (h : ∀ g, Z.pos g = 0 → N.act g P ≤ Q) :
    ∃ C, Θ.field C ∧ P ≤ C ∧ C ≤ Q := by
  obtain ⟨P, rfl⟩ := N.field.exists_incl p
  obtain ⟨Q, rfl⟩ := N.field.exists_incl q
  exact ⟨N.field.incl (N.galExt.action.span univ P), N.galExt.fixed_action.le N.galExt.action.fixed_span,
    N.field.incl.le_iff.2 (Action.self_le_span _ trivial),
    N.field.incl.le_iff.2 ((Action.span_le_iff _).2 fun g _ => N.field.incl.le_iff.1 (N.galExt.incl_action g P ▸ h g g.2))⟩

theorem locDist_le_localExcess (v) (p : 0 ≤ a) {X Y : L.Sub ι} (e : rk X = rk Y) : locDist v a X Y ≤ 2 * localExcess v a X Y := by
  have : locRk v a X Y ≤ _ := intervalIntegral.integral_mono_on zero_le_one (integrable_sumRk ..) intervalIntegrable_const
    fun t m => monotone_sumRk v X Y (mul_le_of_le_one_left p m.2)
  simp at this; rw [locDist_eq, localExcess]; linarith

theorem localExcess_le_locDist (v) (p : 0 ≤ a) {X Y : L.Sub ι} (e : rk X = rk Y) : localExcess v a X Y ≤ locDist v (2 * a) X Y := by
  have h := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (integrable_sumRk v (2 * a) X Y 0 (1 / 2))
    fun t _ => sub_nonneg.1 (localExcess_nonneg ..)
  have k := intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (integrable_sumRk v (2 * a) X Y (1 / 2) 1)
    fun t m => monotone_sumRk v X Y (a := a) (by nlinarith [m.1])
  rw [locDist_eq, localExcess, locRk, ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (integrable_sumRk ..) (integrable_sumRk ..)]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h k; linarith

theorem Cover.exists_norm {B : L.Sub ι} (m : N.field B) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∃ n > (0 : ℝ), ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ),
    Θ.field C ∧ ∀ v z z', ∀ a ≥ 0, locDist v (n * a) (N.act z C) (N.act z' C) < δ →
      ∃ g, Z.pos g = 0 ∧ locDist v a (N.act z B) (N.act (g * z') B) ≤ ε := by
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, ε = 8 * η := ⟨ε / 8, by positivity, by ring⟩
  obtain ⟨A, a, -, near, h⟩ := N.facts.tame m (on_univ B) p
  obtain ⟨Y, y, -, r, le⟩ := h η p
  obtain ⟨s, pos, cover⟩ := Z.isCompact_ker.elim_nhdsWithin_subcover (fun k => {g | N.act g A ≤ N.act k Y}) fun k m => by
    rw [← map_nhds_subtype_val (s := {z | Z.pos z = 0}) ⟨k, m⟩]
    refine (((continuous_mul_const (⟨k, m⟩ : Z.ker)⁻¹).tendsto' _ _ (mul_inv_cancel _)).eventually le).mono fun g l => ?_
    simpa [a] using (N.act k).mono (N.act.mem _ a) y l
  obtain ⟨κ, _, P, Q, hP, hQ, sub, prod⟩ := exists_power N a y s
  obtain ⟨C, c, lP, lQ⟩ := N.exists_between hP hQ fun g m => by
    obtain ⟨k, m, l⟩ := mem_iUnion₂.1 (cover m); exact sub g k m l
  refine ⟨η ^ s.card, by positivity, 2 * s.card + 1, by positivity, κ, ‹_›, C, c, fun v z z' t t0 l => ?_⟩
  by_contra! far
  replace c := N.le c
  refine l.not_ge <| calc
    _ = ∏ _ ∈ s, η := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => p.le) fun k hk => ?_
    _ ≤ _ := prod v z z' t t0
    _ ≤ localExcess v (s.card * t) (N.act z C) (N.act z' C) := (localExcess_le _ _ _ _ (N.act z C) (N.act z' C)).trans_eq
      (by simp [hP, hQ, c, excess_eq_zero₂.2 lP, excess_eq_zero₂.2 lQ])
    _ ≤ _ := localExcess_le_locDist v (by positivity) (by simp [c])
    _ ≤ _ := monotone_locDist v _ _ (by linarith)
  have h₁ := (far k (pos k hk)).trans_le (locDist_le_localExcess v t0 (by simp [m]))
  have h₂ := localExcess_le v t (N.act z B) (N.act (k * z') B) (N.act z A) (N.act (k * z') Y)
  rw [PartialRankEmbedding.exc_apply_apply _ m a, PartialRankEmbedding.exc_apply_apply _ y m] at h₂
  linarith [excess_le_dist₂ B A, excess_le_dist₂ A B, dist_comm A B, excess_triangle₄ Y A B, excess_of_ge₂ (show A ≤ Y by simpa [a] using le.self_of_nhds)]

end GaussianFoundations.Integers
