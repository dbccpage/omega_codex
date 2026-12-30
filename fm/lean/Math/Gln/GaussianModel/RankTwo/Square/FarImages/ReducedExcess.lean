import Gln.GaussianModel.Foundations.Motives.Crossings.Excess
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.Basic
import Gln.GaussianModel.Foundations.Places.Lattice.CutFunction

noncomputable section
namespace RankTwoForms.Square.Far
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Set

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

theorem exists_bdl_on_dist_lt {X : L.Sub ι} (o : On S X) {ε : ℝ} (e : 0 < ε) : ∃ B, Bdl B ∧ On S B ∧ dist X B < ε := by
  obtain ⟨B, b, d⟩ := Degrees.dense.exists_dist_lt X e
  obtain ⟨w, p, l⟩ := exists_pos_lt_mul (sub_pos.2 d) (ht B)
  refine ⟨_, Rules.subbundle_smoothing (2 * w) X w, Rules.on_smoothing o .., lt_of_mul_lt_mul_left ?_ p.le⟩
  have := Rules.le_hp (b := 2 * w) (A := X) (w := w) b
  rw [Rules.hp_eq, abs_of_pos (by positivity)] at this
  rw [dist_comm, dist_eq_two_mul_excess] at l ⊢; linarith [ht_nonneg (Rules.subbundle_smoothing (2 * w) X w)]

@[elab_as_elim] theorem of_isClosed_of_bdl_on {p : L.Sub ι → Prop} (X) (o : On S X) (closed : IsClosed {X | p X}) (bdl : ∀ X, Bdl X → On S X → p X) : p X :=
  closed.closure_subset <| Metric.mem_closure_iff.2 fun _ e => (exists_bdl_on_dist_lt o e).imp fun B h => ⟨bdl B h.1 h.2.1, h.2.2⟩

@[elab_as_elim] theorem of_isClosed_of_bdl_family {α : Type} {p : (α → L.Sub ι) → Prop} (X) (closed : IsClosed {X | p X})
    (bdl : ∀ X : α → L.Sub ι, (∀ a, Bdl (X a)) → p X) : p X :=
  closure_minimal (s := univ.pi fun _ => {X | Bdl X}) (fun X h => bdl X fun a => h a trivial) closed (dense_pi univ (fun _ _ => Degrees.dense) X)

variable [Sheaves L] [Places L] (v : L.Place) {a b : ℝ}

def ex (a : ℝ) (F G : L.Sheaf ι) : ℝ := lenTo (F ⊔ G) v a - lenTo G v a

section
variable (a) (F G H : L.Sheaf ι)

theorem ex_sup : ex v a (F ⊔ G) H = ex v a F (G ⊔ H) + ex v a G H := by simp [ex, sup_assoc]

variable {F G} in
theorem ex_mono {F' G'} (l : F ≤ F') (k : G' ≤ G) : ex v a F G ≤ ex v a F' G' := by
  simp only [ex, sup_comm F, sup_comm F']; linarith [lenTo_sup_sub_le k F v a, lenTo_mono (sup_le_sup_left l G') v (le_refl a)]

theorem ex_triangle : ex v a F H ≤ ex v a F G + ex v a G H := by
  linarith [ex_sup v a F G H, ex_mono v a (le_sup_left (a := F) (b := G)) (le_refl H), ex_mono v a (le_refl F) (le_sup_left (a := G) (b := H))]

theorem ex_sup_le : ex v a (F ⊔ G) H ≤ ex v a F H + ex v a G H := by
  linarith [ex_sup v a F G H, ex_mono v a (le_refl F) (le_sup_right (a := G) (b := H))]

theorem ex_add_le : ex v a F (G ⊔ H) + ex v a G H ≤ ex v a F H + ex v a G F := by
  rw [← ex_sup, sup_comm, ex_sup]; linarith [ex_mono v a (le_refl G) (le_sup_left (a := F) (b := H))]

variable {a} in
theorem ex_depth (l : a ≤ b) : ex v a F G ≤ ex v b F G := by
  simp only [ex, lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
  exact setIntegral_mono_set ((integrableOn_sub_tail ..).sub (integrableOn_sub_tail ..))
    (.of_forall fun _ => by simpa using tail_anti le_sup_right ..) (Ioc_subset_Ioc_right l).eventuallyLE

end

theorem excTo_eq_ex {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) (a) : excessUpToDepth X Y v a = ex v a (sheaf X) (sheaf Y) := by
  obtain l | p := le_total a 0
  · simp [ex, excessUpToDepth_of_nonpos _ _ _ l, lenTo_of_nonpos l]
  · rw [excTo_eq x y v p, ex, lenTo_sheaf y v p]

theorem excTo_four (X Y N K : L.Sub ι) (a) :
    excessUpToDepth X Y v a + excessUpToDepth N K v a ≤ excessUpToDepth X K v a + excessUpToDepth N X v a + excessUpToDepth N Y v a + excessUpToDepth K Y v a := by
  refine isClosed_induction_of_bdl X (isClosed_le (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_le (by fun_prop) (by fun_prop)) fun Y y => ?_
  refine isClosed_induction_of_bdl N (isClosed_le (by fun_prop) (by fun_prop)) fun N n => ?_
  refine isClosed_induction_of_bdl K (isClosed_le (by fun_prop) (by fun_prop)) fun K k => ?_
  simp (disch := assumption) only [excTo_eq_ex]
  linarith [ex_triangle v a (sheaf X) (sheaf N ⊔ sheaf K) (sheaf Y), ex_sup_le v a (sheaf N) (sheaf K) (sheaf Y),
    ex_add_le v a (sheaf X) (sheaf N) (sheaf K)]

theorem ex_step (l : b ≤ a) (U Φ K K' M V : L.Sheaf ι) : ex v a K (U ⊔ Φ) + ex v b V K' + ex v a K' M ≤
    ex v a K' (U ⊔ Φ) + ex v a K M + ex v b M K' + (ex v a V U + ex v a V K + ex v a K' K + ex v a M Φ) := by
  linarith [ex_triangle v a K (V ⊔ (K' ⊔ M)) (U ⊔ Φ), ex_sup_le v a V (K' ⊔ M) (U ⊔ Φ), ex_sup_le v a K' M (U ⊔ Φ), ex_add_le v a K V (K' ⊔ M),
    ex_add_le v a K K' M, ex_depth v V (K' ⊔ M) l, ex_triangle v b V (K' ⊔ M) K', show ex v b (K' ⊔ M) K' = ex v b M K' by simp [ex, sup_comm],
    ex_mono v a (le_refl V) (le_sup_left (a := U) (b := Φ)), ex_mono v a (le_refl M) (le_sup_right (a := U) (b := Φ))]

theorem excTo_layers (l : b ≤ a) {U Φ : L.Sub ι} {K M V : ℕ → L.Sub ι} (n : ℕ) (h : ∀ j, V j ≤ U ∧ V j ≤ K j ∧ K (j + 1) ≤ K j ∧ M j ≤ Φ) :
    excessUpToDepth (K 0) Φ v a + ∑ j ∈ .range n, excessUpToDepth (V j) (K (j + 1)) v b ≤ excessUpToDepth U Φ v a + excessUpToDepth (K n) Φ v a +
      ∑ j ∈ .range n, (excessUpToDepth (K j) (M j) v a - excessUpToDepth (K (j + 1)) (M j) v a + excessUpToDepth (M j) (K (j + 1)) v b) := by
  suffices excessUpToDepth (K 0) Φ v a + ∑ j ∈ .range n, excessUpToDepth (V j) (K (j + 1)) v b ≤ excessUpToDepth U Φ v a + excessUpToDepth (K n) Φ v a +
      ∑ j ∈ .range n, (excessUpToDepth (K j) (M j) v a - excessUpToDepth (K (j + 1)) (M j) v a + excessUpToDepth (M j) (K (j + 1)) v b +
        (excessUpToDepth (V j) U v a + excessUpToDepth (V j) (K j) v a + excessUpToDepth (K (j + 1)) (K j) v a + excessUpToDepth (M j) Φ v a)) by
    simpa only [excTo_of_le (h _).1, excTo_of_le (h _).2.1, excTo_of_le (h _).2.2.1, excTo_of_le (h _).2.2.2, add_zero] using this
  clear h
  refine isClosed_induction_of_bdl U (isClosed_le (by fun_prop) (by fun_prop)) fun U u => ?_
  refine isClosed_induction_of_bdl Φ (isClosed_le (by fun_prop) (by fun_prop)) fun Φ φ => ?_
  refine of_isClosed_of_bdl_family K (isClosed_le (by fun_prop) (by fun_prop)) fun K k => ?_
  refine of_isClosed_of_bdl_family M (isClosed_le (by fun_prop) (by fun_prop)) fun M m => ?_
  refine of_isClosed_of_bdl_family V (isClosed_le (by fun_prop) (by fun_prop)) fun V w => ?_
  simp only [excTo_eq_ex, u, φ, k, m, w]
  grw [← ex_mono v a (le_refl (sheaf (K n))) (le_sup_right (a := sheaf U) (b := sheaf Φ))]
  induction n with
  | zero => simpa [ex, add_comm] using ex_triangle v a (sheaf (K 0)) (sheaf U ⊔ sheaf Φ) (sheaf Φ)
  | succ n h =>
    simp only [Finset.sum_range_succ]
    linarith [ex_step v l (sheaf U) (sheaf Φ) (sheaf (K n)) (sheaf (K (n + 1))) (sheaf (M n)) (sheaf (V n))]

theorem excTo_pow (X Y : L.Sub Unit) (a) : excessUpToDepth (X.pow ι) (Y.pow ι) v a = Nat.card ι * excessUpToDepth X Y v a := by
  refine isClosed_induction_of_bdl X (isClosed_eq (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_eq (by fun_prop) (by fun_prop)) fun Y y => ?_
  simp [excessUpToDepth, excAt_eq x y, excAt_eq (ι := ι) (Bdl.pow x) (Bdl.pow y), sheaf_pow, x, y, ← pow_sup, ← integral_const_mul, mul_sub]

theorem excTo_prod (X Y : L.Sub ι) (X' Y' : L.Sub κ) (a) : excessUpToDepth (X.prod X') (Y.prod Y') v a = excessUpToDepth X Y v a + excessUpToDepth X' Y' v a := by
  refine isClosed_induction_of_bdl X (isClosed_eq (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_eq (by fun_prop) (by fun_prop)) fun Y y => ?_
  refine isClosed_induction_of_bdl X' (isClosed_eq (by fun_prop) (by fun_prop)) fun X' x' => ?_
  refine isClosed_induction_of_bdl Y' (isClosed_eq (by fun_prop) (by fun_prop)) fun Y' y' => ?_
  simp only [excTo_eq_ex, Bdl.prod, sheaf_prod, x, y, x', y', ex, prod_sup_prod, lenTo_prod]; ring

theorem excTo_map_add (f : Mat ι κ) (X Y : L.Sub ι) (p : 0 ≤ a) :
    excessUpToDepth (X.map f) (Y.map f) v a + excessUpToDepth X (ker f) v a ≤ excessUpToDepth X Y v a + a * rk (X.map f) := by
  refine isClosed_induction_of_bdl X (isClosed_le (by fun_prop) (by fun_prop)) fun X x => ?_
  refine isClosed_induction_of_bdl Y (isClosed_le (by fun_prop) (by fun_prop)) fun Y y => ?_
  have m {X : L.Sub ι} (x : Bdl X) : (sheaf X).map f ≤ sheaf (X.map f) := le_sheaf (Bdl.map x) (by simp [x])
  have k : lenTo (sheaf X ⊔ ker f) v a - rk (ker f : L.Sub ι) * a = lenTo ((sheaf X).map f) v a := by
    have t := tail_map_of_neutral f (F := sheaf X ⊔ ker f) Neutral.top (by simp) (by simp) v
    have e : (sheaf X ⊔ ker f).map f = (sheaf X).map f := by rw [Lin.Sub.map_sup, sup_eq_left, map_le_iff]; exact comap_mono _ bot_le
    have s : sat (ker f : L.Sheaf ι) = ker f := by simp
    simp only [e, sheafCorank, Hom.map_map, Hom.map_sup, s, sat_sheaf x] at t
    rw [← lenTo_sheaf (Bdl.comap Bdl.bot) v p, lenTo, lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..), lenTo]
    congr! 2 with b; rw [tail_sheaf, sheafCorank_sheaf (Bdl.comap Bdl.bot)]; linarith [t b, rk_exact f X, rk_sup_add_inf X (ker f)]
  rw [excTo_eq x (Bdl.comap Bdl.bot) v p, sheaf_ker, k, excTo_eq_ex v x y, excTo_eq_ex v (Bdl.map x) (Bdl.map y)]
  grw [ex_triangle v a _ ((sheaf X).map f), ex_mono v a le_rfl (m y)]
  simp only [ex, sup_eq_left.2 (m x), lenTo_sheaf (Bdl.map x) v p, ← Lin.Sub.map_sup]
  linarith [lenTo_map_le f (le_sup_right (a := sheaf X) (b := sheaf Y)) v a]

theorem lenTo_layer {F : L.Sheaf ι} {E E' : L.Sub Unit} (f : Lies S F) (o : On Sᶜ E) (o' : On Sᶜ E') (e : Bdl E) (e' : Bdl E') (l : E' ≤ E)
    (p : 0 ≤ a) : lenTo ((sheaf E').pow ι ⊔ F ⊓ (sheaf E).pow ι) v a = Nat.card ι * rk E' * a + (rk E - rk E') * lenTo F v a := by
  have i {E : L.Sub Unit} (o : On Sᶜ E) (e : Bdl E) : lenTo (F ⊓ (sheaf E).pow ι) v a = rk E * lenTo F v a := by
    simp only [lenTo, ← integral_const_mul, tail_inf_pow (Lies.apart_compl f (lies_sheaf o)).symm, tail_sheaf, sheafCorank_sheaf e]; congr! 2; simp; ring
  have r : lenTo ((sheaf E').pow ι) v a = Nat.card ι * rk E' * a := by rw [← sheaf_pow e', lenTo_sheaf (Bdl.pow e') v p, rk_pow]
  have s : lenTo (F ⊔ (sheaf E').pow ι) v a - lenTo ((sheaf E').pow ι) v a = (1 - rk E') * lenTo F v a := by
    rw [lenTo, lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    simp only [lenTo, ← integral_const_mul, tail_sup_pow (Lies.apart_compl f (lies_sheaf o')).symm, tail_pow, tail_sheaf, sheafCorank_sheaf e']
    congr! 2; simp; ring
  have k := pow_mono (κ := ι) (sheaf_mono e l)
  have h₁ := lenTo_sup_sub_le (inf_le_inf_left F k) ((sheaf E').pow ι) v a
  have h₂ := lenTo_sup_sub_le (inf_le_left (a := F) (b := (sheaf E).pow ι)) ((sheaf E').pow ι) v a
  rw [sup_eq_right.2 (inf_le_right (a := F) (b := (sheaf E').pow ι))] at h₁
  rw [sup_comm]; apply le_antisymm <;> linarith [i o e, i o' e']

theorem excTo_layer {X Y : L.Sub ι} {E E' : L.Sub Unit} (x : On S X) (y : On S Y) (o : On Sᶜ E) (o' : On Sᶜ E') (l : E' ≤ E) (a) :
    excessUpToDepth (E'.pow ι ⊔ X ⊓ E.pow ι) (E'.pow ι ⊔ Y ⊓ E.pow ι) v a = (rk E - rk E') * excessUpToDepth X Y v a := by
  obtain n | p := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ n]
  rw [← inf_eq_left.2 l]; clear l
  refine of_isClosed_of_bdl_on X x (isClosed_eq (by fun_prop) (by fun_prop)) fun X bx x => ?_
  refine of_isClosed_of_bdl_on Y y (isClosed_eq (by fun_prop) (by fun_prop)) fun Y b y => ?_
  refine of_isClosed_of_bdl_on E o (isClosed_eq (by fun_prop) (by fun_prop)) fun E e o => ?_
  refine of_isClosed_of_bdl_on E' o' (isClosed_eq (by fun_prop) (by fun_prop)) fun D d k => ?_
  replace d := Bdl.inf d e; replace k := (On _).inf k o; have l : D ⊓ E ≤ E := inf_le_right
  generalize D ⊓ E = D at *
  have q {X : L.Sub ι} (b : Bdl X) (x : On S X) H :
      lenTo (sheaf (D.pow ι ⊔ X ⊓ E.pow ι) ⊔ H) v a = lenTo ((sheaf D).pow ι ⊔ sheaf X ⊓ (sheaf E).pow ι ⊔ H) v a := by
    have c : Bdl (D.pow ι ⊔ X ⊓ E.pow ι) := by in_class
    have m : (sheaf D).pow ι ⊔ sheaf X ⊓ (sheaf E).pow ι ≤ _ := le_sheaf c (by simp [b, d, e])
    have := lenTo_sup_sub_le m H v a
    rw [lenTo_sheaf c v p, lenTo_layer v (lies_sheaf x) o k e d l p, lenTo_sheaf b v p, rk_layer_pow (On.indep_compl x o) (On.indep_compl x k) l] at this
    exact le_antisymm (by linarith) (by gcongr)
  have s : (sheaf X ⊔ sheaf Y) ⊓ (sheaf E).pow ι = sheaf X ⊓ (sheaf E).pow ι ⊔ sheaf Y ⊓ (sheaf E).pow ι := by
    have i := apart_sheaf (On.indep_compl x o).symm; have j := apart_sheaf (On.indep_compl y o).symm
    rw [← sheaf_smul i, ← sheaf_smul j, ← sheaf_smul (i.sup_right j), i.smul_sup j]
  rw [excTo_eq (by in_class) (by in_class) v p, q bx x, sup_comm, q b y, sup_comm, ← sup_sup_distrib_left, ← s,
    lenTo_layer v ((Lies S).sup (lies_sheaf x) (lies_sheaf y)) o k e d l p, excTo_eq bx b v p,
    rk_layer_pow (On.indep_compl y o) (On.indep_compl y k) l]
  ring

end RankTwoForms.Square.Far
