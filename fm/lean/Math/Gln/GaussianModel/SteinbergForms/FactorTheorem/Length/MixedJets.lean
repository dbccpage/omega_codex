import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.TaylorShift

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Lam Finset
open SteinbergForms.Deform (IsInt Fibre Motion act_finsetSup)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {P α : Type} [Leaf P] [Fintype α] [DecidableEq α] {U Y : Set P} {θ β η : ℝ} {W : (Bop K)ˣ}
  {A X N : K.Mod Unit} {x y E E' : Bop K}

theorem norm_sub_le_one (h : ‖x‖ ≤ 1) (k : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := (sub_eq_add_neg x y ▸ IsUltrametricDist.norm_add_le_max ..).trans (by simp [h, k])

omit [SteinbergRankThree.Datum] in
theorem lattice_le_of_sub (h : (x - y).lattice ≤ N) : x.lattice ≤ y.lattice ⊔ N := by grw [← h, ← Bop.lattice_add_le, add_sub_cancel]

omit [SteinbergRankThree.Datum] in
theorem lies_join {S : Set Site} : Lies S X → Lies S N → Lies S (X ⊔ N)
  | ⟨A, a, c, h⟩, ⟨B, b, d, k⟩ => ⟨A ∪ B, Set.union_subset a b, c.union d, fun g f => by simp [h g fun s m => f s (.inl m), k g fun s m => f s (.inr m)]⟩

theorem lattice_unit (h : ‖W.1‖ ≤ 1) (k : ‖W⁻¹.1‖ ≤ 1) : W.1.lattice = ball 0 := (Bop.norm_le_one_iff.1 h).antisymm (by simpa using Bop.lattice_mul_le W.1 k)

theorem len_shift (h : ‖W.1‖ ≤ 1) (k : ‖W⁻¹.1‖ ≤ 1) (n : ‖E‖ ≤ 1) (n' : ‖E'‖ ≤ 1) (e : E' * W * E = E' * W) (p : 0 ≤ θ) (l : ball θ ≤ A) :
    |len (ball 0) ((1 - E).lattice ⊔ W.1.val.act A) - len (ball 0) ((1 - E).lattice ⊔ A)| ≤ θ * (E - E').rank := by
  have b (t) : W.1.val.act (ball t) = ball t := by simpa [Bop.lattice, ← act_twist] using congr(twist t $(lattice_unit h k))
  have inv {X N} (l : X ≤ ball 0) (k : ball θ ≤ N) : len (W.1.val.act X) (W.1.val.act N) = len X N := (len_act_le _ _ _ (within_of l k)).antisymm <| by
    have e (X : K.Mod Unit) : W⁻¹.1.val.act (W.1.val.act X) = X := by rw [← act_mul, ← map_mul, Units.inv_mul]; simp
    exact (congrArg₂ len (e X) (e N)).ge.trans <| len_act_le W⁻¹.1.val _ _ (within_of (b 0 ▸ act_mono _ l) (b θ ▸ act_mono _ k))
  have nF := norm_sub_le_one norm_one.le n
  have lF := Bop.norm_le_one_iff.1 nF
  have lH := sup_le (Bop.norm_le_one_iff.1 (norm_sub_le_one n n')) lF
  have sub : W.1.val.act (1 - E).lattice ≤ (E - E').lattice ⊔ (1 - E).lattice := by
    grw [← Bop.lattice_add_le, ← Bop.lattice_mul, ← Bop.lattice_mul_le (E - E' + _) ((norm_mul_le_of_le h nF).trans (by simp))]
    simp [mul_sub, sub_mul, ← mul_assoc, e]
  have band : len ((E - E').lattice ⊔ (1 - E).lattice) (ball θ) ≤ θ * (E - E').rank + len (1 - E).lattice (ball θ) :=
    (len_sup_le _ _ _ (within_of lH le_rfl)).trans (add_le_add (by simpa [Bop.len] using Bop.len_le_rank (t := 0) (by simpa using norm_sub_le_one n n') p) le_rfl)
  have sub' := le_sup_right (a := (E - E').lattice) (b := (1 - E).lattice)
  generalize (E - E').lattice ⊔ (1 - E).lattice = H at *
  have key {F B : K.Mod Unit} (l : F ≤ H) (k : ball θ ≤ B) : len (ball 0) (F ⊔ B) - len (ball 0) (H ⊔ B) ∈ Set.Icc 0 (len H (ball θ) - len F (ball θ)) := by
    rw [len_eq_of_le_left lH (F ⊔ B) (within_of le_rfl (le_sup_of_le_right k)), len_eq_of_le_left l _ (within_of lH le_rfl), ← sup_assoc, sup_eq_left.2 l]
    simpa [len_nonneg] using len_mono_right H (sup_le_sup_left k F) (within_of lH le_sup_right)
  have x := inv le_rfl (le_sup_of_le_right (a := (1 - E).lattice) l)
  have y := inv lF le_rfl
  rw [b] at x y; rw [act_sup] at x
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (key sub (b θ ▸ act_mono _ l)) (key sub' (b θ ▸ act_mono _ l))
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable [AdicField σ K] {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem image_update (M : Motion σ α Y) (R : Chart fun i => V i × M.Row i) (μ) (Z : α → K.Mod Unit) (a X) :
    image M R μ (Function.update Z a X) = (ordOp K R (actOn μ (M.gen a))).val.act X ⊔ image M R μ (Function.update Z a ⊥) := eq_of_forall_ge_iff fun N => by
  simp only [image, sup_le_iff, Finset.sup_le_iff, mem_univ, true_imp_iff, Function.forall_update_iff Z fun a X => (ordOp K R (actOn μ (M.gen a))).val.act X ≤ N]
  simp only [act_bot, bot_le]; tauto

theorem image_le {M : Motion σ α Y} {C z} (deep : Deep C Y z) (Λ : Thin (Var P) η V) (R) {Z : α → K.Mod Unit} (l : ∀ a, Z a ≤ ball 0) : image M R (Λ.at C z) Z ≤ ball 0 :=
  let ⟨_, int⟩ := M.int
  have n (j) := Bop.norm_le_one_iff.1 ((deep.isInt Λ (int j)).norm_le (K := K) R)
  sup_le (Finset.sup_le fun j _ => n (.inl j)) (Finset.sup_le fun a _ => (act_mono _ (l a)).trans (n (.inr a)))

variable {J : Jets K P} {S : Type} [Fintype S]

open Classical in
def mixedTest (M : Motion σ α Y) (T : Chart fun i => M.Row i × J.Idx i) (sub : U ⊆ Y) (β : ℝ) (a : α) (b : Option (M.Rel ⊕ α) → Bop K) {g : S → ∀ i, J.Idx i → P → Cl} (c : S → Bop K) {𝕜}
    (ig : ∀ k i u v, (jetsOf J (g k) · i u v) ∈ Integral 𝕜 U) : Test (σ := σ) K U where
  Row i := M.Row i × J.Idx i
  chart := T
  Index := Option (M.Rel ⊕ α) ⊕ S
  Col := Option (Option (M.Rel ⊕ α))
  mat := Sum.elim (fun j z i => j.elim 1 (Sum.elim M.rel M.gen) z i ⊗ₖ 1) fun k z i => M.gen a z i ⊗ₖ (lowPart J β i * jetsOf J (g k) z i)
  int := M.int.elim fun 𝕜' int => ⟨𝕜' ⊔ 𝕜, by
    have k (j i u v) : _ ∈ Integral (𝕜' ⊔ 𝕜) U := Integral_anti sub (sec_enlarge (int j i u v) le_sup_left)
    have c {c} (m : c ∈ (𝕜' ⊔ 𝕜).int) : (fun _ => c) ∈ Integral (𝕜' ⊔ 𝕜) U := Subalgebra.algebraMap_mem _ (⟨c, m⟩ : (𝕜' ⊔ 𝕜).int)
    rintro ((_ | j) | j) i u v
    · exact mul_mem (c (Entries.one u.1 v.1)) (c (Entries.one u.2 v.2))
    · exact mul_mem (k j i u.1 v.1) (c (Entries.one u.2 v.2))
    · simp only [Sum.elim_inr, Matrix.kroneckerMap_apply, Matrix.diagonal_mul]
      exact mul_mem (k (.inr a) i u.1 v.1) (mul_mem (c (by split <;> simp)) (sec_enlarge (ig j i u.2 v.2) le_sup_right))⟩
  left := 1
  right k := k.elim (Sum.elim 0 c) fun k => Sum.elim (fun j => if j = k then b k else 0) 0

theorem mixedTest_len (M : Motion σ α Y) (T : Chart fun i => M.Row i × J.Idx i) (sub : U ⊆ Y) (a b) {g : S → ∀ i, J.Idx i → P → Cl} (c : S → Bop K) {𝕜}
    (ig : ∀ k i u v, (jetsOf J (g k) · i u v) ∈ Integral 𝕜 U) (R : Chart V) (d : Disjoint R.sites T.sites) (μ) : (mixedTest M T sub β a b c ig).len R d μ θ =
      len ((∑ k, ordOp K (R.tens T d) (actOn μ fun z i => M.gen a z i ⊗ₖ (lowPart J β i * jetsOf J (g k) z i)) * c k).lattice ⊔
        univ.sup fun j => (ordOp K (R.tens T d) (actOn μ fun z i => Option.elim j 1 (Sum.elim M.rel M.gen) z i ⊗ₖ 1) * b j).lattice) (ball θ) := by
  classical
  have k (x : Option (M.Rel ⊕ α) ⊕ S → Bop K) : (univ.sup fun k : Option (Option (M.Rel ⊕ α)) =>
      (∑ j, 1 * x j * (mixedTest M T sub β a b c ig).right k j).lattice) =
        (∑ k, x (.inr k) * c k).lattice ⊔ univ.sup fun j => (x (.inl j) * b j).lattice := by rw [sup_option]; simp [-Fintype.sum_option, mixedTest]
  exact congrArg (len · (ball θ)) (k fun j => ordOp K (R.tens T d) (actOn μ ((mixedTest M T sub β a b c ig).mat j)))

theorem act_image (M : Motion σ α Y) (R : Chart fun i => V i × M.Row i) {μ} {Z : α → K.Mod Unit} (h : ∀ j, Commute x (ordOp K R (actOn μ (Sum.elim M.rel M.gen j))))
    (b : x.val.act (ball 0) = ball 0) (k : ∀ a, x.val.act (Z a) = Z a) : x.val.act (image M R μ Z) = image M R μ Z := by
  have e {y} (h : Commute x y) (X : K.Mod Unit) : x.val.act (y.val.act X) = y.val.act (x.val.act X) := by rw [← act_mul, (h.map Bop.val).eq, act_mul]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at h
  rw [image, cols, act_sup, act_finsetSup, act_finsetSup]
  exact congrArg₂ _ (sup_congr rfl fun j _ => by rw [Bop.lattice, e (h.1 j), b]) (sup_congr rfl fun a _ => by rw [e (h.2 a), k])

theorem lattice_sup_compl (E : Bop K) (n : ‖x‖ ≤ 1) : (1 - E).lattice ⊔ (E * x).lattice = (1 - E).lattice ⊔ x.lattice := by
  have a := lattice_le_of_sub (x := x) (y := E * x) (N := (1 - E).lattice) (by rw [show x - E * x = (1 - E) * x by noncomm_ring]; exact Bop.lattice_mul_le _ n)
  have b := lattice_le_of_sub (x := E * x) (y := x) (N := (1 - E).lattice) (by
    rw [show E * x - x = (1 - E) * -x by noncomm_ring]; exact Bop.lattice_mul_le _ ((norm_neg x).trans_le n))
  exact le_antisymm (sup_le le_sup_left (b.trans_eq (sup_comm ..))) (sup_le le_sup_left (a.trans_eq (sup_comm ..)))

theorem mixedTest_near (M : Motion σ α Y) {R : Chart V} {T : Chart M.Row} (d₁ : Disjoint R.sites T.sites) (d₂ : Disjoint T.sites J.chart.sites)
    (d : Disjoint R.sites (T.tens J.chart d₂).sites) (oR : ordOp K R (fun _ => 1) = 1) (oT : ordOp K T (fun _ => 1) = 1) (sub : U ⊆ Y) {C z} (deep : Deep C Y z) (m : z ∈ U)
    (Λ : Thin (Var P) η V) (le : β + η ≤ 1) (p : 0 ≤ θ) {Z : α → K.Mod Unit} (hX : X ≤ ball 0 ∧ Lies (↑(R.tens _ d).sites)ᶜ X)
    (hZ : ∀ a, Z a ≤ ball 0 ∧ Lies (↑(R.tens _ d).sites)ᶜ (Z a)) (a : α) {b : α → Bop K} (eb : ∀ k, (b k).lattice = Function.update Z a ⊥ k)
    (ex : x.lattice = X ⊔ (1 - ordOp K J.chart (lowPart J β)).lattice) {g : S → ∀ i, J.Idx i → P → Cl} {c : S → Bop K} {𝕜} (fn : ∀ k i v, IsFn 𝕜 (g k i v))
    (ig : ∀ k i u v, (jetsOf J (g k) · i u v) ∈ Integral 𝕜 U) (ey : ∑ k, ordOp K J.chart (jetsOf J (g k) z) * c k = y) (ny : ‖y‖ ≤ 1) :
    |θ - (mixedTest M (T.tens J.chart d₂) sub β a (·.elim x (Sum.elim 1 b)) c ig).len R d (Λ.at C z) θ -
      len (ball 0) (ball θ ⊔ x.lattice ⊔ image M (R.tens T d₁) (Λ.at C z) (Function.update Z a y.lattice))| ≤
        θ * (ordOp K J.chart (lowPart J β) - ordOp K J.chart (lowPart J (β - η))).rank := by
  obtain ⟨W, nW, nW', on, band, h⟩ := Λ.exists_shift J le deep d₁ d₂ d oR oT
  obtain ⟨𝕜', int⟩ := M.int
  have nE (β) := (isInt_lowPart J β).norm_le (K := K) J.chart
  have hZ' := (Function.forall_update_iff Z (a := a) (b := ⊥) fun _ X => X ≤ ball 0 ∧ Lies (↑(R.tens _ d).sites)ᶜ X).2 ⟨by simp, fun k _ => hZ k⟩
  have fix {X} (l : Lies (↑(R.tens _ d).sites)ᶜ X) : W.1.val.act X = X := by
    rw [Deform.act_eq_mul on l, lattice_unit nW nW', ← Bop.lattice_one, ← Deform.act_eq_mul .one l, map_one, act_one]
  have keep := act_image M _ (fun j => (h _ (int j)).1) (fix (lies_ball ..)) fun k => fix (hZ' k).2
  have one : ordOp K (R.tens T d₁) (actOn (Λ.at C z) 1) = 1 := by
    rw [← oT, ← ordOp_right d₁ oR .one]; congr 1; ext i u v
    simp [actOn, Thin.at, ← MvPowerSeries.rescaleAlgHom_apply, MvPowerSeries.c_eq_algebraMap, Matrix.algebraMap_matrix_apply, Matrix.one_apply (i := u.1)]
  obtain ⟨w, ew⟩ : ∃ w, W * (ordOp K (R.tens T d₁) (actOn (Λ.at C z) (M.gen a)) * y) = w := ⟨_, rfl⟩
  have nw : ‖w‖ ≤ 1 := ew ▸ (norm_mul_le_of_le nW (norm_mul_le_of_le ((deep.isInt Λ (int (.inr a))).norm_le _) ny)).trans (by simp)
  have test : (mixedTest M (T.tens J.chart d₂) sub β a (·.elim x (Sum.elim 1 b)) c ig).len R d (Λ.at C z) θ =
      len ((ordOp K J.chart (lowPart J β) * w).lattice ⊔ (x.lattice ⊔ image M (R.tens T d₁) (Λ.at C z) (Function.update Z a ⊥))) (ball θ) := by
    have k₁ := (h (𝕜 := ⊥) 1 fun i u v => Subalgebra.algebraMap_mem _ (⟨_, Entries.one u v⟩ : (⊥ : Coef).int)).2.1.trans one
    have k₂ (j) := (h _ (int j)).2.1
    have k₃ (k) := (h (M.gen a) (int (.inr a))).2.2 _ (fn k) fun i u v => (ig k i u v).2 z m
    rw [mixedTest_len, sup_option, sum_congr rfl fun k _ => congrArg (· * c k) (k₃ k)]
    simp only [Option.elim_none, Option.elim_some, k₁, k₂]
    simp only [sup_sum, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, one_mul, mul_one, ← ew, ← ey, mul_sum, mul_assoc, image, cols, ← eb, ← Bop.lattice_mul]
  have key := len_shift (A := ball θ ⊔ (X ⊔ image M (R.tens T d₁) (Λ.at C z) (Function.update Z a y.lattice))) nW nW' (nE _) (nE _) band p le_sup_left
  rw [test, ← Deform.len_ball_sup (sup_le ((Bop.lattice_mul_le _ nw).trans (Bop.norm_le_one_iff.1 (nE β))) (sup_le (ex.trans_le (sup_le hX.1
    (Bop.norm_le_one_iff.1 (norm_sub_le_one norm_one.le (nE β))))) (image_le deep Λ _ fun k => (hZ' k).1))) p, ex]
  refine le_of_eq_of_le (congrArg₂ (|len (ball 0) · - len (ball 0) ·|) ?_ (by ac_rfl)) key
  rw [image_update _ _ _ _ a y.lattice]; simp only [act_sup, keep, fix hX.2, fix (lies_ball ..), ← Bop.lattice_mul, ew]
  have k {a b c d e f : K.Mod Unit} (h : d ⊔ b = d ⊔ f) : a ⊔ (b ⊔ (c ⊔ d ⊔ e)) = d ⊔ (a ⊔ (c ⊔ (f ⊔ e))) := by clear * - h; order
  exact k (lattice_sup_compl _ nw)

theorem isLength_mixed {p : P → Fibre σ α} {Z : α → K.Mod Unit} (l : ∀ a, Z a ≤ ball 0) (h : ∀ θ ≥ 0, ∀ ε > 0, ∃ M : Motion σ α Y, M.Presents K p θ ε) (i : Inner U Y)
    {s : J.Fun} (n : ∀ z ∈ Y, ‖s z‖ ≤ 1) (b : β ∈ Set.Ioo 0 (1 / 2)) (a : α) (x : X ≤ ball 0) (o : Lies (↑J.chart.sites)ᶜ X) (o' : ∀ a, Lies (↑J.chart.sites)ᶜ (Z a)) :
    IsLength K U fun θ z => (p z).cost (ball θ ⊔ (X ⊔ (1 - ordOp K J.chart fun i =>
      Matrix.diagonal fun u => if (J.deg i u).degree < β * σ.N i then 1 else 0).lattice)) (Function.update Z a (s z).lattice) := fun Θ t ε₀ pε₀ => by
  obtain ⟨ε, pε, lε⟩ := exists_pos_mul_lt (half_pos pε₀) (2 * Fintype.card α + 5)
  obtain ⟨M, h⟩ := h Θ t ε pε
  obtain ⟨η₀, pη, near⟩ := near_of_presents h t pε.le i
  obtain ⟨C, near, deep⟩ := (near.and i.deep).exists
  obtain ⟨k, pk, lk⟩ := ((eventually_gt_atTop 0).and ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul Θ).const_mul M.size).eventually_le_const
    (u := ε₀ / 2) (by simpa))).exists
  obtain ⟨η, pη, lη, lβ, l₁⟩ := ((eventually_le_nhds pη).and ((eventually_lt_nhds b.1).and
    (((continuous_const_mul (2 * k : ℝ)).tendsto 0).eventually_le_const (u := 1 / 2) (by simp)))).exists_gt
  obtain ⟨ρ, -, _, _, -, -, -, reg, -⟩ := id i
  obtain ⟨S, 𝕜, g, c, fn, ig, close⟩ := exists_jets_int s ρ Θ
  have lx := sup_le x (Bop.norm_le_one_iff.1 (norm_sub_le_one norm_one.le ((isInt_lowPart J β).norm_le (K := K) J.chart)))
  obtain ⟨v, ev⟩ := Bop.exists_lattice _ (within_of lx le_rfl)
  choose w ew using fun j => Bop.exists_lattice (Function.update Z a ⊥ j) (within_of (by by_cases e : j = a <;> simp [e, l]) le_rfl)
  choose w' ew' using fun j : Option α => Bop.exists_lattice (j.elim X Z) (within_of (j.rec x l) le_rfl)
  obtain ⟨B, cB, on⟩ := Bop.exists_on_family (Sum.elim w' c)
  obtain ⟨T, dT, oT⟩ := M.exists_chart K (cB.union J.chart.sites.countable_toSet)
  rw [Set.disjoint_union_left] at dT
  have d₂ : Disjoint T.sites J.chart.sites := mod_cast dT.2.symm
  replace ig (k j u v) := Integral_anti (fun z m => (reg z m).1) (ig k j u v)
  refine ⟨mixedTest M (T.tens J.chart d₂) i.subset β a (·.elim v (Sum.elim 1 w)) c ig, B, C, η, M.size, M.size, 0, cB, pη, M.size_pos.le,
    fun Λ R (d : Disjoint R.sites (T.tens J.chart d₂).sites) dR oR z m θ mθ => ?_⟩
  obtain ⟨d₁, d₃⟩ : Disjoint R.sites T.sites ∧ Disjoint R.sites J.chart.sites := by simpa using d
  have sB : B ⊆ (↑(R.tens T d₁).sites)ᶜ := by simpa using ⟨dR.subset_compl_right, dT.1.subset_compl_right⟩
  have oJ (q) : (ordOp K J.chart q).On (↑(R.tens T d₁).sites)ᶜ :=
    (on_ordOp ..).mono (by simpa using ⟨(disjoint_coe.2 d₃).subset_compl_left, dT.2.subset_compl_right⟩)
  have off (j : Option α) : Lies (↑(R.tens T d₁).sites)ᶜ (j.elim X Z) := ew' j ▸ ((on (.inl j)).mono sB).lattice
  have off' (j : Option α) : Lies (↑(R.tens _ d).sites)ᶜ (j.elim X Z) := by
    simpa [Set.inter_assoc] using Lies.inter (off j) (show Lies (↑J.chart.sites)ᶜ (j.elim X Z) by cases j; exacts [o, o' _])
  obtain ⟨y, ey⟩ : ∃ y, ∑ k, ordOp K J.chart (jetsOf J (g k) z) * c k = y := ⟨_, rfl⟩
  have close := ey ▸ close z (reg z m).1
  have close' := (norm_sub_rev ..).trans_le close
  have sub {x y : Bop K} (h : ‖x - y‖ ≤ (ℓ : ℝ) ^ (-Θ)) : x.lattice ≤ y.lattice ⊔ ball θ :=
    lattice_le_of_sub (le_trans (b := ball Θ) (Bop.norm_le_iff.1 h) (ball_le_ball mθ.2))
  have ly : y.lattice ≤ ball 0 := (sub close').trans (sup_le (Bop.norm_le_one_iff.1 (n z (i.subset m))) (ball_le_ball mθ.1))
  have anti {x y : Bop K} (h : ‖x - y‖ ≤ (ℓ : ℝ) ^ (-Θ)) := (p z).cost_parameter_antitone_bound (Y := Function.update Z a x.lattice) (Y' := Function.update Z a y.lattice)
    (le_refl (ball θ ⊔ v.lattice)) (fun j => by rw [← sup_assoc]; apply le_sup_of_le_left; by_cases e : j = a <;> simp [e, sub h]) (within_of le_rfl le_sup_left)
  have near := near η lη Λ d₁ oR oT z m (·.elim (ball θ ⊔ v.lattice) (Function.update Z a y.lattice))
    (Option.rec ⟨sup_le (ball_le_ball mθ.1) (ev ▸ lx), lies_join (lies_ball ..) (ev ▸ lies_join (off none) (Bop.On.one.sub (oJ _)).lattice)⟩
      ((Function.forall_update_iff Z fun _ X => X ≤ ball 0 ∧ Lies (↑(R.tens T d₁).sites)ᶜ X).2
        ⟨⟨ly, ey ▸ (Bop.On.sum fun k _ => (oJ _).mul ((on (.inr k)).mono sB)).lattice⟩, fun j _ => ⟨l j, off j⟩⟩)) (le_sup_of_le_left (ball_le_ball mθ.2))
  have key := (mixedTest_near M d₁ d₂ d oR oT i.subset (deep z m) m Λ (by nlinarith [b.2, (Nat.one_le_cast (α := ℝ)).2 pk]) mθ.1 ⟨x, off' none⟩ (fun j => ⟨l j, off' j⟩) a ew ev
    fn ig ey (Bop.norm_le_one_iff.2 ly)).trans (mul_le_mul mθ.2 (rank_lowPart_sub_le_inv J pk pη lβ (by linarith [b.2])) (Bop.rank_nonneg _) t)
  replace key := (mul_le_mul_of_nonneg_left key M.size_pos.le).trans lk
  rw [← abs_of_pos M.size_pos, ← abs_mul] at key
  dsimp only [Option.elim_none, Option.elim_some] at near ⊢
  rw [← ev, ← (anti close).antisymm (anti close')]
  exact le_of_eq_of_le (congrArg abs (by ring)) (((abs_add_le ..).trans (add_le_add key (near.trans lε.le))).trans (by simp))

end SteinbergForms.Length
