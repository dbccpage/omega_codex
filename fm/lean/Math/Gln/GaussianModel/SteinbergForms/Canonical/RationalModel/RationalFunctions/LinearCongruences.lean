import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.MonomialNets

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {θ τ ε : ℝ} {I J : Type} {f g x F : Y.Pt → Bop K} {δ : ℚ}
  {A : Subring (Y.Pt → Bop K)} {S : Set (Y.Pt → Bop K)} {U : Set Site}
set_option linter.unusedSectionVars false

namespace IsRationalToDepth

theorem mono (h : IsRationalToDepth A θ f) (l : τ ≤ θ) : IsRationalToDepth A τ f := h.imp fun _ => And.imp_right (·.mono l)
theorem left (m : g ∈ A) (i : Above Y 0 g) : IsRationalToDepth A θ f → IsRationalToDepth A θ (g * f) := fun ⟨_, h, e⟩ => ⟨_, mul_mem m h, mul_sub g .. ▸ i.mul e⟩
theorem right (m : g ∈ A) (i : Above Y 0 g) : IsRationalToDepth A θ f → IsRationalToDepth A θ (f * g) := fun ⟨_, h, e⟩ => ⟨_, mul_mem h m, sub_mul f .. ▸ e.mul i⟩

theorem sum {u : Finset J} {f : J → _} (h : ∀ j, IsRationalToDepth A θ (f j)) : IsRationalToDepth A θ (∑ j ∈ u, f j) := by
  choose g m e using h; exact ⟨∑ j ∈ u, g j, sum_mem fun j _ => m j, by rw [← Finset.sum_sub_distrib]; exact .sum e⟩

end IsRationalToDepth

theorem integral_sum {D} {u : Finset J} {f : J → _} (h : ∀ j, Y.Integral D (f j)) : Y.Integral D (∑ j ∈ u, f j) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero fun j _ => h j

theorem lattice_le {a b : Bop K} (h : Deep θ (a - b)) : a.lattice ≤ b.lattice ⊔ ball θ := Bop.lattice_le_sup_ball h

def Spanned (θ : ℝ) (S : Set (Y.Pt → Bop K)) (f : Y.Pt → Bop K) : Prop := Above Y 0 f ∧
  ∀ ε > 0, ∃ (J : Type) (_ : Fintype J) (h : J → _), (∀ j, h j ∈ S) ∧ (Y.gauss.mean fun y => dep θ (f y).lattice (values h y)) ≤ ε

theorem le_values [Fintype J] (h : J → Y.Pt → Bop K) (j y) : (h j y).lattice ≤ values h y := Finset.le_sup_of_le (Finset.mem_univ j) le_rfl

theorem Spanned.sum {u : Finset J} {f : J → _} (h : ∀ j, Spanned θ S (f j)) : Spanned θ S (∑ j ∈ u, f j) := by
  refine Finset.sum_induction _ _ (fun f g h k => ⟨h.1.add k.1, fun ε p => ?_⟩)
    ⟨.zero, fun _ p => ⟨Empty, inferInstance, nofun, nofun, by simp [PairedFactors.dep_of_le, p.le]⟩⟩ fun j _ => h j
  obtain ⟨⟨I, _, a, i, x⟩, J, _, b, j, y⟩ := And.intro (h.2 _ (half_pos p)) (k.2 _ (half_pos p))
  refine ⟨_, inferInstance, Sum.elim a b, Sum.rec i j, le_trans ?_ ((add_le_add x y).trans (add_halves ε).le)⟩
  rw [← Weight.map_add]
  refine Y.gauss.mean.mono_ae ((h.1.and k.1).mono fun y ⟨h, k⟩ => ?_)
  grw [Pi.add_apply, Bop.lattice_add_le, PairedFactors.dep_split le_sup_right (deep_iff.1 k), PairedFactors.dep_le_of_le (by order) (deep_iff.1 h)]
  exact add_le_add (PairedFactors.dep_mono le_rfl (le_sup_of_le_right (Finset.sup_le fun i _ => le_values (Sum.elim a b) (.inl i) y)))
    (PairedFactors.dep_mono le_rfl (Finset.sup_le fun i _ => le_values (Sum.elim a b) (.inr i) y))

namespace Rules
variable (R : Rules Y)

theorem dominate (p : 0 < δ) (one : 1 ≤ θ) (m : F ∈ R.ring) (i : Above Y 0 F) (o : Off Y.sites F) (h : Form Y (fun _ => δ) x) (z : Above Y θ (F * x)) (pos : 0 < ε) :
    ∃ (k : ℕ) (s u : Fin k → _) (c : _), (∀ j, (Form Y ((fun _ => (δ : ℝ)) + fun _ => (δ : ℝ)) (s j) ∧ Above Y θ (F * s j)) ∧ IsRationalToDepth R.ring θ (s j)) ∧ Above Y 0 c ∧
      (∀ j, Above Y 0 (u j)) ∧ Above Y θ (x * c + s ⬝ᵥ u) ∧ θ - Y.gauss.length 0 θ c ≤ ε := by
  have δ₀ : (0 : ℝ) < δ := mod_cast p
  have θ₀ := zero_le_one.trans one
  have vol := Y.rk_frame_pos (D := std n fun _ => (δ : ℝ)) fun _ => by simpa
  set w : Fin 2 → ℝ := (fun _ => (δ : ℝ)) + fun _ => (δ : ℝ) with ew
  let G := {g | ∃ (J : Type) (_ : Fintype J) (y : J → _) (u : Fin 2 → ℝ), (∀ k, 0 < u k) ∧ (∀ j, Form Y w (y j) ∧ Above Y θ (F * y j)) ∧ gap Y θ u w y = g}
  obtain ⟨_, ⟨J, _, y, u, pu, sol, rfl⟩, least⟩ := Real.lt_sInf_add_pos (s := G) ⟨_, Empty, inferInstance, nofun, 1, by simp, nofun, rfl⟩ (half_pos (mul_pos vol pos))
  obtain ⟨e, k, pe, s, rat, long⟩ := R.descend (w := w) (fun _ => add_pos δ₀ δ₀) pu one (half_pos (mul_pos vol pos)) m i (.of_forall o) sol
  obtain ⟨c, u, a, b, d, l⟩ := exists_multiple (d := e + fun _ => (δ : ℝ)) (e := e) (rat · |>.1.1) h (add_assoc ..) θ₀
  have big := frame_mono (Y := Y) (le_add_of_nonneg_left (a := fun _ => (δ : ℝ)) (b := e) (pe · |>.le))
  refine ⟨k, s, u, c, rat, a.1.above, (b · |>.1.above), d, le_of_mul_le_mul_left (l.trans (le_trans ?_ (mul_le_mul_of_nonneg_right big pos.le))) (vol.trans_le big)⟩
  obtain ⟨M, _, t, form, onto⟩ := exists_onto Y pe p.le
  have all : ∀ j, Form Y w (Sum.elim s (x * t ·) j) ∧ Above Y θ (F * Sum.elim s (x * t ·) j) :=
    Sum.rec (rat · |>.1) fun j => ⟨h.mul (form j), mul_assoc F x _ ▸ z.mul (form j).1.above⟩
  have low := csInf_le (s := G) ⟨0, fun _ ⟨_, _, _, _, _, h, e⟩ => e ▸ (len_nonneg ..).trans (gap_eq (h · |>.1) θ₀).ge⟩ ⟨_, inferInstance, _, e, pe, all, rfl⟩
  have int : image Y e (e + w) (Sum.elim s (x * t ·)) ≤ ball 0 := (image_le (all · |>.1) rfl).trans (lat_le_ball _)
  have split := len_eq_of_le_left (show image Y e (e + w) s ≤ image Y e _ (Sum.elim s (x * t ·)) from
    Finset.sup_le fun j _ => le_image (Sum.elim s (x * t ·)) (.inl j)) (ball θ) (within_ball int θ)
  refine (len_mono_left (show _ ≤ image Y e (e + w) (Sum.elim s (x * t ·)) from ?_) _ ((within_ball int θ).trans_le le_sup_right)).trans (by unfold gap at low long least; linarith)
  grw [← act_lat (h.acts (u := e + fun _ => (δ : ℝ)) (w := e + w) (add_assoc ..)), onto, image, act_finsetSup]
  exact Finset.sup_le fun j _ => (le_image (Sum.elim s (x * t ·)) (.inr j)).trans_eq' (by rw [Sum.elim_inr, (h.acts (add_assoc ..)).act_mul ((form j).acts rfl), act_comp])

theorem spanned (p : 0 < δ) (one : 1 ≤ θ) (m : F ∈ R.ring) (i : Above Y 0 F) (cU : U.Countable) (o : ∀ y, (F y).On U) (h : Y.Integral (std n fun _ => (δ : ℝ)) x)
    (z : Above Y θ (F * x)) (j : Above Y 0 f) (mem : ∀ s, Y.Integral (std n fun _ => (δ + δ : ℝ)) s → Above Y θ (F * s) → IsRationalToDepth R.ring θ s → f * s ∈ S) : Spanned θ S (f * x) := by
  refine ⟨j.mul h.above, fun ε pos => ?_⟩
  obtain ⟨T, t, on⟩ := Y.exists_on h.mem
  obtain ⟨g, d⟩ := Site.exists_disjoint (cU.union t) Y.countable
  obtain ⟨k, s, u, c, rat, a, b, e, l⟩ := R.dominate p one (R.smul_mem g m) (i.perm g) (fun y => (((o y).mono Set.subset_union_left).perm g).mono d.subset_compl_left)
    ⟨h.perm g, fun y => (((on y).mono Set.subset_union_right).perm g).mono d.subset_compl_left⟩ (by simpa using z.perm g) pos
  refine ⟨_, inferInstance, fun j => f * g⁻¹ • s j, fun j => mem _ ((rat j).1.1.1.perm _) (by simpa using (rat j).1.2.perm g⁻¹)
    (let ⟨_, m, e⟩ := (rat j).2; ⟨_, R.smul_mem g⁻¹ m, smul_sub g⁻¹ (s j) _ ▸ e.perm g⁻¹⟩), l.trans' ?_⟩
  rw [← Y.gauss.length_perm g⁻¹, (a.perm g⁻¹).length_eq]
  refine (Y.gauss.mean.mono_ae (g := fun y => θ - dep θ ((g⁻¹ • c) y).lattice ⊥) ?_).trans_eq (by simp)
  filter_upwards [(j.mul h.above : Above Y 0 _), a.perm g⁻¹, eventually_all.2 (b · |>.perm g⁻¹), (j.mul (e.perm g⁻¹) : Above Y θ _)] with y int a b e
  have split := PairedFactors.dep_split (θ := θ) (deep_iff.1 a) (deep_iff.1 a) (sub (⊥ : K.Sub Unit))
  rw [PairedFactors.dep_ball (by linarith)] at split; simp at split
  rw [Bop.lattice, PairedFactors.dep_act (deep_iff.1 int) le_rfl]
  refine (PairedFactors.dep_mono (N' := ((g⁻¹ • c) y).lattice) le_rfl (act_le_iff.1 ?_)).trans (by simp; linarith)
  rw [← Bop.lattice_mul, sup_comm]
  refine (lattice_le (b := -∑ j, (f * g⁻¹ • s j) y * (g⁻¹ • u j) y) (e.of_eq (by simp [dotProduct, mul_add, Finset.mul_sum, Finset.smul_sum, mul_assoc]))).trans (sup_le_sup_right ?_ _)
  rw [Bop.lattice_neg]
  exact (Bop.lattice_sum_le ..).trans (Finset.sup_mono_fun fun j _ => ((b j).lattice_mul_le _).trans (twist_zero _).le)

theorem exists_units (M : Type) [Fintype M] [Nonempty M] [DecidableEq M] (c : U.Countable) : ∃ e : M → M → Y.Pt → Bop K,
    (∀ a b, e a b ∈ R.ring ∧ Y.Integral 0 (e a b) ∧ Off U (e a b)) ∧ (∀ a b c d, e a b * e c d = if b = c then e a d else 0) ∧ ∑ a, e a a = 1 := by
  obtain ⟨k, h⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := M))
  have σ := Fintype.equivFinOfCardEq h
  obtain ⟨P, m⟩ := R.packing k
  have int a b := (Forms.Integral.const (Y := Y.toForms) (P.norm_u a)).mul (.const (P.norm_w b)) (add_zero _)
  obtain ⟨g, o⟩ := Y.exists_off_family c fun p : _ × _ => ⟨_, (int p.1 p.2).mem⟩
  refine ⟨_, fun a b => ⟨R.smul_mem g (mul_mem (m (σ a)).1 (m (σ b)).2), (int ..).perm g, o (σ a, σ b)⟩, fun a b c d => funext fun y => ?_, funext fun y => ?_⟩
  · simp only [Pi.mul_apply, Pi.smul_apply, ← smul_mul', mul_assoc (P.u _), ← mul_assoc (P.w _)]
    split_ifs with e; exacts [by rw [e, P.w_u, P.q_w]; rfl, by simp [P.w_u_ne (σ.injective.ne e)]]
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, ← Finset.smul_sum, σ.sum_comp fun a => P.u a * P.w a, P.sum]; simp

theorem exists_narrow [Fintype I] [Fintype J] {F : I → J → _} {P x : J → _} (p : 0 < δ) (one : 1 ≤ θ) (cU : U.Countable)
    (hF : ∀ i j, F i j ∈ R.ring ∧ Above Y 0 (F i j) ∧ ∀ y, (F i j y).On U) (hP : ∀ j, P j ∈ R.ring ∧ Above Y 0 (P j))
    (h : ∀ j, Y.Integral (std n fun _ => (δ : ℝ)) (x j)) (z : ∀ i, Above Y θ (F i ⬝ᵥ x)) (τ₀ : 0 < τ) (l : τ ≤ θ) (pos : 0 < ε) : ∃ s : J → _,
      ((∀ j, Y.Integral (std n fun _ => (δ + δ : ℝ)) (s j) ∧ IsRationalToDepth R.ring θ (s j)) ∧ ∀ i, Above Y θ (F i ⬝ᵥ s)) ∧ Y.gauss.length 0 τ (P ⬝ᵥ x) ≤ ε + Y.gauss.length 0 τ (P ⬝ᵥ s) := by
  classical
  obtain ⟨e, he, mul, sum⟩ := R.exists_units (Option (I ⊕ J)) cU
  have comm a b i j x : F i j * (e a b * x) = e a b * (F i j * x) := ((he a b).2.2.commute (hF i j).2.2).symm.left_comm x
  replace mul a b c d x : e a b * (e c d * x) = if b = c then e a d * x else 0 := by simp [← mul_assoc, mul]
  have int a b := (he a b).2.1.above
  obtain ⟨T, cT, on⟩ := Y.exists_sites (a := fun p : _ × _ => e p.1 p.2) fun _ => ⟨_, (he ..).2.1.mem⟩
  obtain ⟨low, span⟩ : Spanned θ ((P ⬝ᵥ ·) '' {s | (∀ j, Y.Integral (std n fun _ => (δ + δ : ℝ)) (s j) ∧ IsRationalToDepth R.ring θ (s j)) ∧ ∀ i, Above Y θ (F i ⬝ᵥ s)}) (P ⬝ᵥ x) := by
    rw [show P ⬝ᵥ x = ∑ b, (∑ j, P j * e b (some (.inr j))) * ∑ j, e (some (.inr j)) b * x j by
      simp only [Finset.sum_mul]; simp only [Finset.mul_sum, mul_assoc, mul]; rw [Finset.sum_comm]; simp [← Finset.mul_sum, ← Finset.sum_mul, sum, dotProduct, -Fintype.sum_option]]
    refine .sum fun b => R.spanned (F := ∑ i, ∑ j, F i j * e (some (.inl i)) (some (.inr j))) p one (sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (hF ..).1 (he ..).1)
      (.sum fun _ => .sum fun _ => (hF ..).2.1.mul (int ..)) (cT.union cU) (fun y => ?_)
      (integral_sum fun j => (he ..).2.1.mul (h j)) ?_ (.sum fun j => (hP j).2.mul (int ..)) fun s i z r =>
        ⟨fun j => e b (some (.inr j)) * s, ⟨fun j => ⟨(he ..).2.1.mul i, r.left (he ..).1 (int ..)⟩, fun i => ?_⟩, by simp [dotProduct, Finset.sum_mul, mul_assoc]⟩
    · simp only [Finset.sum_apply]
      exact .sum fun i _ => .sum fun j _ => (((hF i j).2.2 y).mono (by simp)).mul
        ((on (_, _) y).mono Set.subset_union_left)
    · convert Above.sum (t := θ) (u := .univ) fun i => (int (some (.inl i)) b).mul (z i) using 1
      simp only [Finset.sum_mul]; simp [dotProduct, Finset.mul_sum, mul_assoc, mul, comm]
    convert ((int b (some (.inl i))).mul z : Above Y θ _) using 1
    simp [dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul, comm]
  obtain ⟨M, _, f, m, near⟩ := span ε pos
  choose s sol eq using m
  have i m : Above Y 0 (f m) := eq m ▸ .sum fun j => (hP j).2.mul ((sol m).1 j).1.above
  choose g mem close using fun m => (eq m ▸ IsRationalToDepth.sum fun j => ((sol m).1 j).2.left (hP j).1 (hP j).2 : IsRationalToDepth R.ring θ (f m))
  have j m : Above Y 0 (g m) := by simpa using (i m).sub (close m).mono
  obtain ⟨a, ha, long⟩ := R.general τ₀ fun m => ⟨mem m, j m⟩
  have dot (P : J → _) : (P ⬝ᵥ fun j => ∑ m, s m j * a m) = ∑ m, P ⬝ᵥ s m * a m := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  refine ⟨fun j => ∑ m, s m j * a m, ⟨fun j => ⟨integral_sum fun m => ((sol m).1 j).1.mul (ha m).2, .sum fun m => ((sol m).1 j).2.right (ha m).1 (ha m).2.above⟩,
    fun i => (dot _).symm ▸ .sum fun m => ((sol m).2 i).mul (ha m).2.above⟩, ?_⟩
  have k : Above Y 0 (∑ m, f m * a m) := .sum fun m => (i m).mul (ha m).2.above
  simp only [dot, eq, low.length_eq, k.length_eq]
  rw [(Above.sum fun m => (j m).mul (ha m).2.above).length_eq] at long
  refine le_trans ?_ (add_le_add near (long.trans (Y.gauss.mean.mono_ae ?_)))
  · rw [← Weight.map_add]
    refine Y.gauss.mean.mono_ae (((eventually_all.2 j).and (eventually_all.2 close)).mono fun y h => (PairedFactors.dep_triangle τ₀.le _ (values f y) _).trans (add_le_add ?_ ?_))
    · exact len_mono_right _ (by gcongr)
    exact PairedFactors.dep_le_of_le (Finset.sup_le fun m _ => (lattice_le ((h.2 m).mono l)).trans (sup_le_sup (le_values ..) le_sup_left)) (Finset.sup_le fun m _ => deep_iff.1 (h.1 m))
  filter_upwards [k, Above.sum (t := τ) (u := .univ) fun m => (close m).mul (ha m).2.above] with y k e
  exact PairedFactors.dep_le_of_le ((lattice_le (e.neg.of_eq (by simp [sub_mul]))).trans (sup_le_sup_left le_sup_left _)) (deep_iff.1 k)

theorem exists_solution [Countable I] [Countable J] {D : J → Poles n} {F : I → J → _} {T : I → Finset J} {θ : I → ℝ} {o l} (τ₀ : 0 < τ) (z : ∀ j, 0 ≤ Poles.deg (D j))
    (hF : ∀ i j, F i j ∈ R.ring ∧ Above Y 0 (F i j)) (h : ∀ s : Finset I, ∃ x : J → _, (∀ j, Y.Integral (D j).div (x j)) ∧
      (∀ i ∈ s, Above Y (θ i) (∑ j ∈ T i, F i j * x j)) ∧ l ≤ Y.gauss.length 0 τ (x o)) :
    ∃ x : J → _, (∀ j, Y.Integral (D j).div (x j) ∧ x j ∈ R.ring) ∧ (∀ i, Above Y (θ i) (∑ j ∈ T i, F i j * x j)) ∧ l ≤ Y.gauss.length 0 τ (x o) := by
  classical
  refine R.limit (hF · · |>.1) fun s => of_pos fun ε pos => ?_
  obtain ⟨x, int, sol, long⟩ := h s
  obtain ⟨δ, p, small⟩ := exists_rat_btwn (half_pos pos)
  obtain ⟨Θ, one, le, inv, deep⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop τ).and ((eventually_ge_atTop ε⁻¹).and
    (eventually_all.2 fun i : s => eventually_ge_atTop (θ i))))).exists
  obtain ⟨M, _, G, y, hG, hy, eq⟩ : ∃ (M : Type) (_ : Fintype M) (G : J → M → _) (y : M → _), (∀ j m, G j m ∈ R.ring ∧ Y.Integral (D j).div (G j m)) ∧
      (∀ m, Y.Integral (std n fun _ => (δ : ℝ)) (y m)) ∧ ∀ j ∈ insert o (s.biUnion T), x j =ᶠ[Y.large] G j ⬝ᵥ y := by
    choose M _ G y h e using fun j => R.exists_sum (z j) p (int j)
    generalize insert o (s.biUnion T) = A
    refine ⟨Σ j : A, M j, inferInstance, fun j m => if m.1.1 = j then G _ m.2 else 0, fun m => y _ m.2, fun j m => ?_, fun _ => (h ..).2, fun j m => (e j).trans (.of_eq ?_)⟩
    · dsimp only; split_ifs with e; exacts [e ▸ (h ..).1, ⟨zero_mem _, .zero⟩]
    simp [dotProduct, Fintype.sum_sigma, Finset.sum_attach A fun i => if i = j then ∑ m, G i m * y i m else 0, m]
  let H (i : s) m := pw (Θ - θ i) * ∑ j ∈ T i, F i j * G j m
  have mem i m : H i m ∈ R.ring := mul_mem (R.power_mem_aux _) (sum_mem fun _ _ => mul_mem (hF ..).1 (hG ..).1)
  choose U c on using fun p : s × M => R.exists_on (mem p.1 p.2)
  have same i m : H i m =ᶠ[Y.gauss.mean.ae] fun y => if (H i m y).On (U (i, m)) then H i m y else 0 := (on (i, m)).mono fun _ h => (ite_eq_left h).symm
  have iff (i : s) y : Above Y Θ ((fun m y => if (H i m y).On (U (i, m)) then H i m y else 0) ⬝ᵥ y) ↔ Above Y (θ i) (∑ j ∈ T i, F i j * G j ⬝ᵥ y) := by
    refine eventually_congr ((eventually_all.2 (same i)).mono fun z e => ?_)
    have : H i ⬝ᵥ y = pw (Θ - θ i) * ∑ j ∈ T i, F i j * G j ⬝ᵥ y := by simp only [H, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    rw [show ((fun m y => if (H i m y).On (U (i, m)) then H i m y else 0) ⬝ᵥ y) z = (H i ⬝ᵥ y) z by simp only [dotProduct, Finset.sum_apply, Pi.mul_apply, ← e], this]
    simp [deep_iff, twist_le_iff, -Finset.sum_apply]
  obtain ⟨r, ⟨rat, solves⟩, near⟩ := R.exists_narrow (δ := δ) (P := G o) (mod_cast p) one (Set.countable_iUnion c) (fun i m => ⟨R.congr (mem i m) (same i m),
    ((Above.pw _).mul (Above.sum (t := 0) fun _ => (hF ..).2.mul (hG ..).2.above) (by linarith [deep i])).congr (same i m),
    fun y => by split_ifs with h; exacts [h.mono (Set.subset_iUnion U _), .zero]⟩) (fun m => ⟨(hG ..).1, (hG ..).2.above⟩) hy
    (fun i => (iff i y).2 ((sol i i.2).congr (Y.gauss.ae_le (eventuallyEq_sum fun j m => EventuallyEq.rfl.mul
      (eq j (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, i.2, m⟩))))))) τ₀ le pos
  exact ⟨(G · ⬝ᵥ r), fun j => ⟨integral_sum fun m => (hG j m).2.mul (widen (rat m).1 (std_le (w := fun _ => ε) fun _ => by dsimp only; linarith) (by simp) (by simp)),
    .sum fun m => ((rat m).2.mono inv).left (hG ..).1 (hG ..).2.above⟩, fun i m => ((iff ⟨i, m⟩ r).1 (solves _)).meanValuationCount_of_above.trans_le pos.le,
    by linarith [Y.gauss.length_congr (s := 0) (t := τ) (eq o (by simp))]⟩

theorem solve [Countable I] [Countable J] {F : I → J → _} {A : I → Finset J} {b : I → _} {D : J → Poles n} {T : I → Set ℝ}
    (hF : ∀ i, ∀ f ∈ insert (b i) (Set.range (F i)), f ∈ R.ring ∧ Above Y 0 f) (z : ∀ j, 0 ≤ Poles.deg (D j))
    (h : ∀ s : Finset I, ∃ x : J → _, (∀ j, Y.Integral (D j).div (x j)) ∧ ∀ i ∈ s, ∀ t ∈ T i, Above Y t (∑ j ∈ A i, F i j * x j - b i)) :
    ∃ x : J → _, (∀ j, x j ∈ R.ring ∧ Y.Integral (D j).div (x j)) ∧ ∀ i, ∀ t ∈ T i, Above Y t (∑ j ∈ A i, F i j * x j - b i) := by
  classical
  have (i : I) : ∃ C : Set ℝ, Countable C ∧ (∀ c ∈ C, ∃ t ∈ T i, c ≤ t) ∧ ∀ t ∈ T i, ∃ c : C, t ≤ c.1 := by
    refine ⟨(Set.range Rat.cast ∪ {t | IsGreatest (T i) t}) ∩ {c | ∃ t ∈ T i, c ≤ t},
      (((Set.countable_range _).union (Set.Subsingleton.countable fun _ h _ => IsGreatest.unique h)).mono Set.inter_subset_left).to_subtype, fun _ => And.right, fun t m => ?_⟩
    by_cases! h : ∀ s ∈ T i, s ≤ t
    exacts [⟨⟨t, .inr ⟨m, h⟩, t, m, le_rfl⟩, le_rfl⟩, let ⟨s, m, l⟩ := h; let ⟨q, a, b⟩ := exists_rat_btwn l; ⟨⟨q, by simp, s, m, b.le⟩, a.le⟩]
  choose C _ low high using this
  obtain ⟨x, i, sol, long⟩ := R.exists_solution (I := Σ i, C i) (D := fun j : Option J => j.elim 0 D) (F := fun i j => j.elim (-b i.1) (F i.1))
    (T := fun i => (A i.1).insertNone) (θ := (·.2)) (o := none) (l := 1) one_pos (Option.rec (by simp) z)
    (fun i => Option.rec ((hF _ _ (.inl rfl)).imp neg_mem .neg) fun j => hF _ _ (.inr ⟨j, rfl⟩)) fun s => by
    obtain ⟨x, i, sol⟩ := h (s.image (·.1))
    refine ⟨(·.elim 1 x), Option.rec (by simpa using .one) i, fun i m => ?_, by simpa [Frames.List.depth] using (Y.gauss.depth_one zero_le_one).ge⟩
    obtain ⟨t, k, l⟩ := low _ _ i.2.2
    simpa [neg_add_eq_sub] using (sol _ (Finset.mem_image_of_mem _ m) t k).mono l
  obtain ⟨d, e, -⟩ := Fibre.exists_inverse (D := 0) (a := x none) Y.gauss (by simp) Set.countable_empty (Fibre.integral_iff.2 (by simpa using (i none).1)) (off_empty _) one_pos
    (by simpa [Frames.List.depth])
  refine ⟨fun j => x j * d, fun j => ⟨mul_mem (i _).2 (R.inv_mem (i _).2 e), (i j).1.mul e.right (by simp)⟩, fun i t m => ?_⟩
  obtain ⟨c, l⟩ := high i t m
  exact ((sol ⟨i, c⟩).mul e.right.above).congr (Y.gauss.ae_le (e.mul.mono fun y (h : x none y * d y = 1) => by simp [sub_mul, Finset.sum_mul, mul_assoc, h, neg_add_eq_sub]))

def rationals [q : HasRationals K] : Rationals Y where
  ring := R.ring
  smul_mem := R.smul_mem
  packing := R.packing
  inv_mem m c e := by
    obtain ⟨q, l⟩ := q.out
    have z : (m : ℚ) ≠ 0 := fun h => by simpa [Nat.cast_eq_zero.1 h] using congrArg Bop.rank e
    obtain rfl : q (m : ℚ)⁻¹ = c := left_inv_eq_right_inv (by rw [← map_natCast q, ← map_mul, inv_mul_cancel₀ z, map_one]) e
    exact R.inv_mem (c := fun _ => m) (natCast_mem _ m) ⟨.const (by simpa using l m), by simpa only [neg_zero] using .const (l _), .of_forall fun _ => e⟩
  scalar_mem t c e := Bop.val_injective (e.trans (Bop.val_power t).symm) ▸ R.power_mem_aux t
  unit z := let ⟨a, h, b, k, e⟩ := R.unit z; ⟨a, h, b, k, e.left, by simpa using e.right, e.mul⟩
  solve h k e := R.solve h (k · |>.1) fun _ => ⟨_, (k · |>.2), fun i _ => e i⟩
  solve_countable {_ _ _ _ F} := R.solve (F := (F ·)) (A := (F · |>.support))

end Rules

end SteinbergForms.Canonical.Model.Const
