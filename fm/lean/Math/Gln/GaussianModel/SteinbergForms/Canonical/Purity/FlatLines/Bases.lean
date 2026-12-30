import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Corners
import Gln.GaussianModel.SteinbergForms.Deformation.ColengthCost.OperatorLatticeLengths
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers

namespace SteinbergForms.Canonical.Folding.Flats
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors Generate Finset
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg)

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} {S U V : Set Site}
set_option linter.unusedSectionVars false

theorem lattice_times [SteinbergRankThree.Datum] {a b : Bop K} (o : a.On U) (p : b.On V) (d : Disjoint U V) : (a * b).lattice = a.lattice * b.lattice :=
  (lattice_mul a b).trans (Deform.act_eq_mul o (Lies.compl p.lattice d))

theorem exists_generators_off {M M' : K.Mod Unit} (cU : U.Countable) (cV : V.Countable) (d : Disjoint V U) (m : Lies U M) (m' : Lies U M') (x : M ≲ ball 0) :
    ∃ G T, Set.Countable T ∧ Disjoint V T ∧ Lies T G ∧ G ≤ M ∧ M ≤ M' ⊔ G ∧ rk (span G) = gens M M' := by
  obtain ⟨G, l, s, r⟩ := exists_generators M M' x
  obtain ⟨T, c, o⟩ := exists_lies G
  obtain ⟨g, fix, far⟩ := exists_perm_disjoint cU c cV d
  refine ⟨move g G, _, c.image g, far, Lies.image o g, Lies.fixed m fix ▸ (move g).mono l, ?_, by simpa using r⟩
  simpa [Lies.fixed m fix, Lies.fixed m' fix] using (move g).mono s

theorem gens_mul_le {M M' N N' : K.Mod Unit} (cU : U.Countable) (cV : V.Countable) (d : Disjoint U V) (m : Lies U M) (m' : Lies U M') (o : Lies V N) (o' : Lies V N')
    (x : M ≲ ball 0) (y : N ≲ ball 0) : gens (M * N) (M' * N ⊔ M * N') ≤ gens M M' * gens N N' := by
  obtain ⟨G, T, cT, dT, oG, lG, sG, rG⟩ := exists_generators_off cU cV d.symm m m' x
  obtain ⟨H, W, -, dW, oH, lH, sH, rH⟩ := exists_generators_off cV (cU.union cT) (d.union_left dT.symm) o o' y
  have le : M * N ≤ G * H ⊔ (M' * N ⊔ M * N') := by
    refine (mul_le_mul_of_apart sG le_rfl).trans ?_
    rw [sup_mul_eq]
    refine sup_le (by order) ((mul_le_mul_of_apart le_rfl sH).trans ?_)
    rw [mul_sup_eq]
    exact sup_le ((mul_le_mul_of_apart lG le_rfl).trans (by order)) le_sup_left
  rw [← rG, ← rH, ← Indep.rk_inf (by sites), ← span_mul]
  have : G * H ≲ ball 0 := (smul_within (lG.trans_within x)).trans (lH.trans_within y)
  generalize G * H = A, M' * N ⊔ M * N' = Z, M * N = P at le this
  clear * - le this
  exact (gens_mono le le_rfl).trans ((gens_sup ..).trans_le (gens_le_rk ..))

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {f g κ : Y.Pt → Bop K} {A B : Y.Pt → K.Sub Unit} {u v w z t : Fin 2 → ℝ}

theorem eventually_takes (h : Y.gauss.Integral (std n w) f) (o : Off Y.sites f) (u) : ∀ᶠ t in atTop, Takes Y f (std n u) (std n t) :=
  (eventually_ge_atTop (w + u)).mono fun _ l => takes h o (map_add (std n) w u ▸ std_mono l)

theorem takes_one (l : u ≤ t) : Takes Y 1 (std n u) (std n t) := takes .one .one (by simpa using std_mono l)

theorem act_up (h : Takes Y f (std n z) (std n t)) (l : u ≤ z) (M) :
    (Y.act (std n z) (std n t) f).act ((Y.act (std n u) _ 1).act M) = (Y.act (std n u) _ f).act M := by
  rw [← act_comp, ← h.acts.act_mul (takes_one l).acts, mul_one]

theorem sections_mono (a : Fam Y U A) (b : Fam Y V B) (l : ∀ y, A y ≤ B y) (D) : sections Y D A ≤ sections Y D B := by
  unfold sections; gcongr; exact a.reads.mono b.reads l

variable (Y) in
structure Sect (U : Set Site) (B : Y.Pt → K.Sub Unit) (v w : Fin 2 → ℝ) (κ : Y.Pt → Bop K) : Prop where
  off : Disjoint Y.sites U
  fam : Fam Y U B
  on (y) : (κ y).On U
  base : Base Y B v w κ

namespace Sect

theorem acts (h : Sect Y U B v w κ) : Off Y.sites κ := fun y => (h.on y).mono h.off.subset_compl_left

theorem ae (h : Sect Y U B v w κ) : ∀ᶠ y in Y.gauss.mean.ae, (κ y).lattice ≤ ball 0 := by
  obtain ⟨r, i, -⟩ := h.base
  simpa only [height_std, sub_zero] using! i.vanishes.ae

theorem one (d : Disjoint Y.sites U) (b : Fam Y U B) : Sect Y U B v 0 1 :=
  ⟨d, b, fun _ => .one, 0, by simpa using .one, fun u _ => .of_forall fun _ => by rw! [add_zero]; exact le_sup_left⟩

theorem weaken (h : Sect Y U B v w κ) (l : v ≤ u) (k : z ≤ w) : Sect Y U B u z κ := by
  obtain ⟨r, i, b⟩ := h.base
  refine ⟨h.off, h.fam, h.on, r, i, fun x le => ?_⟩
  filter_upwards [b x (l.trans le), eventually_takes i h.acts (x + w)] with t b a
  have k : x + z ≤ x + w := by gcongr
  grw [← act_up a k, (takes_one k).ball]; exact b

theorem mono (h : Sect Y U A v w κ) (d : Disjoint Y.sites V) (b : Fam Y V B) (s : U ⊆ V) (l : ∀ y, A y ≤ B y) : Sect Y V B v w κ :=
  let ⟨r, i, k⟩ := h.base
  ⟨d, b, (h.on · |>.mono s), r, i, fun u le => (k u le).mono fun _ k => k.trans (sup_le_sup_left (sub.mono (sections_mono h.fam b l _)) _)⟩

theorem mul (h : Sect Y U A v w f) (k : Sect Y V B v z g) (d : Disjoint U V) (p : 0 ≤ w) : Sect Y (U ∪ V) (fun y => A y ⊔ B y) v (w + z) (f * g) := by
  obtain ⟨r, i, a⟩ := h.base
  obtain ⟨s, j, b⟩ := k.base
  have fam : Fam Y (U ∪ V) fun y => A y ⊔ B y := h.fam.inl.sup k.fam.inr
  refine ⟨h.off.union_right k.off, fam, fun y => ((h.on y).mono le_sup_left).mul ((k.on y).mono le_sup_right), r + s, i.mul j (by simp), fun u le => ?_⟩
  rw! [← add_assoc]
  obtain ⟨x, b, tg, big⟩ := ((b (u + w) (le_add_of_le_of_nonneg le p)).and ((eventually_takes j k.acts (u + w + z)).and (eventually_ge_atTop (u + w)))).exists
  filter_upwards [a u le, eventually_takes i h.acts x] with t a tf
  grw [tf.acts.act_mul tg.acts, act_comp, b, act_sup, act_up tf big, a, act_sub, k.fam.reads.act_sections tf.acts fun y => On.indep (h.on y) (k.fam.on y) d,
    sections_mono h.fam fam fun _ => le_sup_left, sections_mono k.fam fam fun _ => le_sup_right, sup_assoc, sup_idem]

theorem add (h : Sect Y U B v w f) (k : Sect Y U B v w g) : Sect Y U B v w (f + g) := by
  obtain ⟨r, i, a⟩ := h.base
  obtain ⟨s, j, b⟩ := k.base
  refine ⟨h.off, h.fam, fun y => (h.on y).add (k.on y), r ⊔ s, (widen i (std_mono le_sup_left)).add (widen j (std_mono le_sup_right)), fun u le => ?_⟩
  filter_upwards [a u le, b u le, eventually_takes i h.acts (u + w), eventually_takes j k.acts (u + w)] with t a b x y
  rw [x.acts.act_add y.acts]; exact (act_add_le ..).trans (sup_le a b)

theorem mul_const (h : Sect Y U B v w f) {c : Bop K} (j : c.lattice ≤ ball 0) (o : c.On U) : Sect Y U B v w (f * fun _ => c) := by
  obtain ⟨r, i, a⟩ := h.base
  have k : Y.gauss.Integral 0 fun _ => c := .const (Generate.norm_le.2 j)
  refine ⟨h.off, h.fam, fun y => (h.on y).mul o, r, i.mul k (by simp), fun u le => ?_⟩
  have y : Takes Y (fun _ => c) (std n (u + w)) (std n (u + w)) := takes k (fun _ => o.mono h.off.subset_compl_left) (by simp)
  filter_upwards [a u le, eventually_takes i h.acts (u + w)] with t a x
  grw [x.acts.act_mul y.acts, act_comp, y.ball]; exact a

theorem sum {f : α → _} {F : Finset α} (d : Disjoint Y.sites U) (b : Fam Y U B) (h : ∀ a ∈ F, Sect Y U B v w (f a)) : Sect Y U B v w (∑ a ∈ F, f a) :=
  sum_induction _ _ (fun _ _ => add) ⟨d, b, fun _ => .zero, 0, .zero, fun _ _ => .of_forall (by simp)⟩ h

theorem pw (d : Disjoint Y.sites U) (b : Fam Y U B) {θ} (p : 0 ≤ θ) : Sect Y U B v 0 (pw θ) := by
  simpa using (one (v := v) d b).mul_const (c := Bop.power K θ) ((Bop.deep_iff.1 (Bop.Deep.power θ)).trans (ball_le_ball p)) (by simpa using Off.pw (K := K) (t := θ) (S := Uᶜ) ())

end Sect

end SteinbergForms.Canonical.Folding.Flats
