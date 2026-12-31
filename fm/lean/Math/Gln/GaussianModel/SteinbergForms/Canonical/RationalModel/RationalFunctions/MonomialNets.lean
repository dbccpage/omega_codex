import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Frames

noncomputable section

namespace SteinbergForms.Canonical.Model.Const
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open Filling.Divisor (std)
open PairedFactors (dep)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {θ ε : ℝ} {I J : Type} [Fintype I] [Fintype J] {u v w : Fin 2 → ℝ}
  {f g : Y.Pt → Bop K} {s : J → Y.Pt → Bop K}
set_option linter.unusedSectionVars false

@[scoped simp] theorem height_coord (k i) (t : ℝ) : Y.gauss.height (.single (.coord k i) t) = 0 := by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]

def IsNet (e : ℝ) (v : Fin 2 → ℚ) (m : J → Poles n) : Prop :=
  ∀ P : Filling.Divisor n → Prop, (∀ X k, ∀ δ ≥ (0 : ℝ), n * δ ≤ Divisor.deg X k → (∀ i, P (X - .single (.coord k i) δ)) → P X) →
    ∀ X, (∀ k, v k + e ≤ Divisor.deg X k) → (∀ j, P (X - (m j).div)) → P X

variable (n) in
def HasNet (e : ℝ) (v : Fin 2 → ℚ) : Prop := 0 ≤ v ∧ ∃ (J : Type) (_ : Fintype J) (m : J → Poles n), (∀ j, 0 ≤ (m j).div ∧ Poles.deg (m j) = v ∧ 0 ≤ m j) ∧ IsNet e v m

variable (n) in
theorem hasNet (p : 0 < ε) {v} (z : 0 ≤ v) : HasNet n ε v := by
  let N : AddSubmonoid (Fin 2 → ℚ) := ⟨⟨{v | HasNet n ε v}, fun {u v} ⟨p, I, _, a, h, x⟩ ⟨q, J, _, b, k, y⟩ => ⟨add_nonneg p q, I × J, inferInstance, fun j => a j.1 + b j.2,
    fun j => by simp [h, k, add_nonneg], fun P step X l all => x P step X (fun k => (l k).trans' (by simpa using q k)) fun i => y P step _
      (fun k => by have := l k; simp [Poles.deg_div, h] at this ⊢; linarith) fun j => by simpa [sub_sub] using all (i, j)⟩⟩,
    le_rfl, Unit, inferInstance, 0, by simp, fun _ _ _ _ h => by simpa using h ()⟩
  rw [← Finset.univ_sum_single v]
  refine N.sum_mem fun k _ => ?_
  obtain ⟨M, pos, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (n * v k : ℝ)).eventually_le_const p)).exists
  have q : 0 ≤ v k / M := div_nonneg (z k) (by simp)
  rw [show Pi.single k (v k) = M • (Pi.single k (v k / M) : Fin 2 → ℚ) by rw [← Pi.single_smul', nsmul_eq_mul, mul_div_cancel₀]; positivity]
  refine N.nsmul_mem ?_ M
  replace small : n * (v k / M : ℚ) ≤ ε := by simpa [mul_div_assoc] using small
  generalize v k / M = δ at q small
  have q' : (0 : ℝ) ≤ δ := mod_cast q
  exact ⟨Pi.single_nonneg.2 q, Fin n, inferInstance, fun i => Pi.single k (Pi.single i δ), by simp [q], fun P step X l all =>
    step X k δ q' (by have := l k; simp at this; linarith) (by simpa using all)⟩

theorem Rules.exists_sum (R : Rules Y) {D : Poles n} (z : 0 ≤ Poles.deg D) (p : 0 < ε) (h : Y.Integral D.div f) : ∃ (J : Type) (_ : Fintype J) (G x : J → _),
    (∀ j, (G j ∈ R.ring ∧ Y.Integral D.div (G j)) ∧ Y.Integral (std n fun _ => ε) (x j)) ∧ f =ᶠ[Y.large] G ⬝ᵥ x := by
  classical
  obtain ⟨-, J, _, m, d, net⟩ := hasNet n p z
  choose a mem b _ e using fun j => R.unit (D := D - m j) (by simp [d])
  obtain ⟨x, i, e⟩ := net (fun X => Y.gauss.height X = 0 → ∀ f, Y.Integral X f → ∃ x : J → _, (∀ j, Y.Integral (std n fun _ => ε) (x j)) ∧ f =ᶠ[Y.large] a ⬝ᵥ x)
    (fun X k δ p l ih z f h => by
      obtain ⟨g, i, e⟩ := Y.graded.exists_sum (k := k) (e := fun _ => δ) (fun _ => rfl) (fun _ => p) (by simpa) Set.countable_empty (Fibre.integral_iff.2 h) (off_empty _)
      choose x int eq using fun j => ih j (by simpa) (g j) (Fibre.integral_iff.1 ((i j).1.mono (by simp)).integral)
      refine ⟨∑ j, x j, fun j => Fibre.integral_iff.1 (by rw [Finset.sum_apply]; exact .sum fun i _ => Fibre.integral_iff.2 (int i j)), e.trans ?_⟩
      rw [dotProduct_sum]; exact eventuallyEq_sum fun j _ => eq j)
    (D.div + std n fun _ => ε) (by simp [Poles.deg_div]) (fun j _ f h => ⟨Pi.single j (b j * f), fun i => by
      rw [Pi.single_apply]; split; exacts [(e j).right.mul h (by simp), .zero], (e j).mul.mono fun y (h : a j y * b j y = 1) => by simp [← mul_assoc, h]⟩)
    (by simp) f (widen h (le_add_of_nonneg_right (Divisor.std_nonneg fun _ => p.le)) (by simp) (by simp))
  exact ⟨J, ‹_›, a, x, fun j => ⟨⟨mem j, widen (‹∀ j, Y.Inverse _ (a j) _› j).left (by simp [d]) (by simp) (by simp)⟩, i j⟩, e⟩

theorem IsNet.onto {m : J → Poles n} {v} {D : J → _} {a b : J → _} (net : IsNet ε v m) (le : ∀ k, v k + ε ≤ u k + w k) (h : ∀ j, D j ∈ Set.Icc 0 (m j).div)
    (z : ∀ j, Y.gauss.height (D j) = 0) (e : ∀ j, Y.Inverse (std n w - D j) (a j) (b j)) (oa : ∀ j, Off Y.sites (a j)) (ob : ∀ j, Off Y.sites (b j)) :
    lat (Y.frame _) ≤ image Y u (u + w) a := by
  refine le_trans ((Y.act_self (lat_le_sub _)).ge.trans (act_mono _ (lat_le_ball _))) <|
    net (fun X => X ≤ std n (u + w) → (Y.act X _ 1).act (ball 0) ≤ image Y u (u + w) a) (fun X k t p l ih le => ?_) (std n (u + w)) (by simpa using le) (fun j l => ?_) le_rfl
  · rw [← act_lat (.one le), ← Y.gauss_lattice, Y.graded.lattice_eq (k := k) (e := fun _ => t) (fun _ => rfl) (fun _ => p) (by simpa), act_finsetSup]
    refine Finset.sup_le fun i _ => ?_
    have q : 0 ≤ Finsupp.single (Wall.coord k i) t := by simpa
    rw [Y.gauss.lattice_inf_part q (sub_add_cancel ..), height_coord, neg_zero, twist_zero, ← act_comp, ← (Frames.Acts.one le).act_mul (.one (sub_le_self _ q)), mul_one]
    exact (act_mono _ (by simp [Y.gauss_lattice])).trans (ih i ((sub_le_self _ q).trans le))
  have i : Y.Integral (std n u - (std n (u + w) - (m j).div)) (b j) :=
    widen (e j).right (((neg_sub ..).trans_le (sub_le_sub_right (h j).2 _)).trans_eq (by simp; abel)) (by simp [z]) (by simp)
  have x : Y.Acts (std n u) (std n (u + w)) (a j) := ⟨Y.forms_mono (by simpa using (h j).1) (e j).left.mem, oa j⟩
  rw [← Y.gauss.act_congr (x.mul ⟨i.mem, ob j⟩) (.one l) (e j).mul, x.act_mul ⟨i.mem, ob j⟩, act_comp]
  exact Finset.le_sup_of_le (Finset.mem_univ j) (act_mono _ (Y.act_le i (ob j)))

variable (Y) in
theorem exists_onto (p : ∀ k, 0 < u k) {δ : ℚ} (z : 0 ≤ δ) : ∃ (J : Type) (_ : Fintype J) (s : J → _), (∀ j, Form Y (fun _ => δ) (s j)) ∧
    lat (Y.frame _) ≤ image Y u (u + fun _ => (δ : ℝ)) s := by
  obtain ⟨ε, pos, le⟩ := (eventually_all.2 fun k => eventually_le_nhds (p k)).exists_gt
  obtain ⟨-, J, _, m, d, net⟩ := hasNet n pos (v := fun _ => δ) fun _ => z
  choose a b e oa ob using fun j => Y.exists_unit (D := (std n fun _ => (δ : ℝ)) - (m j).div) (by ext; simp [Poles.deg_div, d]) Y.countable
  exact ⟨J, ‹_›, a, fun j => ⟨widen (e j).left (by simp [d]) (by simp) (by simp), oa j⟩, net.onto (u := u) (w := fun _ => δ) (D := (m · |>.div)) (fun k => by linarith [le k]) (by simp [d]) (by simp) e oa ob⟩

theorem frame_mono (l : u ≤ w) : rk (Y.frame (std n u)) ≤ rk (Y.frame (std n w)) := by
  simp only [Y.rk_frame]; exact mul_le_mul_of_nonneg_left (Divisor.volume_le (by simpa)) Y.unit_pos.le

@[fun_prop] theorem continuous_frame {f : ℝ → Fin 2 → ℝ} (h : Continuous f) : Continuous fun t => rk (Y.frame (std n (f t))) := by
  simp only [Y.rk_frame, Divisor.volume, Divisor.deg_std]; fun_prop

namespace Form

theorem mono (h : Form Y v f) (l : v ≤ w) : Form Y w f := ⟨widen h.1 (std_le l), h.2⟩
theorem mul (h : Form Y u f) (k : Form Y v g) (e : u + v = w := by first | rfl | abel1) : Form Y w (f * g) := ⟨h.1.mul k.1 (by simp [← e]), h.2.mul k.2⟩
theorem acts (h : Form Y v f) (e : u + v = w := by first | rfl | abel1) : Y.Acts (std n u) (std n w) f := ⟨by simpa [← e] using h.1.mem, h.2⟩

theorem act_le (h : Form Y v f) (e : u + v = w := by first | rfl | abel1) : (Y.act (std n u) (std n w) f).act (ball 0) ≤ lat (Y.frame _) :=
  le_inf ((h.acts e).act_le_sub _) (Y.act_le (by simpa [← e] using h.1) h.2)

end Form

theorem image_le (h : ∀ j, Form Y v (s j)) (e : u + v = w := by first | rfl | abel1) : image Y u w s ≤ lat (Y.frame _) := Finset.sup_le fun j _ => (h j).act_le e

theorem le_image (s : J → _) (j) : (Y.act (std n u) (std n w) (s j)).act (ball 0) ≤ image Y u w s := Finset.le_sup_of_le (Finset.mem_univ j) le_rfl

theorem gap_eq (h : ∀ j, Form Y v (s j)) (p : 0 ≤ θ) : gap Y θ u v s = len (lat (Y.frame _)) (image Y u (u + v) s ⊔ ball θ) := by
  have := len_eq_of_le_left (image_le (u := u) h rfl) (ball θ)
  rw [len_lat_ball _ p] at this; unfold gap; linarith

theorem len_image_eq (h : ∀ j, Form Y v (s j)) (l : v ≤ w) : len (image Y u (u + w) s) (ball θ) = len (image Y u (u + v) s) (ball θ) := by
  have key {v} (h : ∀ j, Form Y v (s j)) (l : v ≤ w) : len (image Y u (u + v) s) (ball θ) =
      len (Finset.univ.sup fun j => (Y.gauss.onJets (std n (u + w)) (s j)).act ((Y.gauss.jet (std n u) _).act (ball 0))) (ball θ) := by
    have i := image_le (u := u) h rfl
    rw [← len_inf_of_le (i.trans (lat_le_sub _)), inf_comm, ← jet_into Y (add_le_add le_rfl l), inf_comm, len_inf_of_le (i.trans (lat_le_sub _)),
      ← FilledFibreForms.len_act_eq _ _ _ (Y.gauss.jet_within _ (by simpa [Y.gauss_lattice] using i.within)), image, act_finsetSup]
    simp only [fun j => Y.gauss.act_jet ((h j).acts (u := u) rfl)]
  rw [key h l, key (h · |>.mono l) le_rfl]

theorem image_mul_le (h : ∀ j, Form Y v (s j)) (k : Form Y 0 f) : image Y u (u + v) (s · * f) ≤ image Y u (u + v) s := Finset.sup_mono_fun fun j _ => by
  rw [((h j).acts rfl).act_mul (k.acts (u := u)), act_comp]; exact act_mono _ (k.act_le.trans (lat_le_ball _))

theorem image_unit (h : ∀ j, Form Y v (s j)) {f g : J → _} (e : ∀ j, Y.Inverse 0 (f j) (g j)) (o : ∀ j, Off Y.sites (f j) ∧ Off Y.sites (g j)) :
    image Y u (u + v) (s * f) = image Y u (u + v) s := Finset.sup_congr rfl fun j _ => by
  have k : Y.Acts (std n u) (std n u) (f j) := ⟨by simpa using (e j).left.mem, (o j).1⟩
  rw [Pi.mul_apply, ((h j).acts rfl).act_mul k, act_comp, ← act_lat k, ← Y.gauss_lattice,
    Forms.Inverse.act_lattice (by simpa using e j) Y.gauss rfl (o j).1 (o j).2, Y.gauss_lattice, act_lat ((h j).acts rfl)]

theorem exists_multiple {d e} (h : ∀ j, Form Y w (s j)) (k : Form Y v f) (eq : d + v = e + w) (p : 0 ≤ θ) : ∃ (c : _) (x : J → _), Form Y d c ∧ (∀ j, Form Y e (x j)) ∧
    Above Y θ (f * c + s ⬝ᵥ x) ∧ rk (Y.frame (std n d)) * (θ - Y.gauss.length 0 θ c) ≤ len ((Y.act (std n d) _ f).act (ball 0)) (image Y e (e + w) s ⊔ ball θ) := by
  obtain ⟨x, i, z, l⟩ := Y.gauss.exists_solution (A := Unit) (D := fun j : Option J => std n (j.elim d fun _ => e)) (F := fun _ => std n (e + w)) (t := fun _ => θ)
    (c := fun _ j => j.elim f s) (fun _ => Option.rec (k.acts eq) (h · |>.acts rfl)) none
    (Z := lat (Y.frame (std n d)) ⊓ (Y.act (std n d) _ f).submodulePreimage (image Y e (e + w) s ⊔ ball θ)) fun z ⟨a, m⟩ => by
    obtain ⟨_, m, b, deep, sum⟩ := Lin.Sub.mem_sup.1 ((mem_preact _).1 m)
    have frame : b ∈ sub (Y.frame _) := (eq_sub_of_add_eq' sum).symm ▸ sub_mem ((k.acts eq).act_le_sub _ ((mem_act _).2 ⟨z, a, rfl⟩)) (image_le h rfl m).1
    obtain ⟨y, my, rfl⟩ := FilledFibreForms.exists_sum_eq m
    choose x mem e using fun j => (mem_act _).1 ((act_lat ((h j).acts (u := e) rfl)).ge (my j))
    refine ⟨Option.rec z (-x ·), rfl, by simp only [Y.gauss_lattice]; exact Option.rec a (neg_mem <| mem ·), fun _ => ?_⟩
    rw [Fintype.sum_option, Y.gauss_lattice, twist_lat]
    convert (show b ∈ sub (Y.frame _) ⊓ ball θ from ⟨frame, deep⟩) using 1
    change sub.onMap (Y.act (std n d) _ f) z + ∑ j, sub.onMap (Y.act _ _ (s j)) (-x j) = _
    simp [e]; exact add_neg_eq_of_eq_add (sum.symm.trans (add_comm ..))
  refine ⟨x none, (x ·), (i none).imp_left Fibre.integral_iff.1, fun j => (i j).imp_left Fibre.integral_iff.1,
    (z ()).ae.mono fun y h => deep_iff.2 (by simpa [Fintype.sum_option, dotProduct] using h), ?_⟩
  replace l : len (lat (Y.frame (std n d)) ⊓ _) (twist θ (Y.gauss.lattice (std n d))) ≤ rk (Y.frame (std n d)) * Y.gauss.depth (std n d) θ _ := l θ
  have t := len_triangle (lat (Y.frame (std n d))) (lat (Y.frame _) ⊓ (Y.act (std n d) _ f).submodulePreimage (image Y e (e + w) s ⊔ ball θ)) (ball θ)
    ⟨θ, le_inf (twist_le _ p) (act_le_iff.1 (le_sup_of_le_right (by rw [act_twist, act_lat (k.acts eq)]; simpa using (twist θ).mono ((k.act_le eq).trans (lat_le_ball _)))))⟩
  rw [len_lat_ball _ p, len_inf, ← FilledFibreForms.len_act_eq _ _ _ (by rw [act_lat (k.acts eq)]; within [k.act_le eq]), act_lat (k.acts eq)] at t
  rw [Y.gauss_lattice, twist_lat, inf_comm _ (ball θ), len_inf_of_le (inf_le_of_left_le (lat_le_sub _))] at l
  simp only [Frames.List.depth, height_std, neg_zero, sub_zero] at l; linarith

end SteinbergForms.Canonical.Model.Const
