import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Lemmas

namespace SteinbergForms.Canonical.Generators
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Finset
open SteinbergRankThree (Bop)
open Filling.Divisor (std)

variable {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {u v w : Fin 2 → ℝ} {M N : ℕ} {θ d : ℝ} {ι : Type} [Fintype ι]

variable (Y) in
def Spanning (u w : Fin 2 → ℝ) (M : ℕ) : Prop := ∀ S : Set Site, S.Countable → ∃ (J : Type) (_ : Fintype J) (a : J → Y.Pt → Bop K), Fintype.card J = M ∧ IsRow Y w a ∧
  (∀ j, Off S (a j)) ∧ ∀ v ≥ u, ∀ t, v + w = t → lat (Y.frame (std n t)) ≤ univ.sup fun j => (Y.act (std n v) (std n t) (a j)).act (ball 0)

theorem acts_std {a t} (h : Y.Integral (std n w) a ∧ Off Y.sites a) (e : v + w = t) : Y.Acts (std n v) (std n t) a := .of_mem h.1.1 h.2 (by simp [← e])

theorem Spanning.zero : Spanning Y u 0 1 := fun _ _ =>
  ⟨Unit, inferInstance, 1, rfl, fun _ => ⟨by simpa using .one, .one⟩, fun _ => .one, fun v _ t e => by
    obtain rfl : v = t := by simpa using e
    simp [act_one_ball]⟩

theorem Spanning.add (h : Spanning Y u v M) (k : Spanning Y u w N) (p : 0 ≤ v) : Spanning Y u (v + w) (M * N) := fun S s => by
  obtain ⟨I, _, a, rfl, ra, oa, h⟩ := h S s
  obtain ⟨J, _, b, rfl, rb, ob, k⟩ := k S s
  refine ⟨I × J, inferInstance, fun j => b j.2 * a j.1, by simp, fun j => ⟨(rb _).1.mul (ra _).1 (by simp [add_comm]), (rb _).2.mul (ra _).2⟩, fun _ => (ob _).mul (oa _),
    fun x l t e => ?_⟩
  rw [← add_assoc] at e
  refine (k _ (le_add_of_le_of_nonneg l p) t e).trans (Finset.sup_le fun j _ => ?_)
  grw [← act_lat (acts_std (rb j) e), h x l _ rfl, act_finsetSup]
  exact Finset.sup_le fun i _ => le_sup_of_le (mem_univ (i, j)) (by rw [(acts_std (rb j) e).act_mul (acts_std (ra i) rfl), act_comp])

theorem Spanning.single {k e} (p : 0 ≤ e) (l : n * e ≤ u k) : Spanning Y u (Pi.single k e) n := fun S s => by
  have z (i : Fin n) : 0 ≤ Finsupp.single (Wall.coord k i) e := by simpa
  have flat (i : Fin n) : Y.gauss.height (.single (.coord k i) e) = 0 := by rw [← Finsupp.smul_single_one, _root_.map_smul, Y.gauss_height, smul_zero]
  choose a b inv oa ob using fun i : Fin n => Y.exists_unit (D := std n (Pi.single k e) - .single (.coord k i) e) (by simp) (Y.countable.union s)
  refine ⟨_, inferInstance, a, by simp, fun i => ⟨?_, (oa i).left⟩, (oa · |>.right), fun v le t eq => ?_⟩
  · exact one_mul (a i) ▸ (Fibre.integral_iff.1 (flat i ▸ Y.gauss.vanishes_one (z i)).integral).mul (inv i).left
  rw [← Y.gauss_lattice]
  refine (Y.graded.lattice_eq (k := k) (fun _ => rfl) (fun _ => p) (by simp [← eq]; linarith [le k])).trans_le (sup_mono_fun fun i _ => ?_)
  have j : Y.Inverse (std n t - .single (.coord k i) e - std n v) (a i) (b i) := by convert inv i using 1; simp [← eq]; abel
  rw [Y.gauss.lattice_inf_part (z i) (sub_add_cancel ..), flat, neg_zero, twist_zero, ← j.act_lattice Y.gauss (by simp [← eq]) (oa i).left (ob i).left, ← act_comp,
    ← (Frames.Acts.one (sub_le_self _ (z i))).act_mul ⟨j.left.1, (oa i).left⟩, one_mul, Y.gauss_lattice]
  exact act_mono _ (lat_le_ball _)

variable (Y) in
theorem exists_spanning (p : ∀ k, 0 < u k) (v) : ∃ M, ∀ w ∈ Set.Icc 0 v, Spanning Y u w M := by
  obtain ⟨r, z, l⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun k => (tendsto_const_div_atTop_nhds_zero_nat (n * v k)).eventually_le_const (p k))).exists
  refine ⟨(n * n) ^ r, fun w m => ?_⟩
  have q k : 0 ≤ w k / r := div_nonneg (m.1 k) r.cast_nonneg
  have one k : Spanning Y u (Pi.single k (w k / r)) n := .single (q k) (by grw [m.2 k, ← l k, mul_div_assoc])
  have all (j : ℕ) : Spanning Y u (j • (Pi.single 0 (w 0 / r) + Pi.single 1 (w 1 / r))) ((n * n) ^ j) := by
    induction j with
    | zero => simpa using .zero
    | succ j h => rw [succ_nsmul', pow_succ']; exact ((one 0).add (one 1) (by simp [q])).add h (add_nonneg (by simp [q]) (by simp [q]))
  convert all r using 1; ext k; fin_cases k <;> simp <;> field_simp

theorem exists_generating (p : ∀ k, 0 < u k) (z : 0 ≤ w) (q : 0 ≤ θ) : ∃ (J : Type) (_ : Fintype J) (a : Matrix Unit J _), IsMat Y w a ∧
    θ * rk (Y.frame (std n (u + w))) ≤ len ((onFrames Y u (u + w) a).act (ball 0)) (ball θ) := by
  obtain ⟨J, _, a, -, r, -, h⟩ := (exists_spanning Y p w).choose_spec w ⟨z, le_rfl⟩ ∅ (by simp)
  have i : (univ.sup fun j => (Y.act (std n u) (std n (u + w)) (a j)).act (ball 0)) ≤ ball 0 := Finset.sup_le fun j _ => Y.act_le (by simpa using (r j).1) (r j).2
  refine ⟨J, inferInstance, .of fun _ => a, fun _ => r, ?_⟩
  rw [← len_lat_ball _ q]; exact (len_mono_left (h u le_rfl _ rfl) _ (torsion i le_rfl)).trans (len_matrix_row (fun (_ : Unit) j => Y.act (std n u) _ (a j)) i).ge

variable (Y) in
theorem exists_colength_le (p : ∀ k, 0 < w k) (t) : ∃ M : ℕ, ∀ {ι : Type} [Fintype ι] {a : ι → _}, IsRow Y w a → ∀ θ u v, w ≤ u → u ≤ v → v ≤ t →
    len (lat (Y.frame _)) (ideal Y w a v ⊔ ball θ) ≤ M * len (lat (Y.frame _)) (ideal Y w a u ⊔ ball θ) := by
  refine (exists_spanning Y p t).imp fun M h ι _ a ra θ u v wu uv vt => ?_
  obtain ⟨S, s, o⟩ := Y.exists_sites fun j => ⟨_, (ra j).1.1⟩
  obtain ⟨J, _, b, rfl, rb, ob, h⟩ := h (v - u) ⟨sub_nonneg.2 uv, (sub_le_self v fun k => (p k).le.trans (wu k)).trans vt⟩ S s
  have i j : (Y.act (std n u) (std n v) (b j)).act (ball 0) ≤ ball 0 := Y.act_le (by simpa using (rb j).1) (rb j).2
  have f j (_ : j ∈ univ) := torsion (i j) (le_sup_right : ball θ ≤ ideal Y w a v ⊔ _)
  rw [← nsmul_eq_mul]
  refine ((len_mono_left (h u wu v (by simp)) _ (finsetSup_within_iff.2 f)).trans (len_finsetSup_le _ _ _ f)).trans (sum_le_card_nsmul _ _ _ fun j m => ?_)
  replace f := f j m
  rw [← act_lat (acts_std (rb j) (add_sub_cancel ..))] at f ⊢
  rw [len_image _ _ _ f]
  refine len_mono_right _ (act_le_iff.1 ?_) (torsion (lat_le_ball _) le_sup_right)
  rw [act_sup, ideal, act_finsetSup]
  refine sup_le_sup (sup_mono_fun fun k _ => ?_) (act_ball_le (i j) θ)
  rw [← act_comp, ← (acts_std (rb j) (add_sub_cancel ..)).act_mul (ra.acts u k), ((ob j).commute (o k)).eq, (ra.acts v k).act_mul (acts_std (rb j) (by abel)), act_comp]
  exact act_mono _ (Y.act_le (by simpa using (rb j).1) (rb j).2)

theorem size_eq_depth {c} (h : Y.Integral (std n u) c) (θ) : size Y θ (Bop.val <| c ·) = Y.gauss.depth (std n u) θ c := by
  rw [← (Fibre.integral_iff.2 h).length_eq (s := -1) (by simp)]; simp [size, clip, Frames.List.length, lenIn, Bop.lattice]

theorem exists_common {c : ι → _} (h : IsRow Y u c) (p : 0 ≤ θ) (unit : ∀ i, θ - d ≤ size Y θ (Bop.val <| c i ·)) (v) : ∃ (r : ι → _) (z : _), IsRow Y v r ∧
    (Y.Integral (std n (v + u)) z ∧ Off Y.sites z) ∧ (∀ᶠ y in Y.gauss.mean.ae, ∀ i, ((c i * r i - z) y).lattice ≤ ball θ) ∧
      rk (Y.frame (std n (v + u))) * (θ - size Y θ (Bop.val <| z ·)) ≤ Fintype.card ι * (θ * rk (Y.frame (std n (v + u))) - rk (Y.frame (std n v)) * (θ - d)) := by
  classical
  have int i : Y.gauss.Integral (std n (v + u) - std n v) (c i) := Fibre.integral_iff.2 (by simpa using (h i).1)
  let L := Y.gauss.lattice (std n (v + u))
  let I i := (Y.act (std n v) (std n (v + u)) (c i)).act (Y.gauss.lattice _) ⊔ twist θ L
  obtain ⟨s, form, small, big⟩ := Y.gauss.exists_solution (D := fun j : Option ι => j.elim (std n (v + u)) fun _ => std n v) (F := fun _ : ι => std n (v + u)) (t := fun _ => θ)
    (c := fun i j => j.elim (-1) fun j => if j = i then c i else 0) (fun i => Option.rec (Frames.Acts.one le_rfl).neg fun j => by
      dsimp only [Option.elim]; split; exacts [acts_std (h i) rfl, .zero]) none (Z := L ⊓ univ.inf I) fun (z : Fin (Y.dim (std n (v + u))) → _) m => by
      choose _ a b k e using fun i => mem_sup.1 (inf_le (f := I) (mem_univ i) m.2)
      choose x l f using fun i => (mem_act _).1 (a i)
      refine ⟨Option.rec z x, rfl, Option.rec m.1 l, fun i => ?_⟩
      rw [Fintype.sum_option]
      change Y.app (std n (v + u)) (std n (v + u)) (-1) z + ∑ j, Y.app (std n v) (std n (v + u)) (if j = i then c i else 0) (x j) ∈ _
      rw [Fintype.sum_eq_single i fun j k => by simp [k, Frames.app]]
      convert neg_mem (k i) using 1
      have := Y.app_self (Y.gauss.lattice_le_sub (std n (v + u)) m.1)
      simp only [Frames.app, ite_true, f, (Frames.Acts.one le_rfl).act_neg] at this ⊢
      rw [eq_sub_of_add_eq' (e i)]; simp [this, neg_add_eq_sub]
  replace form j := (form j).imp_left Fibre.integral_iff.1
  refine ⟨s ∘ some, s none, (form <| some ·), form none, eventually_all.2 fun i => by simpa using (show Y.gauss.Vanishes (std n (v + u)) θ (c i * s i - s none) by
    simpa [Fintype.sum_option, neg_add_eq_sub] using small i).ae, ?_⟩
  have top : len L (twist θ L) = θ * rk (Y.frame (std n (v + u))) := by rw [len_frame (Y.gauss_lattice _).le, Y.gauss_lattice, len_lat_ball _ p]
  have split := len_eq_of_le_right L (Finset.le_inf (s := univ) (f := I) fun _ _ => le_sup_right) ⟨θ, le_rfl⟩
  have sum := (len_finsetInf_le univ L I fun _ _ => ⟨θ, le_sup_right⟩).trans (sum_le_card_nsmul _ _ (len L (twist θ L) - rk (Y.frame (std n v)) * (θ - d)) fun i _ => by
    have k := Y.gauss.le_len_act (int i) (h i).2 θ
    rw [show std n (v + u) - std n v = std n u by simp] at k
    have := rk_nonneg (Y.frame (std n v))
    grw [← size_eq_depth (h i).1, ← unit] at k
    linarith [len_eq_of_le_left (Y.gauss.act_le_lattice (int i) (h i).2) (twist θ L) ⟨θ, le_rfl⟩])
  have big : len (L ⊓ univ.inf I) (twist θ L) ≤ rk (Y.frame (std n (v + u))) * Y.gauss.depth (std n (v + u)) θ (s none) := big θ
  rw [size_eq_depth (form none).1]; rw [top] at split sum; simp only [card_univ, nsmul_eq_mul] at sum; linarith

end SteinbergForms.Canonical.Generators
