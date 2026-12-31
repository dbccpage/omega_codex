import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.FrameForms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.SectionForms
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas

namespace SteinbergForms.Canonical.Folding.Generate
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors Finset
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg)
open Tame (wt)
open SteinbergForms.Atom (rg range_mul_eq_image)
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ α : Type} [Finite ι] [Finite κ] [Finite μ] [Fintype α] {S U V : Set Site} {e δ θ : ℝ}
set_option linter.unusedSectionVars false

theorem nearly_preact {f : K.Map ι κ} {M N} (h : Nearly δ e (f.act M) N) : Nearly δ e M (f.submodulePreimage N) :=
  Nearly.of_le_left (Y := f.submodulePreimage (f.act M)) (by simpa only [Lin.Map.submodulePreimage, Lin.Map.preimage] using h.relPreimage _) (act_le_iff.1 le_rfl)

theorem exists_lift {a : K.Map ι μ} {b : K.Map κ μ} {Z} (l : a.act (ball 0) ≤ b.act (ball 0) ⊔ sub Z) :
    ∃ c : K.Map ι κ, c.act (ball 0) ≤ ball 0 ∧ (a - b.comp c).range ≤ Z := by
  obtain ⟨π, i, rfl, -⟩ := exists_projector Z
  have z : (1 - π).comp π = 0 := by ext1 x; simpa [sub_eq_zero] using congr($i x).symm
  obtain ⟨c, j, k⟩ := SteinbergRankThree.exists_comp_of_act_le (a := (1 - π).comp a) (b := (1 - π).comp b) (by
    grw [act_comp, l, act_sup, act_sub, ← Lin.Map.image_comp, z, act_comp]; simp)
  exact ⟨c, j, Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨a x - b (c x), trivial, by
    have := congr($k x); simp at this ⊢; linear_combination (norm := abel) this⟩)⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {f P : Y.Pt → Bop K} {B : Y.Pt → K.Sub Unit} {D E : Filling.Divisor n}

theorem act_lat (h : Y.Acts D E f) : (Y.act D E f).act (lat (Y.frame D)) = (Y.act D E f).act (ball 0) := by
  refine le_antisymm (act_mono _ (lat_le_ball _)) ?_
  nth_rw 1 [← h.comp_one, act_comp]
  exact act_mono _ (le_inf ((Frames.Acts.one le_rfl).act_le_sub _) (Y.act_le (by simpa using .one) .one))

variable (Y D E f) in
structure Takes : Prop where
  integral : Y.gauss.Integral (E - D) f
  off : Off Y.sites f

theorem Takes.acts (h : Takes Y f D E) : Y.Acts D E f := ⟨h.1.1, h.2⟩

theorem Takes.le (h : Takes Y f D E) : (Y.act D E f).act (ball 0) ≤ lat (Y.frame E) := le_inf (h.acts.act_le_sub _) (Y.act_le (Fibre.integral_iff.1 h.1) h.2)

theorem Takes.ball (h : Takes Y f D E) : (Y.act D E f).act (ball 0) ≤ ball 0 := h.le.trans (lat_le_ball _)

theorem takes {F} (h : Y.gauss.Integral F f) (o : Off Y.sites f) (l : F + D ≤ E) (z : Y.gauss.height F = Y.gauss.height (E - D) := by simp) : Takes Y f D E :=
  ⟨widen h (le_sub_iff_add_le.2 l) z, o⟩

theorem range_le_sections (h : Y.Acts D E f) (b : Fam Y V B) (l : ∀ y, rg (f y) ≤ B y) : (Y.act D E f).range ≤ sections Y E B := by
  have e := b.reads.sections_preimage h
  simp only [top_unique (Lin.Map.image_le_iff.1 (l _)), sections, Reads.top.value_eq] at e
  rw [← h.image_frame]; exact Lin.Map.image_le_iff.2 (le_trans (by simp) (e.trans_le inf_le_right))

theorem plain (b : Fam Y V B) (c : V.Countable) (d : Disjoint Y.sites V) : Atom.Plain B :=
  ⟨.of_near (fun e p => let ⟨Φ, l⟩ := b.reads e p; ⟨_, Cover.Lengths.approx_formula Φ, by simpa using (le_add_of_nonneg_right dist_nonneg).trans l⟩) le_rfl, V, c, d, b.on⟩

set_option maxHeartbeats 400000 in
theorem exists_solution {g : α → _} {x u t} (b : Fam Y V B) (cV : V.Countable) (d : Disjoint Y.sites V) (hg : ∀ i, Takes Y (g i) (wt n x) (wt n t)) (hP : Takes Y P (wt n u) (wt n t))
    (h : ∀ i, Nearly 0 e ((Y.act (wt n x) (wt n t) (g i)).act (ball 0)) ((Y.act (wt n u) _ P).act (ball 0) ⊔ sub (sections Y _ B))) (p : 0 < θ) (q : 0 < δ) :
    ∃ (c : _) (z : α → _), Y.gauss.Integral (wt n x) c ∧ θ * (rk (Y.frame (wt n x)) - Fintype.card α * e) ≤ rk (Y.frame (wt n x)) * Y.gauss.length 0 θ c ∧
      ∀ i, Y.gauss.Integral (wt n u) (z i) ∧ (Y.gauss.mean fun y => exc (rg ((g i * c - P * z i) y)) (B y)) ≤ δ := by
  classical
  obtain ⟨C, eq⟩ := FilledFibreForms.exists_act_ball (M := lat (Y.frame (wt n x)) ⊓ univ.inf fun i =>
    (Y.act (wt n x) (wt n t) (g i)).submodulePreimage ((Y.act (wt n u) _ P).act (ball 0) ⊔ sub (sections Y _ B))) (inf_le_left.trans (lat_le_ball _)).within
  have near : Nearly 0 (Fintype.card α * e) (lat (Y.frame (wt n x))) (C.act (ball 0)) := by
    rw [eq]; exact (nearly_inf (fun i => (nearly_preact (h i)).of_le_left (lat_le_ball _)) univ).inf_self.mono (by simp) le_rfl
  have lC := eq.trans_le inf_le_left
  choose Z iZ lands using fun i => exists_lift (a := (Y.act (wt n x) (wt n t) (g i)).comp C) (b := Y.act (wt n u) _ P) (Z := sections Y _ B) <| by
    rw [act_comp, eq, act_le_iff]; exact inf_le_of_right_le (inf_le (mem_univ i))
  let N (i) := (Y.act (wt n x) (wt n t) (g i)).comp C - (Y.act (wt n u) _ P).comp (Z i)
  have iN (i) : (N i).act (ball 0) ≤ lat (sections Y _ B) := le_inf (span_le_iff.1 (by simpa using lands i)) <|
    (act_sub_le ..).trans (sup_le (by grw [act_comp, lC, lat_le_ball, (hg i).ball]) (by grw [act_comp, iZ, hP.ball]))
  have top (D) : sections Y D (fun _ => ⊤) = Y.frame D := by simp [sections, Reads.top.value_eq]
  have one (D) : Takes Y 1 D D := takes .one .one (by simp)
  have single {f D} (h : Takes Y f D (wt n t)) (i j : α) : Y.gauss.Integral (wt n t - D) (if j = i then -f else 0) ∧ Off Y.sites (if j = i then -f else 0) := by
    split; exacts [⟨h.1.neg, h.2.neg⟩, ⟨.zero, .zero⟩]
  let w (j : Option (α ⊕ α)) := j.elim x (Sum.elim (fun _ => u) fun _ => t)
  let X : ∀ j, K.Map (Fin (Y.dim (wt n x))) (Fin (Y.dim (wt n (w j)))) := Option.rec C (Sum.rec (fun i => (Y.act (wt n u) (wt n u) 1).comp (Z i)) N)
  let r (i : Option α) (j : Option (α ⊕ α)) := i.elim (j.elim 1 0) fun i => j.elim (g i) (Sum.elim (if · = i then -P else 0) (if · = i then -1 else 0))
  have row (F c) : Frames.rowImage F c X = ((Y.act (wt n x) F (c none)).comp C + (∑ i, (Y.act _ F (c (some (.inl i)))).comp ((Y.act (wt n u) (wt n u) 1).comp (Z i)) +
      ∑ i, (Y.act _ F (c (some (.inr i)))).comp (N i))).act (ball 0) := by rw [Frames.rowImage, Fintype.sum_option, Fintype.sum_sum_type]; rfl
  obtain ⟨s, hs, k⟩ := Atom.exists_valued (d := w) (F := fun i : Option α => i.elim (wt n x) fun _ => wt n t) (c := r) (A := (·.elim (fun _ => ⊤) (Sum.elim (fun _ _ => ⊤) fun _ => B)))
    (Option.rec (Option.rec ⟨(one _).1, .one⟩ fun _ => ⟨.zero, .zero⟩) fun i => Option.rec ⟨(hg i).1, (hg i).2⟩ (Sum.rec (single hP i) (single (one _) i)))
    (Option.rec .top (Sum.rec (fun _ => .top) fun _ => plain b cV d)) q p
    X (Option.rec (lC.trans (lat_mono (top _).ge))
      (Sum.rec (fun i => (act_comp ..).trans_le ((act_mono _ (iZ i)).trans ((one _).le.trans (lat_mono (top _).ge)))) iN))
  refine ⟨s none, fun i => s (some (.inl i)), (hs none).1, ?_, fun i => ⟨(hs (some (.inl i))).1, le_trans (Y.gauss.mean.mono_ae ?_) (hs (some (.inr i))).2⟩⟩
  · have l := (k none).2
    have e : Frames.rowImage (D := fun j => wt n (w j)) (wt n x) (r none) X = C.act (ball 0) := by
      rw [row]; simpa [r, act_comp] using Y.act_self (lC.trans (lat_le_sub _))
    replace l : len (C.act (ball 0)) (twist θ (lat (Y.frame (wt n x)))) ≤ rk (Y.frame (wt n x)) * Y.gauss.depth (wt n x) θ (∑ j, r none j * s j) := by
      rwa [← e, ← Y.gauss_lattice]
    have a := len_eq_of_le_left lC _ (within_twist θ _)
    have c := (len_sup_twist_le (lat (Y.frame (wt n x))) (C.act (ball 0)) p.le).trans (mul_le_mul_of_nonneg_left (by simpa using near.gens_le) p.le)
    rw [len_twist_self _ p.le, span_lat] at a
    simp [r, Frames.List.depth] at l; linarith
  have z : ∑ j, r (some i) j * s j =ᶠ[Y.large] 0 := Frames.List.Vanishes.eq_zero (v := Y.gauss.toList) (D := wt n t) fun m => by
    refine Rat.cast_natCast (α := ℝ) m ▸ (k (some i)).1 m (le_of_eq_of_le ((row (wt n t) _).trans ?_) bot_le)
    rw [Fintype.sum_eq_single i (by simp +contextual [r]), Fintype.sum_eq_single i (by simp +contextual [r])]
    refine (congrArg (Lin.Map.act · _) (Lin.Map.ext fun z => ?_)).trans (act_zero _)
    have a (z) := congr($hP.acts.comp_one z); have b (z) := congr($hP.acts.one_comp z); have c (z) := congr($((hg i).acts.one_comp) z)
    simp only [Lin.Map.comp_apply] at a b c
    simp [r, hP.acts.act_neg, (one _).acts.act_neg, N, a, b, c]; abel
  refine Y.gauss.ae_le (z.mono fun y z => le_of_eq (congrArg (exc · _) (congrArg rg (sub_eq_zero.1 ?_))))
  simpa [r, ite_apply, sub_eq_add_neg, add_assoc] using z

noncomputable def corner (I : Fin 2 → Fin n) : (Fin 2 → ℝ) →ₗ[ℝ] Filling.Divisor n := ∑ k, Finsupp.lsingle (Wall.coord k (I k)) ∘ₗ .proj k

variable {I : Fin 2 → Fin n} {a u t v w : Fin 2 → ℝ}

theorem corner_apply : corner I w = ∑ k, .single (.coord k (I k)) (w k) := by simp [corner]

@[simp] theorem deg_corner : deg (corner I w) = w := by ext k; fin_cases k <;> simp [corner_apply]

@[simp] theorem height_single (k i x) : Y.gauss.height (.single (.coord k i) x) = 0 := by rw [← Finsupp.smul_single_one, map_smul, Y.gauss_height, smul_zero]

@[simp] theorem height_corner : Y.gauss.height (corner I w) = 0 := by simp [corner_apply]

theorem corner_nonneg (p : 0 ≤ w) : 0 ≤ corner I w := by rw [corner_apply]; exact sum_nonneg fun k _ => Finsupp.single_nonneg.2 (p k)

theorem std_mono (l : v ≤ w) : std n v ≤ std n w := by simpa using Filling.Divisor.std_nonneg (n := n) (sub_nonneg.2 l)

theorem le_corners (p : 0 ≤ w) (l : ∀ k, n * w k ≤ deg D k) {M} (h : ∀ I, (Y.act (D - corner I w) D 1).act (ball 0) ≤ M) : lat (Y.frame D) ≤ M := by
  have side (k) {D} (l : n * w k ≤ deg D k) {M} (h : ∀ i, (Y.act (D - .single (.coord k i) (w k)) D 1).act (lat (Y.frame _)) ≤ M) : lat (Y.frame D) ≤ M := by
    rw [← Y.gauss_lattice, Y.graded.lattice_eq (k := k) (e := fun _ => w k) (fun _ => rfl) (fun _ => p k) (by simpa)]
    exact Finset.sup_le fun i _ => by rw [Y.gauss.lattice_inf_part (Finsupp.single_nonneg.2 (p k)) (sub_add_cancel ..)]; simpa [Y.gauss_lattice] using h i
  have one (D k i) : Y.Acts (D - .single (.coord k i) (w k)) D 1 := .one (sub_le_self _ (Finsupp.single_nonneg.2 (p k)))
  refine side 0 (l 0) fun i => act_le_iff.2 <| side 1 (by simpa using l 1) fun j => ?_
  grw [← act_le_iff, ← act_comp, ← (one ..).act_mul (one ..), mul_one, lat_le_ball, sub_sub, ← h ![i, j], corner_apply, Fin.sum_univ_two]; rfl

theorem base_of_corners {c : (Fin 2 → Fin n) → _} (b : Fam Y V B) (p : 0 ≤ a) (l : ∀ k, n * a k ≤ v k + w k)
    (h : ∀ I, Y.gauss.Integral (corner I a - std n w) (c I) ∧ Off Y.sites (c I) ∧ ∀ y, rg ((c 0 - c I) y) ≤ B y) : Base Y B v w (c 0) := by
  have int : Y.gauss.Integral (std n (a - w)) (c 0) := map_sub (std n) a w ▸ (h 0).1
  refine ⟨_, int, fun u le => ?_⟩
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (u + a)] with t tu ta
  have κ : Takes Y (c 0) (std n (u + w)) (std n t) := takes int (h 0).2.1 (by grw [← std_mono ta]; simp only [map_add, map_sub]; exact le_of_eq (by abel))
  rw [← act_lat κ.acts, act_le_iff]
  refine le_corners p (fun k => by simpa using (l k).trans (add_le_add (le k) le_rfl)) fun I => ?_
  have one : Y.Acts (std n (u + w) - corner I a) _ 1 := .one (sub_le_self _ (corner_nonneg p))
  have x : Takes Y (c I) (std n (u + w) - corner I a) (std n u) := takes (h I).1 (h I).2.1 (by rw [map_add]; exact le_of_eq (by abel))
  have up : Y.Acts (std n u) (std n t) 1 := .one (std_mono tu)
  have z := (κ.acts.mul one).sub (up.mul x.acts)
  rw [← act_le_iff, ← act_comp, ← κ.acts.act_mul one, ← add_sub_cancel (1 * c I) (c 0 * 1), (up.mul x.acts).act_add z, up.act_mul x.acts]
  exact (act_add_le ..).trans (sup_le_sup (by grw [act_comp, x.ball]) (span_le_iff.1 (by simpa using range_le_sections z b (by simpa using (h I).2.2))))

theorem exists_corners {x z : ℝ} (b : Fam Y V B) (cV : V.Countable) (d : Disjoint Y.sites V) (hf : Takes Y f (std n a) (std n t)) (hP : Takes Y P (std n u) (std n t))
    (o : ∀ y, (f y).On V ∧ (P y).On V) (h : Nearly 0 e ((Y.act (std n a) (std n t) f).act (ball 0)) ((Y.act (std n u) _ P).act (ball 0) ⊔ sub (sections Y _ B)))
    (lx : (fun _ => x) ≤ a) (lz : u ≤ fun _ => z) (p : 0 < θ) (q : 0 < δ) : ∃ (c : _) (κ : (Fin 2 → Fin n) → _), Y.gauss.Integral (wt n x) c ∧
      θ * (rk (Y.frame (wt n x)) - n ^ 2 * e) ≤ rk (Y.frame (wt n x)) * Y.gauss.length 0 θ c ∧ letI m := (a - fun _ => x) + ((fun _ => z) - u)
        ∀ I, Y.gauss.Integral (corner I m - std n m + wt n z) (κ I) ∧ (Y.gauss.mean fun y => exc (rg ((f * c - P * κ I) y)) (B y)) ≤ δ := by
  choose σ τ inv oσ oτ using fun (I : Fin 2 → Fin n) m => Y.exists_unit (D := std n m - corner I m) (by simp) (Y.countable.union cV)
  have int (I m) := Fibre.integral_iff.2 (inv I m).left
  set m₁ := a - fun _ => x with e₁; set m₂ := (fun _ => z) - u with e₂
  obtain ⟨T, big⟩ := Finite.exists_le (m₂ + t)
  replace big : std n m₂ + std n t ≤ wt n T := by rw [Atom.wt_eq, ← map_add]; exact std_mono big
  have p₁ (I : Fin 2 → Fin n) : 0 ≤ corner I m₁ := corner_nonneg (sub_nonneg.2 lx)
  have p₂ (I : Fin 2 → Fin n) : 0 ≤ corner I m₂ := corner_nonneg (sub_nonneg.2 lz)
  have k₁ (I) : Takes Y (σ I m₁) (wt n x) (std n a) := takes (int ..) (oσ I _).left (by grw [← p₁]; simp [e₁, Atom.wt_eq])
  have k₂ (I) : Takes Y (σ I m₂) (std n t) (wt n T) := takes (int ..) (oσ I _).left (by grw [← p₂]; simpa)
  have k₃ (I) : Takes Y (σ I m₂) (std n u) (wt n z) := takes (int ..) (oσ I _).left (by grw [← p₂]; simp [e₂, Atom.wt_eq])
  have k₄ : Takes Y P (wt n z) (wt n T) := takes hP.1 hP.2 (by grw [← big, e₂, map_sub, Atom.wt_eq]; exact le_of_eq (by abel))
  obtain ⟨c, κ, i, l, k⟩ := exists_solution (e := e) (g := fun I => σ I m₂ * (f * σ I m₁)) b cV d (fun I => ⟨(k₂ I).1.mul (hf.1.mul (k₁ I).1 rfl), (k₂ I).2.mul (hf.2.mul (k₁ I).2)⟩) k₄ (fun I => by
    refine ((nearly_act h (Y.act _ (wt n T) (σ I m₂))).of_le_left ?_).trans_le ?_
    · grw [(k₂ I).acts.act_mul (hf.acts.mul (k₁ I).acts), hf.acts.act_mul (k₁ I).acts, act_comp, act_comp, (k₁ I).ball]
    grw [act_sup, ← act_comp, ← (k₂ I).acts.act_mul hP.acts, ((oσ I _).right.commute (o · |>.2)).eq, k₄.acts.act_mul (k₃ I).acts, act_comp, (k₃ I).ball, act_sub,
      b.reads.act_sections (k₂ I).acts fun y => (On.indep_compl (b.on y) ((oσ I m₂).right y)).symm]) (x := x) p q
  refine ⟨c, fun I => τ I m₁ * τ I m₂ * κ I, i, by simpa using l, fun I => ?_⟩
  have u := (inv I m₂).comp (inv I m₁); have off := ((oτ I m₁).mul (oτ I m₂)).right
  refine ⟨(Fibre.integral_iff.2 u.right).mul (k I).1 (by simp only [map_add]; abel), le_trans (Y.gauss.mean.mono_ae (Y.gauss.ae_le (u.symm.mul.mono fun y e => ?_))) (k I).2⟩
  have : (f * c - P * (τ I m₁ * τ I m₂ * κ I)) y = (τ I m₁ * τ I m₂ * (σ I m₂ * (f * σ I m₁) * c - P * κ I)) y := by
    rw [((oσ I m₂).right.commute (o · |>.1)).left_comm, mul_sub, mul_assoc f, (off.commute (o · |>.1)).left_comm, (off.commute (o · |>.2)).left_comm, ← mul_assoc _ _ c]
    simp only [Pi.mul_apply, Pi.sub_apply] at e ⊢; simp [e]
  change exc (rg _) _ ≤ _
  rw [this, Pi.mul_apply, range_mul_eq_image]; exact excess_image_le₂ _ _ (Atom.image_le_self (off y) (b.on y))

theorem exists_base {x z : ℝ} (b : Fam Y V B) (cV : V.Countable) (cS : S.Countable) (d : Disjoint (Y.sites ∪ S) V) (hf : Takes Y f (std n a) (std n t))
    (hP : Takes Y P (std n u) (std n t)) (o : ∀ y, (f y).On V ∧ (P y).On V)
    (h : Nearly 0 e ((Y.act (std n a) (std n t) f).act (ball 0)) ((Y.act (std n u) _ P).act (ball 0) ⊔ sub (sections Y _ B))) (px : 0 < x)
    (l : ∀ k, 0 ≤ w k ∧ 0 ≤ u k ∧ u k ≤ z ∧ w k + u k + x ≤ a k ∧ n * (a k + z) ≤ v k) (p : 0 < θ) (small : n ^ 2 * e < δ * rk (Y.frame (wt n x))) :
    ∃ W A κ, W.Countable ∧ V ⊆ W ∧ Disjoint S W ∧ Fam Y W A ∧ (∀ y, (Bop.val (P y)).preimage (B y) ≤ A y ∧ (κ y).On W) ∧ Base Y A v w κ ∧
      (Y.gauss.mean fun y => dep θ (f y).lattice (sub (B y))) ≤ (Y.gauss.mean fun y => dep θ (κ y).lattice (sub (A y))) + θ * δ := by
  have pos := Y.rk_frame_pos (Tame.ample_wt px)
  have pn : (0 : ℝ) < n ^ 2 := by have := NeZero.pos n; positivity
  obtain ⟨γ, pγ, eγ⟩ : ∃ γ > 0, n ^ 2 * γ = δ - n ^ 2 * e / rk (Y.frame (wt n x)) := ⟨_, div_pos (sub_pos.2 ((div_lt_iff₀ pos).2 small)) pn, mul_div_cancel₀ _ pn.ne'⟩
  obtain ⟨c, κ, int, long, k⟩ := exists_corners b cV (d.mono_left le_sup_left) hf hP o h (x := x) (fun k => by have := l k; simp only; linarith) (l · |>.2.2.1) p pγ
  obtain ⟨T, cT, oT⟩ := Y.exists_sites (a := fun o : Option _ => o.elim c κ) (Option.rec ⟨_, int.1⟩ fun I => ⟨_, (k I).1.1⟩)
  wlog far : Disjoint (Y.sites ∪ S) T generalizing c κ T
  · obtain ⟨g, fix, far⟩ := exists_perm_disjoint cV cT (Y.countable.union cS) d
    refine this (g • c) (g • κ ·) (int.perm g) (by simpa) (fun I => ⟨(k I).1.perm g, (Weight.congr _ fun y => ?_).trans_le (k I).2⟩) _ (cT.image g)
      (Option.rec (oT none · |>.perm g) fun I y => (oT (some I) y).perm g) far
    rw [← Emb.excess_hom_eq (perm g) (rg ((f * c - P * κ I) y))]
    rw [← Atom.operatorRange_perm_smul]; simp [On.fixed (b.on y) fix, smul_sub, (o y).1.fixed fix, (o y).2.fixed fix]
  have off (j) : Off Y.sites (Option.elim j c κ) := fun y => (oT j y).mono (far.mono_left le_sup_left).subset_compl_left
  let E (y) := univ.sup fun I => rg ((f * c - P * κ I) y)
  have fam : Fam Y (V ∪ T) fun y => B y ⊔ E y := b.inl.sup <| .finsetSup fun I _ => .of (SteinbergForms.Sections.reads_form (sub_mem (mul_mem (⟨⟨_, hf.1.1⟩, hf.2⟩ : f ∈ Y.ringOff _)
    ⟨⟨_, int.1⟩, off none⟩) (mul_mem (⟨⟨_, hP.1.1⟩, hP.2⟩ : P ∈ Y.ringOff _) ⟨⟨_, (k I).1.1⟩, off (some I)⟩)) .top).1 fun y => Class.HasMap.image
      ((((o y).1.mono le_sup_left).mul ((oT none y).mono le_sup_right)).sub (((o y).2.mono le_sup_left).mul ((oT (some I) y).mono le_sup_right))) (Class.top _)
  have pre : Fam Y (V ∪ T) fun y => (Bop.val (P y)).preimage (B y ⊔ E y) :=
    .of (SteinbergForms.Sections.reads_form ⟨⟨_, hP.1.1⟩, hP.2⟩ fam.reads).2 fun y => Class.HasMap.preimage ((o y).2.mono le_sup_left) (fam.on y)
  have le (I y) : rg ((f * c - P * κ I) y) ≤ B y ⊔ E y := le_sup_of_le_right (le_sup_of_le (mem_univ I) le_rfl)
  refine ⟨_, _, κ 0, cV.union cT, le_sup_left, (d.union_right far).mono_left le_sup_right, pre, fun y => ⟨Lin.Map.preimage_mono _ le_sup_left, (oT (some 0) y).mono le_sup_right⟩,
    base_of_corners (a := (a - fun _ => x) + ((fun _ => z) - u)) pre (fun k => by have := l k; dsimp; linarith) (fun k => by have := l k; dsimp; nlinarith [n.cast_nonneg (α := ℝ)])
      fun I => ⟨widen (k I).1 ?_, off (some I), fun y => Lin.Map.image_le_iff.2 fun x _ => ?_⟩, ?_⟩
  · rw [Atom.wt_eq, sub_add, ← map_sub]; exact sub_le_sub_left (std_mono fun k => by have := l k; dsimp; linarith) _
  · simpa using sub_mem (le I y (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)) (le 0 y (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
  have errors := sum_le_sum (s := univ) fun I _ => (k I).2
  refine (Y.gauss.mean.mono_ae (g := fun y => dep θ (κ 0 y).lattice (sub ((Bop.val (P y)).preimage (B y ⊔ E y))) +
    (θ * ∑ I, exc (rg ((f * c - P * κ I) y)) (B y) + (θ - lenIn 0 θ (c y)))) ?_).trans ?_
  · filter_upwards [hf.1.vanishes.ae, hP.1.vanishes.ae, int.vanishes.ae, (k 0).1.vanishes.ae] with y i₁ i₂ i₃ i₄
    simp only [map_sub, map_add, height_std, height_corner, Tame.height_wt, sub_zero, add_zero] at i₁ i₂ i₃ i₄
    have x := dep_split (θ := θ) i₃ i₃ (sub ⊥)
    have y₁ := dep_split (θ := θ) (act_mono (Bop.val (f y)) i₃) ((act_mono _ i₃).trans i₁) (sub (B y))
    have y₂ := dep_image (θ := θ) i₁ le_rfl (N := (c y).lattice ⊔ sub ⊥) (Z := (Bop.val (f y)).act (c y).lattice ⊔ sub (B y)) (by simp)
    have y₃ := dep_sub_le p.le ((Bop.val (f y)).act (c y).lattice) (B y) (B y ⊔ E y)
    have y₄ : dep θ ((Bop.val (f y)).act (c y).lattice) (sub (B y ⊔ E y)) ≤ dep θ ((Bop.val (P y)).act (κ 0 y).lattice) _ := dep_le_of_le (by
      rw [← lattice_mul, ← lattice_mul, ← add_sub_cancel (P y * κ 0 y) (f y * c y)]
      exact (act_add_le ..).trans (sup_le_sup_left (le_sup_of_le_right (span_le_iff.1 (by simpa using! le 0 y))) _)) ((act_mono _ i₄).trans i₂)
    have y₅ := dep_image (θ := θ) i₂ i₄ (N := sub ((Bop.val (P y)).preimage (B y ⊔ E y))) (Z := sub (B y ⊔ E y)) (by rw [act_le_iff, preact_sub])
    grw [excess_sup_le₂, excess_self₃, zero_add, exc_sup_le_sum₂] at y₃
    rw [dep_ball p.le, show dep θ (c y).lattice (sub ⊥) = lenIn 0 θ (c y) by simp [dep, lenIn], show exc (⊤ : K.Sub Unit) ⊥ = 1 by simp] at x
    refine y₁.trans_le ?_; linarith
  rw [Weight.map_add, Weight.map_add, Weight.const_mul, Weight.map_sum, Weight.map_sub, mean_const]
  grw [errors]; simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, eγ]
  rw [← div_le_iff₀' pos, mul_div_assoc, sub_div, div_self pos.ne', Frames.List.length] at long; linarith

end SteinbergForms.Canonical.Folding.Generate
