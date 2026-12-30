import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.SectionForms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.TranslateLengths

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub FilledFibreForms Cover.Lengths
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open scoped MatrixGroups

variable {K : Lin} [Tensor K] [ValuedField K] {ι J L M : Type} [Finite ι] [Fintype J] [Fintype L] [Fintype M] {s t δ θ ε κ γ : ℝ}

omit [Tensor K] [ValuedField K] [Fintype J] in
theorem excess_finset_sup_le_sum [Ranked K] (X : J → K.Sub ι) (Z) (F : Finset J) : exc (F.sup X) Z ≤ ∑ j ∈ F, exc (X j) Z :=
  F.cons_induction (by simp [exc]) fun _ _ _ h => by rw [Finset.sup_cons, Finset.sum_cons]; exact (excess_sup_le₂ ..).trans (add_le_add le_rfl h)

theorem mul_len_div_le_len_twist_inf_ball {N : K.Mod ι} (h : N ≤ ball 0) (p : 0 < s) (q : 0 < θ) : θ * (len N (ball s) / s) ≤ len (twist (-s) N ⊓ ball 0) (ball θ) := by
  have := (slope_len_ball N p).2.trans (slope_len_ball N (lt_add_of_pos_left s q)).1
  rw [len_of_le h, len_eq_of_le_right N (ball_le_ball (lt_add_of_pos_left s q).le)] at this
  simpa [len_twist_inf_ball, le_div_iff₀' q] using this

theorem eventually_saturate {N R : K.Mod ι} (h : N ≤ ball 0) (r : R ≤ ball 0) (q : 0 < θ) (e : 0 < ε) :
    ∀ᶠ s in atTop, len R (ball θ ⊔ twist (-s) N) ≤ len R (ball θ ⊔ sub (span N)) + ε := by
  filter_upwards [eventually_gt_atTop 0, ((Stokes.tendsto_len_atTop h).const_mul θ).eventually_const_le (sub_lt_self _ e)] with s p big
  have l : twist (-s) N ⊓ ball 0 ≤ lat (span N) := inf_le_inf_right _ (twist_le_sub.2 (span_le_iff.1 le_rfl))
  have x := len_eq_of_le_left l (ball θ)
  rw [len_lat_ball _ q.le] at x
  rw [len_eq_of_le_right R (sup_le_sup_left (twist_le_sub.2 (span_le_iff.1 (le_refl (span N)))) (ball θ))]
  grw [len_mono (Y := lat (span N) ⊔ ball θ) (Z := twist (-s) N ⊓ ball 0 ⊔ ball θ) (W := R ⊓ (ball θ ⊔ sub (span N))) (X := ball θ ⊔ twist (-s) N)
    (by grw [r, inf_comm, sup_inf_assoc_of_le _ (ball_le_ball q.le), sup_comm]; rfl) (by grw [inf_le_left, sup_comm]), len_sup_of_le le_sup_right]
  linarith [mul_len_div_le_len_twist_inf_ball h p q]

theorem exists_module {μ : Type} [Finite μ] (α : K.Map μ ι) {R} {N : L → K.Mod ι} (h : α.act (lat R) ≤ ball 0) (k : ∀ l, N l ≤ ball 0) (q : 0 < θ)
    (small : ∑ l, len (α.act (lat R)) (ball 2⁻¹ ⊔ sub (span (N l))) < γ) :
    ∃ B ≤ lat R, θ * (rk R - 4 * γ) ≤ len B (ball θ) ∧ ∃ s ≥ 0, ∀ l, α.act B ≤ ball 4⁻¹ ⊔ twist (-s) (N l) := by
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 small) (Fintype.card L)
  obtain ⟨s, p, near⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun l => eventually_saturate (θ := 2⁻¹) (k l) h (by simp) e)).exists
  let Q (l) := α.submodulePreimage (ball 2⁻¹ ⊔ twist (-s) (N l))
  have w (l) : twist 2⁻¹ (lat R) ≤ Q l := act_le_iff.1 (le_sup_of_le_left (by grw [act_twist, h]; simp))
  have W : lat R ≲ Finset.univ.inf Q := ⟨_, Finset.le_inf fun l _ => w l⟩
  have x := (len_finsetInf_le .univ (lat R) Q fun l _ => ⟨_, w l⟩).trans (Finset.sum_le_sum fun l _ => (len_act_eq α _ _ (by within)).ge.trans (near l))
  have z := len_triangle (lat R) (lat R ⊓ Finset.univ.inf Q) (ball 4⁻¹)
  rw [len_lat_ball _ (by simp), len_inf] at z; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at x
  refine ⟨twist (-4⁻¹) (lat R ⊓ Finset.univ.inf Q) ⊓ ball 0, inf_le_inf_right _ (twist_le_sub.2 (inf_le_of_left_le (lat_le_sub _))),
    le_trans (by gcongr; rw [le_div_iff₀ (by simp)]; linarith) (mul_len_div_le_len_twist_inf_ball (inf_le_of_left_le (lat_le_ball _)) (by simp) q), 4⁻¹ + s, by positivity, fun l => ?_⟩
  grw [inf_le_left, inf_le_right, Finset.inf_le (Finset.mem_univ l), act_twist, act_le_iff.2 (le_refl (Q l))]
  rw [Hom.map_sup, twist_twist, twist_ball, neg_add]; norm_num

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

theorem len_sum_le (a : J → Bop K) : (∑ j, a j).len θ ≤ ∑ j, (a j).len θ :=
  Finset.le_sum_of_subadditive (Bop.len · θ) (by simp [Bop.len]) (fun a b => by simpa using Bop.len_le_add θ (a + b) a) _ _

section
variable {Y : Fibre n K}

theorem exists_lifts {A : J → Y.Pt → K.Sub Unit} (plain : ∀ j, Plain (A j)) {c : M → J → Bop K} (hc : ∀ m j, ‖c m j‖ ≤ 1 ∧ (c m j).On Y.sitesᶜ) {X : L → _} {a} (π : M → L)
    (le : ∀ l, X l ≤ Y.frame (wt n t)) (H : ∀ m, X (π m) ≤ Finset.univ.sup fun j => (Y.act (wt n t) _ fun _ => c m j).image (sections Y _ (A j)))
    (int : Y.gauss.Integral (wt n t - wt n δ) a) (off : Off Y.sites a) (p : 0 < δ) (q : 0 < θ) (e : 0 < ε)
    (small : ∑ l, len ((Y.act _ (wt n t) a).act (lat (Y.frame (wt n δ)))) (ball 2⁻¹ ⊔ sub (X l)) < γ * rk (Y.frame (wt n δ))) :
    ∃ f, Y.gauss.Integral (wt n δ) f ∧ θ * (1 - 4 * γ) ≤ Y.gauss.length 0 θ f ∧ ∃ C ≥ 0, ∃ (s : M → J → _) (z : L → _),
      (∀ m j, Y.gauss.Integral (wt n t) (s m j) ∧ (Y.gauss.mean fun y => exc (rg (s m j y)) (A j y)) ≤ ε) ∧
        (∀ l, Y.gauss.Integral (wt n t) (z l) ∧ Y.gauss.Vanishes (wt n t) 4⁻¹ (a * f + z l)) ∧ ∀ m, pw C * z (π m) + ∑ j, (fun _ => c m j) * s m j =ᶠ[Y.large] 0 := by
  classical
  have top (D) : sections Y D (fun _ => ⊤) = Y.frame D := by simp [sections, Reads.top.value_eq]
  have into := Y.gauss.act_le_lattice int off
  simp only [Y.gauss_lattice] at into
  obtain ⟨B, sub, big, C, C0, near⟩ := exists_module _ (N := fun l => lat (X l) ⊓ (Finset.univ.filter (π · = l)).inf fun m => Finset.univ.sup fun j =>
    (Y.act (wt n t) _ fun _ => c m j).act (lat (sections Y _ (A j)))) (into.trans (lat_le_ball _)) (fun _ => inf_le_of_left_le (lat_le_ball _)) q <| by
      convert small using 5 with l
      simpa [Hom.map_finsetInf, Hom.map_finsetSup, Function.comp_def] using fun m (e : π m = l) => e ▸ H m
  let r : L ⊕ M → Option (L ⊕ M × J) → Y.Pt → Bop K := Sum.elim (fun l => (·.elim a (Sum.elim (Pi.single l 1) 0)))
    fun i => (·.elim 0 (Sum.elim (Pi.single (π i) (pw C)) fun j => if j.1 = i then fun _ => c i j.2 else 0))
  obtain ⟨s, hs, rel, long⟩ := exists_solved (d := (·.elim δ fun _ => t)) (F := fun _ => wt n t) (c := r)
    (A := (·.elim (fun _ => ⊤) (Sum.elim (fun _ _ => ⊤) (A ·.2)))) (N := Sum.elim (fun _ => twist 4⁻¹ (Y.gauss.lattice _)) ⊥) (Z := B) (by
      rintro (l | i) (_ | k | k) <;> simp only [r, Sum.elim_inl, Sum.elim_inr, Option.elim, Pi.single_apply] <;> try split_ifs
      any_goals exact ⟨.zero, .zero⟩
      exacts [⟨int, off⟩, ⟨integral_const (c := 1) (by simp) le_rfl, .one⟩, ⟨integral_const (Bop.deep_zero_iff.1 (Deep.power C).mono) le_rfl, .pw⟩,
        ⟨integral_const (hc ..).1 le_rfl, fun _ => (hc ..).2⟩]) (Option.rec .top (Sum.rec (fun _ => .top) (plain ·.2))) e q none fun (x : Fin (Y.dim (wt n δ)) → _) m => by
    have mem : Y.app (wt n δ) (wt n t) a x ∈ (Y.act _ (wt n t) a).act B := (mem_act _).2 ⟨x, m, rfl⟩
    replace into := into (act_mono _ sub mem)
    choose u hu z hz eq using fun l => mem_sup.1 (near l mem)
    have zf (l) : z l ∈ Data.sub (Y.frame (wt n t)) := twist_le_sub.2 (inf_le_of_left_le (lat_le_sub_iff.2 (le l))) (hz l)
    have zl (l) : z l ∈ lat (Y.frame (wt n t)) := mem_inf.2 ⟨zf l, eq_sub_of_add_eq' (eq l) ▸ sub_mem (lat_le_ball _ into) (ball_le_ball (by simp) (hu l))⟩
    have lift (i) : ∃ w : J → _, (∀ j, w j ∈ lat (sections Y (wt n t) (A j))) ∧
        ∑ j, Y.app _ (wt n t) (fun _ => c i j) (w j) = Y.app _ (wt n t) (pw C) (z (π i)) := by
      have := (mem_act (scalarMap C)).2 ⟨_, hz (π i), rfl⟩
      rw [act_scalarMap, twist_twist, add_neg_cancel, twist_zero] at this
      obtain ⟨v, m, e⟩ := exists_sum_eq (SetLike.le_def.1 (inf_le_of_right_le (Finset.inf_le (b := i) (by simp))) this)
      choose w m k using fun j => (mem_act _).1 (m j)
      refine ⟨w, m, ?_⟩
      rw [← mul_one (pw C), Frames.app, (Frames.Acts.one le_rfl).act_power_mul]; simp [k, e, Y.app_self (zf _)]
    choose w hw sum using lift
    refine ⟨Option.rec x (Sum.elim (-z ·) fun i => w i.1 i.2), rfl, Option.rec ((lat_mono (top _).ge) (sub m))
      (Sum.rec (fun l => lat_mono (top _).ge (neg_mem (zl l))) fun _ => hw ..), fun i => ?_⟩
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
    change Y.app (wt n δ) (wt n t) (r i none) x + (∑ l, Y.app (wt n t) (wt n t) (r i (some (.inl l))) (-z l) +
      ∑ k, ∑ j, Y.app (wt n t) (wt n t) (r i (some (.inr (k, j)))) (w k j)) ∈ _
    have zero (D E) : Y.app D E 0 = 0 := by simp [Frames.app]
    obtain l | i := i
    · rw [Fintype.sum_eq_single l fun _ h => by simp [r, h, zero], Sum.elim_inl (x := l) (γ := K.Mod _), Y.gauss_lattice, twist_lat]
      simpa [r, ← eq l, hu, zero, Y.app_self (zf l)] using sub_mem (lat_le_sub _ into) (zf l)
    rw [Fintype.sum_eq_single (π i) fun _ h => by simp [r, h, zero], Fintype.sum_eq_single i fun _ h => by simp [r, h, zero]]; simp [r, sum, zero]
  refine ⟨s none, (hs none).1, le_of_mul_le_mul_left ?_ (Y.rk_frame_pos (ample_wt p)), C, C0, fun i j => s (some (.inr (i, j))), fun l => s (some (.inl l)),
    fun i j => hs (some (.inr (i, j))), fun l => ⟨(hs (some (.inl l))).1, ?_⟩, fun m => Frames.List.Vanishes.eq_zero (v := Y.gauss.toList) (D := wt n t) fun k => ?_⟩
  · refine le_trans (by linarith) (big.trans (le_trans (le_of_eq ?_) long))
    change _ = len B (twist θ (Y.gauss.lattice (wt n δ)))
    rw [Y.gauss_lattice, twist_lat, inf_comm, len_inf_of_le (sub.trans (lat_le_sub _))]
  · simpa [r, Pi.single_apply] using rel (.inl l) 4⁻¹ (by simp)
  have := rel (.inr m) k (by simp)
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type] at this; simpa [r, Pi.single_apply] using this

end

variable {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I} {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O}
  {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} (Y : Filled Γ V out b)

variable (n G) in
def integral : Submonoid (G × SL(n, ℚ_[ℓ])) where
  carrier := {g | ∀ i j, ‖g.2.1 i j‖ ≤ 1}
  one_mem' i j := by by_cases e : i = j <;> simp [e]
  mul_mem' {g g'} h k i j := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (f := fun l => g.2.1 i l * g'.2.1 l j) zero_le_one
    fun l _ => by simpa using norm_mul_le_of_le (h i l) (k l j)

def centres : Filter Y.Pt := ⨆ g ∈ integral n G, Y.gauss.mean.ae.map (Y.toric.move g)

def deep (p : Set G × ℕ) (y : Y.Pt) : Filter (ℝ × Y.Pt) := atTop.curry Y.large ⊓ 𝓟 {q | Meets Y p.1 p.2 q.1 y q.2 ∧ ∀ k i, Y.ord q.2 (.coord k i) = 0}

def Controls (κ ε t : ℝ) (Z : Y.Pt → V.K.Sub (Fin (Y.dim (wt n t)))) : Prop := ∃ (J : Type) (_ : Fintype J) (A : J → _) (e : J → ℝ),
  (∀ j, 0 < e j ∧ Plain (Y := Y.toFibre) (A j) ∧ IsSlow Y κ (e j) (A j)) ∧ ∑ j, e j ≤ ε ∧ ∀ y, ∃ c : J → Bop V.K,
    (∀ j, (‖c j‖ ≤ 1 ∧ (c j).On Y.sitesᶜ) ∧ (Bop.val (c j)).image (A j y) = ⊥) ∧
      Z y ≤ Finset.univ.sup fun j => (Y.act (wt n t) _ fun _ => c j).image (sections Y.toFibre _ (A j))

variable {Y} {A : Y.Pt → V.K.Sub Unit}

theorem eventually_centres {p : Y.Pt → Prop} : (∀ᶠ y in centres Y, p y) ↔
    ∀ g : G × SL(n, ℚ_[ℓ]), (∀ i j, ‖g.2.1 i j‖ ≤ 1) → ∀ᶠ y in Y.gauss.mean.ae.map (Y.toric.move g), p y := by simp only [centres, eventually_iSup]; rfl

open Local in
theorem shell_anti (z : Leaf.Pt n) (s) : Antitone (Cells.shell · z s) := antitone_nat_of_succ_le fun a z' h j => by
  have sub {x y ε δ} (h : Touch z x ε δ) (k : Touch z y ε δ) : Touch z (x - y) ε δ :=
    ⟨fun i i' j => by rw [wedge_sub, sub_eq_add_neg]; exact Local.add_le (h.1 ..) (by simpa using k.1 i i' j),
      fun j => by rw [cofactorNumerator_sub]; exact (NNReal.coe_le_coe.2 (Valuation.map_sub ..)).trans (max_le (h.2 j) (k.2 j))⟩
  obtain ⟨⟨v, l, near⟩, touch⟩ := h j
  have le := IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] ℓ
  rw [show Cells.gap a z z' j = (ℓ : ℚ_[ℓ]) • Cells.gap (a + 1) z z' j by simp [Cells.gap, smul_smul, pow_succ, NeZero.ne]]
  refine ⟨⟨(ℓ : ℚ_[ℓ]) • v, by grw [norm_smul, le, l, mul_one], fun w k => lt_of_le_of_lt ?_ (near w k)⟩, ?_⟩
  · rw [map_smul, ← smul_sub]; exact pt_smul_le le _
  suffices ∀ k : ℕ, Touch z ((k : ℚ_[ℓ]) • Cells.gap (a + 1) z z' j) _ _ from this _
  exact Nat.rec (by simpa using sub touch touch) fun k h => by simpa [add_smul] using sub h (sub (sub touch touch) touch)

theorem IsSlow.steep (h : IsSlow Y κ ε A) (k : 0 < κ) (e : 0 < ε) : ∀ᶠ p in (𝓝 1).smallSets ×ˢ atTop, ∀ θ > 0, ∃ v ∈ integralFormColengthConeCost Y.toFibre, Y.gauss.mean (v θ) ≤ θ * ε ∧
    ∃ S ∈ centres Y, ∀ {J : Type} [Fintype J] {s : J → _}, (∀ j, s j ∈ Y.ring) → (∑ j, Y.gauss.mean fun y => exc (rg (s j y)) (A y)) ≤ ε →
      ∃ d ∈ defects Y.toFibre, Y.gauss.mean d ≤ 5 * ε ∧ ∀ y ∈ S, ∀ j, ∀ᶠ q in deep Y p y,
        len (lat (rg (s j q.2))) (sub (A y) ⊔ ball (κ * q.1)) ≤ κ * q.1 * (2 * ε + d q.2) + v (κ * q.1) q.2 := by
  obtain ⟨w, F, mem, near, U, u, l, h⟩ := h
  obtain ⟨a, i, le, full⟩ := exists_single (f := ((↑) : F → _)) (D := wt n (max (w 0) (w 1))) (fun a => Y.forms_mono
    (sub_nonneg.1 (by rw [wt_eq, ← map_sub]; exact Divisor.std_nonneg (Fin.forall_fin_two.2 (by simp)))) (mem a a.2)) e
  filter_upwards [(eventually_smallSets_subset.2 u).prod_mk (eventually_ge_atTop l)] with p sub θ pos
  obtain ⟨v, hv, d, hd, mv, md, t, fill⟩ := exists_fill i pos e
  refine ⟨v, hv, mv, _, eventually_centres.2 h, fun {J _ s} ring small => ?_⟩
  obtain ⟨c, hc, low, mc⟩ := exists_defects ring ⟨_, i.1⟩ e
  refine ⟨_, add_mem hc hd, ?_, fun y m j => eventually_inf_principal.2 (eventually_curry_iff.2 ?_)⟩
  · have := Y.gauss.mean.mono (f := fun y => exc (Finset.univ.sup fun j => rg (s j y)) (rg (a y))) (g := fun y => ∑ j, exc (rg (s j y)) (A y) +
      (exc (A y) (F.sup fun a => rg (a y)) + exc (Finset.univ.sup fun a : F => rg (a.1 y)) (rg (a y)))) fun y =>
        (excess_triangle₄ _ (A y) _).trans (add_le_add (excess_finset_sup_le_sum ..) (F.sup_attach (fun a => rg (a y)) ▸ excess_triangle₄ ..))
    simp only [Pi.add_def, Weight.map_add, Weight.map_sum] at this ⊢; linarith
  filter_upwards [m, eventually_ge_atTop 0, ((tendsto_id.const_mul_atTop k).const_mul_atTop e).eventually_ge_atTop t] with C m o big
  filter_upwards [m, fill, low] with x m fill low ⟨meets, flat⟩
  have o : 0 ≤ κ * C := by positivity
  have w (a : Y.Pt → Bop V.K) := (a x).lattice_within
  replace m := (len_mono_left ((le x).trans (F.sup_attach fun a => (a x).lattice).le) _ ((finsetSup_within_iff.2 fun a _ => w a).trans (by within))).trans
    (m (meets.mono fun _ h => ⟨sub.1 h.1, shell_anti _ _ sub.2 h.2⟩) flat)
  grw [len_sup_triangle (X := lat (rg (s j x))) (Z := lat (rg (a x))), len_lat_le _ _ o, low, len_sup_triangle (X := lat (rg (a x))) (z := w a), m, fill (flat · 0) _ o]
  simp only [id, Pi.add_apply] at big ⊢; linarith

theorem Controls.exists_form {Z} (h : Controls Y κ ε t Z) (k : 0 < κ) (e : 0 < ε) : ∀ᶠ p in (𝓝 1).smallSets ×ˢ atTop, ∀ θ > 0, ∃ v ∈ integralFormColengthConeCost Y.toFibre,
    Y.gauss.mean (v θ) ≤ θ * ε ∧ ∃ S ∈ centres Y, ∀ {L : Type} [Fintype L] {X : L → _} {F : Set Y.Pt} {a δ}, F.Finite → F ⊆ S → (∀ l, X l ≤ Y.frame (wt n t)) →
      Y.gauss.Integral (wt n t - wt n δ) a → Off Y.sites a → 0 < δ →
      ∑ l, len ((Y.act _ (wt n t) a).act (lat (Y.frame (wt n δ)))) (ball 2⁻¹ ⊔ sub (X l)) < ε * rk (Y.frame (wt n δ)) →
      ∃ f, Y.gauss.Integral (wt n δ) f ∧ θ * (1 - 4 * ε) ≤ Y.gauss.length 0 θ f ∧ ∃ d ∈ defects Y.toFibre, Y.gauss.mean d ≤ 5 * ε ∧
        ∀ l, ∃ z, Y.gauss.Integral (wt n t) z ∧ Y.gauss.Vanishes (wt n t) 4⁻¹ (a * f + z) ∧
          ∀ y ∈ F, X l ≤ Z y → ∀ᶠ q in deep Y p y, (z q.2).len (κ * q.1) ≤ κ * q.1 * (3 * ε + d q.2) + v (κ * q.1) q.2 := by
  obtain ⟨J, _, A, η, slow, sum, h⟩ := h
  choose c hc le using h
  filter_upwards [eventually_all.2 fun j => (slow j).2.2.steep k (slow j).1] with p H θ pos
  choose v hv mv S hS H using fun j => H j θ pos
  refine ⟨fun θ x => ∑ j, v j θ x, by simpa only [Finset.sum_fn] using sum_mem fun j (_ : j ∈ Finset.univ) => hv j,
    by grw [Weight.map_sum, ← sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => mv j, _, iInter_mem.2 hS, fun {L _ X F a δ} fin good frame int off p small => ?_⟩
  have := fin.to_subtype
  let M := {i : L × F // X i.1 ≤ Z i.2}
  have := Fintype.ofFinite M
  obtain ⟨τ, τ0, tiny⟩ := (eventually_all.2 fun j => ((continuous_const_mul (Fintype.card M : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const (slow j).1).exists_gt
  obtain ⟨f, hf, long, C, C0, s, z, hs, hz, rel⟩ := exists_lifts (slow · |>.2.1) (fun (m : M) j => (hc m.1.2 j).1) (·.1.1) frame (fun m => m.2.trans (le _)) int off p pos τ0 small
  choose d hd md H using fun j => H j (s := (s · j)) (fun m => ⟨_, (hs m j).1.1⟩) ((Finset.sum_le_sum fun m _ => (hs m j).2).trans (by simpa using tiny j))
  refine ⟨f, hf, long, fun x => ∑ j, d j x, by simpa only [Finset.sum_fn] using sum_mem fun j (_ : j ∈ Finset.univ) => hd j,
    by grw [Weight.map_sum, ← sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => md j, fun l => ⟨z l, (hz l).1, (hz l).2, fun y i o => ?_⟩⟩
  let m : M := ⟨(l, ⟨y, i⟩), o⟩
  have large {P : Y.Pt → Prop} (h : ∀ᶠ x in Y.large, P x) : ∀ᶠ q in deep Y ‹Set G × ℕ› y, P q.2 ∧ 0 ≤ q.1 ∧ C ≤ ε * (κ * q.1) :=
    mem_inf_of_left (eventually_curry_iff.2 <| ((eventually_ge_atTop 0).and (((tendsto_id.const_mul_atTop k).const_mul_atTop e).eventually_ge_atTop C)).mono
      fun _ l => h.mono fun _ h => ⟨h, l⟩)
  filter_upwards [eventually_all.2 fun j => H j y (Set.mem_iInter.1 (good i) j) m, large ((rel m).and (eventually_all.2 fun j => deep_of_flat (hs m j).1.vanishes)),
    mem_inf_of_right (mem_principal_self _)] with ⟨u, x⟩ H ⟨⟨rel, int⟩, u0, big⟩ ⟨_, flat⟩
  replace u0 : 0 ≤ κ * u := mul_nonneg k.le u0
  dsimp only at H big int ⊢; generalize κ * u = Θ at *
  replace rel : (Bop.power V.K C).1 * z l x = -∑ j, c y j * s m j x := eq_neg_of_add_eq_zero_left (by simpa using rel)
  have a : (z l x).len Θ ≤ ((Bop.power V.K C).1 * z l x).len Θ + C := len_le_of_twist (by simp) C0 Θ (Bop.lattice_within _)
  have this (j) : (c y j * s m j x).len Θ ≤ Θ * (2 * η j + d j x) + v j Θ x := by
    have := (s m j x).lattice_within; have := (c y j).act_within this
    rw [Bop.len, Bop.lattice_mul, len_act_eq _ _ _ (by within)]
    refine (len_mono (le_lat_iff.2 ⟨by simp, Bop.deep_iff.1 (int j (flat · 0))⟩) (act_le_iff.1 ?_)).trans (H j)
    simpa [act_sup, (hc y j).2] using act_ball_le (Bop.norm_le_one_iff.1 (hc y j).1.1) Θ
  grw [a, rel, Bop.len_neg, len_sum_le, Finset.sum_le_sum fun j _ => this j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; nlinarith

end SteinbergForms.Atom
