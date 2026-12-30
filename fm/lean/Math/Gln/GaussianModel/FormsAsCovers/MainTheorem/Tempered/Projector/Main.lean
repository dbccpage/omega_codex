import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.ScalarTower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.BlockAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.SourceDifferentials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Projection

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Asymptotics Filter Topology
open Polynomial hiding X
open Series (leaves leaves_d leaves_fine)

variable {n k K : ℕ} {κ : Type} {H σ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {c d : ℤ} {X : Forms n}

theorem radial_eq : eulerOp false = (radial : FormOperator n) := FormOperator.ext fun X x _ => by
  simp [radial, down, period, Capelli.weyl, Capelli.coord, eulerOp, contractOp_apply, eulerC, sub_eq_add_neg]

theorem leafy_of_leaves (h : X ∈ leaves n) : X ∈ leafy n := by
  have key : leaves n ≤ LinearMap.ker radial := iSup_le fun _ X h => radial_eq (n := n) ▸ h.2 false
  exact ⟨key h, by simp [← anti_radial, show radial X = 0 from key h, show radial (d₁ X) = 0 from key (leaves_d (.inl rfl) h)]⟩

def degrees (n K : ℕ) : Submodule ℂ (Forms n) :=
  ⟨⟨⟨{X | IsDegree K X}, fun a b x s h => by simp [a x s h, b x s h]⟩, fun _ _ _ => rfl⟩, fun _ _ a x s h => by simp [a x s h]⟩

theorem degree_casimir (g : IsDegree (K + 2) X) : casimir X ∈ degrees n (K + 2) := by
  have one {K a} {w : ExteriorFockSpace (Idx n)} (g : HasDegree (K + 1) w) : HasDegree K (Infinity.contract a w) := fun s h => by
    by_cases m : a ∈ s <;> simp [ExteriorFockSpace.contract_apply, m, g (insert a s), h]
  have this (K) (X : Forms n) (g : IsDegree (K + 2) X) : IsDegree K (poisson X) := fun x s h => by simp [poisson, fun a b => @one _ a _ (@one _ b _ (g x)) s h]
  exact sub_mem (add_mem (sub_mem (show _ ∈ degrees n (K + 2) from (this _ _ g).d₂.d₁) (this _ _ g.d₂).d₁) (this _ _ g.d₁).d₂) (this _ _ g.d₁.d₂)

theorem contr_eq_zero (p) (x : Point n) (L : List _) {w : ExteriorFockSpace (Idx n)} (h : ∀ s : Finset _, s.card = L.length → w s = 0) : contr p x L w = 0 := by
  induction L generalizing w with
  | nil => exact h ∅ rfl
  | cons q L r =>
    refine r fun s e => ?_
    rw [clL_apply, clAt, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases m : idx q.1 a ∈ s <;> simp [cl, ExteriorFockSpace.contract_apply, m]; exact .inr (.inr (h _ (by simp [m, e])))

theorem tower_congr {U V : ℕ → ℝ → FormOperator n} (u : ∀ j, IsEuler (U j) (U (j + 1))) (v : ∀ j, IsEuler (V j) (V (j + 1))) (f g : ExteriorFockSpace (Idx n) →ₗ[ℂ] ℂ) {x}
    (h : ∀ R > 0, f (U 0 R X x) = g (V 0 R X x)) (j) : ∀ R > 0, f (U j R X x) = g (V j R X x) := j.rec h fun j e R p => by
  simpa [p.ne'] using ((f.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt R (u j X x R p)).unique
    (((g.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt R (v j X x R p)).congr_of_eventuallyEq ((eventually_gt_nhds p).mono e))

theorem soft_special {T : ℝ → FormOperator n} (s : Soft c T) (R) : T R ∈ Capelli.special n :=
  s.rec (fun _ _ _ b => Subalgebra.smul_mem _ (mul_mem (Thom.conv_sym _ _).1 (Capelli.ops_le_special b.mem)) _) (zero_mem _) fun _ _ a b => add_mem a b

variable (k) in
abbrev Source := {W : Forms (k + 2) // Capelli.Slides W ∧ IsDegree (2 * k + 2) W}

def Towers (T : ℝ → FormOperator (k + 2)) (V : Source k → Forms (k + 2)) (c : ℤ) : Prop :=
  ∀ d B, Deg d B → ∃ X, Tower (c + d) X ∧ ∀ W : Source k, ∀ x ∈ dom _, ∀ R > 0, B (T R (V W)) x ∅ = X 0 R W x ∅

variable {T U : ℝ → FormOperator (k + 2)}

theorem Tower.right {X} {A : FormOperator n} (h : Tower c X) (a : A ∈ ops n) : Tower c fun i R => X i R * A := by
  induction h with
  | mono φ l b => simpa only [mul_assoc] using Tower.mono φ l (mul_mem b a)
  | zero => simp only [Pi.zero_apply, zero_mul]; exact .zero
  | add _ _ p q => simpa only [Pi.add_def, add_mul] using p.add q

theorem Ordered.towers {V} (h : Ordered (Subtype.val : Source k → _) d V) (s : IsHomogeneousSmoothing c T) : Towers T V (c - d) := fun e B b => by
  induction h with
  | of g m =>
    obtain ⟨⟨A, a, rfl⟩, X, t, eq⟩ := And.intro m (g.shiftsSmoothingDegree_const.right (k := c - d + e) (b.shiftsSmoothingDegree_const.left s le_rfl)).hasTower
    exact ⟨_, t.right a, fun W x m R p => eq R p (A W) x m⟩
  | zero => exact ⟨0, .zero, by simp⟩
  | add _ _ p q => obtain ⟨⟨_, s, e⟩, _, t, f⟩ := And.intro p q; exact ⟨_, s.add t, fun W x m R p => by simp [e W x m R p, f W x m R p]⟩

structure IsStep (T : ℝ → FormOperator (k + 2)) (c : ℤ) (K : ℕ) : Prop where
  soft : Soft (c + 1) T
  towers : Towers T (·.1) c
  mem (W : Source k) (R) : T R W ∈ leaves _ ⊓ degrees _ K

theorem differential {D : FormOperator n} (h : D = d₁ ∨ D = d₂) : Deg (-1) D ∧ ∀ {K}, ∀ X ∈ leaves n ⊓ degrees n K, D X ∈ leaves n ⊓ degrees n (K + 1) := by
  have := leaves_d h
  obtain rfl | rfl := h
  exacts [⟨deg_d₁, fun _ x => ⟨this x.1, IsDegree.d₁ x.2⟩⟩, ⟨deg_d₂, fun _ x => ⟨this x.1, IsDegree.d₂ x.2⟩⟩]

namespace IsStep

variable (h : IsStep T c K)
include h

theorem left {B L} (b : Deg d B) (m : ∀ X ∈ leaves _ ⊓ degrees _ K, B X ∈ leaves _ ⊓ degrees _ L) : IsStep (B * T ·) (c + d) L :=
  ⟨b.mild.left h.soft, fun e _ a => add_assoc c d e ▸ h.towers _ _ (a.mul b), fun W R => m _ (h.mem W R)⟩

theorem add (j : IsStep U c K) : IsStep (fun R => T R + U R) c K := ⟨h.soft.add j.soft, fun d B b =>
  let ⟨_, s, e⟩ := h.towers d B b; let ⟨_, t, f⟩ := j.towers d B b; ⟨_, s.add t, fun W x m R p => by simp [e W x m R p, f W x m R p]⟩, fun W R => add_mem (h.mem W R) (j.mem W R)⟩

theorem derivatives : ∃ U : ℕ → ℝ → FormOperator (k + 2), (∀ j, ∀ R > 0, euler^[j] T R = U j R ∧ U j R ∈ Capelli.special _ ∧ ∀ W : Source k, U j R W ∈ leafy _ ⊓ degrees _ K) ∧
    ∀ d B, Deg d B → ∃ X, Tower (c + d) X ∧ ∀ W : Source k, ∀ x ∈ dom _, ∀ j, ∀ R > 0, B (U j R W) x ∅ = X j R W x ∅ := by
  obtain ⟨U, u, rfl, soft⟩ := Series.exists_tower h.soft (fun _ => Soft.smoothFam) fun _ => Soft.exists_euler
  have left {B} (b : B ∈ diffOps (k + 2)) (j) := (u.euler j).left (u.smooth j) b
  have zero {B} (b : B ∈ ops (k + 2)) {W x s} (z : ∀ R, B (U 0 R W) x s = 0) : ∀ j, ∀ R > 0, B (U j R W) x s = 0 :=
    tower_congr (U := fun j R => B * U j R) (V := 0) (left (ops_le b)) (fun _ => .const 0) (.proj s) 0 fun R _ => z R
  have rad : radial ∈ ops (k + 2) := radial_eq ▸ (Series.deg_keep false).mem
  refine ⟨U, fun j R p => ⟨euler_iterate u.euler j R p, soft_special (soft j) R, fun W => ⟨⟨?_, ?_⟩, fun x s ne => zero (one_mem _) (fun R => (h.mem W R).2 x s ne) j R p⟩⟩,
    fun d B b => (h.towers d B b).imp fun X ⟨t, e⟩ => ⟨t, fun W x m => tower_congr (U := fun j R => B * U j R) (left (ops_le b.mem)) t.isEuler (.proj ∅) (.proj ∅) (e W x m)⟩⟩
  · exact Forms.ext fun x _ => funext fun s => zero rad (fun R => congrArg (· x s) (leafy_of_leaves (h.mem W R).1).1) j R p
  · exact Forms.ext fun x _ => funext fun s => zero (anti_radial ▸ add_mem (mul_mem d₁_mem rad) (mul_mem rad d₁_mem))
      (fun R => congrArg (· x s) (leafy_of_leaves (h.mem W R).1).2) j R p

end IsStep

theorem Tower.le {X u} (h : Tower c X) (o : 0 ≤ σ) (lt : σ < u) {V : κ × Datum k H → _} (m : V ∈ tame (xi σ) _) (j) :
    (fun a => X j a.2.R (V a) a.2.x ∅) =O[⊤] fun a => a.2.R ^ c * a.2.unit u := by
  induction h with
  | @mono i φ A l b =>
    exact IsBigO.mul (f₁ := fun a : κ × Datum k H => (a.2.R : ℂ) ^ i) (g₂ := (·.2.unit u)) (.of_norm_le fun a => by simpa [abs_of_pos a.2.R_pos] using zpow_le_zpow_right₀ a.2.radius l)
      ((((Fil.base le_rfl b).mollify_le o lt m H _).comp_tendsto (k := fun a => (a, a.2)) le_top).congr_right (by simp))
  | zero => exact isBigO_zero ..
  | add _ _ a b => exact a.add b

theorem exists_contr (L : List (Bool × Bool × Option (Fin n))) : ∃ B, Deg (L.map (cost ·.2)).sum B ∧ ∀ X : Forms n, ∀ x ∈ dom n, contr x.2.1 x L (X x) = B X x ∅ := by
  induction L with
  | nil => exact ⟨1, .one, fun _ _ _ => rfl⟩
  | cons q L p =>
    obtain ⟨⟨B, b, e⟩, A, a, f⟩ := And.intro p (differentialOrder_basic q.2 q.1)
    exact ⟨B * A, b.mul a (add_comm ..).le, fun X x m => (congrArg _ (f X x m).symm).trans (e _ x m)⟩

theorem Tower.special {X} (h : Tower (n := n) c X) (j R) : X j R ∈ Capelli.special n :=
  h.rec (fun _ _ _ a => mul_mem (Subalgebra.smul_mem _ (Thom.conv_sym _ _).1 _) (Capelli.ops_le_special a)) (zero_mem _) fun _ _ a b => add_mem a b

theorem rightDerivWord_cons (q L) : rightDerivWord (q :: L) X = rightD q.1 q.2.1 q.2.2 (rightDerivWord L X) := by simp [rightDerivWord]

theorem leafy_rightDerivWord (h : X ∈ leafy n) (L) : rightDerivWord L X ∈ leafy n := by
  induction L with
  | nil => exact h
  | cons q L p => rw [rightDerivWord_cons]; exact leafy_right _ _ _ p

theorem Shows.rightDerivWord {p Φ} (h : Shows p [] X Φ) (L) : Shows p [] (rightDerivWord L X) (rightDerivWord L Φ) := by
  induction L with
  | nil => exact h
  | cons q L p => simp only [rightDerivWord_cons]; exact p.right _ _ _

theorem isStep_of {B l e L} (s : IsHomogeneousSmoothing c T) (b : Deg (1 - l) B) (h : Ordered (Subtype.val : Source k → _) l (B • Subtype.val)) (f : ∀ R, Fine e (T R))
    (m : ∀ X ∈ leaves _ ⊓ degrees _ (2 * k + 2), B X ∈ leaves _ ⊓ degrees (k + 2) L) (g : ∀ X, IsDegree L X → ∀ R, IsDegree K (T R X)) : IsStep (T · * B) (c - l) K := by
  refine ⟨b.mild.right s.soft, by simpa only [Towers, Module.End.mul_apply, Pi.smul_apply, Module.End.smul_def] using h.towers s, fun W R => ?_⟩
  have := m W ⟨Submodule.mem_iSup_of_mem 0 (isLeafForm_iff.1 W.2.1.leaf), W.2.2⟩
  rw [Module.End.mul_apply]; exact ⟨leaves_fine (f R) this.1, g _ this.2 R⟩

theorem isStep (h : T ∈ steps (k + 2)) : ∃ c, ∃ K : ℕ, IsStep T c (K + 2) ∧ c = 2 * k - 1 - K := by
  have a := differential (n := k + 2) (.inl rfl); have b := differential (n := k + 2) (.inr rfl)
  obtain ⟨x, y⟩ := source_order (W := (Subtype.val : Source k → _)) (·.2.1) (·.2.2)
  have p (R) := Fine.newton (n := k + 2) R
  have s (R) : Fine (-1) (S R : FormOperator (k + 2)) := ((p R).1.mul (p _).2).sub ((p R).2.mul (p _).1)
  have p₂ := isStep_of (l := 2) spun_zero_P b.1 y (p · |>.1) b.2 fun _ g => g.P
  obtain rfl | rfl | rfl | rfl := h
  · refine ⟨-1, 2 * k, ?_, by omega⟩
    convert ((isStep_of (l := 2) spun_two_homotopy b.1 y s b.2 fun _ g => g.S).left a.1 a.2).add
      ((isStep_of (l := 3) spun_two_homotopy (b.1.mul a.1) (by rw [mul_smul]; exact x.op b.1) s (fun X h => by rw [Module.End.mul_apply]; exact b.2 _ (a.2 X h)) fun _ g => g.S).add
        ((isStep_of (l := 2) spun_two_homotopy a.1 x s a.2 fun _ g => g.S).left b.1.neg fun X h => by rw [LinearMap.neg_apply]; exact neg_mem (b.2 X h))) using 2
    exacts [by noncomm_ring, rfl]
  · exact ⟨_, 2 * k + 1, isStep_of (l := 2) spun_zero_P a.1 x (p · |>.1) a.2 fun _ g => g.P, by omega⟩
  · exact ⟨_, 2 * k + 1, p₂, by omega⟩
  simp only [mul_assoc]; exact ⟨_, 2 * k + 2, p₂.left a.1 a.2, by omega⟩

variable (o : 0 ≤ σ) (lt : σ < 4⁻¹) (sep : Separates σ μ)
include o lt sep

theorem IsStep.falls (h : IsStep T c (K + 2)) (sum : c = 2 * k - 1 - K) : ∀ᶠ Q in multiples, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ N in atTop,
    ∀ {κ : Type} {W : κ → Forms (k + 2)}, IsSource σ μ N W → Falls δ fun R i => project Q T R (W i) := by
  obtain ⟨U, good, towers⟩ := h.derivatives
  choose B deg val using exists_contr (n := k + 2)
  choose X tower eq using fun L => towers _ _ (deg L)
  choose m bridge using exists_bridge (k := k)
  have fin := List.finite_length_le (Bool × Bool × Option (Fin (k + 2))) (Fintype.card (Idx (k + 2)))
  filter_upwards [fin.eventually_all.2 fun L _ => (tower L).gains o lt sep (m L)] with Q gains
  filter_upwards [fin.eventually_all.2 gains, Ioo_mem_nhdsGT (show 0 < (1 - 4 * σ) / 2 by linarith)] with δ gains small
  filter_upwards [fin.eventually_all.2 gains, (eventually_all_finset Q.support).2 fun j _ => eventually_ge_atTop (2 * (Q.coeff j).natDegree)] with N gains big κ W w L H
  let S (i) : Source k := ⟨W i, w.slides i, w.degree i⟩
  replace good (j) (a : Datum k H) := good j a.R a.R_pos
  have src : (W ·.1) ∈ smooth (sources (κ × Datum k H) σ μ) N := fun L l => ⟨fun B b M => (w.tame L l B b M).imp fun _ h a => h a.1,
    w.within.imp fun _ h a => diffOps_within (list_prod_mem (List.forall_mem_map.2 fun q _ => sub_mem (Thom.R_diffOps q.1 _ _) (by
      split; exacts [Subalgebra.smul_mem _ (sum_mem fun _ _ => Thom.R_diffOps _ _ _) _, zero_mem _]))) _ (h a.1), fun a => cuspidal_of (w.char a.1) L⟩
  have rest (j) : (fun a => U j a.2.R (W a.1)) ∈ smooth (tails fun a : κ × Datum k H => a.2.R ^ c * a.2.unit (1 - 2 * δ)) N := fun L l => by
    refine ⟨fun d B b => ?_, fun a _ => leafy_rightDerivWord ((good j a.2).2.2 (S a.1)).1 L⟩
    obtain ⟨X, t, e⟩ := towers d B b
    refine (t.le (u := 1 - 2 * δ) (by positivity) (by linarith [small.2]) (tame_xi o lt (src L l).1) j).congr (fun a => ?_) fun a => by
      simp only [zpow_add₀ a.2.R_pos.ne', zpow_zero]; ring
    have : Shows a.2.x.2.1 [] (rightDerivWord L (B (U j a.2.R (W a.1)))) (rightDerivWord L (X j a.2.R (W a.1))) :=
      Shows.rightDerivWord (.of fun x m _ => e (S a.1) x m j _ a.2.R_pos) L
    rw [rightDerivWord_comm (rightD_comm (Capelli.ops_le_special b.mem)), rightDerivWord_comm (B := X j a.2.R) (rightD_comm (t.special j a.2.R))] at this
    exact (this _ rfl).symm
  have main : Graded (fun a : κ × Datum k H => a.2.R ^ c * gain δ a.2) fun a => Q.sum fun j q => aeval (model a.2) q (U j a.2.R (W a.1)) a.2.x := fun L => by
    by_cases l : L.length ≤ Fintype.card (Idx (k + 2))
    · refine (gains L l src).congr (fun a => ?_) fun a => by rw [zpow_add₀ a.2.R_pos.ne']; ring
      simp only [sum_def, map_sum]
      exact Finset.sum_congr rfl fun j _ => (bridge L a.2 _ ((good j a.2).2.2 (S a.1)).1 (.of fun x m e => e ▸ (val L _ x m).trans (eq L (S a.1) x m j _ a.2.R_pos))).symm
    · exact (isBigO_zero ..).congr_left fun a => (contr_eq_zero _ _ _ fun s e => (l (e ▸ s.card_le_univ)).elim).symm
  have all : (fun a : κ × Datum k H => Tail.word a.2.l a.2.x L (project Q T a.2.R (W a.1) a.2.x)) =O[⊤] fun a => (a.2.R * a.2.l) ^ (-δ) / a.2.l ^ (2 * k + 3) := by
    simp only [project, sum_def, fun j a => (good j a).1, LinearMap.sum_apply, Module.End.mul_apply]
    by_cases l : L.length = K + 2
    · refine ((main.worded L).add (.fun_sum fun j m => (worded_poly (smooth_mono (rest j) (big j m))).mono
        (((isBigO_refl ..).mul (unit_le (u := 1 - 2 * δ) small.1.le (by simp))).congr_left fun _ => (mul_div_assoc ..).symm) L)).congr (by simp [sum_def]) fun a => ?_
      have := a.2.R_pos; have := a.2.one
      rw [gain, sub_eq_add_neg, Real.rpow_add (by positivity), show c = (2 * k : ℕ) - (K + 1 : ℕ) by omega, zpow_sub₀ a.2.R_pos.ne', zpow_natCast, zpow_natCast]
      simp [Fintype.prod_prod_type, Fin.prod_univ_succ, Datum.ratio, l, -Finset.prod_div_distrib, div_pow]; field_simp; ring
    refine (isBigO_zero ..).congr_left fun a => (word_eq_zero _ _ _ fun s e => (sum_mem fun j _ => ?_ : _ ∈ degrees _ (K + 2)) _ s (e ▸ l)).symm
    exact aeval_apply_smul_mem_of_le_comap ((good j a.2).2.2 (S a.1)).2 _ _ fun _ => degree_casimir
  refine (isBigO_top.1 all).imp fun C h i R l x p q near nat => ?_
  obtain ⟨b, adapted⟩ := exists_adapted nat.mem
  exact (h (i, ⟨l, R, x, 0, b, nat, adapted, by rw [norm_zero]; nlinarith, q, p, near⟩)).trans_eq (by rw [Real.norm_of_nonneg (by dsimp only; positivity)])

theorem projects : Projects σ μ := by
  have fin : (steps (k + 2)).Finite := by simp [steps]
  obtain ⟨Q, one, h⟩ := fin.eventually_all.2 fun T m => let ⟨_, _, h, e⟩ := isStep m; h.falls o lt sep e
  obtain ⟨δ, h, pos⟩ := ((fin.eventually_all.2 (h 1)).and self_mem_nhdsWithin).exists
  exact ⟨Q * 1, by rwa [mul_one], δ, pos, (fin.eventually_all.2 h).exists.imp fun N h _ _ w T m => h T m w⟩

end FormsAsCovers.Summit.Tempered.Leaf
