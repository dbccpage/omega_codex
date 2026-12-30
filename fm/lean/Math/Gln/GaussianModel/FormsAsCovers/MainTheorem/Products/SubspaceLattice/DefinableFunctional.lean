import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SubmodularFunction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.Main

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union
open Tests.Filtration hiding gap
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g o : Point} {W : Stage F}
  {N A N' A' : ℕ → W.Sub} {I J I' J' : W.Part} {𝒟 : Family W}

open Stage

def Under (f : ℕ → ℝ) (c : ℝ) : Prop := ∀ η > 0, ∀ᶠ k in atTop, f k ≤ c + η

namespace Under

variable {f f' : ℕ → ℝ} {c c' : ℝ}

theorem of_tendsto (h : Tendsto f atTop (𝓝 c)) : Under f c := fun _ p => h.eventually_le_const (lt_add_of_pos_right c p)

theorem const (c) : Under (fun _ => c) c := of_tendsto tendsto_const_nhds

theorem mono (h : Under f c) (a : ∀ k, f' k ≤ f k) (b : c ≤ c') : Under f' c' := fun η p => (h η p).mono fun k l => by linarith [a k]

theorem add (h : Under f c) (k : Under f' c') : Under (fun k => f k + f' k) (c + c') :=
  fun _ p => ((h _ (half_pos p)).and (k _ (half_pos p))).mono fun _ l => by linarith [l.1, l.2]

theorem mul (h : Under f c) (z : 0 ≤ c') : Under (c' * f ·) (c' * c) := fun _ p => let ⟨η, p, l⟩ := exists_pos_mul_lt p c'; (h η p).mono fun _ _ => by nlinarith

theorem sum {κ : Type} {s : Finset κ} {f : κ → ℕ → ℝ} {c : κ → ℝ} (h : ∀ j ∈ s, Under (f j) (c j)) : Under (fun k => ∑ j ∈ s, f j k) (∑ j ∈ s, c j) := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons _ _ _ k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (k h.2)

theorem le (h : Under f c) (t : Tendsto f (hyperfilter ℕ) (𝓝 c')) : c' ≤ c :=
  le_of_forall_pos_le_add fun η p => le_of_tendsto t (Nat.hyperfilter_le_atTop (h η p))

end Under

namespace Stage

def Tends (g : Point) (N : ℕ → W.Sub) (I : W.Part) : Prop := Tendsto (fun k => gap g (.principal (N k)) I) atTop (𝓝 0)

theorem gap_le_add (g) (I I' J : W.Part) : gap g I J ≤ gap g I I' + gap g I' J := by simp only [gap]; linarith [excess_triangle₃ g I I' J, excess_triangle₃ g J I' I]

namespace Tends

theorem congr (h : Tends g N I) (e : gap g I J = 0) : Tends g N J := squeeze_zero (fun _ => gap_nonneg ..) (fun _ => by simpa [e] using gap_le_add g _ I J) h

theorem sup (h : Tends g N I) (k : Tends g A J) : Tends g (fun k => N k ⊔ A k) (I ⊔ J) := squeeze_zero (fun _ => gap_nonneg ..)
  (fun k => by rw [principal_sup]; exact (add_le_add (excess_sup_sup_le₂ ..) (excess_sup_sup_le₂ ..)).trans_eq (add_add_add_comm ..)) (add_zero (0 : ℝ) ▸ h.add k)

theorem inf (h : Tends g N I) (k : Tends g A J) : Tends g (fun k => N k ⊓ A k) (I ⊓ J) := squeeze_zero (fun _ => gap_nonneg ..)
  (fun k => by rw [principal_inf]; exact (add_le_add (excess_inf_inf_le₂ ..) (excess_inf_inf_le₂ ..)).trans_eq (add_add_add_comm ..)) (add_zero (0 : ℝ) ▸ h.add k)

theorem map (h : Tends g N I) (a : ∀ k, (N k).IsTame g) (b : I.IsTame g) (p : g.Pos) (u : W.Endo e) : Tends (g + e) (u.push <| N ·) (u.map I) :=
  squeeze_zero (fun _ => gap_nonneg ..) (fun k => have a : Part.IsTame _ g := frequently_principal (a k)
    u.map_principal _ ▸ add_le_add (a.excess_endo_map_le_of_isTame b p u) (b.excess_endo_map_le_of_isTame a p u)) h

theorem comap (h : Tends (g + e) N I) (a : ∀ k, (N k).IsTame (g + e)) (b : I.IsTame (g + e)) (p : g.Pos) (u : W.Endo e) : Tends g (u.pull <| N ·) (u.comap I) :=
  have key {I J : W.Part} (a : I.IsTame (g + e)) (b : J.IsTame (g + e)) : exc g (u.comap I) (u.comap J) ≤ exc (g + e) I J :=
    (Part.IsTame.excess_map_eq_comap_of_isTame (frequently_image _ (a.mono fun _ k => k.pull u p)) b p u).ge.trans (excess_mono₂ (u.gc.l_u_le I) le_rfl _)
  squeeze_zero (fun _ => gap_nonneg ..) (fun k => u.comap_principal _ ▸ add_le_add (key (frequently_principal (a k)) b) (key b (frequently_principal (a k)))) h

theorem under (h : Tends g N I) (k : Tends g A J) : Under (fun k => gap g (.principal (N k)) (.principal (A k))) (gap g I J) :=
  (Under.of_tendsto ((h.add k).add_const (gap g I J))).mono (fun k => by
    linarith [gap_le_add g (.principal (N k)) I (.principal (A k)), gap_le_add g I J (.principal (A k)), gap_comm g J (.principal (A k))]) (by simp)

end Tends

structure Approx (g : Point) (I : W.Part) (N : ℕ → W.Sub) : Prop where
  tame (k : ℕ) (e : Point) : (N k).IsTame (g + e)
  slow (k : ℕ) (e : Point) (t : ℚ≥0) : fault (W.vertex F.slowAxis t) (g + e) ⊥ (N k) = 0
  tends (e : Point) : Tends (g + e) N (span e I)

theorem exists_approx (h : W.plain.Def g I) : ∃ N, Approx g I N := by
  classical
  obtain ⟨f, onto⟩ := exists_surjective_nat Point
  choose r δ J N sum _ isDef spans le near tame _ using fun k : ℕ => h.exists_module (Family.isFine_plain W) rfl ((Finset.range k).image f) (Nat.one_div_pos_of_nat (n := k))
  have row k e : g + e = r k + (δ k + e) := by rw [← add_assoc, sum]
  refine ⟨N, fun k e => row k e ▸ tame k _, fun k e => ?_, fun e => ?_⟩
  · rw [row k, ← Point.split (δ k + e), ← add_assoc]
    refine ((isDef k).add _ |>.span (Family.isFine_plain W) (by simp)).fault_slow fun t => ?_
    rw [add_right_comm, add_assoc (r k), ← Pi.single_add, add_assoc, Family.span, Family.bot, Order.Ideal.principal_bot, sup_bot_eq]
    exact le_antisymm ((gap_le_add ..).trans (add_nonpos (spans k _).le ((isDef k).gap_slow ..).le)) (gap_nonneg ..)
  · obtain ⟨j, rfl⟩ := onto e
    refine squeeze_zero' (.of_forall fun _ => gap_nonneg ..) ((eventually_gt_atTop j).mono fun k l => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    exact add_le_of_nonpos_of_le (row k _ ▸ ((gap_eq_zero.1 (spans k _)).1.trans ((isDef k).sits_span_span ..)).mono le_rfl (span_mono _ (le k)))
      (near k _ (Finset.mem_image_of_mem f (Finset.mem_range.2 l)))

def approx (g : Point) (I : W.Part) : ℕ → W.Sub := Classical.epsilon (Approx g I)

theorem approx_spec (h : W.plain.Def g I) : Approx g I (approx g I) := Classical.epsilon_spec (exists_approx h)

theorem Approx.tends_span (a : Approx g I N) (h : 𝒟.Def g I) (fine : 𝒟.IsFine) (s e) : Tends (g + Dir.slow.by s + e) N (𝒟.span e I) :=
  (add_assoc g _ e ▸ (a.tends _).congr ((fine.plain h).gap_slow e s)).congr <| gap_eq_zero.2 ⟨.of_le le_sup_left,
    .sup_le (.of_le le_rfl) (Sits.mono (fine.gen e (h.has.add _)).le le_rfl (span_mono e (h.bot_le fine)))⟩

end Stage

variable [NeZero d]

structure Setup (F : Frame ι X H) where
  C : ℚ≥0 → ℝ
  D : ℕ → ℚ≥0 → ℚ≥0 → ℝ
  w : Point
  plain (i : Dir) : i ≠ .one → i ≠ .slow → w i = 0
  le : (2 * F.centre w + F.span w) * w .one ≤ 1
  A : ℝ

namespace Setup

variable (S : Setup F)

def test (τ : ι → Transport.Test H) (g : Point) (I : W.Part) : ℝ := if 1 ≤ g .slow then limUnder (hyperfilter ℕ) fun k => Stage.test τ S.w g (approx g I k) else 0

def flawCostConstant : ℝ := ∑ o ∈ F.box S.w, ∑ j with S.w (F.axis j).i ≠ 0, |S.D F.r₁ 1 (S.w .one)| * ((F.r₁ + 2) * (|S.C 1| * (1 + o .slow)))

def rowCost : ℝ := ∑ o ∈ F.wideBox S.w, |S.C 1| * (1 + |S.C 1|) * (1 + o .slow)

def C₀ : ℝ := F.cost S.w * |S.A| * (S.flawCostConstant + S.rowCost) + 1

def C₁ : ℝ := (8 * d + 9) * S.C₀

theorem flawCostConstant_nonneg : 0 ≤ S.flawCostConstant := by unfold flawCostConstant; positivity

theorem cost_rowConstant_nonneg : 0 ≤ S.rowCost := by unfold rowCost; positivity

theorem C₀_pos : 0 < S.C₀ := 
  add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (F.cost S.w).cast_nonneg (abs_nonneg _)) (add_nonneg S.flawCostConstant_nonneg S.cost_rowConstant_nonneg)) one_pos

theorem C₁_pos : 0 < S.C₁ := mul_pos (by positivity) S.C₀_pos

theorem split {m : ℕ} (h : o ∈ Fintype.piFinset fun i => (Finset.range (m + 1)).image fun j : ℕ => j * S.w i) (g) :
    g + o = g + Dir.slow.by (o .slow) + Dir.one.by (o .one) ∧ o .one ≤ m * S.w .one := by
  choose j l e using Frame.mem_grid.1 h
  have z i (a : i ≠ .one) (b : i ≠ .slow) : o i = 0 := by rw [← e, S.plain i a b, mul_zero]
  refine ⟨(congrArg _ (funext fun i => ?_)).trans (add_assoc ..).symm, (e _).ge.trans (mul_le_mul_left (Nat.cast_le.2 (l _)) _)⟩
  have := z i; cases i <;> simpa using this

variable (𝒟) in
class Fits : Prop where
  fine : 𝒟.IsFine
  reg : 𝒟.IsReg F.first S.C (S.D F.r₁)

end Setup

namespace Family

omit [NeZero d] in
theorem Reg.irr_le {x u C D t} (R : 𝒟.Reg x u C D) (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) (m : t ≤ u) :
    R.irr g t I J ≤ |C| * (𝒟.kernel g (x.i.by u) I ⊤ + 𝒟.kernel g (x.i.by u) J ⊤) := by
  have := R.chain (Y := fun j => if j = 0 then I else J) 1 m (monotone_nat_of_le_succ fun j => by cases j <;> simp [l]) fun j => by split_ifs <;> assumption
  simp only [Finset.sum_range_one, ite_true, zero_add, one_ne_zero, ite_false] at this
  exact this.trans (mul_le_mul (le_abs_self C) (add_le_add_left (le_ciInf fun s => (𝒟.kernel_le g I J s).trans (excess_mono₂ (inf_le_inf_right _ le_top) le_rfl g)) _)
    (add_nonneg (kernel_nonneg ..) (kernel_nonneg ..)) (abs_nonneg C))

omit [NeZero d] in
theorem kernel_top (g e) : 𝒟.kernel g e ⊤ ⊤ = 0 := by simp [kernel, excess_eq_zero_of_le (le_top (α := W.Part))]

omit [NeZero d] in
theorem Def.defect_slow {u : W.Endo e} {t} (fine : 𝒟.IsFine) (z : e .slow = 0) (op : 𝒟.Op u) (y : t .slow = 0) (a : 𝒟.Def g I) (b : 𝒟.Def g J)
    (a' : 𝒟.Def (g + e) I') (b' : 𝒟.Def (g + e) J') (s) : 𝒟.defect u (g + Dir.slow.by s) t I J I' J' = (1 + s / g .slow) * 𝒟.defect u g t I J I' J' := by
  have c := add_right_comm g e t ▸ a'.span fine y
  rw [defect, defect, add_right_comm g _ t, add_right_comm (g + t), (fine.plain ((b.span fine y).inf (c.comap z op (a.has.add t)))).excess_add_slow_of_definable (fine.plain (a.span fine y)),
    (fine.plain (add_right_comm g e t ▸ b'.span fine y)).excess_add_slow_of_definable (fine.plain ((b.span fine y).map_sup fine z op c))]
  simp [y, z, mul_add]

end Family

namespace Setup

variable (S : Setup F) [fits : S.Fits 𝒟] {τ : ι → Transport.Test H}

theorem ratio_le (one : 1 ≤ g .slow) (s : ℚ≥0) : (1 + s / g .slow : ℝ) ≤ 1 + s := add_le_add_right (div_le_self s.cast_nonneg (mod_cast one)) _

theorem gap_span (h : 𝒟.Def g I) (m : o ∈ F.wideBox S.w) : gap (g + o) (span o I) (𝒟.span (Dir.one.by (o .one)) I) = 0 := by
  have a := approx_spec (fits.fine.plain h)
  have b := (a.tends o).add ((S.split m g).1 ▸ a.tends_span h fits.fine _ _)
  exact (gap_nonneg ..).antisymm' (ge_of_tendsto' (add_zero (0 : ℝ) ▸ b) fun _ => (gap_le_add ..).trans (add_le_add (gap_comm ..).le le_rfl))

theorem under_fault (h : 𝒟.Def g I) (a : ∀ e, Tends (g + e) N (𝒟.span e I)) {θ t : ℚ≥0} (p : 0 < θ) (l : t + (F.r₁ + 1) * θ ≤ 1) :
    Under (fun k => fault (W.vertex F.first θ) (g + Dir.one.by t) (N k) ⊤) (|S.D F.r₁ 1 θ| * ((F.r₁ + 2) * (|S.C 1| * 𝒟.lack g I))) := by
  obtain ⟨R⟩ := fits.reg.reg one_pos le_rfl
  let f k (j : ℕ) := gap (g + Dir.one.by (t + j * θ)) (.principal (N k)) (𝒟.span (Dir.one.by (t + j * θ)) I)
  have z k j : 0 ≤ f k j := gap_nonneg ..
  have top e : gap (g + e) (.principal ⊤) (𝒟.span e ⊤) = 0 := by
    rw [Order.Ideal.principal_top]; exact gap_eq_zero.2 ⟨(sits_top h.has.pos e).mono le_rfl le_sup_left, .of_le le_top⟩
  have main k := R.fault (N := ⊤) (A := N k) (η := ∑ j ∈ .range (F.r₁ + 2), f k j) h (.top h.has) le_top p l fun j m =>
    add_le_of_le_of_nonpos (Finset.single_le_sum (f := f k) (fun j _ => z k j) (Finset.mem_range_succ_iff.2 m)) (top _).le
  have irr := (Finset.range (F.r₁ + 2)).sum_le_card_nsmul _ _ fun (j : ℕ) m => R.irr_le (t := t + j * θ) h (.top h.has) le_top
    (l.trans' (by gcongr; exact mod_cast Finset.mem_range_succ_iff.1 m))
  refine (((Under.const _).add (.sum (f := fun j k => f k j) fun _ _ => .of_tendsto (a _))).mul (abs_nonneg (S.D F.r₁ 1 θ))).mono (fun k => (main k).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg (Finset.sum_nonneg fun _ _ => R.nonneg ..) (Finset.sum_nonneg fun j _ => z k j)))) ?_
  rw [Finset.sum_const_zero, add_zero]
  exact mul_le_mul_of_nonneg_left (irr.trans_eq (by rw [Family.kernel_top, Finset.card_range, nsmul_eq_mul, add_zero]; push_cast; rfl)) (abs_nonneg _)

theorem under_koszulLength_of_definable (h : 𝒟.Def g I) (one : 1 ≤ g .slow) (a : Approx g I N) : Under (fun k => quotientIrregularity S.w g (N k)) (S.flawCostConstant * 𝒟.lack g I) := by
  have z := 𝒟.kernel_nonneg g (Dir.one.by 1) I ⊤
  simp only [quotientIrregularity, fun k o => (a.tame k o).jump, Finset.sum_const_zero, zero_add, flawCostConstant, Finset.sum_mul]
  refine .sum fun o m => .sum fun j n => ?_
  replace n := (Finset.mem_filter.1 n).2
  obtain rfl | rfl : j = 0 ∨ j = 3 := by by_contra! k; exact n (S.plain _ (F.axis_injective.ne k.1) (F.axis_injective.ne k.2))
  swap; exact (Under.const 0).mono (fun k => ((fault_top ..).trans (a.slow k o _)).le) (by positivity)
  obtain ⟨e, l⟩ := S.split m g
  rw [e]
  refine (S.under_fault (fits.fine.slow (o .slow) h) (a.tends_span h fits.fine _) (θ := S.w .one) (t := o .one) (pos_of_ne_zero n)
    (S.le.trans' (by rw [add_mul (2 * _)]; exact add_le_add (mod_cast l) (by gcongr; exact mod_cast F.axis_le n)))).mono (fun _ => le_rfl) ?_
  rw [Family.lack, h.kernel_slow (e := Dir.one.by 1) (.top h.has) fits.fine (by simp)]
  simp only [mul_assoc]; gcongr _ * (_ * (_ * (?_ * _))); exact ratio_le one _

theorem sum_defect {u : W.Endo e} (z : e .slow = 0) (op : 𝒟.Op u) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (a' : 𝒟.Def (g + e) I') (b' : 𝒟.Def (g + e) J') (l : I ≤ J)
    (l' : I' ≤ J') (p : u.map I ≤ I') (q : u.map J ≤ J') (one : 1 ≤ g .slow) : ∑ o ∈ F.wideBox S.w, 𝒟.defect u (g + Dir.slow.by (o .slow)) (Dir.one.by (o .one)) I J I' J' ≤
      S.rowCost * (𝒟.lack g I + 𝒟.lack g J + 𝒟.lack (g + e) I' + 𝒟.lack (g + e) J' + 𝒟.defect u g 0 I J I' J' + 𝒟.defect u g (Dir.one.by 1) I J I' J') := by
  obtain ⟨R⟩ := fits.reg.reg one_pos le_rfl
  have pos t : 0 ≤ 𝒟.defect u g t I J I' J' := add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)
  have k g I : 0 ≤ 𝒟.lack g I := 𝒟.kernel_nonneg ..
  rw [rowCost, Finset.sum_mul]
  refine Finset.sum_le_sum fun o m => ?_
  have le : o .one ≤ 1 := (S.split m g).2.trans (mod_cast S.le)
  rw [a.defect_slow fits.fine z op (by simp) b a' b', mul_comm _ (1 + _ : ℝ), mul_assoc, mul_assoc]
  refine mul_le_mul (ratio_le one _) ((R.compare z op a b a' b' l l' p q le).trans (mul_le_mul (le_abs_self _) ?_
    (add_nonneg (add_nonneg (add_nonneg (pos _) (pos _)) (R.nonneg ..)) (R.nonneg ..)) (abs_nonneg _))) (pos _) (by positivity)
  linarith [R.irr_le a b l le, R.irr_le a' b' l' le, k g I, k g J, k (g + e) I', k (g + e) J', mul_nonneg (abs_nonneg (S.C 1)) (add_nonneg (pos 0) (pos (Dir.one.by 1)))]

variable (bounds : F.Bounds S.w τ S.A)
include bounds

theorem tendsto_test (h : 𝒟.Def g I) (one : 1 ≤ g .slow) : Tendsto (fun k => Stage.test τ S.w g (approx g I k)) (hyperfilter ℕ) (𝓝 (S.test τ g I)) := by
  have a := approx_spec (fits.fine.plain h)
  have := (((((S.under_koszulLength_of_definable h one a).add (.const (quotientIrregularity S.w g (⊥ : W.Sub)))).add (.sum (s := F.wideBox S.w) fun o _ =>
    (a.tends o).under (A := ⊥) (J := ⊥) (by simp [Tends, gap]))).mul (mul_nonneg (F.cost S.w).cast_nonneg bounds.nonneg)).mono
      (fun k => bounds.near g (approx g I k) ⊥) le_rfl) 1 one_pos
  simp only [bounds.test_bot, sub_zero, abs_le] at this
  obtain ⟨x, -, k⟩ := isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map fun k => Stage.test τ S.w g (approx g I k)) (Nat.hyperfilter_le_atTop this)
  rw [test, ite_eq_left one]; exact tendsto_nhds_limUnder ⟨x, k⟩

theorem abs_test_sub (h : 𝒟.Def g I) (one : 1 ≤ g .slow) (Z : W.Sub) : |S.test τ g I - Stage.test τ S.w g Z| ≤
    F.cost S.w * S.A * (S.flawCostConstant * 𝒟.lack g I + quotientIrregularity S.w g Z + ∑ o ∈ F.wideBox S.w, gap (g + o) (span o I) (.principal Z)) :=
  have a := approx_spec (fits.fine.plain h)
  (((((S.under_koszulLength_of_definable h one a).add (.const _)).add (.sum fun o _ => (a.tends o).under (A := fun _ => Z) (by simp [Tends, gap]))).mul
    (mul_nonneg (F.cost S.w).cast_nonneg bounds.nonneg)).mono (fun k => bounds.near g (approx g I k) Z) le_rfl).le ((S.tendsto_test bounds h one).sub_const _).abs

theorem isTest : 𝒟.IsTest (S.test τ) S.C₀ := ⟨fits.fine, S.C₀_pos, fun {g e I J I' J' u} z op a b a' b' l l' p q => by
  have fine := fits.fine
  have pos t : 0 ≤ 𝒟.defect u g t I J I' J' := add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)
  have k g I : 0 ≤ 𝒟.lack g I := 𝒟.kernel_nonneg ..
  have all := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (k g I) (k g J)) (k (g + e) I')) (k (g + e) J')) (pos 0)) (pos (Dir.one.by 1))
  by_cases one : 1 ≤ g .slow; swap
  · simpa [test, one, z] using mul_nonneg S.C₀_pos.le all
  have two : 1 ≤ (g + e) .slow := one.trans le_self_add
  have x {g I} (h : 𝒟.Def g I) := approx_spec (fine.plain h)
  have rows : Under (fun k => apart S.w g (approx g I k) (approx g J k ⊓ u.pull (approx (g + e) I' k)) +
      apart S.w (g + e) (approx (g + e) J' k) (u.push (approx g J k) ⊔ approx (g + e) I' k))
      (∑ o ∈ F.wideBox S.w, 𝒟.defect u (g + Dir.slow.by (o .slow)) (Dir.one.by (o .one)) I J I' J') := by
    simp only [apart, ← Finset.sum_add_distrib]
    refine .sum fun o m => ?_
    have t {g I} (h : 𝒟.Def g I) := (S.split m g).1 ▸ (x h).tends_span h fine _ _
    have tame {g I} (h : 𝒟.Def g I) := (S.split m g).1 ▸ (fine.plain ((fine.slow _ h).span fine (by simp))).tame
    have r := add_right_comm g e o
    refine (((t a).under ((t b).inf ((r ▸ t a').comap (r ▸ ((x a').tame · o)) (r ▸ tame a') (a.has.pos.add o) u))).add
      ((t b').under ((r ▸ (t b).map ((x b).tame · o) (tame b) (a.has.pos.add o) u).sup (t a')))).mono (fun _ => le_rfl) ?_
    rw [Family.defect, ← (S.split m g).1, gap, gap, r, excess_eq_zero_of_le (le_inf (𝒟.span_mono _ l) (u.gc.le_u (fine.map_span_le op p _))),
      excess_eq_zero_of_le (sup_le (fine.map_span_le op q _) (𝒟.span_mono _ l')), zero_add, add_zero]
  have c := mul_nonneg (F.cost S.w).cast_nonneg bounds.nonneg
  refine (((((((S.under_koszulLength_of_definable a one (x a)).add (S.under_koszulLength_of_definable b one (x b))).add (S.under_koszulLength_of_definable a' two (x a'))).add (S.under_koszulLength_of_definable b' two (x b'))).add
    (rows.mono (fun _ => le_rfl) (S.sum_defect z op a b a' b' l l' p q one))).mul c).mono
      (fun k => (bounds.map u a.has.pos fun o _ => ⟨(x a).tame k o, (x b).tame k o, (x a').tame k o, (x b').tame k o⟩).trans_eq (by ring)) ?_).le
    (((S.tendsto_test bounds b' two).sub (S.tendsto_test bounds a' two)).sub ((S.tendsto_test bounds b one).sub (S.tendsto_test bounds a one))).abs
  rw [C₀, abs_of_nonneg bounds.nonneg]
  linarith [mul_nonneg (mul_nonneg c S.flawCostConstant_nonneg) (add_nonneg (pos 0) (pos (Dir.one.by 1)))]⟩

end Setup

end FormsAsCovers.Summit.Products.Lat
