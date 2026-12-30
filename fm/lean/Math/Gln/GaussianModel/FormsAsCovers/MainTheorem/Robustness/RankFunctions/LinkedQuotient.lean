import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.FreeSheafCover

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory
open RamanujanBound (GrMod Axes)
open Transport (IsAmple Same)
open Summit.Model.Over (mem_step)
open Products.Rough (HasLengths submoduleKoszulLength ex_iInf_le)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

theorem Rel.exists_eq {n} {R : Rows K (ample H) n Y.all.sec} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (ρ : ∀ a, Submodule Kᵐᵒᵖ (M.obj a × (Fin (n a) → K)))
    (one : ∀ {a v w}, ample H a → (v, w) ∈ ρ a → R.act a a 1 *ᵥ w = w)
    (mem : ∀ {a b : Deg H} {s v w}, ample H a → ample H b → s ∈ Y.all.sec ↑(b - a) → (v, w) ∈ ρ a → (M.act a b (Y.all.of (b - a) s) v, R.act a b s *ᵥ w) ∈ ρ b) :
    ∃ Z : Rel M R, ∀ {a}, ample H a → Z.row a = ρ a :=
  ⟨⟨fun a => ⨆ _ : ample H a, ρ a, fun {a v w} => by by_cases g : ample H a; exacts [by simpa [g] using one (v := v) (w := w) g, by simp +contextual [g]],
    fun p q m => by rw [iSup_pos p, iSup_pos q]; exact mem p q m⟩, fun g => iSup_pos g⟩

variable [big : Fact (X.IsBig H)] {A : Space H 𝕋} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M] {Z : Rel M A.R} {η : ℝ} {N : ℕ}

variable (Z) in
def Rel.IsMap : Prop := ∀ ⦃a⦄, ample H a → Rk (A.whole a) (Z.image ⊤ a) = 0 ∧ Rk (bwd (Z.row a) ⊥) ⊥ = 0

omit big [HasLengths M] in
theorem Rel.le_whole {S} : Z.image S a ≤ A.whole a := fun w m => ⟨w, (mem_fwd.1 m).elim fun _ h => Z.one h.2⟩

omit big [HasLengths M] in
theorem Rel.relationPreimage_image_bot_le : bwd (Z.row a) (Z.image ⊥ a) ≤ bwd (Z.row a) ⊥ := fun v m => by
  obtain ⟨w, m, r⟩ := mem_relationPreimage_iff.1 m
  obtain ⟨_, rfl, s⟩ := mem_fwd.1 m
  exact mem_relationPreimage_iff.2 ⟨0, rfl, by simpa using sub_mem r s⟩

namespace Rel.IsMap
open Space
variable (k : Z.IsMap) (g : ample H a) (𝔸 : Axes (Y.all.deg H) d) (cv : IsConvex 𝔸.h.1)
include k g

omit [HasLengths M] in
theorem plus_top : A.plus (Z.image ⊤) a = A.whole a := plus_le.antisymm fun v m => (mem_plus (Z.keeps _) (Weak.isConvex_of_ample g)).2 ⟨m, by
  rintro θ z _ rfl
  exact Rk.le_closure_iff.2 (k ((ample H).up g z)).1 (keeps_whole.mem (Weak.isConvex_of_ample g) (Weak.isConvex_of_ample ((ample H).up g z))
    (mem_step (u := θ • 𝐡) (Y.all.one (big.out.smul z).nonneg) a) m)⟩

omit [HasLengths M] in
theorem kills {v} (q : ample H b) (l : a.1 ≤ b.1) (z : M.act a b (Y.all.of (b - a) 1) = 0) : A.rows.act a b 1 *ᵥ v ∈ A.cl (Z.image ⊥) b := by
  have one : 1 ∈ Y.all.sec ↑(b - a) := Y.all.one (sub_nonneg.2 l)
  refine ((gc_grow _).monotone_l (a := Mx.img (A.R.act a b 1)) (saturated_iff_fg.2 fg_plus (le_zero_iff.1 ?_))) (by rw [grow_img, rows_one l]; exact ⟨v, rfl⟩)
  rw [← A.R.mul_one one, Mx.img_mul, Rk.map_left, ← (k g).1]
  refine Rk.anti_right fun w m => le_plus (Z.keeps _) (Weak.isConvex_of_ample q) ?_
  obtain ⟨v, -, r⟩ := mem_fwd.1 m
  exact mem_fwd.2 ⟨_, by rw [z]; rfl, Z.mem g q one r⟩

include cv

omit big in
theorem socle_le {W W'} (l : W ≤ A.whole a) (next : ∀ i, Rk (W.map (Mx.lin (A.R.act a (a + 𝔸.h) (scalars 𝔸 i)))) W' = 0) :
    ex W (Z.image ⊥ a) ≤ (d + 1) * ex W' (Z.image ⊥ _) + submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a := by
  have q := (ample H).add g cv
  let T := ⨅ i, (Z.image ⊥ (a + 𝔸.h)).comap (Mx.lin (A.R.act a _ (scalars 𝔸 i)))
  have h₁ : ex W T ≤ (d + 1) * ex W' (Z.image ⊥ _) := (ex_iInf_le ..).trans ((Finset.sum_le_card_nsmul _ _ (ex W' (Z.image ⊥ _)) fun i _ =>
    (ex_map ..).ge.trans ((ex_triangle _ W' _).trans (add_le_of_nonpos_left (congrArg ENNReal.toReal (next i)).le))).trans_eq (by simp))
  have h₂ : ex (W ⊓ T) (Z.image ⊤ a ⊓ T) = 0 := (Rk.real_eq_zero_iff (Rk.ne_top _ _)).2 (le_zero_iff.1 ((Rk.inf_inf W T (Z.image ⊤ a) T).trans (by simpa using (Rk.mono_left l).trans (k g).1.le)))
  have h₃ : ex (Z.image ⊤ a ⊓ T) (Z.image ⊥ a) ≤ dm (bwd (Z.row a) T) :=
    le_trans (ex_mono (U' := fwd _ (bwd (Z.row a) T)) (fun w m => mem_fwd.2 ((mem_fwd.1 m.1).imp fun _ h => ⟨mem_relationPreimage_iff.2 ⟨w, m.2, h.2⟩, h.2⟩)) le_rfl) ex_fwd_le
  have h₄ : ex (bwd (Z.row a) T) (⨅ j, (M.act a (a + 𝔸.h) (𝔸.cen j)).hom.ker) ≤ 0 := (ex_iInf_le ..).trans <| Finset.sum_nonpos fun i _ =>
    (ex_map _ _ ⊥).ge.trans <| le_trans (dim_submodule_mono (le_trans (by
      rintro _ ⟨v, m, rfl⟩
      obtain ⟨w, m, r⟩ := mem_relationPreimage_iff.1 m
      have := Z.mem g q (mem_step (Tests.Filtration.value_mem (𝔸.mem i)) a) r
      rw [add_sub_cancel_left, Tests.Filtration.of_value (𝔸.mem i)] at this
      exact mem_relationPreimage_iff.2 ⟨_, (Submodule.mem_iInf _).1 m i, this⟩) Z.relationPreimage_image_bot_le)) (congrArg ENNReal.toReal (k q).2).le
  have h₅ := Products.Rough.socle_le (z := 𝔸.cen) 𝔸.mem (⊤ : Products.GradedSubmodules M) a
  rw [Products.GradedSubmodules.top_apply, top_inf_eq] at h₅
  linarith only [h₁, h₂, h₃, h₄, h₅, ex_triangle W (W ⊓ T) (Z.image ⊥ a), ex_triangle (W ⊓ T) (Z.image ⊤ a ⊓ T) (Z.image ⊥ a), show ex W (W ⊓ T) = ex W T from Rk.real_self_inf ..,
    ex_triangle (bwd (Z.row a) T) (⨅ j, (M.act a (a + 𝔸.h) (𝔸.cen j)).hom.ker) ⊥]

theorem plus_le {V} (am : ample H 𝔸.h) (v : A.R.Keeps V) (e : a + 𝔸.h = b) : ex (A.plus V a) (Z.image ⊥ a) ≤ (d + 1) * ex (V b) (Z.image ⊥ b) + submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a :=
  e ▸ k.socle_le g 𝔸 cv Space.plus_le fun i => plus_mem v g (by rwa [add_sub_cancel_left]) (mem_step (Tests.Filtration.value_mem (𝔸.mem i)) a)

end Rel.IsMap

variable [NeZero d] {F : 𝕋.base.flat.Mod H} [HasLengths F] {S : Products.GradedSubmodules F}

variable (d) in
def margin : ℕ := 2 * Hodge.steps d + (d + 1)

structure Converts (h : Deg H) (N : ℕ) (η : ℝ) (M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (S : Products.GradedSubmodules F) : Prop where
  linked : ∀ K ≤ N, Linked h K η M S
  flaw (𝔸) [Same (𝕋.base.flat.all.axes H) 𝔸] : 𝔸.h = h → ∀ n ∈ Set.Icc 1 N, submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot S)) (n • h) ≤ conversionConstantCost d * η
  kills ⦃b : Deg H⦄ : ample H b → ∀ n ∈ Set.Icc 1 N, (n • h).1 ≤ b.1 → M.act (n • h) b (Y.all.of (b - n • h) 1) = 0 → ∀ x, F.act (n • h) b (𝕋.base.flat.all.of (b - n • h) 1) x ∈ S.1 b

def LinksFreely (h : Deg H) (N : ℕ) (η : ℝ) (M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) (S : Products.GradedSubmodules F) : Prop := ∃ (A : Space H 𝕋) (Z : Rel M A.R) (R : Rel F A.rows),
  (Z.IsMap ∧ Generated A.R) ∧ (∀ ⦃a v : Deg H⦄, ample H a → IsConvex v.1 → A.R.Kernels a v 0) ∧ ∀ K ≤ N, ∀ n ∈ Set.Icc 1 K, RowwiseApproximation h K η M S Z R n (n • h)

def Bed.IsFree (Γ : Bed H 𝕋) : Prop := ∀ ⦃a v : Deg H⦄, ample H a → IsConvex v.1 → Hall Γ.R a v 0

omit [HasLengths M] [NeZero d] [HasLengths F] in
theorem LinksFreely.mono {K} : LinksFreely h N η M S → K ≤ N → LinksFreely h K η M S | ⟨A, Z, R, x, y, t⟩, l => ⟨A, Z, R, x, y, fun _ k => t _ (k.trans l)⟩

omit [HasLengths M] [NeZero d] [HasLengths F] in
theorem Converts.mono {K} (c : Converts h N η M S) (l : K ≤ N) : Converts h K η M S :=
  ⟨fun _ k => c.linked _ (k.trans l), fun 𝔸 _ e n m => c.flaw 𝔸 e n ⟨m.1, m.2.trans l⟩, fun _ g n m => c.kills g n ⟨m.1, m.2.trans l⟩⟩

omit [HasLengths M] [NeZero d] [HasLengths F] in
theorem Linked.quot : Linked h N η M S → Linked h N η M (⊥ : Products.GradedSubmodules (Products.GradedSubmodules.quot S)) := fun ⟨A, Z, R, t⟩ => ⟨A, Z, R.map (Products.GradedSubmodules.proj S), fun n m => by
  have key a U : bwd ((R.map (Products.GradedSubmodules.proj S)).row a) U = (bwd (R.row a) U).map (S.1 a).mkQ := by ext; simp [mem_relationPreimage_iff, Rel.map, Products.GradedSubmodules.proj]; grind
  replace t := t n m
  refine ⟨t.old, t.new, by simp [key, t.top], by simp [key, t.bot], fun w m => ?_, R.image_map .. ▸ t.onto, t.quot, t.sub⟩
  rw [R.image_map] at m
  obtain ⟨v, m, r⟩ := mem_fwd.1 m
  obtain ⟨y, m, s⟩ := mem_relationPreimage_iff.1 (t.bot.ge ((Submodule.Quotient.mk_eq_zero _).1 m))
  exact (Submodule.sub_mem_iff_left _ m).1 (t.single (mem_fwd.2 ⟨v - v, sub_self v, sub_mem r s⟩))⟩

open Space in
set_option maxHeartbeats 800000 in
theorem converts_of (gen : Generated A.R) (k : Z.IsMap) (R : Rel F A.rows) (𝔸 : Axes (Y.all.deg H) d) (am : ample H 𝔸.h) (pos : 0 ≤ η) (eq : ∀ ⦃a⦄, ample H a → bwd (R.row a) (A.cl (Z.image ⊥) a) = S.1 a)
    (l : ∀ n ∈ Set.Icc 1 (N + margin d), letI a := n • 𝔸.h; (submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a ≤ η ∧ ex ⊤ (bwd (Z.row a) ⊤) ≤ η) ∧
      bwd (R.row a) ⊤ = ⊤ ∧ R.image ⊥ a = ⊥ ∧ ex (Mx.img (A.rows.act a a 1)) (R.image ⊤ a) ≤ η) :
    (∀ K ≤ N, ∀ n ∈ Set.Icc 1 K, RowwiseApproximation 𝔸.h K (2 * η) M S Z R n (n • 𝔸.h)) ∧ Converts 𝔸.h N (2 * η) M S := by
  have cv := Weak.isConvex_of_ample am
  have g {n : ℕ} (p : 1 ≤ n) : ample H (n • 𝔸.h) := by convert ample_ray am cv (n - 1) using 1; rw [sub_nsmul _ p]; module
  have next {V} (v : A.R.Keeps V) (n : ℕ) (m : n ∈ Set.Icc 1 (N + margin d)) : ex (A.plus V (n • 𝔸.h)) (Z.image ⊥ _) ≤ (d + 1) * ex (V ((n + 1) • 𝔸.h)) (Z.image ⊥ _) + η :=
    (k.plus_le (g m.1) 𝔸 cv am v (succ_nsmul ..).symm).trans (add_le_add le_rfl (l n m).1.1)
  have jump (n : ℕ) (m : n ∈ Set.Icc 1 (N + margin d)) : ex (A.plus (Z.image ⊥) (n • 𝔸.h)) (Z.image ⊥ _) ≤ η := by simpa using next (Z.keeps ⊥) n m
  have total (n : ℕ) m x : ∃ w, (x, w) ∈ R.row (n • 𝔸.h) := (mem_relationPreimage_iff.1 ((l n m).2.1.ge (Submodule.mem_top (x := x)))).imp fun _ => And.right
  refine (and_iff_left_of_imp fun t => ⟨fun K le => ⟨A, Z, R, t K le⟩, fun 𝔸' _ e n m => ?flaw, fun b q n m le z x => ?_⟩).2 fun K le n m => ?tie
  case tie =>
    have mem : n ∈ Set.Icc 1 (N + margin d) := ⟨m.1, by have := m.2; omega⟩
    obtain ⟨⟨-, onto⟩, -, single, coker⟩ := l n mem
    have c := Weak.isConvex_of_ample (g m.1)
    have top : A.cl (Z.image ⊤) (n • 𝔸.h) = Mx.img (A.rows.act (n • 𝔸.h) _ 1) := by rw [cl, k.plus_top (g m.1), grow_whole]
    have dense {n : ℕ} (p : 1 ≤ n) V : ex (A.whole (n • 𝔸.h)) V = ex (Z.image ⊤ _) V :=
      ((ex_triangle _ (Z.image ⊤ _) V).trans (add_le_of_nonpos_left (congrArg ENNReal.toReal (k (g p)).1).le)).antisymm (ex_mono Z.le_whole le_rfl)
    have low : dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj (n • 𝔸.h))) ≤ ex (Z.image ⊤ (n • 𝔸.h)) (Z.image ⊥ _) + η := by
      have : ex (bwd (Z.row (n • 𝔸.h)) ⊤) (bwd (Z.row _) ⊥) ≤ ex (Z.image ⊤ (n • 𝔸.h)) (Z.image ⊥ _) :=
        le_trans (ex_mono (U' := bwd _ (Z.image ⊤ _)) (fun v m => mem_relationPreimage_iff.2 ((mem_relationPreimage_iff.1 m).imp fun _ h => ⟨mem_fwd.2 ⟨v, trivial, h.2⟩, h.2⟩)) Z.relationPreimage_image_bot_le) excess_relationPreimage_le
      linarith only [this, onto, ex_triangle ⊤ (bwd (Z.row (n • 𝔸.h)) ⊤) ⊥, ex_triangle (bwd (Z.row (n • 𝔸.h)) ⊤) (bwd (Z.row _) ⊥) ⊥,
        show dm (bwd (Z.row (n • 𝔸.h)) ⊥) = 0 from congrArg ENNReal.toReal (k (g m.1)).2]
    refine ⟨by linarith only [low, pos], ?_, top_unique fun x _ => mem_relationPreimage_iff.2 ((total n mem x).imp fun w r => ⟨top.ge ⟨w, R.one r⟩, r⟩), eq (g m.1), single.trans_le bot_le,
      by rw [top]; linarith only [coker, pos], fun V v far => ?_, fun V j v i => ?_⟩ <;> rw [cl, cl, ex_grow _ fg_plus fg_plus]
    · rw [k.plus_top (g m.1), abs_sub_le_iff]
      have := ex_triangle (A.whole (n • 𝔸.h)) (A.plus (Z.image ⊥) _) (Z.image ⊥ _)
      rw [dense m.1] at this
      exact ⟨by linarith only [pos, show ex (A.whole (n • 𝔸.h)) (A.plus (Z.image ⊥) _) ≤ dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj (n • 𝔸.h))) from
        (ex_mono le_rfl (le_plus (Z.keeps ⊥) c)).trans ((dense m.1 _).trans_le ex_fwd_le)], by linarith only [this, low, jump n mem]⟩
    · have : ∀ n ≥ d + 1, ex (A.whole (n • 𝔸.h)) (V _) ≤ (d + 2) ^ n * ex (A.whole ((d + 1) • 𝔸.h)) (V _) := Nat.le_induction
        (le_mul_of_one_le_left (ex_nonneg ..) (one_le_pow₀ (by linarith))) fun n far ih => by
          obtain ⟨x, chart, -⟩ := Summit.Near.exists_chart_eq Y ⟨_, cv⟩
          have sec i : (x i).1 ∈ Y.all.sec ↑((n + 1) • 𝔸.h - n • 𝔸.h) := succ_nsmul 𝔸.h n ▸ mem_step (Y.mem_of_isChart chart i) _
          have := ex_nonneg (A.whole ((d + 1) • 𝔸.h)) (V _)
          grw [ex_step (U := V _) sec (gen (g (by omega)) (by rw [sub_eq_add_neg, ← sub_nsmul _ (by omega)]; exact convex_nsmul cv _) (succ_nsmul ..).symm chart)
            fun i _ => v.mem (convex_nsmul cv _) (convex_nsmul cv _) (sec i), ih, pow_succ', mul_assoc]
          gcongr; simp
      grw [k.plus_top (g m.1), ex_mono le_rfl (le_plus v c), this n far, dense (by omega)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) m.2) (ex_nonneg ..)
    have : ∀ j ≥ n + 1, j ≤ K → ex (A.plus V (n • 𝔸.h)) (Z.image ⊥ _) ≤ (d + 2) ^ j * (ex (V (j • 𝔸.h)) (Z.image ⊥ _) + 2 * η) := by
      have step (j : ℕ) (m : j ∈ Set.Icc 1 (N + margin d)) : ex (A.plus V (j • 𝔸.h)) (Z.image ⊥ _) + 2 * η ≤ (d + 2) * (ex (V ((j + 1) • 𝔸.h)) (Z.image ⊥ _) + 2 * η) := by
        linarith only [next v j m, pos, mul_nonneg d.cast_nonneg pos, ex_nonneg (V ((j + 1) • 𝔸.h)) (Z.image ⊥ _)]
      refine Nat.le_induction (fun _ => ?_) fun j _ ih _ => ?_ <;> grw [pow_succ, mul_assoc, ← step _ ⟨by have := m.1; omega, by omega⟩]
      · exact (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_left (add_nonneg (ex_nonneg ..) (by positivity)) (one_le_pow₀ (by linarith)))
      · grw [ih (by omega), ex_mono (le_plus v (convex_nsmul cv j)) le_rfl]
    exact (ex_mono le_rfl (le_plus (Z.keeps ⊥) c)).trans ((this j i.1 i.2).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) i.2) (add_nonneg (ex_nonneg ..) (by positivity))))
  case flaw =>
    refine Space.irregularity_new_axes_le Z (R.map (Products.GradedSubmodules.proj S)) (Z.keeps ⊥) 𝔸 𝔸' e am (g m.1) (by positivity) fun j _ => ?_
    have mem : n + j ∈ Set.Icc 1 (N + margin d) := by have := m.1; have := m.2; unfold margin; constructor <;> omega
    rw [← add_smul]
    generalize n + j = n at mem
    obtain ⟨⟨reg, onto⟩, -, single, coker⟩ := l n mem
    refine ⟨by linarith only [reg, pos], ?_, ?_⟩ <;> rw [Rel.error]
    · linarith only [onto, jump n mem, show ex (A.whole (n • 𝔸.h)) (Z.image ⊤ _) = 0 from congrArg ENNReal.toReal (k (g mem.1)).1,
        show ex (Z.image ⊥ (n • 𝔸.h)) (A.plus (Z.image ⊥) _) = 0 from Rk.real_eq_zero (le_plus (Z.keeps ⊥) (convex_nsmul cv n)),
        show dm (bwd (Z.row (n • 𝔸.h)) ⊥) = 0 from congrArg ENNReal.toReal (k (g mem.1)).2, ex_triangle (bwd (Z.row (n • 𝔸.h)) (A.plus (Z.image ⊥) _)) (bwd (Z.row _) ⊥) ⊥,
        (ex_mono le_rfl Z.relationPreimage_image_bot_le).trans (excess_relationPreimage_le (Z := Z.row (n • 𝔸.h)) (U := A.plus (Z.image ⊥) _))]
    rw [Rel.image_map, Rel.image_map, show ex (R.image (Products.Rough.pre _ ⊥) _) _ = 0 from Rk.real_eq_zero fun w m => ?_,
      show ex ⊤ (bwd ((R.map _).row _) ⊤) = 0 from Rk.real_eq_zero fun x _ => ?_, show dm (bwd ((R.map _).row _) _) = 0 from Rk.real_eq_zero fun x m => ?_]
    · simpa using! coker.trans (by linarith only [pos])
    · obtain ⟨w, m, ⟨x, _⟩, r, ⟨⟩⟩ := mem_relationPreimage_iff.1 m
      exact (Submodule.Quotient.mk_eq_zero _).2 ((eq (g mem.1)).le (mem_relationPreimage_iff.2 ⟨_, m, r⟩))
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact mem_relationPreimage_iff.2 ((total n mem x).imp fun _ r => ⟨trivial, _, r, rfl⟩)
    obtain ⟨x, m, r⟩ := mem_fwd.1 m
    obtain ⟨y, m, s⟩ := mem_relationPreimage_iff.1 ((eq (g mem.1)).ge ((Submodule.Quotient.mk_eq_zero _).1 m))
    rwa [sub_eq_zero.1 (show w - y = 0 from single.le (mem_fwd.2 ⟨x - x, sub_self x, (R.row _).sub_mem r s⟩))]
  obtain ⟨w, r⟩ := total n ⟨m.1, le_add_right m.2⟩ x
  exact (eq q).le (mem_relationPreimage_iff.2 ⟨_, k.kills (g m.1) q le z, R.mem (g m.1) q (𝕋.base.flat.all.one (sub_nonneg.2 le)) r⟩)

end FormsAsCovers.Summit.Robustness.Values
