import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.GenerationCriterion
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.DiskantInequality

noncomputable section
namespace RankTwoForms.Hybrid.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Lin.Sub

section
variable {Ω : Lin} [Tensor Ω]

theorem add_zero' (X : SubsystemClass Ω) : X + 0 = X := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨S, -, c, n, a⟩ := SubsystemClass.exists_sites C N A
  simp [SubsystemClass.zero_def, subsystemClassMk_add c n a]

scoped instance : AddCommMonoid (SubsystemClass Ω) where
  add_comm := SubsystemClass.add_comm
  add_zero := add_zero'
  zero_add X := (SubsystemClass.add_comm ..).trans (add_zero' X)
  nsmul := nsmulRec
  add_assoc X Y Z := by
    obtain ⟨C, N, A, S, s, -, c, n, a, rfl⟩ := X.exists_off Set.countable_empty
    obtain ⟨C', N', A', T, t, d, c', n', a', rfl⟩ := Y.exists_off s
    obtain ⟨D, M, B, U, -, e, _, m, _, rfl⟩ := Z.exists_off (s.union t)
    have key {S} {X Y Z : Ω.Sub Unit} (z : On S Z) (x : On Sᶜ X) (y : On Sᶜ Y) : (X ⊔ Y) ⊓ Z = X ⊓ Z ⊔ Y ⊓ Z := by
      simpa [show Z.pow Unit = Z by ext; simp] using finsetSup_inf_pow (s := .univ) (X := fun b => cond b X Y)
        fun | true, _ => (On.indep_compl z x).symm | false, _ => (On.indep_compl z y).symm
    rw [subsystemClassMk_add c n a, subsystemClassMk_add c' n' a', subsystemClassMk_add c n a, subsystemClassMk_add (S := S ∪ T), key m, inf_comm N (_ ⊔ _), key n]
    · congr 1 <;> ac_rfl
    all_goals sites

theorem map_sum' {Ω' : Lin} [Tensor Ω'] {α : Type*} (σ : SitedFieldEmbedding Ω Ω') (s : Finset α) (X : α → SubsystemClass Ω) : σ.subsystemMap (∑ a ∈ s, X a) = ∑ a ∈ s, σ.subsystemMap (X a) :=
  map_sum (AddMonoidHom.mk ⟨σ.subsystemMap, by simp [SubsystemClass.zero_def]⟩ σ.subsystemMap_add) ..

theorem mul_full_le (X Y : SubsystemClass Ω) : X * full Y.whole ≤ X + Y := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := SubsystemClass.exists_pair X Y
  rw [whole_subsystemClassMk, full_sys, subsystemClassMk_mul c n a n' n' a', subsystemClassMk_add c n a c' n' a']
  exact subsystemClassMk_le le_sup_left

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {K K' X Y : ∀ n, SubsystemClass (Ω n)} {ξ η : NS 𝓕} {α β : Type} {s : Finset α} {p b Λ : ℝ}

local notation "d" => Fintype.card ι

theorem tendsto_zero {x y : ℕ → NS 𝓕} (p : ∀ m, 0 ≤ x m) (l : ∀ m, x m ≤ y m) (t : Tendsto y atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) :=
  squeeze_zero_norm (fun m => NS.norm_le_iff.2 ⟨(neg_nonpos.2 (smul_nonneg (norm_nonneg _) NS.H_nonneg)).trans (p m), (l m).trans (NS.le_norm _)⟩)
    (tendsto_zero_iff_norm_tendsto_zero.1 t)

theorem isPart_zero : IsPart 𝓕 0 := isPart_subsystemClassMk (by simpa [SubsystemClass.one_def] using (isIdeal_one (𝓕 := 𝓕)).whole) (by simp)

theorem isPart_sum {K : α → ∀ n, SubsystemClass (Ω n)} (h : ∀ a, IsIdeal 𝓕 (K a)) (s : Finset α) : IsPart 𝓕 (∑ a ∈ s, K a) :=
  Finset.sum_induction _ _ (fun _ _ => .add) isPart_zero fun a _ => (h a).1

theorem localShare_add_left (h : IsIdeal 𝓕 K) (y : IsPart 𝓕 Y) (x : IsPart 𝓕 X) : localShare 𝓕 (K + Y) X ≤ localShare 𝓕 K X := by
  have f := isIdeal_full y.2
  have := localShare_mul_mul h f x isIdeal_one.1
  grw [localShare_le_divisor f isIdeal_one.1, divisor_full y.2, add_zero, mul_one] at this
  exact (localShare_anti (h.mul f) (h.add y) (.of_forall fun _ => mul_full_le ..) x).trans this

theorem localShare_add_add (h : IsIdeal 𝓕 K) (h' : IsIdeal 𝓕 K') (x : IsPart 𝓕 X) (y : IsPart 𝓕 Y) :
    localShare 𝓕 (K + K') (X + Y) ≤ localShare 𝓕 K X + localShare 𝓕 K' Y := by
  grw [← localShare_add_left h h'.1 x, ← localShare_add_left h' (h.1.add x) y, add_left_comm K']
  simp only [localShare, add_assoc, sub_add_sub_cancel, le_rfl]

theorem isIdeal_sum {K : α → ∀ n, SubsystemClass (Ω n)} (h : ∀ a, IsIdeal 𝓕 (K a)) {a} (m : a ∈ s) :
    IsIdeal 𝓕 (∑ a ∈ s, K a) ∧ divisor 𝓕 (∑ a ∈ s, K a) ≤ divisor 𝓕 (K a) := by
  classical
  rw [← Finset.add_sum_erase _ _ m]
  exact ⟨(h a).add (isPart_sum h _), divisor_add_le (h a) (isPart_sum h _)⟩

theorem localShare_sum_le {X : α → ∀ n, SubsystemClass (Ω n)} (h : IsIdeal 𝓕 K) (x : ∀ a, IsIdeal 𝓕 (X a)) (s : Finset α) :
    localShare 𝓕 K (∑ a ∈ s, X a) ≤ ∑ a ∈ s, localShare 𝓕 K (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp [localShare]
  | cons a s _ ih =>
    grw [Finset.sum_cons, Finset.sum_cons, ← ih, ← localShare_add_left h (x a).1 (isPart_sum x s)]
    simp only [localShare, add_assoc, sub_add_sub_cancel, le_rfl]

theorem divisor_prod_add [Fintype β] {K : β → ∀ n, SubsystemClass (Ω n)} (h : ∀ a, IsIdeal 𝓕 (K a)) (c : Pairwise fun a b => divisor 𝓕 (K a + K b) = 0) (x : IsPart 𝓕 X) :
    divisor 𝓕 (∏ a, K a + X) = ∑ a, divisor 𝓕 (K a + X) := by
  refine le_antisymm ?_ ?_
  · induction (Finset.univ : Finset β) using Finset.cons_induction with
    | empty => simpa using divisor_add_le isIdeal_one x
    | cons a s _ ih => grw [Finset.prod_cons, Finset.sum_cons, divisor_mul_add_le (h a) (.prod fun a _ => h a) x, ih]
  simpa only [localShare, divisor_prod fun a _ => h a, Finset.sum_sub_distrib, sub_le_sub_iff_left] using
    localShare_prod_le (s := .univ) (fun a _ => h a) (c.set_pairwise _) x

theorem exists_grid [Fintype β] [Nonempty β] {K : α → β → ∀ n, SubsystemClass (Ω n)} (h : ∀ j a, IsIdeal 𝓕 (K j a))
    (c : ∀ j, Pairwise fun a b => divisor 𝓕 (K j a + K j b) = 0) (s : Finset α) : ∃ (γ : Type) (_ : Fintype γ) (f : γ → α → β),
    Fintype.card γ = Fintype.card β ^ s.card ∧ ∀ X, IsPart 𝓕 X → divisor 𝓕 (∑ j ∈ s, ∏ a, K j a + X) = ∑ g, divisor 𝓕 (∑ j ∈ s, K j (f g j) + X) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, Classical.arbitrary _, by simp⟩
  | cons j s n ih =>
    obtain ⟨γ, _, f, e, ih⟩ := ih
    refine ⟨β × γ, inferInstance, fun p => Function.update (f p.2) j p.1, by simp [e, n, pow_succ'], fun X x => ?_⟩
    rw [Finset.sum_cons, add_assoc, divisor_prod_add (h j) (c j) ((isPart_sum (fun j => .prod fun a _ => h j a) s).add x), Fintype.sum_prod_type]
    congr! 1 with a
    rw [add_left_comm, ih _ ((h j a).1.add x)]
    congr! 2 with g
    dsimp only
    rw [add_left_comm, Finset.sum_cons, add_assoc, Function.update_self]
    congr! 4 with i m
    exact (Function.update_of_ne (ne_of_mem_of_not_mem m n) ..).symm

variable (𝓕) in
def Fits (K : ∀ n, SubsystemClass (Ω n)) (ξ : NS 𝓕) : Prop := ∃ Z : ℕ → _, (∀ m, IsIdeal 𝓕 (Z m)) ∧ Tendsto (fun m => NS.cls 𝓕 fun n => (Z m n).whole) atTop (𝓝 ξ) ∧
  Tendsto (fun m => divisor 𝓕 (Z m)) atTop (𝓝 (divisor 𝓕 K)) ∧ Tendsto (fun m => localShare 𝓕 K (Z m)) atTop (𝓝 0)

theorem Fits.nef (h : Fits 𝓕 K ξ) : (ξ - divisor 𝓕 K).Nef :=
  let ⟨_, z, a, b, _⟩ := h; .of_tendsto (a.sub b) (.of_forall fun m => by simp [(z m).divisor_eq])

theorem localShare_swap (K X : ∀ n, SubsystemClass (Ω n)) : localShare 𝓕 X K = localShare 𝓕 K X + divisor 𝓕 X - divisor 𝓕 K := by
  rw [localShare, localShare, add_comm X]; abel

theorem Fits.add (f : Fits 𝓕 K ξ) (f' : Fits 𝓕 K' η) (h : IsIdeal 𝓕 K) (h' : IsIdeal 𝓕 K') : Fits 𝓕 (K + K') (ξ + η) := by
  obtain ⟨⟨Z, z, a, b, c⟩, Z', z', a', b', c'⟩ := And.intro f f'
  have t := tendsto_zero (fun m => localShare_nonneg (h.add h'.1) ((z m).1.add (z' m).1)) (fun m => localShare_add_add h h' (z m).1 (z' m).1) (by simpa using c.add c')
  have t' := tendsto_zero (fun m => localShare_nonneg ((z m).add (z' m).1) (h.1.add h'.1)) (fun m => localShare_add_add (z m) (z' m) h.1 h'.1) (by
    simpa only [← localShare_swap, zero_add, sub_self] using ((c.add b).sub_const (divisor 𝓕 K)).add ((c'.add b').sub_const (divisor 𝓕 K')))
  refine ⟨fun m => Z m + Z' m, fun m => (z m).add (z' m).1, (a.add a').congr fun m => by simp [NS.cls_fun_mul (z m).whole (z' m).whole], ?_, t⟩
  convert (t'.sub t).add_const (divisor 𝓕 (K + K')) using 2
  · rw [localShare_swap (K + K')]; abel
  · simp

theorem Fits.sum {K : α → ∀ n, SubsystemClass (Ω n)} {ξ : α → NS 𝓕} (f : ∀ a, Fits 𝓕 (K a) (ξ a)) (h : ∀ a, IsIdeal 𝓕 (K a)) (n : s.Nonempty) :
    Fits 𝓕 (∑ a ∈ s, K a) (∑ a ∈ s, ξ a) := by
  induction n using Finset.Nonempty.cons_induction with
  | singleton a => simpa using f a
  | cons a s _ n ih => simpa only [Finset.sum_cons] using (f a).add ih (h a) (isIdeal_sum h n.choose_spec).1

theorem exists_ideal (x : IsPart 𝓕 X) (h : IsIdeal 𝓕 K) : ∃ Z, IsIdeal 𝓕 Z ∧ (∀ᶠ n in 𝓕.𝒰, X n ≤ Z n) ∧
    localShare 𝓕 K Z ≤ localShare 𝓕 K X + (1 - limShare 𝓕 X) • divisor 𝓕 K := by
  obtain ⟨C, N, A, rfl⟩ := exists_subsystemClassMk X
  have o := x.1.mono fun _ => over_subsystemClassMk.1
  obtain ⟨D, k⟩ := skolem.1 (o.mono fun n o => (𝓕.term n).rich.exists_compl_in
    (le_baseConstants_of_swaps (𝓕.term n).swaps (Class.sup _ ((𝓕.term n).le o.1) o.2.2.2.1)) o.2.2.1)
  have y := isPart_subsystemClassMk (C := D) (by simpa using x.2) (k.mono fun _ k => ⟨k.1, k.2.1⟩)
  refine ⟨fun n => subsystemClassMk (C n ⊔ D n) (N n) (A n), ⟨isPart_subsystemClassMk (by simpa using x.2) ?_, limShare_eq (tendsto_const_nhds.congr' ?_)⟩,
    .of_forall fun _ => subsystemClassMk_le le_sup_left, ?_⟩
  · filter_upwards [o, k] with n o k using ⟨Class.sup _ o.1 k.1, sup_le o.2.1 k.2.1⟩
  · filter_upwards [o, k] with n o k
    have : C n ⊔ D n ⊔ A n = N n ⊔ A n := by have := k.2.2.2.1; have := o.2.1; order
    rw [share_subsys, eq_div_iff o.2.2.2.2.ne', one_mul]; simp only [exc, this]
  grw [localShare_sup_le h x y, localShare_le_smul h y]
  refine add_le_add le_rfl (smul_le_smul_of_nonneg_right (le_of_tendsto_of_tendsto y.tendsto (x.tendsto.const_sub 1) ?_) (divisor_nonneg h.1))
  filter_upwards [o, k] with n o k
  have p := o.2.2.2.2
  grw [share_subsys, share_subsys, excess_le_rk₂, k.2.2.2.2, one_sub_div p.ne']
  simp [exc, ← sup_assoc, sup_of_le_left o.2.1]

open Varieties in
theorem hull_le_hull [DecidableEq ι] (x : IsPart 𝓕 X) (p0 : 0 ≤ p) (l : 0 ≤ Λ) (b0 : 0 ≤ b) (h : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ W, IsPart 𝓕 W →
    (∀ᶠ n in 𝓕.𝒰, W n ≤ X n * full (T.sys n)) → limShare 𝓕 W * 𝓕.hull (fun n => (W n).sub) Λ ≤ limShare 𝓕 W * p + b) :
    limShare 𝓕 X * 𝓕.hull (fun n => (X n).sub) Λ ≤ limShare 𝓕 X * 𝓕.hull (fun n => (X n).sub) p + b := by
  obtain z | pos := x.share_mem.1.eq_or_lt
  · simpa [← z]
  have z := (x.rational pos).over
  rw [← hullOver_univ z p0]
  refine ge_of_tendsto (((tendsto_hullOver .univ z p0).const_mul _).add_const b) (h.mono fun T h => ?_)
  have xt := x.mul (isIdeal_full T.rational).1
  obtain ⟨C, N, A, eq⟩ := exists_subsystemClassMk (X * fun n => full (T.sys n))
  have e (n) : T.sys n * (X n).sub = sys (C n) (A n) := by simpa [mul_comm] using congr(($eq n).sub)
  have o := T.over.mul z
  let Y n := minimiser (𝓕.const n) (p * T.κ n) (C n) (A n)
  have min : ∀ᶠ n in 𝓕.𝒰, IsMinimiser (𝓕.const n) (p * T.κ n) (C n) (A n) (Y n) ∧ 0 < exc (C n) (A n) := o.mono fun n o => by
    rw [Pi.mul_apply, e, Sys.over_sys] at o
    exact ⟨isMinimiser o.1 (mul_nonneg p0 (T.κ_pos n).le) _, o.2.2⟩
  obtain ⟨σ, -, -, share⟩ := exists_isSubsystem (min.mono fun _ h => h.1.mem) (min.mono fun _ h => h.1.le) A
  have lim := tendsto_hullIn o T.κ_pos p0
  simp only [Pi.mul_apply, e, Sys.hull_sys] at lim
  have s := xt.tendsto
  rw [limShare_mul x (isIdeal_full T.rational).1, (isIdeal_full T.rational).2, mul_one] at s
  rw [eq] at xt s
  have hi := h (fun n => subsystemClassMk (Y n) (N n) (A n)) (isPart_subsystemClassMk (by simpa using xt.2) ((min.and xt.1).mono fun n h =>
    ⟨h.1.1.mem, h.1.1.le.trans (over_subsystemClassMk.1 h.2).2.1⟩)) (min.mono fun n h => (subsystemClassMk_le h.1.le).trans (congrFun eq n).ge)
  rw [limShare_eq ((share.mul s).congr' (min.mono fun n h => by simpa using div_mul_div_cancel₀ h.2.ne'))] at hi
  have lo : 𝓕.hull (fun n => (X n).sub) Λ - σ * 𝓕.hull (fun n => sys (Y n) (A n)) Λ ≤ 𝓕.hullIn (T.sys * fun n => (X n).sub) T.κ p - p * σ := by
    refine le_of_forall_gt_imp_ge_of_dense fun c lt => sub_le_iff_le_add'.2 (T.isPad.hull_le_sub z l ?_ (by simpa only [e, Sys.rank_sys]))
    filter_upwards [min, (lim.sub (share.const_mul p)).eventually_le_const lt] with n ⟨m, r⟩ b
    have k := T.κ_pos n
    refine ⟨⟨_, _, _, m.mem, m.le, rfl, (e n).symm⟩, ?_⟩
    simp only [e, Sys.size_sys, Sys.rank_sys]
    grw [← b, m.eq, excess_of_ge₂ m.le]
    apply le_of_eq; field_simp; ring
  simp only [sub_subsystemClassMk, Pad.unit_univ] at hi ⊢
  linear_combination hi + limShare 𝓕 X * lo

theorem exists_hull_le (h : IsIdeal 𝓕 K) (n : (ξ - divisor 𝓕 K).Nef) (big : 0 < (ξ - divisor 𝓕 K).vol) (l : 0 ≤ Λ) {t : ℝ} (t0 : 0 < t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Y, IsPart 𝓕 Y → Flat 𝓕 (fun n => (Y n).whole) ξ 0 → (NS.cls 𝓕 fun n => (Y n).whole) - ξ ≤ δ • NS.H 𝓕 → localShare 𝓕 K Y ≤ 0 →
      limShare 𝓕 Y * 𝓕.hull (fun n => (Y n).sub) Λ ≤ limShare 𝓕 Y * 𝓕.hull (fun n => (Y n).sub) ((1 + t) ^ d * (ξ - divisor 𝓕 K).vol) + t * Λ := by
  classical
  have v := (div_pos_iff_of_pos_right (by positivity)).1 big
  have c : Continuous fun δ : ℝ => Cyc.deg 𝓕 (((δ + δ) • NS.H 𝓕).cyc * (ξ - divisor 𝓕 K).cyc ^ (d - 1)) := (NS.continuous_deg_mul _).comp (by fun_prop)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((c.tendsto' 0 0 (by simp)).eventually_lt_const (mul_pos (mul_pos t0 t0) v))]
    with δ (d0 : 0 < δ) small Y y f near z
  refine hull_le_hull y (by positivity) l (by positivity) ((Varieties.eventually_width_le_of_mem .univ d0).mono fun T thin W w le => ?_)
  have e : ∀ᶠ n in 𝓕.𝒰, (W n).whole = (Y n).whole * T.sys n := le.mono fun n h => by simp [whole_eq_of_le h]
  have full := (isIdeal_full T.rational).1
  refine Flat.hull_le (η := 0) (fun M Q σ m q s k => f.mul_right T.over m q s (k.mp (e.mono fun n e => by simp only [e]; exact id))) le_rfl h w n le_rfl
    (smul_nonneg (add_pos d0 d0).le NS.H_nonneg) ?_ t0 t0 l (by rwa [mul_comm])
  have s := NS.mk_mono (Varieties.Growth.small_box T.box fun i => thin i (Finset.mem_univ i)).le
  rw [map_smul] at s
  rw [NS.cls, Varieties.cls_congr e, ← NS.cls, NS.cls_fun_mul y.2 T.rational]
  class_combination near + z + s + localShare_mono h w (y.mul full) le + localShare_mul_right h y full

theorem fits_of_count (h : IsIdeal 𝓕 K) (n : (ξ - divisor 𝓕 K).Nef) (big : 0 < (ξ - divisor 𝓕 K).vol) (l : 0 ≤ Λ)
    (c : ∀ δ > 0, ∃ Y, IsPart 𝓕 Y ∧ Flat 𝓕 (fun n => (Y n).whole) ξ 0 ∧ ‖(NS.cls 𝓕 fun n => (Y n).whole) - ξ‖ ≤ δ ∧ localShare 𝓕 K Y ≤ 0 ∧
      (ξ - divisor 𝓕 K).vol - δ ≤ limShare 𝓕 Y * 𝓕.hull (fun n => (Y n).sub) Λ) : Fits 𝓕 K ξ := by
  obtain ⟨t, -, t0, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose δ hull small using fun m => ((exists_hull_le h n big l (t0 m)).and (Ioo_mem_nhdsGT (t0 m))).exists
  choose Y y f near null many using fun m => c _ (small m).1
  choose Z z le ls using fun m => exists_ideal (y m) h
  generalize ev : (ξ - divisor 𝓕 K).vol = v at *
  have p0 (m) : 0 < (1 + t m) ^ d * v := by have := t0 m; positivity
  have tp : Tendsto (fun m => (1 + t m) ^ d * v) atTop (𝓝 v) := by simpa using ((lim.const_add 1).pow d).mul_const v
  have ta : Tendsto (fun m => v - t m * (1 + Λ)) atTop (𝓝 v) := by simpa using (lim.mul_const _).const_sub v
  replace many (m) : v - t m * (1 + Λ) ≤ limShare 𝓕 (Y m) * 𝓕.hull (fun n => (Y m n).sub) ((1 + t m) ^ d * v) := by
    linarith [hull m _ (y m) (f m) (NS.norm_le_iff.1 (near m)).2 (null m), many m, (small m).2]
  have share : Tendsto (fun m => limShare 𝓕 (Y m)) atTop (𝓝 1) := (div_self big.ne' ▸ ta.div tp big.ne').squeeze tendsto_const_nhds (fun m => (div_le_iff₀ (p0 m)).2 <|
    (many m).trans <| (y m).share_mem.1.eq_or_lt.elim (fun e => by simp [← e]) fun p =>
      mul_le_mul_of_nonneg_left (Varieties.price_hull_le_parameter₂ ((y m).rational p).over (p0 m).le) p.le) fun m => (y m).share_mem.2
  have e (m) : (NS.cls 𝓕 fun n => (Y m n).whole) = NS.cls 𝓕 fun n => (Z m n).whole := congrArg NS.mk (Varieties.cls_congr ((le m).mono fun _ => whole_eq_of_le))
  have whole : Tendsto (fun m => NS.cls 𝓕 fun n => (Z m n).whole) atTop (𝓝 ξ) :=
    tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun m => e m ▸ (near m).trans (small m).2.le) lim)
  have tl := tendsto_zero (fun m => localShare_nonneg h (z m).1) (fun m => (ls m).trans (add_le_of_nonpos_left (null m)))
    (by simpa using (share.const_sub 1).smul_const (divisor 𝓕 K))
  refine ⟨Z, z, whole, ?_, tl⟩
  suffices Tendsto (fun m => NS.cls 𝓕 fun n => (Z m n).sub) atTop (𝓝 (ξ - divisor 𝓕 K)) by simpa [(z _).divisor_eq] using whole.sub this
  have tv := ((ta.pow d).div (tp.pow (d - 1)) (by positivity)).const_sub v
  rw [← mul_pow_sub_one Fintype.card_ne_zero v, mul_div_cancel_right₀ _ (by positivity), sub_self] at tv
  refine NS.tendsto_of_le n (ev ▸ big) (by simpa only [sub_self, add_zero, norm_zero, max_self] using ((whole.sub_const ξ).add tl).norm.max tv) ?_
  filter_upwards [share.eventually_const_lt one_pos, ta.eventually_const_le big] with m p a
  rw [ev]
  refine ⟨NS.nef_cls _, ?_, sub_le_comm.1 (le_max_of_le_right (sub_le_sub_left ((div_le_iff₀ (pow_pos (p0 m) _)).2 ?_) _))⟩
  · grw [← smul_le_smul_of_nonneg_right (le_max_left ..) NS.H_nonneg, ← NS.le_norm]
    class_combination divisor_le_add h (z m) + (z m).divisor_eq
  have anti := divisor_anti (y m) (z m).1 (le m)
  rw [(z m).divisor_eq, divisor, e, sub_le_sub_iff_left] at anti
  have := p0 m
  beta_reduce
  grw [many, ← ((NS.nef_cls _).smul p.le).vol_mono (NS.nef_cls _) anti, mul_pow, Varieties.hull_pow_le ((y m).rational p) this.le]
  rw [NS.vol_smul, Varieties.volume_eq_vol (.cls _), NS.vol_mk, mul_assoc]

end RankTwoForms.Hybrid.Grid
