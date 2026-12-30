import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankStability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

variable (Y) in
structure TrueCover where
  {H : (convex P).Convex}
  𝕋 : EvenSiteBaseChange Y
  {V : Type}
  [group : AddCommGroup V]
  [module : Module 𝕋.base.Cᵐᵒᵖ V]
  {φ : Y.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ V}
  (Γ Rel : Robustness.Sub (Y.all.deg H) φ)
  (p q e : Deg H)
  ρ : Y.Ring →+* Module.End 𝕋.base.Cᵐᵒᵖ V
  eq (x) : φ x = ρ (Y.all.value x)
  keeps : Inner.Keeps ρ Γ
  keeps' : Inner.Keeps ρ Rel
  finite : Γ.IsFinite
  le : Rel ≤ Γ
  ample : IsAmple (Y.all.rich H) p
  nonneg : 0 ≤ q.1
  e_nef : e ∈ (Y.all.rich H).nef
  e_le : q - e ∈ (Y.all.rich H).nef
  q_le : p - q ∈ (Y.all.rich H).nef

attribute [instance] TrueCover.group TrueCover.module

abbrev TrueCover.cover (C : TrueCover Y) : Inner.Cover X := { C with F := C.𝕋.base.C, Y }

theorem exists_edge (C : Inner.Cover X) (R : Robustness.Sub (C.Y.all.deg C.H) C.φ) (W : Deg C.H) : ∃ (M : _) (f : C.Γ.sp R ⟶ M), (∀ a, Epi (f.app a)) ∧
    (0 ≤ W.1 → ∀ a b, M.act a b (C.Y.all.of W 1) = 0) ∧ ∀ a, isoError (f.app a) ≤ ex (C.Γ.row (a - W)) (R.row a) := by
  let S : Robustness.Sub (C.Y.all.deg C.H) C.φ := ⟨fun a => C.Γ.row (a - W), fun _ _ _ m => C.Γ.stable (by rwa [sub_sub_sub_cancel_right])⟩
  obtain ⟨f, e⟩ := Inner.Cover.exists_incl (R := R) (R' := S ⊔ R) C.finite le_rfl le_sup_right
  refine ⟨_, f, fun a => (epi_iff_rank _).2 ((e a).trans (Inner.Cover.length_subquotient_eq_dim C.finite).symm), fun p a b => ?_, fun a => ?_⟩
  · by_cases eq : a + W = b; swap; exact GrMod.act_of_ne _ (Tests.Filtration.of_mem ..) (by rwa [add_comm])
    subst eq
    rw [← RamanujanBound.rank_eq_zero_iff, C.finite.rank_act (by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..), C.eq, Tests.Filtration.value_of (C.Y.all.one p), map_one]
    exact congrArg ENNReal.toReal (QuaternionForms.Gauge.eq_zero _ ((Submodule.map_id _).trans_le (le_sup_of_le_left (congrArg C.Γ.row (add_sub_cancel_right a W)).ge)))
  have := ENNReal.toReal_le_add (QuaternionForms.Rk.triangle (C.Γ.row a) (C.Γ.row (a - W) ⊔ R.row a) (R.row a) |>.trans_eq (congrArg _ (QuaternionForms.Rk.sup_self ..))) (C.finite.ne_top _) (C.finite.ne_top _)
  rw [isoError_eq, e, Inner.Cover.length_subquotient_eq_dim C.finite, Inner.Cover.length_subquotient_eq_dim C.finite, two_mul, add_sub_add_right_eq_sub]
  exact sub_le_iff_le_add'.2 this

variable {ι : Type} {𝒰 : Ultrafilter ι}

theorem kills_epi {H : (convex P).Convex} {R : Type} [Ring R] [BigLength R] {M M' : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces R)} (f : M ⟶ M') {a b x} (_ : Epi (f.app a)) (z : M.act a b x = 0) :
    M'.act a b x = 0 := Limits.zero_of_epi_comp (f.app a) (by rw [← f.comm, z, Limits.zero_comp])

theorem IsRooted.map {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange Y} {v W} {M M' : Ground H 𝕋} (root : IsRooted 𝒰 v W M) (f : ∀ i, M i ⟶ M' i) (epi : ∀ i a, Epi ((f i).app a)) :
    IsRooted 𝒰 v W M' := root.imp fun _ k => k.mono fun i ⟨a, b, c, e, root, kill⟩ => ⟨a, b, c, e, root.map ((rowModuleFunctor _ _).map (f i)) fun a =>
  (QuaternionForms.Rk.real_eq_zero_iff (QuaternionForms.Rk.ne_top _ _)).1 ((Products.Rough.ex_of_le le_top).trans (by rw [Products.Rough.length_range_rowModule_map, Products.Rough.length_top_rowModule, rank_of_epi, sub_self])),
    fun _ _ => kills_epi (f i) (epi ..) (kill ..)⟩

set_option maxHeartbeats 800000 in
theorem exists_areRanks (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} (C : ι → TrueCover Y)
    {v W : ∀ i, Deg (C i).H} (big : ∀ i, X.IsBig (C i).H), IsRooted (𝕋 := (C · |>.𝕋)) 𝒰 v W (fun i => (C i).Γ.sp (C i).Rel) → Under 𝒰 v (C · |>.p) →
    ∃ σ, Fine.AreRanks 𝒰 (C · |>.cover) (fun i => {(W i).1}) N σ ∧ letI _ i := Fact.mk (big i); AreFinal (𝕋 := (C · |>.𝕋)) 𝒰 N W σ := by
  obtain ⟨n, agree, n0⟩ := ((eventually_agree d).and (eventually_gt_atTop 0)).exists
  have w0 := Ranks.weight_pos d
  filter_upwards [eventually_ge_atTop (n + (d + 1)), tendsto_natCast_atTop_atTop.eventually_ge_atTop (n * n + n * (1 + Ranks.weight d))] with N l₀ l₁ P ι _ X Y 𝒰 C v W big root top
  have _ i := Fact.mk (big i)
  have le : (n : ℝ) ≤ N := mod_cast le_of_add_le_left l₀
  have inv := inv_anti₀ (Nat.cast_pos.2 n0) le
  obtain ⟨σ, agree⟩ := agree 𝒰 (C · |>.𝕋) W
  have rooted {R : ∀ i, Robustness.Sub _ (C i).φ} (l : ∀ i, (C i).Rel ≤ R i) : IsRooted (𝕋 := (C · |>.𝕋)) 𝒰 v W fun i => (C i).Γ.sp (R i) := by
    choose f e using fun i => Inner.Cover.exists_incl (C := (C i).cover) (C i).finite le_rfl (l i)
    exact root.map f fun i a => (epi_iff_rank _).2 ((e i a).trans (Inner.Cover.length_subquotient_eq_dim (C := (C i).cover) (C i).finite).symm)
  have under {h} (f : Fine.IsFixed 𝒰 (C · |>.cover) h) : Under 𝒰 v h := f.2.elim fun k dom =>
    (top.smul (root.choose_spec.mono fun _ k => k.1.nef) (le_max_right k 0)).imp fun _ l => (l.and dom).mono fun i l =>
      convex_add l.1 (show IsConvex (max k 0 • (C i).p - h i).1 from (l.2.of_le (C i).ample.nef (le_max_left k 0)).2) (sub_add_sub_cancel ..).symm
  have normed {t} {h : ∀ i, Deg (C i).H} (am : ∀ i, IsAmple (Y.all.rich (C i).H) (h i)) (s : Fine.Suits 𝒰 (C · |>.cover) (fun i => {(W i).1}) N t h) : Normed X 𝒰 n W t h 1 :=
    ⟨am, s.2.mono fun i s => small_of_le (Y := Y) s (am i).nef inv, s.1 (by simp)⟩
  have sub : Icc (0 : ℝ) n ⊆ Icc 0 N := Icc_subset_Icc_right le
  have even {h h' α : ∀ i, Deg (C i).H} {η m} {R : ∀ i, Robustness.Sub _ (C i).φ} (l : ∀ i, (C i).Rel ≤ R i) (f : Fine.IsFixed 𝒰 (C · |>.cover) h) (f' : Fine.IsFixed 𝒰 (C · |>.cover) h') (more : ∀ i, h' i - h i ∈ (C i).cover.A.nef)
      (pos : 0 < η) (k : ∀ᶠ i in 𝒰, (∃ x ≤ (1 : ℝ), Dom (C i).cover.A (x • h i) (α i)) ∧ Fine.IsEven (C i).cover N (h i) (h' i) (α i) η m ((C i).Γ.sp (R i))) :
      IsEven (𝕋 := (C · |>.𝕋)) 𝒰 v W n h h' α η m fun i => (C i).Γ.sp (R i) :=
    ⟨rooted l, pos, f.1, more, under f', k.mono fun i ⟨⟨_, l, dom⟩, _⟩ => one_smul ℝ (h i) ▸ dom.of_le (f.1 i).nef l, k.mono fun _ k y a z b => k.2 y (sub a) z (sub b)⟩
  have nonneg {h α : ∀ i, Deg (C i).H} {η m} {M : ∀ i, (C i).cover.Mod} (k : ∀ᶠ i in 𝒰, Fine.IsEven (C i).cover N (h i) (h i) (α i) η m (M i)) (f : Fine.IsFixed 𝒰 (C · |>.cover) h) :
      ∀ᶠ i in 𝒰, 0 ≤ m ∧ ∀ j ∈ Icc 1 N, Ranks.koszulHomologyLength₃ (f.1 i).axes (M i) (j • h i) ≤ η ∧ len ((M i).obj (j • h i)) ≤ m := k.mono fun i k => by
    refine (and_iff_right_of_imp fun k => (len_nonneg _).trans (k 1 ⟨le_rfl, by omega⟩).2).2 fun j m => ?_
    have := k j ⟨j.cast_nonneg, Nat.cast_le.2 m.2⟩ 0 (by simp) (by simpa using m.1) 0 (by simp) 1 (by simp) 0 (by simp)
    rw [show (1 : ℝ) • h i + (0 : ℝ) • h i = h i by module, show (j : ℝ) • h i + (0 : ℝ) • h i + (0 : ℝ) • α i = j • h i by module] at this
    exact this _
  refine ⟨σ, ⟨fun h t f s => ?_, fun h h' α t R η m l f f' more s pos k => ?_, fun h α t R η m ξ l f s pos mem k => ?_, fun h t t' R η m ε l f s s' diff pos mem k => ?_,
    fun h E t R η m Δ l f s deep pos mem k => ?_⟩, let ⟨a, x, b, y, f⟩ := agree.final
    ⟨a, by omega, b, by omega, fun g t norm => f g t ⟨norm.1, norm.le (inv_pos.2 (Nat.cast_pos.2 n0)) (by rwa [inv_inv]), norm.3⟩⟩⟩
  · simpa only [one_mul] using! isRank_mul (c := 1) (agree.rank f.1 (fun _ => Inner.kind ∅) (normed f.1 s)) zero_le_one (le_of_add_le_left l₀) ((one_mul _).trans_le le)
  · exact (agree.rays (even l f f' more pos (k.mono fun _ => .imp_left (⟨_, by norm_num, ·⟩))) fun g c =>
      normed (fun i => add_sub_cancel (h i) (g i) ▸ (f.1 i).add (c i)) (s.more c)).trans (mul_le_mul_of_nonneg_right le pos.le)
  · have := (nonneg (k.mono fun _ => And.right) f).exists.choose_spec.1; have := mem.1
    have one : ξ ≤ 1 := mem.2.trans (by norm_num)
    exact (agree.twist (even l f f (by simp) pos (k.mono fun _ => .imp_left (⟨_, one, ·⟩))) (normed f.1 s) ⟨mem.1, one⟩ (k.mono fun _ => And.left)).trans
      (mul_le_mul_of_nonneg_right le (by positivity))
  · have := (nonneg k f).exists.choose_spec.1; have := mem.1
    exact (agree.rankAgreementCondition (even (α := 0) l f f (by simp) pos (k.mono fun i k => ⟨⟨1, le_rfl, .zero ((f.1 i).smul one_pos).nef⟩, k⟩)) (normed f.1 s) (normed f.1 s') (diff (by simp)) mem).trans
      (mul_le_mul_of_nonneg_right le (by positivity))
  have rows := nonneg (k.mono fun _ k => k.2.2.2.1) f
  choose M u epi kills near using fun i => exists_edge (C i).cover (R i) (E i)
  replace near : ∀ᶠ i in 𝒰, ∀ j ∈ Icc 1 N, isoError ((u i).app (j • h i)) ≤ η := k.mono fun i k j m => (near ..).trans <| ENNReal.toReal_le_of_le_ofReal pos.le <|
    Nat.cast_smul_eq_nsmul ℝ j (h i) ▸ (k.2.2.2.2 j ⟨Nat.one_le_cast.2 m.1, Nat.cast_le.2 m.2⟩).2
  have less i a : len ((M i).obj a) ≤ len (((C i).Γ.sp (R i)).obj a) := (rank_of_epi ((u i).app a)).ge.trans (rank_le_src _)
  have mem' {j} (m : j ∈ Finset.Icc 1 n) : j ∈ Icc 1 N := (Finset.mem_Icc.1 m).imp_right (by omega)
  have h₁ := (agree.rank f.1 (fun _ => Inner.kind ∅) (normed f.1 s)).near u ⟨m, rows.mono fun _ k j m => ⟨(k.2 j (mem' m)).2, fun _ => False.elim⟩⟩
    ⟨m, rows.mono fun _ k j m => ⟨(less ..).trans (k.2 j (mem' m)).2, fun _ => False.elim⟩⟩ (near.mono fun _ k => Finset.sum_le_card_nsmul _ _ _ fun j m => k j (mem' m))
  have root := (rooted l).map u epi
  have h₂ := agree.edge (η := (1 + Ranks.weight d) * η) (m := m) root (under f) (normed f.1 s) deep mem (by positivity) <| by
    filter_upwards [k, rows, near, (normed f.1 s).small, root.choose_spec] with i k rows near small root
    refine ⟨.inr rfl, forall_mem_insert.2 ⟨⟨k.1, _, rfl, k.2.2.1.of_le (f.1 i).nef inv⟩, small⟩, ?_, f.1 i, by simpa using! (f.1 i).nef, fun j ⟨_, _⟩ => ?_⟩
    · rintro y (e | e) <;> rw [Subtype.ext e]
      exacts [kills i k.1, root.2.2.2.2.2]
    rw [add_zero]
    obtain ⟨x, y⟩ := rows.2 j ⟨by omega, by omega⟩
    exact ⟨(Ranks.defect_le_add_of_isoError_le (η := η) (u i) fun a _ => by rw [IsAmple.axes_h, ← add_smul]; exact near _ ⟨by omega, by omega⟩).2.trans
      ((add_le_add_left x _).trans_eq (one_add_mul ..).symm), (less ..).trans y⟩
  have := rows.exists.choose_spec.1
  refine (le_add_of_sub_left_le ((abs_sub_abs_le_abs_sub ..).trans h₁)).trans ((add_le_add_left h₂ _).trans ?_)
  rw [Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right l₁ pos.le, mul_le_mul_of_nonneg_right le (mul_nonneg mem.1 this)]

theorem eventually_areRanks (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {𝒰 : Ultrafilter ι} (C : ι → TrueCover Y)
    {v W : ∀ i, Deg (C i).H}, (∀ i, X.IsBig (C i).H) → IsRooted (𝕋 := (C · |>.𝕋)) 𝒰 v W (fun i => (C i).Γ.sp (C i).Rel) → Under 𝒰 v (C · |>.p) →
    ∃ σ, Fine.AreRanks 𝒰 (C · |>.cover) (fun i => {(W i).1}) N σ :=
  (exists_areRanks d).mono fun _ k _ _ _ _ _ _ C _ _ x y z => (k C x y z).imp fun _ => And.left

end FormsAsCovers.Summit.Robustness.Values
