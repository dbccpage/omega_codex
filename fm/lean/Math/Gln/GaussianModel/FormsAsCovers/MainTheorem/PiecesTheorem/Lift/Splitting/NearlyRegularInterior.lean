import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Splitting.FittingLemma

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Split

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Finset Submodule Filter Products Products.Rough
open Grand.Limit (Divisors IsConvex)
open Transport (Same IsAmple)

section
variable {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [Finite' K V] [Finite' K W] {D : V →ₗ[Kᵐᵒᵖ] V} {E : W →ₗ[Kᵐᵒᵖ] W}
  (f : V →ₗ[Kᵐᵒᵖ] W) (comm : ∀ v, f (D v) = E (f v))
include comm

theorem homol_range : homol E f.range = dm (⊤ : Submodule Kᵐᵒᵖ V) + dm f.ker - 2 * dm (D.range ⊔ f.ker) := by
  rw [homol, dim_range_eq_sub_dim_ker, ← LinearMap.range_comp, ← show f ∘ₗ D = E ∘ₗ f from LinearMap.ext comm, LinearMap.range_comp, dim_map_eq_sub_dim_inf_ker, ← ex_eq, ex_eq' D.range]; ring

theorem homol_image {Z} (l : Z ≤ f.range) : homol E Z ≤ homol D ⊤ + (dm (⊤ : Submodule Kᵐᵒᵖ V) - dm Z) := by
  have a := (abs_le.1 (homol_near (D := E) l)).1
  rw [ex_of_le l, homol_range f comm, dim_range_eq_sub_dim_ker f] at a
  rw [homol.eq_def D, Submodule.map_top]; linarith [dim_submodule_mono (le_sup_left : D.range ≤ _ ⊔ f.ker)]

end

variable {P K : Type} [Divisors P] [OpField K] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U A B Z : GradedSubmodules M} {a b e p h x z w : Deg H} {δ η : ℝ} {s : Fin k → Subring.center (Y.all.Alg H)}

def IsFlat (Z : GradedSubmodules M) (h a : Deg H) (δ : ℝ) : Prop := ∀ (𝔸 : Axes (Y.all.deg H) d) [Same (Y.all.axes H) 𝔸], 𝔸.h = h → submoduleKoszulLength 𝔸.cen h Z a ≤ δ

theorem IsFlat.mono (f : IsFlat Z h a δ) (l : δ ≤ η) : IsFlat Z h a η := fun 𝔸 _ e => (f 𝔸 e).trans l

abbrev whole (U : GradedSubmodules M) : GradedSubmodules (GradedSubmodules.quot U) := ⊤

theorem sum_le_pow {f : Finset (Fin k) → ℝ} (l : ∀ T, f T ≤ δ) : ∑ T, f T ≤ 2 ^ k * δ := (sum_le_sum fun T _ => l T).trans (by simp)

theorem card_le' (T : Finset (Fin k)) : #T ≤ k := card_finset_fin_le T

variable [HasLengths M]

instance : HasLengths (GradedSubmodules.quot U) := fun a => inferInstanceAs (Finite' K (_ ⧸ U.1 a))

theorem dim_chains (Z : GradedSubmodules M) : dm (chains (k := k) e Z 0 a) = ∑ T : Finset (Fin k), dm (Z.1 (a + #T • e)) := by rw [chains_zero, dm, ← pi_univ_bot, ex_pi]

theorem chains_top : chains (k := k) e (⊤ : GradedSubmodules M) 0 a = ⊤ := chains_zero.trans (pi_top _)

theorem koszulLength_whole (U : GradedSubmodules M) : submoduleKoszulLength s e (whole U) a = dm (chains (k := k) e (⊤ : GradedSubmodules M) 0 a) + dm (chains (k := k) e U 0 a) - 2 * dm ((Whole.diff M s e a).range ⊔ chains e U 0 a) := by
  have := homol_range (onChains (k := k) (GradedSubmodules.proj U) e a) (onChains_diff (z := s) _)
  rw [LinearMap.range_eq_top.2 (Function.Surjective.piMap fun _ => mkQ_surjective _), show (onChains (k := k) (GradedSubmodules.proj U) e a).ker = chains e U 0 a from
    (Submodule.ext fun v => funext_iff.trans (.trans (forall_congr' fun _ => (Quotient.mk_eq_zero _).trans true_imp_iff.symm) Submodule.mem_pi.symm)).trans chains_zero.symm] at this
  rwa [submoduleKoszulLength, chains_top, chains_top]

theorem koszulLength_add_le_of_compl (l : U ≤ A) (m : U ≤ B) (small : ∀ n ≤ k, row (A ⊔ B) (a + n • e) ≤ δ ∧ ex ((A ⊓ B).1 (a + n • e)) (U.1 _) ≤ δ) :
    submoduleKoszulLength s e (whole A) a + submoduleKoszulLength s e (whole B) a ≤ submoduleKoszulLength s e (whole U) a + 2 ^ (k + 1) * δ := by
  let c (Z : GradedSubmodules M) := chains (k := k) e Z 0 a
  have tot : dm (c ⊤) - dm (c (A ⊔ B)) + (dm (c (A ⊓ B)) - dm (c U)) ≤ 2 ^ k * (δ + δ) := by
    simp only [c, dim_chains, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_pow fun T => add_le_add ((ex_of_le le_top).ge.trans (small _ (card_le' T)).1) ((ex_of_le (le_inf l m _)).ge.trans (small _ (card_le' T)).2)
  have mod : dm (c A) + dm (c B) = dm (c (A ⊔ B)) + dm (c (A ⊓ B)) := by
    simp only [c, dim_chains, ← sum_add_distrib]
    exact sum_congr rfl fun T _ => show _ = dm (A.1 _ ⊔ B.1 _) + dm (A.1 _ ⊓ B.1 _) by linarith [ex_eq (A.1 (a + #T • e)) (B.1 _), ex_eq' (A.1 (a + #T • e)) (B.1 _)]
  have sup : c (A ⊔ B) ≤ c A ⊔ c B := fun v n => by
    simp only [c, chains_zero] at n ⊢
    choose x p y q r using fun T => mem_sup.1 (n T trivial)
    exact mem_sup.2 ⟨x, fun T _ => p T, y, fun T _ => q T, funext r⟩
  simp only [koszulLength_whole, pow_succ]
  generalize (Whole.diff M s e a).range = R
  linarith [ex_eq (R ⊔ c A) (R ⊔ c B), ex_eq' (R ⊔ c A) (R ⊔ c B), dim_submodule_mono (sup.trans (sup_le_sup (le_sup_right (a := R)) (le_sup_right (a := R)))),
    dim_submodule_mono (le_inf (sup_le_sup_left (chains_mono l) R) (sup_le_sup_left (chains_mono m) R) : R ⊔ c U ≤ (R ⊔ c A) ⊓ (R ⊔ c B))]

def miss (Z : GradedSubmodules M) (a b : Deg H) : ℝ := dm (⊤ : Submodule Kᵐᵒᵖ (M.obj a)) + dm (Z.1 b) - 2 * dm (Z.1 b ⊓ (equation M a b).range)

theorem dim_top_quot_eq_row (U : GradedSubmodules M) (a) : dm (⊤ : Submodule Kᵐᵒᵖ ((GradedSubmodules.quot U).obj a)) = row U a := by
  rw [← range_mkQ (U.1 a), ← Submodule.map_top, dm, ex_map, Submodule.comap_bot, ker_mkQ]

theorem dim_range_equation_eq_bar (U : GradedSubmodules M) (a b) : dm (equation (GradedSubmodules.quot U) a b).range = bar U a b := by
  rw [show (equation (GradedSubmodules.quot U) a b).range = (equation M a b).range.map (U.1 b).mkQ from (range_liftQ ..).trans (LinearMap.range_comp ..), dm, ex_map, Submodule.comap_bot, ker_mkQ, bar]

theorem miss_whole (U : GradedSubmodules M) (a b) : miss (whole U) a b = loss U a b := by
  rw [miss, show (whole U).1 b = ⊤ from rfl, top_inf_eq, dim_top_quot_eq_row, dim_top_quot_eq_row, dim_range_equation_eq_bar, loss]

theorem defect_raise_degree_le (deg : ∀ i, (s i).1 ∈ Y.all.deg H p) (l : p ≤ e) (m : a ≤ b) (small : ∀ n ≤ k, miss Z (a + n • p) (b + n • e) ≤ δ) :
    submoduleKoszulLength (Y.all.cen (e - p) 1 * s ·) e Z b ≤ submoduleKoszulLength s p (⊤ : GradedSubmodules M) a + 2 ^ k * δ := by
  have le (n : ℕ) : a + n • p ≤ b + n • e := by gcongr
  let f := LinearMap.piMap fun T : Finset (Fin k) => equation M (a + #T • p) (b + #T • e)
  let V := Submodule.pi .univ fun T : Finset (Fin k) => Z.1 (b + #T • e) ⊓ (equation M (a + #T • p) _).range
  have x := homol_image (D := Whole.diff M s p a) (E := Whole.diff M (Y.all.cen (e - p) 1 * s ·) e b) (Z := V) f (fun v => funext fun T => by
    change equation M _ _ (Whole.diff M s p a v T) = _
    rw [Whole.diff_apply, Whole.diff_apply, map_sum]
    refine sum_congr rfl fun i n => (map_zsmul ..).trans (congrArg _ ?_)
    have c := (card_erase_add_one n).symm
    refine (act_act (deg i) (by rw [c]; module) ..).trans (.trans ?_ (act_act (Tests.Filtration.of_mem _ _) (add_sub_cancel ..) ..).symm)
    rw [Y.all.of_mul (Y.all.one (sub_nonneg.2 l)) (Y.all.one (sub_nonneg.2 (le #(T.erase i)))) (g := e - p) (g' := b + #(T.erase i) • e - (a + #(T.erase i) • p))
      (g'' := b + #T • e - (a + #T • p)) (by rw [c]; module) |> (congrArg _ (mul_one 1).symm).trans, mul_assoc, Subring.mem_center_iff.1 (s i).2, ← mul_assoc]; rfl)
    fun v n => by choose u q using fun T => (n T trivial).2; exact ⟨u, funext q⟩
  have y := (abs_le.1 (homol_near (D := Whole.diff M (Y.all.cen (e - p) 1 * s ·) e b) (show V ≤ .pi .univ fun _ => Z.1 _ from Submodule.pi_mono fun _ _ => inf_le_left))).2
  have t := sum_le_pow fun T => small _ (card_le' T)
  rw [ex_of_le (Submodule.pi_mono fun _ _ => inf_le_left)] at y
  nth_rw 2 [← pi_top .univ] at x
  simp only [V, dm, ← pi_univ_bot, ex_pi] at x y
  simp only [miss, sum_sub_distrib, sum_add_distrib, ← mul_sum] at t
  rw [submoduleKoszulLength, submoduleKoszulLength, chains_top, chains_zero]; linarith

theorem eventually_isFlat (d m : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {P K : Type} [Divisors P] [OpField K] {X : Summit.Model P d} {Y : X.Over} {H}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {Z : GradedSubmodules M} {h a : Deg H} {ι : Type} [Fintype ι] {k : ι → ℕ} {e : ι → Deg H}
    (z : ∀ i, Fin (k i) → Subring.center (Y.all.Alg H)) {δ : ℝ}, Fintype.card ι ≤ m → (∀ i, k i ≤ m) → (∀ i j, (z i j).1 ∈ Y.all.deg H (e i)) → IsConvex h.1 →
    IsConvex (m • ∑ i, e i - h).1 → 0 ≤ δ → (∀ j : ℤ, |j| ≤ C → ∀ n : ι → ℤ, (∀ l, |n l| ≤ C) → ∀ i, submoduleKoszulLength (z i) (e i) Z (a + j • h + ∑ l, n l • e l) ≤ δ) →
      IsFlat Z h a (C * δ) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = koszulPassCostBound (d + 1) m ((d + 1) * m * m) := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (2 ^ N), eventually_ge_atTop N] with C big long P K _ _ X Y H M _ Z h a ι _ k e z δ card le deg nef dom pos near 𝔸 _ eq
  subst eq
  have : HasLengths (GradedSubmodules.mod Z) := fun a => inferInstanceAs (Finite' K (Z.1 a))
  let β : Budget (Deg H) := ⟨fun t => {b | ∃ (j : ℤ) (n : ι → ℤ), j.natAbs + t ≤ C ∧ (∀ l, (n l).natAbs + t ≤ C) ∧ a + j • 𝔸.h + ∑ l, n l • e l = b}, δ,
    fun _ _ _ _ ⟨j, n, _, q, e⟩ => ⟨j, n, by omega, fun l => by have := q l; omega, e⟩, pos⟩
  have one (i t) (s : ℤ) (l : s.natAbs = 1) : ∀ b ∈ β.Γ (t + 1), b + s • e i ∈ β.Γ t := by
    rintro _ ⟨j, n, _, q, rfl⟩
    exact ⟨j, fun l => n l + if l = i then s else 0, by omega, fun l => by have := q l; dsimp only; omega, by simp [add_smul, sum_add_distrib, add_assoc]⟩
  rw [← submoduleKoszulLength_top_mod (z := 𝔸.cen) 𝔸.mem]
  refine (((pass (β := β) (x := 𝔸.cen) (m := m) (n := 0) 𝔸.mem ?_ (List.replicate ((d + 1) * m) (univ.toList.map fun i => ⟨z i, e i, deg i⟩)).flatten ?_
    fun y => Transport.mem_span (A := Y.all.rich H) nef ?_).mono (m := N) ?_) a ⟨0, 0, by simpa, by simp [long], by simp⟩).trans (mul_le_mul_of_nonneg_right (mod_cast big) pos)
  · rintro t _ ⟨j, n, _, q, rfl⟩
    exact ⟨⟨j + 1, n, by omega, fun l => by have := q l; omega, by module⟩, j - 1, n, by omega, fun l => by have := q l; omega, by module⟩
  · simp only [List.mem_flatten, List.mem_replicate]
    rintro _ ⟨_, ⟨-, rfl⟩, mem⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem
    refine ⟨le i, fun t b m => ⟨by simpa using one i t 1 rfl b m, by simpa [sub_eq_add_neg] using one i t (-1) rfl b m⟩, ?_⟩
    rintro _ ⟨j, n, _, q, rfl⟩
    simpa [submoduleKoszulLength_top_mod (deg i)] using near j (abs_le.2 (by omega)) n (fun l => abs_le.2 (by have := q l; omega)) i
  · suffices ∀ g, g = (d + 1) • (m • ∑ i, e i - 𝔸.h) → g ∈ (Y.all.rich H).nef from this _ (by simp [Function.comp_def, smul_sub, mul_smul])
    rintro _ rfl; exact convex_nsmul dom (d + 1)
  · simp only [hN, koszulPassCostBound, zero_add, List.length_flatten, List.map_replicate, List.sum_replicate, List.length_map, length_toList, card_univ, smul_eq_mul]; gcongr

theorem eventually_raise (d m : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {P K : Type} [Divisors P] [OpField K] {X : Summit.Model P d} {Y : X.Over} {H}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {Z : GradedSubmodules M} {p e h b : Deg H} {δ : ℝ}, IsAmple (Y.all.rich H) p → p ≤ e → IsConvex e.1 → IsConvex h.1 →
    IsConvex (m • e - h).1 → 0 ≤ δ → (∀ i j : ℤ, |i| ≤ C → |j| ≤ C → ∃ a ≤ b + i • h + j • e, IsFlat (⊤ : GradedSubmodules M) p a δ ∧
      ∀ n ≤ d + 1, miss Z (a + n • p) (b + i • h + j • e + n • e) ≤ δ) → IsFlat Z h b (C * δ) := by
  obtain ⟨N, key⟩ := (eventually_isFlat d (m + (d + 1))).exists
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (N * (1 + 2 ^ (d + 1)))] with C long big P K _ _ X Y H M _ Z p e h b δ am le ce ch dom pos near
  refine (key (ι := Unit) (k := fun _ => d + 1) (e := fun _ => e) (δ := δ + 2 ^ (d + 1) * δ) (fun _ => (Y.all.cen (e - p) 1 * am.axes.cen ·)) (by simp; omega) (by simp)
    (fun _ i => by simpa using! SetLike.mul_mem_graded (A := Y.all.deg H) (Tests.Filtration.of_mem (e - p) 1) (show _ ∈ Y.all.deg H p from am.axes.mem i)) ch
    (convex_add dom (convex_nsmul ce (d + 1)) (by rw [Fintype.sum_unique]; module)) (by positivity) fun i x j y _ => ?_).mono ?_
  · obtain ⟨a, l, f, s⟩ := near i (j ()) (by omega) (by have := y (); omega)
    rw [Fintype.sum_unique]
    exact (defect_raise_degree_le (s := am.axes.cen) am.axes.mem le l s).trans (add_le_add (f am.axes rfl) le_rfl)
  grw [← show ((N * (1 + 2 ^ (d + 1)) : ℕ) : ℝ) ≤ C from mod_cast big]; push_cast; linarith

theorem ex_span_le (deg : ∀ i, (s i).1 ∈ Y.all.deg H e) (U : GradedSubmodules M) (a) :
    ex ⊤ (U.1 (a + k • e) ⊔ ⨆ i, (M.act (a + (k - 1) • e) _ (s i)).hom.range) ≤ submoduleKoszulLength s e (whole U) a := by
  have := top_le deg (whole U) a ((⨆ i, (M.act (a + (k - 1) • e) _ (s i)).hom.range).map (U.1 _).mkQ)
  rw [sum_eq_zero fun i _ => ?_, add_zero] at this
  · rwa [← comap_map_mkQ, ← ex_map, Submodule.map_top, range_mkQ]
  refine (congrArg ENNReal.toReal (Rk.eq_zero ((mkQ_surjective _).forall.2 fun v _ => ?_))).trans ENNReal.toReal_zero
  exact ⟨_, mem_iSup_of_mem i ⟨v, rfl⟩, rfl⟩

def IsKnown (U : GradedSubmodules M) (z w a : Deg H) (δ : ℝ) : Prop := Onto U (4 • w) a δ ∧ ∃ x, Splits U z w x δ ∧ a ∈ around z w x

structure HasSmallDefect (U : GradedSubmodules M) (z w a : Deg H) (δ : ℝ) : Prop where
  onto : Onto U (4 • w) a δ
  into : Into U (4 • w) a δ
  near : ∃ x, Splits U z w x δ ∧ a ∈ Set.Icc (x - z - w) (x + z)

local notation "𝐉" => inner U (3 • z + 2 • w)
local notation "𝐍" => outer U (3 • z + 2 • w)

theorem HasSmallDefect.known (c : HasSmallDefect U z w a δ) : IsKnown U z w a δ := ⟨c.1, c.3.imp fun _ k => ⟨k.1, k.2.1, le_add_of_le_of_nonneg k.2.2 k.1.2⟩⟩

theorem HasSmallDefect.compl (c : HasSmallDefect U z w a δ) : row (𝐉 ⊔ 𝐍) a ≤ δ + δ ∧ ex ((𝐉 ⊓ 𝐍).1 a) (U.1 a) ≤ δ + δ := let ⟨o, _, s, m⟩ := c.known; s.compl m o c.2

theorem HasSmallDefect.nonneg (c : HasSmallDefect U z w a δ) : 0 ≤ δ := by linarith [c.compl.1, ex_nonneg ⊤ ((𝐉 ⊔ 𝐍).1 a)]

theorem Splits.loss_le (h : Splits U z w x δ) (m : a ∈ around z w x) (n : b ∈ around z w x) (l : a ≤ b) (p : Onto U (4 • w) a δ) (q : Onto U (4 • w) b δ) :
    loss 𝐉 a b ≤ 4 * δ := by
  rw [loss]; linarith [h.through m p, h.through n q, bar_mono 𝐉 m.1 l n.2]

theorem IsFlat.parts (f : IsFlat (whole U) p a δ) (c : ∀ n ≤ d + 1, HasSmallDefect U z w (a + n • p) δ) :
    IsFlat (whole 𝐉) p a ((1 + 2 ^ (d + 3)) * δ) ∧ IsFlat (whole 𝐍) p a ((1 + 2 ^ (d + 3)) * δ) := by
  constructor <;> intro 𝔸 _ e <;> subst e <;> rw [pow_succ] <;> linarith [f 𝔸 rfl, koszulLength_add_le_of_compl (s := 𝔸.cen) (le_inner U) (le_outer U) fun n l => (c n l).compl,
    submoduleKoszulLength_nonneg (z := 𝔸.cen) 𝔸.mem (whole 𝐉) a, submoduleKoszulLength_nonneg (z := 𝔸.cen) 𝔸.mem (whole 𝐍) a]

theorem IsFlat.nonneg (f : IsFlat Z p a δ) (am : IsAmple (Y.all.rich H) p) : 0 ≤ δ := (submoduleKoszulLength_nonneg (z := am.axes.cen) am.axes.mem ..).trans (f am.axes rfl)

theorem eventually_round (d : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {P K : Type} [Divisors P] [OpField K] {X : Summit.Model P d} {Y : X.Over} {H}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {p h a b z w : Deg H} {δ : ℝ}, IsAmple (Y.all.rich H) p → p ≤ h → IsConvex h.1 →
    (∀ n : ℤ, |n| ≤ C → a + n • p ≤ b + n • h ∧ IsFlat (whole U) p (a + n • p) δ ∧ HasSmallDefect U z w (a + n • p) δ ∧
      loss (inner U (3 • z + 2 • w)) (a + n • p) (b + n • h) ≤ 4 * δ) → IsFlat (whole (inner U (3 • z + 2 • w))) h b (C * δ) := by
  obtain ⟨N, key⟩ := (eventually_raise d 1).exists
  filter_upwards [eventually_ge_atTop (2 * N + d + 1), eventually_ge_atTop (N * (4 + 2 ^ (d + 3)))] with C long big P K _ _ X Y H M _ U p h a b z w δ am le ch near
  have pos := (near 0 (by simp)).2.1.nonneg am
  have two : 0 ≤ 2 ^ (d + 3) * δ := by positivity
  refine (key (δ := (4 + 2 ^ (d + 3)) * δ) am le ch ch (convex_of (convex_nsmul ch 0)) (by positivity) fun i j x y => ?_).mono ?_
  · have l (n) (k : n ≤ d + 1) := near (i + j + n) (by rw [abs_le] at *; omega)
    obtain ⟨u, f, -⟩ := near (i + j) (by rw [abs_le] at *; omega)
    simp only [add_smul, ← add_assoc, natCast_zsmul] at l u f
    exact ⟨_, u, (f.parts fun n k => (l n k).2.2.1).1.mono (by linarith), fun n k => by rw [miss_whole]; linarith [(l n k).2.2.2]⟩
  grw [← show ((N * (4 + 2 ^ (d + 3)) : ℕ) : ℝ) ≤ C from mod_cast big]; push_cast; linarith

theorem HasSmallDefect.into_outer (c : HasSmallDefect U z w a δ) : Into 𝐍 w a (3 * δ) := by
  obtain ⟨-, i, x, ⟨p, q, l, -⟩, m, n⟩ := c
  have b (a) : row 𝐍 a = row U a - bar U (a - (3 • z + 2 • w)) a := by rw [row, row, bar, outer_apply, ex_of_le le_top, ex_of_le le_top, ex_eq' _ (U.1 a)]; ring
  have c : row 𝐍 (a + w) - bar 𝐍 a (a + w) ≤ row U (a + w) - bar U a (a + w) := by
    rw [row, row, bar, bar, ex_of_le le_top, ex_of_le le_top, ex_eq' _ (U.1 _), ex_eq' _ ((𝐍).1 _)]
    linarith [dim_submodule_mono (sup_le_sup_left (le_outer U (e := 3 • z + 2 • w) (a + w)) (equation M a (a + w)).range)]
  have := bar_mono U (a := a) (c := a + w) (e := a + 4 • w) le_rfl (by places [q]) (by places [q])
  have := bar_mono U (a := a + w - (3 • z + 2 • w)) (c := a) (e := a + w) le_rfl (by places [p, q]) (by places [q])
  have := i.le (a := a + w - (3 • z + 2 • w)) (c := a + 2 • w) (by places [p, q]) (by places [q]) (by places [q])
  have := bar_mono U (a := a + w - (3 • z + 2 • w)) (b := x - 2 • z - w) (c := x - z + w) (e := a + 2 • w) (by places [n]) (by places [p, q]) (by places [m])
  have := bar_mono U (a := x - 4 • z - 3 • w) (b := a - (3 • z + 2 • w)) (c := a) (e := x + 4 • z + 3 • w) (by places [m]) (by places [p, q]) (by places [n, p, q])
  unfold Into at *; linarith [b a, b (a + w)]

theorem Onto.mono (o : Onto U w a δ) (l : U ≤ A) : Onto A w a δ := by
  unfold Onto row bar at *
  rw [ex_of_le le_top, ex_eq' (LinearMap.range _)] at o ⊢
  linarith [dim_submodule_mono (sup_le_sup_left (l a) (equation M (a - w) a).range)]

end FormsAsCovers.Summit.Prime.Split
