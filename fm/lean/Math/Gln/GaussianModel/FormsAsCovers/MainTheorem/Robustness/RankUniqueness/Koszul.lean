import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.ModuleRelations

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Unique
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport Products
open Products.Rough hiding rowLen
open Grand.Limit (Divisors IsConvex)
open GenericFibreTheory.Rational (Spaces)
open Values (spaces onSpaces len_spaces rank_onSpaces)
open scoped Classical

variable {P : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝔸 : Axes (Y.all.deg H) d} {F U V W : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)}
  {M M' : Y.Mod H} {δ η x : ℝ}

variable (𝔸 N F δ η) in
abbrev Gone (x : ℝ) (a : Cls (GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ))) : Prop := (setting 𝔸 N F).Has δ η x (Pi.single a 1)

theorem gone_of {a b} (δ0 : 0 < δ) (η0 : 0 ≤ η) (l : (setting 𝔸 N F).size a ≤ x * δ) (f : (setting 𝔸 N F).Fit η x b) : Gone N 𝔸 F δ η x (a + b) :=
  (congrArg _ (funext fun c => by simp [Multiset.count_singleton, Pi.single_apply])).mp (Setting.Pair.has (P := {a + b}) (Q := 0) δ0 η0 (by simpa using Setting.pair_of δ0 η0 l f))

variable [HasLengths M]

set_option maxHeartbeats 1600000 in
open Robustness.Hodge (Idx delta) in
variable (𝔸 M) in
theorem exists_cycles : ∃ C I E : ℕ → Cls (GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)), (∀ a, rowLen a (C 0) ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a) ∧ ∀ j,
    Unique.IsExt (C j) ((d + 1).choose j • own (M.twist (j • 𝔸.h))) (I j) ∧ Unique.IsExt (I j) (C (j + 1)) (E j) ∧ ∀ a, rowLen a (E j) ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a := by
  let T (j : ℕ) := power (M.twist (j • 𝔸.h)) (Idx d j)
  let D (j : ℕ) : T j ⟶ T (j + 1) := ⟨fun a => ModuleCat.ofHom (delta 𝔸 M j (j + 1 : ℕ) (a + j • 𝔸.h) (a + (j + 1) • 𝔸.h)),
    fun a b x => ModuleCat.hom_ext (LinearMap.ext fun v => by
      have := Robustness.Hodge.times_delta (𝔸 := 𝔸) (M := M) (p := j) (q := (j + 1 : ℕ)) (s := x) (show a + j • 𝔸.h + 𝔸.h = a + (j + 1) • 𝔸.h by module)
        (show b + j • 𝔸.h + 𝔸.h = b + (j + 1) • 𝔸.h by module) v
      exact this.symm)⟩
  have le (j : ℕ) (a) : ex ((D j).app a).hom.ker (Robustness.Hodge.bounds 𝔸 M j (a + j • 𝔸.h)) ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : ↥(Products.GradedSubmodules M)) a := by
    obtain _ | ⟨⟨U, e⟩⟩ := isEmpty_or_nonempty (Idx d j)
    · exact (Rk.real_eq_zero (Subsingleton.elim ..).le).trans_le (submoduleKoszulLength_nonneg 𝔸.mem ..)
    refine ENNReal.toReal_le_of_le_ofReal (submoduleKoszulLength_nonneg 𝔸.mem ..) ?_
    grw [submoduleKoszulLength_top_eq_sum_homology, ← single_le_sum_of_canonicallyOrdered (i := j) (mem_range.2 (by have := card_finset_fin_le U; omega)), Robustness.Hodge.homol, Transport.Frame.gauge_eq,
      Robustness.Hodge.cycles_eq (q := (j + 1 : ℕ)) (c := a + (j + 1) • 𝔸.h) rfl (by module)]; rfl
  have zero (j a x) : (D (j + 1)).app a ((D j).app a x) = 0 := (Robustness.Hodge.delta_delta (𝔸 := 𝔸) (M := M) (o := j) (p := (j + 1 : ℕ)) (q := (j + 1 + 1 : ℕ)) rfl rfl
    (show a + j • 𝔸.h + 𝔸.h = a + (j + 1) • 𝔸.h by module) (show a + (j + 1) • 𝔸.h + 𝔸.h = a + (j + 1 + 1) • 𝔸.h by module) x :)
  have ext (j) := isExt_mono (kernel.lift (spacesHom (D (j + 1))) (Abelian.factorThruCoimage (spacesHom (D j))) (zero_of_epi_comp (Abelian.coimage.π _) (by
    rw [← Category.assoc, Abelian.coimage.fac, spacesHom_comp, ← spacesHom.map_zero]
    exact congrArg _ (GrMod.Hom.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext (zero j a)))))))
  have image (j a) := ((factor (spacesHom (D j))).2.2 a).trans (rank_onSpaces _)
  have ker (j a) : rowLen a (cls (kernel (spacesHom (D j)))) = dm ((D j).app a).hom.ker := by
    linarith only [len_spaces.symm.trans ((factor (spacesHom (D j))).1.len a), image j a, dim_range_eq_sub_dim_ker ((D j).app a).hom]
  refine ⟨fun j => cls (kernel (spacesHom (D j))), _, _, fun a => ?_, fun j => ⟨?_, ext j, fun a => ?_⟩⟩
  · have : IsEmpty (Idx d ((0 : ℕ) - 1)) := ⟨fun U => by have := U.2; omega⟩
    refine (ker 0 a).trans_le (le_trans (ex_mono le_rfl ?_) (le 0 a))
    rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim x 0, map_zero]; rfl
  · rw [← show Fintype.card (Idx d j) = (d + 1).choose j by simp [Idx], ← moduleClass_power]; exact (factor (spacesHom (D j))).1
  have := le (j + 1) a
  rw [Robustness.Hodge.bounds_eq (o := j) (a := a + j • 𝔸.h) (by simp) (by module)] at this
  linarith only [(ex_of_le (show ((D j).app a).hom.range ≤ ((D (j + 1)).app a).hom.ker from Set.range_subset_iff.2 (zero j a))).ge.trans this, (ext j).len a, ker (j + 1) a, image j a]

set_option maxHeartbeats 800000 in
variable (d N) in
theorem exists_back {y : ℝ} (y0 : 0 ≤ y) : ∃ x ≥ y, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝔸 : Axes (Y.all.deg H) d} {F} {M : Y.Mod H} [HasLengths M] {δ η},
    0 < δ → 0 ≤ η → (∀ j ≤ d + 2, Under F 1 (own (M.twist (j • 𝔸.h)))) → (∀ n ≤ N + d + 2, submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) (n • 𝔸.h) ≤ δ) →
    (∀ j ≤ d, Gone N 𝔸 F δ η y (own (M.twist ((j + 1) • 𝔸.h)))) → Gone N 𝔸 F δ η x (own M) := by
  obtain ⟨z, z0, z₁, z₂, z₃, z₄⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop (2 ^ (d + 1) : ℝ)).and ((eventually_ge_atTop (N : ℝ)).and
    ((eventually_ge_atTop (N * ((d + 3) * (2 ^ (d + 1) * (d + 3))) : ℝ)).and (eventually_ge_atTop (2 ^ (d + 1) * (N + 1) : ℝ)))))).exists
  refine ⟨y + (z + (d + 1) * (2 * z + z * y) + 2 * z), le_add_of_nonneg_right (by positivity), fun {P _ X Y H 𝔸 F M _ δ η} δ0 η0 under reg gone => ?_⟩
  obtain ⟨C, I, E, first, k⟩ := exists_cycles 𝔸 M
  have few (j) : ((d + 1).choose j : ℝ) ≤ 2 ^ (d + 1) := mod_cast Nat.choose_le_two_pow ..
  have small {c} (l : ∀ a, rowLen a c ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a) {n} (m : n ≤ N) : rowDefectHom (R := Y.Cᵐᵒᵖ) 𝔸 (n • 𝔸.h) c ≤ 2 ^ (d + 1) * ((d + 2) * δ) := by
    obtain ⟨U, rfl⟩ := cls_surjective c
    refine Ranks.koszulHomologyLength_le₂.trans (mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ δ fun j i => (l _).trans ?_).trans (by simp)) (by positivity))
    rw [← add_nsmul]; exact reg _ (by rw [mem_range] at i; omega)
  have twist {j n} (l : j ≤ d + 2) (m : n ≤ N) : rowDefectHom 𝔸 (n • 𝔸.h) (own (M.twist (j • 𝔸.h))) ≤ δ :=
    (Values.flaw_spaces_le_flaw_top ..).trans ((submoduleKoszulLength_twist (Z := ⊤)).trans_le (by rw [← add_nsmul]; exact reg _ (by omega)))
  have cycles {n} (m : n ≤ N) (j) (l : j ≤ d + 2) : rowDefectHom 𝔸 (n • 𝔸.h) (C j) ≤ (j + 1) * (2 ^ (d + 1) * (d + 3)) * δ := by
    induction j with
    | zero => push_cast; linarith only [small first m, show 0 ≤ 2 ^ (d + 1) * δ by positivity]
    | succ j ih =>
      have rule {a b c} : Unique.IsExt a b c → letI f := rowDefectHom (R := Y.Cᵐᵒᵖ) 𝔸 (n • 𝔸.h); f b ≤ f a + f c ∧ f c ≤ f b + f a := by
        rintro ⟨_, s, rfl, rfl, rfl⟩; exact (Ranks.koszulHomologyLength_shortExact_le s).imp_right And.left
      have := (rule (k j).1).2
      grw [map_nsmul, nsmul_eq_mul, twist (by omega) m, few] at this
      push_cast; linarith only [this, (rule (k j).2.1).1, small (k j).2.2 m, ih (by omega)]
  have fit (j) (l : j ≤ d + 2) : (setting 𝔸 N F).Fit δ z (C j) := by
    obtain ⟨T, t, e, f, -⟩ := (k j).1
    have := t.mono_f
    exact e ▸ (Under.sub T.f (f ▸ (under j l).pow _)).fit_of_koszulHomologyLength_le ((few j).trans z₁) (fun n m => (e ▸ cycles m j l :)) (by grw [l, ← z₃]; push_cast; linarith only)
  have step (j) (l : j ≤ d + 1) : (setting 𝔸 N F).Has δ η z (Pi.single ((d + 1).choose j • own (M.twist (j • 𝔸.h))) 1 - (Pi.single (C j) 1 + Pi.single (C (j + 1)) 1)) := by
    have o := Setting.Fit.zero (S := setting 𝔸 N F) z0 δ0.le
    refine (congrArg _ (funext fun c => ?_)).mp (Setting.Pair.has (P := {(d + 1).choose j • own (M.twist (j • 𝔸.h))}) (Q := {C j} + {C (j + 1)}) δ0 η0
      ⟨_, _, _, 0, _, _, 0, 0, ⟨(k j).1, .refl _, 0, _, _, .refl _, (k j).2.1, ?_⟩, ⟨fit j (by omega), ⟨⟨_, (few j).trans z₁, (under j (by omega)).pow _⟩, ?_⟩, o, fit _ (by omega)⟩,
        by simpa using o.2, .zero z0 η0, by simp⟩)
    · simp only [Multiset.count_add]; simp [Multiset.count_singleton, Pi.single_apply]
    · rw [map_zero, zero_add]
      exact (AddMonoidHom.finsetSum_apply ..).trans_le ((sum_window fun n m => ((k j).2.2 _).trans (reg n (by omega))).trans (by gcongr))
    · grw [map_nsmul, nsmul_eq_mul, defect_cls_eq_sum.trans_le (sum_window fun _ => twist (j := j) (by omega)), few, ← z₄, mul_assoc]; gcongr; simp
  have back (i) : ∀ j, i + j = d + 1 → Gone N 𝔸 F δ η (z + i * (2 * z + z * y)) (C (j + 1)) := by
    induction i with intro j e
    | zero =>
      have := (k (j + 1)).1.size (𝔸 := 𝔸) (N := N) (F := F)
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_nsmul, map_zero] at this
      simpa using gone_of (a := C (j + 1)) δ0 η0 (le_of_add_le_of_nonneg_left (this.ge.trans (mul_nonneg z0 δ0.le)) (size_nonneg _)) (.zero z0 η0)
    | succ i ih =>
      have pow := has_pow ((under (j + 1) (by omega)).fit_of_koszulHomologyLength_le (x := N + 1) (by simp) (fun _ => twist (by omega)) (by gcongr; simp)) δ0 η0 ((d + 1).choose (j + 1))
      have := (pow.add ((gone j (by omega)).smul ((d + 1).choose (j + 1)))).add (((step (j + 1) (by omega)).add (ih (j + 1) (by omega))).smul (-1))
      rw [sub_add_cancel, ← sub_sub, sub_add_cancel, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel] at this
      refine this.mono δ0 η0 ?_
      grw [abs_neg, abs_one, Nat.abs_cast, few, z₄, z₁]; push_cast; linarith only
  have := (step 0 zero_le).add ((gone_of (a := C 0) δ0 η0 ((AddMonoidHom.finsetSum_apply ..).trans_le ((sum_window fun n m => (first _).trans (reg n (by omega))).trans
    (mul_le_mul_of_nonneg_right z₂ δ0.le))) (.zero z0 η0)).add (back (d + 1) 0 rfl))
  rw [add_zero, sub_add_cancel, Nat.choose_zero_right, one_nsmul, moduleClass_twist_zero (zero_nsmul _)] at this
  exact this.mono δ0 η0 (by push_cast; linarith only [y0])

end FormsAsCovers.Summit.Robustness.Unique
