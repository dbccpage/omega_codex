import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankUniqueness.Main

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

theorem sum_Icc_one_le_mul_of_le {f : ℕ → ℝ} (l : ∀ n, 1 ≤ n ∧ n ≤ N → f n ≤ x) : ∑ n ∈ Icc 1 N, f n ≤ N * x := by simpa using sum_le_card_nsmul _ _ _ fun n m => l n (mem_Icc.1 m)

theorem Under.fit_cls_of_defect_le_positive_rows {k y} (u : Under F k (cls U)) (l : k ≤ x) (f : ∀ n, 1 ≤ n ∧ n ≤ N → Ranks.koszulHomologyLength₃ 𝔸 U (n • 𝔸.h) ≤ y) (s : N * y ≤ x * η) : (setting 𝔸 N F).Fit η x (cls U) :=
  ⟨⟨k, l, u⟩, defect_cls_eq_sum.trans_le ((sum_Icc_one_le_mul_of_le f).trans s)⟩

set_option maxHeartbeats 800000 in
theorem gone_of_gone_twist_positive_rows {y : ℝ} (y0 : 0 ≤ y) : ∃ x ≥ y, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝔸 : Axes (Y.all.deg H) d} {F} {M : Y.Mod H} [HasLengths M] {δ η},
    0 < δ → 0 ≤ η → (∀ j ≤ d + 2, Under F 1 (own (M.twist (j • 𝔸.h)))) → (∀ n, 1 ≤ n ∧ n ≤ N + d + 2 → submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) (n • 𝔸.h) ≤ δ) →
    (∀ j ≤ d, Gone N 𝔸 F δ η y (own (M.twist ((j + 1) • 𝔸.h)))) → Gone N 𝔸 F δ η x (own M) := by
  obtain ⟨z, z0, z₁, z₂, z₃, z₄⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop (2 ^ (d + 1) : ℝ)).and ((eventually_ge_atTop (N : ℝ)).and
    ((eventually_ge_atTop (N * ((d + 3) * (2 ^ (d + 1) * (d + 3))) : ℝ)).and (eventually_ge_atTop (2 ^ (d + 1) * (N + 1) : ℝ)))))).exists
  refine ⟨y + (z + (d + 1) * (2 * z + z * y) + 2 * z), le_add_of_nonneg_right (by positivity), fun {P _ X Y H 𝔸 F M _ δ η} δ0 η0 under reg gone => ?_⟩
  obtain ⟨C, I, E, first, k⟩ := exists_cycles 𝔸 M
  have few (j) : ((d + 1).choose j : ℝ) ≤ 2 ^ (d + 1) := mod_cast Nat.choose_le_two_pow ..
  have small {c} (l : ∀ a, rowLen a c ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a) {n} (m : 1 ≤ n ∧ n ≤ N) : rowDefectHom (R := Y.Cᵐᵒᵖ) 𝔸 (n • 𝔸.h) c ≤ 2 ^ (d + 1) * ((d + 2) * δ) := by
    obtain ⟨U, rfl⟩ := cls_surjective c
    refine Ranks.koszulHomologyLength_le₂.trans (mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ δ fun j i => (l _).trans ?_).trans (by simp)) (by positivity))
    rw [← add_nsmul]; exact reg _ (by rw [mem_range] at i; omega)
  have twist {j n} (l : j ≤ d + 2) (m : 1 ≤ n ∧ n ≤ N) : rowDefectHom 𝔸 (n • 𝔸.h) (own (M.twist (j • 𝔸.h))) ≤ δ :=
    (Values.flaw_spaces_le_flaw_top ..).trans ((submoduleKoszulLength_twist (Z := ⊤)).trans_le (by rw [← add_nsmul]; exact reg _ (by omega)))
  have cycles {n} (m : 1 ≤ n ∧ n ≤ N) (j) (l : j ≤ d + 2) : rowDefectHom 𝔸 (n • 𝔸.h) (C j) ≤ (j + 1) * (2 ^ (d + 1) * (d + 3)) * δ := by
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
    exact e ▸ (Under.sub T.f (f ▸ (under j l).pow _)).fit_cls_of_defect_le_positive_rows ((few j).trans z₁) (fun n m => (e ▸ cycles m j l :)) (by grw [l, ← z₃]; push_cast; linarith only)
  have step (j) (l : j ≤ d + 1) : (setting 𝔸 N F).Has δ η z (Pi.single ((d + 1).choose j • own (M.twist (j • 𝔸.h))) 1 - (Pi.single (C j) 1 + Pi.single (C (j + 1)) 1)) := by
    have o := Setting.Fit.zero (S := setting 𝔸 N F) z0 δ0.le
    refine (congrArg _ (funext fun c => ?_)).mp (Setting.Pair.has (P := {(d + 1).choose j • own (M.twist (j • 𝔸.h))}) (Q := {C j} + {C (j + 1)}) δ0 η0
      ⟨_, _, _, 0, _, _, 0, 0, ⟨(k j).1, .refl _, 0, _, _, .refl _, (k j).2.1, ?_⟩, ⟨fit j (by omega), ⟨⟨_, (few j).trans z₁, (under j (by omega)).pow _⟩, ?_⟩, o, fit _ (by omega)⟩,
        by simpa using o.2, .zero z0 η0, by simp⟩)
    · simp only [Multiset.count_add]; simp [Multiset.count_singleton, Pi.single_apply]
    · rw [map_zero, zero_add]
      exact (AddMonoidHom.finsetSum_apply ..).trans_le ((sum_Icc_one_le_mul_of_le fun n m => ((k j).2.2 _).trans (reg n (by omega))).trans (by gcongr))
    · grw [map_nsmul, nsmul_eq_mul, defect_cls_eq_sum.trans_le (sum_Icc_one_le_mul_of_le fun _ => twist (j := j) (by omega)), few, ← z₄, mul_assoc]; gcongr; simp
  have back (i) : ∀ j, i + j = d + 1 → Gone N 𝔸 F δ η (z + i * (2 * z + z * y)) (C (j + 1)) := by
    induction i with intro j e
    | zero =>
      have := (k (j + 1)).1.size (𝔸 := 𝔸) (N := N) (F := F)
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_nsmul, map_zero] at this
      simpa using gone_of (a := C (j + 1)) δ0 η0 (le_of_add_le_of_nonneg_left (this.ge.trans (mul_nonneg z0 δ0.le)) (size_nonneg _)) (.zero z0 η0)
    | succ i ih =>
      have pow := has_pow ((under (j + 1) (by omega)).fit_cls_of_defect_le_positive_rows (x := N + 1) (by simp) (fun _ => twist (by omega)) (by gcongr; simp)) δ0 η0 ((d + 1).choose (j + 1))
      have := (pow.add ((gone j (by omega)).smul ((d + 1).choose (j + 1)))).add (((step (j + 1) (by omega)).add (ih (j + 1) (by omega))).smul (-1))
      rw [sub_add_cancel, ← sub_sub, sub_add_cancel, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel] at this
      refine this.mono δ0 η0 ?_
      grw [abs_neg, abs_one, Nat.abs_cast, few, z₄, z₁]; push_cast; linarith only
  have := (step 0 zero_le).add ((gone_of (a := C 0) δ0 η0 ((AddMonoidHom.finsetSum_apply ..).trans_le ((sum_Icc_one_le_mul_of_le fun n m => (first _).trans (reg n (by omega))).trans
    (mul_le_mul_of_nonneg_right z₂ δ0.le))) (.zero z0 η0)).add (back (d + 1) 0 rfl))
  rw [add_zero, sub_add_cancel, Nat.choose_zero_right, one_nsmul, moduleClass_twist_zero (zero_nsmul _)] at this
  exact this.mono δ0 η0 (by push_cast; linarith only [y0])

theorem defect_le_of_isNear_twist [HasLengths M] [Same (Y.all.axes H) 𝔸] {Z : Products.GradedSubmodules M} {n : ℕ} (reg : IsNear (GradedSubmodules.mod (twist Z 𝔸.h)) 𝔸.h ((· • 𝔸.h) '' Set.Iic N) δ) (p : 1 ≤ n) (l : n - 1 ≤ N) :
    submoduleKoszulLength 𝔸.cen 𝔸.h Z (n • 𝔸.h) ≤ δ := by
  have := isNear_iff.1 reg 𝔸 rfl _ ⟨_, l, rfl⟩
  rwa [submoduleKoszulLength_twist, ← succ_nsmul, Nat.sub_add_cancel p] at this

variable (𝔸 F) in
def IsSheafSubmoduleClass (J : ℕ) (δ : ℝ) (U : GrMod (Y.all.deg H) (Spaces Y.Cᵐᵒᵖ)) : Prop := ∃ (M : Y.Mod H) (_ : HasLengths M) (Z : Products.GradedSubmodules M), own (GradedSubmodules.mod Z) = cls U ∧ IsSheaf (M.twist 𝔸.h) ∧
  (∀ j ≤ J, Under F 1 (own (M.twist (j • 𝔸.h)))) ∧ IsNear (GradedSubmodules.mod (twist Z 𝔸.h)) 𝔸.h ((· • 𝔸.h) '' Set.Iic J) δ

variable (d N) in
set_option maxHeartbeats 800000 in
theorem exists_rank_agreement_positive_rows [NeZero d] : ∃ (J : ℕ), ∃ x > (0 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {Y : ι → X.Over} {H : ι → _} {L : ι → Ranks.Stage d}
    {𝔸 : ∀ i, Axes ((Y i).all.deg (H i)) d} {𝔹 : ∀ i, Axes (L i).𝒜 d} {R : ∀ i, _ ⥤ (L i).Mod} {F : ∀ _ : ι, _} {T : ∀ _ : ι, ShortComplex _} {σ τ σ' τ'} {Λ δ : ℝ},
    (∀ i, Parted (𝔸 i) (R i) (𝔹 i)) → (∀ i, (𝔹 i).h = (L i).h ∧ (L i).κ.unit = ∅) → letI B i := (R i).obj (F i)
    Cancel 𝒰 𝔹 N B Λ σ τ → Cancel 𝒰 𝔹 N B Λ σ' τ' → Short 𝒰 𝔹 N B (cls <| B ·) →
    (∀ ε > 0, ∃ η > 0, ∀ M : ∀ i, (L i).Mod, (∀ᶠ i in 𝒰, (setting (𝔹 i) N (B i)).Fit η x (cls (M i))) → |σ M - σ' M| ≤ ε) → 0 < δ →
    (∀ᶠ i in 𝒰, Same ((Y i).all.axes (H i)) (𝔸 i) ∧ IsAmple ((Y i).all.rich (H i)) (𝔸 i).h ∧ (T i).ShortExact ∧ ∀ U ∈ [(T i).X₁, (T i).X₂], IsSheafSubmoduleClass (𝔸 i) (F i) J δ U) →
      |σ (fun i => (R i).obj (T i).X₃) - σ' fun i => (R i).obj (T i).X₃| ≤ 30 * (Λ + N) * (x * δ) := by
  obtain ⟨J, z, z0, goes⟩ := goes d N
  obtain ⟨y, y0, back⟩ := gone_of_gone_twist_positive_rows (d := d) (N := N) z0
  replace y0 := z0.trans y0
  obtain ⟨k, big⟩ := exists_nat_ge (y + 1 + N)
  have N0 := N.cast_nonneg (α := ℝ); have k0 : (0 : ℝ) < k := by linarith only [big, y0, N0]
  refine ⟨J + N + d + 2, k, k0, fun {P ι _ X 𝒰 Y H L 𝔸 𝔹 R F T σ τ σ' τ' Λ δ} parted ray c c' bed tiny δ0 good => ?_⟩
  have _ (i) := (parted i).additive
  have ext (i) {a b c} : Unique.IsExt a b c → Unique.IsExt (Cls.map (R i) a) (Cls.map (R i) b) (Cls.map (R i) c) := by
    rintro ⟨_, t, rfl, rfl, rfl⟩; exact ⟨_, (parted i).exact t, rfl, rfl, rfl⟩
  have key (U : ∀ i, _) (m : ∀ i, U i ∈ [(T i).X₁, (T i).X₂]) : |σ (fun i => (R i).obj (U i)) - σ' fun i => (R i).obj (U i)| ≤ 12 * (Λ + N) * (k * δ) ∧
      ∀ᶠ i in 𝒰, (setting (𝔹 i) N ((R i).obj (F i))).Fit δ k (cls ((R i).obj (U i))) := by
    refine ⟨le_of_forall_pos_le_add fun ε ε0 => ?_, good.mono fun i ⟨_, _, _, part⟩ => ?_⟩
    · obtain ⟨η, η0, tiny⟩ := tiny _ (half_pos ε0)
      refine (c.agree ray c' bed k0 δ0 tiny (good.mono fun i ⟨_, am, _, part⟩ => ?_)).trans (by linarith only)
      obtain ⟨M, _, Z, e, sheaf, under, reg⟩ := part _ (m i)
      have early := goes (𝔸 i) (F := F i) sheaf am δ0 η0 (fun j l => moduleClass_twist_twist (M := M) (succ_nsmul (𝔸 i).h j).symm ▸ under _ (by omega)) (reg.mono (Set.image_mono (Set.Iic_subset_Iic.2 (by omega))))
      have := back (𝔸 := 𝔸 i) (F := F i) (M := GradedSubmodules.mod Z) δ0 η0.le (fun j l => (under j (by omega)).sub (U := spaces (GradedSubmodules.mod (twist Z (j • (𝔸 i).h)))) (onSpaces (GradedSubmodules.incl _)))
        (fun n m => (congrFun (submoduleKoszulLength_top_mod (z := (𝔸 i).cen) (𝔸 i).mem) _).trans_le (defect_le_of_isNear_twist reg m.1 (by omega))) fun j l => moduleClass_twist_twist (M := GradedSubmodules.mod Z) (o := (0 + j) • (𝔸 i).h) (c := (𝔸 i).h) (g := (j + 1) • (𝔸 i).h) (by module) ▸ early j l
      rw [e] at this
      exact (parted i).divides.exists_pairs δ0 η0.le (this.mono δ0 η0.le (by linarith only [big, N0]))
    obtain ⟨M, _, Z, e, -, under, reg⟩ := part _ (m i)
    obtain ⟨⟨j, l, _, s⟩, f⟩ := (show cls (spaces (GradedSubmodules.mod Z)) = _ from e) ▸ Under.fit_cls_of_defect_le_positive_rows (N := N) (𝔸 := 𝔸 i) (x := k) (η := δ) (U := spaces (GradedSubmodules.mod Z))
      (Under.sub (onSpaces (GradedSubmodules.incl Z)) (moduleClass_twist_zero (M := M) (zero_nsmul (𝔸 i).h) ▸ under 0 zero_le :)) (by push_cast; linarith only [big, y0, N0])
      (fun n m => (Values.flaw_spaces_le_flaw_top ..).trans ((congrFun (submoduleKoszulLength_top_mod (z := (𝔸 i).cen) (𝔸 i).mem) _).trans_le (defect_le_of_isNear_twist reg m.1 (by omega)))) (by gcongr ?_ * _; linarith only [big, y0])
    exact ⟨⟨j, l, _, map_nsmul (Cls.map (R i)) .. ▸ ext i s⟩, ((parted i).divides.le (cls (U i))).2.trans f⟩
  obtain ⟨⟨u, f⟩, v, g⟩ := And.intro (key _ fun _ => .head _) (key _ fun _ => .tail _ (.head _))
  have e := good.mono fun i k => ext i ⟨_, k.2.2.1, rfl, rfl, rfl⟩
  have s : Short 𝒰 𝔹 N _ fun i => cls ((R i).obj (T i).X₂) := let ⟨m, l⟩ := bed; ⟨k * m, (g.and l).mono fun _ h => (size_le_of_fit h.1).trans (mul_le_mul_of_nonneg_left h.2 k0.le)⟩
  have sub {σ} (r : Ranks.IsRank 𝒰 (L := L) N σ) := r.ext (T := fun i => (T i).map (R i)) (good.mono fun i k => (parted i).exact k.2.2.1)
    (s.isFit_of_short ray (.of_forall fun _ => rfl)) ((s.parts e).2.isFit_of_short ray (.of_forall fun _ => rfl))
  have cancel {σ τ} (c : Cancel 𝒰 𝔹 N (fun i => (R i).obj (F i)) Λ σ τ) := And.intro (And.intro
    (abs_le.1 (c.le k0 δ0 (f.mono fun _ h => ⟨0, _, .zero k0.le δ0.le, h, .refl _⟩))) (abs_le.1 (c.le k0 δ0 (g.mono fun _ h => ⟨0, _, .zero k0.le δ0.le, h, .refl _⟩))))
    (abs_le.1 (c.le (M := fun i => (R i).obj (T i).X₃) k0 δ0 ((f.and (g.and e)).mono fun _ h => ⟨_, _, h⟩)))
  simp only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃] at sub
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [abs_le.1 u, abs_le.1 v, sub c.1, sub c.2, sub c'.1, sub c'.2, cancel c, cancel c', mul_nonneg N0 (mul_pos k0 δ0).le]

end FormsAsCovers.Summit.Robustness.Unique
