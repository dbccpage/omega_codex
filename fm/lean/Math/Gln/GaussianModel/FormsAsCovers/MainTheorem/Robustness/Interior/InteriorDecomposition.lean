import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Interior.ImageRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology QuaternionForms Hodge Set
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open scoped ENNReal

open Limits
open Ranks (koszulHomologyLength₃ koszulHomologyLength_nonneg₂)

variable {P ι : Type} [Divisors P] {d K : ℕ} {X : Summit.Model P d} {η x a ε w k : ℝ} {𝒰 : Ultrafilter ι}

namespace Cover
variable (C : Cover X) (a : ℝ)

abbrev inner := C.Γ.sp (shift C.Rel (a • C.e))

abbrev rest := C.Γ.sp (C.Γ.twist (a • C.e) ⊓ C.Γ ⊔ C.Rel)

abbrev quot := C.Γ.sp (shift C.Rel (a • C.e) ⊔ C.Rel)

def split : C.Γ.sp C.Rel ⟶ C.quot a ⊞ C.rest a :=
  (Inner.exists_sum C.finite (inf_le_right (a := C.Γ.twist (a • C.e))) (le_sup_right (a := shift C.Rel (a • C.e)) (b := C.Rel))).choose

def toQuot : C.inner a ⟶ C.quot a := (exists_incl C.finite le_rfl (le_sup_left (a := shift C.Rel (a • C.e)) (b := C.Rel))).choose

theorem rank_toQuot (D) : rank ((C.toQuot a).app D) = dim (C.Γ.row D) ((shift C.Rel (a • C.e) ⊔ C.Rel).row D) :=
  (exists_incl C.finite le_rfl (le_sup_left (a := shift C.Rel (a • C.e)) (b := C.Rel))).choose_spec D

end Cover

variable {C : ι → Cover X} {B B' D p : ∀ i, Deg (C i).H}

theorem IsCover.mono (h : IsCover 𝒰 C K η) (l : η ≤ ε) : IsCover 𝒰 C K ε :=
  ⟨h.pos.trans_le l, h.fits.mono fun _ k => k.mono l, h.edge, h.steady.mono fun _ k => k.mono fun _ k D m => (k D m).trans (ENNReal.ofReal_le_ofReal l)⟩

theorem IsCover.same (h : IsCover 𝒰 C K η) (b : Based 𝒰 C 0 4⁻¹ (K + 3) B D) : ∀ᶠ i in 𝒰, ∀ A ∈ [(C i).Γ, (C i).Rel],
    Lies (4 * η) (A.row (B i)) (A.row (D i)) ∧ Lies (4 * η) (A.row (D i)) (A.row (B i)) := by
  obtain ⟨θ, ⟨_, _⟩, late⟩ := h.exists_eventually_bounding_degree (w := 4⁻¹) b.3 (by simp)
  filter_upwards [late, b.1, b.2] with i ⟨E, l, late⟩ m n
  replace l y := abs_le.1 (sub_le_iff_le_add.1 (l y))
  have k {A} (s : (C i).IsSteady K (4 * η) θ E A) : Lies (4 * η) (A.row (B i)) (A.row (D i)) ∧ Lies (4 * η) (A.row (D i)) (A.row (B i)) :=
    ⟨s.lower m.mono n fun y => by have := (l y).1; simp at this ⊢; linarith, s.upper m.mono n fun y => by have := (l y).2; simp at this ⊢; linarith⟩
  simpa using And.intro (k late.top) (k late.bot)

theorem Based.edge (b : Based 𝒰 C x w k B D) (p : 0 ≤ a) : Based 𝒰 C x w (k + a) (fun i => B i + a • (C i).e) fun i => D i + a • (C i).e :=
  (b.add (.self (w := 0) (k := a) (.of_forall fun i => ((C i).mem_interval_e.smul p).mono))).mono

theorem Based.back (b : Based 𝒰 C x w k B D) (p : 0 ≤ a) (n : ∀ᶠ i in 𝒰, D i - a • (C i).e ∈ (C i).A.nef) :
    Based 𝒰 C x (w - a) k (fun i => B i - a • (C i).e) fun i => D i - a • (C i).e := ⟨b.1.mono fun _ m => m.back p, n, by simpa using b.3⟩

variable (𝒰 C K η a) in
structure IsInner : Prop extends IsCover 𝒰 C K η where
  nonneg : 0 ≤ a
  le : a ≤ η
  small : η ≤ 8⁻¹
  flat : ∀ᶠ i in 𝒰, (C i).IsFlat K (a / 2) (3 * a) η

namespace IsInner
variable (h : IsInner K η a 𝒰 C)
include h

theorem zero : IsInner K η 0 𝒰 C := ⟨h.1, le_rfl, h.pos.le, h.small, .of_forall fun _ _ _ u m v n => by simp_all [h.pos.le]⟩

theorem comp {κ : Type} {𝒱 : Ultrafilter κ} {f : κ → ι} (t : Tendsto f 𝒱 𝒰) : IsInner K η a 𝒱 (C <| f ·) :=
  ⟨⟨h.pos, t.eventually h.fits, fun θ p => t.eventually (h.edge θ p), h.steady.mono fun _ => t.eventually⟩, h.2, h.3, h.4, t.eventually h.flat⟩

theorem split_le (b : Based 𝒰 C 0 2⁻¹ K B D) (n : ∀ᶠ i in 𝒰, D i - a • (C i).e ∈ (C i).A.nef) :
    ∀ᶠ i in 𝒰, isoError (((C i).split a).app (D i)) + isoError (((C i).toQuot a).app (D i)) ≤ (78 + 5 * lipschitzCostConstant d K) * η := by
  obtain ⟨h, a0, le, small, flat⟩ := h
  obtain ⟨θ, _, late⟩ := h.exists_eventually_bounding_degree h.edge one_pos
  filter_upwards [late, b.1, flat, h.same b.mono, h.same (b.edge a0).mono, h.same (b.back a0 n).mono] with i ⟨E, _, late⟩ m flat mid up down
  simp only [List.forall_mem_cons] at mid up down
  have m' : (C i).InNefDegreeRange 0 K _ := (m.back a0).mono
  have γ := late.lies late.top m'.mono le_rfl a0 (by linarith)
  have ρ := late.lies late.bot m.mono le_rfl a0 (by linarith)
  simp only [zero_smul, add_zero, sub_add_cancel] at γ ρ
  have one : isoError (((C i).split a).app (D i)) ≤ dim ((C i).Γ.row (D i - a • (C i).e) ⊓ (C i).Γ.row (D i)) ((C i).Rel.row (D i)) +
      dim ((C i).Γ.row (D i)) ((C i).Rel.row (D i + a • (C i).e) ⊔ (C i).Rel.row (D i)) -
      2 * dim ((C i).Γ.row (D i - a • (C i).e) ⊓ (C i).Γ.row (D i)) ((C i).Rel.row (D i + a • (C i).e) ⊔ (C i).Rel.row (D i)) := 
    (Inner.exists_sum (C i).finite (inf_le_right (a := (C i).Γ.twist (a • (C i).e))) (le_sup_right (a := shift (C i).Rel (a • (C i).e)) (b := (C i).Rel))).choose_spec _
  have two : rank (((C i).toQuot a).app (D i)) = _ := (C i).rank_toQuot a _
  have f := flat m' a ⟨by linarith, by linarith⟩ (2 * a) ⟨by linarith, by linarith⟩
  have l := late.lip (x := a) ⟨a0, by linarith⟩ m.mono m' a0 (((C i).mem_interval_e.smul a0).dom (by simp)).neg.congr
  have u := (down.1.1.inf (γ.trans mid.1.1)).between (fin_of_le ((C i).finite _) inf_le_left) (up.2.1.2.sup (mid.2.1.2.trans ρ))
  have v := Lies.refl.between ((C i).finite (D i)) ((Lies.refl (U := (C i).Rel.row (D i + a • (C i).e))).sup ((mid.2.1.2.trans ρ).trans up.2.1.1))
  simp only [Cover.image, ← dim.eq_1, sub_add_cancel, show B i - a • (C i).e + (2 * a) • (C i).e = B i + a • (C i).e by module, inf_idem, sup_idem] at f l u v
  rw [isoError_eq (((C i).toQuot a).app _), two, Cover.length_subquotient_eq_dim (C i).finite, Cover.length_subquotient_eq_dim (C i).finite, Sub.row_sup, shift_row]
  linarith [((Lies.of_le (inf_le_left (b := (C i).Γ.row (D i)))).trans down.1.2).between ((C i).finite _) mid.2.1.1,
    mid.1.2.between ((C i).finite _) (up.2.1.1.trans (.of_le (le_sup_left (b := (C i).Rel.row (D i))))), mul_le_mul_of_nonneg_left le (lipschitzCostConstant_pos d K).le]

theorem koszulHomologyLength_interior_rest_le {j : ℕ} (am : ∀ i, IsAmple (C i).A (p i)) (near : Based 𝒰 C 0 0 j B' p) (b : Based 𝒰 C 0 2⁻¹ k B D) (large : k + (d + 1) * j ≤ K)
    (nef : ∀ᶠ i in 𝒰, D i - a • (C i).e ∈ (C i).A.nef) : ∀ᶠ i in 𝒰, koszulHomologyLength₃ (am i).axes ((C i).inner a) (D i) + koszulHomologyLength₃ (am i).axes ((C i).rest a) (D i) ≤
      koszulHomologyLength₃ (am i).axes ((C i).Γ.sp (C i).Rel) (D i) + 2 ^ (d + 1) * ((d + 2) * ((78 + 5 * lipschitzCostConstant d K) * η)) := by
  filter_upwards [(Finset.range (d + 2)).eventually_all.2 fun n l => h.split_le ((b.step near n).mono le_rfl (by grw [Finset.mem_range_succ_iff.1 l]; simpa))
    (nef.mono fun i m => by convert add_mem m (nsmul_mem (am i).nef n) using 1; exact add_sub_right_comm ..)] with i k
  have s := Finset.sum_le_card_nsmul (.range (d + 2))
    (fun n => isoError (((C i).split a).app (D i + n • (am i).axes.h)) + isoError (((C i).toQuot a).app (D i + n • (am i).axes.h))) _ k
  simp only [Finset.sum_add_distrib, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at s
  linarith [abs_le.1 (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := (am i).axes) (c := D i) ((C i).split a)), abs_le.1 (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := (am i).axes) (c := D i) ((C i).toQuot a)),
    Ranks.defect_biprod (𝔸 := (am i).axes) (c := D i) (M := (C i).quot a) (N := (C i).rest a), mul_le_mul_of_nonneg_left s (pow_nonneg zero_le_two (d + 1))]

theorem toQuot_le (x0 : 0 ≤ x) (l : 4 * (K * x) ≤ a) (b : Based 𝒰 C x 2⁻¹ K B D) : ∀ᶠ i in 𝒰, isoError (((C i).toQuot a).app (D i)) ≤ 12 * η := by
  obtain ⟨h, a0, le, small, -⟩ := h
  have pos := mul_nonneg K.cast_nonneg x0
  obtain ⟨θ, ⟨_, _⟩, late⟩ := h.exists_eventually_bounding_degree (w := 4⁻¹) (b.slight h.edge K.cast_nonneg x0) (by simp)
  filter_upwards [late, b.1, b.2] with i ⟨E, l, late⟩ m n
  replace l y := abs_le.1 (sub_le_iff_le_add.1 (l y))
  have k := ((late.bot.upper (m.shift pos).mono n fun y => by have := (l y).2; simp at this ⊢; linarith).trans
    (late.lies (y := a - K * x) late.bot m.mono pos (by linarith) (by linarith))).trans (late.bot.lower (m.shift (x := a - K * x) (by linarith)).mono
      (add_mem n ((C i).A.nef.smul_mem a0 (C i).e_nef)) fun y => by have := (l y).1; simp at this ⊢; linarith)
  have v := Lies.refl.between ((C i).finite (D i)) ((Lies.refl (U := (C i).Rel.row (D i + a • (C i).e))).sup k)
  rw [sup_idem] at v
  rw [isoError_eq, Cover.rank_toQuot, Cover.length_subquotient_eq_dim (C i).finite, Cover.length_subquotient_eq_dim (C i).finite, Sub.row_sup, shift_row]; linarith

theorem isImage {R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ} (x0 : 0 ≤ x) (l : 4 * (K * x) ≤ a) (row : ∀ i D, (R i).row D = (C i).Rel.row (D + a • (C i).e)) :
    IsImage 𝒰 C K η a x ((17 + 5 * lipschitzCostConstant d K) * η) (fun i => a • (C i).e) R := by
  obtain ⟨h, a0, le, small, flat⟩ := h
  obtain ⟨θ, _, late⟩ := h.exists_eventually_bounding_degree h.edge one_pos
  refine ⟨h, x0, by linarith, ⟨a0, by linarith⟩, ?_, .self (.of_forall fun i => ((C i).mem_interval_e.smul a0).mono), row⟩
  filter_upwards [late, flat] with i ⟨E, _, late⟩ flat B m
  obtain ⟨L, bound, k⟩ := late.tight (x := K * x) (a := a) (δ := η) (by positivity) (by linarith) (by linarith) flat.mono h.pos.le m
  exact ⟨L, bound, fun _ _ p => (k p).trans (by nlinarith only [lipschitzCostConstant_pos d K, l, le, a0])⟩

end IsInner

theorem IsImage.len_le {β R} (h : IsImage 𝒰 C K η a x ε β R) (b : Based 𝒰 C x 2⁻¹ (K - 1) B D) :
    ∀ᶠ i in 𝒰, dim ((C i).Γ.row (D i)) ((R i).row (D i)) ≤ cost d (K + 4) + 8 * η + ε := by
  filter_upwards [h.pair b, h.tight] with i ⟨m, _, p⟩ t
  obtain ⟨L, l, k⟩ := t m
  linarith [abs_le.1 (k ⟨lies_double p.1, lies_double p.2⟩)]

theorem le_room (d j : ℕ) : ((d + 1) * j + 1 : ℝ) ≤ room d j := mod_cast (show (d + 1) * j + 1 ≤ room d j by unfold room; omega)

variable (X K)

theorem exists_inner (j : ℕ) : ∃ Λ > 0, ∃ m > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {η a x k : ℝ} {B B' D p} (am : ∀ i, IsAmple (C i).A (p i)),
    IsInner K η a 𝒰 C → 0 ≤ x → 4 * (K * x) ≤ a → Based 𝒰 C x 0 j B' p → Based 𝒰 C x 2⁻¹ k B D → 0 ≤ k → k + room d j ≤ K →
    ∀ᶠ i in 𝒰, koszulHomologyLength₃ (am i).axes ((C i).inner a) (D i) ≤ Λ * η ∧ len (((C i).inner a).obj (D i)) ≤ m := by
  have L0 := lipschitzCostConstant_pos d K; have := cost_twist_constant_pos d (K + 4)
  refine ⟨flawCostConstant d ((d + 1) * j) * (1 + 2 ^ (d + 1) * ((d + 2) * (214 + 45 * lipschitzCostConstant d K)) + 2 * (17 + 5 * lipschitzCostConstant d K)) + 1, by positivity,
    cost d (K + 4) + 25 + 5 * lipschitzCostConstant d K, by positivity, fun {_ 𝒰 C η a x k _ _ _ _} am h x0 l near b k0 large => ?_⟩
  have η0 := h.pos; have := h.le; have small := h.small
  have im := h.isImage (R := fun i => shift (C i).Rel (a • (C i).e)) x0 l fun _ _ => rfl
  have big : (d + 3 : ℝ) ≤ room d j := mod_cast (show d + 3 ≤ room d j by unfold room; omega)
  have d0 := d.cast_nonneg (α := ℝ)
  refine ((im.irregularity_nearby_polarisation_le (ε' := η + 2 ^ (d + 1) * ((d + 2) * ((78 + 5 * lipschitzCostConstant d K) * η))) (fun B m => ?_) am near b k0 large (by positivity) (by positivity)).and
    (im.len_le b.mono)).mono fun i ⟨u, v⟩ => ⟨by linarith only [u, η0], by rw [Cover.length_subquotient_eq_dim (C i).finite]; nlinarith only [v, small, L0]⟩
  filter_upwards [m, h.fits, h.koszulHomologyLength_interior_rest_le (j := 1) (fun i => (C i).ample) (Based.polar.mono zero_le_one (by simp)) (.self m (by simp) (by linarith)) (by push_cast; linarith)
    (m.mono fun _ m => (m.back h.nonneg).nef)] with i m fits e
  linarith [fits.flaw m.mono, koszulHomologyLength_nonneg₂ (𝔸 := (C i).ample.axes) (M := (C i).rest a) (c := B i)]

theorem exists_quot (j : ℕ) : ∃ Λ > 0, ∃ m > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {η a x k : ℝ} {B B' D p} (am : ∀ i, IsAmple (C i).A (p i)),
    IsInner K η a 𝒰 C → 0 ≤ x → 4 * (K * x) ≤ a → Based 𝒰 C x 0 j B' p → Based 𝒰 C x 2⁻¹ k B D → 0 ≤ k → k + room d j ≤ K →
    ∀ᶠ i in 𝒰, koszulHomologyLength₃ (am i).axes ((C i).quot a) (D i) ≤ Λ * η ∧ len (((C i).quot a).obj (D i)) ≤ m := by
  obtain ⟨Λ, _, m, _, main⟩ := exists_inner K X j
  refine ⟨Λ + 2 ^ (d + 1) * ((d + 2) * 12), by positivity, m + 2, by positivity, fun {_ 𝒰 C η a x k _ _ D _} am h x0 l near b k0 large => ?_⟩
  filter_upwards [main am h x0 l near b k0 large, (Finset.range (d + 2)).eventually_all.2 fun n m =>
    h.toQuot_le x0 l ((b.step near n).mono le_rfl (by grw [Finset.mem_range_succ_iff.1 m]; push_cast; linarith [le_room d j]))] with i ⟨u, v⟩ k
  have s := Finset.sum_le_card_nsmul (.range (d + 2)) (fun n => isoError (((C i).toQuot a).app (D i + n • (am i).axes.h))) _ k
  simp only [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat] at s
  specialize k 0 (by simp)
  rw [zero_smul, add_zero] at k
  exact ⟨by linarith [abs_le.1 (Ranks.abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := (am i).axes) (c := D i) ((C i).toQuot a)), mul_le_mul_of_nonneg_left s (pow_nonneg zero_le_two (d + 1))],
    by linarith [abs_le.1 (abs_len_sub_le (((C i).toQuot a).app (D i))), h.small]⟩

theorem exists_rest : ∃ Λ > 0, ∃ m > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {η a k : ℝ} {B B' D p} (am : ∀ i, IsAmple (C i).A (p i)),
    IsInner K η a 𝒰 C → Based 𝒰 C 0 0 (2 : ℕ) B' p → Based 𝒰 C 0 2⁻¹ k B D → 0 ≤ k → k + room d 2 ≤ K → (∀ᶠ i in 𝒰, D i - a • (C i).e ∈ (C i).A.nef) →
    ∀ᶠ i in 𝒰, koszulHomologyLength₃ (am i).axes ((C i).rest a) (D i) ≤ Λ * η ∧ len (((C i).rest a).obj (D i)) ≤ m := by
  have L0 := lipschitzCostConstant_pos d K; have := cost_twist_constant_pos d (K + 4)
  refine ⟨flawCostConstant d ((d + 1) * 2) * (1 + (2 ^ (d + 1) * ((d + 2) * 8) + 2) * (17 + 5 * lipschitzCostConstant d K)) + 2 ^ (d + 1) * ((d + 2) * (78 + 5 * lipschitzCostConstant d K)), by positivity,
    cost d (K + 4) + 25 + 5 * lipschitzCostConstant d K, by positivity, fun {_ 𝒰 C η a k _ _ D _} am h near b k0 large nef => ?_⟩
  have η0 := h.pos; have small := h.small; have big := le_room d 2; have d0 := d.cast_nonneg (α := ℝ)
  have im := h.zero.isImage (R := fun i => (C i).Rel) le_rfl (by simp) (by simp)
  filter_upwards [im.irregularity_nearby_polarisation_le (ε' := η) (fun B m => (m.and h.fits).mono fun _ k => k.2.flaw k.1.mono) am near b k0 large (by positivity) η0.le,
    im.len_le (b.mono le_rfl (by push_cast at big; linarith)), h.koszulHomologyLength_interior_rest_le am near b (by linarith) nef] with i u v e
  refine ⟨by linarith only [u, e, koszulHomologyLength_nonneg₂ (𝔸 := (am i).axes) (M := (C i).inner a) (c := D i)], ?_⟩
  rw [Cover.length_subquotient_eq_dim (C i).finite]
  exact (Lies.refl.between ((C i).finite _) (.of_le le_sup_right)).trans (by nlinarith only [v, small, L0])

variable {X K}

theorem IsTestCompatible.exists_fixed {Z Δ t} (h : IsTestCompatible 𝒰 C Z K Δ t) {Q : ∀ i, Deg (C i).H → Prop}
    (k : ∀ {κ : Type} {𝒱 : Ultrafilter κ} {f : κ → ι} {W}, Tendsto f 𝒱 𝒰 → (∀ j, W j ∈ (C (f j)).A.nef) → Based 𝒱 (C <| f ·) 0 0 1 (fun j => (C (f j)).e) W → ∀ᶠ j in 𝒱, Q (f j) (W j)) :
    ∃ (V : _) (W : ∀ i, Deg (C i).H) (c : ℝ), 0 ≤ V ∧ HasNorm 𝒰 (fun i => (C i).p) (KilledByDivisor (Member C Z) V) t Δ ∧ (∀ i, W i ∈ (C i).A.nef) ∧
      ∀ᶠ i in 𝒰, (W i).1 = V ∧ Dom (C i).A (c • (C i).p) (W i) ∧ Q i (W i) := by
  choose V cv pos norm c near using fun n : ℕ => h.ignores (1 / (n + 1)) (by positivity)
  have deg n i : ∃ W ∈ (C i).A.nef, IsConvex (c n • (C i).p.1 - V n) → W.1 = V n := by
    by_cases l : IsConvex (c n • (C i).p.1 - V n); swap
    · exact ⟨0, zero_mem _, l.elim⟩
    obtain ⟨z, u, v⟩ := (c n • (C i).p).2
    refine ⟨⟨V n, z, ?_, ?_⟩, cv n, fun _ => rfl⟩
    · convert (convex P).Convex.add_mem ((convex P).Convex.smul_mem one_half_pos.le (add_mem u v)) (cv n) using 1; module
    convert (convex P).Convex.add_mem v l using 1; simp
  choose W nef eq using deg
  let 𝒱 := (hyperfilter ℕ).bind fun n => 𝒰.map (Prod.mk n)
  have late {p : ℕ × ι → Prop} (e : ∀ᶠ n in atTop, ∀ᶠ i in 𝒰, p (n, i)) : ∀ᶠ j in 𝒱, p j := Nat.hyperfilter_le_atTop e
  have : ∀ᶠ n in hyperfilter ℕ, ∀ᶠ i in 𝒰, Q i (W n i) := k (𝒱 := 𝒱) (f := Prod.snd) (W := fun j => W j.1 j.2) (fun _ m => late (.of_forall fun _ => m)) (fun _ => nef ..)
    ⟨.of_forall fun _ => Cover.mem_interval_e _, .of_forall fun _ => nef .., fun θ p => late <| (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).mono fun n l =>
      (near n).mono fun i ⟨a, b⟩ => b.mono (by simpa [eq n i a] using smul_le_smul_of_nonneg_right l (C i).nonneg)⟩
  obtain ⟨n, good⟩ := this.exists
  exact ⟨V n, W n, c n, pos n, norm n, nef n, ((near n).and good).mono fun i ⟨⟨a, _⟩, g⟩ => ⟨eq n i a, .of_nef (nef n i) (by rwa [← eq n i a] at a), g⟩⟩

end FormsAsCovers.Summit.Robustness.Inner
