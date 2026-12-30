import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.Defs

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Fine
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology QuaternionForms Robustness.Inner InteriorAlongRays Set
open Grand.Limit (Divisors IsConvex)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {B B' h h' α α₀ : Degs C} {x k w a : ℝ} {N : ℕ}
  {𝒵 : ι → Set (P → ℝ)}

theorem eventually_icc {Φ : ι → ℝ → Prop} {u v : ℝ} (l : u ≤ v) (k : ∀ y : ι → ℝ, (∀ i, y i ∈ Icc u v) → ∀ᶠ i in 𝒰, Φ i (y i)) : ∀ᶠ i in 𝒰, ∀ y ∈ Icc u v, Φ i y := by
  have this (i) : ∃ y ∈ Icc u v, Φ i y → ∀ y ∈ Icc u v, Φ i y := by
    by_cases! e : ∀ y ∈ Icc u v, Φ i y
    exacts [⟨u, ⟨le_rfl, l⟩, fun _ => e⟩, e.imp fun _ => .imp_right (·.elim)]
  choose y m e using this
  exact (k y m).mono e

theorem Normed.more {t} (n : Normed 𝒰 C 𝒵 t h a) (l : ∀ i, h' i - h i ∈ (C i).A.nef) : Normed 𝒰 C 𝒵 t h' a := fun _ k => n fun i => by simpa using add_mem (k i) (l i)

theorem based_cone {y z u : ι → ℝ} {n : ℝ} (b : Based 𝒰 C x 1 k B h) (b' : Based 𝒰 C x 1 k B' h') (k0 : 0 ≤ k) (n0 : 0 ≤ n)
    (slight : Slight 𝒰 C fun i => |(α i).1 - (α₀ i).1| - x • (C i).e.1) (dom : ∀ᶠ i in 𝒰, Dom (C i).A (h i) (α i) ∧
      Dom (C i).A ((2⁻¹ : ℝ) • B i) (α₀ i) ∧ Dom (C i).A ((2⁻¹ : ℝ) • B' i) (α₀ i))
    (le : ∀ i, h' i - h i ∈ (C i).A.nef) (m : ∀ᶠ i in 𝒰, y i ∈ Icc 0 n ∧ z i ∈ Icc 0 n ∧ u i ∈ Icc 0 1 ∧ u i ≤ y i + z i ∧ w + u i / 2 ≤ y i + z i) :
    Based 𝒰 C x w ((2 * n + 1) * k + 1) (fun i => y i • B i + z i • B' i + u i • α₀ i) fun i => y i • h i + z i • h' i + u i • α i := by
  refine ⟨?_, ?_, (((b.3.both b'.3 fun _ => le_rfl).smul n0).both slight fun _ => le_rfl).mono (m.mono fun i ⟨my, mz, mu, _⟩ p => le_max_of_le_left ?_)⟩
  · filter_upwards [b.1, b'.1, dom, m] with i e f dom ⟨my, mz, mu, sum, l⟩
    have part {B} (e : (C i).InNefDegreeRange 1 k B) (dom : Dom (C i).A ((2⁻¹ : ℝ) • B) (α₀ i)) {y u : ℝ} (p : 0 ≤ u) (l : u ≤ y) : (C i).InNefDegreeRange (y - u / 2) ((y + u / 2) * k) (y • B + u • α₀ i) :=
      ⟨by convert add_mem (e.smul (x := y - u / 2) (by linarith only [p, l])).1 (dom.smul p).1 using 1; module,
        by convert add_mem (e.smul (x := y + u / 2) (by linarith only [p, l])).2 (dom.smul p).2 using 1; module⟩
    exact (((part e dom.2.1 (le_min mu.1 my.1) (min_le_right ..)).add (part f dom.2.2 (y := z i) (sub_nonneg.2 (min_le_left (u i) (y i))) (by have := mz.1; clear * - this sum; grind))).mono
      (by linarith only [l]) (by nlinarith only [my.2, mz.2, mu.2, k0])).congr
  · filter_upwards [b.2, dom, m] with i e dom ⟨_, mz, mu, l, _⟩
    convert add_mem (add_mem ((C i).A.nef.smul_mem (sub_nonneg.2 l) e) ((C i).A.nef.smul_mem mz.1 (le i))) ((C i).A.nef.smul_mem mu.1 dom.1.1) using 1; module
  have one {c n v e : ℝ} (m : c ∈ Icc 0 n) (z : 0 ≤ e) : |c * v| ≤ n * (max (|v| - e) 0 + e) := by
    rw [abs_mul, abs_of_nonneg m.1]; exact mul_le_mul m.2 (sub_le_iff_le_add.1 (le_max_left ..)) (abs_nonneg _) (m.1.trans m.2)
  have e0 := le_max_right (x * (C i).e.1 p) 0
  have a₁ := abs_le.1 (one (v := (h i).1 p - (B i).1 p) my (mul_nonneg k0 e0))
  have a₂ := abs_le.1 (one (v := (h' i).1 p - (B' i).1 p) mz (mul_nonneg k0 e0))
  have a₃ := abs_le.1 (one (v := (α i).1 p - (α₀ i).1 p) mu e0)
  have a₄ := max_le_max_right 0 (sub_le_sub_left (le_max_left (x * (C i).e.1 p) 0) |(α i).1 p - (α₀ i).1 p|)
  refine le_trans ?_ (add_le_add_left (le_max_left ..) _)
  simp only [posPart_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.sup_apply, Pi.abs_apply, Pi.zero_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul]
  rw [sub_le_iff_le_add, abs_le]
  constructor <;> linarith only [a₁, a₂, a₃, a₄, mul_nonneg k0 e0]

theorem dom_zero (b : Based 𝒰 C x 1 k B h) (b' : Based 𝒰 C x 1 k B' h') :
    ∀ᶠ i in 𝒰, Dom (C i).A (h i) 0 ∧ Dom (C i).A ((2⁻¹ : ℝ) • B i) 0 ∧ Dom (C i).A ((2⁻¹ : ℝ) • B' i) 0 := (b.2.and (b.1.and b'.1)).mono fun i k =>
  ⟨.zero k.1, .zero ((C i).A.nef.smul_mem (inv_pos.2 two_pos).le k.2.1.nef), .zero ((C i).A.nef.smul_mem (inv_pos.2 two_pos).le k.2.2.nef)⟩

theorem slight_zero (edge : Slight 𝒰 C fun i => -(C i).e.1) (p : 0 ≤ x) : Slight 𝒰 C fun i => |((0 : Degs C) i).1 - ((0 : Degs C) i).1| - x • (C i).e.1 :=
  (edge.smul p).le fun _ _ => by simp

theorem eventually_even {M : ∀ i, (C i).Mod} {η m} (b : Based 𝒰 C x 1 k B h) (b' : Based 𝒰 C x 1 k B' h') (k0 : 0 ≤ k) (x0 : 0 ≤ x) (edge : Slight 𝒰 C fun i => -(C i).e.1)
    (slight : Slight 𝒰 C fun i => |(α i).1 - (α₀ i).1| - x • (C i).e.1) (dom : ∀ᶠ i in 𝒰, Dom (C i).A (h i) (α i) ∧
      Dom (C i).A ((2⁻¹ : ℝ) • B i) (α₀ i) ∧ Dom (C i).A ((2⁻¹ : ℝ) • B' i) (α₀ i))
    (le : ∀ i, h' i - h i ∈ (C i).A.nef) (reg : ∀ {B B' p} {y z u : ι → ℝ} (am : ∀ i, IsAmple (C i).A ((p : Degs C) i)), letI D i := y i • h i + z i • h' i + u i • α i
      Based 𝒰 C x 0 ((2 * 1 + 1) * k + 1) B' p → Based 𝒰 C x 2⁻¹ ((2 * N + 1) * k + 1) B D → (∀ᶠ i in 𝒰, (0 ≤ z i ∧ 1 ≤ y i + z i) ∧ u i ∈ Icc 0 1) →
        ∀ᶠ i in 𝒰, Ranks.koszulHomologyLength₃ (am i).axes (M i) (D i) ≤ η ∧ len ((M i).obj (D i)) ≤ m) : ∀ᶠ i in 𝒰, IsEven (C i) N (h i) (h' i) (α i) η m (M i) := by
  classical
  refine eventually_icc N.cast_nonneg fun y my => eventually_icc N.cast_nonneg fun z mz => Ultrafilter.eventually_imp.2 fun one => eventually_icc zero_le_one fun u mu =>
    eventually_icc zero_le_one fun y' my' => eventually_icc zero_le_one fun z' mz' => ?_
  obtain am | no := 𝒰.em fun i => IsAmple (C i).A (y' i • h i + z' i • h' i)
  swap; exact no.mono fun _ n k => (n k).elim
  obtain ⟨p, all, eq⟩ : ∃ p : Degs C, (∀ i, IsAmple (C i).A (p i)) ∧ ∀ᶠ i in 𝒰, y' i • h i + z' i • h' i = p i :=
    ⟨fun i => if IsAmple (C i).A (y' i • h i + z' i • h' i) then y' i • h i + z' i • h' i else (C i).p, fun i => by dsimp only; split; assumption; exact (C i).ample,
      am.mono fun _ k => (ite_eq_left k).symm⟩
  have c := based_cone (y := y') (z := z') (u := 0) (w := 0) b b' k0 zero_le_one (slight_zero edge x0) (dom_zero b b') le
    (.of_forall fun i => ⟨my' i, mz' i, by simpa using add_nonneg (my' i).1 (mz' i).1⟩)
  simp only [Pi.zero_apply, zero_smul, add_zero] at c
  filter_upwards [eq, reg (y := y) (z := z) (u := u) all ⟨c.1, .of_forall (all · |>.nef), c.3.mono (eq.mono fun i e => by rw [e]; exact le_posPart _)⟩
    (based_cone b b' k0 N.cast_nonneg slight dom le (one.mono fun i l => ⟨my i, mz i, mu i, (mu i).2.trans l, by linarith only [l, (mu i).2]⟩))
    (one.mono fun i l => ⟨⟨(mz i).1, l⟩, mu i⟩)] with i e k
  rw [e]; exact fun _ => k

theorem Ignores.exists_fixed {t K Δ} (h : Ignores 𝒰 C 𝒵 t K Δ) {Q : ∀ i, Deg (C i).H → Prop} (k : ∀ {κ : Type} {𝒱 : Ultrafilter κ} {f : κ → ι} {W}, Tendsto f 𝒱 𝒰 →
    (∀ j, W j ∈ (C (f j)).A.nef) → Based 𝒱 (C <| f ·) 0 0 1 (fun j => (C (f j)).e) W → ∀ᶠ j in 𝒱, Q (f j) (W j)) : ∃ W : Degs C, (∀ i, W i ∈ (C i).A.nef ∧ 0 ≤ (W i).1) ∧
      (∀ a > (0 : ℝ), K * a ≤ 1 → Deep X 𝒰 t (fun i => insert (a • W i).1 (𝒵 i)) (fun i => (C i).p + W i) Δ) ∧ IsFixed 𝒰 C (fun i => (C i).p + W i) ∧ ∀ᶠ i in 𝒰, Q i (W i) := by
  choose W nef norm c good using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have key : ∀ᶠ n in hyperfilter ℕ, ∀ᶠ i in 𝒰, Q i (W n i) := k (𝒱 := (hyperfilter ℕ).bind fun n => 𝒰.map (n, ·)) (f := Prod.snd) (W := fun j => W j.1 j.2)
    (fun _ m => Eventually.of_forall (f := (hyperfilter ℕ).1) fun _ => m) (fun _ => (nef ..).1)
    (based_of_slight (.of_forall fun _ => (C _).mem_interval_e) (.of_forall fun _ => (nef ..).1) le_rfl zero_le_one fun θ z =>
      Eventually.mono (f := (hyperfilter ℕ).1) (Nat.hyperfilter_le_atTop ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const z)) fun n l =>
        (good n).mono fun i e => e.2.mono (sub_le_sub (smul_le_smul_of_nonneg_right l (C i).nonneg) (by simp)))
  obtain ⟨n, q⟩ := key.exists
  exact ⟨W n, nef n, norm n, ⟨fun i => (C i).ample.add (nef n i).1, 1 + c n, (good n).mono fun i e => ((Dom.refl (C i).ample.nef).add e.1).congr⟩, q⟩

theorem isFixed_p : IsFixed 𝒰 C fun i => (C i).p := ⟨(C · |>.ample), 1, .of_forall fun i => (C i).mem_interval_p.dom zero_le_one⟩

theorem IsEven.len {C : Inner.Cover X} {h h' α η m M} (e : IsEven C N h h' α η m M) (am : IsAmple C.A h) {n} (i : n ∈ Finset.Icc 1 N) :
    len (M.obj (n • h)) ≤ m ∧ len (M.obj (n • h + α)) ≤ m := by
  have k (w m) := (e n ⟨n.cast_nonneg, mod_cast (Finset.mem_Icc.1 i).2⟩ 0 (by simp) (by simpa using (Finset.mem_Icc.1 i).1) w m 1 (by simp) 0 (by simp) (by simpa)).2
  exact ⟨le_of_eq_of_le (congrArg (RamanujanBound.len <| M.obj ·) (by module)) (k 0 (by simp)), le_of_eq_of_le (congrArg (RamanujanBound.len <| M.obj ·) (by module)) (k 1 (by simp))⟩

def Stays {C : Inner.Cover X} (ε : ℝ) (A : Sub (C.Y.all.deg C.H) C.φ) (D β : Deg C.H) : Prop := Lies ε (A.row D) (A.row (D + β)) ∧ Lies ε (A.row (D + β)) (A.row D)

theorem rank_stays {σ : (∀ i, (C i).Mod) → ℝ} {ε : ℝ} {am : ∀ i, IsAmple (C i).A (h i)} {R : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ} (r : Ranks.IsRank 𝒰 (L := fun i => (C i).stage ∅ (am i)) N σ)
    (b : Inner.Bounded N 𝒰 h fun i => (C i).Γ.sp (R i)) (k : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, Stays ε (C i).Γ (n • h i) (α i) ∧ Stays ε (R i) (n • h i) (α i)) :
    |σ (fun i => ((C i).Γ.sp (R i)).twist (α i)) - σ fun i => (C i).Γ.sp (R i)| ≤ 4 * N ^ 2 * ε := by
  have fin (i) : ((C i).Γ ⊔ shift (C i).Γ (α i)).IsFinite := (C i).finite.sup fun _ => (C i).finite _
  have key (i) {A S} (f : Sub.IsFinite A) (x : A ≤ (C i).Γ ⊔ shift (C i).Γ (α i)) (y : S ≤ R i ⊔ shift (R i) (α i)) :=
    (Cover.exists_incl (fin i) x y).imp fun u e D (p : Lies (0 + ε) (((C i).Γ ⊔ shift (C i).Γ (α i)).row D) (A.row D))
      (q : Lies (0 + ε) ((R i ⊔ shift (R i) (α i)).row D) (S.row D)) => show isoError (u.app D) ≤ 2 * ε by
        rw [isoError_eq, e, Cover.length_subquotient_eq_dim f, Cover.length_subquotient_eq_dim (fin i)]
        linarith only [p.between (f D) (.refl (U := (R i ⊔ shift (R i) (α i)).row D)), Lies.refl.between (f D) q]
  choose u x using fun i => key i (C i).finite le_sup_left le_sup_left
  choose v y using fun i => key i (A := shift (C i).Γ (α i)) (fun _ => (C i).finite _) le_sup_right le_sup_right
  have e (i) := (nonempty_shift (C i).finite (R i) (α i)).some
  have l := k.mono fun i k n m => x i (n • h i) (by simpa only [sup_idem] using! Lies.refl.sup (U := (C i).Γ.row (n • h i)) (k n m).1.2)
    (by simpa only [sup_idem] using! Lies.refl.sup (U := (R i).row (n • h i)) (k n m).2.2)
  have l' : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError (((e i).inv ≫ v i).app (n • h i)) ≤ 2 * ε := k.mono fun i k n m =>
    (isoError_iso_comp ((GrMod.eval _ _ (n • h i)).mapIso (e i)).inv ((v i).app _)).trans_le (y i (n • h i)
      (by simpa only [sup_idem, add_comm ε] using! (k n m).1.1.sup (.refl (U := (C i).Γ.row (n • h i + α i))))
      (by simpa only [sup_idem, add_comm ε] using! (k n m).2.1.sup (.refl (U := (R i).row (n • h i + α i)))))
  have one := abs_le.1 (rank_map r u l b)
  have two := abs_le.1 (rank_map r (fun i => (e i).inv ≫ v i) l' ((bounded_iff _ l').2 ((bounded_iff u l).1 b)))
  rw [abs_le]; constructor <;> linarith only [one, two]

theorem stays_rest {K η} {D W : Degs C} (s : IsInner K η a 𝒰 C) (b : Based 𝒰 C 0 1 K B D) (e : Based 𝒰 C 0 0 1 (C · |>.e) W) (l : ∀ i, D i - (C i).p ∈ (C i).A.nef) :
    ∀ᶠ i in 𝒰, letI β := (8⁻¹ : ℝ) • W i + -((8⁻¹ : ℝ) • (C i).e)
      Stays (24 * η) (C i).Γ (D i) β ∧ Stays (24 * η) ((C i).Γ.twist (a • (C i).e) ⊓ (C i).Γ ⊔ (C i).Rel) (D i) β := by
  have nef {y : ℝ} (z : 0 ≤ y) (u : y ≤ 1) (i) : D i - y • (C i).e ∈ (C i).A.nef := by simpa using add_mem (l i) (((C i).mem_interval_p.back z).nef (sub_nonneg.2 u))
  have key {y : ℝ} (z : 0 ≤ y) (u : y ≤ 8⁻¹) : ∀ᶠ i in 𝒰, ∀ A ∈ [(C i).Γ, (C i).Rel], Stays (4 * η + 4 * η) A (D i - y • (C i).e) ((8⁻¹ : ℝ) • W i + -((8⁻¹ : ℝ) • (C i).e)) := by
    have x : Based 𝒰 C 0 4⁻¹ (K + 3) (fun i => B i - y • (C i).e) fun i => D i - y • (C i).e :=
      ⟨b.1.mono fun _ w => (w.back z).mono (by linarith only [u]) (by simp), .of_forall (nef z (u.trans (by norm_num))), b.3.le fun _ _ => by simp⟩
    refine ((s.same x).and (s.same (D := fun i => D i - y • (C i).e + ((8⁻¹ : ℝ) • W i + -((8⁻¹ : ℝ) • (C i).e))) ⟨x.1, e.2.mono fun i w => ?_, (b.3.add e.3).le fun _ _ => ?_⟩)).mono
      fun _ k A m => ⟨(k.1 A m).2.trans (k.2 A m).1, (k.2 A m).2.trans (k.1 A m).1⟩
    · convert add_mem (nef (y := y + 8⁻¹) (by positivity) (by linarith only [u]) i) ((C i).A.nef.smul_mem (show (0 : ℝ) ≤ 8⁻¹ by simp) w) using 1; module
    · simp only [zero_smul, posPart_zero, smul_zero, sub_zero]; dsimp; clear * -; grind
  filter_upwards [key le_rfl (by simp), key s.nonneg (s.le.trans s.small)] with i u v
  simp only [List.forall_mem_cons, zero_smul, sub_zero, Stays, sub_add_eq_add_sub] at u v
  have := s.pos
  exact ⟨⟨u.1.1.mono, u.1.2.mono⟩, ((v.1.1.inf u.1.1).sup u.2.1.1).mono, ((v.1.2.inf u.1.2).sup u.2.1.2).mono⟩

variable (X) [NeZero d] (N)

open Hodge in
open Ranks (koszulHomologyLength₃ koszulHomologyLength_nonneg₂) in
theorem exists_rest' (K : ℕ) : ∃ Λ > 0, ∃ m > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Cover X} {η a k : ℝ} {B B' D p} (am : ∀ i, IsAmple (C i).A (p i)),
    IsInner K η a 𝒰 C → Based 𝒰 C 0 0 (7 : ℕ) B' p → Based 𝒰 C 0 2⁻¹ k B D → 0 ≤ k → k + room d 7 ≤ K → (∀ᶠ i in 𝒰, D i - a • (C i).e ∈ (C i).A.nef) →
    ∀ᶠ i in 𝒰, koszulHomologyLength₃ (am i).axes ((C i).rest a) (D i) ≤ Λ * η ∧ len (((C i).rest a).obj (D i)) ≤ m := by
  have L0 := lipschitzCostConstant_pos d K; have := cost_twist_constant_pos d (K + 4)
  refine ⟨flawCostConstant d ((d + 1) * 7) * (1 + (2 ^ (d + 1) * ((d + 2) * 8) + 2) * (17 + 5 * lipschitzCostConstant d K)) + 2 ^ (d + 1) * ((d + 2) * (78 + 5 * lipschitzCostConstant d K)), by positivity,
    cost d (K + 4) + 25 + 5 * lipschitzCostConstant d K, by positivity, fun {_ 𝒰 C η a k _ _ D _} am h near b k0 large nef => ?_⟩
  have η0 := h.pos; have small := h.small; have big := le_room d 7; have d0 := d.cast_nonneg (α := ℝ)
  have im := h.zero.isImage (R := fun i => (C i).Rel) le_rfl (by simp) (by simp)
  filter_upwards [im.irregularity_nearby_polarisation_le (ε' := η) (fun B m => (m.and h.fits).mono fun _ k => k.2.flaw k.1.mono) am near b k0 large (by positivity) η0.le,
    im.len_le (b.mono le_rfl (by push_cast at big; linarith)), h.koszulHomologyLength_interior_rest_le am near b (by linarith) nef] with i u v e
  refine ⟨by linarith only [u, e, koszulHomologyLength_nonneg₂ (𝔸 := (am i).axes) (M := (C i).inner a) (c := D i)], ?_⟩
  rw [Cover.length_subquotient_eq_dim (C i).finite]
  exact (Lies.refl.between ((C i).finite _) (.of_le le_sup_right)).trans (by nlinarith only [v, small, L0])

set_option maxHeartbeats 800000 in
theorem exists_same (N0 : 0 < N) : ∀ᶠ K : ℕ in atTop, ∃ Λ > 0, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {𝒵 t σ} {η a : ℝ}, IsInner K η a 𝒰 C → 0 < a → K * a ≤ 1 →
    AreRanks 𝒰 C 𝒵 N σ → Suits 𝒰 C 𝒵 N t (C · |>.p) → Ignores 𝒰 C 𝒵 t K η → Inner.Bounded N 𝒰 (fun i => (C i).p) (fun i => (C i).quot a) →
    |σ (C · |>.p) t (fun i => (C i).quot a) - σ (C · |>.p) t fun i => (C i).Γ.sp (C i).Rel| ≤ Λ * η := by
  filter_upwards [eventually_ge_atTop (2 * N * 2 + 5 + room d 7)] with K large
  replace large : (2 * N * 2 + 5 + room d 7 : ℝ) ≤ K := mod_cast large
  obtain ⟨Λ, Λ0, m, _, rest⟩ := exists_rest' X K
  have := lipschitzCostConstant_pos d K; have r0 := (room d 7).cast_nonneg (α := ℝ); have N1 : (1 : ℝ) ≤ N := mod_cast N0
  refine ⟨N * (N * (78 + 5 * lipschitzCostConstant d K)) + 2 * N * (Λ + 8) + N * m + 192 * N ^ 2, by positivity, fun {_ 𝒰 C 𝒵 t σ η a} h a0 narrow r norm ignores bounded => ?_⟩
  have η0 := h.pos; have η1 : η ≤ 1 := by linarith only [h.small]
  have a1 := h.le.trans η1
  have back (i) : Dom (C i).A ((2⁻¹ : ℝ) • (C i).p) (-((8⁻¹ : ℝ) • ((C i).p + (C i).e))) :=
    (((((C i).mem_interval_p.add (C i).mem_interval_e).smul (x := 8⁻¹) (by simp)).mono (w' := 0) (by norm_num) (by norm_num)).dom le_rfl).neg
  obtain ⟨W, nef, edge, fixed, good⟩ := ignores.exists_fixed (Q := fun i W => letI E u v α := IsEven (C i) N u v α ((Λ + 8) * η) m ((C i).rest a)
      (∀ n ∈ Finset.Icc 1 N, letI β := (8⁻¹ : ℝ) • W + -((8⁻¹ : ℝ) • (C i).e)
        letI S D := Stays (24 * η) (C i).Γ D β ∧ Stays (24 * η) ((C i).Γ.twist (a • (C i).e) ⊓ (C i).Γ ⊔ (C i).Rel) D β
        S (n • (C i).p) ∧ S (n • ((C i).p + W))) ∧ E (C i).p ((C i).p + W) (-((8⁻¹ : ℝ) • ((C i).p + (C i).e))) ∧ E ((C i).p + W) ((C i).p + W) 0 ∧
        ∀ y ∈ Icc (1 : ℝ) N, Lies (4 * η + 4 * η) ((C i).Γ.row (y • ((C i).p + W) - a • W)) ((C i).Γ.row (y • ((C i).p + W) - a • (C i).e))) fun {_ 𝒱 f W} lim nef b => by
    replace h := h.comp lim
    have b₁ : Based 𝒱 (C <| f ·) 0 1 2 _ _ := Based.polar.mono le_rfl one_le_two
    have b₂ : Based 𝒱 (C <| f ·) 0 1 2 _ _ := (Based.polar.add b).mono (by simp) (by norm_num)
    have even {B B' u v α} (x : Based 𝒱 (C <| f ·) 0 1 2 B u) (y : Based 𝒱 (C <| f ·) 0 1 2 B' v) (l : ∀ i, u i - (C (f i)).p ∈ (C (f i)).A.nef) (le)
        (dom : ∀ i, Dom (C (f i)).A ((2⁻¹ : ℝ) • (C (f i)).p) ((α : Degs (C <| f ·)) i)) (low : ∀ i, B i - (C (f i)).p ∈ (C (f i)).A.nef ∧ B' i - B i ∈ (C (f i)).A.nef) :=
      eventually_even (N := N) (α := α) (α₀ := α) (M := fun i => (C (f i)).rest a) (η := (Λ + 8) * η) (m := m) x y zero_le_two le_rfl h.edge (.of_nonpos (by simp))
        (.of_forall fun i => ⟨((dom i).of_le (y := 1) (C _).ample.nef (by norm_num)).mono (by simpa using l i), (dom i).more (C _).ample.nef (low i).1 (by simp) le_rfl,
          (dom i).more (C _).ample.nef (by simpa using add_mem (low i).2 (low i).1) (by simp) le_rfl⟩) le
        fun {_ _ _ y z w} am p q k => (rest am h (p.mono le_rfl (by norm_num)) q (by positivity) (by linarith only [large]) (k.mono fun i ⟨k, mw⟩ => by
          have rest : a ≤ y i + z i - w i * 2⁻¹ := by linarith only [k.2, mw.2, h.le, h.small]
          convert add_mem (add_mem ((C (f i)).A.nef.smul_mem k.1 (le i)) ((C (f i)).A.nef.smul_mem (zero_le_one.trans k.2) (l i)))
            (add_mem ((((C (f i)).mem_interval_p.smul (a0.le.trans rest)).back a0.le).nef (by linarith only [rest])) ((dom i).smul mw.1).1) using 1
          module)).mono fun _ => .imp_left (·.trans (by linarith only [η0]))
    refine ((Finset.eventually_all _).2 fun n m => ?_).and ((even b₁ b₂ (by simp) (by simpa using nef) (fun _ => back _) fun i => by simpa using (C _).e_nef).and
      ((even (α := 0) b₂ b₂ (by simpa using nef) (by simp) (fun i => .zero ((C _).ample.smul (by simp)).nef) fun i => by simpa using (C _).e_nef).and (eventually_icc N1 fun y my => ?_)))
    · obtain ⟨n₁, n₂⟩ : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ N := by exact_mod_cast Finset.mem_Icc.1 m
      have key {B u} (x : Based 𝒱 (C <| f ·) 0 1 2 B u) (l : ∀ i, u i - (C (f i)).p ∈ (C (f i)).A.nef) :=
        stays_rest h ((x.nsmul n).mono (by linarith only [n₁]) (by linarith only [n₂, large, r0, N1])) b fun i => by
          convert add_mem (nsmul_mem (l i) n) ((C (f i)).A.nef.smul_mem (sub_nonneg.2 n₁) (C _).ample.nef) using 1; rw [Pi.smul_apply]; module
      exact (key b₁ (by simp)).and (key b₂ (by simpa using nef))
    have cone (u : ℝ) (z : u ∈ Icc 0 1) := based_cone (y := fun _ => u) (z := (y · - u)) (u := 0) (w := 2⁻¹) b₁ b₂ zero_le_two N.cast_nonneg (slight_zero h.edge le_rfl)
      (dom_zero b₁ b₂) (by simpa using nef) (.of_forall fun i => by have := my i; simp only [mem_Icc, Pi.zero_apply] at this z ⊢; clear * - this z; grind)
    have x := cone a ⟨a0.le, a1⟩
    have x' : Based 𝒱 (C <| f ·) 0 2⁻¹ ((2 * N + 1) * 2 + 1) _ fun i => y i • ((C (f i)).p + W i) - a • (C (f i)).e := ⟨x.1, .of_forall fun i => by
      convert add_mem ((((C (f i)).mem_interval_p.smul (zero_le_one.trans (my i).1)).back a0.le).nef (by linarith only [(my i).1, a1]))
        ((C (f i)).A.nef.smul_mem (zero_le_one.trans (my i).1) (nef i)) using 1; module,
      (cone 0 (by simp)).3.le fun i p => by dsimp; exact sub_le_sub_right (le_of_eq (congrArg abs (by ring))) _⟩
    filter_upwards [h.same (x.mono (by norm_num) (by linarith only [large, r0])), h.same (x'.mono (by norm_num) (by linarith only [large, r0]))] with i u v
    convert (u _ (.head _)).2.trans (v _ (.head _)).1 using 2
    simp only [Pi.add_apply, Pi.zero_apply]; module
  have b : Inner.Bounded N 𝒰 (fun i => (C i).p) fun i => (C i).rest a := ⟨m, good.mono fun i s _ m => (s.2.1.len (C i).ample m).1⟩
  have range {n : ℕ} (m : n ∈ Finset.Icc 1 N) : (1 : ℝ) ≤ n ∧ (n : ℝ) ≤ N := mod_cast Finset.mem_Icc.1 m
  have near : ∀ᶠ i in 𝒰, ∀ n ∈ Finset.Icc 1 N, isoError (((C i).split a).app (n • (C i).p)) ≤ (78 + 5 * lipschitzCostConstant d K) * η := (Finset.eventually_all _).2 fun n m => by
    obtain ⟨_, _⟩ := range m
    have e : Based 𝒰 C 0 2⁻¹ K (fun i => n • (C i).p) fun i => n • (C i).p := ((Based.polar (𝒰 := 𝒰) (C := C) (x := 0)).nsmul n).mono
    filter_upwards [h.split_le e (e.1.mono fun _ m => (m.back a0.le).nef (by linarith [h.le, h.small]))] with i l
    exact le_of_add_le_of_nonneg_left l (isoError_nonneg _)
  have one := rank_map (r.rank isFixed_p norm) (fun i => (C i).split a) near ⟨_, h.fits.mono fun i f n m => by
    obtain ⟨_, _⟩ := range m
    exact (Cover.length_subquotient_eq_dim (C i).finite).trans_le (Cover.image_zero.ge.trans (f.le ((C i).mem_interval_p.smul n.cast_nonneg).mono.congr))⟩
  rw [(r.rank isFixed_p norm).sum bounded.isFit_of_bounded b.isFit_of_bounded] at one
  have more (i) : (C i).p + W i - (C i).p ∈ (C i).A.nef := by simpa using (nef i).1
  have two := r.rays (R := fun i => (C i).Γ.twist (a • (C i).e) ⊓ (C i).Γ ⊔ (C i).Rel) (fun _ => le_sup_right) isFixed_p fixed more norm
    (show 0 < (Λ + 8) * η by positivity) (good.mono fun i k => ⟨back i, k.2.1⟩)
  rw [show (fun i => ((C i).rest a).twist ((8⁻¹ : ℝ) • ((C i).p + W i) + -((8⁻¹ : ℝ) • ((C i).p + (C i).e)))) =
    fun i => ((C i).rest a).twist ((8⁻¹ : ℝ) • W i + -((8⁻¹ : ℝ) • (C i).e)) from funext fun _ => congrArg _ (by module)] at two
  have four := abs_le.1 (rank_stays (r.rank isFixed_p norm) b (good.mono fun _ k n m => (k.1 n m).1))
  have five := abs_le.1 (rank_stays (r.rank fixed (norm.more more)) ⟨m, good.mono fun i s _ m => (s.2.2.1.len (fixed.1 i) m).1⟩ (good.mono fun _ k n m => (k.1 n m).2))
  have three := r.edge (W := (a • W ·)) (R := fun i => (C i).Γ.twist (a • (C i).e) ⊓ (C i).Γ ⊔ (C i).Rel) (fun _ => le_sup_right)
    fixed (norm.more fun i => by simpa using (nef i).1) (edge a a0 narrow) (show 0 < (Λ + 8) * η by positivity) ⟨η0.le, η1⟩ (good.mono fun i k =>
    have p : 0 ≤ (a • W i).1 := smul_nonneg a0.le (nef i).2
    ⟨p, (C i).A.nef.smul_mem a0.le (nef i).1, .of_le (fixed.1 i).nef ((Dom.of_nef (nef i).1 (by simpa using (C i).ample.nef)).smul a0.le)
      (by rw [← mul_one (_ : ℝ)⁻¹, le_inv_mul_iff₀ (by positivity)]; nlinarith only [narrow, large, r0, N1, a0]), k.2.2.1, fun y m => .mono
      ⟨(k.2.2.2 y m).1, (Rk.anti_right (le_sup_of_le_left (inf_le_inf_left _ ((C i).row_mono _ (D := y • ((C i).p + W i) - a • W i) (sub_le_self _ p))))).trans
        ((Rk.inf_self ..).trans_le (k.2.2.2 y m).2)⟩ (by nlinarith only [Λ0, η0])⟩)
  rw [abs_le] at one two three ⊢
  constructor <;> linarith only [one, two, three, four, five]

end FormsAsCovers.Summit.Robustness.Fine
