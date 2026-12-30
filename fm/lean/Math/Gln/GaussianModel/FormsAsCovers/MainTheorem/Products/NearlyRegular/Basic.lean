import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.TameSheafPolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.PolynomialLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PowerFamilies

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter FormsAsCovers.Summit.Transport
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)
open Spans (Slide)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c e g h : Deg H} {δ : ℝ}
  {n : ℕ} {z : Fin n → Subring.center (Y.all.Alg H)} {A Z : GradedSubmodules M} {Γ : Set (Deg H)}

theorem _root_.FormsAsCovers.Summit.Transport.IsAmple.cv (am : IsAmple (Y.all.rich H) h) : IsConvex h.1 := am.nef
theorem _root_.FormsAsCovers.Summit.Transport.Dom.plus (m : Dom (Y.all.rich H) h a) : IsConvex (h + a).1 := m.1
theorem _root_.FormsAsCovers.Summit.Transport.Dom.minus (m : Dom (Y.all.rich H) h a) : IsConvex (h - a).1 := m.2

theorem convex_of (p : IsConvex a.1) (e : g = a := by module) : IsConvex g.1 := e ▸ p

theorem convex_add (p : IsConvex a.1) (q : IsConvex c.1) (e : g = a + c := by module) : IsConvex g.1 := e ▸ Divisors.add_mem p q

theorem convex_smul (p : IsConvex a.1) {t : ℝ} (l : 0 ≤ t) : IsConvex (t • a).1 := Divisors.smul_mem l p

theorem convex_nsmul (p : IsConvex a.1) (n : ℕ) : IsConvex (n • a).1 := Nat.cast_smul_eq_nsmul ℝ n a ▸ convex_smul p n.cast_nonneg

theorem fault_eq [HasLengths M] : fault z e M = submoduleKoszulLength z e (⊤ : GradedSubmodules M) := funext fun a => by
  have := ex_pi (K := Y.C) (V := fun T : Finset (Fin n) => M.obj (a + #T • e)) (fun _ => ⊤) fun _ => ⊥
  rw [Submodule.pi_univ_bot, Submodule.pi_top] at this
  rw [submoduleKoszulLength, homol, show chains (k := n) e (⊤ : GradedSubmodules M) 0 a = ⊤ from chains_zero.trans (Submodule.pi_top _), Submodule.map_top, dm, this]; rfl

theorem fault_mod [HasLengths M] (m : ∀ j, (z j).1 ∈ Y.all.deg H e) : fault z e (GradedSubmodules.mod Z) = submoduleKoszulLength z e Z := fault_eq.trans (submoduleKoszulLength_top_mod m)

theorem isNear_iff [HasLengths M] : IsNear (GradedSubmodules.mod Z) h Γ δ ↔ ∀ (𝔸 : Axes (Y.all.deg H) d) [Same (Y.all.axes H) 𝔸], 𝔸.h = h → ∀ a ∈ Γ, submoduleKoszulLength 𝔸.cen h Z a ≤ δ :=
  forall₃_congr fun 𝔸 _ e => by rw [fault_mod (z := 𝔸.cen) (e ▸ 𝔸.mem)]

theorem fault_step (fin : ∀ a, elen (M.obj a) ≠ ⊤) (m : ∀ j, (z j).1 ∈ Y.all.deg H e) (l : A ≤ Z) (a) :
    |fault z e (GradedSubmodules.mod Z) a - fault z e (GradedSubmodules.step A Z) a| ≤ fault z e (GradedSubmodules.mod A) a ∧ fault z e (GradedSubmodules.mod A) a ≤ fault z e (GradedSubmodules.mod Z) a + fault z e (GradedSubmodules.step A Z) a := by
  have : HasLengths M := fun a => ⟨fin a⟩
  have := submoduleKoszulLength_map_two_of_three m (GradedSubmodules.proj A) Z a
  rw [show pre (GradedSubmodules.proj A) ⊥ = A from GradedSubmodules.ext fun _ => Submodule.ker_mkQ _, inf_of_le_right l] at this
  rw [fault_mod m, fault_mod m, fault_mod m, abs_le]; exact ⟨⟨by linarith, by linarith⟩, this.2.1⟩

theorem isSheaf_of (E : Y.Sheaf H) : IsSheaf E.M := ⟨E.plain, E.regular, fun _ p => (eventually_mem_nhdsWithin.and (E.eventually_kernels
  (a := (convex P).polar H) (v := (convex P).polar H) H.2 H.2 p)).exists⟩

instance (E : Y.Sheaf H) : HasLengths E.M := fun a => ⟨E.finite a⟩

namespace IsSheaf

variable (s : IsSheaf M)
include s

theorem lengths : HasLengths M := fun a => ⟨(s.plain.isOver a).finite⟩

abbrev toSheaf : Y.Sheaf H := ⟨M, s.plain, s.regular, s.regular.thick (s.plain.isOver · |>.finite) s.thick⟩

theorem submoduleKoszulLength_top_eq_zero (𝔸 : Axes (Y.all.deg H) d) [same : Same (Y.all.axes H) 𝔸] (p : IsConvex 𝔸.h.1) (q : IsConvex a.1) : submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a = 0 := by
  have := s.lengths
  rw [← tail_zero (z := 𝔸.cen) 𝔸.mem, tail, show chains (k := d + 1) 𝔸.h (⊤ : GradedSubmodules M) 0 a = ⊤ from chains_zero.trans (Submodule.pi_top _), Submodule.map_top, top_inf_eq]
  exact Rk.real_eq_zero (Whole.exact_of_noZero (z := 𝔸.cen) 𝔸.mem (Δ := {a : Deg H | IsConvex a.1}) same.left
    (fun _ m n => ⟨convex_add m (convex_nsmul p n) rfl, convex_add m (convex_nsmul (a := (Y.all.axes H).h) H.2 n) rfl⟩) s.regular q).linearMap_ker_eq.le

theorem isNear_quot (am : IsAmple (Y.all.rich H) h) (l : ∀ a ∈ Γ, IsConvex a.1) : IsNear (GradedSubmodules.quot Z) h Γ δ ↔ IsNear (GradedSubmodules.mod Z) h Γ δ := by
  have := s.lengths
  rw [isNear_iff]
  refine forall₅_congr fun 𝔸 _ e a m => ?_
  subst e
  have := submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (GradedSubmodules.proj Z) ⊤ a
  rw [show pre (GradedSubmodules.proj Z) ⊥ = Z from GradedSubmodules.ext fun _ => Submodule.ker_mkQ _, top_inf_eq, s.submoduleKoszulLength_top_eq_zero 𝔸 am.nef (l a m),
    show GradedSubmodules.map (GradedSubmodules.proj Z) ⊤ = ⊤ from GradedSubmodules.ext fun _ => (Submodule.map_top _).trans (Submodule.range_mkQ _)] at this
  rw [fault_eq]; constructor <;> intro <;> linarith

theorem isPair (am : IsAmple (Y.all.rich H) h) (l : ∀ a ∈ Γ, IsConvex a.1) : IsPair (⊥ : GradedSubmodules M) ⊤ h Γ 0 :=
  have := s.lengths
  ⟨bot_le, isNear_iff.2 (by simp), isNear_iff.2 fun 𝔸 _ e a m => by subst e; exact (s.submoduleKoszulLength_top_eq_zero 𝔸 am.nef (l a m)).le⟩

theorem dim_le (p : IsConvex a.1) (am : IsAmple (Y.all.rich H) h) : dim M a ≤ (d + 1) * dim M (a + h) := by
  have := s.lengths
  have k := socle_le (z := am.axes.cen) am.axes.mem (⊤ : GradedSubmodules M) a
  rw [s.submoduleKoszulLength_top_eq_zero am.axes am.nef p, GradedSubmodules.top_apply, top_inf_eq] at k
  exact (ex_triangle (⊤ : Submodule Y.Cᵐᵒᵖ (M.obj a)) _ ⊥).trans ((add_le_of_nonpos_right k).trans ((ex_iInf_le ..).trans
    ((sum_le_card_nsmul _ _ (dim M (a + h)) fun j _ => ex_comap_le (M.act a (a + h) _).hom ⊤ ⊥).trans (by simp))))

end IsSheaf

theorem eventually_isNear (d m : ℕ) : ∀ᶠ C : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {h a : Deg H}
    {ι : Type} [Fintype ι] {k : ι → ℕ} {e : ι → Deg H} (z : ∀ i, Fin (k i) → Subring.center (Y.all.Alg H)) {δ : ℝ}, (∀ a, elen (M.obj a) ≠ ⊤) → Fintype.card ι ≤ m →
    (∀ i, k i ≤ m) → (∀ i j, (z i j).1 ∈ Y.all.deg H (e i)) → IsConvex h.1 → IsConvex (m • ∑ i, e i - h).1 → 0 ≤ δ →
    (∀ b ∈ ray h a C, ∀ n : ι → ℤ, (∀ l, |n l| ≤ C) → ∀ i, fault (z i) (e i) M (b + ∑ l, n l • e l) ≤ δ) → IsNear M h {a} (C * δ) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = koszulPassCostBound (d + 1) m ((d + 1) * m * m) := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (2 ^ N), eventually_ge_atTop N] with C big long P _ X Y H M h a ι _ k e z δ fin card le deg nef dom pos near 𝔸 _ eq _ same
  subst eq same
  have : HasLengths M := fun a => ⟨fin a⟩
  rename_i a
  let β : Budget (Deg H) := ⟨fun t => {b | ∃ (j : ℤ) (n : ι → ℤ), j.natAbs + t ≤ C ∧ (∀ l, (n l).natAbs + t ≤ C) ∧ a + j • 𝔸.h + ∑ l, n l • e l = b}, δ,
    fun _ _ _ _ ⟨j, n, _, q, e⟩ => ⟨j, n, by omega, fun l => by have := q l; omega, e⟩, pos⟩
  have one (i t) (s : ℤ) (l : s.natAbs = 1) : ∀ b ∈ β.Γ (t + 1), b + s • e i ∈ β.Γ t := by
    rintro _ ⟨j, n, _, q, rfl⟩
    exact ⟨j, fun l => n l + if l = i then s else 0, by omega, fun l => by have := q l; dsimp only; omega, by simp [add_smul, sum_add_distrib, add_assoc]⟩
  rw [fault_eq]
  refine (((pass (β := β) (x := 𝔸.cen) (m := m) (n := 0) 𝔸.mem ?_ (List.replicate ((d + 1) * m) (univ.toList.map fun i => ⟨z i, e i, deg i⟩)).flatten ?_
    fun y => Transport.mem_span (A := Y.all.rich H) nef ?_).mono (m := N) ?_) a ⟨0, 0, by simpa, by simp [long], by simp⟩).trans (mul_le_mul_of_nonneg_right (mod_cast big) pos)
  · rintro t _ ⟨j, n, _, q, rfl⟩
    exact ⟨⟨j + 1, n, by omega, fun l => by have := q l; omega, by module⟩, j - 1, n, by omega, fun l => by have := q l; omega, by module⟩
  · simp only [List.mem_flatten, List.mem_replicate]
    rintro _ ⟨_, ⟨-, rfl⟩, mem⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem
    refine ⟨le i, fun t b m => ⟨by simpa using one i t 1 rfl b m, by simpa [sub_eq_add_neg] using one i t (-1) rfl b m⟩, ?_⟩
    rintro _ ⟨j, n, _, q, rfl⟩
    simpa [fault_eq] using near _ ⟨j, abs_le.2 (by omega), rfl⟩ n (fun l => abs_le.2 (by have := q l; omega)) i
  · suffices ∀ g, g = (d + 1) • (m • ∑ i, e i - 𝔸.h) → g ∈ (Y.all.rich H).nef from this _ (by simp [Function.comp_def, smul_sub, mul_smul])
    rintro _ rfl; exact convex_nsmul dom (d + 1)
  · simp only [hN, koszulPassCostBound, zero_add, List.length_flatten, List.map_replicate, List.sum_replicate, List.length_map, length_toList, card_univ, smul_eq_mul]; gcongr

theorem IsSheaf.pow (s : IsSheaf M) (ι : Type) [Fintype ι] : IsSheaf (power M ι) := ⟨Lat.isPlain_power _ s.plain, Lat.isRegular_power _ s.regular, fun _ p =>
  have ⟨x, p, l⟩ := exists_pos_mul_lt p (Fintype.card ι : ℝ)
  (s.thick x p).imp fun _ h => ⟨h.1, (Lat.kernels_power _ h.2).mono l.le⟩⟩

theorem IsSlim.nonneg {κ ω} (s : IsSlim M h κ ω) : 0 ≤ ω := ENNReal.toReal_nonneg.trans s.size

theorem IsSlim.mono {κ ω ω'} (s : IsSlim M h κ ω) (l : ω ≤ ω') : IsSlim M h κ ω' :=
  ⟨s.1, s.mem, fun x i => (s.kernels x i).mono (mul_le_mul_of_nonneg_right l (Real.rpow_nonneg i.1.le _)), s.size.trans l⟩

theorem IsSlim.pow {κ ω} (s : IsSlim M h κ ω) (ι : Type) [Fintype ι] : IsSlim (power M ι) h κ (Fintype.card ι * ω) :=
  ⟨s.toIsSheaf.pow ι, s.mem, fun x i => (Lat.kernels_power _ (s.kernels x i)).mono (mul_assoc ..).ge, by grw [Lat.dim_power, s.size]⟩

def complexTwistIso (E : Y.Sheaf H) (p : IsConvex g.1) : (tw _ _ g).obj E.cx ≅ (E.twist g p).cx := ObjectProperty.isoMk _ (((Y.all.axes H).twistQ _ g).app _ ≪≫
  ((Y.all.axes H).Q _).mapIso ((HomologicalComplex.singleMapHomologicalComplex (GrMod.twistF _ _ g) (.up ℤ) 0).app E.M))

def rounding (E : Y.Sheaf H) (l : ∀ a ∈ Γ, IsConvex a.1) : Transport.Rounding (Y.all.axes H) Γ E.M := letI e := HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M
  ⟨(HomologicalComplex.single _ (.up ℤ) 0).obj E.M, E.cx.2, fun a m => E.regular a (l a m),
    fun a _ _ n => (GrMod.eval _ _ a).map_isZero (HomologicalComplex.isZero_single_obj_homology _ _ _ _ n), e.hom, fun a _ => ((GrMod.eval _ _ a).mapIso e).isIso_hom⟩

theorem irregularity_sheafComplex_eq_zero (E : Y.Sheaf H) (p : IsConvex a.1) : irreg E.cx a = 0 := by
  simpa [irreg_twist] using (isFine_sheaf (D := ∅) (h := 0) (v := a) E nofun (by simpa)).regular.irreg (.zero (zero_mem _))

theorem IsTame.iso {κ m} {E F : Y.Cx H} (t : IsTame h κ m E) (i : E ≅ F) : IsTame h κ m F := fun θ l => by
  simpa only [Transport.gauge, thinAt, (isSize_thin ..).iso i, (isSize_size h).iso i] using t θ l

theorem exists_tame (d : ℕ) {K : ℝ} (one : 1 ≤ K) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {E : Y.Sheaf H} {h k g : Deg H} {κ ω}
    (p : IsConvex g.1), IsSlim E.M k κ ω → IsAmple (Y.all.rich H) k → IsConvex h.1 → IsConvex (K • k - h).1 → IsConvex (K • k - g).1 → IsTame h κ (C * ω) (E.twist g p).cx := by
  obtain ⟨C, C0, change⟩ := exists_change d (K := K * (d + 1)) (one_le_mul_of_one_le_of_one_le one (by simp))
  have := cost_twist_constant_pos d 1; have := Transport.Frame.slope_pos d
  refine ⟨C * (((1 + cost d 1) * 1 + 1) * ((d + 1) ^ 2 * (2 + Transport.Frame.slope d * (d + 1)))), by positivity, fun {P _ X Y H E h k g κ ω} p s wide nef le dom => ?_⟩
  obtain ⟨k, am, rfl⟩ : ∃ k', IsAmple (Y.all.rich H) k' ∧ k = (d + 1 : ℝ) • k' := ⟨_, wide.smul (inv_pos.2 d.cast_add_one_pos), (smul_inv_smul₀ (by positivity) k).symm⟩
  rw [smul_smul] at le dom; rw [mul_assoc, mul_assoc]
  have ω0 : 0 ≤ ω := ENNReal.toReal_nonneg.trans s.size
  have rest {n} (m : n ∈ range (d + 1)) : IsAmple (Y.all.rich H) ((d + 1 : ℝ) • k - n • k) := by
    convert am.smul (sub_pos.2 (show (n : ℝ) < d + 1 from mod_cast mem_range.1 m)) using 1; module
  let L := rounding E (Γ := {a | IsConvex a.1}) fun _ => id
  have small : size k E.cx ≤ (d + 1) ^ 2 * ω := (size_eq_sum ..).trans_le <| (sum_le_card_nsmul _ _ ((d + 1) * ω) fun n m =>
    (L.row_eq (convex_nsmul am.nef n)).trans_le ((s.dim_le (convex_nsmul am.nef n) (rest m)).trans (by grw [add_sub_cancel, s.size]))).trans (by simp [sq, mul_assoc])
  refine (change (Y := Y) s.mem am.nef nef le ⟨convex_add (convex_smul am.nef (by positivity)) p rfl, dom⟩
    (.of_thin s.mem am.nef le_rfl (by grw [small, ← sub_nonneg]; ring_nf; positivity) fun θ i => ?_)).2.iso (complexTwistIso E p)
  have θ0 := i.1; have v := convex_smul am.nef θ0.le
  rw [div_one]
  refine Transport.Frame.thin_le_units (by positivity) fun x m u => (sum_le_card_nsmul _ _ ((d + 1) * (2 + Transport.Frame.slope d * (d + 1)) * ω * θ ^ κ) fun n l => ?_).trans
    (le_of_eq (by rw [card_range]; ring))
  have a := convex_nsmul am.nef n; have b := convex_add a v rfl
  have ker := (((s.kernels θ i).lower s.regular (E.finite _) (E.finite _) a (rest l).nef).anti (w := θ • k) (E.finite _)
    (convex_add (convex_smul v d.cast_nonneg) (convex_smul v le_rfl))) x m u
  have grow := le_of_abs_le (Transport.Frame.abs_tw_le am (GenericFibreTheory.Test.additive_chi (n • k)) zero_le_one (fun F : Y.Cx H => by
    have := Transport.Frame.abs_chi_le F (n • k); have := len_nonneg ((Language.Thick.coh 0 F).obj (n • k))
    grw [one_mul, size_eq_sum, ← single_le_sum (fun _ _ => Tests.Mods.row_nonneg) l]; unfold irreg at *; rw [abs_le] at *; constructor <;> linarith) θ0.le i.2 (.refl v) L.cx)
  rw [chi_twist, shift_apply, L.chi_eq a, L.chi_eq b] at grow
  change _ ≤ _ * (θ * size k E.cx) at grow
  replace grow := grow.trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_rpow s.mem i) small (size_nonneg ..) (by positivity)) (by positivity))
  refine (L.lossAt_eq a b _).trans_le ?_
  rw [Summit.Model.reach, add_sub_cancel_left] at ker
  linarith! [length_top_subtype (E.M.act (n • k) (n • k + θ • k) (Y.all.of (θ • k) x)).hom.range]

end FormsAsCovers.Summit.Products.Rough
