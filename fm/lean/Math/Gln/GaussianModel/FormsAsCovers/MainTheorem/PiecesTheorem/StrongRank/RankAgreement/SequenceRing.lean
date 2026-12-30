import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.Localization
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Defect.RegularSubquotients

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Filter Finset Tests.Filtration
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P R A σ ι : Type} [Ring R] [Ring A] [Divisors P] {d : ℕ} {F : Tests.Filtration (convex P) d A} [F.IsWhole] {H : (convex P).Convex} {a b c g : Deg H} {s t : σ → A}
local notation "𝐡" => Tests.Space.polar H

variable (σ) in
def always : Subring.center A →+* Subring.center (σ → A) :=
  (Pi.constRingHom σ A).restrict _ _ fun _ m => Subring.mem_center_iff.2 fun s => funext fun q => Subring.mem_center_iff.1 m (s q)

variable (σ F) in
def seqs : Tests.Filtration (convex P) d (σ → A) where
  sec D := ⟨⟨⟨{s | ∀ q, s q ∈ F.sec D}, fun a b q => add_mem (a q) (b q)⟩, fun _ => zero_mem _⟩, fun a q => neg_mem (a q)⟩
  one p _ := F.one p
  mul x y q := F.mul (x q) (y q)
  X := 0
  mem := zero_mem _
  IsChart _ _ := True
  params {L} h := by
    obtain ⟨x, -, mem, ex⟩ := F.params h
    simp only [IsWhole.zero (F := F), zero_smul, add_zero] at ex
    have key (c : Finset (Fin (d + 1)) → σ → A) (q T) : Koszul.d (always σ <| x ·) c T q = Koszul.d x (c · q) T := by rw [Koszul.d_apply, Koszul.d_apply, Finset.sum_apply]; rfl
    refine ⟨(always σ <| x ·), trivial, fun i _ => mem i, fun Q cv c _ m _ z => ?_⟩
    choose b _ k _ e using fun q => ex Q cv (c · q) 0 (m · q) (fun _ => zero_mem _) (funext fun T => by rw [← key, z, zero_smul]; rfl)
    exact ⟨fun T q => b q T, 0, fun T q => k q T, fun _ => zero_mem _, by rw [zero_smul, add_zero]; exact funext₂ fun T q => (key _ q T).trans (congrFun (e q) T)⟩
  skoda u v m := by
    choose a x b y _ _ e using fun q => F.skoda u v (m q)
    exact ⟨a, x, b, y, 0, zero_mem _, funext fun q => by simpa [IsWhole.zero (F := F)] using e q⟩

instance : (seqs σ F).IsWhole := ⟨rfl⟩

variable (σ) in
structure Runs (M : GrMod (F.deg H) (ModuleCat.{0} R)) where
  step (a b : Deg H) : (σ → A) → M.obj a →ₗ[R] M.obj b
  add {a b : Deg H} {s t : σ → A} : s ∈ (seqs σ F).sec ↑(b - a) → t ∈ (seqs σ F).sec ↑(b - a) → ∀ v, step a b (s + t) v = step a b s v + step a b t v
  mul {a b c : Deg H} {s t : σ → A} : s ∈ (seqs σ F).sec ↑(b - a) → t ∈ (seqs σ F).sec ↑(c - b) → ∀ v, step b c t (step a b s v) = step a c (t * s) v
  const {a b : Deg H} {s : A} : s ∈ F.sec ↑(b - a) → step a b (fun _ => s) = (M.act a b (F.of (b - a) s)).hom

namespace Runs
section
variable (σ) (Φ : Pole F H) {x : F.Alg H}

abbrev pole : Pole (seqs σ F) H := ⟨Φ.g, Φ.cvx, always σ Φ.y, Φ.unit.map _, fun _ => Φ.mem⟩

abbrev far := (pole σ Φ).away

theorem const_mem {D s} (m : s ∈ F.sec D) : (fun _ => s) ∈ (far σ Φ).sec D := (pole σ Φ).le fun _ => m

theorem exists_hom : ∃ f : F.Alg H →+* (far σ Φ).Alg H, ∀ g, ∀ x ∈ F.deg H g, f x = (far σ Φ).of g fun _ => F.value x :=
  let v := (Pi.constRingHom σ A).comp (F.value (H := H))
  have mem {g} (x : F.deg H g) : v x.1 ∈ (far σ Φ).sec g := const_mem σ Φ (value_mem x.2)
  ⟨.comp (DirectSum.toSemiring (A := (F.deg H ·)) (fun g => .mk' (fun x => (far σ Φ).of g (v x.1)) fun x y => (congrArg _ (map_add ..)).trans (of_add (mem x) (mem y)))
    ((congrArg ((far σ Φ).of (0 : Deg H)) (map_one _)).trans of_one) fun x y => (congrArg ((far σ Φ).of _) (map_mul ..)).trans (of_mul (mem x) (mem y) rfl))
      (DirectSum.decomposeRingEquiv (F.deg H)).toRingHom,
    fun g x m => by erw [RingHom.comp_apply, show (DirectSum.decomposeRingEquiv (F.deg H)).toRingHom x = _ from DirectSum.decompose_of_mem _ m, DirectSum.toSemiring_of]; rfl⟩

def hom : F.Alg H →+* (far σ Φ).Alg H := (exists_hom σ Φ).choose

theorem hom_eq (m : x ∈ F.deg H g) : hom σ Φ x = (far σ Φ).of g fun _ => F.value x := (exists_hom σ Φ).choose_spec g x m

attribute [irreducible] hom

theorem hom_mem (m : x ∈ F.deg H g) : hom σ Φ x ∈ (far σ Φ).deg H g := hom_eq σ Φ m ▸ of_mem ..

theorem value_hom (m : x ∈ F.deg H g) : (far σ Φ).value (hom σ Φ x) = fun _ => F.value x := by rw [hom_eq σ Φ m, value_of (const_mem σ Φ (value_mem m))]

theorem hom_span {S : Set (F.Alg H)} {n : ℕ} (m : x ^ n ∈ Ideal.span S) : hom σ Φ x ^ n ∈ Ideal.span (hom σ Φ '' S) := by
  rw [← map_pow, ← Ideal.map_span]; exact Ideal.mem_map_of_mem _ m

theorem central (𝔸 : Axes (F.deg H) d) {z : Subring.center A} {i} (e : F.value (𝔸.x i) = z) (y) : Commute (hom σ Φ (𝔸.x i)) y := by
  rw [hom_eq σ Φ (𝔸.mem i), e]; exact (Subring.mem_center_iff.1 ((far σ Φ).cen 𝔸.h (always σ z)).2 y).symm

theorem strong (𝔸 : Axes (F.deg H) d) (g i) : ∃ n : ℕ, hom σ Φ (𝔸.x i) ^ n ∈ Ideal.span (⋃ m : ℤ, ((far σ Φ).deg H (g + m • 𝔸.h) : Set ((far σ Φ).Alg H))) := by
  obtain ⟨n, m⟩ := 𝔸.strong g i
  replace m := hom_span σ Φ m
  rw [Set.image_iUnion] at m
  refine ⟨n, Ideal.span_mono (Set.iUnion_mono fun _ => ?_) m⟩
  rintro _ ⟨x, k, rfl⟩; exact hom_mem (x := x) σ Φ k

abbrev axes (𝔸 : Axes (F.deg H) d) (cen : ∀ i, ∃ z : Subring.center A, F.value (𝔸.x i) = z) : Axes ((far σ Φ).deg H) d :=
  ⟨𝔸.h, (hom σ Φ <| 𝔸.x ·), fun i => hom_mem σ Φ (𝔸.mem i), fun i => central σ Φ 𝔸 (cen i).choose_spec, strong σ Φ 𝔸⟩

variable (F H) in
theorem axes_central (i) : ∃ z : Subring.center A, F.value ((F.axes H).x i) = z :=
  let ⟨y, _, sec, same⟩ := (F.exists_params (g' := 𝐡) H.2).choose_spec.2.1; ⟨y i, (congrArg _ (same i)).trans (value_of (sec i))⟩

theorem exists_sum (cv : Cvx a.1) {s} (m : s ∈ F.sec ↑(a + (d + 1) • 𝐡)) : ∃ b : Fin (d + 1) → A, (∀ i, b i ∈ F.sec ↑(a + d • 𝐡)) ∧ ∑ i, b i * F.value ((F.axes H).x i) = s := by
  obtain ⟨-, -, ex⟩ := (F.exists_params (g' := 𝐡) H.2).choose_spec
  obtain ⟨u, e⟩ : ∃ u : _ → F.Alg H, ∑ i, u i * (F.axes H).x i = F.of (a + (d + 1) • 𝐡) s :=
    (Submodule.mem_span_range_iff_exists_fun _).1 (Tests.mem_span_of_koszul (N := fun j => F.deg H (a + j • 𝐡)) (of_mem ..) (ex a cv))
  refine ⟨fun i => F.value (DirectSum.decompose (F.deg H) (u i) (a + d • 𝐡)).1, fun i => value_mem (Subtype.prop _), ?_⟩
  rw [succ_nsmul, ← add_assoc] at e m
  simpa only [map_sum, GradedRing.proj_apply, DirectSum.coe_decompose_mul_add_of_right_mem (F.deg H) (j := 𝐡) ((F.axes H).mem _), map_mul,
    DirectSum.decompose_of_mem_same (F.deg H) (of_mem (a + d • 𝐡 + 𝐡) s), value_of m] using congr(F.value (GradedRing.proj (F.deg H) (a + d • 𝐡 + 𝐡) $e))

set_option maxHeartbeats 800000 in
theorem same {𝔸 : Axes (F.deg H) d} (cen) (am : Transport.IsAmple (F.rich H) 𝔸.h) (no : (F.axes H).NoZero (.range 𝔸.x)) :
    Transport.Same ((far σ Φ).axes H) (axes σ Φ 𝔸 cen) := Transport.IsAmple.same (A := (far σ Φ).rich H) am fun i => by
  have top (z) (m : z ∈ (far σ Φ).deg H ((d + 1) • 𝐡)) : z ∈ Ideal.span (.range (hom σ Φ <| (F.axes H).x ·)) := by
    obtain ⟨s, n, rfl⟩ := exists_of m
    obtain ⟨w, k⟩ := ((pole σ Φ).mem_away.1 n).exists
    obtain ⟨t, one, inv⟩ := (pole σ Φ).exists_inv w
    rw [add_comm] at k
    choose b mem e using fun q => exists_sum (a := w • Φ.g) ((convex P).Convex.nsmul_mem Φ.cvx w) (k q)
    have sec (i) : t * (b · i) ∈ (far σ Φ).sec ↑(d • 𝐡) := neg_add_cancel_left (w • Φ.g) (d • 𝐡) ▸ (far σ Φ).mul one ((pole σ Φ).le (mem · i))
    have deg : ∑ i, (far σ Φ).of (d • 𝐡) (t * (b · i)) * hom σ Φ ((F.axes H).x i) ∈ (far σ Φ).deg H ((d + 1) • 𝐡) :=
      sum_mem fun i _ => succ_nsmul 𝐡 d ▸ SetLike.mul_mem_graded (of_mem ..) (hom_mem σ Φ ((F.axes H).mem i))
    refine Set.mem_of_eq_of_mem (.trans (congrArg _ ?_) (of_value deg)) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    simp only [map_sum, map_mul, value_of (sec _), value_hom σ Φ ((F.axes H).mem _), mul_assoc, ← mul_sum]
    exact .trans (by rw [← mul_assoc, inv, one_mul]) (congrArg (t * ·) (a₁ := ((pole σ Φ).y ^ w).1 * s) (funext fun q => by rw [Finset.sum_apply]; exact (e q).symm))
  exact pow_mem_of (𝔹 := axes σ Φ (F.axes H) (axes_central F H)) (((far σ Φ).axes H).central i)
    (top _ (SetLike.pow_mem_graded _ (((far σ Φ).axes H).mem i))) fun j => (no j).imp fun _ m => Set.range_comp' (hom σ Φ) _ ▸ hom_span σ Φ m

set_option synthInstance.maxHeartbeats 200000 in
theorem coef_eq {𝔸 : Axes (F.deg H) d} (cen U T) : (Koszul.coef (axes σ Φ 𝔸 cen).cen U T).1 = hom σ Φ (Koszul.coef 𝔸.cen U T).1 := by
  simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum]
  exact sum_congr rfl fun i _ => by split; exacts [(map_zsmul (hom σ Φ) _ (𝔸.x i)).symm, (hom σ Φ).map_zero.symm]

end

section
variable {K : Type} [OpField K] {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (ρ : Runs σ M) {Φ : Pole F H} (h : Φ.Inverts M) {u : ι → Deg H}

theorem shift {B : Type} [Ring B] {F : Tests.Filtration (convex P) d B} {s} (m : s ∈ F.sec ↑(b - a)) (g) : s ∈ F.sec ↑(b + g - (a + g)) := by rwa [add_sub_add_right_eq_sub]

variable (M) in
def plain : Runs Unit M := ⟨fun a b s => (M.act a b (F.of (b - a) (s ()))).hom, fun x y v => by rw [Pi.add_apply, of_add (x ()) (y ()), map_add]; rfl,
  fun {a b _ s _} x y v => by rw [Pi.mul_apply, of_mul (y ()) (x ()) (sub_add_sub_cancel ..), Generic.act_comp M (of_mem (b - a) (s ()))]; rfl, fun _ => rfl⟩

def twists (u : ι → Deg H) : Runs σ (Summit.Strong.Defect.twists M u) := ⟨fun a b s => .piMap fun j => ρ.step (a + u j) (b + u j) s,
  fun x y v => funext fun j => ρ.add (shift x _) (shift y _) (v j), fun x y v => funext fun j => ρ.mul (shift x _) (shift y _) (v j),
  fun m => LinearMap.ext fun v => funext fun j => by have := ρ.const (shift m (u j)); rw [add_sub_add_right_eq_sub] at this; exact congr($this (v j))⟩

structure Keeps (Φ : Pole F H) (Z : Generic.Part M) : Prop where
  step ⦃a b : Deg H⦄ ⦃s : σ → A⦄ : (∀ q, s q ∈ F.sec ↑(b - a)) → ∀ v ∈ Z.row a, ρ.step a b s v ∈ Z.row b
  shuts (b : Deg H) (w : ℕ) (v) : Pole.step M b (b + w • Φ.g) (Φ.y ^ w).1 v ∈ Z.row _ → v ∈ Z.row b

variable (Φ) in
theorem step_pow (b) (w : ℕ) : ρ.step b (b + w • Φ.g) ((pole σ Φ).y ^ w).1 = Pole.step M b (b + w • Φ.g) (Φ.y ^ w).1 := ρ.const (Φ.one_mem b w)

include h in
theorem bijective (b) (w : ℕ) : Function.Bijective (ρ.step b (b + w • Φ.g) ((pole σ Φ).y ^ w).1) := ρ.step_pow Φ b w ▸ h b w

include h in
theorem exists_act (m : s ∈ (far σ Φ).sec ↑(b - a)) : ∃ f : M.obj a →ₗ[Kᵐᵒᵖ] M.obj b,
    ∀ {c : Deg H} {t}, t ∈ (seqs σ F).sec ↑(c - b) → t * s ∈ (seqs σ F).sec ↑(c - a) → ∀ v, ρ.step b c t (f v) = ρ.step a c (t * s) v := by
  obtain ⟨w, m⟩ := ((pole σ Φ).late m).exists
  refine ⟨(LinearEquiv.ofBijective _ (ρ.bijective h b w)).symm.toLinearMap ∘ₗ ρ.step a _ (((pole σ Φ).y ^ w).1 * s), fun {c t} k l v => (ρ.bijective h c w).1 ?_⟩
  have next := shift k (w • Φ.g)
  rw [ρ.mul k ((pole σ Φ).one_mem c w), ρ.mul l ((pole σ Φ).one_mem c w), ← mul_assoc, ← Subring.mem_center_iff.1 ((pole σ Φ).y ^ w).2 t, mul_assoc,
    ← ρ.mul ((pole σ Φ).one_mem b w) next, ← ρ.mul m next]
  exact congrArg _ ((LinearEquiv.ofBijective _ (ρ.bijective h b w)).apply_symm_apply _)

theorem spec (m : s ∈ (far σ Φ).sec ↑(b - a)) {w : ℕ} (k : ((pole σ Φ).y ^ w).1 * s ∈ (seqs σ F).sec ↑(b + w • Φ.g - a)) (v) :
    ρ.step b (b + w • Φ.g) ((pole σ Φ).y ^ w).1 ((ρ.exists_act h m).choose v) = ρ.step a _ (((pole σ Φ).y ^ w).1 * s) v :=
  (ρ.exists_act h m).choose_spec ((pole σ Φ).one_mem b w) k v

abbrev module : GrMod ((far σ Φ).deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' M.obj (fun _ _ _ m => ModuleCat.ofHom (ρ.exists_act h (value_mem m)).choose)
  (fun a b x y p q => ModuleCat.hom_ext <| LinearMap.ext fun v => by
    obtain ⟨w, i, j, k⟩ := (((pole σ Φ).late (value_mem p)).and (((pole σ Φ).late (value_mem q)).and ((pole σ Φ).late (value_mem (add_mem p q))))).exists
    refine (ρ.bijective h b w).1 ((ρ.spec h (value_mem (add_mem p q)) k v).trans (.symm ((map_add ..).trans
      ((congrArg₂ _ (ρ.spec h (value_mem p) i v) (ρ.spec h (value_mem q) j v)).trans ?_))))
    rw [← ρ.add i j, ← mul_add, ← map_add])
  (fun a m => ModuleCat.hom_ext <| LinearMap.ext fun v =>
    (ρ.bijective h a 0).1 ((ρ.spec h (value_mem m) (by rw [map_one, mul_one]; exact (pole σ Φ).one_mem a 0) v).trans (by rw [map_one, mul_one]; rfl)))
  fun a b c x y p q r => ModuleCat.hom_ext <| LinearMap.ext fun v => by
    obtain ⟨w, j, k⟩ := (((pole σ Φ).late (value_mem q)).and ((pole σ Φ).late (value_mem r))).exists
    exact (ρ.bijective h c w).1 ((ρ.spec h (value_mem r) k v).trans (.symm ((ρ.spec h (value_mem q) j _).trans
      (((ρ.exists_act h (value_mem p)).choose_spec j (by rwa [mul_assoc, ← map_mul]) v).trans (by rw [map_mul, mul_assoc])))))

theorem act_eq {x} (m : x ∈ (far σ Φ).deg H (b - a)) : (ρ.module h).act a b x = ModuleCat.ofHom (ρ.exists_act h (value_mem m)).choose := by unfold module; rw [GrMod.mk'_act m]

theorem act_of (m : s ∈ (seqs σ F).sec ↑(b - a)) (e : b - a = g) (v) : ((ρ.module h).act a b ((far σ Φ).of g s)).hom v = ρ.step a b s v := by
  subst e
  have val := value_of ((pole σ Φ).le m)
  rw [ρ.act_eq h (of_mem ..)]
  exact (ρ.bijective h b 0).1 ((ρ.spec h (value_mem (of_mem ..)) (by rw [val]; exact (seqs σ F).mul_mem_sub m ((pole σ Φ).one_mem b 0)) v).trans
    (by rw [val, ρ.mul m ((pole σ Φ).one_mem b 0)]))

theorem act_hom {x} (m : x ∈ F.deg H (b - a)) : (ρ.module h).act a b (hom σ Φ x) = M.act a b x := ModuleCat.hom_ext <| LinearMap.ext fun v => by
  rw [hom_eq σ Φ m, ρ.act_of h (fun _ => value_mem m) rfl, ρ.const (value_mem m), of_value m]

local notation "𝐓" => Summit.Strong.Defect.twists

theorem act_twists {x} (m : x ∈ F.deg H (b - a)) : (𝐓 (ρ.module h) u).act a b (hom σ Φ x) = (𝐓 M u).act a b x :=
  ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => congr($(ρ.act_hom (a := a + u j) (b := b + u j) (x := x) h (by rwa [add_sub_add_right_eq_sub])) (v j)))

def parts (Z : Generic.Part (𝐓 (ρ.module h) u)) : Generic.Part (𝐓 M u) := ⟨Z.row, fun _ _ _ m => ρ.act_twists (u := u) h m ▸ Z.keeps (hom_mem σ Φ m)⟩

theorem keeps (Z : Generic.Part (𝐓 (ρ.module h) u)) : (ρ.twists u).Keeps Φ (ρ.parts h Z) := by
  refine ⟨fun a b s m v i => Set.mem_of_eq_of_mem (s := Z.row b) (funext fun j => (ρ.act_of h (shift (F := seqs σ F) m (u j)) (add_sub_add_right_eq_sub ..) (v j)).symm)
    (Z.keeps (of_mem (b - a) s) i), fun b w v m => ?_⟩
  obtain ⟨t, one, inv⟩ := (pole σ Φ).exists_inv w
  rw [← sub_add_cancel_left b] at one
  have mem := of_mem (F := F) (b + w • Φ.g - b) (Φ.y ^ w).1
  have := Generic.act_comp (𝐓 (ρ.module h) u) (hom_mem σ Φ mem) b ((far σ Φ).of (b - (b + w • Φ.g)) t)
  rw [ρ.act_twists h mem, hom_eq σ Φ mem, value_of (Φ.one_mem b w), ← of_mul (g'' := 0) one (const_mem σ Φ (Φ.one_mem b w)) (by abel),
    show t * (fun _ => (Φ.y ^ w).1) = 1 from inv, of_one, GrMod.act_one] at this
  exact Set.mem_of_eq_of_mem (s := Z.row b) congr($this v) (Z.keeps (of_mem ..) m)

def lift {Z : Generic.Part M} (k : ρ.Keeps Φ Z) : Generic.Part (ρ.module h) := ⟨Z.row, fun a b x m v i => by
  obtain ⟨w, l⟩ := ((pole σ Φ).late (value_mem m)).exists
  rw [ρ.act_eq h m]
  have := k.step l v i
  rw [← ρ.spec h (value_mem m) l v, ρ.step_pow] at this; exact k.shuts b w _ this⟩

end

variable {K : Type} [OpField K]

open Robustness.Hodge in
theorem koszul_congr {G B B' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [Ring B'] {𝒜 : G → AddSubgroup B} {𝒜' : G → AddSubgroup B'} [GradedRing 𝒜] [GradedRing 𝒜']
    (𝔸 : Axes 𝒜 d) {x p q r} (M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) {act i j k} (Y X : Generic.Part M) {y z} (a)
    (e : ∀ a b U T, b - a = 𝔸.h → (⟨M.obj, act, i, j, k⟩ : GrMod 𝒜' _).act a b (Koszul.coef (⟨𝔸.h, x, p, q, r⟩ : Axes 𝒜' d).cen U T).1 = M.act a b (Koszul.coef 𝔸.cen U T).1) :
    Generic.koszul 𝔸 (Y.mod X) a = Generic.koszul (⟨𝔸.h, x, p, q, r⟩ : Axes 𝒜' d) (Generic.Part.mod (V := ⟨M.obj, act, i, j, k⟩) ⟨Y.row, y⟩ ⟨X.row, z⟩) a := by
  have key {a b : G} (d' : b - a = 𝔸.h) (u v) : delta 𝔸 (Y.mod X) u v a b =
      delta (⟨𝔸.h, x, p, q, r⟩ : Axes 𝒜' d) (Generic.Part.mod (V := ⟨M.obj, act, i, j, k⟩) ⟨Y.row, y⟩ ⟨X.row, z⟩) u v a b := by
    refine congrArg LinearMap.pi (funext fun U => Finset.sum_congr rfl fun T _ => ?_)
    beta_reduce; rw [Generic.Part.act_mod (by rw [d']; exact coef_mem ..), Generic.Part.act_mod (by rw [d']; exact coef_mem (𝔸 := ⟨𝔸.h, x, p, q, r⟩) ..)]
    have := e a b U.1 T.1 d'; dsimp only at this ⊢; simp only [this]; rfl
  exact Finset.sum_congr rfl fun p _ => congrArg₂ (ParametrisedFamilies.gauge Kᵐᵒᵖ).of (congrArg LinearMap.ker (key (add_sub_cancel_left (a + p • 𝔸.h) 𝔸.h) p (p + 1)))
    (congrArg LinearMap.range (key (sub_sub_cancel (a + p • 𝔸.h) 𝔸.h) (p - 1) p))

theorem exact_congr {B : Type} [Ring B] {F' : Tests.Filtration (convex P) d B} {𝔸 : Axes (F.deg H) d} {x p q r} {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {act i j k}
    (e : ∀ a b l, b - a = 𝔸.h → (⟨M.obj, act, i, j, k⟩ : GrMod (F'.deg H) _).act a b (x l) = M.act a b (𝔸.x l)) (ex : Model.IsExactAt 𝔸 M a) :
    Model.IsExactAt (⟨𝔸.h, x, p, q, r⟩ : Axes (F'.deg H) d) ⟨M.obj, act, i, j, k⟩ a := by
  refine (congrArg (fun f : Module.End Kᵐᵒᵖ (∀ T : Finset (Fin (d + 1)), M.obj (a + T.card • 𝔸.h)) => Function.Exact ⇑f ⇑f)
    (show Model.koszul (⟨𝔸.h, x, p, q, r⟩ : Axes (F'.deg H) d) ⟨M.obj, act, i, j, k⟩ (a + ·.card • 𝔸.h) =
    Model.koszul 𝔸 M (a + ·.card • 𝔸.h) from ?_)).mpr ex
  refine LinearMap.ext fun v => funext fun U => ?_
  rw [Model.koszul_apply, Model.koszul_apply]
  refine Finset.sum_congr rfl fun l m => ?_
  rw [← e _ _ l (by rw [← Finset.card_erase_add_one m]; module)]

variable {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (ρ : Runs σ M) {Φ : Pole F H} (h : Φ.Inverts M) {u : ι → Deg H} {𝔹 : Axes (F.deg H) d}

theorem koszul_parts (cen) (Y X : Generic.Part (Summit.Strong.Defect.twists (ρ.module h) u)) :
    Generic.koszul 𝔹 ((ρ.parts h Y).mod (ρ.parts h X)) a = Generic.koszul (axes σ Φ 𝔹 cen) (Y.mod X) a :=
  koszul_congr 𝔹 (Summit.Strong.Defect.twists M u) (ρ.parts h Y) (ρ.parts h X) a fun a b U T e =>
    (congrArg ((Summit.Strong.Defect.twists (ρ.module h) u).act a b) (coef_eq σ Φ cen U T)).trans (ρ.act_twists h (e ▸ Robustness.Hodge.coef_mem ..))

theorem koszul_lift (cen) {Y : Generic.Part M} (k : ρ.Keeps Φ Y) : Generic.koszul 𝔹 (Y.mod ⊥) a = Generic.koszul (axes σ Φ 𝔹 cen) ((ρ.lift h k).mod ⊥) a :=
  koszul_congr 𝔹 M Y ⊥ a fun a b U T e => (congrArg ((ρ.module h).act a b) (coef_eq σ Φ cen U T)).trans (ρ.act_hom h (e ▸ Robustness.Hodge.coef_mem ..))

theorem good [NeZero d] (reg : ∀ a : Deg H, Cvx a.1 → (F.axes H).Good M a) (p : Cvx a.1) : ((far σ Φ).axes H).Good (ρ.module h) a := by
  obtain ⟨x, y⟩ := same σ Φ (axes_central F H) .polar Transport.Same.refl.1
  have ex := (Model.good_iff_exact (𝔸 := F.axes H) (M := M) (g := a)).1 fun n => reg _ (Summit.Near.ray_convex p n)
  have := (Model.good_iff_exact (𝔸 := axes σ Φ _ (axes_central F H)) (M := ρ.module h) (g := a)).2
    (fun n => exact_congr (𝔸 := F.axes H) (M := M) (fun a b l e => ρ.act_hom h (by rw [e]; exact (F.axes H).mem l)) (ex n)) 0
  rw [zero_smul, add_zero] at this
  exact FormsAsCovers.Language.good_of_noZero y x this

variable (σ) in
def moves [Countable σ] {X : Model P d} {Y : X.Over} (Φ : Pole Y.all H) : Rate.Moves ((far σ Φ).deg H) .univ :=
  letI : MulSemiringAction 𝔖 (σ → Y.Ring) := { smul_one g := funext fun _ => smul_one g, smul_mul g x y := funext fun q => smul_mul' g (x q) (y q) }
  (Transport.Frame.nonempty_moves (F := far σ Φ)
  (fun g s => by choose a x b y e k using fun q => Y.hasSwaps g (s q); exact ⟨a, (pole σ Φ).le x, b, (pole σ Φ).le y, funext e, funext k⟩)
  (fun p k => funext fun q => Language.Thick.commute_tower Y.tower (p.of fun _ e => congrFun e q) (k.of fun _ e => congrFun e q))
  (fun _ _ e => funext₂ fun q n => mul_eq_one_symm (congrFun₂ e q n)) H).some

end FormsAsCovers.Summit.Prime.Strong.Runs
