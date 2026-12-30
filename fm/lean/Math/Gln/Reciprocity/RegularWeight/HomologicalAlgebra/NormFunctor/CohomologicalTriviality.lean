import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.Coinvariants
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.PeriodicComplexes.CoinducedRetract
import Mathlib.Algebra.Module.Equiv.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.KonigLemma
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.TorsionPoints
import Gln.Reciprocity.RegularWeight.Algebra.Patching.UltrafilterPoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionPointLimits
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
section

namespace NormFunctor.NormKernelConditions
open ChangeOfWeight.CommutingOperatorCoinvariants

section
variable {R : Type} [CommRing R] {ι : Type} (w : ι → R)

def normKernelLeRangeMod (M : ℕ) {V : Type} [AddCommGroup V] [Module R V] (S : Finset ι) (l : ι) : Prop :=
  ∀ x : V, memAugmentationSpan w S (geometricNormElement w M l • x) → ∃ c : V, memAugmentationSpan w S (x - (w l - 1) • c)

def normKernelLeRange (M : ℕ) (V : Type) [AddCommGroup V] [Module R V] : Prop :=
  ∀ (S : Finset ι) (l : ι), l ∉ S → normKernelLeRangeMod w M (V := V) S l
end

section
variable {M : ℕ} [NeZero M]

theorem val_pred (t : ZMod M) : ((t - 1).val + 1) % M = t.val := by
  have h1 : ((t - 1 + 1 : ZMod M)).val = ((t - 1).val + (1 : ZMod M).val) % M := ZMod.val_add _ _
  rw [sub_add_cancel] at h1
  rw [h1, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

theorem val_pred_ne {t : ZMod M} (ht : t ≠ 0) : (t - 1).val + 1 = t.val := by
  have h := val_pred t
  have hlt : (t - 1).val + 1 ≤ M := ZMod.val_lt _
  rcases hlt.lt_or_eq with h2 | h2
  · rwa [Nat.mod_eq_of_lt h2] at h
  · rw [h2, Nat.mod_self] at h
    exact absurd ((ZMod.val_eq_zero t).1 h.symm) ht

theorem val_pred_zero : ((0 : ZMod M) - 1).val + 1 = M := by
  have h := val_pred (0 : ZMod M)
  rw [ZMod.val_zero] at h
  have hlt : ((0 : ZMod M) - 1).val + 1 ≤ M := ZMod.val_lt _
  rcases hlt.lt_or_eq with h2 | h2
  · rw [Nat.mod_eq_of_lt h2] at h; omega
  · exact h2

variable {ι : Type} [DecidableEq ι] {Y : Type} [AddCommGroup Y]

theorem coord_normKernelLeRange (l : ι) (S : Finset ι) (hl : l ∉ S) (x : (ι → ZMod M) → Y) (b : ι → (ι → ZMod M) → Y)
    (hb : ∀ e, ∑ i ∈ Finset.range M, x (e - i • Pi.single l 1) = ∑ k ∈ S, (b k (e - Pi.single k 1) - b k e)) :
    ∃ (c : (ι → ZMod M) → Y) (b' : ι → (ι → ZMod M) → Y), ∀ e,
      x e - (c (e - Pi.single l 1) - c e) = ∑ k ∈ S, (b' k (e - Pi.single k 1) - b' k e) := by
  refine ⟨fun e => -∑ i ∈ Finset.range ((e l).val + 1), x (e - i • Pi.single l 1),
    fun k e => if e l = 0 then b k e else 0, fun e => ?_⟩
  have hsh : ∀ a : ℕ, ∑ i ∈ Finset.range a, x (e - Pi.single l 1 - i • Pi.single l 1) =
      ∑ i ∈ Finset.range a, x (e - (i + 1) • Pi.single l 1) := fun a =>
    Finset.sum_congr rfl fun i _ => by rw [sub_sub, add_smul, one_smul, add_comm (i • _)]
  have hl1 : ((e - Pi.single l (1 : ZMod M) : ι → ZMod M)) l = e l - 1 := by simp
  have hk : ∀ k ∈ S, ((e - Pi.single k (1 : ZMod M) : ι → ZMod M)) l = e l := fun k hk => by
    rw [Pi.sub_apply, Pi.single_eq_of_ne (show l ≠ k by rintro rfl; exact hl hk), sub_zero]
  have e2 := Finset.sum_range_succ' (fun i => x (e - i • Pi.single l 1))
  simp only [zero_smul, sub_zero] at e2
  simp only [hl1]
  by_cases h0 : e l = 0
  · have hM : M • (Pi.single l (1 : ZMod M) : ι → ZMod M) = 0 := by
      ext j; simp [Pi.single_apply]
    have e3 := e2 M
    rw [Finset.sum_range_succ, hM, sub_zero, add_left_inj] at e3
    rw [Finset.sum_congr rfl (g := fun k => b k (e - Pi.single k 1) - b k e) fun k hkS => by
      rw [if_pos (by rw [hk k hkS, h0]), if_pos h0]]
    rw [h0, val_pred_zero, hsh, ZMod.val_zero, zero_add, Finset.sum_range_one, zero_smul, sub_zero, ← e3, hb]
    abel
  · rw [Finset.sum_eq_zero (s := S) fun k hkS => by
      rw [if_neg (by rw [hk k hkS]; exact h0), if_neg h0, sub_self]]
    rw [val_pred_ne h0, hsh, e2]
    abel
end

section
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {M : ℕ} {Y : Type} [AddCommGroup Y]
  {V : Type} [AddCommGroup V] [Module R V]

theorem coind_shiftI (δ : ι → R) (i : V →+ ((ι → ZMod M) → Y))
    (hi : ∀ l v e, i (δ l • v) e = i v (e - Pi.single l 1)) (l : ι) (m : ℕ) (v : V) (e : ι → ZMod M) :
    i (δ l ^ m • v) e = i v (e - m • Pi.single l 1) := by
  induction m generalizing e with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_smul, hi, ih, succ_nsmul', sub_add_eq_sub_sub, sub_right_comm]

theorem coinduced_normKernelLeRange [NeZero M] (w δ : ι → R) (i : V →+ ((ι → ZMod M) → Y)) (r : ((ι → ZMod M) → Y) →+ V)
    (hri : ∀ v, r (i v) = v) (hi : ∀ l v e, i (δ l • v) e = i v (e - Pi.single l 1))
    (hr : ∀ l (y : (ι → ZMod M) → Y), r (fun e => y (e - Pi.single l 1)) = δ l • r y)
    (hwd : ∀ k (v : V), w k • v = δ k • v) : NormKernelConditions.normKernelLeRange w M V := by
  have hpow : ∀ l (m : ℕ) (v : V), w l ^ m • v = δ l ^ m • v := by
    intro l m
    induction m with
    | zero => simp
    | succ m ih => intro v; rw [pow_succ', mul_smul, ih, hwd, ← mul_smul, ← pow_succ']
  have hsub : ∀ l (v : V) e, i ((w l - 1) • v) e = i v (e - Pi.single l 1) - i v e := by
    intro l v e
    rw [sub_smul, one_smul, hwd, map_sub, Pi.sub_apply, hi]
  intro S l hl x hx
  obtain ⟨b, hb⟩ := hx
  have hb' : ∀ e, ∑ m ∈ Finset.range M, i x (e - m • Pi.single l 1) =
      ∑ k ∈ S, (i (b k) (e - Pi.single k 1) - i (b k) e) := by
    intro e
    have h1 := congrFun (congrArg i hb) e
    rw [geometricNormElement, Finset.sum_smul, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply] at h1
    rw [show ∑ m ∈ Finset.range M, i x (e - m • Pi.single l 1) = ∑ m ∈ Finset.range M, i (w l ^ m • x) e from
      Finset.sum_congr rfl fun m _ => by rw [hpow, coind_shiftI δ i hi], h1]
    exact Finset.sum_congr rfl fun k _ => hsub k (b k) e
  obtain ⟨c', b', hc⟩ := coord_normKernelLeRange l S hl (i x) (fun k => i (b k)) hb'
  refine ⟨r c', fun k => r (b' k), ?_⟩
  have h2 : ∀ k (y : (ι → ZMod M) → Y), (w k - 1) • r y = r (fun e => y (e - Pi.single k 1) - y e) := by
    intro k y
    rw [sub_smul, one_smul, hwd, ← hr, ← map_sub]
    rfl
  rw [h2, Finset.sum_congr rfl fun k _ => h2 k (b' k), ← map_sum, ← hri x, ← map_sub]
  congr 1
  funext e
  simp only [Pi.sub_apply, Finset.sum_apply]
  exact hc e
end

section
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] {w : ι → R}
variable {V V' V'' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup V''] [Module R V'']

omit [DecidableEq ι] in
theorem nrm_kill' {M : ℕ} {l : ι} {c : V} (hw : w l ^ M • c = c) : geometricNormElement w M l • ((w l - 1) • c) = 0 := by
  rw [smul_smul, mul_comm, ← smul_smul, nrm_kill hw]

theorem normKernelLeRange_of_extension (f : V' →ₗ[R] V) (g : V →ₗ[R] V'') (hf : Function.Injective f) (hg : Function.Surjective g)
    (hgf : ∀ a, g (f a) = 0) (hex : ∀ y, g y = 0 → ∃ a, f a = y) {M : ℕ} (hw : ∀ i (v : V), w i ^ M • v = v)
    (hA'' : firstHomologyVanishesAll w M V'') (h' : normKernelLeRange w M V') (h'' : normKernelLeRange w M V'') : normKernelLeRange w M V := by
  intro S l hl x hx
  have hS := inj_all f g hf hg hgf hex hw hA'' S
  have hx'' : memAugmentationSpan w S (geometricNormElement w M l • g x) := by rw [← map_smul]; exact memAugmentationSpan_map g hx
  obtain ⟨c'', hc''⟩ := h'' S l hl _ hx''
  obtain ⟨c, rfl⟩ := hg c''
  rw [← map_smul, ← map_sub] at hc''
  obtain ⟨j, hj, hgj⟩ := memAugmentationSpan_lift g hg hc''
  obtain ⟨a, ha⟩ := hex (x - (w l - 1) • c - j) (by rw [map_sub, hgj, sub_self])
  have e : f (geometricNormElement w M l • a) = geometricNormElement w M l • x - geometricNormElement w M l • j := by
    rw [map_smul, ha, smul_sub, smul_sub, nrm_kill' (hw l c), sub_zero]
  have ha2 := hS _ (e ▸ memAugmentationSpan_sub hx (memAugmentationSpan_smul _ hj))
  obtain ⟨c', hc'⟩ := h' S l hl a ha2
  refine ⟨c + f c', ?_⟩
  have e2 : x - (w l - 1) • (c + f c') = f (a - (w l - 1) • c') + j := by
    rw [map_sub, map_smul, ha, smul_add]
    abel
  rw [e2]
  exact memAugmentationSpan_add (memAugmentationSpan_map f hc') hj

theorem memAugmentationSpan_equiv (f : V ≃ₗ[R] V') {S : Finset ι} {x : V} : memAugmentationSpan w S (f x) ↔ memAugmentationSpan w S x :=
  ⟨fun h => by simpa using memAugmentationSpan_map f.symm.toLinearMap h, fun h => memAugmentationSpan_map f.toLinearMap h⟩

theorem goodA_equiv (f : V ≃ₗ[R] V') {M : ℕ} (h : firstHomologyVanishesAll w M V') : firstHomologyVanishesAll w M V := by
  intro S l hl x hx
  obtain ⟨c, hc⟩ := h S l hl (f x) (by rw [← map_smul]; exact memAugmentationSpan_equiv f |>.2 hx)
  refine ⟨f.symm c, (memAugmentationSpan_equiv f).1 ?_⟩
  rwa [map_sub, map_smul, LinearEquiv.apply_symm_apply]

theorem normKernelLeRange_of_linearEquiv (f : V ≃ₗ[R] V') {M : ℕ} (h : normKernelLeRange w M V') : normKernelLeRange w M V := by
  intro S l hl x hx
  obtain ⟨c, hc⟩ := h S l hl (f x) (by rw [← map_smul]; exact memAugmentationSpan_equiv f |>.2 hx)
  refine ⟨f.symm c, (memAugmentationSpan_equiv f).1 ?_⟩
  rwa [map_sub, map_smul, LinearEquiv.apply_symm_apply]
end
end NormFunctor.NormKernelConditions
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants
open scoped Classical

noncomputable section
namespace NormFunctor.FreeOrbitData

section
variable {ℋ Z : Type} [Group ℋ] [MulAction ℋ Z] {E : Type} [AddCommGroup E]

structure FreeActionCharacterData (Z : Type) [MulAction ℋ Z] (B G : Subgroup ℋ) (χ : ℋ → E) (g : E → ℋ) : Prop where
  le : G ≤ B
  mul : ∀ a ∈ B, ∀ b ∈ B, χ (a * b) = χ a + χ b
  ker : ∀ b ∈ B, χ b = 0 → b ∈ G
  kerG : ∀ b ∈ G, χ b = 0
  sec : ∀ e, g e ∈ B
  secχ : ∀ e, χ (g e) = e
  free : ∀ b ∈ B, ∀ z : Z, b • z = z → χ b = 0

variable {B G : Subgroup ℋ} {χ : ℋ → E} {g : E → ℋ} (h : FreeActionCharacterData Z B G χ g)
include h

theorem FreeActionCharacterData.chi_one : χ 1 = 0 := by
  have := h.mul 1 B.one_mem 1 B.one_mem
  rw [mul_one] at this
  exact (add_eq_left.1 this.symm)

theorem FreeActionCharacterData.chi_inv {b : ℋ} (hb : b ∈ B) : χ b⁻¹ = -χ b := by
  have := h.mul b hb b⁻¹ (B.inv_mem hb)
  rw [mul_inv_cancel, h.chi_one] at this
  exact eq_neg_of_add_eq_zero_right this.symm

theorem FreeActionCharacterData.shift {Y : Type} {f : Z → Y} (hf : ∀ k ∈ G, ∀ z, f (k • z) = f z) {a b : ℋ} (ha : a ∈ B) (hb : b ∈ B)
    (hab : χ a = χ b) (z : Z) : f (a • z) = f (b • z) := by
  have hk : a * b⁻¹ ∈ G := h.ker _ (B.mul_mem ha (B.inv_mem hb)) (by
    rw [h.mul _ ha _ (B.inv_mem hb), h.chi_inv hb, hab, add_neg_cancel])
  rw [← hf _ hk (b • z), smul_smul, inv_mul_cancel_right]

omit h in
theorem orb_ex (B : Subgroup ℋ) (z : Z) : ∃ b : B, b • z = (Quotient.mk (MulAction.orbitRel B Z) z).out :=
  MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel B Z) z)

omit h in
def cOrb (Z : Type) [MulAction ℋ Z] (B : Subgroup ℋ) (χ : ℋ → E) (z : Z) : E :=
  -χ ((Classical.choose (orb_ex (Z := Z) B z) : B) : ℋ)

theorem FreeActionCharacterData.cOrb_smul {b : ℋ} (hb : b ∈ B) (z : Z) : cOrb Z B χ (b • z) = χ b + cOrb Z B χ z := by
  have h1 := Classical.choose_spec (orb_ex (Z := Z) B z)
  have h2 := Classical.choose_spec (orb_ex (Z := Z) B (b • z))
  have e : (Quotient.mk (MulAction.orbitRel B Z) (b • z)) = Quotient.mk (MulAction.orbitRel B Z) z :=
    Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨b, hb⟩, rfl⟩)
  set c := Classical.choose (orb_ex (Z := Z) B z)
  set c' := Classical.choose (orb_ex (Z := Z) B (b • z))
  show -χ (c' : ℋ) = χ b + -χ (c : ℋ)
  rw [e] at h2
  have hfix : ((c : ℋ)⁻¹ * (c' : ℋ) * b) • z = z := by
    rw [mul_smul, mul_smul, show (c' : ℋ) • b • z = _ from h2, ← h1]
    exact inv_smul_smul (c : ℋ) z
  have := h.free _ (B.mul_mem (B.mul_mem (B.inv_mem c.2) c'.2) hb) z hfix
  rw [h.mul _ (B.mul_mem (B.inv_mem c.2) c'.2) _ hb, h.mul _ (B.inv_mem c.2) _ c'.2, h.chi_inv c.2] at this
  rw [neg_eq_iff_eq_neg]
  have e3 : χ (c' : ℋ) = χ (c : ℋ) - χ b := by rw [← sub_eq_zero]; rw [← this]; abel
  rw [e3]; abel
end

section
variable {ℋ Z : Type} [Group ℋ] [MulAction ℋ Z] {ι : Type} {M : ℕ}
  {B G : Subgroup ℋ} {χ : ℋ → (ι → ZMod M)} {g : (ι → ZMod M) → ℋ}
  {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V] {Y : Type} [AddCommGroup Y]
  (ev : V →+ (Z → Y))

def preEv (f : Z → Y) : V := if hf : f ∈ Set.range ev then Classical.choose hf else 0

variable {ev} (hinj : Function.Injective ev) (hrng : ∀ f, f ∈ Set.range ev ↔ ∀ k ∈ G, ∀ z, f (k • z) = f z)
include hrng

theorem ev_pre {f : Z → Y} (hf : ∀ k ∈ G, ∀ z, f (k • z) = f z) : ev (preEv ev f) = f := by
  have hf' := (hrng f).2 hf
  rw [preEv, dif_pos hf']
  exact Classical.choose_spec hf'

theorem ev_inv (v : V) : ∀ k ∈ G, ∀ z, ev v (k • z) = ev v z := (hrng _).1 ⟨v, rfl⟩

include hinj

theorem pre_ev (v : V) : preEv ev (ev v) = v := hinj (ev_pre hrng (ev_inv hrng v))

variable (h : FreeActionCharacterData Z B G χ g)
include h

def iMap (hinj : Function.Injective ev) (hrng : ∀ f, f ∈ Set.range ev ↔ ∀ k ∈ G, ∀ z, f (k • z) = f z)
    (h : FreeActionCharacterData Z B G χ g) : V →+ ((ι → ZMod M) → V) where
  toFun v e := preEv ev fun z => ev v (g e • z)
  map_zero' := by
    funext e
    have : (fun z => ev 0 (g e • z)) = ev 0 := by funext z; simp
    rw [this, pre_ev hinj hrng]; rfl
  map_add' v v' := by
    funext e
    refine hinj ?_
    have hi : ∀ u : V, ∀ k ∈ G, ∀ z, ev u (g e • k • z) = ev u (g e • z) := fun u k hk z => by
      rw [smul_smul]
      exact h.shift (ev_inv hrng u) (B.mul_mem (h.sec e) (h.le hk)) (h.sec e)
        (by rw [h.mul _ (h.sec e) _ (h.le hk), h.kerG k hk, add_zero]) z
    simp only [Pi.add_apply, map_add]
    rw [ev_pre hrng (f := fun z => ev v (g e • z) + ev v' (g e • z)) (fun k hk z => by simp only [hi v k hk, hi v' k hk]),
      ev_pre hrng (hi v), ev_pre hrng (hi v')]
    rfl

theorem ev_iM (v : V) (e) (z : Z) : ev (iMap hinj hrng h v e) z = ev v (g e • z) := by
  have hi : ∀ k ∈ G, ∀ z, ev v (g e • k • z) = ev v (g e • z) := fun k hk z => by
    rw [smul_smul]
    exact h.shift (ev_inv hrng v) (B.mul_mem (h.sec e) (h.le hk)) (h.sec e)
      (by rw [h.mul _ (h.sec e) _ (h.le hk), h.kerG k hk, add_zero]) z
  exact congrFun (ev_pre hrng (f := fun z => ev v (g e • z)) hi) z

omit hinj in
theorem ev_orbitSection_smul_invariant (y : (ι → ZMod M) → V) : ∀ k ∈ G, ∀ z,
    ev (y (cOrb Z B χ (k • z))) ((g (cOrb Z B χ (k • z)))⁻¹ • k • z) = ev (y (cOrb Z B χ z)) ((g (cOrb Z B χ z))⁻¹ • z) := by
  intro k hk z
  rw [h.cOrb_smul (h.le hk), h.kerG k hk, zero_add, smul_smul]
  exact h.shift (ev_inv hrng _) (B.mul_mem (B.inv_mem (h.sec _)) (h.le hk)) (B.inv_mem (h.sec _))
    (by rw [h.mul _ (B.inv_mem (h.sec _)) _ (h.le hk), h.kerG k hk, add_zero]) z

def rMap (hinj : Function.Injective ev) (hrng : ∀ f, f ∈ Set.range ev ↔ ∀ k ∈ G, ∀ z, f (k • z) = f z)
    (h : FreeActionCharacterData Z B G χ g) : ((ι → ZMod M) → V) →+ V where
  toFun y := preEv ev fun z => ev (y (cOrb Z B χ z)) ((g (cOrb Z B χ z))⁻¹ • z)
  map_zero' := by
    have : (fun z => ev ((0 : (ι → ZMod M) → V) (cOrb Z B χ z)) ((g (cOrb Z B χ z))⁻¹ • z)) = ev 0 := by
      funext z; simp
    rw [this, pre_ev hinj hrng]
  map_add' y y' := by
    refine hinj ?_
    simp only [Pi.add_apply, map_add]
    rw [ev_pre hrng (f := fun z => ev (y (cOrb Z B χ z)) ((g (cOrb Z B χ z))⁻¹ • z) + ev (y' (cOrb Z B χ z)) ((g (cOrb Z B χ z))⁻¹ • z))
      (fun k hk z => by rw [ev_orbitSection_smul_invariant hrng h y k hk z, ev_orbitSection_smul_invariant hrng h y' k hk z]),
      ev_pre hrng (ev_orbitSection_smul_invariant hrng h y), ev_pre hrng (ev_orbitSection_smul_invariant hrng h y')]
    rfl

theorem ev_rMap (y : (ι → ZMod M) → V) (z : Z) :
    ev (rMap hinj hrng h y) z = ev (y (cOrb Z B χ z)) ((g (cOrb Z B χ z))⁻¹ • z) :=
  congrFun (ev_pre hrng (f := fun z => ev (y (cOrb Z B χ z)) ((g (cOrb Z B χ z))⁻¹ • z)) (ev_orbitSection_smul_invariant hrng h y)) z

theorem free_good [DecidableEq ι] [NeZero M] (w δ : ι → R) (d : ι → ℋ) (hd : ∀ l, d l ∈ B) (hdχ : ∀ l, χ (d l) = Pi.single l 1)
    (hδ : ∀ l v z, ev (δ l • v) z = ev v ((d l)⁻¹ • z)) (hwd : ∀ k (v : V), w k • v = δ k • v) :
    firstHomologyVanishesAll w M V ∧ NormKernelConditions.normKernelLeRange w M V := by
  have hri : ∀ v, rMap hinj hrng h (iMap hinj hrng h v) = v := fun v => hinj (funext fun z => by
    rw [ev_rMap, ev_iM, smul_smul, mul_inv_cancel, one_smul])
  have hi : ∀ l v e, iMap hinj hrng h (δ l • v) e = iMap hinj hrng h v (e - Pi.single l 1) := fun l v e =>
    hinj (funext fun z => by
      rw [ev_iM, ev_iM, hδ, smul_smul]
      refine h.shift (ev_inv hrng v) (B.mul_mem (B.inv_mem (hd l)) (h.sec e)) (h.sec _) ?_ z
      rw [h.mul _ (B.inv_mem (hd l)) _ (h.sec e), h.chi_inv (hd l), h.secχ, h.secχ, hdχ]
      abel)
  have hr : ∀ l (y : (ι → ZMod M) → V), rMap hinj hrng h (fun e => y (e - Pi.single l 1)) = δ l • rMap hinj hrng h y :=
    fun l y => hinj (funext fun z => by
      rw [ev_rMap, hδ, ev_rMap, h.cOrb_smul (B.inv_mem (hd l)), h.chi_inv (hd l), hdχ, smul_smul]
      have e1 : -Pi.single l (1 : ZMod M) + cOrb Z B χ z = cOrb Z B χ z - Pi.single l 1 := by abel
      rw [e1]
      refine (h.shift (ev_inv hrng _) (B.mul_mem (B.inv_mem (h.sec _)) (B.inv_mem (hd l))) (B.inv_mem (h.sec _)) ?_ z).symm
      rw [h.mul _ (B.inv_mem (h.sec _)) _ (B.inv_mem (hd l)), h.chi_inv (h.sec _), h.chi_inv (hd l), h.chi_inv (h.sec _),
        h.secχ, h.secχ, hdχ]
      abel)
  exact ⟨coind_good w δ (iMap hinj hrng h) (rMap hinj hrng h) hri hi hr hwd,
    NormKernelConditions.coinduced_normKernelLeRange w δ (iMap hinj hrng h) (rMap hinj hrng h) hri hi hr hwd⟩
end
end NormFunctor.FreeOrbitData
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants
open NormFunctor (GQ MaximalCompactAtQ IwQ IwahoriPowerSubgroupPi diamondElementPi)
open scoped Classical

noncomputable section
namespace NormFunctor.DiamondCharacterFreeness

section
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {ϖ u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ} (hT : ∀ i, NormFunctor.TaylorWilesLocalData₂ M (ϖ i) (u i))
include hT

theorem iwahoriCharacter_one : NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u (1 : GQ w m) = 0 := by
  funext z
  exact congrFun (NormFunctor.IwahoriCosetClasses.diagonalExponents_one (hT z.1)) z.2

theorem iwahoriCharacter_pow {g : GQ w m} (hg : g ∈ IwQ w m) (k : ℕ) : NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u (g ^ k) = k • NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u g := by
  induction k with
  | zero => rw [pow_zero, iwahoriCharacter_one hT, zero_smul]
  | succ k ih => rw [pow_succ, NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT ((IwQ w m).pow_mem hg k) hg, ih, succ_nsmul]

theorem iwahoriCharacter_list_prod (L : List (GQ w m)) (hL : ∀ x ∈ L, x ∈ IwQ w m) :
    NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u L.prod = (L.map (NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u)).sum := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.sum_nil, iwahoriCharacter_one hT]
  | cons a L ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons, NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT (hL a List.mem_cons_self)
      (Subgroup.list_prod_mem _ fun x hx => hL x (List.mem_cons_of_mem _ hx)), ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]

theorem diamondElementPi_mem_iwahori₂ (z : Fin q × Fin m) : diamondElementPi u z ∈ IwQ w m := NormFunctor.AntitoneHeckeRelation.diamondElementPi_mem_iwahoriPi (fun i => (hT i).unit) z

def diamondElement (u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ) (e : Fin q × Fin m → ZMod M) : GQ w m :=
  ((Finset.univ : Finset (Fin q × Fin m)).toList.map fun z => diamondElementPi u z ^ (e z).val).prod

omit hT in
theorem diamondElement_mem (hu : ∀ z, diamondElementPi u z ∈ IwQ w m) (e : Fin q × Fin m → ZMod M) : diamondElement (M := M) u e ∈ IwQ w m :=
  Subgroup.list_prod_mem _ fun x hx => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact (IwQ w m).pow_mem (hu z) _

theorem iwahoriCharacter_diamondElement (e : Fin q × Fin m → ZMod M) : NormFunctor.IwahoriCosetClasses.diagonalExponentsPi M u (diamondElement u e) = e := by
  rw [diamondElement, iwahoriCharacter_list_prod hT _ fun x hx => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hx
    exact (IwQ w m).pow_mem (diamondElementPi_mem_iwahori₂ hT z) _]
  rw [List.map_map, Finset.sum_map_toList]
  simp_rw [Function.comp_def, iwahoriCharacter_pow hT (diamondElementPi_mem_iwahori₂ hT _), NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_diamondElementPi hT]
  funext y
  have : NeZero M := ⟨(NormFunctor.IwahoriCosetClasses.pos_of (hT y.1)).ne'⟩
  rw [Finset.sum_apply, Finset.sum_eq_single y (fun b _ hb => by rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero])
    (fun h => absurd (Finset.mem_univ y) h)]
  rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

omit hT in
theorem iwahoriPowerSubgroupPi_le_iwQ : IwahoriPowerSubgroupPi w m M ≤ IwQ w m := fun g hg =>
  (Subgroup.mem_pi _).2 fun i _ => NormFunctor.FixedSubmoduleDiagonalResidue.iwahoriPowerSubgroup_le_iwahori ((Subgroup.mem_pi _).1 hg i (Set.mem_univ _))
end

section
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] (𝒬 : Classicality.GlobalLevelData Λ m ℋ) (n : ℕ)

abbrev iwahoriLevel₂ : Subgroup ℋ := (𝒬.D n).lev (IwQ (Λ.w n) m)
abbrev iwahoriPowerLevel : Subgroup ℋ := (𝒬.D n).lev (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
def diagonalExponents (h : ℋ) : Fin q × Fin m → ZMod (l ^ n) := NormFunctor.IwahoriCosetClasses.diagonalExponentsPi (l ^ n) (Λ.u n) ((𝒬.D n).p h)
def diamondSection (e : Fin q × Fin m → ZMod (l ^ n)) : ℋ := (𝒬.D n).j (diamondElement (Λ.u n) e)

theorem iwahori_le_maximalCompactAtQ_level : IwQ (Λ.w n) m ≤ MaximalCompactAtQ (Λ.w n) m := fun g hg =>
  (Subgroup.mem_pi _).2 fun i _ => NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂ ((Subgroup.mem_pi _).1 hg i (Set.mem_univ _))

theorem j_mem_B {h : GQ (Λ.w n) m} (hh : h ∈ IwQ (Λ.w n) m) : (𝒬.D n).j h ∈ iwahoriLevel₂ 𝒬 n :=
  ⟨(𝒬.D n).jK h (iwahori_le_maximalCompactAtQ_level n hh), show (𝒬.D n).p ((𝒬.D n).j h) ∈ _ by rw [(𝒬.D n).pj]; exact hh⟩

theorem zmod_cancel {l n e : ℕ} [Fact l.Prime] (he : e.Coprime l) {x : ZMod (l ^ n)} (hx : e • x = 0) : x = 0 := by
  have hu : IsUnit ((e : ℕ) : ZMod (l ^ n)) := (ZMod.unitOfCoprime e (Nat.Coprime.pow_right n he)).isUnit
  rw [nsmul_eq_mul] at hx
  exact (hu.mul_right_eq_zero).1 hx

theorem freeData [Fact l.Prime] (Z : Type) [MulAction ℋ Z] (hJetGapDef3 : 𝒬.Tame Z) :
    NormFunctor.FreeOrbitData.FreeActionCharacterData Z (iwahoriLevel₂ 𝒬 n) (iwahoriPowerLevel 𝒬 n) (diagonalExponents 𝒬 n) (diamondSection 𝒬 n) := by
  have hT := Λ.tw n
  refine ⟨fun b hb => ⟨hb.1, iwahoriPowerSubgroupPi_le_iwQ hb.2⟩, fun a ha b hb => ?_, fun b hb hχ => ⟨hb.1, ?_⟩,
    fun b hb => ?_, fun e => j_mem_B 𝒬 n (diamondElement_mem (diamondElementPi_mem_iwahori₂ hT) e), fun e => ?_, fun b hb z hz => ?_⟩
  · rw [diagonalExponents, diagonalExponents, diagonalExponents, map_mul]
    exact NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_mul hT ha.2 hb.2
  · exact (NormFunctor.IwahoriCosetClasses.iwahoriPowerSubgroupPi_iff hT hb.2).2 hχ
  · exact (NormFunctor.IwahoriCosetClasses.iwahoriPowerSubgroupPi_iff hT (iwahoriPowerSubgroupPi_le_iwQ hb.2)).1 hb.2
  · rw [diagonalExponents, diamondSection, (𝒬.D n).pj]
    exact iwahoriCharacter_diamondElement hT e
  · have hk : (𝒬.D n).p b ∈ MaximalCompactAtQ (Λ.w n) m := (𝒬.D n).pK b hb.1
    have hx : (𝒬.D n).j ((𝒬.D n).p b) * b⁻¹ ∈ (𝒬.D n).lev ⊥ := by
      refine ⟨𝒬.K.mul_mem ((𝒬.D n).jK _ hk) (𝒬.K.inv_mem hb.1), ?_⟩
      show (𝒬.D n).p _ ∈ (⊥ : Subgroup _)
      rw [map_mul, map_inv, (𝒬.D n).pj, mul_inv_cancel]
      exact Subgroup.one_mem _
    obtain ⟨e, he, hP⟩ := hJetGapDef3 n z _ hk _ hx (by rw [mul_smul, inv_smul_eq_iff.2 hz.symm])
    have hK : (𝒬.D n).p b ^ e ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n) :=
      (Subgroup.mem_pi _).2 fun i _ => NormFunctor.FixedSubmoduleDiagonalResidue.mem_iwahoriPowerSubgroup_of_sub_one fun a c => by
        have := hP i a c
        rwa [Matrix.sub_apply]
    have h0 := (NormFunctor.IwahoriCosetClasses.iwahoriPowerSubgroupPi_iff hT ((IwQ _ m).pow_mem hb.2 e)).1 hK
    rw [iwahoriCharacter_pow hT hb.2] at h0
    funext y
    exact zmod_cancel he (congrFun h0 y)
end
end NormFunctor.DiamondCharacterFreeness
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants
open scoped Classical

noncomputable section
namespace NormFunctor.PowerSubOneElimination

section
variable {R : Type} [CommRing R]

theorem pow_sub_one_mem (I : Ideal R) {l : ℕ} (hl : l.Prime) (hlI : (l : R) ∈ I) {x : R} (hx : x ∈ I) (k : ℕ) :
    (1 + x) ^ (l ^ k) - 1 ∈ I ^ (k + 1) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    set y := (1 + x) ^ (l ^ k) - 1 with hy
    have e1 : (1 + x) ^ (l ^ (k + 1)) = (1 + y) ^ l := by rw [pow_succ, pow_mul, hy, add_sub_cancel]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl 1 y
    rw [e1, hr, one_pow, mul_one]
    have h1 : y ^ l ∈ I ^ (k + 1 + 1) := by
      have : y ^ l ∈ (I ^ (k + 1)) ^ l := Ideal.pow_mem_pow ih l
      rw [← pow_mul] at this
      exact Ideal.pow_le_pow_right (by nlinarith [hl.two_le]) this
    have h2 : (l : R) * y * r ∈ I ^ (k + 1 + 1) := by
      refine Ideal.mul_mem_right _ _ ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul hlI ih
    have : 1 + y ^ l + (l : R) * y * r - 1 = y ^ l + (l : R) * y * r := by ring
    rw [this]
    exact Ideal.add_mem _ h1 h2

theorem one_add_pow (I : Ideal R) {l : ℕ} (hl : l.Prime) (hlI : (l : R) ∈ I) {x : R} (hx : x ∈ I) {κ n : ℕ}
    (hκ : I ^ κ = ⊥) (hn : κ ≤ n + 1) : (1 + x) ^ (l ^ n) = 1 := by
  have := Ideal.pow_le_pow_right hn (pow_sub_one_mem I hl hlI hx n)
  rw [hκ, Ideal.mem_bot, sub_eq_zero] at this
  exact this

variable {ι : Type} [Fintype ι] {V : Type} [AddCommGroup V] [Module R V]

theorem elim_memAugmentationSpan (δ : ι → Rˣ) (P y : ι → R) (hy : ∀ k, y k * (1 + P k) = 1) (S : Set ι) (x : V) :
    x ∈ (Classicality.relationIdealOn δ P S • ⊤ : Submodule R V) ↔ memAugmentationSpan (fun k => (δ k : R) * y k) (Finset.univ.filter (· ∈ S)) x := by
  have e1 : ∀ k, (δ k : R) - 1 - P k = ((δ k : R) * y k - 1) * (1 + P k) := fun k => by
    linear_combination (δ k : R) * (hy k).symm
  have e2 : ∀ k, ((δ k : R) - 1 - P k) * y k = (δ k : R) * y k - 1 := fun k => by
    rw [e1, mul_assoc, mul_comm (1 + P k), hy, mul_one]
  constructor
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr v _ => ?_) (fun a b ha hb => memAugmentationSpan_add ha hb)
    induction hr using Submodule.span_induction generalizing v with
    | mem g hg =>
      obtain ⟨k, hk, rfl⟩ := hg
      refine ⟨fun j => if j = k then (1 + P k) • v else 0, ?_⟩
      rw [Finset.sum_congr rfl fun j _ => by rw [smul_ite, smul_zero],
        Finset.sum_ite_eq' _ _ _, if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩), smul_smul, ← e1]
    | zero => rw [zero_smul]; exact memAugmentationSpan_zero _
    | add a b _ _ ha hb => rw [add_smul]; exact memAugmentationSpan_add (ha v trivial) (hb v trivial)
    | smul a b _ hb => rw [smul_eq_mul, mul_comm, mul_smul]; exact hb _ trivial
  · rintro ⟨b, rfl⟩
    refine Submodule.sum_mem _ fun k hk => ?_
    rw [← e2, mul_smul]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨k, (Finset.mem_filter.1 hk).2, rfl⟩) trivial
end
end NormFunctor.PowerSubOneElimination
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants CategoryTheory
open NormFunctor (diamondElementPi)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

noncomputable section
namespace NormFunctor.DiamondPowerMembership

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] (J : Ideal A)
  {F : Type} [Field F] [NumberField F] {q m : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData F l q U} {ℋ : Type} [Group ℋ]
  (𝒬 : Classicality.GlobalLevelData Λ m ℋ) (n : ℕ)

omit [Fact l.Prime] in
theorem diamondLaurentDeltaUnit_pow {T ι : Type} [CommRing T] (M : ℕ) (z : ι) :
    ((NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit z : (NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M)ˣ) : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M) ^ M = 1 := by
  show (AddMonoidAlgebra.single _ 1 : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra T ι M) ^ M = 1
  rw [AddMonoidAlgebra.single_pow, one_pow]
  convert (AddMonoidAlgebra.one_def (R := T) (M := NormFunctor.DiamondLaurentRing.DiamondLaurentExponent ι M)).symm using 2
  ext y <;> simp [Pi.single_apply]

omit [Fact l.Prime] in
theorem delta_pow (z : Classicality.PlaceRankIndex q m) : (𝒬.δ J n z : 𝒬.R J n) ^ (l ^ n) = 1 :=
  diamondLaurentDeltaUnit_pow (T := 𝒬.T J n) (l ^ n) z

abbrev imageIdealAtLevel : Ideal (𝒬.R J n) := Ideal.map (𝒬.o J n) J

omit [Fact l.Prime] in
theorem J_pow : (imageIdealAtLevel J 𝒬 n) ^ Λ.κ n = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
  intro x hx
  rw [RingHom.mem_ker]
  show algebraMap (𝒬.T J n) (𝒬.R J n) (MvPolynomial.C (Ideal.Quotient.mk _ x)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero, map_zero]

theorem P_mem {h : ℕ} {η : Fin h → A} (hη : ∀ a, η a ∈ J) (c : ℕ → Classicality.PlaceRankIndex q m → Fin h → Classicality.LaurentRingAtQ (OE E) q m) (z : Classicality.PlaceRankIndex q m) :
    𝒬.P J η c n z ∈ imageIdealAtLevel J 𝒬 n :=
  Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hη a))

theorem l_mem (hO : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ J) : (l : 𝒬.R J n) ∈ imageIdealAtLevel J 𝒬 n := by
  rw [← map_natCast (𝒬.o J n), ← map_natCast (algebraMap (OE E) A)]
  refine Ideal.mem_map_of_mem _ (hO _ ?_)
  have e : (((l : OE E)) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [e, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem one_add_P {h : ℕ} {η : Fin h → A} (hη : ∀ a, η a ∈ J) (hO : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ J)
    (hκ : Λ.κ n ≤ n + 1) (c : ℕ → Classicality.PlaceRankIndex q m → Fin h → Classicality.LaurentRingAtQ (OE E) q m) (z : Classicality.PlaceRankIndex q m) :
    (1 + 𝒬.P J η c n z) ^ (l ^ n) = 1 :=
  NormFunctor.PowerSubOneElimination.one_add_pow _ (Fact.out : l.Prime) (l_mem J 𝒬 n hO) (P_mem J 𝒬 n hη c z) (J_pow J 𝒬 n) hκ
end
end NormFunctor.DiamondPowerMembership
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants CategoryTheory
open NormFunctor (diamondElementPi)
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

noncomputable section
namespace NormFunctor.TwistedDiamondAnnihilation

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {A : Type} [CommRing A] [Algebra (OE E) A] (J : Ideal A)
  (η : Fin h → A) {F : Type} [Field F] [NumberField F] {q m : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData F l q U}
  {ℋ Γ Z : Type} [Group ℋ] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] (𝒬 : Classicality.GlobalLevelData Λ m ℋ)
  (c : ℕ → Classicality.PlaceRankIndex q m → Fin h → Classicality.LaurentRingAtQ (OE E) q m)

def yInv (n : ℕ) (k : Classicality.PlaceRankIndex q m) : 𝒬.R J n := (1 + 𝒬.P J η c n k) ^ (l ^ n - 1)
def twistedDiamond (n : ℕ) (k : Classicality.PlaceRankIndex q m) : 𝒬.R J n := (𝒬.δ J n k : 𝒬.R J n) * yInv J η 𝒬 c n k

variable {J η 𝒬 c}

theorem yInv_mul_one_add {n : ℕ} (hu : ∀ k, (1 + 𝒬.P J η c n k) ^ (l ^ n) = 1) (k : Classicality.PlaceRankIndex q m) :
    yInv J η 𝒬 c n k * (1 + 𝒬.P J η c n k) = 1 := by
  rw [yInv, pow_sub_one_mul (pow_ne_zero _ (Fact.out : l.Prime).ne_zero), hu]

theorem twistedDiamond_pow {n : ℕ} (hu : ∀ k, (1 + 𝒬.P J η c n k) ^ (l ^ n) = 1) (k : Classicality.PlaceRankIndex q m) :
    twistedDiamond J η 𝒬 c n k ^ (l ^ n) = 1 := by
  rw [twistedDiamond, mul_pow, DiamondPowerMembership.delta_pow, one_mul, yInv, ← pow_mul, mul_comm, pow_mul, hu, one_pow]

variable {𝒞 : Classicality.PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → Classicality.CoefficientReduction Λ J n X)}
  (hC : Classicality.IsC 𝒬 J Γ Z 𝒞 e)
include hC

theorem P_kill (n : ℕ) {X : Type} [AddCommGroup X] [Module A X] (hX : ∀ a (v : X), η a • v = 0) (k : Classicality.PlaceRankIndex q m)
    (v : ((𝒞.F n).obj (ModuleCat.of A X)).V) : 𝒬.P J η c n k • v = 0 := by
  rw [Classicality.GlobalLevelData.P, Finset.sum_smul]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [mul_comm, mul_smul, ← hC.s n, ← 𝒞.smul n X (η a) v,
    Classicality.FunctorExactnessAnnihilation.functorMap_apply_eq_zero_of_eq_zero 𝒞 n _ (LinearMap.ext fun x => by simp [hX]) v, smul_zero]

theorem base (hJetGapDef3 : 𝒬.Tame Z) (n : ℕ) {X : Type} [AddCommGroup X] [Module A X] (hX : ∀ a (v : X), η a • v = 0) :
    firstHomologyVanishesAll (twistedDiamond J η 𝒬 c n) (l ^ n) ((𝒞.F n).obj (ModuleCat.of A X)).V ∧
      NormKernelConditions.normKernelLeRange (twistedDiamond J η 𝒬 c n) (l ^ n) ((𝒞.F n).obj (ModuleCat.of A X)).V := by
  have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  refine FreeOrbitData.free_good (hC.inj n _) (hC.rng n _) (DiamondCharacterFreeness.freeData 𝒬 n Z hJetGapDef3) (twistedDiamond J η 𝒬 c n) (fun k => (𝒬.δ J n k : 𝒬.R J n))
    (fun k => (𝒬.D n).j (diamondElementPi (Λ.u n) k)) (fun k => DiamondCharacterFreeness.j_mem_B 𝒬 n (DiamondCharacterFreeness.diamondElementPi_mem_iwahori₂ (Λ.tw n) k)) (fun k => ?_)
    (hC.dia n _) (fun k v => ?_)
  · rw [DiamondCharacterFreeness.diagonalExponents, (𝒬.D n).pj]
    exact NormFunctor.IwahoriCosetClasses.diagonalExponentsPi_diamondElementPi (Λ.tw n) k
  · have h1 : (1 + 𝒬.P J η c n k) • v = v := by rw [add_smul, one_smul, P_kill hC n hX k v, add_zero]
    have h2 : ∀ j : ℕ, (1 + 𝒬.P J η c n k) ^ j • v = v := by
      intro j
      induction j with
      | zero => rw [pow_zero, one_smul]
      | succ j ih => rw [pow_succ, mul_smul, h1, ih]
    rw [twistedDiamond, mul_smul, yInv, h2]
end
end NormFunctor.TwistedDiamondAnnihilation
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants CategoryTheory
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

noncomputable section
namespace NormFunctor.AnnihilationDevissage

section
variable {A : Type} [CommRing A]

theorem killed_iff {X : Type} [AddCommGroup X] [Module A X] (I : Ideal A) :
    (I • ⊤ : Submodule A X) = ⊥ ↔ ∀ x ∈ I, ∀ v : X, x • v = 0 := by
  constructor
  · intro h x hx v
    have := Submodule.smul_mem_smul hx (Submodule.mem_top (x := v))
    rwa [h, Submodule.mem_bot] at this
  · intro h
    refine eq_bot_iff.2 fun v hv => ?_
    refine Submodule.smul_induction_on hv (fun r hr w _ => ?_) (fun a b ha hb => ?_)
    · rw [h r hr w]; exact Submodule.zero_mem _
    · exact Submodule.add_mem _ ha hb

theorem sub_kill {X : Type} [AddCommGroup X] [Module A X] (I : Ideal A) (k : ℕ)
    (hX : ∀ x ∈ I ^ (k + 1), ∀ v : X, x • v = 0) : ∀ x ∈ I, ∀ v : (I ^ k • ⊤ : Submodule A X), x • v = 0 := by
  intro x hx v
  refine Subtype.ext ?_
  show x • (v : X) = 0
  refine Submodule.smul_induction_on (p := fun u => x • u = 0) v.2 (fun r hr m _ => ?_) (fun y z hy hz => ?_)
  · rw [smul_smul]
    exact hX _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hx hr) m
  · rw [smul_add, hy, hz, add_zero]

theorem quo_kill {X : Type} [AddCommGroup X] [Module A X] (N : Submodule A X) (x : A) (hx : ∀ v : X, x • v ∈ N) :
    ∀ v : X ⧸ N, x • v = 0 := by
  intro v
  induction v using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hx v
end

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {A : Type} [CommRing A] [Algebra (OE E) A] {J : Ideal A}
  {η : Fin h → A} {F : Type} [Field F] [NumberField F] {q m : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData F l q U}
  {ℋ Γ Z : Type} [Group ℋ] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {𝒬 : Classicality.GlobalLevelData Λ m ℋ}
  {c : ℕ → Classicality.PlaceRankIndex q m → Fin h → Classicality.LaurentRingAtQ (OE E) q m}
  {𝒞 : Classicality.PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → Classicality.CoefficientReduction Λ J n X)}
  (hC : Classicality.IsC 𝒬 J Γ Z 𝒞 e) (hJetGapDef3 : 𝒬.Tame Z) (n : ℕ) (hu : ∀ k, (1 + 𝒬.P J η c n k) ^ (l ^ n) = 1)
include hC hJetGapDef3 hu

theorem devis (k : ℕ) : ∀ (X : Type) [AddCommGroup X] [Module A X], Finite X → (∀ x ∈ J ^ Λ.κ n, ∀ v : X, x • v = 0) →
    (∀ x ∈ Ideal.span (Set.range η) ^ k, ∀ v : X, x • v = 0) →
    firstHomologyVanishesAll (TwistedDiamondAnnihilation.twistedDiamond J η 𝒬 c n) (l ^ n) ((𝒞.F n).obj (ModuleCat.of A X)).V ∧
      NormKernelConditions.normKernelLeRange (TwistedDiamondAnnihilation.twistedDiamond J η 𝒬 c n) (l ^ n) ((𝒞.F n).obj (ModuleCat.of A X)).V := by
  induction k with
  | zero =>
    intro X _ _ _ _ hX
    refine TwistedDiamondAnnihilation.base hC hJetGapDef3 n fun a v => ?_
    have : v = 0 := by rw [← one_smul A v]; exact hX 1 (by simp) v
    rw [this, smul_zero]
  | succ k ih =>
    intro X _ _ hfin hJ hX
    set N : Submodule A X := Ideal.span (Set.range η) ^ k • ⊤
    have hkill : (𝒞.I ^ 𝒞.κ n • ⊤ : Submodule A X) = ⊥ := by
      rw [hC.I, hC.κ]; exact (killed_iff _).2 hJ
    obtain ⟨hf, hg, hE⟩ := 𝒞.exact n N X (X ⧸ N) N.subtype N.mkQ hfin hkill Subtype.val_injective
      (Submodule.mkQ_surjective N) (LinearMap.exact_subtype_mkQ N)
    have hgf : ∀ a, Classicality.fm (𝒞.F n) N.mkQ (Classicality.fm (𝒞.F n) N.subtype a) = 0 := fun a => (hE _).2 ⟨a, rfl⟩
    have hex : ∀ y, Classicality.fm (𝒞.F n) N.mkQ y = 0 → ∃ a, Classicality.fm (𝒞.F n) N.subtype a = y := fun y hy => (hE y).1 hy
    have hw : ∀ i (v : ((𝒞.F n).obj (ModuleCat.of A X)).V), TwistedDiamondAnnihilation.twistedDiamond J η 𝒬 c n i ^ (l ^ n) • v = v := fun i v => by
      rw [TwistedDiamondAnnihilation.twistedDiamond_pow hu, one_smul]
    have hB := TwistedDiamondAnnihilation.base (X := N) hC hJetGapDef3 n (c := c) fun a v =>
      sub_kill _ k hX (η a) (Ideal.subset_span ⟨a, rfl⟩) v
    have hQ := ih (X ⧸ N) (Finite.of_surjective _ (Submodule.mkQ_surjective N))
      (fun x hx => quo_kill N x fun v => by rw [hJ x hx v]; exact Submodule.zero_mem _)
      (fun x hx => quo_kill N x fun v => Submodule.smul_mem_smul hx Submodule.mem_top)
    exact ⟨good_ext _ _ hf hg hgf hex hw hB.1 hQ.1, NormKernelConditions.normKernelLeRange_of_extension _ _ hf hg hgf hex hw hQ.1 hB.2 hQ.2⟩
end
end NormFunctor.AnnihilationDevissage
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants CategoryTheory
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

noncomputable section
namespace NormFunctor.ReductionBijectivity

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {A : Type} [CommRing A] [Algebra (OE E) A] {J : Ideal A}
  {η : Fin h → A} {F : Type} [Field F] [NumberField F] {q m : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData F l q U}
  {ℋ Γ Z : Type} [Group ℋ] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {𝒬 : Classicality.GlobalLevelData Λ m ℋ}
  {𝒞 : Classicality.PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → Classicality.CoefficientReduction Λ J n X)}
  (hC : Classicality.IsC 𝒬 J Γ Z 𝒞 e) (n : ℕ)
include hC

abbrev idealPowQuotientMk (J : Ideal A) (k : ℕ) (X : Type) [AddCommGroup X] [Module A X] : X →ₗ[A] X ⧸ (J ^ k • ⊤ : Submodule A X) :=
  (J ^ k • ⊤ : Submodule A X).mkQ

omit hC in
theorem red_bij (J : Ideal A) (k : ℕ) (X : Type) [AddCommGroup X] [Module A X] :
    Function.Bijective ((Classicality.moduleReductionFunctor (J ^ k)).map (ModuleCat.ofHom (idealPowQuotientMk J k X))).hom := by
  set N : Submodule A X := J ^ k • ⊤
  have hk : ∀ x ∈ J ^ k, ∀ v : X ⧸ N, x • v = 0 :=
    fun x hx => AnnihilationDevissage.quo_kill N x fun v => Submodule.smul_mem_smul hx Submodule.mem_top
  refine ⟨?_, fun w => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    induction v using Submodule.Quotient.induction_on with
    | _ v =>
      have h1 : (Submodule.Quotient.mk (N.mkQ v) : (X ⧸ N) ⧸ (J ^ k • ⊤ : Submodule A (X ⧸ N))) = 0 := hv
      rw [Submodule.Quotient.mk_eq_zero, (AnnihilationDevissage.killed_iff _).2 hk, Submodule.mem_bot] at h1
      show (Submodule.Quotient.mk v : X ⧸ N) = 0
      exact h1
  · induction w using Submodule.Quotient.induction_on with
    | _ w =>
      induction w using Submodule.Quotient.induction_on with
      | _ w => exact ⟨Submodule.Quotient.mk w, rfl⟩

theorem bijective_fm_projJ (X : Type) [AddCommGroup X] [Module A X] : Function.Bijective (Classicality.fm (𝒞.F n) (idealPowQuotientMk J (Λ.κ n) X)) := by
  have hρ := red_bij J (Λ.κ n) X
  have hnat : ∀ v z, e n (ModuleCat.of A (X ⧸ (J ^ Λ.κ n • ⊤ : Submodule A X))) (Classicality.fm (𝒞.F n) (idealPowQuotientMk J (Λ.κ n) X) v) z =
      ((Classicality.moduleReductionFunctor (J ^ Λ.κ n)).map (ModuleCat.ofHom (idealPowQuotientMk J (Λ.κ n) X))).hom (e n (ModuleCat.of A X) v z) :=
    fun v z => hC.nat n (ModuleCat.ofHom (idealPowQuotientMk J (Λ.κ n) X)) v z
  refine ⟨fun v v' hv => hC.inj n _ (funext fun z => hρ.1 ?_), fun w => ?_⟩
  · rw [← hnat, ← hnat, hv]
  · set f := e n (ModuleCat.of A (X ⧸ (J ^ Λ.κ n • ⊤ : Submodule A X))) w
    have hf := (hC.rng n _ f).1 ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := (hC.rng n (ModuleCat.of A X) (fun z => Function.surjInv hρ.2 (f z))).2
      fun k hk z => by simp only [hf k hk z]
    refine ⟨v, hC.inj n _ (funext fun z => ?_)⟩
    rw [hnat, hv]
    exact Function.surjInv_eq hρ.2 (f z)

def equivJ (X : Type) [AddCommGroup X] [Module A X] :
    ((𝒞.F n).obj (ModuleCat.of A X)).V ≃ₗ[𝒬.R J n] ((𝒞.F n).obj (ModuleCat.of A (X ⧸ (J ^ Λ.κ n • ⊤ : Submodule A X)))).V :=
  LinearEquiv.ofBijective (Classicality.fm (𝒞.F n) (idealPowQuotientMk J (Λ.κ n) X)) (bijective_fm_projJ hC n X)
end
end NormFunctor.ReductionBijectivity
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants CategoryTheory
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

noncomputable section
namespace NormFunctor.CohomologicalTrivialityLevel

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {A : Type} [CommRing A] [Algebra (OE E) A] {J : Ideal A}
  {η : Fin h → A} {F : Type} [Field F] [NumberField F] {q m : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData F l q U}
  {ℋ Γ Z : Type} [Group ℋ] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z] {𝒬 : Classicality.GlobalLevelData Λ m ℋ}
  {c : ℕ → Classicality.PlaceRankIndex q m → Fin h → Classicality.LaurentRingAtQ (OE E) q m}
  {𝒞 : Classicality.PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → Classicality.CoefficientReduction Λ J n X)}
  (hC : Classicality.IsC 𝒬 J Γ Z 𝒞 e) (hJetGapDef3 : 𝒬.Tame Z) (hη : ∀ a, η a ∈ J) (n : ℕ)
  (hu : ∀ k, (1 + 𝒬.P J η c n k) ^ (l ^ n) = 1)
include hC hJetGapDef3 hη hu

theorem cohomologicallyTrivial_of_finite (X : Type) [AddCommGroup X] [Module A X] (hX : Finite X) :
    firstHomologyVanishesAll (TwistedDiamondAnnihilation.twistedDiamond J η 𝒬 c n) (l ^ n) ((𝒞.F n).obj (ModuleCat.of A X)).V ∧
      NormKernelConditions.normKernelLeRange (TwistedDiamondAnnihilation.twistedDiamond J η 𝒬 c n) (l ^ n) ((𝒞.F n).obj (ModuleCat.of A X)).V := by
  set N : Submodule A X := J ^ Λ.κ n • ⊤
  have hk : ∀ x ∈ J ^ Λ.κ n, ∀ v : X ⧸ N, x • v = 0 :=
    fun x hx => AnnihilationDevissage.quo_kill N x fun v => Submodule.smul_mem_smul hx Submodule.mem_top
  have hle : Ideal.span (Set.range η) ^ Λ.κ n ≤ J ^ Λ.κ n :=
    Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 hη)) _
  obtain ⟨hA, hB⟩ := AnnihilationDevissage.devis hC hJetGapDef3 n hu (Λ.κ n) (X ⧸ N) (Finite.of_surjective _ (Submodule.mkQ_surjective N)) hk
    fun x hx => hk x (hle hx)
  exact ⟨NormKernelConditions.goodA_equiv (ReductionBijectivity.equivJ hC n X) hA, NormKernelConditions.normKernelLeRange_of_linearEquiv (ReductionBijectivity.equivJ hC n X) hB⟩

theorem cohomologicalTriviality_at_level : Classicality.CTv (𝒞.F n) (l ^ n) (𝒬.δ J n) (𝒬.P J η c n) := by
  refine ⟨TwistedDiamondAnnihilation.yInv J η 𝒬 c n, fun X hX => ⟨fun k v => ⟨by rw [TwistedDiamondAnnihilation.yInv_mul_one_add hu, one_smul], ?_⟩, fun S k hk v => ?_⟩⟩
  · exact (congrArg (· • v) (TwistedDiamondAnnihilation.twistedDiamond_pow hu k)).trans (one_smul _ v)
  obtain ⟨hA, hB⟩ := cohomologicallyTrivial_of_finite hC hJetGapDef3 hη n hu X hX
  have hkS : k ∉ (Finset.univ.filter (· ∈ S)) := fun h => hk (Finset.mem_filter.1 h).2
  have hiff := fun x => PowerSubOneElimination.elim_memAugmentationSpan (V := ((𝒞.F n).obj X).V) (𝒬.δ J n) (𝒬.P J η c n) (TwistedDiamondAnnihilation.yInv J η 𝒬 c n)
    (TwistedDiamondAnnihilation.yInv_mul_one_add hu) S x
  induction v using Submodule.Quotient.induction_on with
  | _ x =>
  constructor
  · intro h1
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hiff] at h1
    obtain ⟨c', hc'⟩ := hA (Finset.univ.filter (· ∈ S)) k hkS x h1
    refine ⟨Submodule.Quotient.mk c', ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hiff]
    exact hc'
  · intro h1
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hiff] at h1
    obtain ⟨c', hc'⟩ := hB (Finset.univ.filter (· ∈ S)) k hkS x h1
    refine ⟨Submodule.Quotient.mk c', ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hiff]
    exact hc'
end
end NormFunctor.CohomologicalTrivialityLevel
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants CategoryTheory
open scoped Classical

noncomputable section
namespace NormFunctor.QuotientFunctorExactness

section
variable {R Γ : Type} [CommRing R] [Group Γ]

theorem quoR_additive (I : Ideal R) : (Classicality.idealQuotientRepFunctor (Γ := Γ) I).Additive := ⟨fun {M N f g} => by
  ext v
  induction v using Submodule.Quotient.induction_on with
  | _ v => rfl⟩

theorem elimination_univ_eq {ι : Type} (δ : ι → Rˣ) (P : ι → R) : Classicality.relationIdealOn δ P Set.univ = NormFunctor.diamondEliminationIdeal δ P := by
  rw [Classicality.relationIdealOn, NormFunctor.diamondEliminationIdeal, Set.image_univ]
end

section
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (I : Ideal R)

theorem fm_quoR_quotient_mk {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N) (x) :
    Classicality.fm (F ⋙ Classicality.idealQuotientRepFunctor I) φ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (Classicality.fm F φ x) := rfl

theorem smul_quo (s : A →+* R) (hs : ∀ (M : Type) [AddCommGroup M] [Module A M] (a : A) v,
      Classicality.fm F (a • LinearMap.id : M →ₗ[A] M) v = s a • v)
    (M : Type) [AddCommGroup M] [Module A M] (a : A) (v) :
    Classicality.fm (F ⋙ Classicality.idealQuotientRepFunctor I) (a • LinearMap.id : M →ₗ[A] M) v = s a • v := by
  induction v using Submodule.Quotient.induction_on with
  | _ x => rw [fm_quoR_quotient_mk, hs]; rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] (δ : ι → Rˣ) (P y : ι → R) (hy : ∀ k, y k * (1 + P k) = 1)
include hy

theorem quo_exact {M N L : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]
    (φ : M →ₗ[A] N) (ψ : N →ₗ[A] L) (hf : Function.Injective (Classicality.fm F φ)) (hg : Function.Surjective (Classicality.fm F ψ))
    (hE : Function.Exact (Classicality.fm F φ) (Classicality.fm F ψ)) {K : ℕ}
    (hw : ∀ i (v : (F.obj (ModuleCat.of A N)).V), ((δ i : R) * y i) ^ K • v = v)
    (hG : firstHomologyVanishesAll (fun k => (δ k : R) * y k) K (F.obj (ModuleCat.of A L)).V) :
    Function.Injective (Classicality.fm (F ⋙ Classicality.idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal δ P)) φ) ∧ Function.Surjective (Classicality.fm (F ⋙ Classicality.idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal δ P)) ψ) ∧
      Function.Exact (Classicality.fm (F ⋙ Classicality.idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal δ P)) φ) (Classicality.fm (F ⋙ Classicality.idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal δ P)) ψ) := by
  have hgf : ∀ a, Classicality.fm F ψ (Classicality.fm F φ a) = 0 := fun a => (hE _).2 ⟨a, rfl⟩
  have hex : ∀ v, Classicality.fm F ψ v = 0 → ∃ a, Classicality.fm F φ a = v := fun v hv => (hE v).1 hv
  have hiff : ∀ {V : Type} [AddCommGroup V] [Module R V] (x : V),
      x ∈ (NormFunctor.diamondEliminationIdeal δ P • ⊤ : Submodule R V) ↔ memAugmentationSpan (fun k => (δ k : R) * y k) Finset.univ x := by
    intro V _ _ x
    rw [← elimination_univ_eq, PowerSubOneElimination.elim_memAugmentationSpan δ P y hy Set.univ x]
    simp only [Set.mem_univ, Finset.filter_true]
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_, fun v => ?_⟩
  · induction v using Submodule.Quotient.induction_on with
    | _ x =>
      have hv' : (Submodule.Quotient.mk (Classicality.fm F φ x) : (F.obj (ModuleCat.of A N)).V ⧸ (NormFunctor.diamondEliminationIdeal δ P • ⊤ : Submodule R _)) = 0 := hv
      rw [Submodule.Quotient.mk_eq_zero, hiff] at hv'
      show (Submodule.Quotient.mk x : (F.obj (ModuleCat.of A M)).V ⧸ (NormFunctor.diamondEliminationIdeal δ P • ⊤ : Submodule R _)) = 0
      rw [Submodule.Quotient.mk_eq_zero, hiff]
      exact inj_all _ _ hf hg hgf hex hw (fun S l hl => hG S l hl) Finset.univ x hv'
  · induction v using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨u, rfl⟩ := hg x
      exact ⟨Submodule.Quotient.mk u, rfl⟩
  · induction v using Submodule.Quotient.induction_on with
    | _ x =>
      show (Submodule.Quotient.mk (Classicality.fm F ψ x) : (F.obj (ModuleCat.of A L)).V ⧸ (NormFunctor.diamondEliminationIdeal δ P • ⊤ : Submodule R _)) = 0 ↔ _
      rw [Submodule.Quotient.mk_eq_zero, hiff]
      constructor
      · intro hx
        obtain ⟨j, hj, hgj⟩ := memAugmentationSpan_lift _ hg hx
        obtain ⟨a, ha⟩ := hex (x - j) (by rw [map_sub, hgj, sub_self])
        refine ⟨Submodule.Quotient.mk a, ?_⟩
        show (Submodule.Quotient.mk (Classicality.fm F φ a) : (F.obj (ModuleCat.of A N)).V ⧸ (NormFunctor.diamondEliminationIdeal δ P • ⊤ : Submodule R _)) = Submodule.Quotient.mk x
        rw [ha, Submodule.Quotient.eq, sub_sub_cancel_left]
        exact Submodule.neg_mem _ ((hiff _).2 hj)
      · rintro ⟨a, ha⟩
        induction a using Submodule.Quotient.induction_on with
        | _ a =>
          have ha' : (Submodule.Quotient.mk (Classicality.fm F φ a) : (F.obj (ModuleCat.of A N)).V ⧸ (NormFunctor.diamondEliminationIdeal δ P • ⊤ : Submodule R _)) = Submodule.Quotient.mk x := ha
          rw [Submodule.Quotient.eq] at ha'
          have := memAugmentationSpan_map (Classicality.fm F ψ) ((hiff _).1 ha')
          rw [map_sub, hgf, zero_sub] at this
          simpa using memAugmentationSpan_neg this
end
end NormFunctor.QuotientFunctorExactness
end
end
section

open ChangeOfWeight.CommutingOperatorCoinvariants CategoryTheory
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

noncomputable section
namespace NormFunctor.C

theorem zEExM : Classicality.T.EEx := by
  intro l _ h
  refine ⟨fun k => k, ?_⟩
  intro E _ A _ _ J η F' _ _ q m U Λ ℋ Γ Z _ _ _ _ _ 𝒬 hη hO _ hslow hJetGapDef3 𝒞 e hC c
  have hκ : ∀ n, Λ.κ n ≤ n + 1 := fun n => (hslow n).elim (fun h => by omega) (fun (h : Λ.κ n ≤ n) => by omega)
  have hu : ∀ n k, (1 + 𝒬.P J η c n k) ^ (l ^ n) = 1 := fun n k => DiamondPowerMembership.one_add_P J 𝒬 n hη hO (hκ n) c k
  refine ⟨{
      s := 𝒞.s
      I := 𝒞.I
      κ := 𝒞.κ
      lim := 𝒞.lim
      F := fun n => 𝒞.F n ⋙ Classicality.idealQuotientRepFunctor (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n))
      add := fun n => by
        have := 𝒞.add n
        have := QuotientFunctorExactness.quoR_additive (Γ := Γ) (NormFunctor.diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n))
        infer_instance
      smul := fun n M _ _ a v => QuotientFunctorExactness.smul_quo (𝒞.F n) _ (𝒞.s n) (𝒞.smul n) M a v
      exact := fun n M N L _ _ _ _ _ _ φ ψ hN hk hφ hψ hE => ?_ },
    ⟨rfl, rfl, rfl, fun n => rfl, fun n => CohomologicalTrivialityLevel.cohomologicalTriviality_at_level hC hJetGapDef3 hη n (hu n)⟩⟩
  obtain ⟨hf, hg, hE'⟩ := 𝒞.exact n M N L φ ψ hN hk hφ hψ hE
  have hL : Finite L := Finite.of_surjective ψ hψ
  exact QuotientFunctorExactness.quo_exact (𝒞.F n) (𝒬.δ J n) (𝒬.P J η c n) (TwistedDiamondAnnihilation.yInv J η 𝒬 c n) (TwistedDiamondAnnihilation.yInv_mul_one_add (hu n)) φ ψ hf hg hE'
    (K := l ^ n) (fun i v => by
      show TwistedDiamondAnnihilation.twistedDiamond J η 𝒬 c n i ^ (l ^ n) • v = v
      rw [TwistedDiamondAnnihilation.twistedDiamond_pow (hu n), one_smul]) (CohomologicalTrivialityLevel.cohomologicallyTrivial_of_finite hC hJetGapDef3 hη n (hu n) L hL).1

end NormFunctor.C
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace C
def LatExU : Prop := AllG fun L _ _ m l _ ι => ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧
  ∀ wt : (L →+* ℂ) → Fin m → ℤ, (∀ τ, Antitone (wt τ)) →
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (ρC : Representation ℂ (GLq L m) V), AutomorphicCohomology.IsWt wt ρC ∧
    ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E → ∀ J : LvJ L m, IsLev J →
      ∃ (d : ℕ) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)), LatOf ι ρC W
end C
end NormFunctor
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
def WtNu {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (L : Fld) [NumberField L] (ν : HodgeTateWeightFamily l) (wt : (L →+* ℂ) → Fin m → ℤ) : Prop :=
  ∀ π : Cusp L (Fin m), π.Wt wt → ∀ j : Qb →+* Ql l,
    π.inf (rsC L (ι.toRingHom.comp j)) = (ν j).map fun a : ℤ => ((hf m : ℤ) : ℂ) / 2 - (a : ℂ)
namespace C
def AutWtN : Prop := RegularReciprocity.St.GaloisRepExistsConjUnramified → ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (ι : Ql l ≃+* ℂ) (μ : HodgeTateWeightFamily l) (L : Fld) [NumberField L]
  [IsCMField L] (R' : Rep m (Ol l)) (π' : Cusp L (Fin m)), 1 < m → DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf m) μ R' π' → Irr (Gal L) (gen R') →
  (∃ wt : (L →+* ℂ) → Fin m → ℤ, π'.Wt wt) ∧
    ∀ w P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P → (π'.loc w).Sph → (π'.loc (UnitaryLift.cP w)).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))
def EndN : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (ι : Ql l ≃+* ℂ) (ν : HodgeTateWeightFamily l) (L : Fld) [NumberField L] [IsCMField L]
  (R : Rep m (Ol l)) (π : Cusp L (Fin m)) (wt : (L →+* ℂ) → Fin m → ℤ), 0 < m → DworkFamily.IsRegularHodgeTate m ν → π.Wt wt → WtNu ι L ν wt →
  IsAttachedHalfExponent π ι (hf m) R → ∃ (e : ℤ) (π₀ : Cusp L (Fin m)), DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι e ν R π₀ ∧
    ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π₀ P
def GramU : Prop := DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage → ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) (R' : Rep m (Ol l)), Fd K → IsRep (Gal K) R' →
  DeRhamReciprocity.IsIrreducibleOnCyclotomicTower K R' → ∃ (a : ℕ) (Y : Fld), DeRhamReciprocity.IsAvoidField K Y ∧ ∀ L : Fld, K ≤ L → FiniteDimensional ℚ L → LinearlyDisjointFromGalois K L Y →
    ∃ g : Fin m × Fin m → G, (∀ k, g k ∈ CyclotomicTowerGroup l L) ∧
      ‖(l : Ql l)‖ ^ a ≤ ‖(Matrix.of fun k k' => ((gen R' (g k * g k')).val.trace : Ql l)).det‖
end C
end NormFunctor
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace C
def PreFld2 : Prop := ∀ (K Y : Fld) (B : Finset ℕ) (l N : ℕ), l.Prime → Fd K → DeRhamReciprocity.IsAvoidField K Y →
  ∃ L E₀ k₀ k₁ : Fld, DeRhamReciprocity.Ext K L Y ∧ GalOver (kp K) L ∧ UnitarySimilitudeShimura.Base L E₀ ∧ N ≤ Module.finrank ℚ (kp L) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Dec P ≤ Gal E₀) ∧
    k₀ ≤ kp L ∧ Module.finrank ℚ k₀ = 2 ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₀) ∧
    k₁ ≤ kp L ∧ N ≤ Module.finrank ℚ k₁ ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₁
end C
end NormFunctor
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace NormFunctor.GramMatrixNonvanishing
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

lemma gen_mul {H : Subgroup G} {R : Rep m (Ol l)} (hR : IsRep H R) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (gen R (a * b)).val = (gen R a).val * (gen R b).val := by
  unfold gen; rw [hR.1 a ha b hb, map_mul]; rfl

lemma gram_ne {K : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal K) R) (hI : DeRhamReciprocity.IsIrreducibleOnCyclotomicTower K R) :
    ∃ g : Fin m × Fin m → G, (∀ k, g k ∈ Gal K ∧ eps l (g k) = 1) ∧
      (Matrix.of fun k k' => ((gen R (g k * g k')).val.trace : Ql l)).det ≠ 0 := by
  let f : DeRhamReciprocity.CyclotomicTowerGalois l K → Matrix (Fin m) (Fin m) (Ql l) := fun x => (gen R x.1).val
  have hs : Submodule.span (Ql l) (Set.range f) = ⊤ := by
    have : Set.range f = (fun g => (gen R g).val) '' DeRhamReciprocity.CyclotomicTowerGalois l K := by
      ext X; constructor
      · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
    rw [this]; exact hI
  obtain ⟨g, hg⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.ex_gram hs
  refine ⟨fun k => (g k).1, fun k => (g k).2, ?_⟩
  have e : (Matrix.of fun k k' => ((gen R ((g k).1 * (g k').1)).val.trace : Ql l)) =
      Matrix.of fun a b => (f (g a) * f (g b)).trace := by
    ext a b; simp only [Matrix.of_apply, f]; rw [gen_mul hR (g a).2.1 (g b).2.1]
  rw [e]; exact hg

theorem gramU : NormFunctor.C.GramU := by
  intro hF l _ m K R' hK hR hI
  obtain ⟨g, hg, hD⟩ := gram_ne hR hI
  set D := (Matrix.of fun k k' => ((gen R' (g k * g k')).val.trace : Ql l)).det
  have hl : ‖(l : Ql l)‖ < 1 := LocalLiftingRing.norm_l (l := l)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ‖(l : Ql l)‖ ^ a < ‖D‖ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hD) hl
  obtain ⟨Y, hY, -, hL⟩ := hF l K Unit (fun _ => m) (fun _ => R') (⊥ : Fld) hK (fun _ => hR) inferInstance
  refine ⟨a, Y, hY, fun L hKL hfL hd => ?_⟩
  have hGL : Gal L ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti hKL
  choose h hh using fun k => hL L hKL hfL hd (g k) (hg k).1
  refine ⟨h, fun k => NormFunctor.GaloisPointApproximation₂.mem_hinf_of_eps_eq_one (hh k).1 (((hh k).2.1).trans (hg k).2), ?_⟩
  have e : ∀ k k', (gen R' (h k * h k')).val = (gen R' (g k * g k')).val := by
    intro k k'
    rw [gen_mul hR (hGL (hh k).1) (hGL (hh k').1), gen_mul hR (hg k).1 (hg k').1]
    simp only [gen, (hh k).2.2.2 (), (hh k').2.2.2 ()]
  simp only [e]
  exact ha.le
end NormFunctor.GramMatrixNonvanishing
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory MvPolynomial

noncomputable section
namespace NormFunctor.TowerAnnihilatorIdeal

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem tower_annihilates_mul_left (T : ComplexTower₂ R) (j : ℕ) {b : ∀ n, R n} (c : ∀ n, R n) (h : T.KillsCohomology₂ U j b) : T.KillsCohomology₂ U j (c * b) :=
  fun i => (h i).mono fun n hn x => by rw [Pi.mul_apply, mul_smul, hn x, smul_zero]

theorem tower_annihilates_add (T : ComplexTower₂ R) (j : ℕ) {b b' : ∀ n, R n} (h : T.KillsCohomology₂ U j b) (h' : T.KillsCohomology₂ U j b') : T.KillsCohomology₂ U j (b + b') :=
  fun i => ((h i).and (h' i)).mono fun n hn x => by rw [Pi.add_apply, add_smul, hn.1 x, hn.2 x, add_zero]
end

theorem hcKill {S : Type} [CommRing S] (C : NonnegCochainComplex S) (s : S) (h : ∀ j (v : C.X j), s • v = 0) (j : ℕ) (x : ComplexCohomology C j) :
    s • x = 0 := by
  refine Submodule.Quotient.induction_on _ x fun v => ?_
  have hv : s • v = 0 := Subtype.ext (h j v.1)
  exact (Submodule.Quotient.mk_smul ((C.B j).submoduleOf (LinearMap.ker (C.d j))) s v).symm.trans
    (by rw [hv]; rfl)

theorem smul_cochain_eq_zero₂ {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (N : Rep.{0} T Γ) (s : T)
    (h : ∀ v : N.V, s • v = 0) (j : ℕ) (v : (cyC 𝒜 ℬ N).X j) : s • v = 0 :=
  Subtype.ext (funext fun y => h (v.1 y))

theorem indKill {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
    (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (M : FiniteCoefficientModule A P.Δ) (r : R) (h : ∀ X (v : (F.obj X).V), r • v = 0)
    (f : (indRep P F M).V) : (MvPolynomial.C r : MvPolynomial σ R) • f = 0 := by
  have e : indA P F M (MvPolynomial.C r) = algebraMap R _ r := by
    rw [← MvPolynomial.algebraMap_eq]; exact (indA P F M).commutes r
  have h2 : indA P F M (MvPolynomial.C r) (show IndS P F M from f) = 0 := by
    rw [e, Module.algebraMap_end_apply]
    exact Subtype.ext (funext fun g => h _ ((show IndS P F M from f).1 g))
  exact h2

theorem quoKill {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] (G : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (𝔞 : Ideal R)
    {r : R} (hr : r ∈ 𝔞) (X : ModuleCat.{0} A) (v : ((G ⋙ idealQuotientRepFunctor 𝔞).obj X).V) : r • v = 0 := by
  refine Submodule.Quotient.induction_on _ v fun w => ?_
  exact (Submodule.Quotient.mk_smul (𝔞 • ⊤ : Submodule R (G.obj X).V) r w).symm.trans
    ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hr Submodule.mem_top))

theorem eqKill {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] {F G : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (𝔞 : Ideal R)
    (hF : F = G ⋙ idealQuotientRepFunctor 𝔞) {r : R} (hr : r ∈ 𝔞) (X : ModuleCat.{0} A) (v : (F.obj X).V) : r • v = 0 := by
  subst hF; exact quoKill G 𝔞 hr X v

theorem mapKill {R σ : Type} [CommRing R] (N : Type) [AddCommGroup N] [Module (MvPolynomial σ R) N] (𝔞 : Ideal R)
    (h : ∀ r ∈ 𝔞, ∀ v : N, (MvPolynomial.C r : MvPolynomial σ R) • v = 0) {p : MvPolynomial σ R}
    (hp : p ∈ 𝔞.map MvPolynomial.C) (v : N) : p • v = 0 := by
  have hle : 𝔞.map MvPolynomial.C ≤ Module.annihilator (MvPolynomial σ R) N :=
    Ideal.map_le_iff_le_comap.2 fun r hr => Module.mem_annihilator.2 (h r hr)
  exact Module.mem_annihilator.1 (hle hp) v

section
variable {A Γ 𝒢 σ Y ι : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {𝒞 ℰ : PrimeToPFunctor A Γ U R} {M : ℕ → ℕ} {δ : ∀ n, ι → (R n)ˣ} {Pl : ∀ n, ι → R n}

theorem tower_annihilates_of_mem_elimIdeal (hE : IsElim 𝒞 ℰ M δ Pl) (P : HeckeMonoidDatum Γ 𝒢 σ) (V : ProfiniteCoefficientModule A P.Δ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
    (e : ∀ n, MvPolynomial σ (R n)) (he : ∀ n, e n ∈ (NormFunctor.diamondEliminationIdeal (δ n) (Pl n)).map MvPolynomial.C) (j : ℕ) :
    ((ℰ.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j e :=
  fun i => Eventually.of_forall fun n x =>
    hcKill _ _ (fun j' v => smul_cochain_eq_zero₂ 𝒜 ℬ _ _ (fun w => mapKill _ _ (fun r hr w' =>
      indKill P (ℰ.F n) (V.q i) r (eqKill _ (hE.F n) hr) w') (he n) w) j' v) j x

end

theorem mulSup {R : Type} [CommRing R] {A B Z : Ideal R} {a b : R} (ha : a ∈ A ⊔ Z) (hb : b ∈ B ⊔ Z) :
    a * b ∈ A * B ⊔ Z := by
  obtain ⟨a₁, ha₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b₁, hb₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hb
  exact Submodule.mem_sup.2 ⟨a₁ * b₁, Ideal.mul_mem_mul ha₁ hb₁, a₁ * z₂ + z₁ * (b₁ + z₂),
    Z.add_mem (Z.mul_mem_left _ hz₂) (Z.mul_mem_right _ hz₁), by ring⟩

theorem prodSup {R κ : Type} [CommRing R] (s : Finset κ) (J : κ → Ideal R) (Z : Ideal R) (b : κ → R)
    (h : ∀ i ∈ s, b i ∈ J i ⊔ Z) : ∏ i ∈ s, b i ∈ (∏ i ∈ s, J i) ⊔ Z := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top]; exact Ideal.mem_sup_left Submodule.mem_top
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mulSup (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem powSup {R : Type} [CommRing R] {A Z : Ideal R} {x : R} (hx : x ∈ A ⊔ Z) (N : ℕ) : x ^ N ∈ A ^ N ⊔ Z := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, pow_succ]; exact mulSup ih hx

theorem powSub {R : Type} [CommRing R] (I : Ideal R) {x x' : R} (h : x - x' ∈ I) (a : ℕ) : x ^ a - x' ^ a ∈ I := by
  rw [← Ideal.Quotient.eq] at h ⊢
  rw [map_pow, map_pow, h]

end NormFunctor.TowerAnnihilatorIdeal
end
end
section

open ChangeOfWeight Classicality Filter CategoryTheory MvPolynomial

noncomputable section
namespace NormFunctor.TowerAnnihilationCondition

theorem keyCond (h1 : ChangeOfWeight.T.VShiftM) (h2 : Classicality.T.NormsTransferKilling) {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢]
    [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] {W : Type} [Group W] [Fintype W]
    [∀ n, MulSemiringAction W (R n)] {ι : Type} [Fintype ι] {𝒞 ℰ : PrimeToPFunctor A Γ U R} {𝒟 : PrimeToPFunctor A Γ U fun n => InvariantRing (R n) W}
    {M : ℕ → ℕ} {δ : ∀ n, ι → (R n)ˣ} {Pl : ∀ n, ι → R n}
    {sW : ∀ n, W → ∀ X, ((ℰ.F n).obj X).V →+ ((ℰ.F n).obj X).V} {iN : ∀ n X, ((𝒟.F n).obj X).V →+ ((ℰ.F n).obj X).V}
    {P : HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {V : ProfiniteCoefficientModule A P.Δ} {s N D : ℕ} (g : ∀ n, MvPolynomial σ (InvariantRing (R n) W))
    (𝔍 : Fin (s + 1) → ∀ n, Ideal (MvPolynomial σ (R n))) (𝔄 : Ideal (∀ n, MvPolynomial σ (InvariantRing (R n) W)))
    (hE : IsElim 𝒞 ℰ M δ Pl) (hN : IsNorm ℰ 𝒟 sW iN) (hV : 𝒞.Sees V)
    (hEt : ∀ j, D < j → ((ℰ.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j 1)
    (hDS : ∀ b : ∀ n, MvPolynomial σ (R n), (∀ n, b n ∈ (Ideal.span {upW W σ R g n} * ∏ i, 𝔍 i n) ^ N) →
      ∀ j, ((𝒞.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j b)
    (hrad : ∀ f, (∀ j, ((𝒟.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j f) → f ∈ 𝔄.radical)
    (b : Fin (s + 1) → ∀ n, MvPolynomial σ (InvariantRing (R n) W))
    (hb : ∀ i n, upW W σ R (b i) n ∈ 𝔍 i n ⊔ (NormFunctor.diamondEliminationIdeal (δ n) (Pl n)).map C) :
    (Fintype.card W : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) * (g * ∏ i, b i) ∈ 𝔄.radical := by
  set y := g * ∏ i, b i with hydef
  have hy : ∀ n, upW W σ R y n ^ N ∈
      (Ideal.span {upW W σ R g n} * ∏ i, 𝔍 i n) ^ N ⊔ (NormFunctor.diamondEliminationIdeal (δ n) (Pl n)).map C := by
    intro n
    have e1 : upW W σ R y n = upW W σ R g n * ∏ i, upW W σ R (b i) n := by
      rw [hydef, map_mul, map_prod, Pi.mul_apply, Finset.prod_apply]
    rw [e1]
    exact TowerAnnihilatorIdeal.powSup (TowerAnnihilatorIdeal.mulSup (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      (TowerAnnihilatorIdeal.prodSup _ _ _ _ fun i _ => hb i n)) N
  choose f hf e he hfe using fun n => Submodule.mem_sup.1 (hy n)
  have hVS := h1 A Γ 𝒢 σ Y U R 𝒞 ℰ P 𝒜 ℬ ι M δ Pl V f (D + 1) hE hV fun j _ => hDS f hf j
  set a := (D + 1 + 1) ^ Fintype.card ι with ha
  have hfa : ∀ j, ((ℰ.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j (f ^ a) := by
    intro j
    rcases lt_or_ge j (D + 1) with hj | hj
    · exact hVS j hj
    · simpa using TowerAnnihilatorIdeal.tower_annihilates_mul_left _ j (f ^ a) (hEt j (by omega))
  have hr : ∀ n, upW W σ R y n ^ (N * a) - f n ^ a ∈ (NormFunctor.diamondEliminationIdeal (δ n) (Pl n)).map C := by
    intro n
    rw [pow_mul, ← hfe n]
    exact TowerAnnihilatorIdeal.powSub _ (by rw [add_sub_cancel_left]; exact he n) a
  have hya : ∀ j, ((ℰ.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j (upW W σ R (y ^ (N * a))) := by
    intro j
    have h0 := TowerAnnihilatorIdeal.tower_annihilates_add _ j (hfa j) (TowerAnnihilatorIdeal.tower_annihilates_of_mem_elimIdeal hE P V 𝒜 ℬ _ hr j)
    convert h0 using 1
    funext n
    rw [map_pow, Pi.pow_apply, Pi.add_apply, Pi.pow_apply]
    ring
  have hk : ∀ j, ((𝒟.tw P V).cy 𝒜 ℬ).KillsCohomology₂ U j ((Fintype.card W : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) * y ^ (N * a)) :=
    fun j => (h2 A Γ 𝒢 σ Y U R ℰ P 𝒜 ℬ W 𝒟 sW iN V [] j hN).1 (y ^ (N * a)) (hya j)
  have hm := hrad _ hk
  refine (Ideal.radical_isRadical 𝔄) ⟨N * a + 1, ?_⟩
  have e3 : ((Fintype.card W : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) * y) ^ (N * a + 1) =
      (Fintype.card W : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) ^ (N * a) * y *
        ((Fintype.card W : ∀ n, MvPolynomial σ (InvariantRing (R n) W)) * y ^ (N * a)) := by ring
  rw [e3]; exact Ideal.mul_mem_left _ _ hm

end NormFunctor.TowerAnnihilationCondition
end
end
section

open MvPolynomial

noncomputable section
namespace NormFunctor.PolynomialFixedSubring
variable {W σ S : Type} [Group W] [CommRing S] [MulSemiringAction W S]

theorem smulMap (w : W) (p : MvPolynomial σ S) : w • p = map (MulSemiringAction.toRingHom W S w) p := by
  ext m; simp [coeff_map]

def coeffMulSemiringAction (W σ S : Type) [Group W] [CommRing S] [MulSemiringAction W S] : MulSemiringAction W (MvPolynomial σ S) :=
  { (inferInstance : DistribMulAction W (MvPolynomial σ S)) with
    smul_one := fun w => by rw [smulMap, map_one]
    smul_mul := fun w p q => by rw [smulMap, smulMap, smulMap, map_mul] }

abbrev FixedPolynomialSubring (W σ S : Type) [Group W] [CommRing S] [MulSemiringAction W S] : Subring (MvPolynomial σ S) :=
  letI := coeffMulSemiringAction W σ S
  FixedPoints.subring (MvPolynomial σ S) W

theorem memFixP {p : MvPolynomial σ S} : p ∈ FixedPolynomialSubring W σ S ↔ ∀ w : W, w • p = p := Iff.rfl

def toFix (W σ S : Type) [Group W] [CommRing S] [MulSemiringAction W S] :
    MvPolynomial σ (FixedPoints.subring S W) →+* FixedPolynomialSubring W σ S :=
  (map (FixedPoints.subring S W).subtype).codRestrict _ fun p => memFixP.2 fun w => by
    rw [smulMap, map_map]
    rw [show (MulSemiringAction.toRingHom W S w).comp (FixedPoints.subring S W).subtype =
      (FixedPoints.subring S W).subtype from RingHom.ext fun x => x.2 w]

theorem toFix_val (p : MvPolynomial σ (FixedPoints.subring S W)) :
    (toFix W σ S p : MvPolynomial σ S) = map (FixedPoints.subring S W).subtype p := rfl

theorem toFixBij : Function.Bijective (toFix W σ S) := by
  refine ⟨fun p q h => map_injective _ Subtype.val_injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  have hc : ∀ v w, (w : W) • coeff v p = coeff v p := fun v w => by
    rw [← coeff_smul, (memFixP.1 hp) w]
  refine ⟨∑ v ∈ p.support, monomial v ⟨coeff v p, fun w => hc v w⟩, Subtype.ext ?_⟩
  rw [toFix_val, map_sum]
  simp only [map_monomial]
  exact (as_sum p).symm

def eqFix (W σ S : Type) [Group W] [CommRing S] [MulSemiringAction W S] :
    MvPolynomial σ (FixedPoints.subring S W) ≃+* FixedPolynomialSubring W σ S :=
  RingEquiv.ofBijective (toFix W σ S) toFixBij

theorem eqFix_val (p : MvPolynomial σ (FixedPoints.subring S W)) :
    (eqFix W σ S p : MvPolynomial σ S) = map (FixedPoints.subring S W).subtype p := rfl

theorem span_range_C_eq_top {G : ℕ} (γ : Fin G → S) (h : Submodule.span (FixedPoints.subring S W) (Set.range γ) = ⊤) :
    Submodule.span (FixedPolynomialSubring W σ S) (Set.range fun k => (C (γ k) : MvPolynomial σ S)) = ⊤ := by
  set T := Submodule.span (FixedPolynomialSubring W σ S) (Set.range fun k => (C (γ k) : MvPolynomial σ S))
  have hC : ∀ c : S, (C c : MvPolynomial σ S) ∈ T := by
    intro c
    have hc : c ∈ Submodule.span (FixedPoints.subring S W) (Set.range γ) := h ▸ Submodule.mem_top
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, rfl⟩
    | zero => rw [C_0]; exact T.zero_mem
    | add x y _ _ hx hy => rw [C_add]; exact T.add_mem hx hy
    | smul r x _ hx =>
      have e : (C (r • x) : MvPolynomial σ S) = toFix W σ S (C r) • C x := by
        simp only [Subring.smul_def]
        show C ((r : S) * x) = map (FixedPoints.subring S W).subtype (C r) * C x
        rw [map_C, C_mul]; rfl
      rw [e]; exact T.smul_mem _ hx
  refine eq_top_iff.2 fun p _ => ?_
  rw [as_sum p]
  refine T.sum_mem fun v _ => ?_
  have e : monomial v (coeff v p) = toFix W σ S (monomial v 1) • (C (coeff v p) : MvPolynomial σ S) := by
    simp only [Subring.smul_def]
    show monomial v (coeff v p) = map (FixedPoints.subring S W).subtype (monomial v 1) * C (coeff v p)
    rw [map_monomial, map_one, mul_comm, C_mul_monomial, mul_one]
  rw [e]; exact T.smul_mem _ (hC _)

end NormFunctor.PolynomialFixedSubring
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter

noncomputable section
namespace NormFunctor.FiniteIntegralMaps
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} {H H' : ℕ → Type} [∀ n, CommRing (H n)] [∀ n, CommRing (H' n)]
  (e : ∀ n, H n ≃+* H' n) (s : ∀ n, PS E h →+* H n) (𝔄 : Ideal (∀ n, H n))

theorem finMap (hf : ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite) :
    ((Ideal.Quotient.mk (𝔄.map (RingEquiv.piCongrRight e))).comp
      (RingHom.pi fun n => (e n).toRingHom.comp (s n))).Finite := by
  set q := Ideal.quotientEquiv 𝔄 (𝔄.map (RingEquiv.piCongrRight e)) (RingEquiv.piCongrRight e) rfl
  have eq : (Ideal.Quotient.mk (𝔄.map (RingEquiv.piCongrRight e))).comp (RingHom.pi fun n => (e n).toRingHom.comp (s n)) =
      q.toRingHom.comp ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)) := by
    ext x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, q, Ideal.quotientEquiv_mk]
    rfl
  rw [eq]
  exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ q.surjective) hf

theorem intlMap (U : Ultrafilter ℕ) (hI : Intl U s 𝔄) :
    Intl U (fun n => (e n).toRingHom.comp (s n)) (𝔄.map (RingEquiv.piCongrRight e)) := by
  intro k
  obtain ⟨c, 𝔨, hfin, hmem⟩ := hI k
  refine ⟨c, fun n => (𝔨 n).map (e n), fun n => ?_, fun f hf => ?_⟩
  · let q := Ideal.quotientEquiv (𝔨 n) ((𝔨 n).map (e n)) (e n) rfl
    have := (hfin n).1
    exact ⟨Finite.of_equiv _ q.toEquiv, (Nat.card_congr q.toEquiv).symm ▸ (hfin n).2⟩
  · set f' := (RingEquiv.piCongrRight e).symm f with hf'
    have hev : ∀ᶠ n in (U : Filter ℕ), f' n ∈ 𝔨 n := hf.mono fun n hn => by
      obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_of_equiv (e n) (f n)).1 hn
      have hx' : f' n = x := by
        rw [hf']; show (e n).symm (f n) = x
        rw [← hxe, RingEquiv.symm_apply_apply]
      rw [hx']; exact hx
    have h1 := Ideal.mem_map_of_mem (RingEquiv.piCongrRight e).toRingHom (hmem f' hev)
    rw [Ideal.map_sup, Ideal.map_map] at h1
    have e2 : (RingEquiv.piCongrRight e).toRingHom.comp (RingHom.pi s) = RingHom.pi fun n => (e n).toRingHom.comp (s n) := by
      ext x; rfl
    rw [e2] at h1
    have e3 : (RingEquiv.piCongrRight e).toRingHom f' = f := by
      rw [hf']; exact (RingEquiv.piCongrRight e).apply_symm_apply f
    rw [e3] at h1
    exact h1

end NormFunctor.FiniteIntegralMaps
end
end
section

open ChangeOfWeight Classicality Filter MvPolynomial

noncomputable section

theorem NormFunctor.C.torsionPoint_of_shift_of_norm (h1 : ChangeOfWeight.T.VShiftM) (h2 : Classicality.T.NormsTransferKilling) : ChangeOfWeight.T.NormTowerSupportTorsionPoints := by
  intro l _ E h _ A Γ 𝒢 σ Y _ _ _ _ U R _ W _ _ _ ι _ 𝒞 ℰ 𝒟 M δ Pl sW iN P 𝒜 ℬ V s N D g 𝔍 G γ sS 𝔄 z hFD hE hN hV
    hEt hDS hrad hfin hint hγ haug hle hg
  let inst : ∀ n, MulSemiringAction W (MvPolynomial σ (R n)) := fun n => NormFunctor.PolynomialFixedSubring.coeffMulSemiringAction W σ (R n)
  let e : ∀ n, MvPolynomial σ (InvariantRing (R n) W) ≃+* FixedPoints.subring (MvPolynomial σ (R n)) W :=
    fun n => NormFunctor.PolynomialFixedSubring.eqFix W σ (R n)
  let EE := RingEquiv.piCongrRight e
  have hu : ∀ y n, upW W σ R y n = (EE y n : MvPolynomial σ (R n)) := fun y n => rfl
  refine (NormFunctor.C.pts2_holds l E h U W (fun n => MvPolynomial σ (R n))
    (fun n => (e n).toRingHom.comp (sS n)) (𝔄.map EE) (Fin (s + 1))
    (fun i n => 𝔍 i n ⊔ (NormFunctor.diamondEliminationIdeal (δ n) (Pl n)).map MvPolynomial.C) G (fun n k => MvPolynomial.C (γ n k))
    (∀ n, MvPolynomial σ (InvariantRing (R n) W)) (RingHom.pi sS) EE.toRingHom g z hFD (RingHom.ext fun x => rfl)
    (NormFunctor.FiniteIntegralMaps.finMap e sS 𝔄 hfin) (NormFunctor.FiniteIntegralMaps.intlMap e sS 𝔄 U hint) (fun n => NormFunctor.PolynomialFixedSubring.span_range_C_eq_top (γ n) (hγ n)) ?key haug ?cm hg).elim fun i ⟨E', zz, hE', hfd', hzz, hx⟩ => ?_
  case key =>
    intro b hb
    refine ⟨Fintype.card W, Fintype.card_ne_zero, ?_⟩
    have hk := NormFunctor.TowerAnnihilationCondition.keyCond h1 h2 g 𝔍 𝔄 hE hN hV hEt hDS hrad (fun i => EE.symm (b i)) (fun i n => by
      rw [hu, RingEquiv.apply_symm_apply]; exact hb i n)
    have hm := Ideal.map_radical_le (f := EE) (Ideal.mem_map_of_mem EE hk)
    convert hm using 1
    simp [map_mul, map_prod, map_natCast]
  case cm =>
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_of_equiv EE (EE x)).1 hx
    rw [EE.injective hyx] at hy
    exact hle hy
  refine ⟨i, E', zz, hE', hfd', fun f => ?_, hx⟩
  have hf : upW W σ R f = fun n => (EE.toRingHom f n : MvPolynomial σ (R n)) := funext fun n => hu f n
  rw [hf]; exact hzz f
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)

noncomputable section
namespace NormFunctor.PolynomialEvaluationLimit

theorem poly_ev {σ : Type} {P Q R : ℕ → Type} [∀ n, CommRing (P n)] [∀ n, CommRing (Q n)] [∀ n, CommRing (R n)]
    {O T : Type} [CommRing O] [CommRing T] (U : Ultrafilter ℕ) (S' : Set ℕ) (F : ∀ n, σ → P n)
    (up : ∀ n, P n →+* Q n) (rn : ∀ n, P n →+* R n) (x : ∀ n ∈ S', R n →+* T) (z' : (∀ n, Q n) →+* O)
    (mk : O →+* T)
    (hv : ∀ s, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S', x n hn (rn n (F n s)) = mk (z' fun n => up n (F n s)))
    (Γ : MvPolynomial σ ℤ) :
    ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S',
      x n hn (rn n (aeval (F n) Γ)) = mk (z' fun n => up n (aeval (F n) Γ)) := by
  induction Γ using MvPolynomial.induction_on with
  | C a =>
    refine Eventually.of_forall fun n hn => ?_
    have e : (fun n => up n (aeval (F n) (C a))) = ((a : ℤ) : ∀ n, Q n) := by
      funext n; simp
    rw [e]; simp
  | add p p' hp hp' =>
    filter_upwards [hp, hp'] with n h1 h2 hn
    have e : (fun n => up n (aeval (F n) (p + p'))) =
        (fun n => up n (aeval (F n) p)) + fun n => up n (aeval (F n) p') := by
      funext n; simp
    rw [e, map_add, map_add, map_add, map_add, map_add, h1 hn, h2 hn]
  | mul_X p s hp =>
    filter_upwards [hp, hv s] with n h1 h2 hn
    have e : (fun n => up n (aeval (F n) (p * X s))) =
        (fun n => up n (aeval (F n) p)) * fun n => up n (F n s) := by
      funext n; simp
    rw [e, map_mul, map_mul, map_mul, map_mul, map_mul, h1 hn, aeval_X, h2 hn]

theorem g_ev {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q : ℕ} {𝒢 : Type} [Group 𝒢]
    {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} (Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀) (U : Ultrafilter ℕ)
    {E' : Cf l} {k : ℕ} (S' : Set ℕ) (x : ∀ n ∈ S', (Y n).T₁ →+* IntegersModPrimePow E' k) (z' : (∀ n, (Y n).PP) →+* OE E')
    (hnull : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z' f = 0) {σ : Type} (Γ : MvPolynomial (Option σ) ℤ)
    (ℓ : ℕ → ℕ) (iy : ∀ n, σ → (Y n).I)
    (hx : ∀ i : ∀ n, (Y n).I, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S',
      x n hn (X (Sum.inl (i n))) = Ideal.Quotient.mk _ (z' fun n => X (Sum.inl (i n)))) :
    ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S',
      x n hn (rename Sum.inl (aeval (fun o : Option σ => o.elim (ℓ n : MvPolynomial (Y n).I (OE E))
        fun z => X (iy n z)) Γ)) = Ideal.Quotient.mk _ (z' fun n => (Y n).up (aeval (fun o : Option σ =>
          o.elim (ℓ n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z)) Γ)) := by
  refine poly_ev U S' (fun n (o : Option σ) => o.elim (ℓ n : MvPolynomial (Y n).I (OE E)) fun z => X (iy n z))
    (fun n => (Y n).up) (fun n => (rename Sum.inl : MvPolynomial (Y n).I (OE E) →ₐ[OE E] (Y n).T₁).toRingHom) x z'
    (Ideal.Quotient.mk _) ?_ Γ
  rintro (_ | s)
  · obtain ⟨r, hr, hmk⟩ := NormFunctor.GaloisPointCoefficients.seq_mul U z' hnull (fun n => ((ℓ n : ℕ) : ℤ)) 1 k
    have e : (fun n => ((ℓ n : ℕ) : (Y n).PP)) = fun n => (((ℓ n : ℕ) : ℤ) : (Y n).PP) * (1 : ∀ n, (Y n).PP) n := by
      funext n; simp
    filter_upwards [hr] with n hn _
    simp only [Option.elim_none, AlgHom.toRingHom_eq_coe, map_natCast]
    rw [e]
    have hmk' := hmk
    simp only [map_one, mul_one] at hmk'
    refine Eq.trans ?_ hmk'.symm
    have := hn
    push_cast at this
    exact this
  · have e : (fun n => (Y n).up (X (iy n s))) = fun n => X (Sum.inl (iy n s)) := by
      funext n; simp [TaylorWilesLevelData.up]
    filter_upwards [hx fun n => iy n s] with n hn hn'
    simp only [Option.elim_some, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    rw [e]; exact hn hn'

end NormFunctor.PolynomialEvaluationLimit
end
end
section

open scoped Classical
open Filter

noncomputable section
namespace NormFunctor.FrobeniusCoefficientUltralimit

theorem coeff_frob {R : Type} [CommRing R] {m : ℕ} (a : Fin m → R) (k : ℕ) (hk : k < m) :
    (∏ s, (Polynomial.X - Polynomial.C (a s))).coeff (m - (k + 1)) = (-1) ^ (k + 1) * NormFunctor.elementarySymmetricValue a (k + 1) := by
  have h := Finset.prod_X_add_C_coeff Finset.univ (fun s => -a s) (k := m - (k + 1))
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  simp only [map_neg, ← sub_eq_add_neg, Finset.card_univ, Fintype.card_fin] at h
  rw [h, show m - (m - (k + 1)) = k + 1 by omega, NormFunctor.elementarySymmetricValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.prod_neg, (Finset.mem_powersetCard.1 ht).2]

theorem exists_eventually_of_eventually_exists {ι : Type} [Finite ι] (U : Ultrafilter ℕ) (p : ℕ → ι → Prop)
    (h : ∀ᶠ n in (U : Filter ℕ), ∃ i, p n i) : ∃ i, ∀ᶠ n in (U : Filter ℕ), p n i := by
  by_contra hc
  simp only [not_exists] at hc
  have h2 : ∀ᶠ n in (U : Filter ℕ), ∀ i, ¬ p n i :=
    eventually_all.2 fun i => Ultrafilter.eventually_not.2 (hc i)
  obtain ⟨n, ⟨i, hi⟩, hn⟩ := (h.and h2).exists
  exact hn i hi

theorem choose_ev {α : ℕ → Type} {β : Type} (hβ : Nonempty β) (hα : ∀ n, Nonempty (α n)) (U : Ultrafilter ℕ)
    (p : ∀ n, β → α n → Prop) (h : ∀ᶠ n in (U : Filter ℕ), ∃ b a, p n b a) :
    ∃ (b : ℕ → β) (a : ∀ n, α n), ∀ᶠ n in (U : Filter ℕ), p n (b n) (a n) := by
  have hx : ∀ n, ∃ (b : β) (a : α n), (∃ b a, p n b a) → p n b a := by
    intro n
    by_cases hn : ∃ b a, p n b a
    · obtain ⟨b, a, hb⟩ := hn
      exact ⟨b, a, fun _ => hb⟩
    · exact ⟨Classical.choice hβ, Classical.choice (hα n), fun h' => absurd h' hn⟩
  choose b a hb using hx
  exact ⟨b, a, h.mono fun n hn => hb n hn⟩

theorem ringHom_map_esy {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (t : Fin m → R) (k : ℕ) :
    f (NormFunctor.elementarySymmetricValue t k) = NormFunctor.elementarySymmetricValue (fun s => f (t s)) k := by
  simp [NormFunctor.elementarySymmetricValue, map_sum, map_prod]

end NormFunctor.FrobeniusCoefficientUltralimit
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Filter

noncomputable section
namespace NormFunctor.EventualEvaluationCases
variable {l : ℕ} [Fact l.Prime]

theorem ev_eq {A : ℕ → Type} [∀ n, CommRing (A n)] (U : Ultrafilter ℕ) {O : Type} [CommRing O]
    (z' : (∀ n, A n) →+* O) (hnull : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z' f = 0) {f f' : ∀ n, A n}
    (h : ∀ᶠ n in (U : Filter ℕ), f n = f' n) : z' f = z' f' := by
  rw [← sub_eq_zero, ← map_sub]
  exact hnull _ (h.mono fun n hn => by simp [hn])

theorem tail {R : Type} [CommRing R] {m : ℕ} (hm : 0 < m) (U : Ultrafilter ℕ) (M : ℕ → Matrix (Fin m) (Fin m) R)
    (tr : R) (c : ℕ → R) (h0 : ∀ᶠ n in (U : Filter ℕ), (M n).charpoly.coeff (m - (0 + 1)) = -1 * tr)
    (hk : ∀ k : Fin m, ∀ᶠ n in (U : Filter ℕ), (M n).charpoly.coeff (m - (k.val + 1)) = c (m - (k.val + 1)))
    (hm1 : c m = 1) (hgt : ∀ i > m, c i = 0) :
    ∀ᶠ n in (U : Filter ℕ), (M n).trace = tr ∧ ∀ i, (M n).charpoly.coeff i = c i := by
  filter_upwards [h0, eventually_all.2 hk] with n hn1 hn2
  refine ⟨NormFunctor.GaloisPointCoefficients.trace_step hm _ _ hn1, fun i => ?_⟩
  rcases lt_trichotomy i m with hi | hi | hi
  · have := hn2 ⟨m - 1 - i, by omega⟩
    have e : m - ((⟨m - 1 - i, by omega⟩ : Fin m).val + 1) = i := by simp only; omega
    rwa [e] at this
  · rw [hi, NormFunctor.GaloisPointCoefficients.coeff_dim, hm1]
  · rw [NormFunctor.GaloisPointCoefficients.coeff_gt hi, hgt i hi]

theorem eventually_trace_and_charpoly_coeff_eq {A : ℕ → Type} [∀ n, CommRing (A n)] (U : Ultrafilter ℕ) {E' : Cf l} (z' : (∀ n, A n) →+* OE E')
    (hnull : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z' f = 0) {m K : ℕ} (hm : 0 < m)
    (M : ℕ → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (ix : ∀ n, A n) (ixc : ∀ n, ℕ → A n) (u : Fin m → ∀ n, A n)
    (tt : Fin m → OE E') (hu : ∀ k, z' (u k) = NormFunctor.elementarySymmetricValue tt (k.val + 1))
    (hM : ∀ᶠ n in (U : Filter ℕ), (M n).charpoly = ∏ s, (Polynomial.X - Polynomial.C (NormFunctor.mkT E' K (tt s))))
    (hix : ∀ᶠ n in (U : Filter ℕ), ix n = u ⟨0, hm⟩ n)
    (hixc : ∀ᶠ n in (U : Filter ℕ), ∀ k : Fin m, ixc n (m - (k.val + 1)) = (-1) ^ (k.val + 1) * u k n)
    (hixm : ∀ᶠ n in (U : Filter ℕ), ixc n m = 1) (hgt : ∀ᶠ n in (U : Filter ℕ), ∀ i > m, ixc n i = 0) :
    ∀ᶠ n in (U : Filter ℕ), (M n).trace = NormFunctor.mkT E' K (z' ix) ∧
      ∀ i, (M n).charpoly.coeff i = NormFunctor.mkT E' K (z' fun n => ixc n i) := by
  have hc : ∀ k : Fin m, z' (fun n => ixc n (m - (k.val + 1))) = (-1) ^ (k.val + 1) * NormFunctor.elementarySymmetricValue tt (k.val + 1) := by
    intro k
    rw [ev_eq U z' hnull (hixc.mono fun n hn => hn k)]
    have e : (fun n => (-1 : A n) ^ (k.val + 1) * u k n) = (-1) ^ (k.val + 1) * u k := by
      funext n; simp
    rw [e, map_mul, map_pow, map_neg, map_one, hu]
  refine tail hm U M _ _ ?_ (fun k => ?_) ?_ (fun i hi => ?_)
  · filter_upwards [hM] with n hn
    rw [hn, NormFunctor.FrobeniusCoefficientUltralimit.coeff_frob _ 0 hm, (ev_eq U z' hnull hix).trans (hu _), NormFunctor.FrobeniusCoefficientUltralimit.ringHom_map_esy]
    ring
  · filter_upwards [hM] with n hn
    rw [hn, NormFunctor.FrobeniusCoefficientUltralimit.coeff_frob _ k k.2, hc k, map_mul, map_pow, map_neg, map_one, NormFunctor.FrobeniusCoefficientUltralimit.ringHom_map_esy]
  · rw [ev_eq U z' hnull hixm]
    exact (congrArg _ (map_one z')).trans (map_one _)
  · rw [ev_eq U z' hnull (hgt.mono fun n hn => hn i hi)]
    exact (congrArg _ (map_zero z')).trans (map_zero _)

theorem eventually_trace_eq_of_monic_coeff {A : ℕ → Type} [∀ n, CommRing (A n)] (U : Ultrafilter ℕ) {E' : Cf l} (z' : (∀ n, A n) →+* OE E')
    (hnull : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z' f = 0) {m K : ℕ} (hm : 0 < m)
    (M : ℕ → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (ix : ∀ n, A n) (ixc : ∀ n, ℕ → A n) (u : Fin m → ∀ n, A n)
    (cN : ℕ → ℕ → ℤ) (hc0 : ∀ n, cN n 0 = -1)
    (hM : ∀ k : Fin m, ∀ᶠ n in (U : Filter ℕ),
      (M n).charpoly.coeff (m - (k.val + 1)) = ((cN n k.val : ℤ) : FramedDeformation.Trc E' K) * NormFunctor.mkT E' K (z' (u k)))
    (hix : ∀ᶠ n in (U : Filter ℕ), ix n = u ⟨0, hm⟩ n)
    (hixc : ∀ᶠ n in (U : Filter ℕ), ∀ k : Fin m, ixc n (m - (k.val + 1)) = ((cN n k.val : ℤ) : A n) * u k n)
    (hixm : ∀ᶠ n in (U : Filter ℕ), ixc n m = 1) (hgt : ∀ᶠ n in (U : Filter ℕ), ∀ i > m, ixc n i = 0) :
    ∀ᶠ n in (U : Filter ℕ), (M n).trace = NormFunctor.mkT E' K (z' ix) ∧
      ∀ i, (M n).charpoly.coeff i = NormFunctor.mkT E' K (z' fun n => ixc n i) := by
  refine tail hm U M _ _ ?_ (fun k => ?_) ?_ (fun i hi => ?_)
  · filter_upwards [hM ⟨0, hm⟩] with n hn
    have hn' : (M n).charpoly.coeff (m - (0 + 1)) = ((cN n 0 : ℤ) : FramedDeformation.Trc E' K) * NormFunctor.mkT E' K (z' (u ⟨0, hm⟩)) := hn
    rw [hn', hc0, ev_eq U z' hnull hix]
    push_cast; rfl
  · obtain ⟨r0, hr0, hmk⟩ := NormFunctor.GaloisPointCoefficients.seq_mul U z' hnull (fun n => cN n k.val) (u k) K
    filter_upwards [hM k, hr0] with n h1 h2
    rw [h1, h2, ev_eq U z' hnull (hixc.mono fun n hn => hn k), hmk]
  · rw [ev_eq U z' hnull hixm]
    exact (congrArg _ (map_one z')).trans (map_one _)
  · rw [ev_eq U z' hnull (hgt.mono fun n hn => hn i hi)]
    exact (congrArg _ (map_zero z')).trans (map_zero _)

end NormFunctor.EventualEvaluationCases
end
end
