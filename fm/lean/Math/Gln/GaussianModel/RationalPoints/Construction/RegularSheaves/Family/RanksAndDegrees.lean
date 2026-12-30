import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.Slopes
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.Degrees
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.DirectSum
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Bonds

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Filter Lin.Sub Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ β J σ : Type} [Finite ι] [Finite κ] [Finite β] [Finite J] [Fintype σ] {L : Lin} [World L]
  [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {V : Vars c}

variable (k J c) in
def Fam.Bare : Class (Fam (J → M k) L) := (c.C.toClass ⊓ On ∅).fam _

theorem Fam.Bare.on {E : (Fam (J → M k) L).Sub ι} (h : Bare k J c E) : (On ∅ : Class L).fam _ E := Eventually.mono h fun _ h => h.2

variable [c.Equipped k]

theorem Fam.IsStep.bare {E : (Fam (J → M k) L).Sub ι} (h : IsStep E) : Bare k J c E :=
  h.plain.1.mono fun _ o => Class.sInf_apply.1 o _ (inferInstanceAs (Class.HasScalars k _))

theorem Fam.Bare.Γ {E : (Fam (J → M k) L).Sub ι} (h : Bare k J c E) {w : β → M k → k} (s : InSystem w) (t) : Bare k J c (Γ t w E) :=
  Γ_mem t E s (fun ι _ => (c.C.closed ι).inter (On.closed _ ι)) h

variable [c.Spectral]

namespace RegularFamily
variable (R : RegularFamily k ι J σ V) (a : σ)

theorem exists_extra : ∃ D, V.Coef D ∧ R.C' a ⊓ D = ⊥ ∧ R.C' a ⊔ D = R.C a := by
  let K : Galois.SubField L := ⟨c.C.toClass, c.C.ample.closed, c.C.ample.perm⟩
  have r : K.Rich := .of_hasSwaps (k := K) c.C.ample.packing (Curve.Equipped.swaps k) le_rfl
  obtain ⟨B, b, o, i⟩ := r.exists_isCompl_off (Nullstellensatz.Constants.le_baseConstantPart (k := K) (R.coef' a).1) V.countable (R.coef' a).2
  exact ⟨B ⊓ R.C a, Class.inf _ ⟨b, o⟩ (R.coef a), by simp [← inf_assoc, i.inf_eq_bot], by rw [← sup_inf_assoc_of_le _ (R.le a), i.sup_eq_top, top_inf_eq]⟩

def consts : σ ⊕ σ → L.Sub Unit := Sum.elim R.C' fun a => (R.exists_extra a).choose

def block (i : σ ⊕ σ) : L.Sub Unit := R.bonds (i.elim id id) ⊓ R.consts i

theorem coef_consts : ∀ i, V.Coef (R.consts i) | .inl a => R.coef' a | .inr a => (R.exists_extra a).choose_spec.1

theorem sup_consts : R.consts (.inl a) ⊔ R.consts (.inr a) = R.C a := (R.exists_extra a).choose_spec.2.2

theorem _root_.GaussianFoundations.Points.Construction.sup_univ_sum {α : Type*} [SemilatticeSup α] [OrderBot α] (f : σ ⊕ σ → α) :
    univ.sup f = univ.sup fun a => f (.inl a) ⊔ f (.inr a) := eq_of_forall_ge_iff fun _ => by simp [forall_and]

theorem direct_consts : Direct R.consts := direct_of_rk <| by
  simp only [sup_univ_sum, sup_consts, R.direct, Fintype.sum_sum_type, ← sum_add_distrib, ← rk_sup_add_inf (R.consts _)]
  simp [show ∀ a, R.consts (.inl a) ⊓ R.consts (.inr a) = ⊥ from fun a => (R.exists_extra a).choose_spec.2.1]

theorem direct_block : Direct R.block := R.direct_consts.mono fun _ => inf_le_right

omit [c.Equipped k] in
theorem presents : V.Presents V.axes id (R.gas a) (R.bonds a) :=
  ⟨by simp, Set.injOn_id _, fun F m => (R.width a F m).symm, R.bond.room .., congrArg _ (inf_congr rfl fun F m => by
    simp [gas, WeightedConfiguration.Bond.gas, R.width a F m, Rules.mass])⟩

omit [c.Equipped k] in
theorem isGas : V.IsGas (R.bonds a) := ⟨_, _, _, _, R.presents a⟩

variable [c.spectrum.Growth]

theorem sup_block : R.block (.inl a) ⊔ R.block (.inr a) = R.K a := by
  have i j : Indep (R.bonds a) (R.consts j) := On.indep_compl (R.isGas a).on (R.coef_consts j).2
  rw [K, ← sup_consts]; exact (Indep.inf_sup (i _) (i _)).symm

theorem rk_block : rk (R.block (.inr a)) = R.weight a := by
  have := rk_sup_add_inf (R.block (.inl a)) (R.block (.inr a))
  rw [sup_block, show R.block (.inl a) ⊓ R.block (.inr a) = ⊥ by simpa using (R.direct_block (a := .inl a) (s := {.inr a}) (by simp)).eq_bot,
    rk_bot, add_zero] at this
  rw [weight, this]; exact (add_sub_cancel_left ..).symm

theorem weight_eq : R.weight a = rk (R.bonds a) * rk (R.consts (.inr a)) :=
  (R.rk_block a).symm.trans (Indep.rk_inf (On.indep_compl (R.isGas a).on (R.coef_consts _).2))

theorem weight_nonneg : 0 ≤ R.weight a := R.rk_block a ▸ rk_nonneg _

omit [c.Equipped k] in
theorem deg_bonds (x) : V.deg x (R.bonds a) = rk (R.bonds a) * R.chern a x := by
  have : (R.gas a).rank V.axes ≠ 0 := (R.bond.rank_bondConfiguration_pos (R.closed a)).ne'
  rw [(R.presents a).deg_eq, (R.presents a).rk_eq, chern, WeightedConfiguration.chern, Form.smul_apply, Function.comp_id]; field_simp

def chi (x v : Axis c → c.spectrum.N) : ℝ := (R.gas a).chi V.axes x v / (R.gas a).rank V.axes

omit [c.Equipped k] in
theorem euler_bonds (x v) : V.euler (R.bonds a) x v = rk (R.bonds a) * R.chi a x v := by
  have : (R.gas a).rank V.axes ≠ 0 := (R.bond.rank_bondConfiguration_pos (R.closed a)).ne'
  rw [(R.presents a).euler_eq, (R.presents a).rk_eq, chi, Function.comp_id, Function.comp_id]; field_simp

theorem fibre_blocks {F F' : σ ⊕ σ → (Fam (J → M k) L).Sub κ} (f : ∀ i, Bare k J c (F i)) (f' : ∀ i, Bare k J c (F' i)) (l : ∀ i, F' i ≤ F i) :
    ∀ᶠ p in general _, V.Regular ((total R.block F' univ).fibre p) ((total R.block F univ).fibre p) ∧ ∀ x,
      V.deg x ((total R.block F univ).fibre p) - V.deg x ((total R.block F' univ).fibre p) =
        ∑ i, rk (R.consts i) * (rk (F i) - rk (F' i)) * V.deg x (R.bonds (i.elim id id)) ∧
      ∀ v, V.euler ((total R.block F univ).fibre p) x v - V.euler ((total R.block F' univ).fibre p) x v =
        ∑ i, rk (R.consts i) * (rk (F i) - rk (F' i)) * V.euler (R.bonds (i.elim id id)) x v := by
  have key {F : σ ⊕ σ → (Fam (J → M k) L).Sub κ} (b : ∀ i, Bare k J c (F i)) : ∀ᶠ p in general (J → M k),
      let C i := (R.consts i).pow κ ⊓ (F i).fibre p
      (∀ i, V.Coef (C i)) ∧ ∑ i, rk (C i) = rk (univ.sup C) ∧ ((total R.block F univ).fibre p = univ.sup fun i => C i ⊓ (R.bonds (i.elim id id)).pow κ) ∧
        ∀ i, rk (C i) = rk (R.consts i) * rk (F i) := by
    filter_upwards [eventually_all.2 b, eventually_all.2 fun i => fibre_rk (F i), fibre_total R.block F univ, fibre_total R.consts F univ,
      fibre_rk (total R.consts F univ)] with p m r x y z
    have r i : rk ((R.consts i).pow κ ⊓ (F i).fibre p) = rk (R.consts i) * rk (F i) := by
      rw [inf_comm, rk_inf_pow (On.indep_compl (m i).2 (by simpa using on_univ _)), r, mul_comm]
    refine ⟨fun i => Class.inf _ (Class.pow _ (R.coef_consts i)) ⟨(m i).1, On.mono (m i).2 (Set.empty_subset _)⟩, ?_, x.trans (sup_congr rfl fun i _ => ?_), r⟩
    · simp only [r]; rw [← y, z, R.direct_consts.rk_total fun i => Bare.on (b i)]
    · rw [block, pow_inf, inf_assoc, inf_comm]
  filter_upwards [key f, key f', eventually_all.2 fun i => le_iff.1 (l i)] with p ⟨m, d, x, r⟩ ⟨m', _, x', r'⟩ l
  obtain ⟨reg, -, deg, eu⟩ := Vars.Regular.euler_sub_eq_sum_of_subquotient (Curve.Equipped.swaps k) m' m (fun i => inf_le_inf_left _ (l i)) (fun _ => R.isGas _) d x' x
  dsimp only at r r'
  refine ⟨reg, fun x => ⟨(deg x).trans ?_, fun v => (congrFun₂ eu x v).trans ?_⟩⟩ <;> simp only [Finset.sum_apply, r, r', mul_sub, Pi.smul_apply, smul_eq_mul]

def mix (E F : σ → (Fam (J → M k) L).Sub κ) : (Fam (J → M k) L).Sub κ := total R.block (Sum.elim E F) univ

theorem stairs_eq {E F : σ → (Fam (J → M k) L).Sub κ} (f : ∀ a, IsStep (F a)) (l : ∀ a, F a ≤ E a) : stairs R.K' R.K F E = R.mix E F := by
  rw [mix, total, sup_univ_sum]; refine sup_congr rfl fun a _ => ?_
  rw [← sup_block, fixed_sup_inf (Plain.on (f a).plain), ← sup_assoc]
  exact congrArg (· ⊔ _) (sup_eq_left.2 (inf_le_inf_left _ (l a)))

theorem lo_eq : R.lo = R.mix R.E R.E' := R.stairs_eq (fun a => (R.line a).left) fun a => (R.line a).le

theorem hi_eq : R.hi = R.mix R.E R.E :=
  (sup_congr rfl fun a _ => right_eq_sup.2 (inf_le_inf_right _ (fixed_mono (inf_le_inf_left _ (R.le a))))).trans 
    (R.stairs_eq (fun a => (R.line a).right) fun _ => le_rfl)

variable {E F F' : σ → (Fam (J → M k) L).Sub κ} {t : J → ℤ}

omit [c.spectrum.Growth] in
theorem mix_mono (l : ∀ a, F' a ≤ F a) : R.mix E F' ≤ R.mix E F := total_mono (by simpa using l)

omit [c.spectrum.Growth] in
theorem Γ_mix {w : β → M k → k} {n} (b : IsBasis w n) : Γ t w (R.mix E F) = R.mix (fun a => Γ t w (E a)) fun a => Γ t w (F a) := by
  rw [mix, R.direct_block.Γ_total b, mix]; congr! with (a | a)

variable (e : ∀ a, Bare k J c (E a)) (f : ∀ a, Bare k J c (F a)) (f' : ∀ a, Bare k J c (F' a))
include e f f'

theorem rk_mix : rk (R.mix E F) - rk (R.mix E F') = ∑ a, R.weight a * (rk (F a) - rk (F' a)) := by
  rw [mix, mix, R.direct_block.rk_total fun i => Bare.on (i.rec e f), R.direct_block.rk_total fun i => Bare.on (i.rec e f')]
  simp [rk_block, mul_sub]

theorem deg_mix (g : ∀ a, Fam.Fin t (E a)) (h : ∀ a, Fam.Fin t (F a)) (h' : ∀ a, Fam.Fin t (F' a)) :
    Fam.deg t (R.mix E F) - Fam.deg t (R.mix E F') = ∑ a, R.weight a * (Fam.deg t (F a) - Fam.deg t (F' a)) := by
  rw [mix, mix, R.direct_block.deg_total (fun i => Bare.on (i.rec e f)) (by simp [g, h]), R.direct_block.deg_total (fun i => Bare.on (i.rec e f')) (by simp [g, h'])]
  simp [rk_block, mul_sub]

theorem fibre_mix (l : ∀ a, F' a ≤ F a) : ∀ᶠ p in general _, V.Regular ((R.mix E F').fibre p) ((R.mix E F).fibre p) ∧ ∀ x,
    V.deg x ((R.mix E F).fibre p) - V.deg x ((R.mix E F').fibre p) = ∑ a, R.weight a * (rk (F a) - rk (F' a)) * R.chern a x ∧
    ∀ v, V.euler ((R.mix E F).fibre p) x v - V.euler ((R.mix E F').fibre p) x v = ∑ a, R.weight a * (rk (F a) - rk (F' a)) * R.chi a x v := by
  refine (R.fibre_blocks (F := Sum.elim E F) (F' := Sum.elim E F') (·.rec e f) (·.rec e f') (by simpa using l)).mono fun p ⟨reg, h⟩ =>
    ⟨reg, fun x => ⟨(h x).1.trans ?_, fun v => ((h x).2 v).trans ?_⟩⟩ <;>
    simp only [Fintype.sum_sum_type, ← sum_add_distrib] <;> refine sum_congr rfl fun a _ => ?_ <;> simp [weight_eq, deg_bonds, euler_bonds] <;> ring

omit f' in
theorem exact_mix : ∀ᶠ p in general _, V.Exact ((R.mix E F).fibre p) (V.euler ((R.mix E F).fibre p)) :=
  (R.fibre_mix e f f fun _ => le_rfl).mono fun _ h => h.1.left

omit f' in
theorem famFin_mix (x) : V.FamFin x (R.mix E F) := (R.exact_mix e f).mono fun _ h => ⟨h.fin x, h.le⟩

theorem famDeg_mix (l : ∀ a, F' a ≤ F a) (x) :
    V.famDeg x (R.mix E F) - V.famDeg x (R.mix E F') = ∑ a, R.weight a * (rk (F a) - rk (F' a)) * R.chern a x := by
  refine eventually_const (f := general (J → M k)).1 ?_
  filter_upwards [R.fibre_mix e f f' l, Vars.deg_general (R.famFin_mix e f x).fin, Vars.deg_general (R.famFin_mix e f' x).fin] with p h a b
  rw [← a, ← b, (h.2 x).1]

end RegularFamily
end GaussianFoundations.Points.Construction
