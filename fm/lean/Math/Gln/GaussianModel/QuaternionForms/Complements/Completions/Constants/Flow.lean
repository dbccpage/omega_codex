import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.CurveSquare.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.AnyConstant

noncomputable section
namespace QuaternionForms.Text.Completions.Constants
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Probe Lin.Sub Filter Topology
variable {Λ Λ' : Lin} [World Λ] [World Λ'] {Z : Flow} {ι : Type} [Finite ι] {A X Y' Y : Λ.Sub ι}

section Keeps
variable {φ : Ext Λ Λ'} (k : φ.Keeps)
include k

theorem step_map (q : IsSubbundlePair Y' Y) (a : ℝ) : step (φ Y') (φ Y) a = φ (step Y' Y a) := by
  have S : Rigid.Scales (φ.toPartialRankEmbedding ⊤) 1 := ⟨zero_le_one, ⟨Class.closed_top, fun _ _ _ => trivial⟩, fun g Y _ => φ.map_perm g Y, fun _ => φ.bdl_iff.2,
    by simp +contextual [φ.ht_eq], fun _ _ h t => by
      simpa only [h0, HarderNarasimhanLattice.h0, Pi.zero_def, map_zero, one_mul, Emb.toPEmb_apply] using Ext.keepsSlopes_iff.1 k.slopes 0 h t⟩
  simpa using S.step_eq trivial trivial q (fun _ _ _ _ _ _ _ _ => trivial) one_pos a

theorem hp_map (b : ℝ) (A : Λ.Sub ι) (w : ℝ) : hp b (φ A) w = hp b A w := by
  refine le_antisymm (hp_le fun X x => ?_) (hp_le fun X x => ?_)
  · have := k (D := 0) (w := w) (m := hp b A w) (R' := ⊥) (R := A) (abs_nonneg b) (fun X x => by
      have := le_hp x b A w
      simp [x, excess_eq_zero₂.2 (bot_le (a := X))]; linarith) X x
    simp [← Pi.zero_def, x, excess_eq_zero₂.2 (bot_le (a := X))] at this; linarith
  · simpa [φ.ht_eq x] using le_hp (φ.bdl_iff.2 x) b (φ A) w

theorem smoothing_map (b : ℝ) (A : Λ.Sub ι) (w : ℝ) : smoothing b (φ A) w = φ (smoothing b A w) := by
  have s := subbundle_smoothing b A
  refine (eq_of_le_of_rk_le (le_smoothing (φ.bdl_iff.2 (s w)) (by simp [hp_map k, φ.ht_eq (s w), hp_eq b A])) ?_).symm
  rw [Emb.rk_eq]
  refine ge_of_tendsto ((continuous_rk.tendsto _).comp ((tendsto_smoothing_right b A w).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))) ?_
  filter_upwards [self_mem_nhdsWithin] with v (l : w < v)
  have h := le_hp (subbundle_smoothing b (φ A) w) b (φ A) v
  have e := hp_eq b (φ A) w
  rw [hp_map k] at h e
  exact le_of_mul_le_mul_left (by simp only [Function.comp]; linarith [le_hp (s v) b A w, hp_eq b A v]) (sub_pos.2 l)

theorem symmetric_map [HasCopies Λ] (s : (Neutral : Class Λ').HasSwaps) {F : SubField Λ} (ρ : Acts Z F) {A : Λ.Sub Unit} (a : F A) :
    Probe.Symmetric Neutral fun z => φ (ρ z A) := fun u n g z X x => by
  have := φ.neBot_copies k s
  have key (z : Fin n → Z) : ∀ᶠ c : Copy Λ' Λ in φ.copies, rk (members (fun z => φ (ρ z A)) g z ⊓ X) = rk (members (ρ · A) g z ⊓ c X) := by
    filter_upwards [φ.eventually_dom X, φ.eventually_dom (φ (members (ρ · A) g z)), φ.eventually_fix (members (ρ · A) g z)] with c d d' e
    rw [← e, ← c.emb.map_inf d' d, c.emb.rk_eq (c.dom.inf d' d)]; simp [members, Ext.map_perm]
  obtain ⟨c, e, e', d⟩ := ((key (z · * u)).and ((key z).and (φ.eventually_dom X))).exists
  have m j := F.perm_mem (g j) (ρ.mem (z j) a)
  have y := c.neutral d x
  rw [e, e', ← (ρ u).rk_eq (F.inf (F.toClass.pi m) (ρ.constants_le y)), PHom.map_inf _ (F.toClass.pi m) (ρ.constants_le y), PHom.map_pi _ m]
  simp [members, ρ.const u y, PartialFieldEmb.map_perm _ _ (ρ.mem _ a), a]

end Keeps

variable (Λ Z) in
structure Flowing where
  old : SubField Λ
  new : SubField Λ
  le : old ≤ new
  act : Acts Z new
  act_mem {ι : Type} [Finite ι] (u) {X : Λ.Sub ι} : old X → old (act u X)
  steps : old.toClass.HasSteps
  smoothing {A : Λ.Sub Unit} : old A → ∀ b w, old (smoothing b A w)
  ht_act {ι : Type} [Finite ι] (u) {X : Λ.Sub ι} : old X → Bdl X → Bdl (act u X) ∧ ht (act u X) = Z.exp u * ht X

namespace Flowing
variable (P : Flowing Λ Z) (u : Z)

theorem inv_act (x : P.old X) : P.act u⁻¹ (P.act u X) = X := by simp [P.le x, P.act.one_apply]

theorem subq (y' : P.old Y') (y : P.old Y) (q : IsSubbundlePair Y' Y) : IsSubbundlePair (P.act u Y') (P.act u Y) :=
  ⟨(P.ht_act u y' q.1).1, (P.ht_act u y q.2).1, ((P.act u).le_iff (P.le y') (P.le y)).2 q.3⟩

theorem le_h0_act (y' : P.old Y') (y : P.old Y) (q : IsSubbundlePair Y' Y) (t : ℝ) : Z.exp u * h0 Y' Y t ≤ h0 (P.act u Y') (P.act u Y) (Z.exp u * t) := by
  have s := P.steps q y' y (-t)
  have a := P.subq u y' s ⟨q.1, bundle_step q _, le_step q _⟩
  refine le_trans (le_of_eq ?_) (le_h0 (P.subq u y' y q) a.2 a.3 (P.subq u s y (subquotient_step_right q _)).3 _)
  have e := h0_step q (-t)
  rw [neg_neg] at e
  rw [(P.ht_act u y' q.1).2, (P.ht_act u s (bundle_step q _)).2, (P.act u).rk_eq (P.le s), (P.act u).rk_eq (P.le y'), e]
  ring

theorem h0_act (y' : P.old Y') (y : P.old Y) (q : IsSubbundlePair Y' Y) (t : ℝ) : h0 (P.act u Y') (P.act u Y) (Z.exp u * t) = Z.exp u * h0 Y' Y t := by
  refine le_antisymm ?_ (P.le_h0_act u y' y q t)
  have := P.le_h0_act u⁻¹ (P.act_mem u y') (P.act_mem u y) (P.subq u y' y q) (Z.exp u * t)
  rwa [P.inv_act u y', P.inv_act u y, Z.exp_inv, inv_mul_cancel_left₀ (Z.exp_pos u).ne', inv_mul_le_iff₀ (Z.exp_pos u)] at this

theorem slopesLe_act {a : ℝ} (x : P.old X) (b : Bdl X) (h : SlopesLe 0 X ⊤ a) : SlopesLe 0 (P.act u X) ⊤ (Z.exp u * a) := by
  have := P.h0_act u x P.old.top (isSubbundlePair_top b) (-a)
  rw [P.act.const u Neutral.top, mul_neg] at this
  rw [slopesLe_iff (isSubbundlePair_top (P.ht_act u x b).1), this]
  exact mul_nonpos_of_nonneg_of_nonpos (Z.exp_pos u).le ((slopesLe_iff (isSubbundlePair_top b)).1 h)

end Flowing

variable [HasCopies Λ] {Θ : Theta Λ} (N : Cover Θ Z)

theorem cover_steps : N.field.toClass.HasSteps := fun ι _ Y' Y q y' y a => by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  refine R.ext.mem_of_above R.keeps R.swaps (R.alg_le_above (R.curve.reg_le_alg ?_))
  rw [← step_map R.keeps q]
  exact GaussianFoundations.Constants.regular_step (R.ext.isSubbundlePair_map q) (R.curve.reg_of_alg (R.alg y')) (R.curve.reg_of_alg (R.alg y)) a

theorem cover_smoothing {A : Λ.Sub Unit} (a : N.field A) (b w : ℝ) : N.field (smoothing b A w) := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  exact R.ext.mem_of_above R.keeps R.swaps (R.alg_le_above (smoothing_map R.keeps b A w ▸ R.curve.alg_smoothing (R.alg a) b w))

theorem cover_ht (u : Z) (x : N.field X) (b : Bdl X) : Bdl (N.act u X) ∧ ht (N.act u X) = Z.exp u * ht X := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨c, e⟩ := R.curve.bundle_translate_and_height (R.alg x) (R.ext.bdl_iff.2 b) u
  rw [R.tr_ext x] at c e
  rw [R.ext.bdl_iff] at c
  exact ⟨c, by rwa [R.ext.ht_eq c, R.ext.ht_eq b] at e⟩

theorem exists_flowing {φ : Ext Λ Λ'} (k : φ.Keeps) (s : (Neutral : Class Λ').HasSwaps) :
    ∃ P : Flowing Λ' Z, P.old = N.field.image φ.toFieldEmbedding ∧ P.new ≤ constants Λ' ⊔ P.old ∧
      ∀ {ι : Type} [Finite ι] (u) {X : Λ.Sub ι}, N.field X → P.act u (φ X) = φ (N.act u X) := by
  obtain ⟨A, a, -, -, gen⟩ := N.exists_generator
  obtain ⟨ρ, h⟩ := exists_acts (A := fun z => φ (N.act z A)) (φ.continuous.comp (N.act.continuous a)) (.id Z) fun u =>
    mem_symmetries (symmetric_map k s N.act a u)
  have l : N.field ≤ .preimage φ.toFieldEmbedding (fieldOf fun z => φ (N.act z A)) := gen.ge.trans <| fieldOf_le.2
    ⟨fun _ _ _ n => constants_le_fieldOf _ (φ.neutral_iff.2 n), fieldOf_self fun z => φ (N.act z A)⟩
  have e {ι : Type} [Finite ι] u {X : Λ.Sub ι} (x : N.field X) : ρ u (φ X) = φ (N.act u X) :=
    fieldOf_ext ((ρ u).comp (φ.toFieldEmbedding.toPartialFieldEmb N.field) l) (φ.toFieldEmbedding.compPartialFieldEmb (N.act u)) gen.le gen.le
      (fun n => (ρ.const u (φ.neutral_iff.2 n)).trans (congrArg (φ ·) (N.act.const u n).symm))
      (fun z => (h u z).trans (congrArg (φ ·) (N.act.mul_apply z u a))) (gen.ge x)
  refine ⟨⟨N.field.image φ.toFieldEmbedding, _, (SubField.gc _).l_le l, ρ, ?_, ?_, ?_, ?_⟩, rfl,
    fieldOf_le.2 ⟨le_sup_left, fun z => le_sup_right (α := SubField Λ') ⟨_, N.act.mem z a, rfl⟩⟩, e⟩
  · rintro ι _ u _ ⟨X, x, rfl⟩; exact ⟨_, N.act.mem u x, (e u x).symm⟩
  · rintro ι _ _ _ q ⟨Y', y', rfl⟩ ⟨Y, y, rfl⟩ t
    have q : IsSubbundlePair Y' Y := ⟨φ.bdl_iff.1 q.1, φ.bdl_iff.1 q.2, φ.le_iff.1 q.3⟩
    exact ⟨_, cover_steps N q y' y t, (step_map k q t).symm⟩
  · rintro _ ⟨X, x, rfl⟩ b w; exact ⟨_, cover_smoothing N x b w, (smoothing_map k ..).symm⟩
  · rintro ι _ u _ ⟨X, x, rfl⟩ b
    have b : Bdl X := φ.bdl_iff.1 b
    obtain ⟨c, h⟩ := cover_ht N u x b
    change Bdl (ρ u (φ X)) ∧ ht (ρ u (φ X)) = _ * ht (φ X)
    rw [e u x, φ.bdl_iff, φ.ht_eq b, φ.ht_eq c]; exact ⟨c, h⟩

end QuaternionForms.Text.Completions.Constants
