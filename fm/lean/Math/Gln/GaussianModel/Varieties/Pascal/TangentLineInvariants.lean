import Gln.GaussianModel.Varieties.Pascal.TangentLine
import Gln.GaussianModel.Varieties.Pascal.LimitOfLines
import Gln.GaussianModel.Varieties.Pascal.Models

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology Setting Ground Set
open Maass (ulim udiag FieldUltrapower)
open GaussianFoundations.Sheaf (box)

theorem Alike.leg {Ω : Lin} [Tensor Ω] {α μ : Type} {ε} {A B : ℝ → μ → Ω.Sub Unit} (m : α → ℝ × μ) (h : ∀ a, Alike ε (A (m a).1) (B (m a).1)) :
    Alike ε (fun a => leg (site (m a).1) (A (m a).1 (m a).2)) fun a => leg (site (m a).1) (B (m a).1 (m a).2) := by
  have key {β : Type} [Finite β] (n : β → α) (k : Site) K := abs_le.1 <| Alike.lines (ε := ε) (A := (A <| scaleOf ·)) (B := (B <| scaleOf ·))
    (fun b => part k (site (m (n b)).1)) (fun b => (m (n b)).2) (fun j => by
      obtain _ | ⟨⟨b, rfl⟩⟩ := isEmpty_or_nonempty {b // part k (site (m (n b)).1) = j}
      exacts [.of_dist isEmptyElim, by rw [scaleOf_part]; exact (h _).comp _]) K
  simp only [scaleOf_part, ← meet_leg] at key
  exact ⟨fun _ _ n k K => by linarith [(key n k K).2], fun _ _ n k K => by linarith [(key n k K).1]⟩

theorem map_box_of_mem {Ω Ω' : Lin} {α : Type} [Finite α] {C : Class Ω} (φ : PHom C Ω') {A : α → _} (h : ∀ a, C (A a)) : φ (box A) = box (φ <| A ·) := by
  rw [box_eq, φ.map_reindex _ (C.pi h), φ.map_pi h, box_eq]

variable [Ground] {ι : Type} [Finite ι] {X : L.Sub ι}

abbrev pascalTripods (m : ℝ × Mark) : L.Sub Unit := lines matrices (m.1, fold m.2)

theorem rational (x : invariants (constants L) pascalTripods X) : field matrices X ∧ ∀ σ, translate matrices 0 σ X = X := by
  have le : formulas (constants L) pascalTripods ≤ formulas _ (lines matrices) := formulas_le (closed_formulas _ _) (fun _ _ _ => formulas_base) (by simp)
  refine ⟨le x, fun σ => base.eq_iff.1 (((carry matrices 0 σ).all_base (le x)).symm.trans ?_)⟩
  refine PartialRankEmbedding.ext_span ((carry matrices 0 σ).all.restrict le) ((SitedFieldEmbedding.id L).toPartialRankEmbedding _) ?_ (fun ⟨j, ξ, m⟩ => ((carry matrices 0 σ).all_leg ..).trans ?_) x
  · rintro _ _ _ ⟨X, k, rfl⟩; exact ((carry matrices 0 σ).all_base (le_invariants k)).trans (congrArg _ (translate_neutral 0 σ k))
  have : conj σ (fold m) = fold m := by obtain ⟨_ | _, _⟩ := m <;> simp [conj, fold, apply_ite σ]
  simp [shifted, this]

namespace Tangents
variable (T : Tangents)

local notation "𝒰" => hyperfilter ℕ
local notation "𝐝" => udiag (hyperfilter ℕ) L

def limit (m : ℝ × Mark) : (FieldUltrapower 𝒰 L).Sub Unit := leg (site m.1) (ulim 𝒰 (T.line · m.1 m.2))

theorem sameType : SameType (SitedFieldEmbedding.toPartialFieldEmb 𝐝 (constants L)) pascalTripods T.limit := fun α _ l m K k => by
  simpa only [limit, pascalTripods, lines, meet_leg, scaleOf_part] using! tendsto_nhds_unique (tendsto_meet_ultralimit 𝒰 _ _ fun _ => K)
    ((T.tendsto_meet (fun a => part (l a) (site (m a).1)) scaleOf (m · |>.2) k).mono_left Nat.hyperfilter_le_atTop)

include T in
theorem exists_invariant : ∃ X : L.Sub Unit, invariants (constants L) pascalTripods X ∧ ¬Neutral X := by
  by_contra! const
  replace const := le_of_unit (N' := constants L) le_invariants le_rfl const
  let c := SitedFieldEmbedding.toPartialFieldEmb 𝐝 (constants L)
  obtain ⟨t⟩ : Nonempty (Carry c.symm T.limit pascalTripods) := SameType.nonempty <| by rintro α _ l m _ ⟨K, k, rfl⟩; rw [c.symm_apply_apply k]; exact (T.sameType l m k).symm
  obtain ⟨ι, _, r, s, k, one, moves⟩ := T.moves
  have e {κ : Type} [Finite κ] (V : Moduli.Rough L κ) i s : (V.step s).comap (RankTwoForms.Integers.Pascal.coord i) =
      first V i (none, s.1) ⊓ first V i (some 0, s.2.1) ⊓ first V i (some 1, s.2.2) := by ext; simp [first, stepOf, Moduli.Rough.step]
  have same := T.close 0
  simp only [Real.exp_zero, Moduli.Rough.rescale_one, fun n => (T.mem n).map_congr fun _ => flow_zero, Moduli.Rough.map_id] at same
  refine moves (shadow_mem 𝒰 (k := constants L) (B := T.limit) (hasPackings le_rfl) r ((same.lim_in T.mem).supermodular _) (fun ι _ X x => ?_)
    (A := fun a => leg (site 0) (ulim 𝒰 fun n => ((T.V n).step (r.p.step a)).comap (RankTwoForms.Integers.Pascal.coord 0))) (fun a => ?_) (fun K => ?_) k s)
  · have n := const (t.inv_mem (by rintro _ _ _ ⟨K, k, rfl⟩; rwa [c.symm_apply_apply k]) mem_range_self x)
    exact ⟨_, n, (t.inv.eq_iff (le_invariants ⟨_, n, rfl⟩) x).1 ((t.inv_const ⟨_, n, rfl⟩).trans (c.symm_apply_apply n))⟩
  · have h m := formulas_leg (k := (constants L).image 𝐝) (A := T.limit) 0 (0, m)
    simp only [limit, line, flow_zero (T.first_mem _ _)] at h
    simpa only [e, Maass.ultralimit_inf, Hom.map_inf] using Class.inf _ (Class.inf _ (h _) (h _)) (h _)
  rw [meet_along fun _ => part (site 0)]
  refine tendsto_nhds_unique (((same.tendsto_type r.p K).mono_left Nat.hyperfilter_le_atTop).congr fun n => ?_) (tendsto_meet_ultralimit 𝒰 _ _ fun _ => K)
  obtain ⟨S, c, o⟩ := (T.generic n 0).exists_on
  rw [(T.mem n).map_congr fun _ => flow_zero] at o; exact (T.starts n).type_eq c o one K

end Tangents

theorem theta_le_invariants : Θ.field ≤ invariants (constants L) pascalTripods ∧ ∀ t σ s, translate matrices t σ (Θ.A s) = Θ.A (s + t) := by
  obtain ⟨X, x, n⟩ := nonempty_tangents.some.exists_invariant
  obtain ⟨e, h⟩ := generates (rational x).1 Θ primes_eq (rational x).2 n
  refine ⟨e.ge.trans (fieldOf_le.2 ⟨le_invariants, fun t => ?_⟩), h⟩
  refine (closed_formulas _ _ _).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨α, _, l, m, K, k, d⟩ := exists_eval x pos
  exact ⟨_, formulas_eval l (fun a => ((m a).1 + t, (m a).2)) k,
    by simpa [shifted] using ((carry matrices t 1).dist_eval (rational x).1 l (fun a => ((m a).1, fold (m a).2)) k).trans_lt d⟩

theorem theta_le : Θ.field ≤ field matrices := fun _ _ _ x => (rational (theta_le_invariants.1 x)).1

theorem translate_theta (t σ) (x : Θ.field X) : translate matrices t σ X = flow t X :=
  fieldOf_ext _ _ theta_le galExt.le (fun n => (translate_neutral t σ n).trans (flow_neutral t n).symm) (fun s => (theta_le_invariants.2 ..).trans (flow_theta ..).symm) x

theorem theta_iff : Θ.field X ↔ field matrices X ∧ ∀ σ, translate matrices 0 σ X = X := by
  refine ⟨fun x => rational (theta_le_invariants.1 x), fun x => ?_⟩
  refine le_of_unit (N := ⨅ σ, agree (translate matrices 0 σ) ((SitedFieldEmbedding.id L).toPartialFieldEmb (field matrices))) (fun _ _ X n => ?_) Θ.constants_le (fun X x => ?_) (by simp [x])
  · simp [translate_neutral _ _ n, le_invariants n]
  replace x : field matrices X ∧ ∀ σ, translate matrices 0 σ X = X := by simpa [forall_and] using x
  by_cases n : Neutral X
  · exact Θ.constants_le n
  simpa [translate_zero x.1] using (generates x.1 Θ primes_eq x.2 n).1.le (fieldOf_self _ 0)

theorem Tangents.alike_limit (T : Tangents) (ξ) {ε} (pos : 0 < ε) :
    ∀ᶠ n in atTop, Alike ε (udiag (hyperfilter ℕ) L <| T.line n ξ ·) fun m => ulim (hyperfilter ℕ) (T.line · ξ m) :=
  (T.cauchy ξ pos).curry.mono fun _ h => .ulim _ (h.filter_mono Nat.hyperfilter_le_atTop)

theorem Tangents.exists_flow (T : Tangents) (t : Carry ((udiag (hyperfilter ℕ) L).toPartialFieldEmb (constants L)) pascalTripods T.limit) :
    ∃ s, ∀ n m, t.inv (T.line n (-s) m) = udiag (hyperfilter ℕ) L (T.line n 0 m) := by
  let d := udiag (hyperfilter ℕ) L
  have mem n ξ m : Θ.field (T.line n ξ m) := flow_mem _ (T.first_mem n m)
  have into ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (x : Θ.field X) : (d.toPartialFieldEmb Θ.field).range (t.inv X) := by
    refine invariants_le le_rfl (fun α _ m ε pos => ?_) (t.inv_mem (C := T.limit) (fun _ _ X k => ⟨X, Θ.constants_le k, rfl⟩) mem_range_self (theta_le_invariants.1 x))
    obtain ⟨n, h⟩ := (eventually_all.2 fun a => T.alike_limit (m a).1 pos).exists
    exact ⟨_, fun a => along_mem.2 ⟨_, mem _ _ _, rfl⟩, (Alike.leg (A := fun ξ m => d (T.line n ξ m)) (B := fun ξ m => ulim _ (T.line · ξ m)) m h).symm⟩
  let φ := (d.toPartialFieldEmb Θ.field).symm.comp (t.inv.restrict theta_le_invariants.1) into
  have spec {ι : Type} [Finite ι] {X : L.Sub ι} (x : Θ.field X) : Θ.field (φ X) ∧ t.inv X = d (φ X) := by
    obtain ⟨Y, y, e⟩ := into x
    rw [show φ X = Y from (congrArg _ e.symm).trans ((d.toPartialFieldEmb _).symm_apply_apply y)]; exact ⟨y, e.symm⟩
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : φ X = X := d.eq_iff.1 ((spec (Θ.constants_le n)).2.symm.trans (t.inv_const n))
  obtain ⟨s, h⟩ := (theorem4 Θ).embeddings φ isClosure (fun _ _ _ => const) fun _ _ _ ⟨_, x, e⟩ => e ▸ galExt.le (spec x).1
  refine ⟨s, fun n m => ?_⟩
  rw [(spec (mem _ _ _)).2, fieldOf_ext φ (flow s) le_rfl galExt.le (fun n => (const n).trans (flow_neutral s n).symm) (fun t => (h t).trans (flow_theta ..).symm) (mem _ _ _),
    Tangents.line, flow_flow _ _ (T.first_mem n m), neg_add_cancel]; rfl

omit [Ground] in
theorem Alike.dist_joint {Ω : Lin} [Tensor Ω] {ε} {A B : Mark → Ω.Sub Unit} (h : Alike ε A B) (z : 0 ≤ ε) (o : ι → Option Site) (m : ι → Mark) (K) :
    dist (meet (fun a => part (o a) 0) (fun a => (o a).elim A (fun _ => B) (m a)) K) (meet (fun a => part (o a) 0) (B <| m ·) K) ≤ Nat.card ι * ε := by
  simpa only [cell_part] using Alike.lines (ε := ε) (A := fun j => (cell.symm j).1.elim A fun _ => B) (B := fun _ => B) (fun a => part (o a) 0) m
    (fun j => by cases (cell.symm j).1; exacts [h.comp _, .of_dist (by simp [z])]) K

omit [Ground] in
theorem Carry.meet_joint {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k : SubField Ω} {c : PartialFieldEmb k Ω'} {μ : Type} {A : μ → _} {B} (t : Carry c A B) {X : Mark → _}
    (x : ∀ m, invariants k A (X m)) (f : Mark → μ) (o : ι → Option Site) (m : ι → Mark) {K} (mem : k K) (on : On ∅ K) :
    meet (fun a => part (o a) 0) (fun a => (o a).elim (t.inv <| X ·) (fun _ => (B <| f ·)) (m a)) (c K) =
      meet (fun a => part (o a) 0) (fun a => (o a).elim X (fun _ => (A <| f ·)) (m a)) K := by
  have fix {Ω : Lin} [Tensor Ω] {K : Ω.Sub ι} (o : On ∅ K) : base K = K := (along_eq (g := 1) o (by simp)).trans (perm_one _)
  have on' := Moduli.Invariants.on_map c mem on
  have leaf a : formulas k A (along (part (o a)) ((o a).elim X (fun _ => (A <| f ·)) (m a))) := by cases o a; exacts [x _, formulas_leg _ _]
  rw [← rk_eq_meet _ _ on, ← rk_eq_meet _ _ on', ← fix on']; nth_rw 2 [← fix on]
  rw [← t.all.rk_eq (Class.inf _ (box_mem leaf) (formulas_base mem)), t.all.map_inf (box_mem leaf) (formulas_base mem), map_box_of_mem _ leaf,
    t.all_base (le_invariants mem), t.inv_const mem]
  congr! 4 with a; cases o a; exacts [(t.all_base (x _)).symm, (t.all_leg _ _).symm]

theorem exists_approaches : ∃ X : ℕ → Mark → L.Sub Unit, (∀ n m, Θ.field (X n m)) ∧ Approaches (Prod.snd ⁻¹' tripod) (lines matrices ⟨0, ·⟩) X := by
  obtain ⟨T⟩ := nonempty_tangents
  obtain ⟨t⟩ := T.sameType.nonempty
  obtain ⟨s, e⟩ := T.exists_flow t
  have mem n m : Θ.field (T.line n (-s) m) := flow_mem _ (T.first_mem n m)
  refine ⟨(T.line · (-s)), mem, fun α _ g K k o => ?_⟩
  simp only [assign, rk_eq_meet _ _ o]
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (Nat.card α)
  filter_upwards [T.alike_limit 0 pos] with n like
  replace like : Alike δ (udiag (hyperfilter ℕ) L <| T.line n 0 ·) fun m => T.limit (0, m) := by simpa only [Tangents.limit, Alike.along_right] using like
  have a := like.dist_joint pos.le (g · |>.1.1) (g · |>.1.2) ((udiag (hyperfilter ℕ) L).toPartialFieldEmb (constants L) K)
  have b := t.meet_joint (fun m => theta_le_invariants.1 (mem n m)) (0, ·) (g · |>.1.1) (g · |>.1.2) k o
  have c := T.sameType (fun a => part (g a).1.1 0) (fun a => (0, (g a).1.2)) k
  simp only [e] at b; rw [b, c] at a
  have elim (o : Option Site) (P Q : Mark → L.Sub Unit) m : o.elim P (fun _ => Q) m = if o.isSome then Q m else P m := by cases o <;> rfl
  simpa only [elim, pascalTripods, fun a => fold_eq (m := (g a).1.2) (g a).2, ite_self] using a.trans_lt small

end GaussianVarieties.Pascal
