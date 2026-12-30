import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Jets.Lattice

noncomputable section
namespace QuaternionForms.Global.Charts.Jets
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite Polys
open GaussianFoundations (Flow)
variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {P Q : Profile Z} {j : ℕ → Entire L}
  {γ δ : Type*} [MulAction 𝔖 γ] [MulAction 𝔖 δ] {z : γ} {q : Const L} {m a : Entire L} {T : Kernels α} {R : Rules α κ} {φ ψ : Poly (Const L)}

theorem exists_of_graph {X : Submodule Lᵐᵒᵖ (L × L)} (f : ∀ p ∈ X, p.1 = 0 → p.2 = 0) (d : ∀ r < 1, ∃ p ∈ X, r < ‖p.1‖) :
    ∃ r, ∀ p ∈ X, p.2 = r * p.1 := by
  have le p (m : p ∈ X) : ‖p.2‖ ≤ ‖p.1‖ := by
    obtain ⟨s, e⟩ := OpField.regular p.1
    have : p.2 = p.2 * s * p.1 := by simpa [sub_eq_zero, mul_assoc] using f _ (sub_mem m (X.smul_mem (op (s * p.1)) m)) (by simp [← mul_assoc, e])
    exact this ▸ rank_mul_le_right ..
  have ex (n : ℕ) : ∃ r, ∀ p ∈ X, ‖r * p.1 - p.2‖ ≤ 1 / 2 ^ n := by
    obtain ⟨t, m, l⟩ := d (1 - 1 / 2 ^ n) (by simp)
    obtain ⟨s, e⟩ := OpField.regular t.1
    refine ⟨t.2 * s, fun p k => ?_⟩
    have a := le _ (sub_mem (X.smul_mem (op (s * p.1)) m) k)
    have b := rank_mul_le_left (1 - t.1 * s) p.1
    rw [rank_one_sub (by rw [← mul_assoc, e]), rank_mul_quasi e, one_sub_mul, norm_sub_rev] at b
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, op_smul_eq_mul, ← mul_assoc] at a; linarith
  choose r h using ex
  obtain ⟨b, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric_two (f := r) (C := 5) fun n => by
    obtain ⟨p, m, l⟩ := d (1 - 1 / 2 ^ n) (by simp)
    have a := norm_sub_le_of_le (h n p m) (h (n + 1) p m)
    have b := rank_sylvester (r n - r (n + 1)) p.1
    rw [sub_sub_sub_cancel_right, ← sub_mul] at a
    rw [dist_eq_norm]; linear_combination a + b + l.le
  refine ⟨b, fun p m => tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (h · p m) ?_)) (t.mul_const _)⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem takes_left {a b : L} {x y : Const L} (h : T.Takes a φ ψ) (p : y ⫫ T.frame) (e : b * x = y * a) : T.Takes b (x • φ) (y • ψ) :=
  (congrArg T.Vanishes (by ext; simp [mul_sub, ← mul_assoc, e])).mp (Kernels.Vanishes.mul (a := (y : L)) h (by apart))

theorem jet_left {x : Const L} (p : x ⫫ j) : jet j (x • φ) = (entire L).ofConst x * jet j φ := by
  ext; simp only [CSubring.Ty.coe_mul, coe_jet, CSubring.coe_ofConst]
  rw [← toJets_left (by apart)]; congr 1; ext; simp

def ActsAs (T : Kernels α) (j : ℕ → Entire L) (a r : Entire L) : Prop := ∀ φ ψ, T.Takes a φ ψ → jet j ψ = r * jet j φ

theorem actsAs_const {x : Const L} (p : x ⫫ j) : ActsAs T j ((entire L).ofConst x) ((entire L).ofConst x) := fun φ ψ t => by
  rw [← jet_left p, sub_eq_zero.1 (Kernels.Vanishes.eq_zero (φ := ψ - x • φ) ((congrArg T.Vanishes (by ext; simp)).mp t))]

theorem ActsAs.copy {r} {g : 𝔖} (h : ActsAs T j a r) (e : g • T.frame = T.frame) (f : g • j = j) : ActsAs T j (g • a) (g • r) := fun φ ψ t => by
  simpa [copy_jet, f] using congrArg (g • ·) (h (g⁻¹ • φ) (g⁻¹ • ψ) (by simpa using takes_copy t (inv_smul_eq_iff.2 e.symm)))

local instance entireMetric : MetricSpace (Entire L) := inferInstanceAs (MetricSpace (entire L).toSubring)
local instance entireUniform : IsUniformAddGroup (Entire L) := (entire L).toSubring.toAddSubgroup.isUniformAddGroup
local instance entireRing : IsTopologicalRing (Entire L) := inferInstanceAs (IsTopologicalRing (entire L).toSubring)
local instance entireComplete : CompleteSpace (Entire L) := isClosed_entire.completeSpace_coe

theorem exists_rest [Nominal γ] {x : δ} (h : x ⫫ z) (f : Frame) :
    ∃ F : Frame, f ⫫ F ∧ F ⫫ z ∧ ∀ g : 𝔖, g • (f, F) = (f, F) → g • x = x := by
  classical
  obtain ⟨a, p, l⟩ := h.exists_frame
  obtain ⟨e, k⟩ := Frame.exists_fresh (a, f, z)
  simp only [apart_prod, Frame.apart_frame] at k
  obtain ⟨S, s, t⟩ := p.prod k.2.2
  simp only [lies_prod, Frame.lies_iff, range_subset_iff] at s
  refine ⟨⟨fun n => if a n ∈ range f then e n else a n, fun m n => ?_⟩, Frame.apart_frame.2 (by grind), ⟨S, Frame.lies_iff.2 (by grind), t⟩, fun g o => ?_⟩
  · have := @a.injective m n; have := @e.injective m n; grind
  · simp only [Prod.smul_mk, Prod.mk.injEq, Frame.smul_eq_iff] at o
    exact l.fixed (forall_mem_range.2 fun n => by have := o.2 n; grind)

namespace Presents
variable (h : Presents R.T P Q q j m)
include h

section
variable (t : (a : L) ∈ R.tame) (p : a ⫫ (R.frame, j, q))
include t p

theorem exists_dom {E : Type} [OpField E] (z : Entire L →ᵣ E) {r : ℝ} (l : r < 1) : ∃ φ ψ, R.T.Takes a φ ψ ∧ r < ‖z (jet j φ)‖ := by
  obtain ⟨u, n⟩ := h.onto (1 - r) (by simpa)
  obtain ⟨φ, x, e⟩ : ∃ φ : (⊤ : Submodule (Const L)ᵐᵒᵖ (Poly (Const L))), jet j φ ∣ pairing (.id L) (.id L) j u := by
    clear n
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ a b => exact a.elim fun φ a => b.elim fun ψ b => (exists_dvd_jet _ φ ψ).imp fun _ d => by simpa using (d.1.trans a).add (d.2.trans b)
    | single n x => exact ⟨⟨.single n 1, trivial⟩, by simp [jet_eq, pairing]⟩
  obtain ⟨⟨φ, m⟩, k⟩ := exists_mem_dom R t (j := j) (φ := φ) (r := r) (by apart!) z <| by
    have a := z.tp.abs_rank_sub_le 1 (pairing (.id L) (.id L) j u)
    rw [coe_pairing, e] at a; simp at a
    linarith [(abs_le.1 a).2, rank_mul_le_left (z (jet j φ)) (z x)]
  exact (mem_dom.1 m).elim fun ψ t => ⟨φ, ψ, t, k⟩

theorem cancel {r s : Entire L} (e : ∀ φ ψ, R.T.Takes a φ ψ → r * jet j φ = s * jet j φ) : r = s := by
  refine CSubring.Ty.ext (eq_of_forall_dist_le fun ε o => ?_)
  obtain ⟨φ, ψ, t, l⟩ := h.exists_dom t p (entire L).incl (sub_lt_self 1 o)
  have := rank_sylvester ((r : L) - s) (jet j φ)
  rw [sub_mul, ← CSubring.Ty.coe_mul, e φ ψ t] at this
  simp [dist_eq_norm] at *; linarith

theorem exists_actsAs : ∃ r, ActsAs R.T j a r := by
  obtain ⟨r, e⟩ := exists_of_graph (X := .span Lᵐᵒᵖ {p | ∃ φ ψ, R.T.Takes a φ ψ ∧ p = ((jet j φ : L), (jet j ψ : L))}) (fun v m => by
    obtain ⟨n, x, y, rfl⟩ := Submodule.mem_span_set'.1 m
    choose φ ψ k e using fun i => (y i).2
    have iff (φ : Fin n → _) : ∑ i, x i • (jet j (φ i) : L) = 0 ↔ ∑ i, x i • toField (q • φ i) ∈ R.K Q := by
      simp only [coe_jet, ← map_smul, ← map_sum, h.ker]
      exact iff_of_eq (congrArg _ (by ext; simp [Finset.mul_sum, mul_assoc]))
    simp only [e, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, iff]
    exact R.linear (x := fun i => (x i).unop) t (by apart!) fun i => takes_left (k i) h.apart (Apart.comm (by apart!)))
    fun r l => let ⟨φ, ψ, t, l⟩ := h.exists_dom t p (entire L).incl l; ⟨_, Submodule.subset_span ⟨φ, ψ, t, rfl⟩, l⟩
  replace e φ ψ t : (jet j ψ : L) = r * jet j φ := e _ (Submodule.subset_span ⟨φ, ψ, t, rfl⟩)
  refine ⟨.mk r fun E _ z => z.pol_eq_zero.1 (le_antisymm (le_of_forall_gt fun ε o => ?_) (by simp)), fun φ ψ t => CSubring.Ty.ext (e φ ψ t)⟩
  obtain ⟨φ, ψ, t, l⟩ := h.exists_dom t p z.hom (sub_lt_self 1 o)
  obtain ⟨b, f, i, -, n⟩ := z.exists_quasi (z.coe_entire_mem (jet j φ))
  refine (z.pol_le (mul_mem (z.coe_entire_mem (jet j ψ)) f) r).trans_lt ?_
  grw [e φ ψ t, mul_assoc, ← mul_one_sub, rank_mul_le_right, rank_one_sub (by rw [mul_assoc, ← mul_assoc b, i]), rank_quasi_mul i, n]
  simp at l; linarith

end

theorem jet_sum {n : ℕ} {a r : Fin n → Entire L} {φ : Fin n → Poly (Const L)} (t : ∀ i, (a i : L) ∈ R.tame) (p : ∀ i, a i ⫫ (R.frame, j, q))
    (k : ∀ i, ActsAs R.T j (a i) (r i)) (v : R.T.Vanishes (toField ψ - ∑ i, (a i : L) • toField (φ i))) : jet j ψ = ∑ i, r i * jet j (φ i) := by
  obtain ⟨e, U, -, rk, -, o, u⟩ := Mx.exists_full (Const L) (Option (Fin n)) (R.frame, j, q, jet j ψ - ∑ i, r i * jet j (φ i), a)
  have com i l : Commute (a i : L) (U.inj l) := by have := u l; have : a i ⫫ U.inj l := Apart.apply (by apart!) i; exact Apart.comm (by apart)
  let b : Entire L := ∑ i, (entire L).ofConst (U.proj (some i)) * a i
  have coe : (b : L) = ∑ i, (U.proj (some i) : L) * a i := map_sum (entire L).incl ..
  have bt : (b : L) ∈ R.tame := coe ▸ sum_mem fun i _ => mul_mem (by simp) (t i)
  obtain ⟨s, acts⟩ := h.exists_actsAs bt (sum_apart fun i _ => mul_apart (NHom.apart _ (by have := (u i).2; apart!)) (p i))
  have mul i : (b : L) * U.inj (some i) = e * a i := by
    simp only [coe, Finset.sum_mul, (com _ _).right_comm, ← Const.coe_mul, U.proj_mul_inj]; simp [apply_ite Const.val]
  have ej : e ⫫ j := by apart!
  have ef : e ⫫ R.frame := by apart!
  have uj i : U.inj i ⫫ j := by have := (u i).1; apart!
  have key i : s * (entire L).ofConst (U.inj (some i)) = (entire L).ofConst e * r i := h.cancel (t i) (p i) fun φ ψ t => by
    simpa only [jet_left ej, jet_left (uj _), k i φ ψ t, mul_assoc] using (acts _ _ (takes_left t ef (mul i))).symm
  have := acts (∑ i, U.inj (some i) • φ i) (e • ψ) <|
    (congrArg R.T.Vanishes (by
      ext n
      have : toField (∑ i, U.inj (some i) • φ i) n = ∑ i, (U.inj (some i) : L) * φ i n := by rw [toField_apply, Finsupp.finsetSum_apply]; exact map_sum (Const.incl L) ..
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, this]
      simp [mul_sub, Finset.mul_sum, ← mul_assoc, mul])).mp (v.mul (a := (e : L)) (by apart))
  simp only [map_sum, jet_left ej, jet_left (uj _), Finset.mul_sum, ← mul_assoc, key] at this
  simp only [mul_assoc, ← Finset.mul_sum] at this
  rw [← sub_eq_zero, ← mul_sub] at this
  rw [← sub_eq_zero]
  generalize jet j ψ - _ = d at *
  have rank := Apart.rank_mul (x := (e : L)) (y := (d : L)) (by apart!)
  rw [show (e * d : L) = 0 from congrArg CSubring.Ty.val this, show ‖(e : L)‖ = _ from rk] at rank
  exact CSubring.Ty.ext (by simpa [Nat.cast_add_one_ne_zero] using rank)

theorem actsAs_mul {b r s : Entire L} (t : (a : L) ∈ R.tame) (p : a ⫫ (R.frame, j, q)) (k : ActsAs R.T j a r) (t' : (b : L) ∈ R.tame)
    (p' : b ⫫ (R.frame, j, q)) (k' : ActsAs R.T j b s) : ActsAs R.T j (a * b) (r * s) := by
  obtain ⟨x, l⟩ := h.exists_actsAs (a := a * b) (mul_mem t t') (mul_apart p p')
  refine (congrArg _ (h.cancel t' p' fun φ ψ v => ?_)).mp l
  have := h.jet_sum (a := ![a * b, a]) (r := ![x, r]) (φ := ![φ, -ψ]) (ψ := 0) (Fin.forall_fin_two.2 ⟨mul_mem t t', t⟩)
    (Fin.forall_fin_two.2 ⟨mul_apart p p', p⟩) (Fin.forall_fin_two.2 ⟨l, k⟩)
    ((congrArg R.T.Vanishes (by ext; simp [mul_assoc, sub_eq_add_neg])).mp (Kernels.Vanishes.mul (a := (a : L)) v (by apart!)))
  simpa [add_neg_eq_zero, k' φ ψ v, mul_assoc] using this.symm

theorem actsAs_add {b r s : Entire L} (t : (a : L) ∈ R.tame) (p : a ⫫ (R.frame, j, q)) (k : ActsAs R.T j a r) (t' : (b : L) ∈ R.tame)
    (p' : b ⫫ (R.frame, j, q)) (k' : ActsAs R.T j b s) : ActsAs R.T j (a + b) (r + s) := fun φ ψ v => by
  simpa [add_mul] using h.jet_sum (a := ![a, b]) (r := ![r, s]) (φ := ![φ, φ]) (ψ := ψ) (Fin.forall_fin_two.2 ⟨t, t'⟩)
    (Fin.forall_fin_two.2 ⟨p, p'⟩) (Fin.forall_fin_two.2 ⟨k, k'⟩) ((congrArg R.T.Vanishes (by ext; simp [add_mul])).mp v)

theorem exists_graph : ∃ G : Subring (Entire L × Entire L), ∀ a r, (a, r) ∈ G ↔ (a : L) ∈ R.tame ∧ a ⫫ (R.frame, j, q) ∧ ActsAs R.T j a r := by
  let S : Subsemigroup (Entire L × Entire L) := ⟨{x | (x.1 : L) ∈ R.tame ∧ x.1 ⫫ (R.frame, j, q) ∧ ActsAs R.T j x.1 x.2},
    fun ⟨t, p, k⟩ ⟨t', p', k'⟩ => ⟨mul_mem t t', mul_apart p p', h.actsAs_mul t p k t' p' k'⟩⟩
  have cs (x : Const L) (p : x ⫫ (R.frame, j, q)) : ((entire L).ofConst x, (entire L).ofConst x) ∈ S :=
    ⟨by simp, NHom.apart _ p, actsAs_const (by apart!)⟩
  exact ⟨⟨⟨⟨S, cs 1 one_apart⟩, fun ⟨t, p, k⟩ ⟨t', p', k'⟩ => ⟨add_mem t t', add_apart p p', h.actsAs_add t p k t' p' k'⟩, cs 0 zero_apart⟩,
    fun {x} m => (congrArg (· ∈ S) (neg_one_mul x)).mp (S.mul_mem (cs (-1) (neg_apart one_apart)) m)⟩, fun _ _ => .rfl⟩

theorem exists_linear [Nominal γ] (p : (R.frame, j, q) ⫫ z) : ∃ (ρ : Act (Entire L) (Entire L)) (F : Frame), Over (entire L).ofConst ρ ∧
    R.frame ⫫ F ∧ F ⫫ z ∧ ρ ⫫ z ∧ Linear R.T (entire L).ofConst F j ρ := by
  obtain ⟨G, iff⟩ := h.exists_graph
  have := exists_act R.T (entire L).ofConst (fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _)
    (fun U m => (Metric.nhds_basis_closedBall.mem_iff.1 m).imp fun ε k => ⟨k.1, fun b s => k.2 ((dist_zero_right (b : L)).trans_le (small_iff.1 s))⟩) G p
  simp only [iff] at this
  obtain ⟨ρ, a, o, g⟩ := this (fun g e a r ⟨t, p, k⟩ => ⟨R.tame.smul_mem g t, e ▸ p.smul g, k.copy (congrArg (·.1) e) (congrArg (·.2.1) e)⟩)
    (fun a t p => (h.exists_actsAs t p).imp fun _ k => ⟨t, p, k⟩)
    (fun r ⟨t, p, k⟩ => h.cancel t p fun φ ψ t => (k φ ψ t).symm.trans (actsAs_const zero_apart φ ψ t))
    fun x p => ⟨R.tame.coe_const_mem x, NHom.apart _ p, actsAs_const (by apart!)⟩
  obtain ⟨F, f, d, l⟩ := exists_rest (p.prod a) R.frame
  refine ⟨ρ, F, o, f, d, a, fun n a φ ψ k v => ?_⟩
  have p i := apart_prod.1 ((apart_prod.2 (k i).2).symm.of l).symm
  simpa only [jet_eq] using h.jet_sum (fun i => (k i).1) (fun i => (p i).1) (fun i => (g _ (k i).1 (p i).1 (p i).2).2.2) v

end Presents
end QuaternionForms.Global.Charts.Jets
