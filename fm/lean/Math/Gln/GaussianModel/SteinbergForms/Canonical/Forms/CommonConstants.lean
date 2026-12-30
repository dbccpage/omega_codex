import Gln.GaussianModel.SteinbergForms.Canonical.Forms.Fractions
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ValuedFields.Adic

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations GaussianFoundations.Galois RankTwoForms Filter Topology Filling Filling.FilledFibreForms Lin.Sub
open ValuedField hiding Lies Apart vol
open GaussianFoundations.Laurent (Lies lies_pi)
open SteinbergRankThree (Bop)

set_option linter.unusedSectionVars false

structure Setting (m : ℕ) (ι : Type) where
  τ : {θ : ℝ // 1 ≤ θ}
  slab : ι → ChartWithDepth m τ
  Q : Rational (slab · |>.toChart)
  spans : Q.Spans

namespace Setting
variable {m : ℕ} {ι : Type} (X : Setting m ι) {S : Set Site} {ε t : ℝ}

abbrev θ : ℝ := X.τ

theorem pos : 0 < X.θ := one_pos.trans_le X.τ.2

abbrev C (p : ι) := (X.slab p).toChart
abbrev A := ∀ p, (X.slab p).Form

def integers : Subring (Bop X.Q.F) where
  carrier := {x | Low 0 x}
  zero_mem' := Low.zero
  one_mem' := Low.one
  add_mem' := Low.add
  neg_mem' := Low.neg
  mul_mem' h k := (Low.mul h k).mono

instance : IsInvariantSubring Laurent.Sym X.integers := ⟨fun g _ h => Low.perm h g⟩

theorem low_map (p) {c : Bop X.Q.F} (h : Low t c) : SteinbergRankThree.Divisible t ((X.Q.emb p).onMap (Bop.val c)) := by
  simpa using Absolute.Valued.divisible_map (X.Q.scales p) h.1

def op (p : ι) : X.integers →+* Bop (X.C p).K where
  toFun c := .mk _ ⟨0, X.low_map p c.2⟩
  map_one' := Bop.ext (by simp)
  map_zero' := Bop.ext (by simp)
  map_add' _ _ := Bop.ext (by simp)
  map_mul' _ _ := Bop.ext (by simp)

theorem low_op (p c) : Low 0 (X.op p c) := ⟨X.low_map p c.2⟩
theorem graph_op (p c) : (Bop.val (X.op p c)).graph = X.Q.emb p (Bop.val c.1).graph := (Hom.map_graph ..).symm

theorem op_smul (p) (g : Laurent.Sym) (c) : X.op p (g • c) = g • X.op p c := Bop.ext <| Lin.Map.graph_injective <| by
  simp only [graph_op, val_smul, Bop.val_perm, ← Hom.map_graph]; exact (X.Q.emb p).map_perm ..

def strict (p : ι) : X.integers →+* (X.slab p).strict := ((Pi.constRingHom _ _).comp (X.op p)).codRestrict _ fun c => ⟨0, (X.slab p).const_integral (X.low_op p c)⟩

theorem strict_mem (p c) : X.strict p c ∈ form 0 := (X.slab p).const_integral (X.low_op p c)
theorem strict_smul (p) (g : Laurent.Sym) (c) : X.strict p (g • c) = g • X.strict p c := Subtype.ext (funext fun _ => X.op_smul ..)

theorem wide (p) (c : ℕ → X.integers) : (X.strict p <| c ·) ∈ (X.slab p).wide 0 := fun _ _ => .of_forall fun _ => widen (X.strict_mem ..)

def bounded (p : ι) : (ℕ → X.integers) →+* (X.slab p).bounded := ((X.strict p).compLeft ℕ).codRestrict _ fun c => ⟨0, X.wide p c⟩

def constant : (ℕ → X.integers) →+* X.A := RingHom.pi fun p => (X.slab p).ore.map.comp (X.bounded p)

variable [Fintype ι]

theorem constant_mem (c) : X.constant c ∈ form 0 := fun p => Ore.Frac.of (X.wide p c)

theorem constant_smul (g : Laurent.Sym) (c) : X.constant (g • c) = g • X.constant c :=
  funext fun p => Subtype.ext (congrArg (X.slab p).toFn (a₂ := g • X.bounded p c) (Subtype.ext (funext fun _ => X.strict_smul ..)))

def power (t : ℝ) : X.integers := ⟨(Bop.power X.Q.F |t|).1, Low.mono (t := |t|) ⟨by simp [SteinbergRankThree.Divisible]⟩ (abs_nonneg t)⟩

theorem low_power (p) (h : 0 ≤ t) : Low t (X.op p (X.power t)) := ⟨X.low_map p ⟨by simp [power, SteinbergRankThree.Divisible, abs_of_nonneg h]⟩⟩

theorem size_power (p) (h : 0 ≤ t) : X.θ - t ≤ (X.C p).size X.θ fun _ => X.op p (X.power t) := by
  have l : ball t ≤ (X.op p (X.power t)).lattice := by
    have := act_mono (Bop.val (X.op p (X.power t))) ((X.low_map p (t := -t) (c := (Bop.power _ |t|)⁻¹.1)
      ⟨let := (X.C p).datum; Bop.deep_iff.1 ((Bop.Deep.power_inv |t|).mono (by rw [abs_of_nonneg h]))⟩).act_le t)
    rw [← act_comp] at this
    refine le_trans (le_of_eq ?_) (by simpa only [add_neg_cancel] using! this)
    have e := congr(((X.Q.emb p).onMap (Bop.val $((Bop.power X.Q.F |t|).mul_inv))).act (ball t)).symm
    rw [map_mul] at e; simpa [op, power, -Bop.val_power] using e
  have : (X.C p).mean.IsMean := inferInstanceAs (X.slab p).mean.IsMean
  rw [Chart.size, Weight.const, this.1, one_mul]
  obtain k | k := le_total X.θ t; exact (sub_nonpos.2 k).trans (len_nonneg ..)
  simpa [len_ball_ball k] using! len_mono (le_inf l (l.trans ((X.low_power p h).mono (s := -1)).1)) (le_refl (ball X.θ))

theorem exists_turn {Θ : X.Q.F.Sub (Unit ⊕ Unit)} (k : Hall.Unimodular Θ) (q : IsPacking Θ) : ∃ c d : X.integers, c * d = 1 ∧
    ∀ p (x y : Bop (X.C p).K), dist (turn (X.Q.emb p Θ) (Bop.val x).graph) (Bop.val y).graph = 2 * (X.op p c * x - y * X.op p c).rank := by
  obtain ⟨θ, rfl, -⟩ := exists_dist_turn q
  have i := k .fst; have j := k .snd
  rw [q.target] at j; rw [show θ.graph.map .fst = ⊤ by ext; simp] at i
  have mem {z} (h : z ∈ lat θ.graph) : (z <| .inl ·) ∈ (ball 0 : X.Q.F.Mod Unit) ∧ (z <| .inr ·) ∈ (ball 0 : X.Q.F.Mod Unit) ∧ sub.onMap θ (z <| .inl ·) = (z <| .inr ·) :=
    ⟨pull_ball h.2 _, pull_ball h.2 _, Lin.Map.mem_graph.1 (sub.map_graph.le h.1)⟩
  have low : θ.act (ball 0) ≤ ball 0 := act_le_iff.2 fun x h => by
    obtain ⟨z, k, rfl⟩ := mem_map.1 (i.le (x := x) (by simpa)); simp [mem_preact, mem k]
  obtain ⟨θ', low', inv⟩ := SteinbergRankThree.exists_comp_of_act_le (a := (1 : X.Q.F.Map Unit Unit)) (b := θ) fun x h => by
    obtain ⟨z, k, rfl⟩ := mem_map.1 (j.le (x := x) (by simpa using h)); exact (mem_act _).2 ⟨_, (mem k).1, by simp [mem k]⟩
  let C : X.integers := ⟨.mk θ ⟨0, low⟩, ⟨low⟩⟩
  refine ⟨C, ⟨.mk θ' ⟨0, low'⟩, ⟨low'⟩⟩, Subtype.ext (Bop.ext inv), fun p x y => ?_⟩
  obtain ⟨τ, graph, rank⟩ := exists_dist_turn (q.hom (X.Q.emb p).toHom)
  obtain rfl := Lin.Map.graph_injective (graph.trans (X.graph_op _ C).symm)
  simpa only [Bop.rank, map_sub, map_mul] using rank ..

variable [Nonempty ι]

instance : Constants X.A where
  const := X.constant.range
  const_form := by rintro _ ⟨c, rfl⟩; exact X.constant_mem c
  smul_const g := by rintro _ ⟨c, rfl⟩; exact ⟨_, X.constant_smul g c⟩
  units I _ _ _ := by
    let := (X.C (Classical.arbitrary ι)).datum
    obtain ⟨P⟩ := nonempty_packing (K := X.Q.F) (ι := I) Set.countable_empty
    let e i j : ℕ → X.integers := fun _ => ⟨P.u i, ⟨Bop.norm_le_one_iff.1 (P.norm_u i)⟩⟩ * ⟨P.w j, ⟨Bop.norm_le_one_iff.1 (P.norm_w j)⟩⟩
    refine ⟨(X.constant <| e · ·), by simp, fun i j k l => ?_, by rw [← map_sum, ← X.constant.map_one]; congr 1; ext : 2; simp [e, P.sum]⟩
    rw [← map_mul, ← X.constant.map_zero, ← apply_ite]; congr 1; ext : 2
    split_ifs with h <;> simp only [e, Pi.mul_apply, Subring.coe_mul] <;> rw [← mul_assoc, mul_assoc (P.u i)]
    exacts [by rw [h, P.w_u, P.u_q], by simp [P.w_u_ne h]]

end Setting
end SteinbergForms.Canonical.Forms
