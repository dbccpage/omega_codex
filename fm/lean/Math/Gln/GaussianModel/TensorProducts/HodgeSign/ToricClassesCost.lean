import Gln.GaussianModel.TensorProducts.HodgeSign.Toric

noncomputable section
namespace GaussianTensorProducts.Sign
open Grand Grand.Sign Finset Toric Filter Topology
open Chow (of)

variable {E : Type} [AddCommGroup E] {k : ℕ} {ι : Type*} (Y : Numbers E (2 * k + 1 + 1)) {c c' : ℝ}

structure Fits (H D : Val E → ℝ) (L : Fin (k + 1) → Val E → ℝ) : Prop where
  nonneg : 0 ≤ D
  dominates : Dominates H D
  summand (i) : Summand H D (L i)

def price (H D : Val E → ℝ) (L : Fin (k + 1) → Val E → ℝ) : ℝ := Y.num (of D * (∏ i, of (L i)) * of H ^ k)

def HasToricErrorBoundCost (H : Val E → ℝ) (c : ℝ) (y : Chow E) : Prop := ∃ (J : Type) (_ : Fintype J) (α : J → ℝ) (D : J → _) (L : J → _),
  (∀ j, Fits H (D j) (L j) ∧ ∀ i, of (L j i) ∈ ample H) ∧ ∑ j, |α j| * √(price Y H (D j) (L j)) ≤ c ∧ y = ∑ j, α j • (of (D j) * ∏ i, of (L j i))

def HasLimitToricErrorBound (H : ℕ → Val E → ℝ) (c : ℝ) (y : ℕ → Chow E) : Prop := ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, HasToricErrorBoundCost Y (H n) (c + ε) (y n)

variable {Y}

section
variable {H K D : Val E → ℝ} {L : Fin (k + 1) → Val E → ℝ} {x y : Chow E}

theorem Summand.of_polytope {L} (p : IsPolytope L) (q : IsPolytope (H - L)) : Summand H D L := ⟨p, _, q, by simp, by simp⟩

theorem Fits.mono (h : Fits H D L) (p : IsPolytope (K - H)) : Fits K D L := ⟨h.1, h.2.mono p, fun i => let ⟨q, _, r, a, b⟩ := h.3 i
  ⟨q, _, r.add p, fun G => by dsimp; linarith [a G], fun G n => by dsimp; linarith [b G n]⟩⟩

theorem mem_ample {L} (p : IsPolytope L) (q : IsPolytope (H - L)) : of L ∈ ample H := Submodule.subset_span ⟨L, (Dominates.self p).mono q, rfl⟩

theorem Fits.hasToricErrorBoundCost_sqrt (h : Fits H D L) (m : ∀ i, of (L i) ∈ ample H) (l : price Y H D L ≤ c) : HasToricErrorBoundCost Y H √c (of D * ∏ i, of (L i)) :=
  ⟨Unit, inferInstance, 1, fun _ => D, fun _ => L, fun _ => ⟨h, m⟩, by simpa using Real.sqrt_le_sqrt l, by simp⟩

theorem HasToricErrorBoundCost.zero : HasToricErrorBoundCost Y H 0 0 := ⟨Empty, inferInstance, 0, 0, 0, nofun, by simp, by simp⟩

theorem HasToricErrorBoundCost.mono (l : c ≤ c') : HasToricErrorBoundCost Y H c y → HasToricErrorBoundCost Y H c' y | ⟨J, _, α, D, L, f, b, e⟩ => ⟨J, _, α, D, L, f, b.trans l, e⟩

theorem HasToricErrorBoundCost.add : HasToricErrorBoundCost Y H c x → HasToricErrorBoundCost Y H c' y → HasToricErrorBoundCost Y H (c + c') (x + y)
  | ⟨J, _, α, D, L, f, b, e⟩, ⟨J', _, α', D', L', f', b', e'⟩ =>
    ⟨J ⊕ J', inferInstance, Sum.elim α α', Sum.elim D D', Sum.elim L L', Sum.forall.2 ⟨f, f'⟩, by simpa using add_le_add b b', by simp [e, e']⟩

theorem HasToricErrorBoundCost.smul (a : ℝ) : HasToricErrorBoundCost Y H c y → HasToricErrorBoundCost Y H (|a| * c) (a • y)
  | ⟨J, _, α, D, L, f, b, e⟩ => ⟨J, ‹_›, a • α, D, L, f, by simpa [mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left b (abs_nonneg a), by simp [e, smul_sum, mul_smul]⟩

theorem HasToricErrorBoundCost.of_polytopes (z : 0 ≤ D) (d : Dominates H D) (p : ∀ i, IsPolytope (L i)) (r : ∀ i, IsPolytope (H - L i)) (l : price Y H D L ≤ c) :
    HasToricErrorBoundCost Y H √c (of D * ∏ i, of (L i)) := Fits.hasToricErrorBoundCost_sqrt ⟨z, d, fun i => .of_polytope (p i) (r i)⟩ (fun i => mem_ample (p i) (r i)) l

theorem HasToricErrorBoundCost.sign [Module ℝ E] (powers : HasPowers Y) (steady : IsSteady Y) (p : IsPolytope H) (m : x ∈ ample H ^ (k + 1)) :
    HasToricErrorBoundCost Y H c (of H * x) → -(cost (k + 1) * (k + 1)) * c ^ 2 ≤ (-1) ^ (k + 1) * Y.num (x ^ 2)
  | ⟨_, _, _, _, _, f, b, e⟩ => (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (by positivity) b 2) (neg_nonpos.2 (by unfold cost; positivity))).trans
    (sign_free powers steady p m (fun j => ⟨(f j).1.1, (f j).1.2⟩) (fun j i => ⟨(f j).1.3 i, (f j).2 i⟩) e)

variable [Module ℚ E] {q : ℚ}

theorem isPolytope_rest {L} (h : IsPolytope H) (pos : 0 < q) (r : IsPolytope (K - L)) : IsPolytope (H + (q : ℝ) • K - (q : ℝ) • L) := by
  simpa only [smul_sub, add_sub] using h.add (r.ratCast_smul pos.le)

theorem HasToricErrorBoundCost.scaled (h : IsPolytope H) (pos : 0 < q) (z : 0 ≤ D) (d : Dominates K D) (p : ∀ i, IsPolytope (L i)) (r : ∀ i, IsPolytope (K - L i))
    (l : price Y (H + (q : ℝ) • K) D L ≤ c) : HasToricErrorBoundCost Y (H + (q : ℝ) • K) (√c * (√(q ^ (k + 2)) / q ^ (k + 2))) (of D * ∏ i, of (L i)) := by
  have o : (0 : ℝ) < q := mod_cast pos
  have e : of ((q : ℝ) • D) * ∏ i, of ((q : ℝ) • L i) = (q : ℝ) ^ (k + 2) • (of D * ∏ i, of (L i)) := by
    simp only [Chow.of_ratCast_smul d.toric, Chow.of_ratCast_smul (p _).toric, prod_smul, prod_const, card_fin, smul_mul_smul, ← pow_succ']
  have := (HasToricErrorBoundCost.of_polytopes (Y := Y) (c := q ^ (k + 2) * c) (smul_nonneg o.le z) (add_comm H _ ▸ (d.smul pos.le).add_right h) (fun i => (p i).ratCast_smul pos.le)
    (fun i => isPolytope_rest h pos (r i)) (by rw [price, e, smul_mul_assoc, map_smul]; exact mul_le_mul_of_nonneg_left l (by positivity))).smul (q ^ (k + 2))⁻¹
  rw [e, inv_smul_smul₀ (by positivity), abs_of_pos (by positivity), Real.sqrt_mul (by positivity)] at this
  exact this.mono (le_of_eq (by ring))

end

namespace HasLimitToricErrorBound
variable {H : ℕ → Val E → ℝ} {x y : ℕ → Chow E}

theorem of_tendsto {f : ℕ → ℝ} (t : Tendsto f (hyperfilter ℕ) (𝓝 c)) (h : ∀ᶠ n in hyperfilter ℕ, HasToricErrorBoundCost Y (H n) (f n) (y n)) : HasLimitToricErrorBound Y H c y :=
  fun _ e => (h.and (t.eventually_le_const (lt_add_of_pos_right c e))).mono fun _ h => h.1.mono h.2

theorem zero : HasLimitToricErrorBound Y H 0 0 := of_tendsto tendsto_const_nhds (.of_forall fun _ => .zero)

theorem add (a : HasLimitToricErrorBound Y H c x) (b : HasLimitToricErrorBound Y H c' y) : HasLimitToricErrorBound Y H (c + c') (x + y) :=
  fun _ e => ((a _ (half_pos e)).and (b _ (half_pos e))).mono fun _ h => (h.1.add h.2).mono (by linarith)

theorem smul (h : HasLimitToricErrorBound Y H c y) (a : ℝ) : HasLimitToricErrorBound Y H (|a| * c) (a • y) :=
  fun _ e => let ⟨_, d, l⟩ := exists_pos_mul_lt e |a|; (h _ d).mono fun _ h => (h.smul a).mono (by linarith)

theorem sum (s : Finset ι) {c : ι → ℝ} {y : ι → ℕ → Chow E} (h : ∀ i, HasLimitToricErrorBound Y H (c i) (y i)) : HasLimitToricErrorBound Y H (∑ i ∈ s, c i) (∑ i ∈ s, y i) := by
  induction s using cons_induction with
  | empty => exact zero
  | cons i s _ ih => simpa only [sum_cons] using (h i).add ih

theorem sign [Module ℝ E] (powers : HasPowers Y) (steady : IsSteady Y) (p : ∀ n, IsPolytope (H n)) (m : ∀ n, x n ∈ ample (H n) ^ (k + 1))
    (h : HasLimitToricErrorBound Y H c fun n => of (H n) * x n) {s} (t : Tendsto (fun n => Y.num (x n ^ 2)) (hyperfilter ℕ) (𝓝 s)) :
    -(cost (k + 1) * (k + 1)) * c ^ 2 ≤ (-1) ^ (k + 1) * s :=
  have cont : Continuous fun ε => -(cost (k + 1) * (k + 1)) * (c + ε) ^ 2 := by fun_prop
  le_of_tendsto (x := 𝓝[>] 0) ((cont.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds) <| eventually_nhdsWithin_of_forall fun ε e =>
    ge_of_tendsto (t.const_mul _) ((h ε e).mono fun n => HasToricErrorBoundCost.sign powers steady (p n) (m n))

end HasLimitToricErrorBound
end GaussianTensorProducts.Sign
