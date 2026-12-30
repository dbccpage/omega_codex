import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.Defs
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeightCount.PowerSums
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Filter Topology
open scoped ComplexConjugate Classical

namespace FontaineMazurTheory.Local.Parameters.Count

variable {Ω : Type} [Field Ω] [CharZero Ω] {𝔔 : ∀ p, PrimeAbove Ω p} {p : Nat.Primes} {P : Parameter 𝔔} {j n : ℕ}
  {φ : (𝔔 p).group} {θ : ℝ} {z β : ℂ} {E E' : Multiset ℂ}

theorem eigenvalues_unique {t t' : ℕ → (𝔔 p).group → ℂ} (h : HasEigenvalues t n j φ E) (k : HasEigenvalues t' n j φ E')
    (eq : ∀ m > 0, t (j * m) (φ ^ m) = t' (j * m) (φ ^ m)) : E = E' := Character.Linear.eq_of_powerSums fun m => by
  rcases m.eq_zero_or_pos with rfl | pos
  · simp [h.1, k.1]
  · rw [← h.2 m pos, ← k.2 m pos, eq m pos]

variable (P p) in
theorem isWeilFunction : IsWeilFunction (P.trace p) where
  smooth := ((P.finite p).finite_toSet.eventually_all.2 fun a _ => a.smooth).mono fun ι e _ j φ _ _ =>
    congrArg Multiset.sum <| Multiset.map_congr rfl fun a m => by simp only [Block.traceOn, map_mul, e a m, mul_one]
  comm _ _ _ := congrArg Multiset.sum <| Multiset.map_congr rfl fun a _ => by
    simp only [Block.traceOn, map_mul]; rw [Matrix.trace_mul_comm]

variable (P j φ) in
def lines (S : ℕ → Multiset ℕ) : Multiset ℂ :=
  (P.finite p).bind fun a => (a.rep φ).charpoly.roots.bind fun z => (S (a.power + 1)).map fun m => z * a.scale m ^ j

theorem powers_lines (S : ℕ → Multiset ℕ) (n : ℕ) : powers (lines P j φ S) n =
    ((P.finite p).map fun a => (a.rep (φ ^ n)).trace * ((S (a.power + 1)).map (a.scale · ^ (j * n))).sum).sum := by
  simp only [powers, lines, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow, pow_mul, map_pow,
    Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, Character.Linear.trace_pow]

theorem card_charpoly_roots (a : Block (𝔔 p)) : (a.rep φ).charpoly.roots.card = Fintype.card a.ι := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]

theorem hasEigenvalues (h : P.IsBounded θ) (j) (φ : (𝔔 p).group) : HasEigenvalues (P.trace p) P.rank j φ (lines P j φ .range) where
  card_eq := by simp [← h.rank_eq p, lines, Block.rank, card_charpoly_roots, -Multiset.range_succ]
  pow_eq m _ := Eq.trans (by simp only [Parameter.trace, Block.traceOn, min_self]; rfl) (powers_lines _ m).symm

theorem scale_eq (a : Block (𝔔 p)) (m : ℕ) : a.scale m = Complex.exp (Real.log (p : ℕ) * (m - a.power / 2 - a.shift)) := by
  rw [Block.scale, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 p.2.ne_zero), Complex.natCast_log]

theorem norm_scale (a : Block (𝔔 p)) (m : ℕ) : ‖a.scale m‖ = ((p : ℕ) : ℝ) ^ (m - a.power / 2 - a.shift.re) := by
  rw [Block.scale, Complex.norm_natCast_cpow_of_pos p.2.pos]; simp

theorem scale_add (a : Block (𝔔 p)) (k m : ℕ) : a.scale (k + m) = ((p : ℕ) : ℂ) ^ k * a.scale m := by
  rw [Block.scale, Block.scale, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 p.2.ne_zero)]
  congr 1; push_cast; ring

variable [IsGalois ℚ Ω]

theorem norm_root (a : Block (𝔔 p)) (m : z ∈ (a.rep φ).charpoly.roots) : ‖z‖ = 1 := by
  have := a.rep.ker.quotient_finite_of_isOpen (a.rep.ker.isOpen_of_mem_nhds a.smooth)
  have mem := spectrum.pow_mem_pow _ a.rep.ker.index (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))
  rw [← map_pow, show a.rep _ = 1 from a.rep.ker.pow_index_mem φ, spectrum.one_eq] at mem
  exact Complex.norm_eq_one_of_pow_eq_one mem Subgroup.index_ne_zero_of_finite

theorem flip_lines (h : P.IsBounded θ) (j) (φ : (𝔔 p).group) : (lines P j φ .range).map flip = lines P j φ .range := by
  conv_rhs => rw [lines, ← h.mirror p, Multiset.bind_map]
  simp only [lines, Multiset.map_bind, Multiset.map_map]
  refine Multiset.bind_congr fun a _ => Multiset.bind_congr fun z hz => ?_
  have mem {m} : m ∈ Multiset.range (a.power + 1) ↔ m ≤ a.power := Multiset.mem_range.trans Nat.lt_succ_iff
  refine Multiset.map_eq_map_of_bij_of_nodup _ _ (Multiset.nodup_range _) (Multiset.nodup_range (a.power + 1)) (fun m _ => a.power - m)
    (fun _ _ => mem.2 (Nat.sub_le ..)) (fun _ h _ k => (tsub_right_inj (mem.1 h) (mem.1 k)).1)
    (fun m hm => ⟨a.power - m, mem.2 (Nat.sub_le ..), Nat.sub_sub_self (mem.1 hm)⟩) fun m hm => ?_
  have : flip (a.scale m) = a.mirror.scale (a.power - m) := by
    rw [scale_eq, scale_eq, flip, ← Complex.exp_conj, ← Complex.exp_neg, Nat.cast_sub (mem.1 hm), map_mul, Complex.conj_ofReal]
    congr 1; simp [Block.mirror, map_ofNat]; ring
  rw [Function.comp_apply, flip_mul, flip_unit (norm_root a hz), ← this]; simp [flip]

theorem re_shift_eq_zero (h : P.IsBounded (1 / 2)) (int : ∀ β ∈ lines P 1 φ .range, ∃ k : ℤ, ‖β‖ = (√(p : ℕ) ^ 1) ^ k) {a}
    (mem : a ∈ P.finite p) : a.shift.re = 0 := by
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (Fintype.card_pos.trans_eq (card_charpoly_roots (φ := φ) a).symm)
  obtain ⟨k, e⟩ := int _ (Multiset.mem_bind.2 ⟨a, mem, Multiset.mem_bind.2 ⟨z, hz,
    Multiset.mem_map_of_mem _ (Multiset.mem_range.2 a.power.succ_pos)⟩⟩)
  have one : (1 : ℝ) < (p : ℕ) := mod_cast p.2.one_lt
  rw [pow_one, pow_one, norm_mul, norm_root a hz, one_mul, norm_scale, Real.sqrt_eq_rpow, ← Real.rpow_mul_intCast (Nat.cast_nonneg _),
    Real.rpow_right_inj (one_pos.trans one) one.ne', Nat.cast_zero] at e
  obtain ⟨l, r⟩ := abs_lt.1 (h.shift p a mem)
  have : k + a.power = 0 := Int.abs_lt_one_iff.1 (by rw [abs_lt]; rify; constructor <;> linarith)
  rify at this; linarith

theorem traceOn_eq (tempered : ∀ a ∈ P.finite p, a.shift.re = 0) (pos : 0 < j) (k : ℕ) :
    P.traceOn p k j φ = (lines P j φ .range - (lines P j φ .range).map (((p : ℕ) : ℂ) ^ (j * k) * ·)).sum := by
  let low d := Multiset.range (min k d)
  let high d := (low d).map (max k d + ·)
  have add S S' : lines P j φ S + lines P j φ S' = lines P j φ fun d => S d + S' d := by simp [lines]
  have shift : (lines P j φ .range).map (((p : ℕ) : ℂ) ^ (j * k) * ·) = lines P j φ fun d => (Multiset.range d).map (k + ·) := by
    simp only [lines, Multiset.map_bind, Multiset.map_map, Function.comp_def, scale_add, mul_pow, pow_mul', mul_left_comm]
  have sum : lines P j φ .range + lines P j φ high = lines P j φ low + lines P j φ fun d => (Multiset.range d).map (k + ·) := by
    rw [add, add]
    refine congrArg _ (funext fun d => ?_)
    rcases le_total k d with h | h
    · simp only [high, low, min_eq_left h, max_eq_right h, ← Multiset.range_add, add_comm d k]
    · simp only [high, low, min_eq_right h, max_eq_left h]
  have size {S β} (m : β ∈ lines P j φ S) : ∃ d : ℕ, ∃ m ∈ S (d + 1), ‖β‖ = (((p : ℕ) : ℝ) ^ ((m : ℕ) - d / 2 : ℝ)) ^ j := by
    simp only [lines, Multiset.mem_bind, Multiset.mem_map] at m
    obtain ⟨a, ha, z, hz, m, hm, rfl⟩ := m
    exact ⟨_, m, hm, by simp [norm_root a hz, norm_scale, tempered a ha]⟩
  have apart β : (lines P j φ low).count β = 0 ∨ (lines P j φ high).count β = 0 := by
    simp only [Multiset.count_eq_zero, ← not_and_or]
    rintro ⟨a, b⟩
    obtain ⟨d, m, hm, e⟩ := size a
    obtain ⟨d', m', hm', e'⟩ := size b
    have one : (1 : ℝ) < (p : ℕ) := mod_cast p.2.one_lt
    rw [e, pow_left_inj₀ (by positivity) (by positivity) pos.ne', Real.rpow_right_inj (one_pos.trans one) one.ne'] at e'
    have : 2 * m + d' = 2 * m' + d := by rify; linarith
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hm'
    have := Multiset.mem_range.1 hm
    omega
  have eq : lines P j φ .range - (lines P j φ .range).map (((p : ℕ) : ℂ) ^ (j * k) * ·) = lines P j φ low := by
    ext β
    have := congrArg (Multiset.count β) sum
    rw [Multiset.count_add, Multiset.count_add] at this
    rw [shift, Multiset.count_sub]
    have := apart β
    omega
  have := powers_lines (P := P) (j := j) (φ := φ) low 1
  simp only [powers, pow_one, mul_one, Multiset.map_id'] at this
  rw [eq, this]; rfl

end FontaineMazurTheory.Local.Parameters.Count
