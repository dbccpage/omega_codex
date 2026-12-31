import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph Filter

variable {P β : Type} {d m : ℕ}

@[ext] structure Twin (b : P → β) where
  at' : Fin 2 → P
  same : b (at' 0) = b (at' 1)

namespace Twin
variable {b : P → β} {u : P → ℝ}

def π (i : Fin 2) (x : Twin b) : P := x.at' i

theorem base (x : Twin b) (i j) : b (π i x) = b (π j x) := by fin_cases i <;> fin_cases j <;> simp [π, x.same]

def diag (b : P → β) (p : P) : Twin b := ⟨fun _ => p, rfl⟩

@[simp] theorem π_diag (i p) : π i (diag b p) = p := rfl

variable [Meets d P]

def val (x : Twin b) : Val (Fin 2 → units P) := .mk' (fun φ => ∑ i, (φ i).1 (π i x)) fun _ _ => Finset.sum_add_distrib

def weak (x : Twin b) : ℝ := ∑ i, Graph.weak (π i x)

theorem le_weak (i) (x : Twin b) : Graph.weak (π i x) ≤ x.weak := Finset.single_le_sum (f := fun i => Graph.weak (π i x)) (fun _ _ => (weak_pos _).le) (by simp)

theorem exists_polytope (c : IsConvex u) (i) {ε : ℝ} (p : 0 < ε) : ∃ Δ, IsPolytope Δ ∧ ∀ x : Twin b, |u (π i x) - Δ x.val| ≤ ε * Graph.weak (π i x) := by
  obtain ⟨K, ⟨s, ne, m, e⟩, l⟩ := Meets.dense c ε p
  refine ⟨fun G => s.attach.sup' ne.attach fun v => G (Pi.single i ⟨v, m v v.2⟩), .fun_finsetSup' _ fun _ _ => by fun_prop, fun x => ?_⟩
  convert l (π i x) using 3
  have (v : units P) : x.val (Pi.single i v) = v.1 (π i x) := by fin_cases i <;> simp [val]
  exact eq_of_forall_ge_iff (by simp [e, this])

instance instNonempty : Nonempty (Twin b) := (Divisors.nonempty P).map (diag b)

variable (b) in
abbrev largest : Divisors (Twin b) := Measure.divisors (val := val) (h := fun x => ∑ i, majorant (π i x)) (w := weak)
  (fun _ => Finset.sum_pos (fun _ _ => majorant_pos _) (by simp)) (fun _ => Finset.sum_le_sum fun _ _ => Graph.le_weak _) (by simp [val, mul_add])
  (fun ε p => by
    choose Δ q l using fun i => exists_polytope (b := b) Divisors.majorant_mem i p
    refine ⟨_, (q 0).add (q 1), fun x => ?_⟩
    simp only [weak, Fin.sum_univ_two, mul_add]
    exact (dist_add_add_le (majorant (π 0 x)) ..).trans (add_le_add (l 0 x) (l 1 x)))
  fun φ => by
    choose M l using fun i => Divisors.exists_le (Divisors.unit_mem (φ i).2)
    obtain ⟨C, k⟩ := Finite.exists_le M
    refine ⟨C, fun x => (Finset.abs_sum_le_sum_abs (fun i => (φ i).1 (π i x)) .univ).trans ?_⟩
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (l i _).trans (mul_le_mul_of_nonneg_right (k i) (majorant_pos _).le)

inductive Cone : (Twin b → ℝ) → Prop
  | pull {u : P → ℝ} (i : Fin 2) : IsConvex u → Cone (u ∘ π i)
  | add {u v : Twin b → ℝ} : Cone u → Cone v → Cone (u + v)
  | smul {u : Twin b → ℝ} {c : ℝ} : 0 ≤ c → Cone u → Cone (c • u)
  | sup {u v : Twin b → ℝ} : Cone u → Cone v → Cone (u ⊔ v)
  | limit {u : Twin b → ℝ} (v : ∀ ε > (0 : ℝ), Twin b → ℝ) : (∀ ε p, Cone (v ε p)) → (∀ ε p x, |u x - v ε p x| ≤ ε * ∑ i, majorant (π i x)) → Cone u

theorem Cone.mem {w : Twin b → ℝ} (h : Cone w) : @IsConvex _ (largest b) w := by
  let _ := largest b
  induction h with
  | add _ _ a b => exact a.add b
  | smul z _ a => exact Divisors.smul_mem z a
  | sup _ _ a b => exact Divisors.sup_mem a b
  | limit v _ l a => exact Divisors.limit_mem fun ε p => ⟨_, a ε p, l ε p⟩
  | pull i c =>
    obtain ⟨M, z, l⟩ := c.isDivisor.exists_le
    refine ⟨fun ε p => (exists_polytope (b := b) c i p).imp fun _ h => ⟨h.1, fun x => (h.2 x).trans (by gcongr; exact le_weak ..)⟩, M, fun x => (l _).trans ?_⟩
    gcongr; exact Finset.single_le_sum (f := fun i => majorant (π i x)) (fun _ _ => (majorant_pos _).le) (by simp)

instance : Divisors (Twin b) := { largest b with
  cone := {u | Cone u}
  majorant_mem := Set.mem_of_eq_of_mem (funext fun x => Fin.sum_univ_two fun i => majorant (π i x)) (Cone.add (.pull 0 Divisors.majorant_mem) (.pull 1 Divisors.majorant_mem))
  unit_mem := fun ⟨φ, e⟩ => Set.mem_of_eq_of_mem (e.symm.trans (funext fun x => Fin.sum_univ_two fun i => (φ i).1 (π i x)))
    (Cone.add (.pull 0 (.of_unit (φ 0).2)) (.pull 1 (.of_unit (φ 1).2)))
  exists_le h := (Cone.mem h).2
  add_mem := Cone.add
  smul_mem := Cone.smul
  sup_mem := Cone.sup
  limit_mem h := by choose v c l using h; exact Cone.limit v c l }

theorem majorant_eq (x : Twin b) : majorant x = majorant (π 0 x) + majorant (π 1 x) := Fin.sum_univ_two fun i => majorant (π i x)

theorem mem_units {w : Twin b → ℝ} : w ∈ units (Twin b) ↔ ∃ u ∈ units P, ∃ v ∈ units P, u ∘ π 0 + v ∘ π 1 = w :=
  ⟨fun ⟨φ, e⟩ => ⟨_, (φ 0).2, _, (φ 1).2, .trans (funext fun x => (Fin.sum_univ_two fun i => (φ i).1 (π i x)).symm) e⟩,
    fun ⟨u, a, v, c, e⟩ => ⟨![⟨u, a⟩, ⟨v, c⟩], .trans (funext fun x => by simp [val]) e⟩⟩

theorem unit (h : u ∈ units P) (i) : u ∘ π i ∈ units (Twin b) := mem_units.2 <| by
  fin_cases i; exacts [⟨u, h, 0, zero_mem _, by simp⟩, ⟨0, zero_mem _, u, h, by simp⟩]

theorem convex (c : IsConvex u) (i) : IsConvex (u ∘ π (b := b) i) := Cone.pull i c

theorem divisor : IsDivisor u → ∀ i, IsDivisor (u ∘ π (b := b) i) | ⟨H, c, e⟩, i => ⟨H ∘ π i, convex c i, convex e i⟩

end Twin

structure Closure (T : Type) [Divisors T] (d : ℕ) where
  Q : Type
  [meets : Meets d Q]
  ext : (T → ℝ) →ₗ[ℝ] Q → ℝ
  convex {u} : IsConvex u → IsConvex (ext u)
  unit {u} : u ∈ units T → ext u ∈ units Q
  sup {u v} : IsDivisor u → IsDivisor v → ext (u ⊔ v) = ext u ⊔ ext v

attribute [instance] Closure.meets

namespace Closure
variable {T : Type} [Divisors T] (C : Closure T d) {u v : T → ℝ}

def cl : (T → ℝ) →ₗ[ℝ] Graph.Cycle C.Q := Graph.cl ∘ₗ C.ext

theorem divisor : IsDivisor u → IsDivisor (C.ext u)
  | ⟨H, a, b⟩ => ⟨C.ext H, (C.convex a).congr (congrFun (map_add C.ext H u)), (C.convex b).congr (congrFun (map_sub C.ext H u))⟩

theorem mono (a : IsDivisor u) (b : IsDivisor v) (l : u ≤ v) : C.ext u ≤ C.ext v := by rw [← sup_eq_right, ← C.sup a b, sup_of_le_right l]

theorem nonneg (a : IsDivisor u) (l : 0 ≤ u) : 0 ≤ C.ext u := map_zero C.ext ▸ C.mono .zero a l

theorem inf (a : IsDivisor u) (b : IsDivisor v) : C.ext (u ⊓ v) = C.ext u ⊓ C.ext v :=
  add_right_cancel (b := C.ext (u ⊔ v)) (by rw [← map_add, inf_add_sup, C.sup a b, inf_add_sup, map_add])

theorem cl_unit (h : u ∈ units T) : C.cl u = 0 := Graph.cl_unit (C.unit h)

theorem exists_pos {ι : Type*} [Finite ι] {u : ι → T → ℝ} (a : ∀ i, IsDivisor (u i)) {q} (h : ∀ i, 0 < C.ext (u i) q) : ∃ x, ∀ i, 0 < u i x := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨(Divisors.nonempty T).some, isEmptyElim⟩
  have := Fintype.ofFinite ι
  obtain ⟨b, p⟩ := Finset.inf'_induction Finset.univ_nonempty u (p := fun v => IsDivisor v ∧ 0 < C.ext v q)
    (fun _ a _ b => ⟨a.1.min b.1, C.inf a.1 b.1 ▸ lt_min a.2 b.2⟩) fun i _ => ⟨a i, h i⟩
  contrapose! p
  simpa using C.mono (v := 0) b .zero (fun x => by simpa using p x) q

theorem apart {k : ℕ} {u : Fin k → T → ℝ} (a : ∀ i, IsDivisor (u i)) (p : ∀ i, 0 ≤ u i) (h : ∀ x, ∃ i, u i x = 0) : ∏ i, C.cl (u i) = 0 :=
  Meets.apart (fun i => C.divisor (a i)) (fun i => C.nonneg (a i) (p i)) fun q => by
    by_contra! n
    obtain ⟨x, l⟩ := C.exists_pos a fun i => (C.nonneg (a i) (p i) q).lt_of_ne' (n i)
    exact (h x).elim fun i => (l i).ne'

end Closure

open Twin (π)

structure Square [Meets d P] (b : P → β) (m : ℕ) extends Closure (Twin b) (d + m) where
  dim : d = m + 1
  le_weak : ∃ c, ∀ {u ε}, IsDivisor u → 0 ≤ ε → (∀ x, u x ≤ ε * x.weak) → ∀ q, ext u q ≤ ε * c * majorant q
  projection (i) {T : Fin m → Twin b → ℝ} : (∀ j, IsDivisor (T j)) → ∃ c, ∀ u : Fin (d + 1) → P → ℝ, (∀ j, IsDivisor (u j)) →
    deg ((∏ j, toClosure.cl (u j ∘ π i)) * ∏ j, toClosure.cl (T j)) = c * deg (∏ j, cl (u j))
  fibre : (Fin m → P → ℝ) → ℝ
  product {i k} {u : Fin (d + 1) → P → ℝ} {v} : i ≠ k → (∀ j, IsDivisor (u j)) → (∀ j, IsDivisor (v j)) →
    deg ((∏ j, toClosure.cl (u j ∘ π i)) * ∏ j, toClosure.cl (v j ∘ π k)) = fibre v * deg (∏ j, cl (u j))
  fibre_pos : ∃ H, Graph.IsPoly H ∧ 0 < fibre fun _ => H

namespace Square
variable [Meets d P] {b : P → β} (S : Square b m)

def Independent (U : Set (P → ℝ)) : Prop := ∀ ⦃e z H : P → ℝ⦄, IsDivisor e → 0 ≤ e → (∀ p, (∀ u ∈ U, u p = 0) → e p = 0) → z ∈ U → IsConvex H →
  0 < deg (cl e * cl (z ⊔ 0) * cl H ^ m) → ∃ K, Graph.IsPoly K ∧ 0 < deg (S.cl (e ∘ π 0 ⊓ e ∘ π 1) * S.cl (z ∘ π 0 ⊔ 0) * S.cl (K ∘ π 0) ^ m * S.cl (K ∘ π 1) ^ m)

structure Over (X : Model P (d + 1)) where
  model : Model (Twin b) (d + m + 1)
  weak : model.weak = Twin.weak
  vol (u) : model.vol u = Tests.volume (S.ext u)
  hom (i) : X.Hom model (· ∘ π i)

end Square
end FormsAsCovers.Summit
