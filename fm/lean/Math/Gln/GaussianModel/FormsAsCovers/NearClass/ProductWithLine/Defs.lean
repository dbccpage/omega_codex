import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration
import Gln.GaussianModel.AllRanks.Variety.Product

noncomputable section

namespace FormsAsCovers.Tests.Tower
open Grand Grand.Variety GaussianFoundations.Laurent Filter Topology
variable {K P P' : Type} [OpField K] {d d' : ℕ}

structure Hom (T : Tower K d P) (T' : Tower K d' P') (π : P' → P) where
  f (n : ℕ) : T.E n →+ T'.E n
  map (n : ℕ) : (T.X n).Hom (T'.X n).toPads (f n)
  excess {n : ℕ} (v : (T.X n).F) {Λ : ℝ} : 0 < Λ → excess K Λ {v} ∅ ≤ excess K Λ {(map n).hom v} ∅
  near {D : P → ℝ} {Q : T.Deg} : T.Near D Q → T'.Near (D ∘ π) fun n G => Q n (G.comp (f n))
  narrow : ∃ (h : ℕ → P → ℝ) (N : ℕ → T.Deg), Antitone N ∧ (∀ j, T.Near (h j) (N j) ∧ 0 ≤ N j ∧ 0 < T.vol (h j)) ∧
    ∀ D Q, T'.Near D Q → Tendsto (fun j => T'.vol (h j ∘ π + D)) atTop (𝓝 (T'.vol D))

variable {T : Tower K d P} {T' : Tower K d' P'} {π : P' → P} (h : T.Hom T' π)

def Hom.ring : T.Ring →+* T'.Ring := RingHom.pi fun n => (UltraPower.map late (h.map n).hom).toRingHom.comp (Pi.evalRingHom _ n)

include h in
theorem Hom.convex {D} : D ∈ T.space.Convex → D ∘ π ∈ T'.space.Convex := fun ⟨_, q⟩ => ⟨_, h.near q⟩

end FormsAsCovers.Tests.Tower

namespace FormsAsCovers.Near.Line
open Grand Grand.Variety Grand.Limit GaussianFoundations.Laurent FormsAsCovers.Graph Tests Filter Topology
open Toric (lin)
variable {K E P : Type} [OpField K] [AddCommGroup E] {d : ℕ}

def pairVal (G : Val E) (υ : ℝ) : Val (E × ℚ) := .mk' (fun φ => G φ.1 + φ.2 * υ) fun _ _ => by simp; ring

def up (D : Val E → ℝ) (G : Val (E × ℚ)) : ℝ := D (G.comp (.inl E ℚ))

def band (a b : ℚ) : Val (E × ℚ) → ℝ := lin (0, a) ⊔ lin (0, b)

structure Cylinder [Module ℚ E] (X : Variety K E d) where
  Y : Variety K (E × ℚ) (d + 1)
  map : X.Hom Y.toPads (.inl E ℚ)
  excess {V : Set X.F} {Λ : ℝ} : V.Finite → 0 < Λ → excess K Λ V ∅ ≤ excess K Λ (map.hom '' V) ∅
  vol {D : Val E → ℝ} {a b : ℚ} : IsPolytope D → a ≤ b → Y.vol (up D + band a b) = (b - a) * X.vol D

def pt (x : P × ℝ) : ℝ := max x.2 0

inductive Gen [Divisors P] : (P × ℝ → ℝ) → Prop
  | old {u : P → ℝ} : IsConvex u → Gen (u ∘ Prod.fst)
  | unit (c : ℝ) : Gen (c • Prod.snd)
  | add {u v : P × ℝ → ℝ} : Gen u → Gen v → Gen (u + v)
  | smul {u : P × ℝ → ℝ} {c : ℝ} : 0 ≤ c → Gen u → Gen (c • u)
  | sup {u v : P × ℝ → ℝ} : Gen u → Gen v → Gen (u ⊔ v)
  | limit {u : P × ℝ → ℝ} (v : ℝ → P × ℝ → ℝ) : (∀ ε > 0, Gen (v ε)) → (∀ ε > 0, ∀ x, |u x - v ε x| ≤ ε * (majorant x.1 + |x.2|)) → Gen u

theorem Gen.exists_le [Divisors P] {u : P × ℝ → ℝ} (h : Gen u) : ∃ M, ∀ x, |u x| ≤ M * (majorant x.1 + |x.2|) := by
  have pos (x : P × ℝ) := And.intro (majorant_pos x.1) (abs_nonneg x.2)
  induction h with
  | old h => exact (Divisors.exists_le h).elim fun M l => ⟨|M|, fun x => (l x.1).trans (by have := pos x; gcongr; exacts [this.1.le, le_abs_self _, by simp])⟩
  | unit c => exact ⟨|c|, fun x => (abs_mul c x.2).trans_le (by gcongr; simp [(pos x).1.le])⟩
  | add _ _ a b => exact a.elim fun M a => b.elim fun N b => ⟨M + N, fun x => (abs_add_le ..).trans (by linarith [a x, b x])⟩
  | @smul _ c _ _ a => exact a.elim fun M a => ⟨|c| * M, fun x => (abs_mul c _).trans_le (by grw [a x, mul_assoc])⟩
  | sup _ _ a b => exact a.elim fun M a => b.elim fun N b => ⟨M + N, fun x => by
      rw [add_mul]; exact abs_max_le_max_abs_abs.trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (add_le_add (a x) (b x)))⟩
  | @limit u v _ l a => exact (a 1 one_pos).elim fun M a => ⟨M + 1, fun x => by linarith [a x, l 1 one_pos x, abs_sub_abs_le_abs_sub (u x) (v 1 x)]⟩

instance divisors [Divisors P] : Divisors (P × ℝ) where
  majorant x := majorant x.1 + |x.2|
  units := (units P).map (LinearMap.funLeft ℝ ℝ Prod.fst) ⊔ ℝ ∙ (Prod.snd : P × ℝ → ℝ)
  cone := {u | Gen u}
  nonempty := have := Divisors.nonempty P; inferInstance
  majorant_pos x := add_pos_of_pos_of_nonneg (majorant_pos _) (abs_nonneg _)
  majorant_mem := show Gen _ by convert (Gen.old (P := P) Divisors.majorant_mem).add ((Gen.unit 1).sup (.unit (-1))) using 1; ext; simp [abs_eq_max_neg]
  unit_mem m := by
    obtain ⟨_, ⟨u, i, rfl⟩, _, k, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 k
    exact Gen.add (.old (.of_unit i)) (.unit c)
  exists_le := Gen.exists_le
  add_mem := Gen.add
  smul_mem := Gen.smul
  sup_mem := Gen.sup
  limit_mem h := by choose! v a b using h; exact Gen.limit v a b

variable [Meets d P]

abbrev val (S : Stage K P) (x : P × ℝ) : Val (S.E × ℚ) := pairVal (S.val x.1) x.2

structure Tends (S : ℕ → Stage K P) (D : P × ℝ → ℝ) (Q : ∀ n, Val ((S n).E × ℚ) → ℝ) : Prop where
  polytope (n) : IsPolytope (Q n)
  lim : ∀ ε > (0 : ℝ), ∀ᶠ n in late, ∀ x, |Q n (val (S n) x) - D x| ≤ ε * (weak x.1 + |x.2|)

end FormsAsCovers.Near.Line
