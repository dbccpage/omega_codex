import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Finset
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d n ρ : ℕ} {X : Summit.Model P d} (Y : X.Over) {φ ψ : X.E n} {R U V : P → ℝ} {G : AddSubgroup Y.Ring}

abbrev scalar (φ : X.E n) : Y.Ring := fixed Y ((X.chart n).x φ)

theorem scalar_zero : scalar Y (0 : X.E n) = 1 := by ext; simp [scalar, fixed]

theorem scalar_add : scalar Y (φ + ψ) = scalar Y φ * scalar Y ψ := by ext; simp [scalar, fixed, AddChar.map_add_eq_mul]

theorem scalar_nsmul (l : ℕ) : scalar Y (l • φ) = scalar Y φ ^ l := by ext; simp [scalar, fixed, AddChar.map_nsmul_eq_pow]

theorem commute_scalar (φ : X.E n) (s) : Commute (scalar Y φ) s := funext fun i => (Y.variety n).commute_unit φ (s i)

theorem isUnit_scalar (φ : X.E n) : IsUnit (scalar Y φ) := ⟨⟨_, scalar Y (-φ), by simp [← scalar_add, scalar_zero], by simp [← scalar_add, scalar_zero]⟩, rfl⟩

theorem scalar_mem (l : ∀ p, X.val n p φ ≤ U p) : scalar Y φ ∈ Y.all.sec U := Y.sec_le l <|
  Model.Over.mem_of_chart (Q := (· φ)) ⟨{φ}, singleton_nonempty φ, rfl⟩ ((Y.variety n).unit_mem fun _ => le_rfl)

variable {Y}

theorem sec_sup_le (r : IsConvex R) (u : IsConvex U) (v : IsConvex V) (j : ℕ) (a : Y.all.sec (R + (d + j) • (U ⊔ V) + U) ≤ G)
    (b : Y.all.sec (R + d • (U ⊔ V) + (j + 1) • V) ≤ G) : Y.all.sec (R + (d + j + 1) • (U ⊔ V)) ≤ G := by
  have two {R} (r : IsConvex R) : Y.all.sec (R + (d + 1) • (U ⊔ V)) ≤ Y.all.sec (R + d • (U ⊔ V) + U) ⊔ Y.all.sec (R + d • (U ⊔ V) + V) := fun s m => by
    obtain ⟨R, c, rfl⟩ : ∃ S, IsConvex S ∧ (d + 1) • S = R := ⟨(d + 1 : ℝ)⁻¹ • R, Divisors.smul_mem (by positivity) r, by match_scalars; field_simp⟩
    obtain ⟨a, p, b, q, _, -, e⟩ := Y.all.skoda (s := s) (Divisors.add_mem c u) (Divisors.add_mem c v) (by rwa [← add_sup, smul_add])
    rw [← add_sup] at p q
    exact AddSubgroup.mem_sup.2 ⟨a, Y.sec_le (le_of_eq (by module)) p, b, Y.sec_le (le_of_eq (by module)) q, by simpa [show Y.all.X = 0 from rfl] using e⟩
  induction j generalizing R with
  | zero => exact (two r).trans (sup_le a (by simpa using b))
  | succ j ih =>
    refine (Y.sec_le (le_of_eq (by module))).trans ((two ((convex P).Convex.add_mem r (nsmul_mem (Divisors.sup_mem u v) (j + 1)))).trans
      (sup_le ((Y.sec_le (le_of_eq (by module))).trans a) ((Y.sec_le (le_of_eq (by module))).trans
        (ih (Divisors.add_mem r v) ((Y.sec_le fun p => ?_).trans a) ((Y.sec_le (le_of_eq (by module))).trans b)))))
    simp; linarith [le_max_right (U p) (V p)]

theorem isConvex_sup (ψ : ι → X.E n) {s : Finset ι} (h : s.Nonempty) : IsConvex (s.sup' h fun i => (X.val n · (ψ i))) :=
  sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun _ _ => Divisors.unit_mem (X.unit ..)

theorem sec_succ_le (ψ : ι → X.E n) {s : Finset ι} (h : s.Nonempty) (r : IsConvex R) : letI Q := s.sup' h fun i => (X.val n · (ψ i))
    (∀ i ∈ s, Y.all.sec (R + (#s * d) • Q + (X.val n · (ψ i))) ≤ G) → Y.all.sec (R + (#s * d + 1) • Q) ≤ G := by
  induction h using Nonempty.cons_induction generalizing R with
  | singleton a => exact fun h => by simpa only [succ_nsmul, add_assoc, sup'_singleton] using h a (by simp)
  | cons a s _ h ih =>
    rw [sup'_cons h, card_cons, add_one_mul, add_comm (#s * d), forall_mem_cons]
    have u := Divisors.unit_mem (X.unit n (ψ a))
    refine fun k => sec_sup_le r u (isConvex_sup ψ h) _ k.1 (ih ((convex P).Convex.add_mem r (nsmul_mem (Divisors.sup_mem u (isConvex_sup ψ h)) d))
      fun i m => (Y.sec_le ?_).trans (k.2 i m))
    rw [add_smul, ← add_assoc]; gcongr; exact le_sup_right

def monomials (ψ : Fin ρ → X.E n) (k : ℕ) : Set (X.E n) := (fun a : Fin ρ → ℕ => ∑ v, a v • ψ v) '' {a | ∑ v, a v = k}

theorem finite_monomials (ψ : Fin ρ → X.E n) (k) : (monomials ψ k).Finite :=
  ((Nat.antidiagonalTuple ρ k).finite_toSet.subset fun _ => Nat.mem_antidiagonalTuple.2).image _

theorem sec_le_closure [NeZero ρ] (ψ : Fin ρ → X.E n) (r : IsConvex R) (k : ℕ) : letI Q := univ.sup' univ_nonempty fun i => (X.val n · (ψ i))
    Y.all.sec (R + (ρ * d + k) • Q) ≤ .closure (Y.all.sec (R + (ρ * d) • Q) * scalar Y '' monomials ψ k) := by
  suffices ∀ G, (∀ φ ∈ monomials ψ k, Y.all.sec (R + (ρ * d) • (univ.sup' univ_nonempty fun i => (X.val n · (ψ i))) + (X.val n · φ)) ≤ G) →
      Y.all.sec (R + (ρ * d + k) • univ.sup' univ_nonempty fun i => (X.val n · (ψ i))) ≤ G from this _ fun φ h s m => AddSubgroup.subset_closure
    ⟨s * scalar Y (-φ), Y.sec_le (by simp) (Y.all.mul m (scalar_mem Y (U := -(X.val n · φ)) (by simp))), _, ⟨φ, h, rfl⟩, by simp [mul_assoc, ← scalar_add, scalar_zero]⟩
  induction k generalizing R with
  | zero => exact fun G h => by simpa [← Pi.zero_def] using h 0 ⟨0, by simp⟩
  | succ k ih =>
    refine fun G h => (Y.sec_le (le_of_eq (by rw [card_fin]; module))).trans <| sec_succ_le ψ univ_nonempty
      ((convex P).Convex.add_mem r (nsmul_mem (isConvex_sup ψ univ_nonempty) k)) fun i _ => (Y.sec_le (le_of_eq (by rw [card_fin]; module))).trans <|
        ih (Divisors.add_mem r (Divisors.unit_mem (X.unit n (ψ i)))) G ?_
    rintro _ ⟨a, rfl, rfl⟩
    exact (Y.sec_le fun p => by simp [add_smul, sum_add_distrib, Pi.single_apply]; linarith).trans (h _ ⟨a + Pi.single i 1, by simp [sum_add_distrib], rfl⟩)

end FormsAsCovers.Summit.Transport.Seeds
