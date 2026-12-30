import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.FactorLengths

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal NNReal

variable {R Λ W I J : Type} [Sections R] [Ring Λ] [AddCommGroup W] [Module Λ W] (G : Gauge Λ) (const : consts R →+* Module.End Λ W) (π : ℚ → ℚ → R → consts R) (𝓡 : Graded ℚ R)
  (𝓓 : Finset ℚ) (w : ℚ) (good : (ℚ → Submodule Λ W) → (ℚ → Submodule Λ W) → Prop)

def Filtered (Z : ℚ → Submodule Λ W) (N : ℕ) (r e : ℝ≥0∞) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Nonempty I) (_ : Fintype J) (_ : LinearOrder J) (β : J → Type) (_ : ∀ j, Fintype (β j)) (u : ∀ j, β j → I × Fin N → R)
    (A C : J → ℚ → Submodule Λ W), (∀ j, good (A j) (C j)) ∧ (∀ j k ω, u j k ω ∈ 𝓡.sec w) ∧ ∑ j, (Fintype.card (β j) : ℝ≥0∞) ≤ Fintype.card I * r ∧ ∀ t ∈ 𝓓,
    defect G (fun j => images const π w (u j) ⊤ t) (fun j => images const π w (u j) (C j) t) (fun j => images const π w (u j) (A j) t) (Z t) ≤ Fintype.card I * e

variable {G const π 𝓡 𝓓 w good} {N : ℕ} {r e ε : ℝ≥0∞} {Z Z' : ℚ → Submodule Λ W}

theorem Filtered.mono {𝓔 good' e'} (sub : 𝓔 ⊆ 𝓓) (g : ∀ A C, good A C → good' A C) (l : e ≤ e') :
    Filtered G const π 𝓡 𝓓 w good Z N r e → Filtered G const π 𝓡 𝓔 w good' Z N r e'
  | ⟨I, J, _, _, _, _, β, _, u, A, C, a, b, c, d⟩ => ⟨I, J, _, inferInstance, _, _, β, _, u, A, C, (g _ _ <| a ·), b, c, fun t m => (d t (sub m)).trans (mul_le_mul_right l _)⟩

set_option maxHeartbeats 800000
variable [Fintype I] [Nonempty I] [Fintype J] [LinearOrder J]

theorem filtered_of {Y : Space R} {m : ℝ≥0} {𝓣 K} {A B : I × J → Set (ℚ × R)} {ϑ : J → R} {C : J → ℚ → Submodule Λ W} {cost : J → ℝ≥0∞}
    (thick : (tensorSubquotient const π ⊤ ⊥).Thick 𝓡 G Y {0} m) (rep : IsRep 𝓡 (evens π)) (sub : ∀ ω, A ω ⊆ 𝓡.all ∧ B ω ⊆ 𝓡.all) (sum : ∑ j, cost j ≤ r)
    (serves : ∀ j, ∃ (β : Type) (_ : Fintype β) (u : β → I × Fin N → R), Fintype.card β ≤ Fintype.card I * cost j ∧
      Serves Y (fun ω => A (ω.1, j)) (fun ω => B (ω.1, j)) (fun ω => A (ω.1, j)) w 𝓣 (Fintype.card I * ε) Λ 𝓡 u)
    (mϑ : ∀ j, ϑ j ∈ 𝓡.sec K) (c : ∀ j s, Commute (ϑ j) s) (st : ∀ j, (tensorSubquotient const π ⊤ ⊥).Stable 𝓡 (C j)) (g : ∀ j, good (prods const (evens π) {(K, ϑ j)} ⊤) (C j))
    (mt : ∀ t ∈ 𝓓, t ∈ 𝓣 ∧ t - K ∈ 𝓣) (near : ∀ t ∈ 𝓓, N * G (Z t) (Z' t) ≤ ε)
    (after : ∀ t i j, prods const (evens π) (B (i, j)) ⊤ t ≤ Z t ⊔ ⨆ k > j, prods const (evens π) (A (i, k)) ⊤ t) (all : ∀ t i, ⊤ ≤ Z t ⊔ ⨆ k, prods const (evens π) (A (i, k)) ⊤ t)
    (small : ∀ t ∈ 𝓓, N * ∑ ω, (G (prods const (evens π) (A ω) (C ω.2) t) (prods const (evens π) (B ω) ⊤ t ⊔ Z t) +
      cokernelLength₂ G const (evens π) (A ω) (prods const (evens π) (B ω) ⊤ ⊔ Z) (prods const (evens π) {(K, ϑ ω.2)} ⊤) t) ≤ Fintype.card I * e) :
    Filtered G const π 𝓡 𝓓 w good Z' N r (e + (Fintype.card J * m + (2 * Fintype.card J + 1) * (1 + Fintype.card J * m)) * ε) := by
  choose β _ u card serves using serves
  refine ⟨I, J, inferInstance, inferInstance, inferInstance, inferInstance, β, inferInstance, u, _, C, g, (serves · |>.mem),
    (Finset.sum_le_sum fun j _ => card j).trans (by grw [← Finset.mul_sum, sum]), fun t i => ?_⟩
  refine (defect_le (A := fun j (ω : I × Fin N) => prods const (evens π) (A (ω.1, j)) ⊤ t) (B := fun j ω => prods const (evens π) (B (ω.1, j)) ⊤ t ⊔ Z t) (Z := Z t)
    (ε := Fintype.card I * ε + Fintype.card J • (m * (Fintype.card I * ε))) _ _ _ (fun j ω => sup_le (after t ω.1 j) le_sup_left) (all t ·.1) (add_le_add ?_
      (Finset.sum_le_card_nsmul _ _ _ fun j _ => le_trans (G.anti_right (sup_le_sup_left (pi_mono fun _ _ => le_sup_left) _)) ((serves j).near thick (mt t i).1)))).trans ?_
  · simpa [mul_assoc] using mul_le_mul_right (near t i) (Fintype.card I)
  refine (add_le_add_left (Finset.sum_le_sum fun j _ => add_le_add ((G.mono_left ((serves j).images_le thick (st j))).trans (G.pi ..).le)
    ((serves j).scalar_le (p := (K, ϑ j)) thick (fun _ => sub _) rep (mϑ j) (c j) (mt t i).2)) _).trans ?_
  rw [mul_add (Fintype.card I : ℝ≥0∞)]
  refine le_trans (le_of_eq ?_) (add_le_add_left (small t i) _)
  simp only [Fintype.sum_prod_type_right, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring

end FormsAsCovers.Blur.ModuleRanks.Layer
