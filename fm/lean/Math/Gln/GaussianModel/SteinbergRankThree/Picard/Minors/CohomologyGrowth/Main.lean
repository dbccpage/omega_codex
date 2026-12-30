import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CocycleNumber
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CohomologyGrowth.ChamberProduct
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.CohomologyGrowth.SimplexHomotopy

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Minors.Count

variable [Datum]

def products (ι : Type) [Fintype ι] (W : Finset (G → ℝ)) : Submodule ℝ ((ι → G) → ℝ) :=
  .span ℝ {f | ∃ w : ι → G → ℝ, (∀ i, w i ∈ W) ∧ f = fun g => ∏ i, w i (g i)}

theorem products_eq (ι : Type) [Fintype ι] (W : Finset (G → ℝ)) : products ι W = .span ℝ (.range fun (w : ι → W) g => ∏ i, (w i).1 (g i)) :=
  congrArg (Submodule.span ℝ) (Set.ext fun _ => by exact ⟨fun ⟨w, m, e⟩ => ⟨fun i => ⟨w i, m i⟩, e.symm⟩, fun ⟨w, e⟩ => ⟨_, fun i => (w i).2, e.symm⟩⟩)

theorem Count.exists_primitive (ι κ : Type) [Fintype ι] [DecidableEq ι] [DecidableEq κ] (n) :
    ∃ Φ : Finset ((Fin (n + 2) → ι → Fin 3) → ℝ), Φ.card ≤ 27 ^ Fintype.card ι ∧ ∀ ω : Cochain ι κ (n + 2), IsCochain ω →
      (∀ g v x, Together v x → delta ω g (v, x) = 0) → (∀ φ ∈ Φ, ∀ g x, (∀ k, Inside (x k)) → ∑ t, φ t * ω g (fun j => standard (t j), x) = 0) →
      ∃ Ξ, IsCochain Ξ ∧ ∀ g v x, Together v x → ω g (v, x) = delta Ξ g (v, x) := by
  obtain ⟨Φ, h, card, keep, exact⟩ := exists_homotopy (fun a : ι × Fin 3 => {t : ι → Fin 3 | t a.1 ≠ a.2}) (n + 1)
  refine ⟨Φ, by simpa [pow_mul'] using card, fun ω c closed zero => ?_⟩
  have among (s t j i) : ∃ k, h s t ≠ 0 → s k i = t j i := by
    by_contra! e
    exact keep s t (e 0).1 (i, t j i) (fun k => (e k).2) j rfl
  choose ρ picks using among
  let Ξ : Cochain ι κ (n + 1) := fun g s => let u j i := colour (s.1 j i); ∑ t, h u t * ω g (fun j i => s.1 (ρ u t j i) i, s.2)
  have smul (γ : ι → Γ) (g s) : Ξ (γ • g) (γ • s) = Ξ g s := by
    simp only [Ξ, show ∀ j i, colour ((γ • s).1 j i) = colour (s.1 j i) from fun j i => colour_smul (γ i) _]
    exact Finset.sum_congr rfl fun t _ => congrArg _ (c.smul γ g (fun j i => s.1 (ρ _ t j i) i, s.2))
  have good (u) := Admissible.sum .univ fun t => .mul (.const (h u t))
    (c.1.comp (fun s : (Fin (n + 1) → Corner ι) × (κ → Pt ι) => (fun j i => s.1 (ρ u t j i) i, s.2)) fun _ _ => rfl)
  refine ⟨Ξ, ⟨⟨smul, fun s => (good _).measurable s, fun s => (good _).bounded s⟩, fun g v x k => ?_⟩, fun g v x m => ?_⟩
  · dsimp only [Ξ]
    refine .sum _ fun t => .mul ((c.affine g _ x k).mono fun y m i => ?_) _
    exact (m i).mono fun _ => .imp_left fun ⟨_, e⟩ => ⟨_, e⟩
  obtain ⟨γ, t, e, inside⟩ := exists_standard m
  have : delta Ξ g (v, x) = delta Ξ (γ • g) (γ • v, γ • x) := Finset.sum_congr rfl fun j _ => congrArg _ (smul γ g _).symm
  rw [this, ← c.smul γ, Prod.smul_mk, e]
  refine (exact (fun t => ω (γ • g) (fun j => standard (t j), γ • x)) (fun t => closed _ _ _ (together_standard t inside))
    (fun φ m => zero φ m _ _ inside) t).trans (Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun u _ => ?_))
  simp only [comp_def, standard, colour_corner]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun k => ?_)
  simp only [fun j i => picks _ _ j i k]; rfl

theorem exists_coboundary (W : Finset (G → ℝ)) : ∃ C : ℕ, ∀ {ι κ α : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Fintype α] {n}
    (ω : α → Cochain ι κ (n + 2)), (∀ a, IsCochain (ω a)) → (∀ a g v x, Together v x → delta (ω a) g (v, x) = 0) →
    (∀ a g v x (σ : Equiv.Perm κ), ω a g (v, x ∘ σ) = σ.sign • ω a g (v, x)) →
    (∀ a (v : _ → ι → Fin 3) (x : κ → ι → Fin 3), (ω a · (fun j => standard (v j), fun k => (standard (x k)).pt)) ∈ products ι W) →
    C ^ Fintype.card ι < Fintype.card α →
    ∃ c : α → ℝ, c ≠ 0 ∧ ∃ Ξ, IsCochain Ξ ∧ ∀ g v x, Together v x → ∑ a, c a * ω a g (v, x) = delta Ξ g (v, x) := by
  classical
  refine ⟨27 * 8 * W.card, fun {ι κ α} _ _ _ _ _ n ω cochain closed alt mem many => ?_⟩
  obtain ⟨Φ, card, primitive⟩ := exists_primitive ι κ n
  obtain ⟨X, tests⟩ := exists_points_determining_alternating_form ι κ
  have : Module.Finite ℝ (products ι W) := products_eq ι W ▸ .span_of_finite ℝ (Set.finite_range _)
  have dim : Module.finrank ℝ (products ι W) ≤ W.card ^ Fintype.card ι := products_eq ι W ▸ (finrank_range_le_card _).trans (by simp)
  let f (a) (p : Φ × Set (ι × Fin 3)) : products ι W := ∑ t, p.1.1 t • ⟨_, mem a t (X p.2)⟩
  obtain ⟨c, zero, new⟩ := (Fintype.not_linearIndependent_iff (R := ℝ) (v := f)).1 fun h => many.not_ge <| by
    grw [h.fintype_card_le_finrank, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul, dim, mul_pow, mul_pow, ← card]
    simp [pow_mul']
  have sum : IsCochain fun g s => ∑ a, c a * ω a g s :=
    ⟨.sum _ fun a => .mul (.const _) (cochain a).1, fun g v x k => .sum _ fun a => ((cochain a).affine g v x k).mul _⟩
  refine ⟨c, ne_iff.2 new, primitive _ sum (fun g v x m => ?_) fun φ m g => tests _ (fun x h k => ?_) (fun x σ => ?_) fun B => ?_⟩
  · simp only [delta, Finset.mul_sum, mul_left_comm _ (c _)]
    exact Finset.sum_comm.trans (Finset.sum_eq_zero fun a _ => (Finset.mul_sum ..).symm.trans (mul_eq_zero_of_right _ (closed a g v x m)))
  · exact .sum _ fun t => ((sum.affine g _ x k).mono fun y m => together_standard t ((forall_update_iff x fun _ => Inside).2 ⟨m, fun j _ => h j⟩)).mul _
  · simp only [alt, mul_smul_comm, ← Finset.smul_sum]
  · simp only [Finset.mul_sum, mul_left_comm _ (c _)]
    rw [Finset.sum_comm]
    simpa [f, Finset.mul_sum] using congrArg (fun f => (f (⟨φ, m⟩, B)).1 g) zero

end SteinbergRankThree.Picard.Minors
