import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.PairOrbit
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints

namespace SteinbergForms.Lam.Tube

open SteinbergRankThree.Half SteinbergRankThree.Lam Factor Filter Topology Set
open scoped NNReal Pointwise

variable [Datum] {V₀ : Set Gd} {δ : D'ˣ}

theorem unitMat_scalar {a : F} (h : δ.1 = algebraMap F D' a) (z : Hs₂) : unitMat δ • z = z := funext fun j => by
  obtain ⟨c, e⟩ : ∃ c : ℚ_[ℓ], (unitMat δ j).1 = c • 1 := by
    change ∃ c : ℚ_[ℓ], flipMat j ((atL j).mat δ) = c • 1
    rw [h, (atL j).mat_algebraMap, Algebra.algebraMap_eq_smul_one]
    have n : (atL j).emb a ≠ 0 := by simpa [h] using δ.ne_zero
    generalize (atL j).emb a = c at n
    fin_cases j
    exacts [⟨c⁻¹, by simp [Matrix.inv_eq_left_inv (A := c • (1 : Mat ℚ_[ℓ])) (B := c⁻¹ • 1) (by simp [n])]⟩, ⟨c, rfl⟩]
  have f (i) : (z j).form (unitMat δ j i) = c • (z j).vec i := by simp [Hs.form_apply, e, Matrix.one_apply]
  have n := (z j).factor_ne_zero (unitMat δ j)
  ext i; rw [Pi.smul_apply', Hs.vec_smul, inv_mul_eq_iff_eq_mul₀ n, Hs.factor, f, f, Hs.vec_last, smul_one_mul]

theorem embeds_of_conj (c : IsCompact V₀) (h : ∀ g δ, shift g g δ ∈ V₀⁻¹ * V₀ → ∀ z : Hs₂, unitMat δ • z = z) : Embeds V₀ := fun R => by
  obtain ⟨O, o, x, k⟩ := exists_isOpen_mem_isCompact_closure (1 : LeafGroup)
  obtain ⟨R₀, co⟩ := IsLamination.cocompact (P := Hs₂) (Γ := Γ) o ⟨_, x⟩
  obtain ⟨S, s, l⟩ := exists_compact_superset (c.inv.mul c)
  have f := (finite_units ((k.prod s).image (f := fun p => LeafGroup.toTranslationGroup p.1 * p.2 * (LeafGroup.toTranslationGroup p.1)⁻¹) (by fun_prop)) (8 * R + R₀)).sep
    fun δ => ¬∀ z : Hs₂, unitMat δ • z = z
  obtain ⟨U, V, u, v, a, b, sub⟩ := generalized_tube_lemma c c (((isOpen_interior (s := S)).sdiff (f.isCompact_biUnion fun δ _ =>
    k.image (f := fun g => shift g g δ) (by fun_prop)).isClosed).preimage (continuous_fst.inv.mul continuous_snd)) fun p x => by
      have := mul_mem_mul (inv_mem_inv.2 x.1) x.2
      refine ⟨l this, fun n => ?_⟩
      obtain ⟨δ, d, g, -, e⟩ := mem_iUnion₂.1 n
      exact d.2 (h g δ (mem_of_eq_of_mem e this))
  refine ⟨U ∩ V, (u.inter v).mem_nhdsSet.2 (subset_inter a b), fun g g' δ ε a b ⟨y, y₀, y₁⟩ ⟨x, x₀, x₁⟩ z => ?_⟩
  obtain ⟨γ, p, q⟩ := co g y
  obtain ⟨inside, apart⟩ := sub (mk_mem_prod a.1 b.2)
  by_contra n
  refine apart (mem_iUnion₂.2 ⟨γ * δ⁻¹ * ε * γ⁻¹, ⟨⟨⟨(γ • g, _), ⟨subset_closure p, interior_subset inside⟩, by simp [shift, smul_G, mul_assoc]⟩, _,
    region_mono (by simp) q, mem_region_pi.2 fun j => ?_⟩, fun h => n ?_⟩, _, subset_closure p, by simp [shift, smul_G, mul_assoc]⟩)
  · have f {R} {y : Hs₂} (h : y ∈ region _ R) := mem_region_iff_height.1 (mem_region_pi.1 h j)
    have : spread ((γ • y) j) ((unitMat (γ * δ⁻¹ * ε * γ⁻¹) • γ • y) j) = spread ((unitMat δ • y) j) ((unitMat ε • y) j) := by
      rw [← spread_smul (unitMat (δ * γ⁻¹) j)]; simp [smul_eq_unitMat, mul_smul]
    have e : spread ((unitMat ε • x) j) ((unitMat ε • y) j) = spread (x j) (y j) := spread_smul ..
    grw [mem_region_iff_height, height_le_spread ((γ • y) j), this, spread_triangle _ ((unitMat ε • x) j), e, spread_le_height, spread_le_height,
      f q, f y₁, f x₁, f x₀, f y₀]
    exact le_of_eq (by ring)
  · simpa [smul_eq_unitMat, mul_smul, inv_smul_eq_iff, eq_comm (b := unitMat δ • z)] using h (γ • z)

theorem _root_.SteinbergForms.Factor.embeds_of_central {K : Type} [NontriviallyNormedField K] (s : Split D' Scal K) (c : IsCompact V₀)
    (h : ∀ u, Gd.mk u ∈ V₀ → s.Central u.1) : Embeds V₀ := embeds_of_conj c <| G.toGc_surjective.forall.2 fun g δ ⟨u, a, v, b, e⟩ => by
  obtain ⟨u, k⟩ := Gd.mk_surjective u⁻¹
  have x := h u (k ▸ a)
  have y := h (u * ((G.toGt g)⁻¹ * toGt δ * G.toGt g)) (by rw [map_mul, k]; convert b using 1; rw [inv_mul_eq_iff_eq_mul]; simpa [shift] using e.symm)
  obtain ⟨V, n, l⟩ := s.exists_nhds_central (isCompact_singleton (x := g.1⁻¹ * unitAddr δ * g)) (by
    rintro _ rfl; rw [Split.central_iff] at *
    exact fun w => inv_mul_cancel_left u.1 (g.1⁻¹ * unitAddr δ * g) ▸ (x w).inv_left.mul_left (y w)) (isCompact_singleton (x := unitMat δ))
  exact unitMat_scalar (l g δ (subset_of_mem_nhdsSet n rfl) rfl).choose_spec

end SteinbergForms.Lam.Tube
