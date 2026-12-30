import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.Schwarz
import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.LocallyNef

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs Function Set Filter
open scoped NNReal MatrixGroups Matrix
variable [SteinbergRankThree.Datum] {m : ℕ} 

theorem nef_gap_point {𝕜 : Coef} {x : Hs m} (h : 𝕜.Has x) : Nef 𝕜 fun z => canon z * gap x z := by
  obtain ⟨γ, e⟩ := exists_logForm_eq x
  convert (isFn_const (inv_mem ((isFn_logForm γ).apply_mem h))).nef.mul ((nef_gap 𝕜).comp ((isFn_point h).prodMk isFn_id)) using 1
  ext1 z; simp [e, mul_assoc]

theorem nef_prod_mul_sup {P ι : Type} [Leaf P] [Fintype ι] {𝕜} {w g : ι → P → ℝ≥0} (h : ∀ j, Nef 𝕜 (w j)) (k : ∀ j, Nef 𝕜 fun z => w j z * g j z)
    (a : ι → ℕ) : Nef 𝕜 ((∏ j, w j ^ a j) * fun z => Finset.univ.sup fun j => g j z ^ a j) := by
  classical
  convert Nef.finsetSup (s := .univ) fun j _ => (Nef.prod (s := .erase .univ j) fun i _ => (h i).pow (a i)).mul ((k j).pow (a j)) using 1
  ext1 z
  simp only [Finset.sup_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, NNReal.mul_finset_sup, mul_pow, ← mul_assoc,
    Finset.prod_erase_mul _ (fun i => w i z ^ a i) (Finset.mem_univ _)]

theorem spread_le_of_sup_gap {ι : Type} [Fintype ι] {y z : ι → Hs m} {a : ι → ℕ} (h : (Finset.univ.sup fun j => gap (y j) (z j) ^ a j) ≠ 1) (j) :
    spread (y j) (z j) ≤ ℓ ^ 4 := spread_le_of_gap <| (gap_le_one ..).lt_of_ne fun e =>
  h ((Finset.sup_le fun _ _ => pow_le_one' (gap_le_one ..) _).antisymm (Finset.le_sup_of_le (Finset.mem_univ j) (by simp [e])))

theorem nef_graphs (m) (ι : Type) [Fintype ι] : ∃ (C : ℕ) (K : ℝ≥0), ∀ S : Set (ι → GL (Fin (m + 1)) ℚ_[ℓ]),
    (S.Pairwise fun γ δ => ∀ z : ι → Hs m, ∃ j, K ≤ spread (γ j • z j) (δ j • z j)) → ∀ a : ι → ℕ, (∀ j, 0 < a j) → ∀ R, ∃ N > 0,
    NefOn ⊥ (region _ R) ((fun z : (ι → Hs m) × (ι → Hs m) => (∏ j, (canon (z.1 j) * canon (z.2 j)) ^ (C * a j)) *
      ∏ᶠ γ ∈ S, Finset.univ.sup fun j => gap (γ j • z.1 j) (z.2 j) ^ a j) ^ N) := by
  refine ⟨2, ℓ ^ 72 + 1, fun S s a p R => ?_⟩
  have c := nef_canon (m := m) ⊥
  have w (j) : Nef ⊥ fun z : (ι → Hs m) × (ι → Hs m) => canon (z.1 j) * canon (z.2 j) := (c.comp (by is_fn)).mul (c.comp (by is_fn))
  refine ((semiNef_finprod (S := S) (φ := Sum.elim (fun j (z : (ι → Hs m) × (ι → Hs m)) => z.1 j) fun j z => z.2 j) (domain_region ⊥ R)
    (by rintro (j | j) <;> dsimp only [Sum.elim] <;> is_fn) (Nef.prod (fun j _ => (w j).pow (a j)) R) (by simp [pos_iff_ne_zero, Finset.prod_eq_zero_iff])
    (fun γ => nef_prod_mul_sup w (fun j => (nef_gap ⊥).comp (φ := fun z : (ι → Hs m) × (ι → Hs m) => (γ.1 j • z.1 j, z.2 j)) (by is_fn) |> fun h =>
      (?_ : Nef ⊥ fun z : (ι → Hs m) × (ι → Hs m) => canon (z.1 j) * canon (z.2 j) * gap (γ.1 j • z.1 j) (z.2 j))) a R)
    fun γ δ y _ z _ u v l => by_contra fun n => ?_).mul (.of_nefOn (Nef.prod (s := .univ) (fun j _ => (w j).pow (a j - 1)) R))).congr fun z _ => ?_
  · obtain ⟨u, f, -, e⟩ := exists_unit (γ.1 j)
    convert ((f ⊥).1.comp ((isFn_apply j).comp isFn_fst)).nef.mul h using 1
    ext1 z; simp only [Pi.mul_apply, e (z.1 j), mul_assoc]
  · obtain ⟨j, h⟩ := s γ.2 δ.2 (Subtype.coe_ne_coe.2 n) y.1
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at l
    refine h.not_gt (lt_add_of_le_of_pos ?_ one_pos)
    grw [spread_triangle _ (y.2 j), spread_le_of_sup_gap u j, spread_triangle _ (z.2 j), l.2, spread_comm, spread_triangle _ (δ.1 j • z.1 j), spread_smul, l.1,
      spread_le_of_sup_gap v j]
    exact le_of_eq (by ring)
  · simp only [← finprod_set_coe_eq_finprod_mem, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      mul_right_comm _ (finprod _), ← Finset.prod_mul_distrib, ← pow_succ, ← pow_add]
    congr! 3 with j; have := p j; omega

theorem nef_points (m) (ι : Type) [Fintype ι] : ∃ (C : ℕ) (K : ℝ≥0), ∀ (𝕜 : Coef) (S : Set (ι → Hs m)),
    (S.Pairwise fun x y => ∃ j, K ≤ spread (x j) (y j)) → (∀ x ∈ S, 𝕜.Has x) → ∀ a : ι → ℕ, (∀ j, 0 < a j) → ∀ R, ∃ N > 0,
    NefOn 𝕜 (region _ R) ((fun z : ι → Hs m => (∏ j, canon (z j) ^ (C * a j)) * ∏ᶠ x ∈ S, Finset.univ.sup fun j => gap (x j) (z j) ^ a j) ^ N) := by
  refine ⟨2, ℓ ^ 40 + 1, fun 𝕜 S s has a p R => ?_⟩
  have w (j) : Nef 𝕜 fun z : ι → Hs m => canon (z j) := (nef_canon 𝕜).comp (isFn_apply j)
  refine ((semiNef_finprod (S := S) (φ := fun j (z : ι → Hs m) => z j) (domain_region 𝕜 R) isFn_apply (Nef.prod (fun j _ => (w j).pow (a j)) R)
    (by simp [pos_iff_ne_zero, Finset.prod_eq_zero_iff])
    (fun x => nef_prod_mul_sup w (fun j => (nef_gap_point (x := x.1 j) fun i => has _ x.2 ⟨j, i⟩).comp (isFn_apply j)) a R)
    fun x x' y _ z _ u v l => by_contra fun n => ?_).mul (.of_nefOn (Nef.prod (s := .univ) (fun j _ => (w j).pow (a j - 1)) R))).congr fun z _ => ?_
  · obtain ⟨j, h⟩ := s x.2 x'.2 (Subtype.coe_ne_coe.2 n)
    refine h.not_gt (lt_add_of_le_of_pos ?_ one_pos)
    grw [spread_triangle _ (y j), spread_le_of_sup_gap u j, spread_triangle _ (z j), l, spread_comm, spread_le_of_sup_gap v j]
    exact le_of_eq (by ring)
  · simp only [← finprod_set_coe_eq_finprod_mem, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, mul_right_comm _ (finprod _), ← Finset.prod_mul_distrib,
      ← pow_succ, ← pow_add]
    congr! 3 with j; have := p j; omega

end SteinbergForms.Lam
