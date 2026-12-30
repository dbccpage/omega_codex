import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.SectionExtension
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.DistantGraphs

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Topology
open Function Set Filter Ideals

variable [Datum]

set_option maxHeartbeats 400000 in
theorem nef_graphs : ∃ (C : ℕ) (K : ℝ≥0), ∀ (𝕜) (S : Set (GL (Fin 3) ℚ_[ℓ])), (S.Pairwise fun γ δ => ∀ z, K ≤ spread (γ • z) (δ • z)) →
    Nef 𝕜 fun z : Hs × Hs => (canon z.1 * canon z.2) ^ C * ∏ᶠ γ ∈ S, gap (γ • z.1) z.2 := by
  obtain ⟨ε, p, h⟩ := nef_family
  obtain ⟨L, pk⟩ := exists_peak p
  obtain ⟨K, h⟩ := h L
  obtain ⟨M, n, l, ext⟩ := extend_diagonal ⊥
  refine ⟨n, K ⊔ M + 1, fun 𝕜 S s => .mono ?_ bot_le⟩
  have sep {i j : S} (n : i ≠ j) (z) := sup_lt_iff.1 ((lt_add_one _).trans_le (s i.2 j.2 (Subtype.coe_ne_coe.2 n) z))
  simp only [← finprod_set_coe_eq_finprod_mem]
  refine h (fun (γ : S) z => γ.1 • z) l (nef_canon ⊥) canon_pos (fun _ => by is_fn) (fun γ => (exists_unit γ).imp fun j a => ⟨(a.1 _).1, a.2.2⟩)
    (fun y => (pk ⊥ y).imp fun θ a => ⟨a.1, a.2.1, fun z l _ => by simpa using a.2.2 z l⟩)
    (fun R => ⟨(ℓ ^ R * ℓ ^ R) ^ 2, fun y a z b _ => by grw [spread_smul, spread_le_height, mem_region_iff_height.1 a, mem_region_iff_height.1 b]⟩)
    (fun i j z l => by_contra fun n => (sep n z).1.not_ge l) fun γ R => ?_
  obtain ⟨A, ext⟩ := ext R
  obtain ⟨B, into⟩ := IsFn.exists_mapsTo (𝕜 := ⊥) (φ := fun z : Hs => (z, γ.1 • z)) (by is_fn) A
  obtain ⟨j, fj, j0, e⟩ := exists_unit γ
  obtain ⟨fj, ij⟩ := fj ⊥
  refine ⟨B, fun F ⟨fF, b⟩ => ?_⟩
  obtain ⟨G, ⟨⟨fG, g⟩, -, far⟩, near⟩ := ext (fun z => j z ^ n * F (z, γ.1 • z)) ⟨by is_fn, fun z m => by
    grw [nnnorm_mul, b _ ⟨rfl, into m⟩]; exact le_of_eq (by simp only [nnnorm_pow, e z]; ring)⟩
  have tr {y z a c} (l : ‖a‖₊ ≤ c * (canon y ^ n * canon z ^ n)) : ‖a / j z ^ n‖₊ ≤ c * (canon y * canon (γ.1 • z)) ^ n := by
    rw [nnnorm_div, nnnorm_pow]; exact div_le_of_le_mul₀ zero_le zero_le (l.trans_eq (by rw [e z]; ring))
  refine ⟨fun z => G (z.1, γ.1⁻¹ • z.2) / j (γ.1⁻¹ • z.2) ^ n, ⟨?_, fun z _ => ?_⟩, ?_, ?_⟩
  · exact .div (by is_fn) ((ij.pow n).isFn.comp (f := fun z : Hs × Hs => γ.1⁻¹ • z.2) (by is_fn))
  · simpa only [one_mul, smul_inv_smul] using tr ((g (z.1, γ.1⁻¹ • z.2) trivial).trans (one_mul _).ge)
  · rintro δ n ⟨y, z⟩ (rfl : δ.1 • y = z)
    simpa only [smul_inv_smul] using tr (far (y, γ.1⁻¹ • δ.1 • y) (by rw [mem_ofPred, ← spread_smul γ.1, smul_inv_smul]; exact (sep n.symm y).2))
  · rintro ⟨y, z⟩ ⟨rfl : γ.1 • y = z, m⟩
    have := near y (mem_region_prod.1 m).1
    rw [sq] at this
    replace := tr this
    rw [sub_div, mul_div_cancel_left₀ _ (pow_ne_zero n (j0 y))] at this
    dsimp only; rwa [inv_smul_smul]

theorem nef_points : ∃ (C : ℕ) (K : ℝ≥0), ∀ (𝕜 : Coef) (S : Set Hs), (S.Pairwise fun x y => K ≤ spread x y) → (∀ x ∈ S, 𝕜.Has x) →
    Nef 𝕜 fun z => canon z ^ C * ∏ᶠ x ∈ S, gap x z := by
  obtain ⟨ε, p, h⟩ := nef_family
  obtain ⟨K, h⟩ := h 1
  obtain ⟨M, pk⟩ := exists_peak (inv_pos.2 ell_pos)
  refine ⟨3, K ⊔ M + 1, fun 𝕜 S s has => ?_⟩
  have sep {i j : S} (n : i ≠ j) := sup_lt_iff.1 ((lt_add_one _).trans_le (s i.2 j.2 (Subtype.coe_ne_coe.2 n)))
  have fx (x : S) : IsFn 𝕜 fun _ : Fin 0 → Cl => x.1 := isFn_point (has _ x.2)
  simp only [← finprod_set_coe_eq_finprod_mem]
  suffices Nef 𝕜 fun z : (Fin 0 → Cl) × Hs => (1 * canon z.2) ^ 3 * ∏ᶠ x : S, gap x z.2 by
    simpa using this.comp ((isFn_pi (f := 0) nofun).prodMk isFn_id)
  refine h (κ := fun _ => 1) (fun (x : S) _ => x.1) le_rfl .one (fun _ => one_pos) fx (fun x => ?_) (fun _ => ⟨1, ⟨isFn_one, by simp⟩, by simp, by simp⟩)
    (fun _ => ⟨1, by simp⟩) (fun i j z l => by_contra fun n => (sep n).1.not_ge l) fun x R => ?_
  all_goals obtain ⟨γ, e⟩ := exists_logForm_eq x
  · exact ⟨fun _ => (logForm γ x)⁻¹, isFn_const (inv_mem ((isFn_logForm γ).apply_mem (has _ x.2))), by simp [e]⟩
  obtain ⟨θ, ⟨fθ, b⟩, t, far⟩ := pk 𝕜 x
  refine (exists_region x.1).imp fun A m F ⟨fF, hF⟩ => ?_
  have a := fθ.apply_mem (has _ x.2)
  have c := (isFn_logForm γ).apply_mem (has _ x.2)
  have u : ‖θ x * logForm γ x‖₊ = canon x ^ 3 := by rw [nnnorm_mul, t, e, ← pow_succ]
  have k (q z c) (l : ‖θ z‖₊ ≤ c * canon z ^ 2) : ‖F (q, x) / (θ x * logForm γ x) * (θ z * logForm γ z)‖₊ ≤ c * (1 * canon z) ^ 3 := by
    rw [nnnorm_mul, nnnorm_div, u]
    exact mul_le_of_le_one_of_le (div_le_one_of_le₀ (by simpa using hF (q, x) ⟨rfl, by simpa⟩) zero_le)
      (by grw [nnnorm_mul, l, logForm_le, one_mul, mul_assoc, ← pow_succ])
  refine ⟨fun z => F (z.1, x) / (θ x * logForm γ x) * (θ z.2 * logForm γ z.2),
    ⟨((fF.comp (isFn_fst.prodMk (isFn_point (has _ x.2)))).div (by is_fn)).mul (by is_fn),
      fun z _ => (k _ _ 1 (by simpa using b z.2)).trans (one_mul _).le⟩, ?_, ?_⟩
  · rintro y n ⟨q, z⟩ (rfl : _ = z); exact k _ _ _ (not_lt.1 fun l => (sep n.symm).2.not_ge (far _ l))
  · rintro ⟨q, z⟩ ⟨rfl : _ = z, -⟩
    simp [div_mul_cancel₀ _ (nnnorm_pos.1 (u ▸ pow_pos (canon_pos x) 3))]

end SteinbergRankThree.Half
