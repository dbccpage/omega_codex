import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.SymmetricCells
import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.BoundedRelations
import Gln.GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Field

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety MulOpposite
variable {K F R G : Type} [OpField K] [OpField F] [OpField R] [Consts K F] {x : F} {V : K} {Λ c : ℝ}

theorem le_excess_iff (p : 0 < Λ) : (‖V‖ - c) / Λ ≤ excess K Λ {x * emb K F V} ∅ ↔ ∀ z, ‖V * z‖ - c ≤ Λ * ‖x * emb K F (V * z)‖ := by
  have smul (a : K) (y : F) : op a • y = y * emb K F a := rfl
  refine ⟨fun h z => ?_, fun h => le_excess fun y r z l => le_of_forall_pos_le_add fun ε e => ?_⟩
  · obtain ⟨b, fill⟩ := exists_fill V z
    obtain ⟨a, r, e⟩ := exists_kernel (V - V * z * b)
    generalize a * _ = a at *
    rw [sub_mul, sub_eq_zero] at e
    have := h.trans (excess_le (y := x * emb K F (V * z)) (r := ‖a‖ / Λ) (by positivity) ((Rk_span_le_norm (x := x * emb K F V) (a := a) (Submodule.mem_sup_right <|
      (mem_ideal (y := x * emb K F (V * z))).2 ⟨emb K F (b * (1 - a)), by simpa [smul, mul_sub, mul_assoc] using congr(x * emb K F $e)⟩)).trans (by rw [mul_div_cancel₀ _ p.ne'])))
    field_simp at this; linarith
  · obtain ⟨a, small, m⟩ := exists_of_Rk_lt (r := Λ * (r + ε)) (l.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by gcongr; simpa)))
    rw [Submodule.span_empty, bot_sup_eq, smul] at m
    obtain ⟨w, e⟩ := m
    have k := h (1 - a)
    grw [show x * emb K F (V * (1 - a)) = y * w by simpa [mul_sub, mul_assoc] using e, rank_mul_le_left y] at k
    have := norm_add_le (V * (1 - a)) (V * a)
    grw [← mul_add, sub_add_cancel, mul_one, rank_mul_le_right V a] at this
    rw [div_le_iff₀ p]; linarith

theorem Seed.extends [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] [HasPoints K F] {C : Cells K F G} (h : Seed C) (j : K →ₒ R) : C.Extends j := by
  obtain ⟨F', _, _, φ, _, const, same⟩ := Powers.exists_extension F j
  have rich (t η) (p : 0 < η) : ∀ᶠ i in C.thin, ∀ z, (‖j (C.V t) * z‖ - η) * ‖C.p i‖ ≤ ‖C.V t‖ * ‖φ (C.e i) * emb R F' (j (C.V t) * z)‖ := by
    filter_upwards [h.rich t η p] with i k
    have μ := h.pos i
    obtain e | n := eq_or_ne (C.V t) 0
    · simp [e]; positivity
    have q := div_pos (norm_pos_iff.2 n) μ
    simp only [← le_div_iff₀ μ, mul_div_right_comm ‖C.V t‖] at k ⊢
    rwa [← le_excess_iff q, ← const, ← map_mul, ← Set.image_singleton, same _ (Set.finite_singleton _) _ q, OpHom.rank_map, le_excess_iff q]
  refine ⟨F', _, inferInstance, inferInstance, φ, const, h.symmetric.map const fun {z c} _ k => le_of_forall_pos_le_add fun η p => ?_,
    fun t η p => by simpa only [OpHom.rank_map] using rich t η p⟩
  obtain ⟨t, e⟩ := h.full
  obtain ⟨i, k, l⟩ := (k.and (rich t η p)).exists
  simp only [e, map_one, one_mul, OpField.norm_one] at l
  linarith [le_of_mul_le_mul_right ((l z).trans k) (h.pos i)]

end FormsAsCovers.Near.Diagonal
