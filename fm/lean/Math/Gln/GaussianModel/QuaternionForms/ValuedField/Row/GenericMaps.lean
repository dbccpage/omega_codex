import Gln.GaussianModel.QuaternionForms.ValuedField.Row.Reduction

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Valued.Generic Valued.Row

variable {E E' k K R : Type} [VField E] [VField E'] [NRing k] [OpField K] [NRing R] {β ι : Type*} [MulAction 𝔖 β] {z : β} {s s' r : ℝ} {n : ℕ}

variable (E) in
theorem VField.serves : (𝒪.ofConst E).Serves := fun g T x c f =>
  (CField.serves E g T (x ·) c f).imp fun _ h => ⟨h.1, h.2.1, fun n => 𝒪.ext (h.2.2 n)⟩

namespace IsGeneric

theorem point {c : k →ᵣ R} {A γ} (h : IsGeneric c A γ) (x : R →ᵣ 𝒪 E) {A' : Set E} (l : A' ⊆ (fun a => (x a : E)) '' A) :
    IsGeneric (𝒪.incl E) A' (x (c γ)) := h.transport (x.comp c) ((𝒪.incl E).comp x) (fun _ => rfl) l

theorem ofConst {A γ} (h : IsGeneric (Const.incl E).toNHom A γ) : IsGeneric (𝒪.incl E) A (𝒪.ofConst E γ) :=
  h.transport (𝒪.ofConst E) (.id E) (fun _ => rfl) (image_id A).ge

section
variable {γ : 𝒪 E} {a b e : E}

theorem within {A} (h : IsGeneric (𝒪.incl E) A γ) : Within 0 0 (γ : E) := 𝒪.isUnit_iff_within.1 (isUnit_red.1 (h.isUnit_map red))

theorem isRow (h : IsGeneric (𝒪.incl E) {a, b} γ) : IsRow a b (a + b * γ) := by
  obtain ⟨w, i, e⟩ : a + b * γ ∣ᵥ b := by
    obtain k | ⟨x, m, i, e⟩ := across_int (steady_pencil (d := 1) fun p m => ⟨_, _, by simp, (m.2 a (by simp)).symm, (m.2 b (by simp)).symm⟩) h
    · obtain ⟨w, e : b = (a + b * γ) * w⟩ := h.row.2
      exact ⟨w, k (w, γ * w - 1) (mem_pencil.2 ⟨w, by dsimp only; linear_combination (norm := noncomm_ring) -e, one_mul _⟩) (by simp), e⟩
    · obtain ⟨w, f, g⟩ := mem_pencil.1 m
      exact ⟨-x.1, by simpa, by linear_combination (norm := noncomm_ring) f - b * e - a * g⟩
  exact ⟨⟨1 - w * γ, le_v_sub (by simp) (v_mul_nonneg i γ.v_nonneg), by linear_combination (norm := noncomm_ring) -e * γ⟩, ⟨w, i, e⟩, 1, γ, by simp⟩

theorem column_int (h : IsGeneric (𝒪.incl E) {a, b} γ) : ∃ x y, 0 ≤ v x ∧ 0 ≤ v y ∧ a = x * (a + γ * b) ∧ b = y * (a + γ * b) := by
  obtain ⟨y, i, e⟩ : ∃ y, 0 ≤ v y ∧ b = y * (a + γ * b) := by
    obtain k | ⟨x, m, i, e⟩ := across_int (steady_column (a := a) (b := b) fun _ m => ⟨_, smul_eq_conj m (by simp), smul_eq_conj m (by simp)⟩) h
    · obtain ⟨_, y, -, e : b = y * (a + γ * b)⟩ := h.column
      obtain ⟨w, q, -, i, -⟩ := exists_quasi_int (a + γ * b)
      refine ⟨b * w, k (b * w, -(a * w)) (mem_pencil.2 ⟨w, by simp⟩) ?_, by linear_combination (norm := noncomm_ring) e * (1 - w * (a + γ * b)) - y * q⟩
      rw [← v_neg]; convert i using 2; dsimp only; noncomm_ring
    · obtain ⟨w, f, g⟩ := mem_pencil.1 m
      have : (a + γ * b) * -w = 1 := by linear_combination (norm := noncomm_ring) e - f - γ * g
      exact ⟨-x.1, by simpa, by rw [← g, ← mul_neg, mul_assoc, mul_eq_one_symm this, mul_one]⟩
  exact ⟨1 - γ * y, y, le_v_sub (by simp) (v_mul_nonneg γ.v_nonneg i), i, by linear_combination (norm := noncomm_ring) -γ * e, e⟩

theorem rks_idem_mul (h : IsGeneric (𝒪.incl E) {e, a} γ) (i : e * e = e) (p : 0 ≤ v e) (s : ℝ) : rks s (e * γ * a) = min ‖e‖ (rks s a) := by
  refine (le_min ((rks_le_rank ..).trans (mul_assoc e γ a ▸ rank_mul_le_left ..)) (rks_int_mul_le (v_mul_nonneg p γ.v_nonneg) ..)).antisymm ?_
  obtain ⟨b, S⟩ := exists_splits s a
  have := h.rank_mul_of_swaps (a := red (.mk e p)) (b := red (.mk _ S.left)) red <| by
    rintro ⟨g, _⟩ ⟨⟨θ, rfl⟩, m⟩
    obtain ⟨he, ha⟩ : θ.1 * e = g • e * θ.1 ∧ θ.1 * a = g • a * θ.1 := by simpa using m
    have o : (θ.1 : E) * θ⁻¹.1 = 1 := congr(𝒪.val $θ.mul_inv)
    refine ⟨⟨red θ.1, ?_⟩, red (θ⁻¹.1 * g • .mk _ S.left), ?_⟩ <;> simp only [← map_smul, ← map_mul]
    · congr 1; exact 𝒪.ext he.symm
    · refine red_eq_red.2 (le_antisymm ?_ (rks_nonneg ..))
      convert (rks_int_mul_le θ.1.v_nonneg 0 _).trans (rks_mul_le_of_right
        ((v_smul g b ▸ S.inv).trans (v_le_mul_left θ⁻¹.1.v_nonneg (g • b))) 0 (a - a * b * a)) using 1
      · congr 1; simp only [𝒪.coe_mul, 𝒪.coe_smul, 𝒪.coe_mk, smul_mul']
        generalize g • a = a' at ha; generalize g • b = b'
        obtain rfl : θ.1 * a * θ⁻¹.1 = a' := by rw [ha, mul_assoc, o, mul_one]
        linear_combination (norm := noncomm_ring) -(θ.1 : E) * a * b * mul_eq_one_symm o * a * θ⁻¹.1 * b'
      · simp [S.null]
  simp only [← map_mul, rank_red, 𝒪.coe_mul, 𝒪.coe_mk, rks_idem i le_rfl, rks_idem S.idem_left le_rfl, S.rank_left, ← mul_assoc] at this
  simpa only [this, zero_sub, neg_neg] using rks_mul_le_of_right S.inv 0 (e * γ * a)

theorem rks_mul_idem (h : IsGeneric (𝒪.incl E) {a, e} γ) (i : e * e = e) (p : 0 ≤ v e) (s : ℝ) : rks s (a * γ * e) = min ‖e‖ (rks s a) := by
  refine (le_min ((rks_le_rank ..).trans (rank_mul_le_right ..)) ((rks_mul_int_le p ..).trans (rks_mul_int_le γ.v_nonneg ..))).antisymm ?_
  obtain ⟨b, S⟩ := exists_splits s a
  have := h.rank_mul_of_swaps (b := red (.mk e p)) (a := red (.mk _ S.right)) red <| by
    rintro ⟨g, _⟩ ⟨⟨θ, rfl⟩, m⟩
    obtain ⟨ha, he⟩ : θ.1 * a = g • a * θ.1 ∧ θ.1 * e = g • e * θ.1 := by simpa using m
    refine ⟨⟨red (g • .mk _ S.right * θ.1), ?_⟩, red θ⁻¹.1, ?_⟩ <;> simp only [← map_smul, ← map_mul]
    · refine red_eq_red.2 (le_antisymm ?_ (rks_nonneg ..))
      convert rks_mul_le_of_left ((v_smul g b ▸ S.inv).trans (v_le_mul_right θ.1.v_nonneg (g • b))) 0 (a - a * b * a) using 1
      · congr 1; simp only [𝒪.coe_mul, 𝒪.coe_smul, 𝒪.coe_mk, smul_mul']
        generalize g • a = a' at ha; generalize g • b = b'
        linear_combination (norm := noncomm_ring) -b' * ha * (1 - b * a)
      · simp [S.null]
    · congr 1; exact θ.eq_mul_inv_iff_mul_eq.2 (𝒪.ext he.symm)
  simp only [← map_mul, rank_red, 𝒪.coe_mul, 𝒪.coe_mk, rks_idem i le_rfl, rks_idem S.idem_right le_rfl, S.rank_right] at this
  simpa only [← mul_assoc, this, zero_sub, neg_neg, min_comm] using rks_mul_le_of_left S.inv 0 (a * γ * e)

end

theorem isRow_point {c : k →ᵣ R} {a b γ} (h : IsGeneric c {a, b} γ) (x : R →ᵣ 𝒪 E) : IsRow (x a : E) (x b) (x (a + b * c γ)) := by
  simpa using (h.point x (image_pair ..).ge).isRow

end IsGeneric

theorem Valued.Row.exists_generic_pair {c : K →ᵣ R} (h : c.Serves) {a b : R} (p : a ⫫ z) (q : b ⫫ z) : ∃ γ, IsGeneric c {a, b} γ ∧ γ ⫫ z :=
  (p.prod q).exists_fresh (h.exists_generic (by simp)) fun _ e _ h => smul_of_fixed h (by simpa using e)

theorem NHom.Serves.exists_row {c : K →ᵣ R} (h : c.Serves) {a b : R} (p : a ⫫ z) (q : b ⫫ z) :
    ∃ γ : K, IsUnit γ ∧ γ ⫫ z ∧ ∀ (E : Type) [VField E] (x : R →ᵣ 𝒪 E), IsRow (x a : E) (x b) (x (a + b * c γ)) :=
  (exists_generic_pair h p q).imp fun _ h => ⟨h.1.isUnit, h.2, fun _ _ => h.1.isRow_point⟩

variable {a b c d d' : E}

theorem eventually_isRow (a b : E) : ∀ᶠ γ : Const E in generic (Const.incl E).toNHom, IsRow a b (a + b * γ) :=
  (eventually_generic (A := {a, b}) (by simp)).mono fun _ h => h.ofConst.isRow

theorem exists_isRow (a b : E) : ∃ d, IsRow a b d := ⟨_, (eventually_isRow a b).exists.choose_spec⟩

theorem exists_isRow_apart (p : a ⫫ z) (q : b ⫫ z) : ∃ γ : Const E, IsUnit γ ∧ γ ⫫ z ∧ IsRow a b (a + b * γ) :=
  (exists_generic_pair (CField.serves E) p q).imp fun _ h => ⟨h.1.isUnit, h.2, h.1.ofConst.isRow⟩

theorem exists_column_apart (p : a ⫫ z) (q : b ⫫ z) :
    ∃ γ : Const E, IsUnit γ ∧ γ ⫫ z ∧ ∃ x y, 0 ≤ v x ∧ 0 ≤ v y ∧ a = x * (a + γ * b) ∧ b = y * (a + γ * b) :=
  (exists_generic_pair (CField.serves E) p q).imp fun _ h => ⟨h.1.isUnit, h.2, h.1.ofConst.column_int⟩

theorem exists_row_family (S : Finset ι) (a : ι → E) : ∃ x : ι → E, (∀ i, x i ∈ consts E) ∧ ∀ j ∈ S, ∑ i ∈ S, a i * x i ∣ᵥ a j := by
  classical induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert j S m h =>
    obtain ⟨x, c, h⟩ := h
    obtain ⟨γ, r⟩ := (eventually_isRow (∑ i ∈ S, a i * x i) (a j)).exists
    refine ⟨update x j γ, (forall_update_iff x fun _ y => y ∈ consts E).2 (by simp [c]), ?_⟩
    rw [Finset.sum_insert m, update_self, add_comm, Finset.sum_congr rfl fun i o => by rw [update_of_ne (ne_of_mem_of_not_mem o m)]]
    exact (Finset.forall_mem_insert ..).2 ⟨r.right, fun i o => r.left.trans (h i o)⟩

end QuaternionForms
