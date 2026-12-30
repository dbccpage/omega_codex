import Gln.GaussianModel.QuaternionForms.ValuedField.GenericMaps.Subspaces

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Valued.Generic

variable {k k' R R' E K : Type} [NRing k] [NRing k'] [NRing R] [NRing R'] [OpField E] [OpField K] {c : k →ᵣ R} {A B : Set R} {γ : k}
  {β ι : Type*} [MulAction 𝔖 β] {z : β}

theorem subset_swapHull : A ⊆ swapHull c A := fun a m _ h => h.2 a m

theorem inverse_mem_swapHull {a : R} (h : a ∈ swapHull c A) : Ring.inverse a ∈ swapHull c A := by
  by_cases u : IsUnit a
  · obtain ⟨u, rfl⟩ := u
    intro p m
    have := congr(p.1 • u⁻¹.1 * $(h p m) * u⁻¹.1)
    rw [← mul_assoc _ (p.1 • u.1), ← smul_mul'] at this
    simpa [mul_assoc] using this.symm
  · simp [Ring.inverse_non_unit _ u]

theorem scalar_mem_swapHull {a : R} (h : ∀ g : 𝔖, g • a = a) : a ∈ swapHull c A := fun _ _ => by rw [h]; exact (Apart.of_fixed h).comm.symm

theorem isClosed_swapHull (c : k →ᵣ E) (A : Set E) : IsClosed (swapHull c A : Set E) := by
  change IsClosed {a | ∀ p ∈ swapsOf c A, c p.2 * a = p.1 • a * c p.2}
  simp only [ofPred_forall]
  exact isClosed_biInter fun _ _ => isClosed_eq (by fun_prop) (by fun_prop)

namespace IsGeneric

theorem of_hull (h : IsGeneric c A γ) (l : B ⊆ swapHull c A) : IsGeneric c B γ :=
  fun E _ j X f s => h E j X f fun p m => s p ⟨m.1, fun _ i => l i p m⟩

theorem mono (h : IsGeneric c A γ) (l : B ⊆ A) : IsGeneric c B γ := h.of_hull (l.trans subset_swapHull)

theorem transport (h : IsGeneric c A γ) (j : k →ᵣ k') (φ : R →ᵣ R') {c' : k' →ᵣ R'} (e : ∀ θ, c' (j θ) = φ (c θ)) {A' : Set R'} (l : A' ⊆ φ '' A) :
    IsGeneric c' A' (j γ) := fun E _ i X f s => h E (i.comp j) X f fun p m => s (p.1, j p.2) ⟨m.1.map j, fun _ o => by
  obtain ⟨a, n, rfl⟩ := l o
  simpa [e] using congr(φ $(m.2 a n))⟩

theorem map (h : IsGeneric c A γ) (φ : R →ᵣ R') : IsGeneric (φ.comp c) (φ '' A) γ := h.transport (.id k) φ (fun _ => rfl) .rfl

theorem of_map {φ : R →ᵣ R'} (i : Injective φ) (h : IsGeneric (φ.comp c) (φ '' A) γ) : IsGeneric c A γ :=
  fun E _ j X f s => h E j X f fun p m => s p ⟨m.1, fun a o => i (by simpa using m.2 _ ⟨a, o, rfl⟩)⟩

theorem smul (h : IsGeneric c A γ) (g : 𝔖) : IsGeneric c ((g • ·) '' A) (g • γ) := isGeneric_iff.2 fun E _ j X s => by
  let σ := RingHom.op (MulSemiringAction.toRingHom 𝔖 E g⁻¹)
  have : RingHomSurjective σ := ⟨fun x => ⟨.op (g • x.unop), by simp [σ]⟩⟩
  let φ : E × E →ₛₗ[σ] E × E := ⟨⟨(g⁻¹ • ·), smul_add _⟩, fun _ _ => Prod.ext (smul_mul' ..) (smul_mul' ..)⟩
  have mem x : x ∈ X.map φ ↔ g • x ∈ X := by simp [φ, inv_smul_eq_iff, -Prod.exists]
  have t : Steady c A j (X.map φ) := ⟨s.fg.map _, fun p m x i => (mem _).2 <| by
    simpa [twist, mul_smul] using s.mem (g * p.1 * g⁻¹, g • p.2)
      ⟨by simpa using m.1, forall_mem_image.2 fun a o => by simpa [mul_smul] using congr(g • $(m.2 a o))⟩ _ ((mem _).1 i)⟩
  refine (t.across h).imp (fun h u i => ?_) fun h w => ?_
  · simpa using congr(g • $(h (g⁻¹ • u) ((mem _).2 (by simpa using i))))
  · obtain ⟨x, i, e⟩ := h (g⁻¹ • w)
    exact ⟨_, (mem _).1 i, by simpa [smul_sub] using congr(g • $e)⟩

theorem neg (h : IsGeneric c A γ) : IsGeneric c A (-γ) := isGeneric_iff.2 fun E _ j X s => by
  let φ : E × E →ₗ[Eᵐᵒᵖ] E × E := .prodMap (-.id) .id
  have mem x : x ∈ X.map φ ↔ (-x.1, x.2) ∈ X := by simp [φ, Prod.ext_iff, neg_eq_iff_eq_neg]
  have t : Steady c A j (X.map φ) := ⟨s.fg.map _, fun p m x i => (mem _).2 (by simpa [twist] using s.mem p m _ ((mem _).1 i))⟩
  refine (t.across h).imp (fun h u i => neg_eq_zero.1 (h _ ((mem _).2 (by simpa using i)))) fun h w => ?_
  obtain ⟨x, i, e⟩ := h w
  exact ⟨_, (mem _).1 i, by simpa⟩

theorem inv (h : IsGeneric c A γ) {δ : k} (e : γ * δ = 1) : IsGeneric c A δ := isGeneric_iff.2 fun E _ j X s => by
  have e : j γ * j δ = 1 := by simpa using congr(j $e)
  let φ := (LinearEquiv.prodComm Eᵐᵒᵖ E E).toLinearMap
  have mem x : x ∈ X.map φ ↔ (x.2, x.1) ∈ X := Submodule.mem_map_equiv _
  have t : Steady c A j (X.map φ) := ⟨s.fg.map _, fun p m x i => (mem _).2 (s.mem p m _ ((mem _).1 i))⟩
  refine (t.across h).imp (fun h u i => ?_) fun h w => ?_
  · simpa [← mul_assoc, e] using congr(j γ * $(h (j δ * u) ((mem _).2 (by simpa [← mul_assoc, e]))))
  · obtain ⟨x, i, f⟩ := h (-j γ * w)
    exact ⟨_, (mem _).1 i, by dsimp only; linear_combination (norm := noncomm_ring) -j δ * f + mul_eq_one_symm e * (w - x.1)⟩

theorem isUnit_map (h : IsGeneric c A γ) (j : k →ᵣ E) : IsUnit (j γ) := by
  obtain ⟨y, e⟩ | ⟨y, e⟩ := ((steady_pencil (j := j) (a := 0) (b := 1) (d := 1) (by simp)).across h).pencil
  exacts [.of_mul_eq_one_right y (by simpa using e.symm), .of_mul_eq_one y (by simpa using e.symm)]

theorem isUnit {c : K →ᵣ R} {γ : K} (h : IsGeneric c A γ) : IsUnit γ := h.isUnit_map (.id K)

variable {j : k →ᵣ E} {a b d : E}

theorem rank_mul_of_swaps (h : IsGeneric c A γ) (j : k →ᵣ E)
    (s : ∀ p ∈ swapsOf c A, (∃ u, p.1 • a * j p.2 = u * a) ∧ ∃ u, p.1 • b = j p.2 * b * u) : ‖a * j γ * b‖ = min ‖a‖ ‖b‖ := by
  have t := steady_zero (fun p m => (s p m).1) fun p m => (s p m).2
  exact (le_min ((rank_mul_le_left ..).trans (rank_mul_le_left ..)) (rank_mul_le_right ..)).antisymm
    (by simpa using ((across_iff t.fg).1 (t.across h)).rank_mul)

theorem row_of_swaps (h : IsGeneric c A γ) (j : k →ᵣ E) (s : ∀ p ∈ swapsOf c A, ∃ u, p.1 • a * j p.2 = u * a ∧ p.1 • b * j p.2 = u * b) :
    a + b * j γ ∣ a ∧ a + b * j γ ∣ b := by
  have t : Steady c A j (pencil a b 1) := steady_pencil fun p m => (s p m).imp fun _ e => ⟨_, by simp, e⟩
  have : a + b * j γ ∣ b := by
    obtain ⟨y, e⟩ | e := (t.across h).pencil <;> rw [mul_one] at e
    exacts [(IsUnit.of_mul_eq_one_right y e.symm).dvd, e]
  exact ⟨by simpa using dvd_sub dvd_rfl (this.mul_right (j γ)), this⟩

theorem _root_.QuaternionForms.Valued.Generic.steady_column (s : ∀ p ∈ swapsOf c A, ∃ u, p.1 • a = j p.2 * a * u ∧ p.1 • b = j p.2 * b * u) :
    Steady c A j (pencil a 1 b) := steady_pencil fun p m => by
  obtain ⟨q, m, e⟩ := exists_inverse (j := j) m
  obtain ⟨u, ha, hb⟩ := s q m
  have f {a : E} (h : q.1 • a = j q.2 * a * u) : p.1 • a * p.1 • u = j p.2 * a := by
    rw [← smul_mul', ← twist_eq_iff]; exact (m.1.map j).mul_left_cancel (by rw [← (e a).1, h, mul_assoc])
  exact ⟨_, _, (f hb).symm, f ha, by simp⟩

theorem column_of_swaps (h : IsGeneric c A γ) (j : k →ᵣ E) (s : ∀ p ∈ swapsOf c A, ∃ u, p.1 • a = j p.2 * a * u ∧ p.1 • b = j p.2 * b * u) :
    ∃ x y, a = x * (a + j γ * b) ∧ b = y * (a + j γ * b) := by
  obtain ⟨y, e⟩ : ∃ y, b = y * (a + j γ * b) := by
    obtain e | ⟨y, e⟩ := ((steady_column s).across h).pencil <;> rw [one_mul] at e
    exacts [e, ⟨b * y, by rw [mul_assoc, mul_eq_one_symm e.symm, mul_one]⟩]
  exact ⟨1 - j γ * y, y, by linear_combination (norm := noncomm_ring) -j γ * e, e⟩

theorem _root_.QuaternionForms.Valued.Generic.smul_eq_conj {A : Set E} {p} (m : p ∈ swapsOf j A) (i : a ∈ A) : p.1 • a = j p.2 * a * Ring.inverse (j p.2) := by
  rw [m.2 a i, Ring.mul_inverse_cancel_right _ _ (m.1.map j)]

theorem rank_mul (h : IsGeneric j {a, b} γ) : ‖a * j γ * b‖ = min ‖a‖ ‖b‖ :=
  h.rank_mul_of_swaps j fun _ m => ⟨⟨_, (m.2 a (by simp)).symm⟩, _, smul_eq_conj m (by simp)⟩

theorem row (h : IsGeneric j {a, b} γ) : a + b * j γ ∣ a ∧ a + b * j γ ∣ b :=
  h.row_of_swaps j fun _ m => ⟨_, (m.2 a (by simp)).symm, (m.2 b (by simp)).symm⟩

theorem column (h : IsGeneric j {a, b} γ) : ∃ x y, a = x * (a + j γ * b) ∧ b = y * (a + j γ * b) :=
  h.column_of_swaps j fun _ m => ⟨_, smul_eq_conj m (by simp), smul_eq_conj m (by simp)⟩

theorem rank_le (h : IsGeneric j {a, b, d} γ) (δ : E) : ‖a + b * δ * d‖ ≤ ‖a + b * j γ * d‖ := by
  have t : Steady j {a, b, d} j (pencil a b d) := steady_pencil fun p m => ⟨_, _, m.2 d (by simp), (m.2 a (by simp)).symm, (m.2 b (by simp)).symm⟩
  obtain ⟨y, e⟩ | ⟨y, e⟩ := (t.across h).pencil
  · convert rank_mul_le_right (1 + b * (δ - j γ) * y) (a + b * j γ * d) using 2
    linear_combination (norm := noncomm_ring) b * (δ - j γ) * e
  · convert rank_mul_le_left (a + b * j γ * d) (1 + y * (δ - j γ) * d) using 2
    linear_combination (norm := noncomm_ring) e * (δ - j γ) * d

end IsGeneric

theorem eventually_generic_iff {P : k → Prop} : (∀ᶠ γ in generic c, P γ) ↔ ∃ A : Set R, A.Countable ∧ ∀ γ, IsGeneric c A γ → P γ :=
  (hasBasis_biInf_principal' (p := Set.Countable) (s := fun A => {γ | IsGeneric c A γ})
    (fun _ a _ b => ⟨_, a.union b, fun _ h => IsGeneric.mono h subset_union_left, fun _ h => IsGeneric.mono h subset_union_right⟩)
    ⟨∅, countable_empty⟩).eventually_iff

theorem eventually_generic (n : A.Countable) : ∀ᶠ γ in generic c, IsGeneric c A γ := eventually_generic_iff.2 ⟨A, n, fun _ => id⟩

instance generic.countableInter : CountableInterFilter (generic c) := ⟨fun S n h => by
  choose! A m e using fun s i => eventually_generic_iff.1 (h s i)
  exact eventually_generic_iff.2 ⟨_, n.biUnion m, fun γ h s i => e s i γ (h.mono (subset_biUnion_of_mem i))⟩⟩

end QuaternionForms
