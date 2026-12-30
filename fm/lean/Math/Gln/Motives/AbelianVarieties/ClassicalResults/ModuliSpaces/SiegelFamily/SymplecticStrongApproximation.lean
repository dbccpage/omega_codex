import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Matrix

namespace IntegralSymplecticStrongApproximation
variable {l R : Type} [Fintype l] [DecidableEq l] [CommRing R]

def form (x y : l ⊕ l → R) : R := x ⬝ᵥ J l R *ᵥ y

theorem form_eq (x y : l ⊕ l → R) : form x y = ∑ i, (x (.inr i) * y (.inl i) - x (.inl i) * y (.inr i)) := by
  have h : J l R *ᵥ y = Sum.elim (fun i => -y (.inr i)) fun i => y (.inl i) := by
    rw [J, fromBlocks_mulVec]
    ext (i | i) <;> simp [neg_mulVec]
  rw [form, h, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp; ring

theorem form_self (x : l ⊕ l → R) : form x x = 0 := by
  rw [form_eq]; exact Finset.sum_eq_zero fun i _ => by ring

theorem form_swap (x y : l ⊕ l → R) : form y x = -form x y := by
  rw [form_eq, form_eq, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem form_add_left (x y z : l ⊕ l → R) : form (x + y) z = form x z + form y z := add_dotProduct _ _ _

theorem form_sub_left (x y z : l ⊕ l → R) : form (x - y) z = form x z - form y z := sub_dotProduct _ _ _

theorem form_add_right (x y z : l ⊕ l → R) : form x (y + z) = form x y + form x z := by
  rw [form, mulVec_add, dotProduct_add]; rfl

theorem form_smul_left (c : R) (x y : l ⊕ l → R) : form (c • x) y = c * form x y := smul_dotProduct _ _ _

theorem form_smul_right (c : R) (x y : l ⊕ l → R) : form x (c • y) = c * form x y := by
  rw [form_swap, form_smul_left, form_swap y x]; ring

theorem form_single (a b : l ⊕ l) : form (Pi.single a (1 : R)) (Pi.single b 1) = J l R a b := by
  simp [form]

theorem form_mulVec (A : Matrix (l ⊕ l) (l ⊕ l) R) (x y : l ⊕ l → R) :
    form (A *ᵥ x) (A *ᵥ y) = x ⬝ᵥ (Aᵀ * J l R * A) *ᵥ y := by
  rw [form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

theorem mem_iff_form {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A ∈ symplecticGroup l R ↔ ∀ x y, form (A *ᵥ x) (A *ᵥ y) = form x y := by
  rw [SymplecticGroup.mem_iff']
  refine ⟨fun h x y => by rw [form_mulVec, h, form], fun h => ?_⟩
  ext a b
  have := h (Pi.single a 1) (Pi.single b 1)
  rw [form_mulVec, form_single] at this
  rw [← this]
  generalize Aᵀ * J l R * A = B
  simp

def symplecticTransvection₂ (v : l ⊕ l → R) (c : R) : Matrix (l ⊕ l) (l ⊕ l) R := 1 + of fun a b => c * v a * (v ᵥ* J l R) b

theorem symplecticTransvection₂_mulVec (v : l ⊕ l → R) (c : R) (x : l ⊕ l → R) : symplecticTransvection₂ v c *ᵥ x = x + (c * form v x) • v := by
  rw [symplecticTransvection₂, add_mulVec, one_mulVec, form, dotProduct_mulVec]
  generalize v ᵥ* J l R = u
  congr 1
  ext a
  simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem symplecticTransvection₂_mem (v : l ⊕ l → R) (c : R) : symplecticTransvection₂ v c ∈ symplecticGroup l R := by
  refine mem_iff_form.2 fun x y => ?_
  simp only [symplecticTransvection₂_mulVec, form_add_left, form_add_right, form_smul_left, form_smul_right, form_self]
  rw [form_swap v x]; ring

theorem symplecticTransvection₂_map {S : Type} [CommRing S] (φ : R →+* S) (v : l ⊕ l → R) (c : R) :
    (symplecticTransvection₂ v c).map φ = symplecticTransvection₂ (φ ∘ v) (φ c) := by
  have hJ (a b) : φ (J l R a b) = J l S a b := by
    rcases a with a | a <;> rcases b with b | b <;> simp [J, one_apply, apply_ite φ]
  ext a b
  simp only [symplecticTransvection₂, map_apply, Matrix.add_apply, of_apply, map_add, map_mul, vecMul, dotProduct, map_sum, hJ,
    Function.comp_apply, one_apply, apply_ite φ, map_one, map_zero]

section
variable {H : Submonoid (Matrix (l ⊕ l) (l ⊕ l) R)} (hH : ∀ v c, symplecticTransvection₂ v c ∈ H)
include hH

theorem move {x y : l ⊕ l → R} (h : IsUnit (form x y)) :
    ∃ t ∈ H, t *ᵥ x = y ∧ ∀ u, form x u = form y u → t *ᵥ u = u := by
  obtain ⟨c, hc⟩ := h.exists_left_inv
  refine ⟨_, hH (x - y) (-c), ?_, fun u hu => ?_⟩
  · rw [symplecticTransvection₂_mulVec, form_sub_left, form_self, form_swap x y, zero_sub, neg_neg, neg_mul, hc]; simp
  · rw [symplecticTransvection₂_mulVec, form_sub_left, hu]; simp

theorem move_two {x y z : l ⊕ l → R} (h : IsUnit (form x z)) (h' : IsUnit (form z y)) :
    ∃ t ∈ H, t *ᵥ x = y ∧ ∀ u, form x u = form z u → form z u = form y u → t *ᵥ u = u := by
  obtain ⟨t, ht, h1, h2⟩ := move hH h
  obtain ⟨t', ht', h1', h2'⟩ := move hH h'
  exact ⟨t' * t, H.mul_mem ht' ht, by rw [← mulVec_mulVec, h1, h1'],
    fun u hu hu' => by rw [← mulVec_mulVec, h2 u hu, h2' u hu']⟩

variable [IsLocalRing R]

omit hH in
theorem unit_add {a b : R} (ha : ¬IsUnit a) (hb : IsUnit b) : IsUnit (a + b) := by
  have : IsUnit (a + b + -a) := by simpa using hb
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add this).resolve_right (by simpa using ha)

theorem move_first {x x' e f : l ⊕ l → R} (h : IsUnit (form x x')) (h' : IsUnit (form f e)) :
    ∃ t ∈ H, t *ᵥ x = e ∧ ∀ u, form x u = 0 → form x' u = 0 → form e u = 0 → form f u = 0 → t *ᵥ u = u := by
  by_cases h1 : IsUnit (form x' e)
  · obtain ⟨t, ht, a, b⟩ := move_two hH h h1
    exact ⟨t, ht, a, fun u p q r _ => b u (by rw [p, q]) (by rw [q, r])⟩
  by_cases h2 : IsUnit (form x f)
  · obtain ⟨t, ht, a, b⟩ := move_two hH h2 h'
    exact ⟨t, ht, a, fun u p _ r s => b u (by rw [p, s]) (by rw [s, r])⟩
  obtain ⟨t, ht, a, b⟩ := move_two hH (x := x) (y := e) (z := x' + f)
    (by rw [form_add_right, add_comm]; exact unit_add h2 h) (by rw [form_add_left]; exact unit_add h1 h')
  exact ⟨t, ht, a, fun u p q r s => b u (by rw [form_add_left, p, q, s, add_zero]) (by rw [form_add_left, q, r, s, add_zero])⟩

theorem move_second {y e f : l ⊕ l → R} (h : IsUnit (form y e)) (h' : IsUnit (form e f)) :
    ∃ t ∈ H, t *ᵥ y = f ∧ ∀ u, form y u = form f u → form e u = 0 → t *ᵥ u = u := by
  by_cases h1 : IsUnit (form y f)
  · obtain ⟨t, ht, a, b⟩ := move hH h1
    exact ⟨t, ht, a, fun u p _ => b u p⟩
  obtain ⟨t, ht, a, b⟩ := move_two hH (x := y) (y := f) (z := y + e)
    (by rwa [form_add_right, form_self, zero_add]) (by rw [form_add_left]; exact unit_add h1 h')
  exact ⟨t, ht, a, fun u p q => b u (by rw [form_add_left, q, add_zero]) (by rw [form_add_left, p, q, add_zero])⟩

theorem step (hle : H ≤ symplecticGroup l R) {s : Matrix (l ⊕ l) (l ⊕ l) R} (hs : s ∈ symplecticGroup l R)
    {e f : l ⊕ l → R} (h : IsUnit (form f e)) : ∃ t ∈ H, (t * s) *ᵥ e = e ∧ (t * s) *ᵥ f = f ∧
      ∀ u, s *ᵥ u = u → form e u = 0 → form f u = 0 → (t * s) *ᵥ u = u := by
  have h' : IsUnit (form e f) := by rw [form_swap]; exact h.neg
  have hs' := mem_iff_form.1 hs
  obtain ⟨t, ht, a, b⟩ := move_first hH (x := s *ᵥ e) (x' := s *ᵥ f) (by rwa [hs']) h
  have hts := mem_iff_form.1 (Submonoid.mul_mem _ (hle ht) hs)
  rw [mulVec_mulVec] at a
  have key (u) (hu : (t * s) *ᵥ u = u) : form ((t * s) *ᵥ f) u = form f u := by rw [← hts f u, hu]
  obtain ⟨t', ht', a', b'⟩ := move_second hH (y := (t * s) *ᵥ f) (by rwa [key e a]) h'
  refine ⟨t' * t, H.mul_mem ht' ht, ?_, ?_, fun u hu p q => ?_⟩
  · rw [mul_assoc, ← mulVec_mulVec, a]; exact b' e (key e a) (form_self e)
  · rw [mul_assoc, ← mulVec_mulVec, a']
  · have hu' : (t * s) *ᵥ u = u := by
      rw [← mulVec_mulVec, hu]
      exact b u (by rw [← p, ← hs' e u, hu]) (by rw [← q, ← hs' f u, hu]) p q
    rw [mul_assoc, ← mulVec_mulVec, hu']; exact b' u (key u hu') p

theorem fix (hle : H ≤ symplecticGroup l R) {s : Matrix (l ⊕ l) (l ⊕ l) R} (hs : s ∈ symplecticGroup l R) (K : Finset l) :
    ∃ t ∈ H, ∀ i ∈ K, (t * s) *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 ∧
      (t * s) *ᵥ Pi.single (.inr i) 1 = Pi.single (.inr i) 1 := by
  induction K using Finset.induction_on with
  | empty => exact ⟨1, H.one_mem, fun i hi => absurd hi (by simp)⟩
  | insert k K hk ih =>
    obtain ⟨t, ht, h⟩ := ih
    obtain ⟨t', ht', a, b, c⟩ := step hH hle (Submonoid.mul_mem _ (hle ht) hs) (e := Pi.single (.inl k) 1)
      (f := Pi.single (.inr k) 1) (by rw [form_single]; simp [J])
    refine ⟨t' * t, H.mul_mem ht' ht, fun i hi => ?_⟩
    rw [mul_assoc]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨a, b⟩
    · have hne : k ≠ i := fun e => hk (e ▸ hi)
      exact ⟨c _ (h i hi).1 (by rw [form_single]; simp [J]) (by rw [form_single]; simp [J, hne]),
        c _ (h i hi).2 (by rw [form_single]; simp [J, hne]) (by rw [form_single]; simp [J])⟩

theorem symplecticGroup_le : symplecticGroup l R ≤ H := by
  intro s hs
  obtain ⟨t, ht, h⟩ := fix (H := H ⊓ symplecticGroup l R) (fun v c => ⟨hH v c, symplecticTransvection₂_mem v c⟩) inf_le_right
    ((⟨s, hs⟩ : symplecticGroup l R)⁻¹).2 Finset.univ
  have h1 : t * ((⟨s, hs⟩ : symplecticGroup l R)⁻¹).1 = 1 := by
    generalize t * ((⟨s, hs⟩ : symplecticGroup l R)⁻¹).1 = B at h
    ext a b
    have : B *ᵥ Pi.single b 1 = Pi.single b 1 := by
      rcases b with b | b
      exacts [(h b (Finset.mem_univ _)).1, (h b (Finset.mem_univ _)).2]
    simpa [one_apply, Pi.single_apply] using congrFun this a
  have h2 : ((⟨s, hs⟩ : symplecticGroup l R)⁻¹).1 * s = 1 :=
    congrArg Subtype.val (inv_mul_cancel (⟨s, hs⟩ : symplecticGroup l R))
  have : t = s := by rw [← mul_one t, ← h2, ← mul_assoc, h1, one_mul]
  exact this ▸ ht.1
end

theorem exists_int [IsLocalRing R] {n : ℕ} (φ : R →+* ZMod n) {s : Matrix (l ⊕ l) (l ⊕ l) R} (hs : s ∈ symplecticGroup l R) :
    ∃ σ ∈ symplecticGroup l ℤ, σ.map (Int.castRingHom (ZMod n)) = s.map φ := by
  refine symplecticGroup_le (H := ((symplecticGroup l ℤ).map (Int.castRingHom (ZMod n)).mapMatrix).comap φ.mapMatrix)
    (fun v c => ?_) hs
  choose f hf using ZMod.intCast_surjective (n := n)
  refine ⟨symplecticTransvection₂ (fun a => f (φ (v a))) (f (φ c)), symplecticTransvection₂_mem _ _, ?_⟩
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, symplecticTransvection₂_map, symplecticTransvection₂_map]
  congr 1
  · ext a; exact hf _
  · exact hf _
end IntegralSymplecticStrongApproximation

theorem symplecticStrongApproximation_holds : SymplecticStrongApproximation := by
  intro ℓ g j _ s hs
  obtain ⟨σ, hσ, h⟩ := IntegralSymplecticStrongApproximation.exists_int (PadicInt.toZModPow j) hs
  have key (a b) : ∃ w : ℤ_[ℓ], w * ℓ ^ j = σ a b - s a b := by
    rw [← Ideal.mem_span_singleton', ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero]
    exact congrFun (congrFun h a) b
  choose w hw using key
  refine ⟨σ, hσ, of w, ?_⟩
  ext a b
  change (σ a b : ℤ_[ℓ]) = s a b + ℓ ^ j • w a b
  rw [nsmul_eq_mul, Nat.cast_pow, mul_comm, hw]; ring

end AbelianMotives.ClassicalResults₂.SiegelFamily
