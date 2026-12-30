import Mathlib

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Module

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def rankOneEndomorphism (B : LinearMap.BilinForm K V) : V →ₗ[K] V →ₗ[K] End K V :=
  LinearMap.mk₂ K (fun u w => (B w).smulRight u) (by intros; ext; simp) (by intros; ext; simp [smul_smul, mul_comm])
    (by intros; ext; simp [add_smul]) (by intros; ext; simp [smul_smul])

omit [CharZero K] [FiniteDimensional K V] in
theorem dyad_apply_eq_smul (B : LinearMap.BilinForm K V) (u w z : V) : rankOneEndomorphism B u w z = B w z • u := rfl

theorem eq_top_of_transvections {B : LinearMap.BilinForm K V} (alt : B.IsAlt) (nd : B.Nondegenerate)
    (dim : 2 < finrank K V) {W : Submodule K (End K V)}
    (hW : ∀ v, ∃ c : K, c ≠ 0 ∧ ∀ X ∈ W, (1 + c • rankOneEndomorphism B v v) * X * (1 - c • rankOneEndomorphism B v v) ∈ W ∧
      (1 - c • rankOneEndomorphism B v v) * X * (1 + c • rankOneEndomorphism B v v) ∈ W)
    {F : End K V} {q : K} (hF : F ∈ W) (sim : ∀ u w, B (F u) (F w) = q * B u w) (tr : LinearMap.trace K V F ≠ 0)
    (deg : ∀ a b : K, F * F ≠ a • F + b • 1) : W = ⊤ := by
  have anti (u w) : B u w = -B w u := (alt.neg_eq w u).symm
  have sep {u w : V} (h : ∀ z, B u z = B w z) : u = w := sub_eq_zero.1 (nd.1 _ fun z => by simp [h])
  obtain ⟨G, hG⟩ : ∃ G : End K V, ∀ u w, B (G u) w = B u (F w) :=
    ⟨_, B.isAdjointPairLeftAdjointOfNondegenerate nd F⟩
  have GF (u) : G (F u) = q • u := sep fun z => by simp [hG, sim]
  have lie (v) {X} (h : X ∈ W) : rankOneEndomorphism B v v * X - X * rankOneEndomorphism B v v ∈ W := by
    obtain ⟨c, c0, k⟩ := hW v
    refine (W.smul_mem_iff (mul_ne_zero two_ne_zero c0)).1 ?_
    convert W.sub_mem (k X h).1 (k X h).2 using 1
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have sq (v) : B v (F v) • rankOneEndomorphism B v v ∈ W := by
    obtain ⟨c, c0, k⟩ := hW v
    have e : B v (F v) • rankOneEndomorphism B v v = rankOneEndomorphism B v v * F * rankOneEndomorphism B v v := by
      ext; simp [dyad_apply_eq_smul, smul_smul, mul_comm]
    refine (W.smul_mem_iff (mul_ne_zero two_ne_zero (mul_ne_zero c0 c0))).1 ?_
    convert W.sub_mem (W.add_mem hF hF) (W.add_mem (k F hF).1 (k F hF).2) using 1
    simp only [e, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨v₀, h₀⟩ : ∃ v, B v (F v) ≠ 0 := by
    by_contra! h
    have e (u) : F u = G u := sep fun z => by
      have := h (u + z)
      simp only [map_add, LinearMap.add_apply, h] at this
      rw [hG, anti]
      linear_combination -this
    exact deg 0 q (by ext u; simp [e (F u), GF])
  have diag (v) : rankOneEndomorphism B v v ∈ W := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
    rw [Submodule.mem_dualAnnihilator] at hl
    have k (t : K) := hl _ (sq (v + t • v₀))
    have z : l (rankOneEndomorphism B v₀ v₀) = 0 := hl _ ((W.smul_mem_iff h₀).1 (sq v₀))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, z] at k
    have m : l (rankOneEndomorphism B v v₀) + l (rankOneEndomorphism B v₀ v) = 0 := mul_left_cancel₀ h₀ <| by
      linear_combination (k 2 - 3 * k 1 + 3 * k 0 - k (-1)) / 6
    refine mul_left_cancel₀ h₀ ?_
    linear_combination (k 1 + k (-1) - 2 * k 0) / 2 - (B v (F v₀) + B v₀ (F v)) * m
  have swap {u w} (h : rankOneEndomorphism B u w ∈ W) : rankOneEndomorphism B w u ∈ W := by
    convert W.sub_mem (diag (u + w)) (W.add_mem h (W.add_mem (diag u) (diag w))) using 1
    simp only [map_add, LinearMap.add_apply]
    abel
  let P (v : V) := ∀ u, B u v = 0 → rankOneEndomorphism B v u ∈ W
  have key {v w} (h : rankOneEndomorphism B v w ∈ W) (ind : w ∉ K ∙ v) : P v := by
    obtain ⟨l, lw, lv⟩ := Submodule.exists_le_ker_of_notMem ind
    obtain ⟨z, rfl⟩ := (B.toDual nd).surjective l
    have zv : B z v = 0 := lv (Submodule.mem_span_singleton_self v)
    have zw : B z w ≠ 0 := lw
    have k {u} (a : B u v = 0) (b : B u w ≠ 0) : rankOneEndomorphism B v u ∈ W := by
      refine (W.smul_mem_iff b).1 ?_
      convert lie u h using 1
      ext; simp [dyad_apply_eq_smul, a, anti w u, smul_smul, mul_comm]
    intro u a
    by_cases b : B u w = 0
    · simpa using W.sub_mem (k (u := u + z) (by simp [a, zv]) (by simpa [b] using zw)) (k zv zw)
    · exact k a b
  have step {v u} (v0 : v ≠ 0) (h : P v) (a : B u v = 0) : P u := by
    by_cases m : v ∈ K ∙ u
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
      exact fun z hz => (W.smul_mem_iff (left_ne_zero_of_smul v0)).1 (by simpa using h z (by simp [hz]))
    · exact key (swap (h u a)) m
  obtain ⟨v, hv⟩ : ∃ v, (F + G) v ∉ K ∙ v := by
    by_contra! h
    obtain ⟨a, ha⟩ := (F + G).exists_eq_smul_id_of_forall_notLinearIndependent fun v li => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h v)
      simpa using (LinearIndependent.pair_iff.1 li c (-1) (by rw [hc]; module)).2
    refine deg a (-q) (LinearMap.ext fun u => ?_)
    have := LinearMap.congr_fun ha (F u)
    simp only [LinearMap.add_apply, GF, LinearMap.smul_apply, End.one_apply, End.mul_apply] at this ⊢
    rw [← this]
    module
  have v0 : v ≠ 0 := by rintro rfl; simp at hv
  have Pv : P v := by
    refine key ?_ hv
    convert W.add_mem (lie v hF) (W.sub_mem (diag (v + F v)) (W.add_mem (diag v) (diag (F v)))) using 1
    ext z
    simp only [dyad_apply_eq_smul, LinearMap.add_apply, LinearMap.sub_apply, End.mul_apply, map_add, map_smul, hG]
    module
  have all (u) : P u := by
    obtain ⟨z, hz, z0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := (B.flip v).prod (B u)) (by simpa using dim))
    exact step z0 (step v0 Pv (congrArg Prod.fst hz)) (congrArg Prod.snd hz)
  obtain ⟨f, hf⟩ : ∃ f, B f v = 1 := by
    obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one K v0
    obtain ⟨z, rfl⟩ := (B.toDual nd).surjective l
    exact ⟨z, hl⟩
  refine eq_top_iff.2 fun X _ => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  rw [Submodule.mem_dualAnnihilator] at hl
  have e₁ (u) : l (rankOneEndomorphism B v u) = B u v * l (rankOneEndomorphism B v f) := by
    simpa [sub_eq_zero] using hl _ (all v (u - B u v • f) (by simp [hf]))
  have e₂ (w u) (h : B u v ≠ 0) : l (rankOneEndomorphism B w u) = B u w * l (rankOneEndomorphism B v f) := mul_left_cancel₀ h <| by
    have := hl _ (all (B u v • w - B u w • v) u (by simp [mul_comm]))
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
    linear_combination this + B u w * e₁ u
  have e₃ (w u) : l (rankOneEndomorphism B w u) = B u w * l (rankOneEndomorphism B v f) := by
    by_cases h : B u v = 0
    · have := e₂ w (u + f) (by simp [h, hf])
      simp only [map_add, LinearMap.add_apply] at this
      linear_combination this - e₂ w f (by simp [hf])
    · exact e₂ w u h
  have e₄ (X : End K V) : l X = LinearMap.trace K V X * l (rankOneEndomorphism B v f) := by
    let b := finBasis K V
    have : X = ∑ i, rankOneEndomorphism B (X (b i)) ((B.toDual nd).symm (b.coord i)) := b.ext fun j => by
      simp [dyad_apply_eq_smul, Finsupp.single_apply]
    rw [this, map_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [e₃]; congr 1; exact (LinearMap.trace_smulRight _ _).symm
  rw [e₄, (mul_eq_zero.1 ((e₄ F).symm.trans (hl F hF))).resolve_left tr, mul_zero]

open Matrix in
theorem span_conjugates {ℓ g : ℕ} [Fact ℓ.Prime] (hg : 2 ≤ g) {W : Submodule ℚ_[ℓ] (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[ℓ])}
    (hW : ∀ s ∈ symplecticGroup (Fin g) ℤ_[ℓ], ∀ t, s * t = 1 → ∀ X ∈ W,
      s.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * X * t.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) ∈ W)
    {F} {q : ℚ_[ℓ]} (hF : F ∈ W) (sim : Fᵀ * J (Fin g) ℚ_[ℓ] * F = q • J (Fin g) ℚ_[ℓ]) (tr : F.trace ≠ 0)
    (deg : ∀ a b : ℚ_[ℓ], F * F ≠ a • F + b • 1) : W = ⊤ := by
  let B := toBilin' (J (Fin g) ℚ_[ℓ])
  let e := (toLinAlgEquiv' : Matrix (Fin g ⊕ Fin g) _ ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] _)
  have anti (u w) : B u w = -B w u := by
    rw [toBilin'_apply', toBilin'_apply', dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have alt : B.IsAlt := fun u => by linear_combination anti u u / 2
  have simil (A) (c : ℚ_[ℓ]) : Aᵀ * J (Fin g) ℚ_[ℓ] * A = c • J (Fin g) ℚ_[ℓ] ↔
      ∀ u w, B (e A u) (e A w) = c * B u w := by
    rw [← toBilin'.injective.eq_iff, ← toBilin'_comp, map_smul, LinearMap.ext_iff₂]
    rfl
  let φ := (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix (m := Fin g ⊕ Fin g)
  have inj : Function.Injective φ := map_injective Subtype.val_injective
  have conj (v) (c : ℚ_[ℓ]) (N) (h : e (φ N) = c • rankOneEndomorphism B v v) {X} (hX : e.symm X ∈ W) :
      e.symm ((1 + c • rankOneEndomorphism B v v) * X * (1 - c • rankOneEndomorphism B v v)) ∈ W := by
    have : φ (1 + N) * e.symm X * φ (1 - N) ∈ W := by
      refine hW _ (SymplecticGroup.mem_iff'.2 (inj ?_)) _ (inj (e.injective ?_)) _ hX
      · rw [map_mul, map_mul, show φ (J _ _) = J _ _ from map_J _ _]
        refine ((simil (φ (1 + N)) 1).2 fun u w => ?_).trans (one_smul _ _)
        simp only [map_add, map_one, h, LinearMap.add_apply, LinearMap.smul_apply, dyad_apply_eq_smul, map_smul, alt v,
          End.one_apply, smul_eq_mul, anti u v]
        ring
      · simp only [map_mul, map_add, map_sub, map_one, h]
        refine LinearMap.ext fun u => ?_
        simp [dyad_apply_eq_smul, alt v]
    simpa only [← h, map_mul, map_add, map_sub, map_one, AlgEquiv.symm_apply_apply] using this
  have := eq_top_of_transvections (W := W.comap e.symm.toLinearMap) (F := e F) alt
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (isUnit_det_J _ _).ne_zero) (by simp; omega)
    (fun v => ?_) (by simpa using hF) ((simil _ _).1 sim) ((trace_toLin'_eq F).trans_ne tr)
    fun a b h => deg a b (e.injective (by simpa using h))
  · exact eq_top_iff.2 fun X _ => by simpa using this.ge (Submodule.mem_top (x := e X))
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ])
    fun i : _ × _ => e.symm (rankOneEndomorphism B v v) i.1 i.2
  choose N hN using hc
  have h : e (φ (of fun i j => N (i, j))) = (c.1 : ℚ_[ℓ]) • rankOneEndomorphism B v v := by
    rw [← e.eq_symm_apply, map_smul]
    exact Matrix.ext fun i j => hN (i, j)
  refine ⟨c.1, PadicInt.coe_ne_zero.2 (nonZeroDivisors.coe_ne_zero c), fun X hX => ⟨conj v _ _ h hX, ?_⟩⟩
  have := conj v (-c.1) (-of fun i j => N (i, j)) (by rw [map_neg, map_neg, h]; module) hX
  refine (congrArg (e.symm · ∈ W) ?_).mp this
  congr 1
  · congr 1; module
  · module

end ShtukaTheory.Abelian.Reference
