import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix Polynomial
open scoped Classical

namespace ASums

section blocks
variable {I : Type} [Fintype I] {m : I → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

theorem det_blockDiagonal' {R : Type} [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) : (blockDiagonal' M).det = ∏ i, (M i).det := by
  let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have h : BlockTriangular (blockDiagonal' M) Sigma.fst := fun a b hab => by
    obtain ⟨a, x⟩ := a
    obtain ⟨b, y⟩ := b
    exact blockDiagonal'_apply_ne M x y (ne_of_gt hab)
  refine Eq.trans (by congr; exact Subsingleton.elim _ _) (h.det_fintype.trans (Finset.prod_congr rfl fun i _ => ?_))
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype (β := m) i).symm]
  congr 1
  ext a b
  exact blockDiagonal'_apply_eq M i a b

theorem charpoly_blockDiagonal' {R : Type} [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) :
    (blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  have h : charmatrix (blockDiagonal' M) = blockDiagonal' fun i => charmatrix (M i) := by
    ext ⟨a, x⟩ ⟨b, y⟩ : 2
    by_cases hab : a = b
    · subst hab
      simp [charmatrix_apply, diagonal_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ hab, charmatrix_apply_ne _ _ _ (fun h => hab (congrArg Sigma.fst h)),
        blockDiagonal'_apply_ne _ _ _ hab]
      simp
  rw [Matrix.charpoly, h, det_blockDiagonal']
  rfl

omit [∀ i, DecidableEq (m i)] in
theorem blockDiagonal'_mulVec {R : Type} [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) (x : (Σ i, m i) → R) (i : I) (a : m i) :
    (blockDiagonal' M *ᵥ x) ⟨i, a⟩ = (M i *ᵥ fun b => x ⟨i, b⟩) a := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [blockDiagonal'_apply_ne _ _ _ hj.symm]
  · simp
end blocks

theorem of_conj {k p q : Type} [Field k] [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (A : Matrix p p k) (B : Matrix q q k)
    (j : (p → k) ≃ₗ[k] (q → k)) (h : ∀ x, j (A *ᵥ x) = B *ᵥ j x) : A.charpoly = B.charpoly ∧ A.trace = B.trace ∧ (A = 1 ↔ B = 1) := by
  have e : j.conj (toLin' A) = toLin' B := by
    refine LinearMap.ext fun y => ?_
    simp [LinearEquiv.conj_apply, h]
  refine ⟨?_, ?_, ?_⟩
  · rw [← charpoly_toLin', ← charpoly_toLin', ← e, LinearEquiv.charpoly_conj]
  · rw [← trace_toLin'_eq, ← trace_toLin'_eq, ← e, LinearMap.trace_conj']
  · constructor
    · rintro rfl
      refine toLin'.injective (LinearMap.ext fun y => ?_)
      obtain ⟨x, rfl⟩ := j.surjective y
      simpa using (h x).symm
    · rintro rfl
      refine toLin'.injective (LinearMap.ext fun x => ?_)
      simpa using h x

section stable
variable {G k : Type} [Field k] {m n : ℕ} {t : G → GL (Fin m) k} {r : G → GL (Fin n) k}

theorem stable_comap (j : (Fin m → k) →ₗ[k] (Fin n → k)) (h : ∀ g x, j ((t g).val *ᵥ x) = (r g).val *ᵥ j x) {V : Submodule k (Fin n → k)}
    (hV : Stable r V) : Stable t (V.comap j) := fun g x hx => by
  rw [Submodule.mem_comap, h]
  exact hV g _ hx

theorem stable_map (j : (Fin m → k) →ₗ[k] (Fin n → k)) (h : ∀ g x, j ((t g).val *ᵥ x) = (r g).val *ᵥ j x) {V : Submodule k (Fin m → k)}
    (hV : Stable t V) : Stable r (V.map j) := by
  rintro g _ ⟨x, hx, rfl⟩
  exact ⟨_, hV g x hx, h g x⟩

theorem stable_sup {V W : Submodule k (Fin n → k)} (hV : Stable r V) (hW : Stable r W) : Stable r (V ⊔ W) := fun g x hx => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [mulVec_add]
  exact Submodule.add_mem_sup (hV g a ha) (hW g b hb)

theorem stable_bot : Stable r ⊥ := fun g x hx => by
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, mulVec_zero]

theorem stable_top : Stable r ⊤ := fun _ _ _ => trivial

theorem semisimple_of_sum {I : Type} {d : I → ℕ} {s : ∀ i, G → GL (Fin (d i)) k} (j : ∀ i, (Fin (d i) → k) →ₗ[k] (Fin n → k))
    (h : ∀ i g x, j i ((s i g).val *ᵥ x) = (r g).val *ᵥ j i x)
    (htop : ∀ U : Submodule k (Fin n → k), (∀ i x, j i x ∈ U) → U = ⊤) (hs : ∀ i, Semisimple (s i)) : Semisimple r := by
  intro V hV
  obtain ⟨W, ⟨hW, hVW⟩, hmax⟩ := WellFounded.has_min (wellFounded_gt (α := Submodule k (Fin n → k)))
    {W | Stable r W ∧ Disjoint V W} ⟨⊥, stable_bot, disjoint_bot_right⟩
  refine ⟨W, hW, hVW, codisjoint_iff.2 (htop _ fun i x => ?_)⟩
  obtain ⟨C, hC, hXC⟩ := hs i _ (stable_comap (j i) (h i) (stable_sup hV hW))
  have hd : Disjoint V (W ⊔ C.map (j i)) := by
    rw [Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨w, hw, _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv'
    have hc' : c ∈ (V ⊔ W).comap (j i) := by
      have : j i c = (w + j i c) - w := by abel
      rw [Submodule.mem_comap, this]
      exact sub_mem (Submodule.mem_sup_left hv) (Submodule.mem_sup_right hw)
    have c0 : c = 0 := Submodule.disjoint_def.1 hXC.disjoint c hc' hc
    subst c0
    rw [map_zero, add_zero] at hv ⊢
    exact Submodule.disjoint_def.1 hVW w hv hw
  have hle : W ⊔ C.map (j i) = W := by
    by_contra hne
    exact hmax _ ⟨stable_sup hW (stable_map (j i) (h i) hC), hd⟩ (lt_of_le_of_ne le_sup_left (Ne.symm hne))
  have hCX : C ≤ (V ⊔ W).comap (j i) := fun c hc =>
    Submodule.mem_sup_right (hle ▸ Submodule.mem_sup_right ⟨c, hc, rfl⟩)
  have hX : (V ⊔ W).comap (j i) = ⊤ := by
    rw [← hXC.sup_eq_top, sup_eq_left.2 hCX]
  exact (hX ▸ Submodule.mem_top : x ∈ (V ⊔ W).comap (j i))

theorem zero_or_injective (ht : Irreducible t) (j : (Fin m → k) →ₗ[k] (Fin n → k)) (h : ∀ g x, j ((t g).val *ᵥ x) = (r g).val *ᵥ j x) :
    j = 0 ∨ Function.Injective j := by
  rcases ht.2 _ (stable_comap j h stable_bot) with h0 | h0
  · exact Or.inr (LinearMap.ker_eq_bot.1 h0)
  · exact Or.inl (LinearMap.ker_eq_top.1 h0)

theorem ne_zero_of_injective (hm : 0 < m) {j : (Fin m → k) →ₗ[k] (Fin n → k)} (hj : Function.Injective j) : j ≠ 0 := by
  rintro rfl
  have := congrFun (@hj 1 0 rfl) ⟨0, hm⟩
  simp at this

theorem equivalent_symm (h : Equivalent t r) : Equivalent r t := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j.symm, fun g y => j.injective (by rw [hj, j.apply_symm_apply, j.apply_symm_apply])⟩
end stable

end ASums
open ASums

theorem embeds : St_embeds := by
  rintro G k k' _ _ f m n p t r s ⟨j, hj, h⟩
  refine ⟨?_, fun ⟨j', hj', h'⟩ => ⟨j' ∘ₗ j, hj'.comp hj, fun g x => by simp [h, h']⟩⟩
  obtain ⟨l, hl⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have h1 : LinearMap.toMatrix' l * LinearMap.toMatrix' j = 1 := by rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  have h2 (g : G) : LinearMap.toMatrix' j * (t g).val = (r g).val * LinearMap.toMatrix' j := by
    refine toLin'.injective (LinearMap.ext fun x => ?_)
    simp only [toLin'_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, h]
  refine ⟨toLin' ((LinearMap.toMatrix' j).map f), ?_, fun g x => ?_⟩
  · refine Function.LeftInverse.injective (g := fun y => (LinearMap.toMatrix' l).map f *ᵥ y) fun x => ?_
    simp only [toLin'_apply, mulVec_mulVec]
    rw [← Matrix.map_mul, h1, Matrix.map_one _ f.map_zero f.map_one, one_mulVec]
  · change (LinearMap.toMatrix' j).map f *ᵥ ((t g).val.map f *ᵥ x) = (r g).val.map f *ᵥ ((LinearMap.toMatrix' j).map f *ᵥ x)
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, h2]

theorem schur : St_schur := by
  intro G k _ m n t r
  refine ⟨?_, ?_, ?_⟩
  · rintro I _ d s ht ⟨j, hj, h⟩ ⟨e, he⟩
    by_contra hno
    refine ne_zero_of_injective ht.1 hj (LinearMap.ext fun x => e.injective (funext fun i => ?_))
    have hi (g x) : (LinearMap.proj i ∘ₗ e.toLinearMap ∘ₗ j) ((t g).val *ᵥ x) =
        (s i g).val *ᵥ (LinearMap.proj i ∘ₗ e.toLinearMap ∘ₗ j : _ →ₗ[k] _) x := by simp [h, he]
    rcases zero_or_injective ht _ hi with h0 | h0
    · simpa using LinearMap.congr_fun h0 x
    · exact absurd ⟨i, _, h0, hi⟩ hno
  · rintro ht hr ⟨j, hj, h⟩
    rcases hr.2 _ (stable_map j h stable_top) with h0 | h0
    · rw [Submodule.map_top, LinearMap.range_eq_bot] at h0
      exact absurd h0 (ne_zero_of_injective ht.1 hj)
    · rw [Submodule.map_top, LinearMap.range_eq_top] at h0
      exact ⟨LinearEquiv.ofBijective j ⟨hj, h0⟩, h⟩
  · intro hE
    obtain ⟨j, h⟩ := id hE
    have hmn : m = n := by simpa using j.finrank_eq
    refine ⟨hmn, equivalent_symm hE, fun ht => ⟨hmn ▸ ht.1, fun V hV => ?_⟩, fun g => ?_⟩
    · have hV' : V = (V.comap j.toLinearMap).map j.toLinearMap := (Submodule.map_comap_eq_of_surjective j.surjective V).symm
      rcases ht.2 _ (stable_comap j.toLinearMap h hV) with h0 | h0
      · exact Or.inl (by rw [hV', h0, Submodule.map_bot])
      · exact Or.inr (by rw [hV', h0, Submodule.map_top, LinearEquiv.range])
    · obtain ⟨h1, h2, h3⟩ := of_conj _ _ j (h g)
      exact ⟨h1, h2, fun h4 => Units.val_eq_one.1 (h3.1 (Units.val_eq_one.2 h4))⟩

theorem block_sum : St_block_sum := by
  intro G k I _ _ _ _ _ _ d
  refine ⟨fun s => ?_, ?_⟩
  · let e : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) := Fintype.equivOfCardEq (by simp)
    let F : (∀ i, Matrix (Fin (d i)) (Fin (d i)) k) →+* Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) k :=
      (reindexAlgEquiv k k e).toRingEquiv.toRingHom.comp (blockDiagonal'RingHom (fun i => Fin (d i)) k)
    have hF (M) : F M = (blockDiagonal' M).submatrix e.symm e.symm := rfl
    have cF : Continuous F := (continuous_id.matrix_blockDiagonal').matrix_submatrix e.symm e.symm
    let φ : G →* Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) k :=
      F.toMonoidHom.comp (MonoidHom.pi fun i => (Units.coeHom _).comp (s i).toMonoidHom)
    have hφ (g) : φ g = F fun i => (s i g).val := rfl
    refine ⟨⟨φ.toHomUnits, Units.continuous_iff.2 ⟨?_, ?_⟩⟩, ?_⟩
    · exact cF.comp (continuous_pi fun i => Units.continuous_val.comp (s i).continuous)
    · have : (fun g => ((φ.toHomUnits g)⁻¹).val) = fun g => F fun i => ((s i g)⁻¹).val := by
        funext g
        rw [← map_inv, MonoidHom.coe_toHomUnits, hφ]
        simp only [map_inv]
      exact this ▸ cF.comp (continuous_pi fun i => Units.continuous_coe_inv.comp (s i).continuous)
    · refine ⟨(LinearEquiv.funCongrLeft k k e).trans (LinearEquiv.piCurry k fun i (_ : Fin (d i)) => k), fun g x i => funext fun a => ?_⟩
      change ((blockDiagonal' fun i => (s i g).val).submatrix e.symm e.symm *ᵥ x) (e ⟨i, a⟩) = _
      rw [submatrix_mulVec_equiv, Function.comp_apply, e.symm_apply_apply, blockDiagonal'_mulVec]
      rfl
  · rintro n r s ⟨e, he⟩
    have hj (i g x) : (e.symm.toLinearMap ∘ₗ LinearMap.single k (fun i => Fin (d i) → k) i) ((s i g).val *ᵥ x) =
        (r g).val *ᵥ (e.symm.toLinearMap ∘ₗ LinearMap.single k (fun i => Fin (d i) → k) i) x := by
      refine e.injective (funext fun a => ?_)
      rw [he]
      by_cases ha : a = i
      · subst ha
        simp
      · simp [ha]
    refine ⟨by simpa [Module.finrank_pi_fintype] using e.finrank_eq, semisimple_of_sum _ hj fun U hU => ?_,
      fun i => ⟨_, e.symm.injective.comp (Pi.single_injective i), hj i⟩, fun g => ?_⟩
    · refine eq_top_iff.2 fun y _ => ?_
      rw [← e.symm_apply_apply y, ← Finset.univ_sum_single (e y), map_sum]
      exact sum_mem fun i _ => hU i _
    · obtain ⟨h1, h2, h3⟩ := of_conj (r g).val (blockDiagonal' fun i => (s i g).val)
        (e.trans (LinearEquiv.piCurry k fun i (_ : Fin (d i)) => k).symm) fun x => funext fun ⟨i, a⟩ => by
          rw [blockDiagonal'_mulVec]
          exact congrFun (he g x i) a
      refine ⟨h1.trans (charpoly_blockDiagonal' _), h2.trans (trace_blockDiagonal' _), ?_⟩
      rw [← Units.val_eq_one, h3, ← blockDiagonal'_one, blockDiagonal'_inj, funext_iff]
      simp only [Pi.one_apply, Units.val_eq_one]

end MainClauses.AbelianCuspForms
