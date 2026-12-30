import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix Polynomial

namespace ADecompose

section
variable {G k : Type} [Field k] {n m : ℕ}

theorem semisimple_of_embeds {r : G → GL (Fin n) k} {t : G → GL (Fin m) k} (hr : Semisimple r) (h : Embeds t r) : Semisimple t := by
  obtain ⟨j, hj, hc⟩ := h
  intro V hV
  obtain ⟨W, hW, hVW⟩ := hr (V.map j) (by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, hV g x hx, hc g x⟩)
  refine ⟨W.comap j, fun g x hx => ?_, ?_, ?_⟩
  · rw [Submodule.mem_comap, hc]
    exact hW g _ hx
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    apply hj
    rw [map_zero]
    exact Submodule.disjoint_def.1 hVW.disjoint _ ⟨x, hx, rfl⟩ hx'
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have : j x ∈ V.map j ⊔ W := by rw [hVW.sup_eq_top]; trivial
    obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, h⟩ := Submodule.mem_sup.1 this
    refine Submodule.mem_sup.2 ⟨v, hv, x - v, ?_, by abel⟩
    rw [Submodule.mem_comap, map_sub, ← h, add_sub_cancel_left]
    exact hw

theorem semisimple_of_irreducible {r : G → GL (Fin n) k} (hr : Irreducible r) : Semisimple r := by
  intro V hV
  rcases hr.2 V hV with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g x hx => by rw [(Submodule.mem_bot k).1 hx, mulVec_zero]; exact Submodule.zero_mem _, isCompl_top_bot⟩
end

variable {G k : Type} [Group G] [TopologicalSpace G] [Field k] [TopologicalSpace k] [IsTopologicalRing k] {n m : ℕ}

theorem exists_continuous (r : G →ₜ* GL (Fin n) k) (U : G →* Matrix (Fin m) (Fin m) k) (P : Matrix (Fin m) (Fin n) k) (Q : Matrix (Fin n) (Fin m) k)
    (h : ∀ g, U g = P * (r g).val * Q) : ∃ s : G →ₜ* GL (Fin m) k, ∀ g, (s g).val = U g := by
  refine ⟨⟨U.toHomUnits, ?_⟩, fun _ => rfl⟩
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ U.toHomUnits) = fun g => P * (r g).val * Q := funext h
    change Continuous (Units.val ∘ U.toHomUnits)
    rw [this]
    exact (continuous_const.matrix_mul (Units.continuous_val.comp r.continuous)).matrix_mul continuous_const
  · have : (fun g => ((U.toHomUnits g)⁻¹).val) = fun g => P * ((r g)⁻¹).val * Q := by
      funext g
      rw [← map_inv, ← map_inv]
      exact h _
    change Continuous fun g => ((U.toHomUnits g)⁻¹).val
    rw [this]
    exact (continuous_const.matrix_mul (Units.continuous_coe_inv.comp r.continuous)).matrix_mul continuous_const

theorem exists_quotient (r : G →ₜ* GL (Fin n) k) (π : (Fin n → k) →ₗ[k] (Fin m → k)) (ι : (Fin m → k) →ₗ[k] (Fin n → k))
    (hι : ∀ y, π (ι y) = y) (hπ : ∀ g x, π x = 0 → π ((r g).val *ᵥ x) = 0) :
    ∃ s : G →ₜ* GL (Fin m) k, ∀ g x, π ((r g).val *ᵥ x) = (s g).val *ᵥ π x := by
  let u : G → Matrix (Fin m) (Fin m) k := fun g => LinearMap.toMatrix' π * (r g).val * LinearMap.toMatrix' ι
  have hu (g y) : u g *ᵥ y = π ((r g).val *ᵥ ι y) := by
    simp only [u, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  have hc (g x) : π ((r g).val *ᵥ x) = u g *ᵥ π x := by
    have := hπ g (x - ι (π x)) (by rw [map_sub, hι, sub_self])
    rw [mulVec_sub, map_sub, sub_eq_zero] at this
    rw [hu, this]
  have ext {A B : Matrix (Fin m) (Fin m) k} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
    Matrix.toLin'.injective (LinearMap.ext h)
  let U : G →* Matrix (Fin m) (Fin m) k :=
    { toFun := u
      map_one' := ext fun y => by rw [hu, map_one, Units.val_one, one_mulVec, one_mulVec, hι]
      map_mul' := fun g h => ext fun y => by
        rw [hu, map_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, hc, hu h] }
  obtain ⟨s, hs⟩ := exists_continuous r U _ _ fun _ => rfl
  exact ⟨s, fun g x => by rw [hs]; exact hc g x⟩

theorem exists_split (r : G →ₜ* GL (Fin n) k) {V W : Submodule k (Fin n → k)} (hV : Stable r V) (hW : Stable r W) (h : IsCompl V W) :
    ∃ (r₁ : G →ₜ* GL (Fin (Module.finrank k V)) k) (r₂ : G →ₜ* GL (Fin (Module.finrank k W)) k)
      (e : (Fin n → k) ≃ₗ[k] (Fin (Module.finrank k V) → k) × (Fin (Module.finrank k W) → k)),
      ∀ g x, e ((r g).val *ᵥ x) = ((r₁ g).val *ᵥ (e x).1, (r₂ g).val *ᵥ (e x).2) := by
  let e : (Fin n → k) ≃ₗ[k] (Fin (Module.finrank k V) → k) × (Fin (Module.finrank k W) → k) :=
    (Submodule.prodEquivOfIsCompl V W h).symm.trans ((Module.finBasis k V).equivFun.prodCongr (Module.finBasis k W).equivFun)
  have h₁ (x) : (e x).1 = 0 ↔ x ∈ W := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, map_eq_zero_iff _ (LinearEquiv.injective _),
      Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero]
  have h₂ (x) : (e x).2 = 0 ↔ x ∈ V := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, map_eq_zero_iff _ (LinearEquiv.injective _),
      Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]
  obtain ⟨r₁, hr₁⟩ := exists_quotient r (LinearMap.fst k _ _ ∘ₗ e.toLinearMap) (e.symm.toLinearMap ∘ₗ LinearMap.inl k _ _) (fun y => by simp)
    fun g x hx => (h₁ _).2 (hW g x ((h₁ x).1 hx))
  obtain ⟨r₂, hr₂⟩ := exists_quotient r (LinearMap.snd k _ _ ∘ₗ e.toLinearMap) (e.symm.toLinearMap ∘ₗ LinearMap.inr k _ _) (fun y => by simp)
    fun g x hx => (h₂ _).2 (hV g x ((h₂ x).1 hx))
  exact ⟨r₁, r₂, e, fun g x => Prod.ext (hr₁ g x) (hr₂ g x)⟩

theorem exists_sum (n : ℕ) : ∀ r : G →ₜ* GL (Fin n) k, Semisimple r → ∃ (I : Type) (_ : Fintype I) (d : I → ℕ) (s : ∀ i, G →ₜ* GL (Fin (d i)) k),
    (∀ i, Irreducible (s i)) ∧ IsBlockSum r fun i => s i := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r hr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Empty, inferInstance, fun _ => 0, fun _ => r, fun i => i.elim, LinearEquiv.ofSubsingleton _ _, fun _ _ i => i.elim⟩
  by_cases hi : Irreducible r
  · exact ⟨Unit, inferInstance, fun _ => n, fun _ => r, fun _ => hi, (LinearEquiv.funUnique Unit k (Fin n → k)).symm, fun _ _ _ => rfl⟩
  obtain ⟨V, hV, hb, ht⟩ : ∃ V, Stable r V ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by
    by_contra hc
    refine hi ⟨hn, fun V hV => ?_⟩
    by_contra h
    exact hc ⟨V, hV, fun h' => h (.inl h'), fun h' => h (.inr h')⟩
  obtain ⟨W, hW, h⟩ := hr V hV
  have hWt : W ≠ ⊤ := by
    rintro rfl
    exact hb (eq_bot_of_isCompl_top h)
  have lt {X : Submodule k (Fin n → k)} (hX : X ≠ ⊤) : Module.finrank k X < n := by simpa using Submodule.finrank_lt hX
  obtain ⟨r₁, r₂, e, he⟩ := exists_split r hV hW h
  obtain ⟨I₁, _, d₁, s₁, hs₁, j₁, hj₁⟩ := ih _ (lt ht) r₁ (semisimple_of_embeds hr ⟨e.symm.toLinearMap ∘ₗ LinearMap.inl k _ _,
    e.symm.injective.comp LinearMap.inl_injective, fun g x => e.injective (by simp [he])⟩)
  obtain ⟨I₂, _, d₂, s₂, hs₂, j₂, hj₂⟩ := ih _ (lt hWt) r₂ (semisimple_of_embeds hr ⟨e.symm.toLinearMap ∘ₗ LinearMap.inr k _ _,
    e.symm.injective.comp LinearMap.inr_injective, fun g x => e.injective (by simp [he])⟩)
  refine ⟨I₁ ⊕ I₂, inferInstance, Sum.elim d₁ d₂, fun i => Sum.rec (motive := fun i => G →ₜ* GL (Fin (Sum.elim d₁ d₂ i)) k) s₁ s₂ i, ?_,
    (e.trans (j₁.prodCongr j₂)).trans (LinearEquiv.sumPiEquivProdPi k I₁ I₂ fun i => Fin (Sum.elim d₁ d₂ i) → k).symm, ?_⟩
  · rintro (i | i)
    exacts [hs₁ i, hs₂ i]
  · rintro g x (i | i)
    · change j₁ (e ((r g).val *ᵥ x)).1 i = (s₁ i g).val *ᵥ j₁ (e x).1 i
      rw [he, hj₁]
    · change j₂ (e ((r g).val *ᵥ x)).2 i = (s₂ i g).val *ᵥ j₂ (e x).2 i
      rw [he, hj₂]

end ADecompose

theorem decompose : St_decompose := by
  intro G k _ _ _ _ _ n r hr
  refine ⟨?_, fun m t ht => ADecompose.semisimple_of_embeds hr ht⟩
  obtain ⟨I, _, d, s, hs, j, hj⟩ := ADecompose.exists_sum n r hr
  let e := (Fintype.equivFin I).symm
  exact ⟨Fintype.card I, fun a => d (e a), fun a => s (e a), fun a => hs _,
    j.trans (LinearEquiv.piCongrLeft k (fun i => Fin (d i) → k) e).symm, fun g x a => hj g x (e a)⟩

theorem semisimplify (h₁ : IntegralRep.St_series) (h₂ : IntegralRep.St_flag_charpoly) (h₃ : St_block_sum) : SemisimplificationExists := by
  intro G k _ _ _ _ _ n r
  obtain ⟨a, V, d, U, P, Q, h0, hl, h⟩ := h₁ G k n ((Units.coeHom _).comp r.toMonoidHom)
  choose s hs using fun i => ADecompose.exists_continuous r (U i) (P i) (Q i) (h i).2.1
  have hc (g) : (r g).val.charpoly = ∏ i, (s i g).val.charpoly := by
    simp only [hs]
    exact (h₂ k n a (r g).val V d (fun i => U i g) (fun i => (P i).mulVecLin) h0 hl fun i =>
      ⟨(h i).2.2.1 g, (h i).2.2.2.1, (h i).2.2.2.2.1 g, (h i).2.2.2.2.2⟩).1
  have hn : n = ∑ i, d i := by
    have := congrArg natDegree (hc 1)
    rw [natDegree_prod_of_monic _ _ fun i _ => charpoly_monic _] at this
    simpa using this
  subst hn
  obtain ⟨hex, hp⟩ := h₃ G k (Fin a) d
  obtain ⟨r', hr'⟩ := hex s
  obtain ⟨-, hss, -, hg⟩ := hp _ r' _ hr'
  refine ⟨r', hss fun i => ADecompose.semisimple_of_irreducible ⟨(h i).1.1, fun W hW => (h i).1.2 W fun g x hx => hs i g ▸ hW g x hx⟩,
    fun g => ⟨(hg g).1.trans (hc g).symm, fun h1 => (hg g).2.2.2 fun i => Units.ext ?_⟩⟩
  have e (x : G) : U i x = P i * (r x).val * Q i := (h i).2.1 x
  rw [hs, Units.val_one, ← map_one (U i), e, e, h1, map_one]

end MainClauses.AbelianCuspForms
