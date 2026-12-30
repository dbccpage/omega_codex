import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Devissage
section

open ChangeOfWeight IsLocalRing
noncomputable section
namespace Classicality
namespace MonomialModuleTwist
theorem sep_zero {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (π : O) (hπ : π ∈ maximalIdeal O) (x : O)
    (h : ∀ r : ℕ, π ^ r ∣ x) : x = 0 := by
  have hI : Ideal.span {π} ≠ ⊤ := fun e =>
    (maximalIdeal.isMaximal O).ne_top (top_le_iff.1 (e ▸ Ideal.span_le.2 (by simpa using hπ)))
  have h0 := Ideal.iInf_pow_eq_bot_of_isLocalRing _ hI
  have hx : x ∈ ⨅ i : ℕ, Ideal.span {π} ^ i := Submodule.mem_iInf _ |>.2 fun r => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h r
  rw [h0] at hx
  exact hx

theorem monoTw {O Δ Mo B₀ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Monoid Δ] [CommRing B₀] {ϖ : B₀}
    {deg : Mo → ℕ} {C : ℕ} (𝔞 𝔞' : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (f : B₀ →+* O) (hϖ : f ϖ ∈ maximalIdeal O) {M M' : ProfiniteCoefficientModule O Δ}
    (lam : Δ → O) (hrel : ∀ δ j l, f (𝔞.a δ j l) = lam δ * f (𝔞'.a δ j l)) (m1 : IsMono 𝔞 f Set.univ M)
    (m2 : IsMono 𝔞' f Set.univ M') : ∃ Φ : M.X ≃ₗ[O] M'.X, (∀ δ v, Φ (M.act δ v) = lam δ • M'.act δ (Φ v)) ∧
      ∀ i, (M.F i).map (Φ : M.X →ₗ[O] M'.X) = M'.F i := by
  obtain ⟨e, hF, ha⟩ := m1
  obtain ⟨e', hF', ha'⟩ := m2
  let Φ := e.trans e'.symm
  have hΦ : ∀ v, e' (Φ v) = e v := fun v => e'.apply_symm_apply _
  refine ⟨Φ, fun δ v => ?_, fun i => ?_⟩
  · apply e'.injective
    funext j
    rw [hΦ, map_smul, Pi.smul_apply, smul_eq_mul]
    refine sub_eq_zero.1 (sep_zero (f ϖ) hϖ _ fun r => ?_)
    let T : Finset (Set.univ : Set Mo) := (𝔞.fin (deg j + C * r)).toFinset.subtype (· ∈ Set.univ)
    have hT : ∀ l : (Set.univ : Set Mo), deg l ≤ deg j + C * r → l ∈ T := fun l hl => by
      simp only [T, Finset.mem_subtype, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      exact hl
    have d1 := ha δ v j r T hT
    have d2 := ha' δ (Φ v) j r T hT
    simp only [hΦ] at d2
    have hS : ∑ l ∈ T, f (𝔞.a δ j l) * e v l = lam δ * ∑ l ∈ T, f (𝔞'.a δ j l) * e v l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hrel, mul_assoc]
    have : e (M.act δ v) j - lam δ * e' (M'.act δ (Φ v)) j =
        (e (M.act δ v) j - ∑ l ∈ T, f (𝔞.a δ j l) * e v l) - lam δ * (e' (M'.act δ (Φ v)) j - ∑ l ∈ T, f (𝔞'.a δ j l) * e v l) := by
      rw [hS]; ring
    rw [this]
    exact dvd_sub d1 (Dvd.dvd.mul_left d2 _)
  · ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hF' i _).2 fun j => by show e' (Φ v) j ∈ _; rw [hΦ]; exact (hF i v).1 hv j
    · intro hw
      refine ⟨Φ.symm w, (hF i _).2 fun j => ?_, by simp⟩
      have := (hF' i w).1 hw j
      rwa [← Φ.apply_symm_apply w, hΦ] at this
end MonomialModuleTwist
end Classicality
end
end
section

open ChangeOfWeight ChangeOfWeight.CochainCone Filter
noncomputable section
namespace Classicality
namespace MonomialModuleTwist
open CohomologyKillingQuotient KoszulNakayamaNullhomotopy
section cpx
variable {S : Type} [CommRing S]
def coneSc (C : NonnegCochainComplex S) (x y s : S) (h : s * x = y) : NonnegCochainMap (C.cone (mulC C x)) (C.cone (mulC C y)) where
  f j := LinearMap.prodMap LinearMap.id (s • LinearMap.id)
  comm j v := by
    obtain ⟨a, c⟩ := v
    show ((C.d j a, ofX C j (s • (x • a + shiftedDifferential C j c))) : (C.cone (mulC C y)).X (j + 1)) = (C.cone (mulC C y)).d j (a, s • c)
    rw [cone_d]
    refine Prod.ext rfl ?_
    show ofX C j (s • (x • a + shiftedDifferential C j c)) = ofX C j (y • a + shiftedDifferential C j (s • c))
    rw [smul_add, map_smul, ← h, mul_smul]

theorem kilZ_cone_unit_mul_iff (C : NonnegCochainComplex S) (u : Sˣ) (θ b : S) (j : ℕ) :
    SendsCocyclesToCoboundaries (C.cone (mulC C ((u : S) * θ))) j b ↔ SendsCocyclesToCoboundaries (C.cone (mulC C θ)) j b := by
  constructor
  · intro h
    refine SendsCocyclesToCoboundaries.retract (coneSc C θ _ u rfl) (coneSc C _ θ ((u⁻¹ : Sˣ) : S) (by rw [← mul_assoc, u.inv_mul, one_mul])) ?_ h
    intro j v
    obtain ⟨a, c⟩ := v
    refine Prod.ext rfl ?_
    show ((u⁻¹ : Sˣ) : S) • (u : S) • c = c
    rw [smul_smul, u.inv_mul, one_smul]
  · intro h
    refine SendsCocyclesToCoboundaries.retract (coneSc C _ θ ((u⁻¹ : Sˣ) : S) (by rw [← mul_assoc, u.inv_mul, one_mul])) (coneSc C θ _ u rfl) ?_ h
    intro j v
    obtain ⟨a, c⟩ := v
    refine Prod.ext rfl ?_
    show (u : S) • ((u⁻¹ : Sˣ) : S) • c = c
    rw [smul_smul, u.mul_inv, one_smul]
end cpx
section res
variable {S S' : Type} [CommRing S] [CommRing S']
theorem kilZ_cone_resC_iff (ρ : S' →+* S) (C : NonnegCochainComplex S) (θ b : S') (j : ℕ) :
    SendsCocyclesToCoboundaries ((complexRestrictScalars ρ C).cone (mulC _ θ)) j b ↔ SendsCocyclesToCoboundaries (C.cone (mulC C (ρ θ))) j (ρ b) := by
  cases j with
  | zero => exact Iff.rfl
  | succ k =>
    have key : ∀ (a' : C.X k) (c' : C.shX k) (a : C.X (k + 1)) (c : C.shX (k + 1)),
        ((complexRestrictScalars ρ C).cone (mulC _ θ)).d k (a', c') = b • ((a, c) : ((complexRestrictScalars ρ C).cone (mulC _ θ)).X (k + 1)) ↔
        (C.cone (mulC C (ρ θ))).d k (a', c') = ρ b • ((a, c) : (C.cone (mulC C (ρ θ))).X (k + 1)) := by
      intro a' c' a c
      have e1 : ((complexRestrictScalars ρ C).cone (mulC _ θ)).d k (a', c') = ((complexRestrictScalars ρ C).d k a', ofX (complexRestrictScalars ρ C) k (θ • @id ((complexRestrictScalars ρ C).X k) a' + shiftedDifferential (complexRestrictScalars ρ C) k c')) :=
        cone_d _ _ _ _ _
      rw [e1, cone_d]
      cases k <;> exact Iff.rfl
    constructor
    · rintro h ⟨a, c⟩ hv
      obtain ⟨⟨a', c'⟩, hw⟩ := h (a, c) hv
      exact ⟨(a', c'), (key a' c' a c).1 hw⟩
    · rintro h ⟨a, c⟩ hv
      obtain ⟨⟨a', c'⟩, hw⟩ := h (a, c) hv
      exact ⟨(a', c'), (key a' c' a c).2 hw⟩
end res

variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ)
theorem kil_cone_isUnit_mul_iff (T : ComplexTower₂ R) (v θ b : ∀ n, R n) (hv : IsUnit v) (j : ℕ) :
    (T.cone (v * θ)).KillsCohomology₂ U j b ↔ (T.cone θ).KillsCohomology₂ U j b := by
  rw [kills_iff_eventually, kills_iff_eventually]
  refine forall_congr' fun i => Filter.eventually_congr (Filter.Eventually.of_forall fun n => ?_)
  obtain ⟨u, hu⟩ := hv.map (Pi.evalRingHom R n)
  have e : (v * θ) n = (u : R n) * θ n := by rw [hu]; rfl
  show SendsCocyclesToCoboundaries ((T.X n i).cone (mulC _ ((v * θ) n))) j (b n) ↔ SendsCocyclesToCoboundaries ((T.X n i).cone (mulC _ (θ n))) j (b n)
  rw [e]
  exact kilZ_cone_unit_mul_iff _ u _ _ j
theorem kil_res_cone_iff_map {R' : ℕ → Type} [∀ n, CommRing (R' n)] (T : ComplexTower₂ R) (ρ : ∀ n, R' n →+* R n) (θ b : ∀ n, R' n) (j : ℕ) :
    ((T.res ρ).cone θ).KillsCohomology₂ U j b ↔ (T.cone fun n => ρ n (θ n)).KillsCohomology₂ U j (fun n => ρ n (b n)) := by
  rw [kills_iff_eventually, kills_iff_eventually]
  exact forall_congr' fun i => Filter.eventually_congr (Filter.Eventually.of_forall fun n =>
    kilZ_cone_resC_iff (ρ n) (T.X n i) (θ n) (b n) j)
end MonomialModuleTwist
end Classicality
end
end
section

open ChangeOfWeight ChangeOfWeight.CochainCone Filter CategoryTheory
noncomputable section
namespace Classicality
namespace MonomialModuleTwist
open CohomologyKillingQuotient KoszulNakayamaNullhomotopy
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem hom_inv (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M N : ProfiniteCoefficientModule A P.Δ} (f : M.X →ₗ[A] N.X)
    (g : N.X →ₗ[A] M.X) (hf : ∀ δ v, f (M.act δ v) = N.act δ (f v)) (hf' : ∀ i, M.F (id i) ≤ (N.F i).comap f)
    (hg : ∀ δ v, g (N.act δ v) = M.act δ (g v)) (hg' : ∀ i, N.F (id i) ≤ (M.F i).comap g) (hgf : ∀ v, g (f v) = v)
    (n i j : ℕ) (v) :
    ((𝒳.hom P 𝒜 ℬ g hg id monotone_id hg').f n i).f j (((𝒳.hom P 𝒜 ℬ f hf id monotone_id hf').f n i).f j v) = v := by
  refine Subtype.ext (funext fun y => ?_)
  by_cases hy : 𝒜.fr.mem (Set.range y)
  · refine (if_pos hy).trans ?_
    refine (congrArg _ (if_pos hy)).trans ?_
    have e : ∀ (φ : (M.q i).X →ₗ[A] (M.q i).X), (∀ w : M.X, φ (Submodule.Quotient.mk w) = Submodule.Quotient.mk w) →
        ∀ z, fm (𝒳.F n) φ z = z := by
      intro φ hφ z
      have : φ = LinearMap.id := Submodule.linearMap_qext _ (LinearMap.ext fun w => hφ w)
      subst this
      unfold fm
      rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]
      rfl
    refine Subtype.ext (funext fun x => (functorMap_comp₂ _ _ _ _).trans ((e _ (fun w => ?_) _).trans rfl))
    show Submodule.Quotient.mk (g (f w)) = Submodule.Quotient.mk w
    rw [hgf]
  · exact (if_neg hy).trans (v.2.2 y (Or.inl hy)).symm
theorem kil_cy_cone_iff_of_pIso (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M N : ProfiniteCoefficientModule A P.Δ} (h : FilteredModuleIsomorphic M N)
    (θ b : ∀ n, MvPolynomial σ (R n)) (j : ℕ) :
    ((𝒳.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j b ↔ ((𝒳.cy P 𝒜 ℬ N).cone θ).KillsCohomology₂ U j b := by
  obtain ⟨e, hact, hF⟩ := h
  have hf : ∀ δ v, e.toLinearMap (M.act δ v) = N.act δ (e.toLinearMap v) := hact
  have hf' : ∀ i, M.F (id i) ≤ (N.F i).comap e.toLinearMap := fun i v hv => by
    rw [← hF i]; exact ⟨v, hv, rfl⟩
  have hg : ∀ δ v, e.symm.toLinearMap (N.act δ v) = M.act δ (e.symm.toLinearMap v) := fun δ v =>
    e.injective (by simp [hact])
  have hg' : ∀ i, N.F (id i) ≤ (M.F i).comap e.symm.toLinearMap := fun i v hv => by
    rw [id, ← hF i] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    simpa using hw
  have i1 := hom_inv 𝒳 P 𝒜 ℬ _ _ hf hf' hg hg' (fun v => e.symm_apply_apply v)
  have i2 := hom_inv 𝒳 P 𝒜 ℬ _ _ hg hg' hf hf' (fun v => e.apply_symm_apply v)
  set F := 𝒳.hom P 𝒜 ℬ e.toLinearMap hf id monotone_id hf'
  set G := 𝒳.hom P 𝒜 ℬ e.symm.toLinearMap hg id monotone_id hg'
  have c1 : ∀ n i j v, ((G.cone θ).f n i).f j (((F.cone θ).f n i).f j v) = v := by
    intro n i j v
    obtain ⟨a, c⟩ := v
    refine Prod.ext (i1 n i j a) ?_
    cases j with
    | zero => exact Subsingleton.elim (α := PUnit) _ _
    | succ k => exact i1 n i k c
  have c2 : ∀ n i j v, ((F.cone θ).f n i).f j (((G.cone θ).f n i).f j v) = v := by
    intro n i j v
    obtain ⟨a, c⟩ := v
    refine Prod.ext (i2 n i j a) ?_
    cases j with
    | zero => exact Subsingleton.elim (α := PUnit) _ _
    | succ k => exact i2 n i k c
  rw [kills_iff_eventually, kills_iff_eventually]
  constructor
  · intro hk i
    filter_upwards [hk i] with n hn
    exact SendsCocyclesToCoboundaries.retract ((G.cone θ).f n i) ((F.cone θ).f n i) (c2 n i) hn
  · intro hk i
    filter_upwards [hk i] with n hn
    exact SendsCocyclesToCoboundaries.retract ((F.cone θ).f n i) ((G.cone θ).f n i) (c1 n i) hn
end MonomialModuleTwist
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialModuleTwist
section tw
variable {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (U : Ultrafilter ℕ)
theorem kil_res_cone_iff (T : ComplexTower₂ R) (ρ : ∀ n, R' n →+* R n) (θ b : ∀ n, R' n) (j : ℕ) :
    ((T.res ρ).cone θ).KillsCohomology₂ U j b ↔ (T.cone fun n => ρ n (θ n)).KillsCohomology₂ U j (fun n => ρ n (b n)) :=
  kil_res_cone_iff_map U T ρ θ b j
theorem kil_cone_unit_mul_iff (T : ComplexTower₂ R) (v θ b : ∀ n, R n) (hv : IsUnit v) (j : ℕ) :
    (T.cone (v * θ)).KillsCohomology₂ U j b ↔ (T.cone θ).KillsCohomology₂ U j b :=
  kil_cone_isUnit_mul_iff U T v θ b hv j
theorem kil_cone_iff_of_quasiIso (hW : T.TwLaw) {T T' : ComplexTower₂ R} (f : StrictTowerHom T T') (hf : f.hom.IsEventualQuasiIso U) (θ b : ∀ n, R n) (j : ℕ) :
    (T.cone θ).KillsCohomology₂ U j b ↔ (T'.cone θ).KillsCohomology₂ U j b :=
  ((hW R U).2.2.1 _ _ _ (((hW R U).2.2.1 T T' f.hom hf).2.2.2.2 θ)).2.2.2.1 j b
end tw
section hidaFamilies_eventually_isomorphic
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]
theorem kil_cy_cone_congr_pIso (hW : T.TwLaw) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {M N : ProfiniteCoefficientModule A P.Δ} (h : FilteredModuleIsomorphic M N)
    (θ b : ∀ n, MvPolynomial σ (R n)) (j : ℕ) :
    ((𝒳.cy P 𝒜 ℬ M).cone θ).KillsCohomology₂ U j b ↔ ((𝒳.cy P 𝒜 ℬ N).cone θ).KillsCohomology₂ U j b :=
  kil_cy_cone_iff_of_pIso 𝒳 P 𝒜 ℬ h θ b j
end hidaFamilies_eventually_isomorphic
end MonomialModuleTwist
end Classicality
end
end
