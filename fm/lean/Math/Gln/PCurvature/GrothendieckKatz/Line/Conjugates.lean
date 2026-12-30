import Gln.PCurvature.GrothendieckKatz.Line.Laurent

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc
open scoped Matrix TensorProduct

namespace GrothendieckKatz

namespace Conjugates

section Solutions

variable {Λ A A' ι Γ : Type} [CommRing Λ] [CommRing A] [Algebra Λ A] [CommRing A'] [Algebra Λ A']
  [Fintype ι] [Fintype Γ] {D : Derivation Λ A A} {D' : Derivation Λ A' A'} {x : A} {x' : A'}
  {Q : Λ[X]} {B : Matrix ι ι Λ[X]} {v : ι → A}

def solutions (D : Derivation Λ A A) (x : A) (Q : Λ[X]) (B : Matrix ι ι Λ[X]) :
    Submodule Λ (ι → A) where
  carrier := {v | ∀ i, aeval x Q * D (v i) = ∑ j, aeval x (B i j) * v j}
  zero_mem' i := by simp
  add_mem' hv hw i := by simp [mul_add, hv i, hw i, Finset.sum_add_distrib]
  smul_mem' c v hv i := by simp [hv i, Finset.smul_sum]

theorem map_mem_solutions (f : A →ₐ[Λ] A') (hx : f x = x') (hD : ∀ a, D' (f a) = f (D a))
    (hv : v ∈ solutions D x Q B) : f ∘ v ∈ solutions D' x' Q B := fun i => by
  simpa only [← hx, Function.comp_apply, hD, aeval_algHom_apply, map_mul, map_sum]
    using congrArg f (hv i)

theorem mem_solutions_of_map (f : A →ₐ[Λ] A') (hf : Function.Injective f) (hx : f x = x')
    (hD : ∀ a, D' (f a) = f (D a)) (hv : f ∘ v ∈ solutions D' x' Q B) :
    v ∈ solutions D x Q B := fun i => hf <| by
  simpa only [← hx, Function.comp_apply, hD, aeval_algHom_apply, map_mul, map_sum] using hv i

theorem leibniz_prod {α : Type} [DecidableEq α] (t : Finset α) (f : α → A) :
    D (∏ a ∈ t, f a) = ∑ a ∈ t, D (f a) * ∏ b ∈ t.erase a, f b := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert c t hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc, Finset.erase_insert hc, D.leibniz, ih,
      add_comm, Finset.smul_sum]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun a ha => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem ha hc).symm,
      Finset.prod_insert fun h => hc (Finset.mem_of_mem_erase h), smul_eq_mul, mul_left_comm]

theorem prod_mem_solutions [DecidableEq ι] {m : ℕ} {w : Fin m → ι → A}
    (hw : ∀ a, w a ∈ solutions D x Q B) :
    (fun s : Fin m → ι => ∏ a, w a (s a)) ∈ solutions D x Q (tensorPowerLie m B) := by
  intro s
  have hB (t) : aeval x (tensorPowerLie m B s t) = tensorPowerLie m (B.map (aeval x)) s t := by
    simp only [tensorPowerLie, Matrix.of_apply, map_sum, apply_ite (aeval (R := Λ) x), map_zero,
      Matrix.map_apply]
  simp only [hB]
  refine Eq.trans ?_ (tensorPowerLie_mulVec m (B.map (aeval x)) (fun s => ∏ a, w a (s a)) s).symm
  rw [leibniz_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← mul_assoc, hw a (s a), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase _ _ ha, Function.update_self, Matrix.map_apply, ← mul_assoc]
  exact congrArg _ (Finset.prod_congr rfl fun b hb => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])

def esymm (m : ℕ) (f : Γ → A) : A := (Finset.univ.val.map f).esymm m

theorem esymm_eq_sum (m : ℕ) (f : Γ → A) :
    esymm m f = ∑ t ∈ Finset.univ.powersetCard m, ∏ γ ∈ t, f γ :=
  Finset.esymm_map_val f _ m

theorem esymm_comp_equiv (m : ℕ) (f : Γ → A) (e : Γ ≃ Γ) : esymm m (f ∘ e) = esymm m f := by
  rw [esymm, ← Multiset.map_map, Multiset.map_univ_val_equiv, esymm]

theorem sum_esymm_mul_pow (f : Γ → A) (γ : Γ) : ∑ m ∈ Finset.range (Fintype.card Γ + 1),
    (-1) ^ m * (esymm m f * f γ ^ (Fintype.card Γ - m)) = 0 := by
  have h := congrArg (eval (f γ)) (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map f))
  rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod, eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ γ) (by simp)] at h
  simpa [eval_finsetSum, esymm] using h.symm

theorem exists_esymm_solution [DecidableEq ι] {w : Γ → ι → A} (hw : ∀ γ, w γ ∈ solutions D x Q B)
    (m : ℕ) : ∃ T ∈ solutions D x Q (tensorPowerLie m B), ∀ (s : Fin m → ι) (f : Γ → A),
      (∀ γ a, w γ (s a) = f γ) → T s = esymm m f := by
  have e (t : (Finset.univ : Finset Γ).powersetCard m) : Fin m ≃ t.1 :=
    (Finset.equivFinOfCardEq (Finset.mem_powersetCard.1 t.2).2).symm
  refine ⟨∑ t, fun s => ∏ a, w (e t a).1 (s a),
    sum_mem fun t _ => prod_mem_solutions fun a => hw (e t a).1, fun s f hf => ?_⟩
  rw [Finset.sum_apply, esymm_eq_sum, ← Finset.sum_coe_sort (Finset.powersetCard m _)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.prod_coe_sort t.1]
  exact Fintype.prod_equiv (e t) _ _ fun a => hf _ a

variable (Λ) in
def rationalFunctions (x : A) : Submodule Λ A where
  carrier := {a | ∃ h u : Λ[X], h.Monic ∧ aeval x u = aeval x h * a}
  zero_mem' := ⟨1, 0, monic_one, by simp⟩
  add_mem' := by
    rintro a b ⟨h, u, hh, hu⟩ ⟨h', u', hh', hu'⟩
    refine ⟨h * h', u * h' + u' * h, hh.mul hh', ?_⟩
    simp only [map_add, map_mul, hu, hu']
    ring
  smul_mem' := by
    rintro c a ⟨h, u, hh, hu⟩
    exact ⟨h, c • u, hh, by simp [hu]⟩

theorem exists_common_denominator {α : Type} (t : Finset α) {f : α → A}
    (hf : ∀ a, f a ∈ rationalFunctions Λ x) :
    ∃ (h : Λ[X]) (u : α → Λ[X]), h.Monic ∧ ∀ a ∈ t, aeval x (u a) = aeval x h * f a := by
  classical
  choose h u hh hu using hf
  refine ⟨∏ a ∈ t, h a, fun a => (∏ b ∈ t.erase a, h b) * u a,
    monic_prod_of_monic _ _ fun a _ => hh a, fun a ha => ?_⟩
  rw [← Finset.prod_erase_mul t h ha, map_mul, map_mul, hu, mul_assoc]

theorem isRationalSolution_of_mem (hx : D x = 1) (hi : Function.Injective (aeval (R := Λ) x))
    (hv : v ∈ solutions D x Q B) {h : Λ[X]} {u : ι → Λ[X]}
    (hu : ∀ i, aeval x (u i) = aeval x h * v i) : IsRationalSolution Q B h u := by
  refine fun i => hi ?_
  have hD (p : Λ[X]) : aeval x (derivative p) = D (aeval x p) := by
    rw [D.map_aeval, hx, smul_eq_mul, mul_one]
  have hB : aeval x ((B *ᵥ u) i) = aeval x h * (aeval x Q * D (v i)) := by
    rw [hv i]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hu, Finset.mul_sum, mul_left_comm]
  simp only [map_mul, map_sub, hB, hD, hu, D.leibniz, smul_eq_mul]
  ring

variable [DecidableEq ι]

def HasRelation (d : ℕ) (x : A) (Q : Λ[X]) (B : Matrix ι ι Λ[X]) (v : ι → A) : Prop :=
  ∃ (h : Λ[X]) (u : ∀ j : ℕ, (Fin j → ι) → Λ[X]), h.Monic ∧ (∀ s, u 0 s = h) ∧
    (∀ j ≤ d, IsRationalSolution Q (tensorPowerLie j B) h (u j)) ∧
    ∀ i, ∑ j ∈ Finset.range (d + 1), aeval x (u j fun _ => i) * v i ^ (d - j) = 0

theorem hasRelation_map_iff {d : ℕ} (f : A →ₐ[Λ] A') (hf : Function.Injective f) (hx : f x = x') :
    HasRelation d x' Q B (f ∘ v) ↔ HasRelation d x Q B v := by
  simp only [HasRelation, ← hx, Function.comp_apply, aeval_algHom_apply, ← map_pow f, ← map_mul f,
    ← map_sum f, map_eq_zero_iff f hf]

variable [Group Γ] {ρ : Γ → A →ₐ[Λ] A}

structure IsGaloisAction (D : Derivation Λ A A) (x : A) (ρ : Γ → A →ₐ[Λ] A) : Prop where
  one : ∀ a, ρ 1 a = a
  mul : ∀ σ τ a, ρ (σ * τ) a = ρ σ (ρ τ a)
  comm : ∀ σ a, D (ρ σ a) = ρ σ (D a)
  fixed : ∀ σ, ρ σ x = x
  trace : ∀ a, ∑ σ, ρ σ a ∈ rationalFunctions Λ x
  isUnit_card : IsUnit (Fintype.card Γ : Λ)

theorem IsGaloisAction.map_esymm (hρ : IsGaloisAction D x ρ) (m : ℕ) (σ : Γ) (a : A) :
    ρ σ (esymm m fun τ => ρ τ a) = esymm m fun τ => ρ τ a := by
  refine Eq.trans ?_ (esymm_comp_equiv m _ (Equiv.mulLeft σ))
  simp [esymm_eq_sum, hρ.mul]

theorem IsGaloisAction.exists_rational_solution (hρ : IsGaloisAction D x ρ)
    (hv : v ∈ solutions D x Q B) (m : ℕ) :
    ∃ U ∈ solutions D x Q (tensorPowerLie m B), (∀ s, U s ∈ rationalFunctions Λ x) ∧
      ∀ (s : Fin m → ι) (y : A), (∀ a, v (s a) = y) →
        U s = (-1) ^ m * esymm m fun σ => ρ σ y := by
  obtain ⟨T, hT, hdiag⟩ :=
    exists_esymm_solution (fun σ => map_mem_solutions (ρ σ) (hρ.fixed σ) (hρ.comm σ) hv) m
  obtain ⟨c, hc⟩ := hρ.isUnit_card.exists_left_inv
  refine ⟨((-1) ^ m * c : Λ) • ∑ σ, ρ σ ∘ T, Submodule.smul_mem _ _
    (sum_mem fun σ _ => map_mem_solutions (ρ σ) (hρ.fixed σ) (hρ.comm σ) hT),
    fun s => ?_, fun s y hy => ?_⟩
  · rw [Pi.smul_apply, Finset.sum_apply]
    exact Submodule.smul_mem _ _ (hρ.trace (T s))
  · have hs := hdiag s (fun σ => ρ σ y) fun σ a => congrArg (ρ σ) (hy a)
    simp only [Pi.smul_apply, Finset.sum_apply, Function.comp_apply, hs, hρ.map_esymm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul Λ, smul_smul, mul_assoc, hc]
    simp [Algebra.smul_def]

theorem IsGaloisAction.hasRelation (hρ : IsGaloisAction D x ρ) (hx : D x = 1)
    (hi : Function.Injective (aeval (R := Λ) x)) (hv : v ∈ solutions D x Q B) :
    HasRelation (Fintype.card Γ) x Q B v := by
  choose U hU hrat hdiag using hρ.exists_rational_solution hv
  obtain ⟨h, u, hh, hu⟩ := exists_common_denominator
    ((Finset.Iic (Fintype.card Γ)).sigma fun j => (Finset.univ : Finset (Fin j → ι)))
    fun a => hrat a.1 a.2
  have key (j) (hj : j ≤ Fintype.card Γ) (s : Fin j → ι) :
      aeval x (u ⟨j, s⟩) = aeval x h * U j s := hu ⟨j, s⟩ (by simpa using hj)
  refine ⟨h, fun j s => u ⟨j, s⟩, hh, fun s => hi ?_,
    fun j hj => isRationalSolution_of_mem hx hi (hU j) (key j hj), fun i => ?_⟩
  · rw [key 0 (Nat.zero_le _), hdiag 0 s 0 fun a => a.elim0]
    simp [esymm_eq_sum]
  · refine Eq.trans ?_ (mul_eq_zero_of_right (aeval x h) (sum_esymm_mul_pow (ρ · (v i)) 1))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [key j (Finset.mem_range_succ_iff.1 hj), hdiag j (fun _ => i) (v i) fun _ => rfl, hρ.one]
    ring

end Solutions

section BaseChange

variable {k S T : Type} (Λ : Type) [Field k] [CommRing Λ] [Algebra k Λ] [CommRing S] [Algebra k S]
  [CommRing T] [Algebra k T]

def baseChange (D : Derivation k S S) : Derivation Λ (Λ ⊗[k] S) (Λ ⊗[k] S) :=
  Derivation.mk' (D.toLinearMap.baseChange Λ) fun a b => by
    simp only [smul_eq_mul]
    induction a with
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; ring
    | tmul c s =>
      induction b with
      | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; ring
      | tmul c' s' => simp [TensorProduct.tmul_add, mul_comm c' c]

@[simp]
theorem baseChange_tmul (D : Derivation k S S) (c : Λ) (s : S) :
    baseChange Λ D (c ⊗ₜ s) = c ⊗ₜ D s := rfl

abbrev baseChangeHom (f : S →ₐ[k] T) : Λ ⊗[k] S →ₐ[Λ] Λ ⊗[k] T :=
  Algebra.TensorProduct.map (AlgHom.id Λ Λ) f

theorem baseChangeHom_injective {f : S →ₐ[k] T} (hf : Function.Injective f) :
    Function.Injective (baseChangeHom Λ f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := Λ) f.toLinearMap hf

theorem baseChange_comm {D : Derivation k S S} {D' : Derivation k T T} (f : S →ₐ[k] T)
    (h : ∀ s, D' (f s) = f (D s)) (a : Λ ⊗[k] S) :
    baseChange Λ D' (baseChangeHom Λ f a) = baseChangeHom Λ f (baseChange Λ D a) := by
  induction a <;> simp [*]

theorem map_ratFunc_mem [Algebra Λ S] [IsScalarTower k Λ S] (f : RatFunc k →ₐ[k] S)
    (r : RatFunc k) : f r ∈ rationalFunctions Λ (f RatFunc.X) := by
  refine ⟨r.denom.map (algebraMap k Λ), r.num.map (algebraMap k Λ), r.monic_denom.map _, ?_⟩
  simp only [aeval_map_algebraMap, aeval_algHom_apply, RatFunc.aeval_X_left_eq_algebraMap]
  rw [(div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).1 r.num_div_denom, map_mul,
    mul_comm]

theorem isGaloisAction_baseChange [CharZero k] {G : Type} [Field G] [Algebra k G]
    [Algebra (RatFunc k) G] [IsScalarTower k (RatFunc k) G] [FiniteDimensional (RatFunc k) G]
    [IsGalois (RatFunc k) G] {D : Derivation k G G}
    (hD : ∀ (σ : G ≃ₐ[RatFunc k] G) z, D (σ z) = σ (D z)) :
    IsGaloisAction (baseChange Λ D) (1 ⊗ₜ algebraMap (RatFunc k) G RatFunc.X)
      fun σ : G ≃ₐ[RatFunc k] G => baseChangeHom Λ (σ.toAlgHom.restrictScalars k) where
  one a := by induction a <;> simp_all
  mul σ τ a := by induction a <;> simp_all
  comm σ := baseChange_comm Λ _ (hD σ)
  fixed σ := by simp
  trace a := by
    induction a with
    | add a b ha hb => simpa only [map_add, Finset.sum_add_distrib] using add_mem ha hb
    | tmul c z =>
      have h := map_ratFunc_mem (S := Λ ⊗[k] G) Λ
        (Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom k (RatFunc k) G))
        (Algebra.trace (RatFunc k) G z)
      simpa [trace_eq_sum_automorphisms, TensorProduct.tmul_sum, Finset.smul_sum,
        TensorProduct.smul_tmul'] using Submodule.smul_mem _ c h
  isUnit_card := by
    rw [← map_natCast (algebraMap k Λ)]
    exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero).isUnit.map _

variable (g : S →ₐ[k] k⟦X⟧)

def expansion : Λ ⊗[k] S →ₐ[Λ] Λ⟦X⟧ :=
  Algebra.TensorProduct.lift (Algebra.ofId Λ Λ⟦X⟧)
    ((PowerSeries.mapAlgHom (Algebra.ofId k Λ)).comp g) fun _ _ => Commute.all _ _

theorem coeff_expansion_tmul (c : Λ) (s : S) (m : ℕ) :
    PowerSeries.coeff m (expansion Λ g (c ⊗ₜ s)) = PowerSeries.coeff m (g s) • c := by
  rw [Algebra.smul_def, mul_comm]
  simp [expansion, PowerSeries.mapAlgHom_apply]

theorem derivative_expansion {D : Derivation k S S}
    (hD : ∀ s, g (D s) = PowerSeries.derivative (R := k) (g s)) (a : Λ ⊗[k] S) :
    PowerSeries.derivative (R := Λ) (expansion Λ g a) = expansion Λ g (baseChange Λ D a) := by
  induction a with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c s =>
    ext m
    simp [PowerSeries.coeff_derivative, coeff_expansion_tmul, hD, Algebra.smul_def, mul_right_comm]

theorem aeval_powerSeries_X (p : Λ[X]) : aeval (PowerSeries.X : Λ⟦X⟧) p = (p : Λ⟦X⟧) :=
  eval₂_C_X_eq_coe

variable [Module.Finite k Λ]

theorem expansion_injective (hg : Function.Injective g) : Function.Injective (expansion Λ g) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have b := Module.finBasis k Λ
  obtain ⟨z, rfl⟩ := TensorProduct.eq_repr_basis_left b a
  rw [Finsupp.sum_fintype _ _ (by simp)] at ha ⊢
  have hz (i) : z i = 0 := (map_eq_zero_iff g hg).1 <| PowerSeries.ext fun m =>
    Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => PowerSeries.coeff m (g (z i)))
      (by simpa [coeff_expansion_tmul] using congrArg (PowerSeries.coeff m) ha) i
  simp [hz]

theorem exists_expansion_eq {f : Λ⟦X⟧} (hf : ∀ ℓ : Λ →ₗ[k] k, ∃ s, g s = component ℓ f) :
    ∃ a, expansion Λ g a = f := by
  choose z hz using hf
  have b := Module.finBasis k Λ
  refine ⟨∑ i, b i ⊗ₜ z (b.coord i), PowerSeries.ext fun m => ?_⟩
  simp [coeff_expansion_tmul, hz, component]

theorem hasRelation_of_embedding {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] [Group Γ]
    {D : Derivation k S S} {D' : Derivation k T T} {x : S} (hg : Function.Injective g)
    (hgD : ∀ s, g (D s) = PowerSeries.derivative (R := k) (g s)) (hgx : g x = PowerSeries.X)
    (e : S →ₐ[k] T) (he : Function.Injective e) (heD : ∀ s, D' (e s) = e (D s))
    {ρ : Γ → Λ ⊗[k] T →ₐ[Λ] Λ ⊗[k] T} (hρ : IsGaloisAction (baseChange Λ D') (1 ⊗ₜ e x) ρ)
    {Q : Λ[X]} {B : Matrix ι ι Λ[X]} {v : ι → Λ⟦X⟧}
    (hv : v ∈ solutions (PowerSeries.derivative (R := Λ)) PowerSeries.X Q B)
    (hS : ∀ i (ℓ : Λ →ₗ[k] k), ∃ s, g s = component ℓ (v i)) :
    HasRelation (Fintype.card Γ) PowerSeries.X Q B v := by
  choose w hw using fun i => exists_expansion_eq Λ g (hS i)
  obtain rfl : expansion Λ g ∘ w = v := funext hw
  have hX : expansion Λ g (1 ⊗ₜ x) = PowerSeries.X := by
    ext m
    simp [coeff_expansion_tmul, hgx, PowerSeries.coeff_X]
  have hex : baseChangeHom Λ e (1 ⊗ₜ x) = 1 ⊗ₜ e x := rfl
  have hDx : D x = 1 := hg (by simp [hgD, hgx])
  have hg' := expansion_injective Λ g hg
  have he' := baseChangeHom_injective Λ he
  rw [hasRelation_map_iff _ hg' hX, ← hasRelation_map_iff _ he' hex]
  refine hρ.hasRelation ?_ (fun p q h => ?_) (map_mem_solutions _ hex (baseChange_comm Λ e heD)
    (mem_solutions_of_map _ hg' hX (derivative_expansion Λ g hgD) hv))
  · rw [baseChange_tmul, heD, hDx, map_one, Algebra.TensorProduct.one_def]
  · rw [← hex, aeval_algHom_apply, aeval_algHom_apply] at h
    simpa only [← aeval_algHom_apply, hX, aeval_powerSeries_X, Polynomial.coe_inj]
      using congrArg (expansion Λ g) (he' h)

end BaseChange

section Closure

variable {k : Type} [Field k]

theorem exists_galois_extension (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F]
    [FiniteDimensional K F] : ∃ (G : Type) (_ : Field G) (_ : Algebra K G),
      FiniteDimensional K G ∧ IsGalois K G ∧ Nonempty (F →ₐ[K] G) :=
  ⟨IntermediateField.normalClosure K F (AlgebraicClosure K), inferInstance, inferInstance,
    inferInstance, inferInstance,
    ⟨(normalClosure.algHomEquiv K F (AlgebraicClosure K)).symm IsAlgClosed.lift⟩⟩

theorem exists_differential_galois_extension [CharZero k] {K L : Type} [Field K] [Field L]
    [Algebra k K] [Algebra K L] (F : IntermediateField K L) [FiniteDimensional K F]
    (D₀ : Derivation k K K) (δ : L →+ L) (hmul : ∀ a b, δ (a * b) = a * δ b + b * δ a)
    (hδ : ∀ a, δ (algebraMap K L a) = algebraMap K L (D₀ a)) :
    ∃ (G : Type) (_ : Field G) (_ : Algebra k G) (_ : Algebra K G) (D : Derivation k G G)
      (e : F →+* G), IsScalarTower k K G ∧ FiniteDimensional K G ∧ IsGalois K G ∧
      (∀ (σ : G ≃ₐ[K] G) z, D (σ z) = σ (D z)) ∧
      (∀ (y : F) (a : K), y.1 = algebraMap K L a → e y = algebraMap K G a) ∧
      ∀ y z : F, δ y = z → D (e y) = e z := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨G, _, _, hfin, hgal, ⟨e⟩⟩ := exists_galois_extension K F
  let _ : Algebra k G := ((algebraMap K G).comp (algebraMap k K)).toAlgebra
  have htower : IsScalarTower k K G := .of_algebraMap_eq fun _ => rfl
  obtain ⟨D, hD⟩ := exists_extension_field G D₀
  let _ : Differential K := ⟨D₀.restrictScalars ℤ⟩
  let _ : Differential G := ⟨D.restrictScalars ℤ⟩
  let _ : Differential L := ⟨Derivation.mk' δ.toIntLinearMap hmul⟩
  have : DifferentialAlgebra K G := ⟨hD⟩
  have : DifferentialAlgebra K L := ⟨hδ⟩
  refine ⟨G, inferInstance, inferInstance, inferInstance, D, e.toRingHom, htower, hfin, hgal,
    fun σ z => (Differential.algEquiv_deriv' σ z).symm,
    fun y a h => (congrArg e (Subtype.ext h)).trans (e.commutes a), fun y z h => ?_⟩
  exact (Differential.algHom_deriv' e e.injective y).symm.trans
    (congrArg e (Subtype.ext ((deriv_algebraMap (B := L) y).symm.trans h)))

theorem coe_algebraMap_powerSeries (c : k) : ((algebraMap k k⟦X⟧ c : k⟦X⟧) : LaurentSeries k) =
    algebraMap (RatFunc k) (LaurentSeries k) (algebraMap k (RatFunc k) c) := by
  have h := RatFunc.coe_coe (C c)
  rw [Polynomial.coe_C] at h
  exact h

variable (F : IntermediateField (RatFunc k) (LaurentSeries k))

def seriesIn : Subalgebra k k⟦X⟧ where
  toSubsemiring := F.toSubsemiring.comap (HahnSeries.ofPowerSeries ℤ k)
  algebraMap_mem' c := by
    change ((algebraMap k k⟦X⟧ c : k⟦X⟧) : LaurentSeries k) ∈ F
    rw [coe_algebraMap_powerSeries]
    exact F.algebraMap_mem _

theorem mem_seriesIn {f : k⟦X⟧} : f ∈ seriesIn F ↔ (f : LaurentSeries k) ∈ F := Iff.rfl

theorem X_mem_seriesIn : PowerSeries.X ∈ seriesIn F := by
  rw [mem_seriesIn, PowerSeries.coe_X, ← RatFunc.coe_X]
  exact F.algebraMap_mem _

def seriesDerivation [CharZero k] [FiniteDimensional (RatFunc k) F] :
    Derivation k (seriesIn F) (seriesIn F) :=
  Derivation.mk'
    { toFun f := ⟨PowerSeries.derivative (R := k) f.1, by
        rw [mem_seriesIn, ← laurent_derivative_coe]
        exact laurent_derivative_mem F f.2⟩
      map_add' f g := Subtype.ext (map_add _ f.1 g.1)
      map_smul' c f := Subtype.ext (Derivation.map_smul _ c f.1) }
    fun f g => Subtype.ext ((PowerSeries.derivative (R := k)).leibniz f.1 g.1)

variable {G : Type} [Field G] [Algebra k G] [Algebra (RatFunc k) G] [IsScalarTower k (RatFunc k) G]
  {e : F →+* G}
  (he : ∀ (y : F) (a : RatFunc k), y.1 = algebraMap _ (LaurentSeries k) a → e y = algebraMap _ G a)

def seriesEmbedding : seriesIn F →ₐ[k] G where
  toRingHom := e.comp ((HahnSeries.ofPowerSeries ℤ k).restrict (seriesIn F) F fun _ => id)
  commutes' c := (he _ _ (coe_algebraMap_powerSeries c)).trans
    (IsScalarTower.algebraMap_apply k (RatFunc k) G c).symm

theorem seriesEmbedding_injective : Function.Injective (seriesEmbedding F he) := fun _ _ h =>
  Subtype.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (congrArg Subtype.val (e.injective h)))

theorem seriesEmbedding_X : seriesEmbedding F he ⟨PowerSeries.X, X_mem_seriesIn F⟩ =
    algebraMap (RatFunc k) G RatFunc.X :=
  he _ _ (PowerSeries.coe_X.trans RatFunc.coe_X.symm)

end Closure

end Conjugates

open Conjugates in
theorem exists_conjugate_relation {k : Type} [Field k] [CharZero k]
    (F : IntermediateField (RatFunc k) (LaurentSeries k)) [FiniteDimensional (RatFunc k) F] :
    ∃ d : ℕ, ∀ (Λ ι : Type) [CommRing Λ] [Algebra k Λ] [Module.Finite k Λ] [Fintype ι]
      [DecidableEq ι] (Q : Λ[X]) (B : Matrix ι ι Λ[X]) (v : ι → Λ⟦X⟧),
      (∀ i, (Q : Λ⟦X⟧) * PowerSeries.derivative (R := Λ) (v i) = ∑ j, (B i j : Λ⟦X⟧) * v j) →
      (∀ (ℓ : Λ →ₗ[k] k) i, (component ℓ (v i) : LaurentSeries k) ∈ F) →
      ∃ (h : Λ[X]) (u : ∀ j : ℕ, (Fin j → ι) → Λ[X]), h.Monic ∧ (∀ s, u 0 s = h) ∧
        (∀ j ≤ d, IsRationalSolution Q (tensorPowerLie j B) h (u j)) ∧
        ∀ i, ∑ j ∈ Finset.range (d + 1), ((u j fun _ => i : Λ[X]) : Λ⟦X⟧) * v i ^ (d - j) = 0 := by
  obtain ⟨D₀, hD₀⟩ := exists_ratFunc_derivation k
  obtain ⟨G, _, _, _, D, e, _, _, _, hσ, he, heD⟩ := exists_differential_galois_extension F D₀
    (LaurentSeries.derivative k (V := k)).toAddMonoidHom laurent_derivative_mul
    (laurent_derivative_ratFunc hD₀)
  refine ⟨Fintype.card (G ≃ₐ[RatFunc k] G), fun Λ ι _ _ _ _ _ Q B v hv hF => ?_⟩
  have hρ := isGaloisAction_baseChange Λ hσ
  rw [← seriesEmbedding_X F he] at hρ
  have hsol : v ∈ solutions (PowerSeries.derivative (R := Λ)) PowerSeries.X Q B := fun i => by
    simpa only [aeval_powerSeries_X] using hv i
  have hrel := hasRelation_of_embedding Λ (seriesIn F).val (D := seriesDerivation F) (D' := D)
    (x := ⟨PowerSeries.X, X_mem_seriesIn F⟩) Subtype.val_injective (fun _ => rfl) rfl
    (seriesEmbedding F he) (seriesEmbedding_injective F he)
    (fun s => heD _ _ (laurent_derivative_coe s.1)) hρ hsol fun i ℓ => ⟨⟨_, hF ℓ i⟩, rfl⟩
  simpa only [HasRelation, aeval_powerSeries_X] using hrel

end GrothendieckKatz
