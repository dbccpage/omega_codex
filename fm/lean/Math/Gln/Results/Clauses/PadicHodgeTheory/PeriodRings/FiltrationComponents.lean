import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix PadicHodge PadicHodge.G

namespace MainClauses.ArithmeticGeometry.Ring

variable {p : ℕ} [Fact p.Prime]

namespace FiltrationComponents

theorem fil_mul {i j : ℤ} {x y : BdR p} (hx : x ∈ deRhamFiltration p i) (hy : y ∈ deRhamFiltration p j) : x * y ∈ deRhamFiltration p (i + j) := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  exact ⟨x * y, by rw [_root_.zpow_add, Units.val_mul, map_mul]; ring⟩

theorem d_mem (y : BdRPlus p) : W.dD p y ∈ deRhamFiltration p 0 := ⟨y, by simp⟩

theorem f_mem (a : Qp p) : W.fZ p a ∈ deRhamFiltration p 0 := d_mem _

theorem t_mem (i : ℤ) : (W.tU p ^ i).val ∈ deRhamFiltration p i := ⟨1, by simp⟩

theorem zero_mul_mem {i : ℤ} {x y : BdR p} (hx : x ∈ deRhamFiltration p 0) (hy : y ∈ deRhamFiltration p i) : x * y ∈ deRhamFiltration p i := by
  simpa using fil_mul hx hy

theorem t_mul_iff {i j : ℤ} {x : BdR p} : (W.tU p ^ j).val * x ∈ deRhamFiltration p i ↔ x ∈ deRhamFiltration p (i - j) := by
  refine ⟨fun h => ?_, fun h => by simpa using fil_mul (t_mem j) h⟩
  have := fil_mul (t_mem (-j)) h
  rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul, neg_add_eq_sub] at this

theorem fil_anti {i j : ℤ} (h : i ≤ j) : deRhamFiltration p j ≤ deRhamFiltration p i := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, rfl⟩ := Int.le.dest h
  exact ⟨W.tD p ^ k * y, by rw [_root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, W.tUnit_bdR_val, map_mul, map_pow, mul_assoc]⟩

theorem f_mem_iff {i : ℤ} {a : Qp p} : W.fZ p a ∈ deRhamFiltration p i ↔ (0 < i → a = 0) := by
  refine ⟨fun h hi => by_contra fun ha => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ := zero_mul_mem (f_mem a⁻¹) (fil_anti (show (1 : ℤ) ≤ i from hi) h)
    rw [← map_mul, inv_mul_cancel₀ ha, map_one, zpow_one, W.tUnit_bdR_val, ← map_mul, ← map_one (W.dD p)] at hy
    exact prime_xB.not_isUnit (W.tBdRPlus_associated_xi.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (W.dD_injective hy).symm))
  · rcases lt_or_ge 0 i with hi | hi
    · rw [h hi, map_zero]; exact zero_mem _
    · exact fil_anti hi (f_mem a)

theorem act_mem (g : Γ p) {i : ℤ} {x : BdR p} (h : x ∈ deRhamFiltration p i) : σD g x ∈ deRhamFiltration p i := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨e, he⟩ : ∃ e : (Qp p)ˣ, σDp g (W.tD p) = fD p e * W.tD p := ⟨_, W.galois_tBdRPlus g⟩
  have h1 : Units.map (σD g : BdR p →* BdR p) (W.tU p) = Units.map (W.fZ p : Qp p →* BdR p) e * W.tU p :=
    Units.ext ((W.sD_d g _).trans (by rw [he, map_mul]; rfl))
  have h2 : σD g (W.tU p ^ i).val = W.fZ p (e ^ i).val * (W.tU p ^ i).val := by
    have := congrArg (fun u => (u ^ i).val) h1
    simp only [mul_zpow, ← map_zpow] at this
    exact this
  rw [map_mul, h2, W.sD_d, mul_comm]
  exact zero_mul_mem (d_mem _) (zero_mul_mem (f_mem _) (t_mem i))

def deRhamPlusSubalgebra : Subalgebra ℤ_[p] (BdR p) := (deRhamFiltration p 0).toSubalgebra (by simpa using d_mem 1) fun _ _ => zero_mul_mem

theorem mem_baseChange_induction {B : Type} [CommRing B] [Algebra ℤ_[p] B] {S : Submodule ℤ_[p] B} {P : Qp p ⊗[ℤ_[p]] B → Prop}
    (h1 : ∀ a, ∀ c ∈ S, P (a ⊗ₜ c)) (h2 : ∀ x y, P x → P y → P (x + y)) {x} (h : x ∈ S.baseChange (Qp p)) : P x := by
  obtain ⟨z, rfl⟩ := h
  induction z with
  | tmul a c => exact h1 a c c.2
  | add x y hx hy => rw [map_add]; exact h2 _ _ hx hy

end FiltrationComponents

open FiltrationComponents

theorem mem_baseChange_iff {i : ℤ} {x : Qp p ⊗[ℤ_[p]] BdR p} :
    x ∈ (deRhamFiltration p i).baseChange (Qp p) ↔ ∀ δ, W.nz (W.fZ p) δ x ∈ deRhamFiltration p i := by
  refine ⟨fun h δ => mem_baseChange_induction (P := fun x => W.nz (W.fZ p) δ x ∈ deRhamFiltration p i)
    (fun a c hc => zero_mul_mem (f_mem _) hc) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy) h, fun h => ?_⟩
  obtain ⟨U, hU, hx⟩ := (W.nz_spec (W.fZ p)).2.1 x
  let f : Qp p →ₐ[ℤ_[p]] deRhamPlusSubalgebra (p := p) := (W.fZ p).codRestrict _ f_mem
  obtain ⟨z, hz⟩ := (W.nz_spec f).2.2 (fun δ => ⟨(W.tU p ^ (-i)).val * W.nz (W.fZ p) δ x, t_mul_iff.2 (by simpa using h δ)⟩) U hU
    fun u hu δ => Subtype.ext (by simp only [hx u hu])
  have k : ∀ z : Qp p ⊗[ℤ_[p]] deRhamPlusSubalgebra (p := p), ∃ y ∈ (deRhamFiltration p i).baseChange (Qp p),
      ∀ δ, W.nz (W.fZ p) δ y = (W.tU p ^ i).val * (W.nz f δ z).val := fun z => by
    induction z with
    | tmul a c => exact ⟨_, Submodule.tmul_mem_baseChange_of_mem a (zero_mul_mem c.2 (t_mem i)), fun δ => by
        rw [W.nz_tmul, W.nz_tmul, ← mul_assoc, mul_comm]; rfl⟩
    | add x y hx hy =>
      obtain ⟨x, x1, x2⟩ := hx
      obtain ⟨y, y1, y2⟩ := hy
      exact ⟨x + y, add_mem x1 y1, fun δ => by rw [map_add, map_add, x2, y2, ← mul_add]; rfl⟩
  obtain ⟨y, y1, y2⟩ := k z
  rwa [(W.nz_spec (W.fZ p)).1 x y fun δ => by
    rw [y2, hz, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]]

theorem mem_Fil_iff {n : ℕ} {i : ℤ} {x : Fin n → Qp p ⊗[ℤ_[p]] BdR p} :
    x ∈ DeRhamFiltrationTensor p (Qp p) n i ↔ ∀ δ k, W.nz (W.fZ p) δ (x k) ∈ deRhamFiltration p i := by
  simp only [DeRhamFiltrationTensor, Submodule.mem_pi, Set.mem_univ, forall_true_left, mem_baseChange_iff]
  exact forall_comm

namespace FiltrationComponents

section
variable {B B' : Type} [CommRing B] [Algebra ℤ_[p] B] [CommRing B'] [Algebra ℤ_[p] B'] {n : ℕ}

theorem baseChangeMap_apply_tmul (f : B →ₐ[ℤ_[p]] B') (a : Qp p) (b) : coeffTensorMap (Qp p) f (a ⊗ₜ b) = a ⊗ₜ f b := rfl

theorem baseChange_eq_cmap (f : B →ₐ[ℤ_[p]] B') (x) : f.toLinearMap.baseChange (Qp p) x = coeffTensorMap (Qp p) f x := by
  induction x with
  | tmul a c => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem onPeriods_alg (f : B →ₐ[ℤ_[p]] B') (d) : onPeriods (Qp p) n f.toLinearMap d = coeffTensorMap (Qp p) f ∘ d :=
  funext fun _ => baseChange_eq_cmap f _

theorem mem_D {σ : Γ p → B →ₐ[ℤ_[p]] B} {K : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)} {d} : d ∈ D σ K ρ ↔
    ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) *ᵥ (coeffTensorMap (Qp p) (σ g) ∘ d) = d := by
  simp only [D, Submodule.mem_iInf, LinearMap.mem_eqLocus, ← onPeriods_alg]
  rfl

theorem comp_mulVec {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) {m : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (v) : f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) := by
  ext k
  simp [mulVec, dotProduct]

theorem mulVec_mem_D {σ : Γ p → B →ₐ[ℤ_[p]] B} {K : PadicCoeffField p} {ρ : Γ p → GL (Fin n) (Qp p)} {V : GL (Fin n) (Qp p ⊗[ℤ_[p]] B)}
    (hV : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (algebraMap _ _) * V.val.map (coeffTensorMap (Qp p) (σ g)) = V.val) {u} :
    V.val *ᵥ u ∈ D σ K ρ ↔ ∀ g ∈ K.fixingSubgroup, ∀ l, coeffTensorMap (Qp p) (σ g) (u l) = u l := by
  rw [mem_D]
  refine forall₂_congr fun g hg => ?_
  rw [comp_mulVec, mulVec_mulVec, hV g hg, (mulVec_injective_of_isUnit V.isUnit).eq_iff, funext_iff]
  rfl

theorem mulVec_inv {R : Type} [CommRing R] (V : GL (Fin n) R) (d) : V.val *ᵥ (V⁻¹.val *ᵥ d) = d := by
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

end

theorem nz_cmap_equivariant (g δ : Γ p) (x) : W.nz (W.fZ p) (g * δ) (coeffTensorMap (Qp p) (σD g) x) = σD g (W.nz (W.fZ p) δ x) := by
  induction x with
  | tmul a c => rw [baseChangeMap_apply_tmul, W.nz_tmul, W.nz_tmul, map_mul, W.fZ_σ]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem inv_induction (c : Constants p) {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) {P : Qp p ⊗[ℤ_[p]] BdR p → Prop} (h0 : P 0)
    (h1 : ∀ b, ∀ a ∈ K, P (b ⊗ₜ W.fZ p a)) (h2 : ∀ x y, P x → P y → P (x + y)) {x}
    (h : ∀ g ∈ K.fixingSubgroup, coeffTensorMap (Qp p) (σD g) x = x) : P x := by
  obtain ⟨ι, s, b, l, e⟩ := Z.co_rep Z.q2 x
  rw [e]
  refine Finset.sum_induction _ P h2 h0 fun i _ => ?_
  obtain ⟨a, ha, e⟩ := (c.deRham K hK (Z.co Z.q2 (l i) x)).1 fun g hg => by rw [← Z.co_cmap_eq_map_co Z.q2 Z.q2, h g hg]
  rw [e]
  exact h1 _ a ha

end FiltrationComponents

end MainClauses.ArithmeticGeometry.Ring
