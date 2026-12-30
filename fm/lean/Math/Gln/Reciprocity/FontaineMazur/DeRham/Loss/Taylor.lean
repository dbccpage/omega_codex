import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Colength
import Gln.Reciprocity.FontaineMazur.GrowingRank.PolynomialLine.VanishingOrder

noncomputable section

open Polynomial NumberField IsDedekindDomain FontaineMazurTheory.Format Matrix ParabolicBundle

namespace FontaineMazurTheory.DeRham.Jet.Taylor

variable {Γ F : Type} [Field F] {𝔭 : HeightOneSpectrum (𝓞 F)} (z : Γ → 𝓞 F) (r : 𝓞 F) {N M b d k 𝔡 : ℕ} {γ : Γ}

def toCoeffs (N : ℕ) : (Γ → (𝓞 F)[X]) →ₗ[𝓞 F] Γ × Fin N → 𝓞 F := .pi fun i => lcoeff _ i.2 ∘ₗ .proj i.1

theorem toCoeffs_ofCoeffs (v : Γ × Fin N → 𝓞 F) : toCoeffs N (ofCoeffs v) = v := funext fun i => by
  simp [toCoeffs, ofCoeffs, coeff_monomial, Fin.val_inj]

theorem ker_toCoeffs : LinearMap.ker (toCoeffs N) = orderSupportSubmodule (𝓞 F) (.univ : Set Γ) N := Submodule.ext fun f => by
  simp [mem_orderSupportSubmodule, toCoeffs, funext_iff, Fin.forall_iff]

def truncated (N : ℕ) : (𝓞 F)[X] →ₗ[𝓞 F] Γ × Fin N → 𝓞 F := toCoeffs N ∘ₗ expand z r

theorem truncated_apply (f : (𝓞 F)[X]) (i : Γ × Fin N) : truncated z r N f i = (taylor (z i.1) f).coeff i.2 * r ^ (i.2 : ℕ) := by
  rw [← comp_C_mul_X_coeff, taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_comm]
  rfl

theorem truncated_eq_zero {f : (𝓞 F)[X]} {i : Γ × Fin N} (dvd : (X - C (z i.1)) ^ N ∣ f) : truncated z r N f i = 0 := by
  obtain ⟨g, rfl⟩ := dvd
  simp [truncated_apply, coeff_X_pow_mul']

open Classical in
def onLine (N M : ℕ) : (Fin (M + 1) → 𝓞 F) →ₗ[𝓞 F] Γ × Fin N → 𝓞 F := truncated z r N ∘ₗ ofFn (M + 1)

theorem onLine_apply (le : N ≤ M + 1) (x) (γ : Γ) (j : Fin N) :
    onLine z r N M x (γ, j) = (jetMatrix (.some (z γ)) (M + 1) (M + 1) *ᵥ x) (j.castLE le) * r ^ (j : ℕ) := by
  classical
  have := jetMatrix_coe_mulVec (z γ) (ofFn_natDegree_lt M.succ_pos x) (j.castLE le)
  simp only [ofFn_coeff_eq_val_of_lt x (Fin.is_lt _)] at this
  rw [this, onLine, LinearMap.comp_apply, truncated_apply]
  rfl

variable [Fintype Γ]

theorem range_onLine (le : Fintype.card Γ * N ≤ M) : LinearMap.range (onLine z r N M) = LinearMap.range (truncated z r N) := by
  classical
  refine (LinearMap.range_comp_le_range _ _).antisymm ?_
  rintro _ ⟨f, rfl⟩
  have monic := (monic_prod_X_sub_C z .univ).pow N
  refine ⟨toFn _ (f %ₘ (∏ γ, (X - C (z γ))) ^ N), funext fun i => ?_⟩
  rw [LinearMap.comp_apply, ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le ((natDegree_modByMonic_le f monic).trans
    (by simpa [mul_comm] using le))), modByMonic_eq_sub_mul_div, map_sub, Pi.sub_apply, sub_eq_self]
  exact truncated_eq_zero z r ((pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun γ => X - C (z γ)) (Finset.mem_univ _)) N).mul_right _)

variable [DecidableEq Γ]

theorem single_mem (γ : Γ) (j : Fin N) :
    Pi.single (γ, j) ((∏ γ' ∈ Finset.univ.erase γ, (z γ - z γ')) ^ (N + N) * r ^ (j : ℕ)) ∈ LinearMap.range (truncated z r N) := by
  let g := ∏ γ' ∈ Finset.univ.erase γ, (X - C (z γ'))
  have mem : C (g.eval (z γ)) ∈ Ideal.span {g} ⊔ Ideal.span {X - C (z γ)} := by
    have := Submodule.sub_mem_sup (Ideal.mem_span_singleton_self g) (Ideal.mem_span_singleton.2 (X_sub_C_dvd_sub_C_eval (p := g) (a := z γ)))
    rwa [sub_sub_cancel] at this
  obtain ⟨u, hu, v, hv, eq⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow mem (N + N)))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu hv
  refine ⟨u * (X - C (z γ)) ^ (j : ℕ), funext fun ⟨γ', j'⟩ => ?_⟩
  by_cases c : γ' = γ
  · subst c
    rw [eq_sub_of_add_eq eq, sub_mul, map_sub, Pi.sub_apply, truncated_eq_zero z r (i := (γ', j')) (hv.mul_right _), sub_zero,
      truncated_apply, ← C_pow, taylor_mul, taylor_C, coeff_C_mul]
    by_cases c : j' = j <;> simp [c, Fin.val_inj, g, eval_prod]
  rw [Pi.single_eq_of_ne (by simp [c])]
  exact truncated_eq_zero z r (((pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun γ => X - C (z γ)) (by simpa)) N).trans hu).mul_right _)

variable (𝔭) in
def jets (N d b : ℕ) (γ : Γ) (k : ℕ) : Submodule (𝓞 F) (Γ × Fin N → 𝓞 F) :=
  conditions 𝔭 1 fun i => if i.1 = γ ∧ i.2 < k then d + b * i.2 else 0

theorem mem_jets {v} : v ∈ jets 𝔭 N d b γ k ↔ ∀ j : Fin N, j < k → v (γ, j) ∈ 𝔭.asIdeal ^ (d + b * j) := by
  rw [jets, mem_conditions, one_mulVec]
  refine ⟨fun h j lt => by simpa [lt] using h (γ, j), fun h ⟨γ', j⟩ => ?_⟩
  split_ifs with c
  · obtain rfl : γ' = γ := c.1
    exact h j c.2
  · simp

variable [NumberField F]

theorem colength_jets (le : k ≤ N) : (colength (jets 𝔭 N d b γ k) : ℝ) = k * (d + b * (k - 1) / 2) := by
  have eq : (Finset.range N).filter (· < k) = .range k := by ext; simp; omega
  rw [jets, colength_conditions (by simpa using 𝔭.isPrime.one_notMem), Fintype.sum_prod_type_right]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_eq_sum_range fun j => if j < k then d + b * j else 0, ← Finset.sum_filter, eq]
  clear eq le
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.cast_add, ih]; push_cast; ring

variable (𝔭) in
structure HasOrder (x : 𝓞 F) (b : ℕ) : Prop where
  ne : x ≠ 0
  eq : 𝔭.ord (x : F) = b

variable {r} {x : 𝓞 F}

theorem HasOrder.of_mem (mem : x ∈ 𝔭.asIdeal ^ b) (notMem : x ∉ 𝔭.asIdeal ^ (b + 1)) : HasOrder 𝔭 x b := by
  have ne : x ≠ 0 := by rintro rfl; simp at notMem
  rw [mem_pow_iff_le_ord ne] at mem notMem
  exact ⟨ne, by omega⟩

theorem HasOrder.ord_mul (h : HasOrder 𝔭 r b) (ne : x ≠ 0) : 𝔭.ord ((x * r : 𝓞 F) : F) = 𝔭.ord (x : F) + b :=
  h.eq ▸ 𝔭.ord_mul (RingOfIntegers.coe_ne_zero_iff.2 ne) (RingOfIntegers.coe_ne_zero_iff.2 h.ne)

theorem HasOrder.mul (hx : HasOrder 𝔭 x d) (h : HasOrder 𝔭 r b) : HasOrder 𝔭 (x * r) (d + b) :=
  ⟨mul_ne_zero hx.ne h.ne, by rw [h.ord_mul hx.ne, hx.eq, Nat.cast_add]⟩

theorem HasOrder.pow (h : HasOrder 𝔭 r b) : ∀ n, HasOrder 𝔭 (r ^ n) (b * n)
  | 0 => .of_mem (by simp) (by simpa using 𝔭.isPrime.one_notMem)
  | n + 1 => pow_succ r n ▸ (h.pow n).mul h

theorem HasOrder.mul_mem_iff (h : HasOrder 𝔭 r b) : x * r ∈ 𝔭.asIdeal ^ (d + b) ↔ x ∈ 𝔭.asIdeal ^ d := by
  obtain rfl | ne := eq_or_ne x 0
  · simp
  rw [mem_pow_iff_le_ord ne, mem_pow_iff_le_ord (mul_ne_zero ne h.ne), h.ord_mul ne]
  omega

theorem HasOrder.pow_le (h : HasOrder 𝔭 r b) {I : Ideal (𝓞 F)} (mem : r ∈ I) {m : ℕ} (le : 𝔭.asIdeal ^ m ≤ I) : 𝔭.asIdeal ^ b ≤ I := by
  obtain ⟨i, -, eq⟩ := (dvd_prime_pow 𝔭.prime m).1 (Ideal.dvd_iff_le.2 le)
  obtain rfl := associated_iff_eq.1 eq
  rw [mem_pow_iff_le_ord h.ne, h.eq] at mem
  exact Ideal.pow_le_pow_right (by omega)

theorem comap_jets (hr : HasOrder 𝔭 r b) (hk : k ≤ N) (le : N ≤ M + 1) :
    (jets 𝔭 N d b γ k).comap (onLine z r N M) = reduce 𝔭 d (vanishing M (.some (z γ)) k) := by
  ext x
  refine Iff.trans ?_ (mem_reduce_zerosOf (t := jetMatrix (.some (z γ)) (M + 1) (M + 1)) (s := fun j => (j : ℕ) < k)
    (Ideal.notMem_of_isUnit _ ((isUnit_iff_isUnit_det _).1 (isUnit_jetMatrix _ _)))).symm
  simp only [Submodule.mem_comap, mem_jets, onLine_apply z r le, (hr.pow _).mul_mem_iff]
  exact ⟨fun h j lt => h ⟨j, lt.trans_le hk⟩ lt, fun h j => h (j.castLE le)⟩

variable {z}

theorem comap_disc (hz : HasDifferent 𝔭.asIdeal z 𝔡) (hr : HasOrder 𝔭 r b) (le : 2 * 𝔡 * N ≤ d) :
    (disc 𝔭.asIdeal z r N).comap ofCoeffs = LinearMap.range (truncated z r N) ⊔ ⨅ γ, jets 𝔭 N d b γ N := by
  have eq (m : ℕ) : (LinearMap.range (expand z r) ⊔ orderSupportSubmodule _ .univ N ⊔ 𝔭.asIdeal ^ m • ⊤).comap ofCoeffs =
      LinearMap.range (truncated z r N) ⊔ 𝔭.asIdeal ^ m • ⊤ := by
    rw [sup_right_comm, ← ker_toCoeffs, ← Submodule.comap_map_eq, Submodule.map_sup, Submodule.map_smul'', Submodule.map_top,
      (LinearMap.range_eq_top (f := toCoeffs N)).2 fun v => ⟨_, toCoeffs_ofCoeffs v⟩, ← LinearMap.range_comp]
    exact Submodule.ext fun v => by rw [Submodule.mem_comap, Submodule.mem_comap, toCoeffs_ofCoeffs, truncated]
  simp only [disc, Submodule.comap_iInf, eq]
  refine le_antisymm (iInf_le_of_le (d + b * N) (sup_le_sup_left (le_iInf fun γ v hv => mem_jets.2 fun j lt =>
    Ideal.pow_le_pow_right (by gcongr) (mem_smul_top.1 hv _)) _)) (le_iInf fun m => sup_le le_sup_left fun v hv => ?_)
  rw [← Finset.univ_sum_single v]
  refine sum_mem fun ⟨γ, j⟩ _ => (((HasOrder.of_mem (hz γ).1 (hz γ).2).pow (N + N)).mul (hr.pow j)).pow_le (m := m)
    (I := (LinearMap.range (truncated z r N) ⊔ 𝔭.asIdeal ^ m • ⊤).comap (LinearMap.single (𝓞 F) (fun _ => 𝓞 F) (γ, j)))
    (Submodule.mem_sup_left (single_mem z r γ j)) (fun x hx => Submodule.mem_sup_right (mem_smul_top.2 fun i => ?_))
    (Ideal.pow_le_pow_right (by linarith) (mem_jets.1 ((Submodule.mem_iInf _).1 hv γ) j j.2))
  by_cases c : i = (γ, j) <;> simp [c, hx]

omit [NumberField F] in
theorem injective (hz : HasDifferent 𝔭.asIdeal z 𝔡) : z.Injective := fun γ γ' eq => by_contra fun ne =>
  (hz γ).2 (by rw [Finset.prod_eq_zero (i := γ') (by simpa using Ne.symm ne) (sub_eq_zero.2 eq)]; exact zero_mem _)

end FontaineMazurTheory.DeRham.Jet.Taylor
