import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Classical NumberField Matrix
open IsDedekindDomain Matrix
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx)
set_option linter.unusedSimpArgs false

noncomputable section
namespace NormFunctor.ParahoricBruhatDecomposition
open TameTaylorWilesSystems.ParahoricHeckeTheory

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {a : ℕ}

def simpleTranspositionBlocks (j0 : Fin a) : Fin a → ℕ := fun i => if i.val ≤ j0.val then i.val else i.val - 1

theorem iwahori_eq_blockParahoric : IwahoriSubgroup₃ v a = ParahoricUnitGroup (Valued.v : Valuation (Fv v) _) fun i : Fin a => i.val := par_eq _
theorem maximalCompact_eq_blockParahoric_zero : Kx v a = ParahoricUnitGroup (Valued.v : Valuation (Fv v) _) fun _ : Fin a => 0 := par_eq _

theorem iwahori_le_parahoric_simpleTransposition (j0 : Fin a) : IwahoriSubgroup₃ v a ≤ TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0) := by
  rw [iwahori_eq_blockParahoric, par_eq]
  exact Pb_le_Pb_of_lt_imp_lt fun i k h => by simp only [simpleTranspositionBlocks] at h; split_ifs at h <;> omega

theorem par_le (b : Fin a → ℕ) : TameTaylorWilesSystems.Par v b ≤ Kx v a := by
  rw [maximalCompact_eq_blockParahoric_zero, par_eq]; exact Pb_le_Pb_of_lt_imp_lt fun i k h => absurd h (lt_irrefl 0)

theorem iwahori_le_Kx : IwahoriSubgroup₃ v a ≤ Kx v a := par_le _

theorem permutationElement_eq_permMatrix_inv (σ : Equiv.Perm (Fin a)) : permutationElement₂ v σ = pw σ⁻¹ := Units.ext rfl

theorem permutationElement_mul₂ (σ τ : Equiv.Perm (Fin a)) : permutationElement₂ v (σ * τ) = permutationElement₂ v σ * permutationElement₂ v τ := by
  rw [permutationElement_eq_permMatrix_inv, permutationElement_eq_permMatrix_inv, permutationElement_eq_permMatrix_inv, _root_.mul_inv_rev, permGL_mul]

theorem permutationElement_one₂ : permutationElement₂ v (1 : Equiv.Perm (Fin a)) = 1 := by rw [permutationElement_eq_permMatrix_inv, inv_one, permGL_one]

theorem permMatrix_mem_Kx (σ : Equiv.Perm (Fin a)) : permutationElement₂ v σ ∈ Kx v a := by
  rw [maximalCompact_eq_blockParahoric_zero, permutationElement_eq_permMatrix_inv, power_mem_aux]; intro i; exact le_rfl

variable {j0 j1 : Fin a} (hj : j1.val = j0.val + 1)
include hj

theorem swap_mem : permutationElement₂ v (Equiv.swap j0 j1) ∈ TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0) := by
  rw [par_eq, permutationElement_eq_permMatrix_inv, power_mem_aux]
  intro i
  rw [Equiv.swap_inv]
  by_cases h0 : i = j0
  · subst h0; rw [Equiv.swap_apply_left]; simp only [simpleTranspositionBlocks]; split_ifs <;> omega
  · by_cases h1 : i = j1
    · subst h1; rw [Equiv.swap_apply_right]; simp only [simpleTranspositionBlocks]; split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]

theorem permutationElement_swap_notMem_iwahori : permutationElement₂ v (Equiv.swap j0 j1) ∉ IwahoriSubgroup₃ v a := by
  rw [iwahori_eq_blockParahoric, permutationElement_eq_permMatrix_inv, power_mem_aux]
  intro h
  have := h j1
  rw [Equiv.swap_inv, Equiv.swap_apply_right] at this
  omega


omit hj in
theorem sub_small {x y : Fv v} (hx : Valued.v x < 1) (hy : Valued.v y < 1) : Valued.v (x - y) < 1 := by
  rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem inv_prm_swap_eq_pw : (permutationElement₂ v (Equiv.swap j0 j1))⁻¹ = pw (Equiv.swap j0 j1) := by
  rw [permutationElement_eq_permMatrix_inv, Equiv.swap_inv, ← permGL_inv, Equiv.swap_inv]

theorem decP {p : Gv v a} (hp : p ∈ TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)) (hn : p ∉ IwahoriSubgroup₃ v a) :
    ∃ c ∈ IwahoriSubgroup₃ v a, (permutationElement₂ v (Equiv.swap j0 j1))⁻¹ * (c⁻¹ * p) ∈ IwahoriSubgroup₃ v a := by
  have j01 : j0 ≠ j1 := fun h => by rw [h] at hj; omega
  have hpP := hp
  rw [par_eq] at hp
  have hp' := mem_Pb'.1 hp
  have hbad : ¬ Valued.v (p.val j1 j0) < 1 := by
    intro hlt; apply hn; rw [iwahori_eq_blockParahoric, mem_Pb']
    refine ⟨hp'.1, fun i k hik => ?_⟩
    by_cases e : i = j1 ∧ k = j0
    · obtain ⟨rfl, rfl⟩ := e; exact hlt
    · have : ¬ (i.val = j1.val ∧ k.val = j0.val) := fun h => e ⟨Fin.ext h.1, Fin.ext h.2⟩
      exact hp'.2 i k (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega)
  have h1 : Valued.v (p.val j1 j0) = 1 := le_antisymm (hp'.1 j1 j0).1 (not_lt.1 hbad)
  have hne : p.val j1 j0 ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
  set t := p.val j0 j0 / p.val j1 j0 with ht_def
  have ht : Valued.v t ≤ 1 := valuation_div_le_one hne (by rw [h1]; exact (hp'.1 j0 j0).1)
  set cv : Fin a → Fv v := Pi.single j0 t with hcv
  have hc : cv j1 = 0 := by rw [hcv, Pi.single_apply, if_neg j01.symm]
  have hcv0 : ∀ i, i ≠ j0 → cv i = 0 := fun i h => by rw [hcv, Pi.single_apply, if_neg h]
  have hcI : uL cv j1 hc 1 ∈ IwahoriSubgroup₃ v a := by
    rw [iwahori_eq_blockParahoric]
    refine rowOperation_mem_iwahori cv j1 hc (fun i => ?_) (fun i hi => ?_) 1 (map_one _)
    · by_cases e : i = j0
      · subst e; rw [hcv, Pi.single_eq_same]; exact ht
      · rw [hcv0 i e]; simp
    · rw [hcv0 i (fun e => by rw [e] at hi; exact absurd hi (by rw [Fin.lt_def]; omega))]; simp
  refine ⟨uL cv j1 hc 1, hcI, ?_⟩
  set g := (permutationElement₂ v (Equiv.swap j0 j1))⁻¹ * ((uL cv j1 hc 1)⁻¹ * p) with hg
  have hgP : g ∈ ParahoricUnitGroup (Valued.v : Valuation (Fv v) _) (simpleTranspositionBlocks j0) := by
    have := (TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).mul_mem ((TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).inv_mem (swap_mem hj))
      ((TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).mul_mem ((TameTaylorWilesSystems.Par v (simpleTranspositionBlocks j0)).inv_mem (iwahori_le_parahoric_simpleTransposition j0 hcI)) hpP)
    rwa [par_eq] at this
  have hent : ∀ i k, g.val i k = p.val (Equiv.swap j0 j1 i) k - cv (Equiv.swap j0 j1 i) * p.val j1 k := by
    intro i k
    rw [hg, inv_prm_swap_eq_pw hj, uL_inv_eq_uL_neg, Units.val_mul, Matrix.mul_apply]
    simp only [permGL_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Units.val_mul, uL_neg_one_mul_apply]
  rw [iwahori_eq_blockParahoric, mem_parahoricUnitGroup]
  refine ⟨⟨hgP.1.1, fun i k hik => ?_⟩, hgP.2⟩
  simp only at hik
  rw [hent]
  by_cases hi1 : i = j1
  · subst hi1
    rw [Equiv.swap_apply_right, hcv, Pi.single_eq_same]
    by_cases hk : k = j0
    · subst hk; rw [ht_def, dc2 hne, map_zero]; exact zero_lt_one
    · have hk' : k.val < j0.val := by
        have : k.val ≠ j0.val := fun h => hk (Fin.ext h)
        omega
      refine sub_small (hp'.2 _ _ (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega)) ?_
      rw [map_mul]
      exact mul_lt_r ht (hp'.2 _ _ (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega))
  · by_cases hi0 : i = j0
    · subst hi0
      rw [Equiv.swap_apply_left, hc, zero_mul, sub_zero]
      exact hp'.2 _ _ (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega)
    · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1, hcv0 i hi0, zero_mul, sub_zero]
      have a0 : i.val ≠ j0.val := fun h => hi0 (Fin.ext h)
      have a1 : i.val ≠ j1.val := fun h => hi1 (Fin.ext h)
      exact hp'.2 _ _ (by simp only [simpleTranspositionBlocks]; split_ifs <;> omega)

omit hj in
theorem bruhat_K {g : Gv v a} (hg : g ∈ Kx v a) :
    ∃ u1 ∈ IwahoriSubgroup₃ v a, ∃ π : Equiv.Perm (Fin a), ∃ u2 ∈ IwahoriSubgroup₃ v a, g = u1 * permutationElement₂ v π * u2 := by
  obtain ⟨u, hu, n, ⟨π, hπ⟩, v', hv', rfl⟩ := bruhat (w := (Valued.v : Valuation (Fv v) _)) g
  have huI : u ∈ IwahoriSubgroup₃ v a := by rw [iwahori_eq_blockParahoric]; exact hu
  have hvI : v' ∈ IwahoriSubgroup₃ v a := by rw [iwahori_eq_blockParahoric]; exact hv'
  have hn : n ∈ Kx v a := by
    have := (Kx v a).mul_mem ((Kx v a).mul_mem ((Kx v a).inv_mem (iwahori_le_Kx huI)) hg)
      ((Kx v a).inv_mem (iwahori_le_Kx hvI))
    convert this using 1; group
  set D := (permutationElement₂ v π)⁻¹ * n with hD_def
  have hD : D ∈ Kx v a := (Kx v a).mul_mem ((Kx v a).inv_mem (permMatrix_mem_Kx π)) hn
  have hDent : ∀ i k, D.val i k = n.val (π i) k := by
    intro i k
    rw [hD_def, permutationElement_eq_permMatrix_inv, permGL_inv, inv_inv, Units.val_mul, Matrix.mul_apply]
    simp only [permGL_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hDI : D ∈ IwahoriSubgroup₃ v a := by
    rw [maximalCompact_eq_blockParahoric_zero, mem_Pb'] at hD
    rw [iwahori_eq_blockParahoric, mem_Pb']
    refine ⟨hD.1, fun i k hik => ?_⟩
    rw [hDent, hπ (π i) k (fun h => by
      have := π.injective h; rw [this] at hik; exact lt_irrefl _ hik)]
    simp
  refine ⟨u, huI, π, D * v', (IwahoriSubgroup₃ v a).mul_mem hDI hvI, ?_⟩
  rw [hD_def]; group

omit hj in
theorem prm_mem_closure_simple_transpositions (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    permutationElement₂ v π ∈ Subgroup.closure (Set.range fun j : Fin n => permutationElement₂ v (Equiv.swap j.castSucc j.succ)) := by
  let φ : Equiv.Perm (Fin (n + 1)) →* Gv v (n + 1) :=
    { toFun := permutationElement₂ v, map_one' := permutationElement_one₂, map_mul' := permutationElement_mul₂ }
  have hπ : π ∈ Submonoid.closure (Set.range fun j : Fin n => Equiv.swap j.castSucc j.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  have := Submonoid.mem_map_of_mem φ hπ
  rw [MonoidHom.map_mclosure] at this
  refine (Submonoid.closure_le (S := (Subgroup.closure _).toSubmonoid).2 ?_) this
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact Subgroup.subset_closure ⟨j, rfl⟩

end NormFunctor.ParahoricBruhatDecomposition
end
end
section

open TameTaylorWilesSystems (cap)
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.HeckeOrbitSumProduct
section gen
variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)

def psi (V : Subgroup 𝒢) (x : N) (p : 𝒢 ⧸ V) : N := ρ p.out x
def orb (U V : Subgroup 𝒢) (g : 𝒢) : Set (𝒢 ⧸ V) := {p | ∃ u ∈ U, ((u * g : 𝒢) : 𝒢 ⧸ V) = p}
def translatedCoset (U V : Subgroup 𝒢) (g : 𝒢) (c : U ⧸ cap U V g) : 𝒢 ⧸ V := (((c.out : U) : 𝒢) * g : 𝒢)

variable {ρ}
theorem fix_apply {V : Subgroup 𝒢} {x : N} (hx : x ∈ fixedVectors₂ ρ V) {u : 𝒢} (hu : u ∈ V) : ρ u x = x := by
  have h := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hx u) hu
  have h2 : (ρ u - 1) x = 0 := h
  simpa [sub_eq_zero] using h2
theorem mem_fix {V : Subgroup 𝒢} {x : N} (h : ∀ u ∈ V, ρ u x = x) : x ∈ fixedVectors₂ ρ V := by
  refine (Submodule.mem_iInf _).2 fun u => (Submodule.mem_iInf _).2 fun hu => ?_
  have : (ρ u - 1) x = 0 := by simp [h u hu]
  exact this
theorem psi_mk {V : Subgroup 𝒢} {x : N} (hx : x ∈ fixedVectors₂ ρ V) (h : 𝒢) :
    psi ρ V x (h : 𝒢 ⧸ V) = ρ h x := by
  have e : (Quotient.out (h : 𝒢 ⧸ V))⁻¹ * h ∈ V := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have e2 : h = Quotient.out (h : 𝒢 ⧸ V) * ((Quotient.out (h : 𝒢 ⧸ V))⁻¹ * h) := by group
  conv_rhs => rw [e2, map_mul, Module.End.mul_apply, fix_apply hx e]
  rfl
theorem mem_cap {U V : Subgroup 𝒢} {g : 𝒢} {x : U} : x ∈ cap U V g ↔ g⁻¹ * (x : 𝒢) * g ∈ V := by
  unfold cap
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    have : (x : 𝒢) = g * y * g⁻¹ := by rw [← e]; rfl
    rw [this]; convert hy using 1; group
  · intro h
    exact ⟨_, h, by simp [MulAut.conj_apply]; group⟩
theorem out_mk {U : Subgroup 𝒢} (C : Subgroup U) (u : U) : ∃ a ∈ C, (Quotient.out (u : U ⧸ C) : U) = u * a := by
  have e : u⁻¹ * Quotient.out (u : U ⧸ C) ∈ C := QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  exact ⟨_, e, by group⟩
theorem translatedCoset_injective (U V : Subgroup 𝒢) (g : 𝒢) : Function.Injective (translatedCoset U V g) := by
  intro c c' e
  have h := QuotientGroup.eq.1 e
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
  refine QuotientGroup.eq.2 (mem_cap.2 ?_)
  convert h using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
theorem range_cmap_eq_orb (U V : Subgroup 𝒢) (g : 𝒢) : Set.range (translatedCoset U V g) = orb U V g := by
  ext p
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, (c.out : U).2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨((⟨u, hu⟩ : U) : U ⧸ cap U V g), ?_⟩
    obtain ⟨a, ha, e⟩ := out_mk (cap U V g) ⟨u, hu⟩
    unfold translatedCoset
    rw [e]
    refine QuotientGroup.eq.2 ?_
    have := (Subgroup.inv_mem _ (mem_cap.1 ha))
    convert this using 1
    simp only [Subgroup.coe_mul]; group
theorem heckeOperator_eq_finsum_quotient (U V : Subgroup 𝒢) (g : 𝒢) [Finite (U ⧸ cap U V g)] (x : N) :
    hkG ρ U V g x = ∑ᶠ c : U ⧸ cap U V g, ρ (((c.out : U) : 𝒢) * g) x := by
  have := Fintype.ofFinite (U ⧸ cap U V g)
  unfold hkG
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
theorem heckeOperator_eq_finsum_orbit (U V : Subgroup 𝒢) (g : 𝒢) [Finite (U ⧸ cap U V g)] {x : N} (hx : x ∈ fixedVectors₂ ρ V) :
    hkG ρ U V g x = ∑ᶠ p ∈ orb U V g, psi ρ V x p := by
  rw [heckeOperator_eq_finsum_quotient, ← range_cmap_eq_orb, finsum_mem_range (translatedCoset_injective U V g)]
  exact finsum_congr fun c => (psi_mk hx _).symm
theorem orb_finite (U V : Subgroup 𝒢) (g : 𝒢) [Finite (U ⧸ cap U V g)] : (orb U V g).Finite := by
  rw [← range_cmap_eq_orb]; exact Set.finite_range _
theorem heckeOperator_trans (U V W : Subgroup 𝒢) (a b : 𝒢) [Finite (U ⧸ cap U V a)] [Finite (V ⧸ cap V W b)]
    [Finite (U ⧸ cap U W (a * b))] {x : N} (hx : x ∈ fixedVectors₂ ρ W)
    (hd : ∀ c c' : U ⧸ cap U V a, ∀ v ∈ V, ∀ v' ∈ V,
      ((((c.out : U) : 𝒢) * a * (v * b) : 𝒢) : 𝒢 ⧸ W) = (((c'.out : U) : 𝒢) * a * (v' * b) : 𝒢) → c = c')
    (hs : ∀ u ∈ U, ∀ v ∈ V, ∃ u' ∈ U, ((u * a * (v * b) : 𝒢) : 𝒢 ⧸ W) = (u' * (a * b) : 𝒢)) :
    hkG ρ U V a (hkG ρ V W b x) = hkG ρ U W (a * b) x := by
  have := Fintype.ofFinite (U ⧸ cap U V a)
  have := Fintype.ofFinite (V ⧸ cap V W b)
  let F : (U ⧸ cap U V a) × (V ⧸ cap V W b) → 𝒢 ⧸ W := fun z =>
    ((((z.1.out : U) : 𝒢) * a * (((z.2.out : V) : 𝒢) * b) : 𝒢) : 𝒢 ⧸ W)
  have inj : Function.Injective F := by
    rintro ⟨c, d⟩ ⟨c', d'⟩ e
    have e1 : c = c' := hd c c' _ (d.out : V).2 _ (d'.out : V).2 e
    subst e1
    have : d = d' := translatedCoset_injective V W b (QuotientGroup.eq.2 (by
      have h := QuotientGroup.eq.1 e
      convert h using 1; group))
    rw [this]
  have rng : Set.range F = orb U W (a * b) := by
    ext p
    constructor
    · rintro ⟨⟨c, d⟩, rfl⟩
      obtain ⟨u', hu', e⟩ := hs _ (c.out : U).2 _ (d.out : V).2
      exact ⟨u', hu', e.symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨a0, ha0, e⟩ := out_mk (cap U V a) ⟨u, hu⟩
      have hv := Subgroup.inv_mem _ (mem_cap.1 ha0)
      obtain ⟨a1, ha1, e1⟩ := out_mk (cap V W b) ⟨_, hv⟩
      refine ⟨⟨((⟨u, hu⟩ : U) : U ⧸ cap U V a), (((⟨_, hv⟩ : V)) : V ⧸ cap V W b)⟩, ?_⟩
      simp only [F]
      rw [e, e1]
      refine QuotientGroup.eq.2 ?_
      have := Subgroup.inv_mem _ (mem_cap.1 ha1)
      convert this using 1
      simp only [Subgroup.coe_mul]; group
  rw [heckeOperator_eq_finsum_orbit U W (a * b) hx, ← rng, finsum_mem_range inj, heckeOperator_eq_finsum_quotient U V a, heckeOperator_eq_finsum_quotient V W b]
  simp only [finsum_eq_sum_of_fintype, map_sum, Fintype.sum_prod_type, F, psi_mk hx, map_mul,
    Module.End.mul_apply]
theorem trans_left {U V W : Subgroup 𝒢} (g : 𝒢) [Finite (U ⧸ cap U V 1)] [Finite (V ⧸ cap V W g)]
    [Finite (U ⧸ cap U W g)] {x : N} (hx : x ∈ fixedVectors₂ ρ W) (hVU : V ≤ U)
    (hc : ∀ h ∈ U, g⁻¹ * h * g ∈ W → h ∈ V) :
    hkG ρ U V 1 (hkG ρ V W g x) = hkG ρ U W g x := by
  have : Finite (U ⧸ cap U W (1 * g)) := by rwa [one_mul]
  have := heckeOperator_trans (ρ := ρ) U V W 1 g hx ?_ ?_
  · rwa [one_mul] at this
  · intro c c' v hv v' hv' e
    have h := QuotientGroup.eq.1 e
    have h1 : v⁻¹ * (((c.out : U) : 𝒢)⁻¹ * ((c'.out : U) : 𝒢)) * v' ∈ V :=
      hc _ (U.mul_mem (U.mul_mem (U.inv_mem (hVU hv)) (U.mul_mem (U.inv_mem (c.out : U).2) (c'.out : U).2)) (hVU hv'))
        (by convert h using 1; group)
    have h2 : ((c.out : U) : 𝒢)⁻¹ * ((c'.out : U) : 𝒢) ∈ V := by
      have := V.mul_mem (V.mul_mem hv h1) (V.inv_mem hv')
      convert this using 1; group
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
    refine QuotientGroup.eq.2 (mem_cap.2 ?_)
    simpa using h2
  · intro u hu v hv
    exact ⟨u * v, U.mul_mem hu (hVU hv), by congr 1; group⟩
theorem trans_right {U V W : Subgroup 𝒢} (g : 𝒢) [Finite (U ⧸ cap U V g)] [Finite (V ⧸ cap V W 1)]
    [Finite (U ⧸ cap U W g)] {x : N} (hx : x ∈ fixedVectors₂ ρ W) (hWV : W ≤ V)
    (hc : ∀ v ∈ V, ∃ u ∈ U, ∃ w ∈ W, g * v = u * g * w) :
    hkG ρ U V g (hkG ρ V W 1 x) = hkG ρ U W g x := by
  have : Finite (U ⧸ cap U W (g * 1)) := by rwa [mul_one]
  have := heckeOperator_trans (ρ := ρ) U V W g 1 hx ?_ ?_
  · rwa [mul_one] at this
  · intro c c' v hv v' hv' e
    have h := QuotientGroup.eq.1 e
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']
    refine QuotientGroup.eq.2 (mem_cap.2 ?_)
    have := V.mul_mem (V.mul_mem hv (hWV h)) (V.inv_mem hv')
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  · intro u hu v hv
    obtain ⟨u', hu', w, hw, e⟩ := hc v hv
    refine ⟨u * u', U.mul_mem hu hu', QuotientGroup.eq.2 ?_⟩
    have : (u * g * (v * 1))⁻¹ * (u * u' * (g * 1)) = w⁻¹ := by
      have : g * v * w⁻¹ = u' * g := by rw [e]; group
      calc _ = (g * v)⁻¹ * (u' * g) := by group
        _ = _ := by rw [← this]; group
    rw [this]; exact W.inv_mem hw
theorem heckeOperator_doubleCoset_congr {U V : Subgroup 𝒢} {k k' : 𝒢} (g : 𝒢) (hk : k ∈ U) (hk' : k' ∈ V) [Finite (U ⧸ cap U V g)]
    [Finite (U ⧸ cap U V (k * g * k'))] {x : N} (hx : x ∈ fixedVectors₂ ρ V) :
    hkG ρ U V (k * g * k') x = hkG ρ U V g x := by
  rw [heckeOperator_eq_finsum_orbit _ _ _ hx, heckeOperator_eq_finsum_orbit _ _ _ hx]
  have : orb U V (k * g * k') = orb U V g := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * k, U.mul_mem hu hk, QuotientGroup.eq.2 (by
        convert hk' using 1; group)⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * k⁻¹, U.mul_mem hu (U.inv_mem hk), QuotientGroup.eq.2 (by
        have := V.inv_mem hk'; convert this using 1; group)⟩
  rw [this]
theorem heckeOperator_one_eq_sum_doubleCosets {ι : Type} [Fintype ι] {K I : Subgroup 𝒢} (t : ι → 𝒢) [Finite (K ⧸ cap K I 1)]
    [∀ i, Finite (I ⧸ cap I I (t i))] {x : N} (hx : x ∈ fixedVectors₂ ρ I) (hI : I ≤ K) (ht : ∀ i, t i ∈ K)
    (hc : ∀ k ∈ K, ∃ i, ∃ u ∈ I, ∃ v ∈ I, k = u * t i * v)
    (hd : ∀ i j, ∀ u ∈ I, ∀ v ∈ I, ∀ u' ∈ I, ∀ v' ∈ I, u * t i * v = u' * t j * v' → i = j) :
    hkG ρ K I 1 x = ∑ i, hkG ρ I I (t i) x := by
  have e : orb K I 1 = ⋃ i, orb I I (t i) := by
    ext p
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨i, u, hu, v, hv, rfl⟩ := hc k hk
      exact ⟨i, u, hu, QuotientGroup.eq.2 (by
        have := I.inv_mem hv
        have := I.inv_mem this
        convert hv using 1; group)⟩
    · rintro ⟨i, u, hu, rfl⟩
      exact ⟨u * t i, K.mul_mem (hI hu) (ht i), by rw [mul_one]⟩
  have dj : Pairwise (Function.onFun Disjoint fun i => orb I I (t i)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro p ⟨u, hu, rfl⟩ ⟨u', hu', e'⟩
    have h := QuotientGroup.eq.1 e'
    exact hij (hd i j u hu 1 I.one_mem u' hu' _ h (by group))
  rw [heckeOperator_eq_finsum_orbit _ _ _ hx, e, finsum_mem_iUnion dj fun i => orb_finite I I (t i), finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => (heckeOperator_eq_finsum_orbit _ _ _ hx).symm
end gen
section prod
variable {T J N : Type} [CommRing T] [DecidableEq J] {H : J → Type} [∀ j, Group (H j)] [AddCommGroup N] [Module T N]
  {ρ : Representation T (∀ j, H j) N}
theorem heckeOperator_pi_mulSingle (U : ∀ j, Subgroup (H j)) (i : J) (g : H i)
    [Finite (Subgroup.pi Set.univ U ⧸ cap (Subgroup.pi Set.univ U) (Subgroup.pi Set.univ U) (Pi.mulSingle i g))]
    [Finite (U i ⧸ cap (U i) (U i) g)] {x : N} (hx : x ∈ fixedVectors₂ ρ (Subgroup.pi Set.univ U)) :
    hkG ρ (Subgroup.pi Set.univ U) (Subgroup.pi Set.univ U) (Pi.mulSingle i g) x =
      hkG (ρ.comp (MonoidHom.mulSingle H i)) (U i) (U i) g x := by
  set P := Subgroup.pi Set.univ U with hP
  let e := MonoidHom.mulSingle H i
  have eP : ∀ {h : H i}, h ∈ U i → e h ∈ P := fun {h} hh j _ => by
    by_cases c : j = i
    · subst c; simpa [e] using hh
    · simp [e, Pi.mulSingle_eq_of_ne c]
  have hx' : x ∈ fixedVectors₂ (ρ.comp e) (U i) := mem_fix fun u hu => fix_apply hx (eP hu)
  let jj : H i ⧸ U i → (∀ j, H j) ⧸ P := fun p => ((e p.out : ∀ j, H j) : (∀ j, H j) ⧸ P)
  have jmk : ∀ h : H i, jj (h : H i ⧸ U i) = ((e h : ∀ j, H j) : (∀ j, H j) ⧸ P) := fun h => by
    have c : (Quotient.out (h : H i ⧸ U i))⁻¹ * h ∈ U i := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    refine QuotientGroup.eq.2 ?_
    have := eP c
    simpa [map_mul, map_inv] using this
  have inj : Function.Injective jj := by
    intro p p' h
    rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' p', jmk, jmk] at h
    rw [← QuotientGroup.out_eq' p, ← QuotientGroup.out_eq' p']
    refine QuotientGroup.eq.2 ?_
    have := QuotientGroup.eq.1 h i (Set.mem_univ i)
    simpa [e] using this
  have img : orb P P (Pi.mulSingle i g) = jj '' orb (U i) (U i) g := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨_, ⟨u i, hu i (Set.mem_univ i), rfl⟩, ?_⟩
      rw [jmk]
      refine QuotientGroup.eq.2 ?_
      have : (e (u i * g))⁻¹ * (u * Pi.mulSingle i g) = Function.update u i 1 := by
        ext j
        by_cases c : j = i
        · subst c; simp [e]
        · simp [e, Pi.mulSingle_eq_of_ne c, Function.update_of_ne c]
      rw [this]
      intro j _
      by_cases c : j = i
      · subst c; simp
      · simpa [Function.update_of_ne c] using hu j (Set.mem_univ j)
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨e u, eP hu, ?_⟩
      rw [jmk, map_mul]; rfl
  rw [heckeOperator_eq_finsum_orbit _ _ _ hx, heckeOperator_eq_finsum_orbit _ _ _ hx', img, finsum_mem_image inj.injOn]
  refine finsum_congr fun p => finsum_congr fun hp => ?_
  rw [← QuotientGroup.out_eq' p, jmk, psi_mk hx, psi_mk hx']
  rfl
end prod
end NormFunctor.HeckeOrbitSumProduct
end
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon)
open TameTaylorWilesSystems.ParahoricHeckeTheory (Rb ParahoricUnitGroup IsMonomialMatrix₃ dg pw)
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NormFunctor.MonomialFactorization
section val
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}
def HasDiagonalPowersModMaximal (w : Valuation F Γ) (M : ℕ) (g : GL (Fin a) F) : Prop := ∀ i, ∃ y : F, w y = 1 ∧ w (g.val i i - y ^ M) < 1

abbrev StandardIwahori (w : Valuation F Γ) (a : ℕ) : Subgroup (GL (Fin a) F) := ParahoricUnitGroup w fun i : Fin a => i.val

theorem diag_mul {x y : Matrix (Fin a) (Fin a) F} (hx : x ∈ Rb w fun i : Fin a => i.val)
    (hy : y ∈ Rb w fun i : Fin a => i.val) (i : Fin a) : w ((x * y) i i - x i i * y i i) < 1 := by
  have e : (x * y) i i - x i i * y i i = ∑ k ∈ Finset.univ.erase i, x i k * y k i := by
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
  have hne : k ≠ i := Finset.ne_of_mem_erase hk
  rw [map_mul]
  rcases lt_or_gt_of_ne hne with h | h
  · exact TameTaylorWilesSystems.ParahoricHeckeTheory.mul_lt_l (hx.2 i k h) (hy.1 k i)
  · exact TameTaylorWilesSystems.ParahoricHeckeTheory.mul_lt_r (hx.1 i k) (hy.2 k i h)
theorem diag_inv {g : GL (Fin a) F} (h : g ∈ StandardIwahori w a) (i : Fin a) : w (g.val i i * g⁻¹.val i i - 1) < 1 := by
  have := diag_mul h.1 ((StandardIwahori w a).inv_mem h).1 i
  have e : (g.val * g⁻¹.val) i i = 1 := by
    have : g.val * g⁻¹.val = 1 := g.mul_inv
    rw [this]; simp
  rw [e, ← Valuation.map_neg] at this
  simpa using this
theorem diag_unit {g : GL (Fin a) F} (h : g ∈ StandardIwahori w a) (i : Fin a) : w (g.val i i) = 1 := by
  have h1 := diag_inv h i
  have h2 : w (g.val i i * g⁻¹.val i i) = 1 := by
    have := Valuation.map_one_sub_of_lt w (x := 1 - g.val i i * g⁻¹.val i i) (by
      rw [← Valuation.map_neg]; simpa using h1)
    simpa using this
  rw [map_mul] at h2
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.eq_one_of_mul (h.1.1 i i) (((StandardIwahori w a).inv_mem h).1.1 i i) h2
theorem powerDiagonal_mul_of_mem_standardIwahori {M : ℕ} {x y : GL (Fin a) F} (hx : x ∈ StandardIwahori w a) (hy : y ∈ StandardIwahori w a) (dx : HasDiagonalPowersModMaximal w M x) (dy : HasDiagonalPowersModMaximal w M y) :
    HasDiagonalPowersModMaximal w M (x * y) := fun i => by
  obtain ⟨c, hc, ec⟩ := dx i
  obtain ⟨d, hd, ed⟩ := dy i
  refine ⟨c * d, by simp [hc, hd], ?_⟩
  have e : (x * y).val i i - (c * d) ^ M = ((x.val * y.val) i i - x.val i i * y.val i i) +
      (x.val i i * (y.val i i - d ^ M) + (x.val i i - c ^ M) * d ^ M) := by
    rw [mul_pow, Units.val_mul]; ring
  rw [e]
  refine Valuation.map_add_lt _ (diag_mul hx.1 hy.1 i) (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, diag_unit hx, one_mul]; exact ed
  · rw [map_mul, map_pow, hd, one_pow, mul_one]; exact ec
theorem powerDiagonal_inv_of_mem_standardIwahori {M : ℕ} {x : GL (Fin a) F} (hx : x ∈ StandardIwahori w a) (dx : HasDiagonalPowersModMaximal w M x) : HasDiagonalPowersModMaximal w M x⁻¹ := fun i => by
  obtain ⟨c, hc, ec⟩ := dx i
  have c0 : c ≠ 0 := fun e => by simp [e] at hc
  refine ⟨c⁻¹, by simp [hc], ?_⟩
  have hM : c⁻¹ ^ M * c ^ M = 1 := by rw [← mul_pow, inv_mul_cancel₀ c0, one_pow]
  have e : x⁻¹.val i i - c⁻¹ ^ M = (c⁻¹ ^ M) * (-((x.val i i - c ^ M) * x⁻¹.val i i) +
      (x.val i i * x⁻¹.val i i - 1)) := by
    linear_combination (-x⁻¹.val i i) * hM
  rw [e, map_mul, map_pow, map_inv₀, hc, inv_one, one_pow, one_mul]
  refine Valuation.map_add_lt _ ?_ (diag_inv hx i)
  rw [Valuation.map_neg, map_mul]
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.mul_lt_l ec (((StandardIwahori w a).inv_mem hx).1.1 i i)
theorem powerDiagonal_one {M : ℕ} : HasDiagonalPowersModMaximal w M (1 : GL (Fin a) F) := fun i => ⟨1, by simp, by simp⟩
def IwahoriPowerDiagonalSubgroup (w : Valuation F Γ) (a M : ℕ) : Subgroup (GL (Fin a) F) where
  carrier := {g | g ∈ StandardIwahori w a ∧ HasDiagonalPowersModMaximal w M g}
  mul_mem' := fun hx hy => ⟨(StandardIwahori w _).mul_mem hx.1 hy.1, powerDiagonal_mul_of_mem_standardIwahori hx.1 hy.1 hx.2 hy.2⟩
  one_mem' := ⟨(StandardIwahori w _).one_mem, powerDiagonal_one⟩
  inv_mem' := fun hx => ⟨(StandardIwahori w _).inv_mem hx.1, powerDiagonal_inv_of_mem_standardIwahori hx.1 hx.2⟩
theorem mon_col {g : GL (Fin a) F} {π : Equiv.Perm (Fin a)} (h : ∀ i j, i ≠ π j → g.val i j = 0) (j : Fin a) :
    g.val (π j) j ≠ 0 := by
  intro e
  have : (g⁻¹.val * g.val) j j = 1 := by
    have : g⁻¹.val * g.val = 1 := g.inv_mul
    rw [this]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_zero] at this
  · exact zero_ne_one this
  · intro k _
    by_cases c : k = π j
    · rw [c, e, mul_zero]
    · rw [h k j c, mul_zero]
theorem mon_diag {g x y : GL (Fin a) F} {π : Equiv.Perm (Fin a)} (h : ∀ i j, i ≠ π j → g.val i j = 0)
    (e : g * y = x * g) (j : Fin a) : x.val (π j) (π j) = y.val j j := by
  have e1 : (g.val * y.val) (π j) j = (x.val * g.val) (π j) j := by
    rw [← Units.val_mul, ← Units.val_mul, e]
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j, Finset.sum_eq_single (π j)] at e1
  · have := mon_col h j
    rw [mul_comm] at e1
    exact (mul_right_cancel₀ this e1).symm
  · intro k _ c; rw [h k j c, mul_zero]
  · simp
  · intro k _ c
    rw [h _ k fun e' => c (π.injective e').symm, zero_mul]
  · simp
theorem mon_mem {g h : GL (Fin a) F} {M : ℕ} (hg : IsMonomialMatrix₃ g) (hh : h ∈ StandardIwahori w a) (d : g⁻¹ * h * g ∈ IwahoriPowerDiagonalSubgroup w a M) :
    h ∈ IwahoriPowerDiagonalSubgroup w a M := by
  obtain ⟨π, hπ⟩ := hg
  refine ⟨hh, fun i => ?_⟩
  obtain ⟨y, hy, e⟩ := d.2 (π.symm i)
  have := mon_diag (x := h) (y := g⁻¹ * h * g) hπ (by group) (π.symm i)
  rw [Equiv.apply_symm_apply] at this
  exact ⟨y, hy, by rwa [this]⟩
theorem mon_fac {g v : GL (Fin a) F} {M : ℕ} (hg : IsMonomialMatrix₃ g) (hv : v ∈ StandardIwahori w a) :
    ∃ u ∈ StandardIwahori w a, ∃ k ∈ IwahoriPowerDiagonalSubgroup w a M, g * v = u * g * k := by
  obtain ⟨π, hπ⟩ := hg.conj
  let t : Fin a → Fˣ := fun i => Units.mk0 (v.val i i) fun e => by
    have := diag_unit hv i; simp [e] at this
  have ht : ∀ i, w (t i) = 1 := fun i => diag_unit hv i
  have e1 : g⁻¹ * dg (t ∘ π.symm) * g = dg t := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, hπ, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂]
    exact congrArg Matrix.diagonal (funext fun i => by simp)
  have ku : (dg t)⁻¹ * v ∈ StandardIwahori w a := (StandardIwahori w a).mul_mem ((StandardIwahori w a).inv_mem (TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_mem_parahoricUnitGroup_iff.2 ht)) hv
  refine ⟨dg (t ∘ π.symm), TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_mem_parahoricUnitGroup_iff.2 fun i => ht _, (dg t)⁻¹ * v, ⟨ku, fun i => ⟨1, by simp, ?_⟩⟩, ?_⟩
  · have : ((dg t)⁻¹ * v).val i i = 1 := by
      rw [← map_inv, Units.val_mul, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂]
      simp only [Matrix.diagonal_mul, Pi.inv_apply, t]
      exact Units.inv_mul (t i)
    simp [this]
  · rw [← e1]; group
end val
end NormFunctor.MonomialFactorization
end
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon Par)
open TameTaylorWilesSystems.ParahoricHeckeTheory (Rb ParahoricUnitGroup IsMonomialMatrix₃ dg pw)
open NormFunctor.MonomialFactorization (StandardIwahori IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal)
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NormFunctor.PermutationDoubleCosets
section val
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {a : ℕ}
theorem valuationIwahori_le_blockParahoric_zero : StandardIwahori w a ≤ ParahoricUnitGroup w fun _ => 0 := TameTaylorWilesSystems.ParahoricHeckeTheory.Pb_le_Pb_of_lt_imp_lt fun i j e => absurd e (lt_irrefl _)
theorem mon_unit {n : GL (Fin a) F} {π : Equiv.Perm (Fin a)} (h : ∀ i j, i ≠ π j → n.val i j = 0)
    (hn : n ∈ ParahoricUnitGroup w fun _ => 0) (j : Fin a) : w (n.val (π j) j) = 1 := by
  have e : (n⁻¹.val * n.val) j j = 1 := by
    have : n⁻¹.val * n.val = 1 := n.inv_mul
    rw [this]; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (π j) (fun k _ c => by rw [h k j c, mul_zero]) (by simp)] at e
  have e2 := congrArg w e
  rw [map_mul, map_one, mul_comm] at e2
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.eq_one_of_mul (hn.1.1 _ _) (((ParahoricUnitGroup w _).inv_mem hn).1.1 _ _) e2
theorem b1 {k : GL (Fin a) F} (hk : k ∈ ParahoricUnitGroup w fun _ => 0) :
    ∃ σ : Equiv.Perm (Fin a), ∃ u ∈ StandardIwahori w a, ∃ v ∈ StandardIwahori w a, k = u * pw σ * v := by
  obtain ⟨u, hu, n, ⟨π, hπ⟩, v, hv, e⟩ := TameTaylorWilesSystems.ParahoricHeckeTheory.bruhat (w := w) k
  have hn : n ∈ ParahoricUnitGroup w fun _ => 0 := by
    have : n = u⁻¹ * k * v⁻¹ := by rw [e]; group
    rw [this]
    exact (ParahoricUnitGroup w _).mul_mem ((ParahoricUnitGroup w _).mul_mem ((ParahoricUnitGroup w _).inv_mem (valuationIwahori_le_blockParahoric_zero hu)) hk) ((ParahoricUnitGroup w _).inv_mem (valuationIwahori_le_blockParahoric_zero hv))
  let s : Fin a → Fˣ := fun i => Units.mk0 (n.val i (π.symm i)) fun c => by
    have := mon_unit hπ hn (π.symm i)
    rw [Equiv.apply_symm_apply, c] at this
    simp at this
  have hs : ∀ i, w (s i) = 1 := fun i => by
    have := mon_unit hπ hn (π.symm i)
    rwa [Equiv.apply_symm_apply] at this
  have en : n = dg s * pw π.symm := by
    refine Units.ext ?_
    ext i j
    rw [Units.val_mul, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_val₂, Matrix.diagonal_mul, TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_apply]
    by_cases c : i = π j
    · subst c; simp [s]
    · rw [hπ i j c, if_neg fun e' => c (by rw [← e']; simp)]; simp
  refine ⟨π.symm, u * dg s, (StandardIwahori w a).mul_mem hu (TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalGL_mem_parahoricUnitGroup_iff.2 hs), v, hv, ?_⟩
  rw [e, en]; group
theorem b2 {σ τ : Equiv.Perm (Fin a)} {u v u' v' : GL (Fin a) F} (hu : u ∈ StandardIwahori w a) (hv : v ∈ StandardIwahori w a)
    (hu' : u' ∈ StandardIwahori w a) (hv' : v' ∈ StandardIwahori w a) (e : u * pw σ * v = u' * pw τ * v') : σ = τ := by
  have hu2 : u'⁻¹ * u ∈ StandardIwahori w a := (StandardIwahori w a).mul_mem ((StandardIwahori w a).inv_mem hu') hu
  have hv2 : v' * v⁻¹ ∈ StandardIwahori w a := (StandardIwahori w a).mul_mem hv' ((StandardIwahori w a).inv_mem hv)
  have e2 : u'⁻¹ * u * pw σ * (v * v'⁻¹)  = pw τ := by
    calc _ = u'⁻¹ * (u * pw σ * v) * v'⁻¹ := by group
      _ = _ := by rw [e]; group
  have q1 : ((u'⁻¹ * u * pw σ : GL (Fin a) F) : GL (Fin a) F ⧸ StandardIwahori w a) = ((pw τ : GL (Fin a) F) : GL (Fin a) F ⧸ StandardIwahori w a) := by
    refine QuotientGroup.eq.2 ?_
    rw [← e2]
    have := (StandardIwahori w a).mul_mem hv ((StandardIwahori w a).inv_mem hv')
    convert this using 1; group
  have H : TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder w (fun i : Fin a => i.val) (u'⁻¹ * u * pw σ) :=
    TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder.of_eq ((TameTaylorWilesSystems.ParahoricHeckeTheory.mn_pw_perm τ).df _) q1.symm
  have q2 := TameTaylorWilesSystems.ParahoricHeckeTheory.ConjDiagonalMemOrder.uniq hu2 (TameTaylorWilesSystems.ParahoricHeckeTheory.mn_pw_perm σ) H
  have q3 : ((pw σ : GL (Fin a) F) : GL (Fin a) F ⧸ StandardIwahori w a) = ((pw τ : GL (Fin a) F) : GL (Fin a) F ⧸ StandardIwahori w a) := q2.symm.trans q1
  have h := QuotientGroup.eq.1 q3
  rw [← TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_inv, ← TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_mul, TameTaylorWilesSystems.ParahoricHeckeTheory.power_mem_aux] at h
  have := TameTaylorWilesSystems.ParahoricHeckeTheory.perm_eq_one h
  rw [mul_eq_one_iff_eq_inv] at this
  exact (by simpa using this : τ = σ).symm
end val
variable {F : Type} [Field F] [NumberField F]
section one
variable {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}
theorem iwahori_eq_valuationIwahori : IwahoriSubgroup₃ v m = StandardIwahori Valued.v m := TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _
theorem maximalCompact_eq_parahoric_const_zero : Kx v m = ParahoricUnitGroup Valued.v fun _ => 0 := TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _
theorem iwahoriPowerSubgroup_eq_Dq (M : ℕ) : IwahoriPowerSubgroup v m M = IwahoriPowerDiagonalSubgroup Valued.v m M := by
  have hI : ∀ g : Gv v m, g ∈ IwahoriSubgroup₃ v m ↔ g ∈ StandardIwahori Valued.v m := fun g => by rw [iwahori_eq_valuationIwahori]
  refine le_antisymm ?_ fun g hg => ?_
  · intro g hg
    have h := (Subgroup.mem_inf.1 hg).2
    refine (Subgroup.closure_le (IwahoriPowerDiagonalSubgroup Valued.v m M)).2 ?_ h
    rintro x ⟨h1, h2⟩
    exact ⟨(hI x).1 h1, h2⟩
  · exact Subgroup.mem_inf.2 ⟨(hI g).2 hg.1, Subgroup.subset_closure ⟨(hI g).2 hg.1, hg.2⟩⟩
theorem permutationElement_eq_perm_inv (σ : Equiv.Perm (Fin m)) : permutationElement₂ v σ = pw σ⁻¹ := Units.ext rfl
theorem permutationElement_mem_maximalCompact (σ : Equiv.Perm (Fin m)) : permutationElement₂ v σ ∈ Kx v m := by
  rw [maximalCompact_eq_parahoric_const_zero, permutationElement_eq_perm_inv, TameTaylorWilesSystems.ParahoricHeckeTheory.power_mem_aux]; simp
end one
variable {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m : ℕ}
theorem mem_iwahoriPi_iff {x : GQ w m} : x ∈ IwQ w m ↔ ∀ i, x i ∈ StandardIwahori Valued.v m := by
  rw [Subgroup.mem_pi]; simp only [iwahori_eq_valuationIwahori, Set.mem_univ, true_imp_iff]
theorem mem_maximalCompactAtQ_iff {x : GQ w m} : x ∈ MaximalCompactAtQ w m ↔ ∀ i, x i ∈ ParahoricUnitGroup Valued.v fun _ => 0 := by
  rw [Subgroup.mem_pi]; simp only [maximalCompact_eq_parahoric_const_zero, Set.mem_univ, true_imp_iff]
theorem mem_iwahoriPowerSubgroupPi {M : ℕ} {x : GQ w m} : x ∈ IwahoriPowerSubgroupPi w m M ↔ ∀ i, x i ∈ IwahoriPowerDiagonalSubgroup Valued.v m M := by
  rw [Subgroup.mem_pi]; simp only [iwahoriPowerSubgroup_eq_Dq, Set.mem_univ, true_imp_iff]
theorem iwahoriPowerSubgroupPi_le_iwahoriPi (M : ℕ) : IwahoriPowerSubgroupPi w m M ≤ IwQ w m := fun x h =>
  mem_iwahoriPi_iff.2 fun i => (mem_iwahoriPowerSubgroupPi.1 h i).1
theorem iwahoriPi_le_maximalCompactAtQ : IwQ w m ≤ MaximalCompactAtQ w m := fun x h => mem_maximalCompactAtQ_iff.2 fun i => valuationIwahori_le_blockParahoric_zero (mem_iwahoriPi_iff.1 h i)
theorem q1 {M : ℕ} {g h : GQ w m} (hg : ∀ i, Mon (g i)) (hh : h ∈ IwQ w m) (d : g⁻¹ * h * g ∈ IwahoriPowerSubgroupPi w m M) :
    h ∈ IwahoriPowerSubgroupPi w m M :=
  mem_iwahoriPowerSubgroupPi.2 fun i => NormFunctor.MonomialFactorization.mon_mem (hg i) (mem_iwahoriPi_iff.1 hh i) (mem_iwahoriPowerSubgroupPi.1 d i)
theorem q2 {M : ℕ} {g x : GQ w m} (hg : ∀ i, Mon (g i)) (hx : x ∈ IwQ w m) :
    ∃ u ∈ IwQ w m, ∃ k ∈ IwahoriPowerSubgroupPi w m M, g * x = u * g * k := by
  have h := fun i => NormFunctor.MonomialFactorization.mon_fac (M := M) (hg i) (mem_iwahoriPi_iff.1 hx i)
  choose u hu k hk e using h
  exact ⟨u, mem_iwahoriPi_iff.2 hu, k, mem_iwahoriPowerSubgroupPi.2 hk, funext e⟩
theorem q3 {k : GQ w m} (hk : k ∈ MaximalCompactAtQ w m) :
    ∃ σ : WQ q m, ∃ u ∈ IwQ w m, ∃ v ∈ IwQ w m, k = u * permElementPi σ * v := by
  have h : ∀ i, ∃ σ : Equiv.Perm (Fin m), ∃ u ∈ StandardIwahori Valued.v m, ∃ v ∈ StandardIwahori Valued.v m,
      k i = u * permutationElement₂ (w i) σ * v := fun i => by
    obtain ⟨σ, u, hu, v, hv, e⟩ := b1 (mem_maximalCompactAtQ_iff.1 hk i)
    refine ⟨σ⁻¹, u, hu, v, hv, ?_⟩
    rw [permutationElement_eq_perm_inv, inv_inv]; exact e
  choose σ u hu v hv e using h
  exact ⟨σ, u, mem_iwahoriPi_iff.2 hu, v, mem_iwahoriPi_iff.2 hv, funext e⟩
theorem q4 {σ τ : WQ q m} {u v u' v' : GQ w m} (hu : u ∈ IwQ w m) (hv : v ∈ IwQ w m) (hu' : u' ∈ IwQ w m)
    (hv' : v' ∈ IwQ w m) (e : u * permElementPi σ * v = u' * permElementPi τ * v') : σ = τ := by
  funext i
  have e1 := congrFun e i
  simp only [Pi.mul_apply, permElementPi, permutationElement_eq_perm_inv] at e1
  exact inv_injective (b2 (mem_iwahoriPi_iff.1 hu i) (mem_iwahoriPi_iff.1 hv i) (mem_iwahoriPi_iff.1 hu' i) (mem_iwahoriPi_iff.1 hv' i) e1)
theorem permElementPi_mem (σ : WQ q m) : permElementPi σ ∈ MaximalCompactAtQ w m := fun i _ => permutationElement_mem_maximalCompact _
end NormFunctor.PermutationDoubleCosets
end
end
section

open scoped Matrix Classical NumberField
open Matrix IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon Par cap diagonalPowerOnSet uniformiserDiagonal₂ firstS lastIndices)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup dg pw)
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace NormFunctor.LocalHeckeFormula
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}
section one
variable {T N : Type} [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (Gv v m) N)
theorem hkR_eq (U V : Subgroup (Gv v m)) (g : Gv v m) : TameTaylorWilesSystems.hkR ρ U V 1 g = hkG ρ U V g := by
  unfold TameTaylorWilesSystems.hkR hkG
  simp
theorem iso_eq (U : Subgroup (Gv v m)) : TameTaylorWilesSystems.Iso ρ U 1 = fixedVectors₂ ρ U := by
  unfold TameTaylorWilesSystems.Iso fixedVectors₂
  simp
theorem par_top : Par v (TameTaylorWilesSystems.b2 m m) = Kx v m := by
  rw [NormFunctor.PermutationDoubleCosets.maximalCompact_eq_parahoric_const_zero, TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq]
  ext g
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb', TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb']
  have : ∀ i j : Fin m, ¬ TameTaylorWilesSystems.b2 m m j < TameTaylorWilesSystems.b2 m m i := fun i j => by
    simp only [TameTaylorWilesSystems.b2]; split_ifs <;> omega
  simp [this]
theorem last_top : TameTaylorWilesSystems.lastIndices m m = Finset.univ := by
  ext i; simp [TameTaylorWilesSystems.lastIndices]
theorem diagonalPowerOnSet_eq_diagonal (ϖ : (Fv v)ˣ) (S : Finset (Fin m)) : diagonalPowerOnSet ϖ S = dg fun i => ϖ ^ (if i ∈ S then (1 : ℤ) else 0) :=
  Units.ext rfl
theorem conj_rev (ϖ : (Fv v)ˣ) (k : ℕ) :
    diagonalPowerOnSet ϖ (lastIndices m k) = pw Fin.revPerm * diagonalPowerOnSet ϖ (firstS m k) * (pw Fin.revPerm)⁻¹ := by
  rw [diagonalPowerOnSet_eq_diagonal, diagonalPowerOnSet_eq_diagonal, TameTaylorWilesSystems.ParahoricHeckeTheory.permGL_mul_diagonalGL, mul_inv_cancel_right]
  congr 1
  funext i
  simp only [Function.comp, firstS, lastIndices, Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
  have : (m - (i.val + 1) < k) ↔ m ≤ i.val + k := by have := i.2; omega
  simp [this]
theorem pw_mem_Kx (σ : Equiv.Perm (Fin m)) : pw σ ∈ Kx v m := by
  rw [NormFunctor.PermutationDoubleCosets.maximalCompact_eq_parahoric_const_zero, TameTaylorWilesSystems.ParahoricHeckeTheory.power_mem_aux]; simp
theorem loc (ϖ : (Fv v)ˣ) (h1 : (Ideal.absNorm v.asIdeal : T) = 1) (hϖ : TameTaylorWilesSystems.Unif ϖ) {k : ℕ} (hk : k ≤ m)
    {y : N} (hy : y ∈ fixedVectors₂ ρ (Kx v m)) :
    hkG ρ (Kx v m) (Kx v m) (diagonalPowerOnSet ϖ (firstS m k)) y =
      ∑ S ∈ Finset.univ.powersetCard k, hkG ρ (IwahoriSubgroup₃ v m) (IwahoriSubgroup₃ v m) (diagonalPowerOnSet ϖ S) y := by
  have fin : ∀ g : Gv v m, Finite (Kx v m ⧸ cap (Kx v m) (Kx v m) g) := fun g => (TameTaylorWilesSystems.finIdx F v m _ _ g).1
  have := (TameTaylorWilesSystems.h2 F v m m T N ρ ϖ h1 le_rfl hϖ).2 k hk y (by rw [par_top, iso_eq]; exact hy)
  rw [par_top, last_top, hkR_eq] at this
  simp only [hkR_eq] at this
  rw [← this, conj_rev]
  exact (NormFunctor.HeckeOrbitSumProduct.heckeOperator_doubleCoset_congr _ (pw_mem_Kx _) ((Kx v m).inv_mem (pw_mem_Kx _)) hy).symm
end one
section many
variable {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N}
theorem fix_one {U : ∀ i, Subgroup (Gv (w i) m)} {y : N} (hy : y ∈ fixedVectors₂ ρ (Subgroup.pi Set.univ U)) (i : Fin q) :
    y ∈ fixedVectors₂ (ρ.comp (MonoidHom.mulSingle (fun i => Gv (w i) m) i)) (U i) :=
  NormFunctor.HeckeOrbitSumProduct.mem_fix fun u hu => NormFunctor.HeckeOrbitSumProduct.fix_apply hy fun j _ => by
    by_cases c : j = i
    · subst c; simpa using hu
    · simp [Pi.mulSingle_eq_of_ne c, (U j).one_mem]
theorem sphericalHecke_eq_sum_iwahoriHecke_powersetCard (ϖ : ∀ i, (Fv (w i))ˣ) (i : Fin q) (h1 : (Ideal.absNorm (w i).asIdeal : T) = 1) (hϖ : TameTaylorWilesSystems.Unif (ϖ i))
    {k : ℕ} (hk : k ≤ m) {y : N} (hy : y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m))
    (fK : ∀ g, Finite (MaximalCompactAtQ w m ⧸ cap (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) g)) (fI : ∀ g, Finite (IwQ w m ⧸ cap (IwQ w m) (IwQ w m) g)) :
    hkG ρ (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) (piQ ϖ i (firstS m k)) y =
      ∑ S ∈ Finset.univ.powersetCard k, hkG ρ (IwQ w m) (IwQ w m) (piQ ϖ i S) y := by
  have fK' : ∀ g : Gv (w i) m, Finite (Kx (w i) m ⧸ cap (Kx (w i) m) (Kx (w i) m) g) :=
    fun g => (TameTaylorWilesSystems.finIdx F (w i) m _ _ g).1
  have fI' : ∀ g : Gv (w i) m, Finite (IwahoriSubgroup₃ (w i) m ⧸ cap (IwahoriSubgroup₃ (w i) m) (IwahoriSubgroup₃ (w i) m) g) :=
    fun g => (TameTaylorWilesSystems.finIdx F (w i) m _ _ g).1
  have hyI : y ∈ fixedVectors₂ ρ (IwQ w m) := NormFunctor.HeckeOrbitSumProduct.mem_fix fun u hu => NormFunctor.HeckeOrbitSumProduct.fix_apply hy (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ hu)
  unfold piQ
  rw [NormFunctor.HeckeOrbitSumProduct.heckeOperator_pi_mulSingle (fun i => Kx (w i) m) i _ hy, loc _ _ h1 hϖ hk (fix_one hy i)]
  exact Finset.sum_congr rfl fun S _ => (NormFunctor.HeckeOrbitSumProduct.heckeOperator_pi_mulSingle (fun i => IwahoriSubgroup₃ (w i) m) i _ hyI).symm
end many
end NormFunctor.LocalHeckeFormula
end
end
section

open TameTaylorWilesSystems (cap)
open NormFunctor.HeckeOrbitSumProduct (trans_left trans_right heckeOperator_one_eq_sum_doubleCosets)
set_option linter.unusedVariables false
namespace NormFunctor.C
theorem hLevelM (h' : NormFunctor.C.HExact) : NormFunctor.C.HLevel := by
  intro F _ _ q w m M ϖ u T N _ _ _ ρ hT hm
  obtain ⟨hA, -, -⟩ := h' F q w m M ϖ u T N ρ hT hm
  have fKK : ∀ g, Finite (MaximalCompactAtQ w m ⧸ cap (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) g) := fun g => (hA _ (by simp) _ (by simp) g).1
  have fII : ∀ g, Finite (IwQ w m ⧸ cap (IwQ w m) (IwQ w m) g) := fun g => (hA _ (by simp) _ (by simp) g).1
  have fI1 : ∀ g, Finite (IwQ w m ⧸ cap (IwQ w m) (IwahoriPowerSubgroupPi w m M) g) := fun g => (hA _ (by simp) _ (by simp) g).1
  have f11 : ∀ g, Finite (IwahoriPowerSubgroupPi w m M ⧸ cap (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g) := fun g => (hA _ (by simp) _ (by simp) g).1
  have fK1 : ∀ g, Finite (MaximalCompactAtQ w m ⧸ cap (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) g) := fun g => (hA _ (by simp) _ (by simp) g).1
  have fKI : ∀ g, Finite (MaximalCompactAtQ w m ⧸ cap (MaximalCompactAtQ w m) (IwQ w m) g) := fun g => (hA _ (by simp) _ (by simp) g).1
  refine ⟨fun x hx => ⟨fun g hg => ?_, ?_⟩, fun h1 y hy i k hk => ?_⟩
  · rw [trans_left g hx (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi M) fun h hh d => NormFunctor.PermutationDoubleCosets.q1 hg hh d,
      trans_right g hx (NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi M) fun v hv => NormFunctor.PermutationDoubleCosets.q2 hg hv]
  · have hz : hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x ∈ fixedVectors₂ ρ (IwQ w m) := (hA _ (by simp) _ (by simp) 1).2 x hx
    rw [← trans_left 1 hx NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ fun h hh d => NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi M (by simpa using d)]
    exact heckeOperator_one_eq_sum_doubleCosets permElementPi hz NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ NormFunctor.PermutationDoubleCosets.permElementPi_mem (fun k hk => NormFunctor.PermutationDoubleCosets.q3 hk)
      fun σ τ u hu v hv u' hu' v' hv' e => NormFunctor.PermutationDoubleCosets.q4 hu hv hu' hv' e
  · exact NormFunctor.LocalHeckeFormula.sphericalHecke_eq_sum_iwahoriHecke_powersetCard ϖ i (h1 i) (hT i).unif hk hy fKK fII
end NormFunctor.C
end
