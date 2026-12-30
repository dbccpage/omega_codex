import Gln.Motives.WeilConjectures.ExponentialSums.Fourier
import Gln.Motives.WeilConjectures.Dwork.LowestDegree
import Gln.Motives.WeilConjectures.Dwork.Duality
import Gln.Motives.WeilConjectures.Dwork.PadicNorm
import Gln.Motives.WeilConjectures.Dwork.Support

open Finset Function IsLocalRing MvPolynomial Sum Classical Weil.System
open scoped NormedField Valued

universe u
noncomputable section
namespace Weil
variable {K : Type} [NontriviallyNormedField K] {F : Type u} [Field F] [L : Lifting K F]
  (k : Type u) [CommRing k] [Algebra k F] (a : Line) {σ : Type} [Fintype σ] (f : MvPolynomial σ k)

def Lifting.rules : Rules k 𝕋 (lefschetz K F) where
  forms W G := L.eigenvalues W (G.map (algebraMap k F)) a
  filtration W G v _ _ _ le := by
    refine (triangle_mult (shortExact_cut _ le).2 ⟨_, _, _, ?_, ?_⟩).comp _
      (by cases a <;> simp)
    all_goals
      ext j x
      simp [φ, ((L.lifts _).isExp _ _ (L.lifts _)).filtered.cut_comm x.2, le]
  residue e W G A hA origin := by
    let q := (lefschetz K F).2
    rw [← killCompl_map]
    generalize G.map (algebraMap k F) = G
    have h := L.lifts G
    have hΘ := h.isExp (a.pick 0 1) (a.pick 1 0) h
    obtain ⟨s, ρ, hρ⟩ := L.lift_killCompl G e ▸ exists_residue (N := K) L.π _ hA origin
    rw [eigenvalues, eigenvalues, mult_congr (ρ _),
      mult_shift ((q ^ a.pick 1 0 / q ^ a.pick 0 1) ^ A.card)]
    ·
      ext
      apply congrArg (mult _)
      cases a <;> ext <;> simp [q, mul_comm]
    ·
      ext j x
      apply Subtype.ext
      change _ • (φ ..) ((ρ _).hom.f j x).1 = ((ρ _).hom.f j ⟨(φ ..) x, _⟩).1
      rw [hρ, hρ]
      choose mem terms using mem_forms.1 x.2
      have free (I) : (x.1 I).support ⊆ Set.range (extend e · 0) := by
        grind [level_mem_iff hA origin, mem_support]
      ext J c
      simp [φ, cut_apply, level_mem_iff hA origin, e.injective, disjoint_left, hA, pow_add,
        lift_killCompl, hΘ.restrict_kernel (mem _) (free _), hΘ.restrict, q, mul_assoc,
        mul_left_comm, mul_smul_comm]
  euler c hG ne := (L.lifts _).eigenvalues_eq_zero <| acyclic_of_weight
    (fun _ hm ↦ hG fun zero ↦ hm (by simp [coeff_map, zero, L.τ.map_zero])) ne
  empty {σ} _ T G := by
    choose lift map_lift using fun G : MvPolynomial σ k ↦
      map_surjective _ residue_surjective (G.map (L.ι.comp (algebraMap k F)))
    have closed t : (robba K).ConvergesAt (0, 1) (𝒪[K].subtype t) := convergesAt_robba_of_le t.2
    exact Lifts.eigenvalues_eq_zero ⟨lagrange (lift G) (lift ∘ T.h), rfl,
      by simp [map_lagrange, map_lift, MvPolynomial.map_map]⟩ <|
      acyclic_system (fun _ small _ ↦ convergesAt_robba_of_lt
        (Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 small))
        (fun _ ↦ map_lift _) Set.notMem_empty

attribute [local simp] aeval_rename comp_def sub_eq_zero Set.ext_iff lagrange _root_.funext_iff
attribute [local instance low] Fintype.ofFinite

variable {ρ : Type} [Finite ρ] (h : ρ → MvPolynomial σ k)

theorem Lifting.Hc_map : (L.rules k a).Hc f (zeros h) =
    (L.rules F a).Hc (f.map (algebraMap k F)) (zeros (map (algebraMap k F) ∘ h)) := by
  rw [Rules.Hc_null _ 𝔸 f h, Rules.Hc_null _ 𝔸 _ (map (algebraMap k F) ∘ h)]
  simp [rules, map_rename, map_id]

theorem Lifting.duality : (L.rules k 𝔸).Hc f (zeros h) =
    (L.rules k 𝔻).Hc (-f) (disc ∩ tube h) ∘ (lefschetz K F ^ Nat.card σ / ·) := by
  have dual {τ : Type} [Fintype τ] (G : MvPolynomial τ k) : (L.rules k 𝔻).forms 𝔻.box G =
      (L.rules k 𝔸).forms 𝔸.box (-G) ∘ ((lefschetz K F / 𝕋) ^ Fintype.card τ / ·) := by
    simp [rules, L.eigenvalues_eq_dual]
  rw [Rules.Hc_eq _ (one 𝔸 (Sum.elim ![𝓉 - 1] (-rename inl ∘ h))) (by simp [and_comm]),
    Rules.SystemCohomology, Rules.Hc_null _ 𝔻 _ h, dual]
  ext
  dsimp
  congr 1
  ·
    simp
  ·
    simp
    ring
  ·
    ext <;> simp [field] <;> ring

theorem Lifting.frobenius : (L.rules k 𝔸).Frobenius (L.rules k 𝔻) where
  duality f := L.duality k f
  agree known known' := iSup_congr fun T ↦ funext fun _ ↦ by
    rw [Rules.Hc_eq _ T rfl] at known known'
    refine mult_eq_inv (fun top ↦ known ?_) (Lifts.ψ_φ _) fun top ↦ known' ?_
    all_goals exact funext fun _ ↦ congrFun top _
  trace E _ _ _ _ _ := by
    obtain ⟨χ, trace⟩ := L.trace_formula E
    have nontrivial : χ ≠ 1 := by
      rintro rfl
      have empty : (L.rules k 𝔸).Hc (σ := Empty) 0 ∅ = 0 := Rules.Hc_empty _ nofun
      rw [Rules.Hc_null _ 𝔸 _ ![1], smul_eq_zero_iff_eq] at empty
      simpa using (trace 0 empty).symm
    refine ⟨χ, nontrivial, fun {σ ρ} _ _ _ f h M finite ↦
      mul_left_cancel₀ (a := (Nat.card E ^ (1 + Nat.card ρ) : K)) (by simp) ?_⟩
    rw [Rules.Hc_null _ 𝔸 f h, smul_eq_iff_eq_inv_smul, ← Mult.of_map_mul] at finite
    set N := M.map _
    calc _ = (-1) ^ (Nat.card σ + Nat.card ρ) * tr N (Module.finrank F E) := by
          simp [N, tr_map_mul, Module.card_eq_pow_finrank (K := F) (V := E), zpow_sub₀, zpow_add₀,
            zpow_mul', field]
          ring
      _ = ∑ z, χ (aeval z (pinned f h)) := by
          simpa [↓aeval_map_algebraMap, pow_add] using trace N finite
      _ = ∑ x, ∑ t, χ (t * aeval x f) * ∑ y, χ (y ⬝ᵥ Sum.elim ![1 - t] (aeval x ∘ h)) := by
          simp [← (Equiv.sumArrowEquivProdArrow ..).symm.sum_comp, Fintype.sum_prod_type,
            ← (Equiv.funUnique.{1} _ E).symm.sum_comp, mul_sum, χ.map_add_eq_mul, dotProduct]
      _ = _ := by
          simp [sum_addChar_dotProduct nontrivial, sum_filter, mul_sum, ite_and, mul_comm]
  vanish {σ} _ f h 𝓖 mem := by
    obtain ⟨a, rfl⟩ : ∃ a, 𝓖 = L.rules k a := by grind
    let T := (one 𝔻 ![h.rename inl] ⊥).inter (one 𝔸 ![𝓉 - 1])
    rw [Rules.Hc_eq _ T (by simp)]
    refine fun known ↦ ⟨2 * Nat.card σ + 3, fun x hx ↦ ?_⟩
    exact mult_dwork_eq_zero (known <| funext fun _ ↦ congrFun · _) (by simp [T])
      (by simp [T] at hx ⊢; omega)
  finite_lowest f := by
    rw [Rules.Hc_null _ 𝔸 f ![]]
    exact (L.lifts _).finite_eigenvalues.elim fun M hM ↦
      ⟨_, fun x low ↦ by rw [Mult.of_map_mul]; exact hM _ (by simp [low])⟩
  kunneth hx low n := by
    rw [Rules.Hc_null _ 𝔸 _ ![]] at hx
    rw [Rules.thom_sebastiani, Mult.smul_apply, ← inv_pow, ← mul_pow]
    simpa [rules, map_rename] using
      (L.lifts _).eigenvalues_sum_ne_zero (Fin (n + 1)) (by simp [low]) hx

variable (F) in
theorem exists_frobenius [Finite F] : ∃ 𝓗 𝓗' : Rules F 𝕋 (lefschetz ℂ F), 𝓗.Frobenius 𝓗' := by
  obtain ⟨v, L, -⟩ :=
    exists_lifting_extending Cardinal.mk_complex (Int.castRingHom F) Set.countable_empty
  let := v.toNormedField
  exact ⟨_, _, L.frobenius F⟩

end Weil
