import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.TracesAndWeights
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Conjugates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Matrix Module Submodule

variable {ℓ g : ℕ} [Fact ℓ.Prime] {V : WeightOne ℓ}

theorem exists_mults_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {a : κ → Matrix ι ι ℤ_[ℓ]}
    (h : span ℚ_[ℓ] (.range fun j => (a j).map PadicInt.Coe.ringHom) = ⊤) : ∃ n, mults ℤ_[ℓ] _ n ≤ span ℤ_[ℓ] (.range a) := by
  choose t ht using fun i : ι × ι => (mem_span_range_iff_exists_fun _).1 (h.ge (mem_top (x := (single i.1 i.2 1).map PadicInt.Coe.ringHom)))
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) fun i : _ × _ => t i.1 i.2
  choose N hN using hc
  have one (i j) : c.1 • single i j 1 ∈ span ℤ_[ℓ] (.range a) := by
    refine (mem_span_range_iff_exists_fun _).2 ⟨fun k => N ((i, j), k), Matrix.ext fun x y => IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ] ?_⟩
    have := congrFun₂ (ht (i, j)) x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_apply, map_sum, map_mul, hN, smul_mul_assoc] at this ⊢
    rw [← Finset.smul_sum, Algebra.smul_def]
    exact congrArg _ this
  have all (A : Matrix ι ι ℤ_[ℓ]) : c.1 • A ∈ span ℤ_[ℓ] (.range a) := by
    induction A using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B a b => simpa using add_mem a b
    | h_std_basis i j x => simpa [mul_comm] using smul_mem _ x (one i j)
  have ne := nonZeroDivisors.coe_ne_zero c
  refine ⟨c.1.valuation, ?_⟩
  rintro _ ⟨A, rfl⟩
  have := all A
  rw [PadicInt.unitCoeff_spec ne, mul_smul] at this
  exact (smul_mem_iff_of_isUnit _ (Units.isUnit _)).1 this

theorem mults_le_of_near {M κ : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] {a b : κ → M} {n : ℕ}
    (h : mults ℤ_[ℓ] M n ≤ span ℤ_[ℓ] (.range a)) (k : ∀ j, a j - b j ∈ mults ℤ_[ℓ] M (n + 1)) :
    mults ℤ_[ℓ] M n ≤ span ℤ_[ℓ] (.range b) := by
  refine le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _)
    (h.trans (span_le.2 (Set.range_subset_iff.2 fun j => ?_)))
  obtain ⟨y, hy⟩ := k j
  refine mem_sup.2 ⟨b j, subset_span ⟨j, rfl⟩, _, smul_mem_smul (r := (ℓ : ℤ_[ℓ])) PadicInt.p_nonunit ⟨y, rfl⟩, ?_⟩
  rw [← eq_sub_iff_add_eq', ← hy, pow_succ', mul_smul]
  rfl

theorem exists_spanning (hg : 2 ≤ g) (k : pairs g V) (tr : ((mat k).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])).trace ≠ 0)
    (deg : ∀ a b : ℚ_[ℓ], (mat k).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * (mat k).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) ≠
      a • (mat k).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) + b • 1) :
    ∃ n, ∀ {X : Family ℓ g} (A : Point V X) (γ), A.Dense (Galois.level mat (ℓ ^ (n + 1))) →
      ∃ c : Fin (finrank ℤ_[ℓ] (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ])) → pairs g V, (∀ j, c j ∈ image V A.basic A.on) ∧
        mults ℤ_[ℓ] _ n ≤ span ℤ_[ℓ] (.range fun j => mat (c j * (γ⁻¹ * k * γ) * (c j)⁻¹)) := by
  let f (δ : pairs g V) := (mat (δ * k * δ⁻¹)).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])
  have top : span ℚ_[ℓ] (.range f) = ⊤ := by
    refine span_conjugates (q := cyc ℓ (sym k)) hg (fun s hs t e => ?_) (subset_span ⟨1, by simp [f]⟩) ?_ tr deg
    · obtain ⟨s, -, rfl⟩ := exists_symplectic (V := V) hs
      obtain rfl : mat s⁻¹ = t := left_inv_eq_right_inv (by simp [← map_mul]) e
      refine (span_le (p := (span ℚ_[ℓ] (.range f)).comap (LinearMap.mulLeftRight ℚ_[ℓ] (_, _)))).2 ?_
      rintro _ ⟨δ, rfl⟩
      exact subset_span ⟨s * δ, by simp only [f, _root_.mul_inv_rev, map_mul, coe_mul, LinearMap.mulLeftRight_apply, mul_assoc]; rfl⟩
    · have := congrArg (Matrix.map · PadicInt.Coe.ringHom) (sim_mat k)
      simp only [Matrix.map_mul, map_J, Matrix.map_smul' _ _ _ (map_mul _)] at this
      exact this
  obtain ⟨b, m, sp, -⟩ := exists_fun_fin_finrank_span_eq ℚ_[ℓ] (Set.range f)
  choose δ hδ using m
  let e := finCongr (n := finrank ℤ_[ℓ] (Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ])) (m := finrank ℚ_[ℓ] (span ℚ_[ℓ] (.range f)))
    (by rw [top, finrank_top, finrank_matrix, finrank_matrix, finrank_self, finrank_self])
  obtain ⟨n, hn⟩ := exists_mults_le (a := fun j => mat (δ (e j) * k * (δ (e j))⁻¹)) <| by
    refine Eq.trans ?_ (sp.trans top)
    rw [← e.surjective.range_comp b]
    exact congrArg (span _ <| .range ·) (funext fun j => hδ _)
  refine ⟨n, fun A γ h => ?_⟩
  choose c m u using fun j => h.exists (δ (e j) * γ)
  refine ⟨c, m, mults_le_of_near hn fun j => sub_mem_mults.2 (QuotientGroup.eq.1 ?_)⟩
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.eq.2 (u j)]
  group

end ShtukaTheory.Abelian.Reference
