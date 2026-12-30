import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwasawaCosets
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.LocalSatakeIwasawa
section
open scoped NumberField Matrix Topology Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalCosetSum
open UnitaryTraceFormula UnitaryTraceFormula.HeckeDoubleCosetSums UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.ParabolicCosetFibres AutomorphicCohomology.CosetSumFormula AutomorphicCohomology.LeviCosetHeckeOperator
open SymplecticTransfer (qv)
section gp
variable {S G : Type} [CommRing S] [Group G]
theorem single_sub_single_mem_trivialLevel_ideal (K : Subgroup G) {g g' : G} (h : g'⁻¹ * g ∈ K) :
    MonoidAlgebra.single g (1 : S) - MonoidAlgebra.single g' 1 ∈ (Level.triv S K).ideal := by
  have e : MonoidAlgebra.single g (1 : S) - MonoidAlgebra.single g' 1 =
      MonoidAlgebra.single g' 1 * (MonoidAlgebra.single (g'⁻¹ * g) (1 : S) - MonoidAlgebra.single 1 1) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    simp
  rw [e]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, h⟩, ?_⟩)
  simp [Level.triv]
  rfl
theorem mapSumS {H : Type} [Group H] (f : G →* H) {ι : Type} (s : Finset ι) (e : ι → G) :
    MonoidAlgebra.mapDomain f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) = ∑ c ∈ s, MonoidAlgebra.single (f (e c)) (1 : S) := by
  have : MonoidAlgebra.mapDomain f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) =
    MonoidAlgebra.mapDomainAlgHom S S f (∑ c ∈ s, MonoidAlgebra.single (e c) (1 : S)) := rfl
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun c _ => MonoidAlgebra.mapDomain_single
theorem smul_mem_trivialLevel_ideal (K : Subgroup G) (c : S) {x : MonoidAlgebra S G} (hx : x ∈ (Level.triv S K).ideal) :
    c • x ∈ (Level.triv S K).ideal := by
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx
end gp
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b n : ℕ}
theorem doubleCoset_eq_sum_single (S : Type) [CommRing S] (i : ℕ) :
    ArithmeticGroupCohomology.dbl S (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (tk w n i) = ∑ c ∈ SphericalCosetFinset w n i, MonoidAlgebra.single c.out (1 : S) := by
  unfold ArithmeticGroupCohomology.dbl
  rw [orbit_eq_doubleCoset₂]
  exact finsum_mem_eq_finite_toFinset_sum _ _
theorem sum_formulaS {S M : Type} [CommRing S] [AddCommMonoid M] [Module S M] {k : ℕ} (hk : k ≤ a + b)
    (F : (GLv (Fin a) w ⧸ Kw w a) × (GLv (Fin b) w ⧸ Kw w b) → M)
    (Ac : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin a) w) (Bc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin b) w)
    (uc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → Matrix (Fin a) (Fin b) (Fv E w))
    (κc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin (a + b)) w)
    (hκ : ∀ c, κc c ∈ Kw w (a + b)) (hcc : ∀ c, c.out = gB (Ac c) (Bc c) (uc c) * κc c) :
    ∑ c ∈ SphericalCosetFinset w (a + b) k, F (pj (Ac c) (Bc c)) =
      ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
        ((Ideal.absNorm w.asIdeal : S) ^ (p.1 * (b - p.2))) • ∑ α ∈ SphericalCosetFinset w a p.1, ∑ β ∈ SphericalCosetFinset w b p.2, F (α, β) := by
  set P := (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter fun p : ℕ × ℕ => p.1 + p.2 = k with hP
  have memP : ∀ p, p ∈ P ↔ (p.1 ≤ a ∧ p.2 ≤ b) ∧ p.1 + p.2 = k := fun p => by
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  set T := P.biUnion fun p => SphericalCosetFinset w a p.1 ×ˢ SphericalCosetFinset w b p.2 with hT
  have hmaps : ∀ c ∈ SphericalCosetFinset w (a + b) k, pj (Ac c) (Bc c) ∈ T := by
    intro c hc
    have h1 := (mem_Sd' hk).1 hc
    have h2 : gB (Ac c) (Bc c) (uc c) ∈ DoubleCosetEntryConditions w (a + b) k := by
      have := mul_mem_Cp_of_mem_Kw h1 (inv_mem (hκ c))
      rwa [hcc c, mul_inv_cancel_right] at this
    obtain ⟨i, j, hi, hj, e, hA, hB⟩ := exists_mem_Cp_of_gB_mem h2 hk
    refine Finset.mem_biUnion.2 ⟨(i, j), (memP _).2 ⟨⟨hi, hj⟩, e⟩, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · exact (mem_Sd'' hi).2 hA
    · exact (mem_Sd'' hj).2 hB
  have hdis : (P : Set (ℕ × ℕ)).PairwiseDisjoint fun p => SphericalCosetFinset w a p.1 ×ˢ SphericalCosetFinset w b p.2 := by
    intro p hp p' hp' hne
    refine Finset.disjoint_left.2 fun x h1 h2 => hne ?_
    obtain ⟨⟨pa, pb⟩, -⟩ := (memP p).1 hp
    obtain ⟨⟨pa', pb'⟩, -⟩ := (memP p').1 hp'
    obtain ⟨x1, x2⟩ := Finset.mem_product.1 h1
    obtain ⟨y1, y2⟩ := Finset.mem_product.1 h2
    exact Prod.ext (eq_of_mem_Cp pa pa' ((mem_Sd' pa).1 x1) ((mem_Sd' pa').1 y1)) (eq_of_mem_Cp pb pb' ((mem_Sd' pb).1 x2) ((mem_Sd' pb').1 y2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, hT, Finset.sum_biUnion hdis]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨⟨pa, pb⟩, pe⟩ := (memP p).1 hp
  rw [← Finset.sum_product', Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨x1, x2⟩ := Finset.mem_product.1 hx
  have hα := (mem_Sd' pa).1 x1
  have hβ := (mem_Sd' pb).1 x2
  have hS : ∀ c, c ∈ SphericalCosetFinset w (a + b) (p.1 + p.2) ↔ c.out ∈ DoubleCosetEntryConditions w (a + b) (p.1 + p.2) := fun c => mem_Sd' (pe.le.trans hk)
  have e1 : ∑ c ∈ SphericalCosetFinset w (a + b) k with pj (Ac c) (Bc c) = x, F (pj (Ac c) (Bc c)) =
      ∑ c ∈ SphericalCosetFinset w (a + b) k with pj (Ac c) (Bc c) = x, F x :=
    Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]
  rw [e1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul S]
  congr 1
  have hcard := card_fibre_eq_qv_zpow pa pb hα hβ ((SphericalCosetFinset w (a + b) k).filter fun c => pj (Ac c) (Bc c) = x) (fun c => by
    have h := fiberP (α := x.1) (β := x.2) Ac Bc uc κc hκ hcc _ hS c
    rw [Finset.mem_filter] at h ⊢
    rw [pe] at h ⊢
    exact h)
  have e3 : (p.1 : ℤ) * ((b : ℤ) - p.2) = ((p.1 * (b - p.2) : ℕ) : ℤ) := by
    push_cast [pb]; ring
  rw [e3, zpow_natCast] at hcard
  have h2 : ((SphericalCosetFinset w (a + b) k).filter fun c => pj (Ac c) (Bc c) = x).card = Ideal.absNorm w.asIdeal ^ (p.1 * (b - p.2)) := by
    have h4 : (((SphericalCosetFinset w (a + b) k).filter fun c => pj (Ac c) (Bc c) = x).card : ℝ) =
        ((Ideal.absNorm w.asIdeal ^ (p.1 * (b - p.2)) : ℕ) : ℝ) := by
      rw [hcard]; push_cast; rfl
    exact_mod_cast h4
  rw [h2]
  push_cast
  rfl
end LocalCosetSum
end WeightedShifting
end
end
section
open scoped NumberField Matrix Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalSatakeBlocks
open UnitaryTraceFormula UnitaryTraceFormula.HeckeDoubleCosetSums UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.ParabolicCosetFibres AutomorphicCohomology.CosetSumFormula WeightedShifting.LocalCosetSum
variable {R : Type} [Field R] {a b : ℕ}
theorem blockTriangular_of_lowerLeft_eq_zero {g : GL (Fin (a + b)) R} (hg : ∀ i j, g.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) :
    g.val.BlockTriangular (fun x => decide (a ≤ x.val)) := by
  intro i j h₀
  have h : decide (a ≤ j.val) < decide (a ≤ i.val) := h₀
  have hi : a ≤ i.val := by
    by_contra q
    rw [decide_eq_false q] at h
    exact absurd h (by cases decide (a ≤ j.val) <;> decide)
  have hj : j.val < a := by
    by_contra q
    have q' : a ≤ j.val := by omega
    rw [decide_eq_true q'] at h
    exact absurd h (by cases decide (a ≤ i.val) <;> decide)
  have ei : i = Fin.natAdd a ⟨i.val - a, by omega⟩ := Fin.ext (by simp; omega)
  have ej : j = Fin.castAdd b ⟨j.val, hj⟩ := Fin.ext (by simp)
  rw [ei, ej]
  exact hg _ _
theorem memPl (A : GL (Fin a) R) (B : GL (Fin b) R) (u : Matrix (Fin a) (Fin b) R) : gB A B u ∈ AutomorphicCohomology.parJ R (a + b) a := by
  refine ⟨blockTriangular_of_lowerLeft_eq_zero fun i j => ?_, ?_⟩
  · rw [val_blockTriangularGL₂, blockTriangular_natAdd_castAdd₃]
  · rw [blockTriangularGL_inv₂]
    exact blockTriangular_of_lowerLeft_eq_zero fun i j => by rw [val_blockTriangularGL₂, blockTriangular_natAdd_castAdd₃]
theorem projection_eq_of_eq_gB (p : AutomorphicCohomology.parJ R (a + b) a →* GL (Fin a) R × GL (Fin b) R) (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b p) (g : AutomorphicCohomology.parJ R (a + b) a)
    (A : GL (Fin a) R) (B : GL (Fin b) R) (u : Matrix (Fin a) (Fin b) R) (hg : g.1 = gB A B u) : p g = (A, B) := by
  refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
  · rw [(hp g).1 i j, hg, val_blockTriangularGL₂, blockTriangular_castAdd_castAdd₄]
  · rw [(hp g).2 i j, hg, val_blockTriangularGL₂, blockTriangular_natAdd_natAdd₄]
end LocalSatakeBlocks
open UnitaryTraceFormula UnitaryTraceFormula.HeckeDoubleCosetSums UnitaryTraceFormula.UltrametricIntegralMatrices AutomorphicCohomology.ParabolicCosetFibres AutomorphicCohomology.CosetSumFormula WeightedShifting.LocalCosetSum WeightedShifting.LocalSatakeBlocks in
theorem locSatN_holds : LocSatN := by
  intro F _ _ w S _ a b k p hp hk
  choose Ac Bc uc κc hκ hcc using fun c : GLv (Fin (a + b)) w ⧸ Kw w (a + b) => iwasawa_block_decomposition (w := w) (a := a) (b := b) c.out
  set e : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → AutomorphicCohomology.parJ (Fv F w) (a + b) a :=
    fun c => ⟨gB (Ac c) (Bc c) (uc c), memPl _ _ _⟩ with he
  refine ⟨∑ c ∈ SphericalCosetFinset w (a + b) k, MonoidAlgebra.single (e c) (1 : S), ?_, ?_⟩
  · rw [mapSumS, doubleCoset_eq_sum_single, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun c _ => single_sub_single_mem_trivialLevel_ideal _ ?_
    show (gB (Ac c) (Bc c) (uc c))⁻¹ * c.out ∈ _
    rw [hcc c, inv_mul_cancel_left]; exact hκ c
  · have h1 : ∀ c, p (e c) = (Ac c, Bc c) := fun c => projection_eq_of_eq_gB p hp _ _ _ (uc c) rfl
    rw [mapSumS]
    set Fq : (GLv (Fin a) w ⧸ Kw w a) × (GLv (Fin b) w ⧸ Kw w b) → MonoidAlgebra S (GL (Fin a) (Fv F w) × GL (Fin b) (Fv F w)) :=
      fun x => MonoidAlgebra.single (x.1.out, x.2.out) 1 with hFq
    have h2 : (∑ c ∈ SphericalCosetFinset w (a + b) k, MonoidAlgebra.single (p (e c)) (1 : S)) -
        ∑ c ∈ SphericalCosetFinset w (a + b) k, Fq (pj (Ac c) (Bc c)) ∈ (Level.triv S ((SymplecticTransfer.IntegralGLSubgroup w (Fin a)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin b)))).ideal := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun c _ => single_sub_single_mem_trivialLevel_ideal _ ?_
      obtain ⟨κ₁, a₁, b₁⟩ := out_mk (U := Kw w a) (Ac c)
      obtain ⟨κ₂, a₂, b₂⟩ := out_mk (U := Kw w b) (Bc c)
      have e2 : ((pj (Ac c) (Bc c)).1.out, (pj (Ac c) (Bc c)).2.out)⁻¹ * p (e c) = (κ₁⁻¹, κ₂⁻¹) := by
        have c1 : (pj (Ac c) (Bc c)).1.out = Ac c * κ₁ := b₁
        have c2 : (pj (Ac c) (Bc c)).2.out = Bc c * κ₂ := b₂
        rw [h1, c1, c2]
        exact Prod.ext (by simp) (by simp)
      rw [e2]
      exact Subgroup.mem_prod.2 ⟨inv_mem a₁, inv_mem a₂⟩
    rw [sum_formulaS (S := S) hk Fq Ac Bc uc κc hκ hcc] at h2
    refine AutomorphicCohomology.LeviCosetHeckeOperator.trans3 h2 ?_
    rw [← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun q hq => ?_
    rw [← smul_sub]
    refine smul_mem_trivialLevel_ideal _ _ ?_
    have hd : heckeDoubleCosetTensor S w a b q.1 q.2 = ∑ α ∈ SphericalCosetFinset w a q.1, ∑ β ∈ SphericalCosetFinset w b q.2, Fq (α, β) := by
      unfold WeightedShifting.heckeDoubleCosetTensor
      rw [doubleCoset_eq_sum_single, doubleCoset_eq_sum_single, mapSumS, mapSumS, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [MonoidAlgebra.single_mul_single, one_mul, hFq]
      exact congrArg (fun z => MonoidAlgebra.single z (1 : S)) (Prod.ext (mul_one _) (one_mul _))
    rw [hd, sub_self]
    exact zero_mem _
end WeightedShifting
end
end
