import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.VonMangoldtPowerSums
import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums

noncomputable section
namespace FormsAsCovers.Tests
open Finset RamanujanBound RamanujanBound.Lat
open scoped Matrix
variable {R O K : Type} [CommRing R] {k j : ℕ} {ϖ : R} {A A' : Matrix (Fin k) (Fin k) R} {γ : GL (Fin k) R} {c : Fin k → ℕ}

def smith (ϖ : R) (γ : GL (Fin k) R) (c : Fin k → ℕ) : Matrix (Fin k) (Fin k) R := γ * .diagonal fun i => ϖ ^ c i

theorem mem_smith {v} : v ∈ (smith ϖ γ c).mulVecLin.range ↔ ∀ i, ϖ ^ c i ∣ (γ⁻¹.1 *ᵥ v) i := by
  simp only [dvd_def, Classical.skolem, ← Matrix.mulVec_diagonal (fun i => ϖ ^ c i), ← funext_iff]
  refine exists_congr fun u => ?_
  rw [Matrix.mulVecLin_apply, smith, ← Matrix.mulVec_mulVec, eq_comm]
  exact (inv_smul_eq_iff (g := γ)).symm

theorem det_smith : Associated (smith ϖ γ c).det (ϖ ^ ∑ i, c i) := by
  rw [smith, Matrix.det_mul, Matrix.det_diagonal, prod_pow_eq_pow_sum]; exact associated_unit_mul_left _ _ γ.det.isUnit

theorem exists_factor (h : A.mulVecLin.range ≤ A'.mulVecLin.range) : ∃ C, A = A' * C := by
  choose u e using fun i => h ⟨Pi.single i 1, rfl⟩
  exact ⟨.of fun i l => u l i, Matrix.ext fun i l => by simpa [Matrix.mul_apply'] using (congrFun (e l) i).symm.trans (rfl : _ = A' i ⬝ᵥ u l)⟩

structure Sublattices (ϖ : R) (k j : ℕ) where
  ι : Type
  [lattice : SemilatticeSup ι]
  [top : OrderTop ι]
  [fintype : Fintype ι]
  [finite : LocallyFiniteOrderTop ι]
  γ : ι → GL (Fin k) R
  c : ι → Fin k → ℕ
  ν : ι → ℤ
  sub : ι ↪o Submodule R (Fin k → R)
  sub_eq (x : ι) : sub x = (smith ϖ (γ x) (c x)).mulVecLin.range
  upper : IsUpperSet (Set.range sub)
  all {A : Matrix (Fin k) (Fin k) R} : Associated A.det (ϖ ^ j) → ∃ x, ∑ i, c x i = j ∧ sub x = A.mulVecLin.range
  sum (x : ι) : ∑ y ∈ Ici x, ν y = ∑ i, c x i

attribute [instance] Sublattices.lattice Sublattices.top Sublattices.fintype Sublattices.finite

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem exists_smith (p : Prime ϖ) {L : Submodule R (Fin k → R)} (h : ∀ v, ϖ ^ j • v ∈ L) : ∃ γ c, L = (smith ϖ γ c).mulVecLin.range := by
  obtain ⟨b, a, b', e⟩ := L.exists_smith_normal_form_of_rank_eq (Pi.basisFun R _) <| L.finrank_le.antisymm <|
    LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.lsmul R _ (ϖ ^ j)).codRestrict L h) fun _ _ e =>
      smul_right_injective _ (pow_ne_zero j p.ne_zero) (congrArg Subtype.val e)
  have mem (v) : v ∈ L ↔ ∀ i, a i ∣ b.repr v i := by
    simp only [b'.mem_submodule_iff', e, smul_smul, dvd_iff_exists_eq_mul_left, Classical.skolem]
    exact exists_congr fun u => by rw [b.ext_elem_iff]; simp only [b.repr_sum_self]
  have (i : Fin k) : ∃ c ≤ j, Associated (a i) (ϖ ^ c) := (dvd_prime_pow p j).1 (by simpa using (mem _).1 (h (b i)) i)
  choose c _ s using this
  refine ⟨⟨(Pi.basisFun R _).toMatrix b, b.toMatrix (Pi.basisFun R _), Module.Basis.toMatrix_mul_toMatrix_flip .., Module.Basis.toMatrix_mul_toMatrix_flip ..⟩, c, ?_⟩
  ext v
  have : b.toMatrix (Pi.basisFun R _) *ᵥ v = b.repr v := Module.Basis.toMatrix_mulVec_repr (Pi.basisFun R _) b v
  simp only [mem, mem_smith, Units.inv_mk, this, (s _).dvd_iff_dvd_left]

variable [CommRing O] [Algebra R O]

variable (O) in
structure Completes (ϖ : R) : Prop where
  prime : Prime ϖ
  irreducible : Irreducible (algebraMap R O ϖ)
  dense (x : O) : ∃ y u, x = algebraMap R O y + algebraMap R O ϖ * u

variable [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [Algebra R K] [IsScalarTower R O K] {B B' : Lat O K k}

variable (R) in
def globalPart (B : Lat O K k) : Submodule R (Fin k → R) := (B.sub.restrictScalars R).comap ((Algebra.linearMap R K).compLeft _)

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem diag_below : γ.map (algebraMap R K) • Lat.diag O K (fun i => c i) ≤ std O K k ∧
    (γ.map (algebraMap R K) • Lat.diag O K fun i => c i).level = -(∑ i, c i : ℕ) := by
  have e : γ.map (algebraMap R K) • std O K k = std O K k := smul_std_eq.2 ⟨γ.map (algebraMap R O), by ext; simp [← IsScalarTower.algebraMap_apply]⟩
  exact ⟨by rw [← e, Lat.smul_le_smul, ← Lat.diag_zero, diag_le_diag]; intro i; simp, by rw [level_smul, e]; simp⟩

namespace Completes
variable (h : Completes O ϖ)
include h
set_option linter.unusedSectionVars false

theorem dense_pow (j : ℕ) (x : O) : ∃ y u, x = algebraMap R O y + algebraMap R O ϖ ^ j * u := by
  induction j with
  | zero => exact ⟨0, x, by simp⟩
  | succ j ih =>
    obtain ⟨y, u, rfl⟩ := ih
    obtain ⟨y', u, rfl⟩ := h.dense u
    exact ⟨y + ϖ ^ j * y', u, by simp; ring⟩

theorem pow_dvd {y : R} : algebraMap R O ϖ ^ j ∣ algebraMap R O y ↔ ϖ ^ j ∣ y := by
  refine ⟨fun d => ?_, fun d => by simpa using map_dvd (algebraMap R O) d⟩
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    obtain ⟨y, rfl⟩ : ϖ ∣ y := not_not.1 fun n => h.irreducible.not_isUnit <|
      ((h.prime.coprime_iff_not_dvd.2 n).map (algebraMap R O)).isUnit_of_dvd ((dvd_pow_self _ j.succ_ne_zero).trans d)
    rw [pow_succ', map_mul, mul_dvd_mul_iff_left h.irreducible.ne_zero] at d
    exact pow_succ' ϖ j ▸ mul_dvd_mul_left ϖ (ih d)

theorem mem_diag {x : Fin k → O} : (fun i => algebraMap O K (x i)) ∈ (Lat.diag O K fun i => c i).sub ↔ ∀ i, algebraMap R O ϖ ^ c i ∣ x i := by
  refine Lat.mem_diag.trans (forall_congr' fun i => ?_)
  rw [(IsDiscreteValuationRing.associated_of_irreducible O h.irreducible (irreducible_unif O)).pow_pow.dvd_iff_dvd_left]
  refine exists_congr fun u => ?_
  rw [zpow_neg, Units.eq_inv_mul_iff_mul_eq, ← (IsFractionRing.injective O K).eq_iff, eq_comm]
  simp [unifUnit]

theorem globalPart_diag : globalPart R (γ.map (algebraMap R K) • Lat.diag O K fun i => c i) = (smith ϖ γ c).mulVecLin.range := by
  ext v
  rw [mem_smith]
  simp only [← h.pow_dvd, ← h.mem_diag (K := K), ← IsScalarTower.algebraMap_apply]
  simp only [RingHom.map_mulVec]
  exact Lat.mem_smul (O := O) (K := K)

theorem smul_std {g : GL (Fin k) K} (e : g.1 = (smith ϖ γ c).map (algebraMap R K)) : g • std O K k = γ.map (algebraMap R K) • Lat.diag O K fun i => c i := by
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible O (irreducible_unif O) h.irreducible
  rw [← torus_unit_smul fun i => u ^ c i, Lat.diag, ← mul_smul (torus _), ← map_mul, ← mul_smul]
  congr 1; ext1
  rw [e, smith, Matrix.map_mul, Matrix.diagonal_map (map_zero _), Units.val_mul, torus_val]
  congr 2; ext i
  simp [IsScalarTower.algebraMap_apply R O K ϖ, ← hu, unifUnit, mul_pow, mul_comm]

theorem primary (B : Lat O K k) : ∃ j : ℕ, ∀ x : Fin k → O, (fun i => algebraMap O K (algebraMap R O ϖ ^ j * x i)) ∈ B.sub :=
  (exists_scale_le (std O K k) B).imp fun j l x => le_def.1 l <| by
    simpa only [← Lat.diag_zero, scale_diag, Pi.zero_apply, add_zero] using (h.mem_diag (K := K) (c := fun _ => j)).2 fun i => dvd_mul_right _ (x i)

theorem le_of_global (s : B ≤ std O K k) (l : globalPart R B ≤ globalPart R B') : B ≤ B' := le_def.2 fun x m => by
  obtain ⟨j, p⟩ := h.primary (B ⊓ B')
  choose a e using mem_std.1 (le_def.1 s m)
  choose y u e' using fun i => h.dense_pow j (a i)
  obtain rfl : x = (fun i => algebraMap R K (y i)) + fun i => algebraMap O K (algebraMap R O ϖ ^ j * u i) := by
    ext i; rw [← e, e', map_add, ← IsScalarTower.algebraMap_apply]; rfl
  exact add_mem (@l y ((B.sub.add_mem_iff_left (p u).1).1 m)) (p u).2

theorem exists_diag (s : B ≤ std O K k) : ∃ (γ : GL (Fin k) R) (c : Fin k → ℕ), B = γ.map (algebraMap R K) • Lat.diag O K fun i => c i := by
  obtain ⟨j, p⟩ := h.primary B
  obtain ⟨γ, c, e⟩ := exists_smith (L := globalPart R B) (j := j) h.prime fun v => by
    have := p fun i => algebraMap R O (v i)
    simp only [← map_pow, ← map_mul, ← IsScalarTower.algebraMap_apply] at this
    exact this
  rw [← h.globalPart_diag (K := K)] at e
  exact ⟨γ, c, (h.le_of_global s e.le).antisymm (h.le_of_global diag_below.1 e.ge)⟩

theorem exists_sublattices [Finite (IsLocalRing.ResidueField O)] (n : j ≠ 0) : ∃ (L : Sublattices ϖ k j) (g : L.ι → GL (Fin k) K),
    (∀ x, (g x).1 = (smith ϖ (L.γ x) (L.c x)).map (algebraMap R K)) ∧ ∀ (α : Fin k → ℂ) (f : Lat O K k → ℂ), IsEigen α⁻¹ f →
      ∑ x with ∑ i, L.c x i = j, L.ν x * f (g x • std O K k) = ((√(residues O) : ℝ) : ℂ) ^ ((k - 1) * j) * (∑ i, α i ^ j) * f (std O K k) := by
  classical
  let s := (range (j + 1)).biUnion fun i => below i (std O K k)
  have mem {B} : B ∈ s ↔ B ≤ std O K k ∧ -j ≤ B.level := by
    simp only [s, mem_biUnion, mem_range, mem_below, level_std]
    exact ⟨fun ⟨_, _, l, _⟩ => ⟨l, by omega⟩, fun ⟨l, _⟩ => have := (level_mono l).trans_eq level_std; ⟨(-B.level).toNat, by omega, l, by omega⟩⟩
  let _ : SemilatticeSup s := Subtype.semilatticeSup fun _ _ a b => mem.2 ⟨sup_le (mem.1 a).1 (mem.1 b).1, (mem.1 a).2.trans (level_mono le_sup_left)⟩
  let _ : OrderTop s := { top := ⟨std O K k, by simp [mem]⟩, le_top x := (mem.1 x.2).1 }
  let _ : LocallyFiniteOrderTop s := .ofIci _ (fun x => {y | x ≤ y}) (by simp)
  choose γ c e using fun x : s => h.exists_diag (mem.1 x.2).1
  have level (x : s) : x.1.level = -(∑ i, c x i : ℕ) := (congrArg _ (e x)).trans diag_below.2
  have sub (x : s) := (congrArg (globalPart R) (e x)).trans h.globalPart_diag
  let ν (B : Lat O K k) := mangoldt (std O K k) (-B.level).toNat B
  have eν {i B} (m : B ∈ below i (std O K k)) : mangoldt (std O K k) i B = ν B := by
    simp only [mem_below, level_std] at m; unfold ν; congr; omega
  refine ⟨⟨s, γ, c, (ν ·), .ofMapLEIff (globalPart R ·.1) fun x _ => ⟨h.le_of_global (mem.1 x.2).1, fun l _ m => le_def.1 l m⟩, sub, ?_, fun {A} a => ?_, fun x => ?_⟩,
    fun x => .mkOfDetNeZero ((smith ϖ (γ x) (c x)).map (algebraMap R K)) ?_, fun _ => rfl, fun α f eigen => ?_⟩
  · rintro _ L l ⟨x, rfl⟩
    obtain ⟨δ, d, rfl⟩ := exists_smith (j := ∑ i, c x i) h.prime fun v => l <| (sub x).ge <| mem_smith.2 fun i => by
      rw [Matrix.mulVec_smul]; exact (pow_dvd_pow ϖ (single_le_sum (by simp) (mem_univ i))).mul_right _
    rw [← h.globalPart_diag (K := K)] at l
    exact ⟨⟨_, mem.2 ⟨diag_below.1, (mem.1 x.2).2.trans (level_mono (h.le_of_global (mem.1 x.2).1 l))⟩⟩, h.globalPart_diag⟩
  · obtain ⟨u, hu⟩ := a.dvd
    obtain ⟨δ, d, r⟩ := exists_smith (L := A.mulVecLin.range) (j := j) h.prime fun v => ⟨A.cramer (u • v), by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_cramer, hu, mul_smul]⟩
    have dvd {A A' : Matrix (Fin k) (Fin k) R} (l : A.mulVecLin.range ≤ A'.mulVecLin.range) : A'.det ∣ A.det := by obtain ⟨C, rfl⟩ := exists_factor l; simp
    have le {a b} := (pow_dvd_pow_iff (n := a) (m := b) h.prime.ne_zero h.prime.irreducible.not_isUnit).1
    have : ∑ i, d i = j := (le (det_smith.dvd'.trans ((dvd r.le).trans a.dvd))).antisymm (le (a.dvd'.trans ((dvd r.ge).trans det_smith.dvd)))
    have b := diag_below (O := O) (K := K) (γ := δ) (c := d)
    have m := mem.2 ⟨b.1, by rw [b.2, this]⟩
    exact ⟨⟨_, m⟩, by have := (level ⟨_, m⟩).symm.trans b.2; omega, h.globalPart_diag.trans r.symm⟩
  · have l := level x
    rw [← sum_mangoldt (B := x.1) (mem_below.2 ⟨(mem.1 x.2).1, by simp [l]⟩), 
      sum_congr (s₁ := range _) rfl fun i _ => sum_congr (s₁ := {C ∈ below i (std O K k) | x.1 ≤ C}) rfl fun _ m => eν (mem_filter.1 m).1,
      ← sum_biUnion fun a _ b _ n => disjoint_left.2 (by simp only [mem_filter, mem_below]; omega)]
    refine sum_bij (fun y _ => y.1) (fun y m => ?_) (fun _ _ _ _ => Subtype.ext) (fun B m => ?_) fun _ _ => rfl
    · have := level_mono (show x.1 ≤ y.1 from (mem_Ici (a := x)).1 m); have l := level y
      exact mem_biUnion.2 ⟨∑ i, c y i, mem_range.2 (by omega), mem_filter.2 ⟨mem_below.2 ⟨(mem.1 y.2).1, by simp [l]⟩, (mem_Ici.1 m : x ≤ y)⟩⟩
    · obtain ⟨_, -, m⟩ := mem_biUnion.1 m
      rw [mem_filter, mem_below] at m
      exact ⟨⟨B, mem.2 ⟨m.1.1, (mem.1 x.2).2.trans (level_mono m.2)⟩⟩, mem_Ici.2 m.2, rfl⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, (det_smith.map (algebraMap R K)).ne_zero_iff, map_pow, IsScalarTower.algebraMap_apply R O K]
    simp [h.irreducible.ne_zero]
  · rw [← smul_eq_mul _ (f _), ← sum_mangoldt_smul eigen n]
    have iff (x : s) : ∑ i, c x i = j ↔ x.1 ∈ below j (std O K k) := by simp only [mem_below, (mem.1 x.2).1, level x, level_std, true_and]; omega
    refine sum_bij (fun y _ => y.1) (fun y m => (iff y).1 (mem_filter.1 m).2) (fun _ _ _ _ => Subtype.ext) (fun B m => ?_) fun y m => ?_
    · exact ⟨⟨B, mem_biUnion.2 ⟨j, by simp, m⟩⟩, mem_filter.2 ⟨mem_univ _, (iff _).2 m⟩, rfl⟩
    · rw [h.smul_std rfl, ← e, eν ((iff y).1 (mem_filter.1 m).2), zsmul_eq_mul]

end Completes

open NumberField IsDedekindDomain HeightOneSpectrum WithZero in
theorem completes {E : Type} [Field E] [NumberField E] {v : HeightOneSpectrum (𝓞 E)} {ϖ : 𝓞 E} (h : v.asIdeal = .span {ϖ}) :
    Completes (v.adicCompletionIntegers E) ϖ := by
  have ne : ϖ ≠ 0 := by simpa [h] using v.ne_bot
  have map (y : 𝓞 E) : (algebraMap _ (v.adicCompletionIntegers E) y).1 = algebraMap E _ (algebraMap _ E y) := rfl
  have valued (y : E) : Valued.v (algebraMap E (v.adicCompletion E) y) = v.valuation E y := valuedAdicCompletion_eq_valuation' v y
  have val : Valued.v (algebraMap _ (v.adicCompletionIntegers E) ϖ).1 = exp (-1 : ℤ) := by
    rw [map, valued, valuation_of_algebraMap, v.intValuation_singleton ne h]
  have int := adicCompletionIntegers.integers E v
  have dvd (x : v.adicCompletionIntegers E) : algebraMap _ _ ϖ ∣ x ↔ Valued.v x.1 < 1 := by
    rw [int.dvd_iff_le]
    change Valued.v x.1 ≤ Valued.v (algebraMap _ (v.adicCompletionIntegers E) ϖ).1 ↔ _
    rw [val, ← lt_mul_exp_iff_le exp_ne_zero, ← exp_add]; rfl
  refine ⟨(Ideal.span_singleton_prime ne).1 (h ▸ v.isPrime), (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (Ideal.ext fun x => ?_), fun x => ?_⟩
  · rw [Ideal.mem_span_singleton, dvd]; exact Valuation.Integer.not_isUnit_iff_valuation_lt_one
  obtain ⟨y, l⟩ := (denseRange_algebraMap E v).exists_dist_lt x.1 one_pos
  rw [dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at l
  obtain ⟨a, l'⟩ := v.exists_valuation_sub_lt_of_integer (x := y) (by rw [← valued, ← sub_sub_cancel x.1 (algebraMap _ _ y)]; exact Valuation.map_sub_le _ x.2 l.le) 1
  rw [← valued, map_sub] at l'
  obtain ⟨u, e⟩ := (dvd (x - algebraMap _ _ a)).2 (sub_sub_sub_cancel_right x.1 .. ▸ Valuation.map_sub_lt _ l l' :)
  exact ⟨a, u, eq_add_of_sub_eq' e⟩

end FormsAsCovers.Tests
