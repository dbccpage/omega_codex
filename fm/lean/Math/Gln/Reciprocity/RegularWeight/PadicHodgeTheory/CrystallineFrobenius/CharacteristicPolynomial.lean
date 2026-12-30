import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.DirectSums
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Stalks
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.PeriodRingOfPiece
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
section
open Polynomial
noncomputable section
namespace EichlerShimuraIwahori.CharpolyOfKillingProduct
variable {p : ℕ} [Fact p.Prime]

theorem mem_of_root {n : ℕ} (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (s : Multiset (PadicHodge.Qp p))
    (hk : aeval A (s.map fun β => X - C β).prod = 0) {r : PadicHodge.Qp p} (hr : IsRoot A.charpoly r) : r ∈ s := by
  have h1 : r ∈ spectrum (PadicHodge.Qp p) A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have h2 := spectrum.subset_polynomial_aeval A (s.map fun β => X - C β).prod ⟨r, h1, rfl⟩
  rw [hk] at h2
  have h3 : eval r (s.map fun β => X - C β).prod = 0 := by
    by_contra hne
    rw [spectrum.mem_iff, sub_zero] at h2
    exact h2 ((IsUnit.mk0 _ hne).map (algebraMap (PadicHodge.Qp p) (Matrix (Fin n) (Fin n) (PadicHodge.Qp p))))
  rw [eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h3
  obtain ⟨b, hb, he⟩ := Multiset.mem_map.mp h3
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at he
  rwa [sub_eq_zero.mp he]

theorem charpolyOfKillingProduct_holds : EichlerShimuraIwahori.CharpolyOfKillingProduct₂ p := by
  intro n A s hs hk hdet huniq
  have hsp : A.charpoly.Splits := IsAlgClosed.splits _
  have hcard : A.charpoly.roots.card = n := by
    rw [splits_iff_card_roots.mp hsp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hrs : A.charpoly.roots = s := by
    apply huniq _ hcard
    · intro β hβ
      exact mem_of_root A s hk (isRoot_of_mem_roots hβ)
    · rw [← Matrix.det_eq_prod_roots_charpoly, hdet]
  rw [← hrs]
  exact hsp.eq_prod_roots_of_monic (Matrix.charpoly_monic A)

end EichlerShimuraIwahori.CharpolyOfKillingProduct
end
end
section
open scoped TensorProduct Matrix Classical
open PadicHodge Polynomial
noncomputable section
namespace EichlerShimuraIwahori.CrystallineQuotientKilling
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ]

def lift (H : Subgroup (Γ p)) (i : H →* Δ) {m : ℕ} (σ : Δ →* Matrix (Fin m) (Fin m) (Qp p)) : LRep p m :=
  fun g => if h : g ∈ H then σ.toHomUnits (i ⟨g, h⟩) else 1

theorem lift_val {H : Subgroup (Γ p)} (i : H →* Δ) {m : ℕ} (σ : Δ →* Matrix (Fin m) (Fin m) (Qp p))
    {g : Γ p} (hg : g ∈ H) : (lift H i σ g).val = σ (i ⟨g, hg⟩) := by
  simp [lift, hg]

theorem scalar_mv {n : ℕ} (c : Qp p) (x : Fin n → Qp p) : Matrix.scalar (Fin n) c *ᵥ x = c • x := by
  ext l; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem mv_comm {n m : ℕ} (ψ : BQ p →ₐ[Qp p] BQ p) (M : Matrix (Fin m) (Fin n) (Qp p)) (x : Fin n → BQ p) :
    (fun l => ψ ((M.map (algebraMap _ (BQ p)) *ᵥ x) l)) = M.map (algebraMap _ (BQ p)) *ᵥ fun l => ψ (x l) := by
  funext l
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, AlgHom.commutes]

theorem mv_phi {n m : ℕ} (M : Matrix (Fin m) (Fin n) (Qp p)) (k : ℕ) (x : Fin n → BQ p) :
    phi k (M.map (algebraMap _ (BQ p)) *ᵥ x) = M.map (algebraMap _ (BQ p)) *ᵥ phi k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : ∀ {r : ℕ} (y : Fin r → BQ p), phi (k + 1) y = fun l => coeffTensorMap (Qp p) (φB (p := p)) (phi k y l) :=
      fun y => funext fun l => Function.iterate_succ_apply' _ _ _
    rw [e, e, ih]
    exact mv_comm (coeffTensorMap (Qp p) (φB (p := p))) M (phi k x)

theorem mulVec_mem_dsp_of_intertwining {n m : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {τ : LRep p m} (M : Matrix (Fin m) (Fin n) (Qp p))
    (hM : ∀ g ∈ H, M * (ρ g).val = (τ g).val * M) {x : Fin n → BQ p} (hx : x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H ρ) :
    M.map (algebraMap _ (BQ p)) *ᵥ x ∈ PeriodModulesAndTowers.PeriodInvariants₃ σB H τ := by
  intro g hg
  rw [mv_comm (coeffTensorMap (Qp p) (σB g)) M x, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← hM g hg, Matrix.map_mul,
    ← Matrix.mulVec_mulVec, hx g hg]

theorem crystalline_subrepresentation {n m : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {τ : LRep p m} {ι : Matrix (Fin n) (Fin m) (Qp p)}
    {l : Matrix (Fin m) (Fin n) (Qp p)} (hc : Crys H ρ) (hl : l * ι = 1)
    (e : ∀ g ∈ H, (ρ g).val * ι = ι * (τ g).val) : Crys H τ :=
  (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (S := Set.univ) hl e ⟨hc, fun _ _ _ => trivial⟩).1

theorem crystalline_quotient {n m : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {τ : LRep p m} {q : Matrix (Fin m) (Fin n) (Qp p)}
    {s : Matrix (Fin n) (Fin m) (Qp p)} (hc : Crys H ρ) (hs : q * s = 1)
    (e : ∀ g ∈ H, q * (ρ g).val = (τ g).val * q) : Crys H τ :=
  (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (S := Set.univ) hs e ⟨hc, fun _ _ _ => trivial⟩).1

theorem scalarFrobeniusSumKills_subquotient (h1 : SubQ p) (h2 : Laws p) {n m : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {τ : LRep p m} {f E : ℕ}
    {a : ℕ → Qp p} (A : Submodule (Qp p) (Fin n → Qp p)) (π : A →ₗ[Qp p] (Fin m → Qp p)) (hf : ResidueFieldDegreeDivides H f)
    (hπ : Function.Surjective π)
    (he : ∀ g ∈ H, ∀ x : A, ∃ h : (ρ g).val *ᵥ x ∈ A, π ⟨_, h⟩ = (τ g).val *ᵥ π x)
    (hc : Crys H ρ) (hk : ScalarFrobeniusSumKills H ρ f E a) : ScalarFrobeniusSumKills H τ f E a := by
  rw [h2.scal] at hk ⊢
  refine h1 n m H ρ τ f E _ _ A π hf hπ he (fun e _ x => ⟨?_, ?_⟩) hc hk
  · rw [scalar_mv]; exact A.smul_mem (a e) x.2
  · rw [scalar_mv (a e) (π x), ← map_smul]
    congr 1
    exact Subtype.ext (scalar_mv (a e) (x : Fin n → Qp p))

end EichlerShimuraIwahori.CrystallineQuotientKilling
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.CrystallineQuotientKilling
noncomputable section
namespace EichlerShimuraIwahori.CrystallineKilledSubquotient
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ]

def IsCrystallineKilledBy (H : Subgroup (Γ p)) (i : H →* Δ) (f E : ℕ) (a : ℕ → Qp p) :
    ∀ m : ℕ, (Δ →* Matrix (Fin m) (Fin m) (Qp p)) → Prop :=
  fun _ σ => Crys H (lift H i σ) ∧ ScalarFrobeniusSumKills H (lift H i σ) f E a

variable {H : Subgroup (Γ p)} {i : H →* Δ} {f E : ℕ} {a : ℕ → Qp p}

theorem isCrystallineKilledBy_sub (h1 : SubQ p) (h2 : Laws p) (hf : ResidueFieldDegreeDivides H f) {n b : ℕ} (ρ : Δ →* Matrix (Fin n) (Fin n) (Qp p))
    (σ : Δ →* Matrix (Fin b) (Fin b) (Qp p)) (R : Matrix (Fin b) (Fin n) (Qp p)) (I : Matrix (Fin n) (Fin b) (Qp p))
    (hc : IsCrystallineKilledBy H i f E a n ρ) (hRI : R * I = 1) (he : ∀ g, ρ g * I = I * σ g) : IsCrystallineKilledBy H i f E a b σ := by
  refine ⟨crystalline_subrepresentation hc.1 hRI fun g hg => ?_, ?_⟩
  · rw [lift_val i ρ hg, lift_val i σ hg]; exact he _
  · let A := LinearMap.range (Matrix.toLin' I)
    refine scalarFrobeniusSumKills_subquotient h1 h2 A ((Matrix.toLin' R).comp A.subtype) hf (fun v => ⟨⟨I *ᵥ v, v, rfl⟩, ?_⟩) ?_ hc.1 hc.2
    · simp [Matrix.mulVec_mulVec, hRI]
    · rintro g hg ⟨_, v, rfl⟩
      rw [lift_val i ρ hg, lift_val i σ hg]
      refine ⟨⟨σ (i ⟨g, hg⟩) *ᵥ v, ?_⟩, ?_⟩
      · simp [Matrix.mulVec_mulVec, he]
      · simp [Matrix.mulVec_mulVec, he, ← Matrix.mul_assoc, hRI]

theorem isCrystallineKilledBy_quotient (h1 : SubQ p) (h2 : Laws p) (hf : ResidueFieldDegreeDivides H f) {n b : ℕ} (ρ : Δ →* Matrix (Fin n) (Fin n) (Qp p))
    (σ : Δ →* Matrix (Fin b) (Fin b) (Qp p)) (q : Matrix (Fin b) (Fin n) (Qp p)) (s : Matrix (Fin n) (Fin b) (Qp p))
    (hc : IsCrystallineKilledBy H i f E a n ρ) (hqs : q * s = 1) (he : ∀ g, q * ρ g = σ g * q) : IsCrystallineKilledBy H i f E a b σ := by
  refine ⟨crystalline_quotient hc.1 hqs fun g hg => ?_, ?_⟩
  · rw [lift_val i ρ hg, lift_val i σ hg]; exact he _
  · refine scalarFrobeniusSumKills_subquotient h1 h2 ⊤ ((Matrix.toLin' q).comp (⊤ : Submodule (Qp p) (Fin n → Qp p)).subtype) hf
      (fun v => ⟨⟨s *ᵥ v, trivial⟩, ?_⟩) ?_ hc.1 hc.2
    · simp [Matrix.mulVec_mulVec, hqs]
    · intro g hg x
      rw [lift_val i ρ hg, lift_val i σ hg]
      exact ⟨trivial, by simp [Matrix.mulVec_mulVec, he]⟩

end EichlerShimuraIwahori.CrystallineKilledSubquotient
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.CrystallineQuotientKilling
noncomputable section
namespace EichlerShimuraIwahori.MatrixKilledSubquotient
variable {p : ℕ} [Fact p.Prime]

theorem ker_ne {K : Type} [Field K] {n E : ℕ} (hn : 0 < n) (N : ℕ → Matrix (Fin n) (Fin n) K)
    (hc : ∀ e < E, ∀ e' < E, Commute (N e) (N e')) (hN : ∀ e < E, IsNilpotent (N e)) :
    ∃ v : Fin n → K, v ≠ 0 ∧ ∀ e < E, N e *ᵥ v = 0 := by
  have key : ∀ j ≤ E, ∃ v : Fin n → K, v ≠ 0 ∧ ∀ e < j, N e *ᵥ v = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → K)
      exact ⟨v, hv, fun e he => absurd he (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, hv, hv0⟩ := ih (by omega)
      have hex : ∃ k, (N j) ^ k *ᵥ v = 0 := by
        obtain ⟨k, hk⟩ := hN j (by omega)
        exact ⟨k, by rw [hk, Matrix.zero_mulVec]⟩
      classical
      let k := Nat.find hex
      have hk : (N j) ^ k *ᵥ v = 0 := Nat.find_spec hex
      have hk0 : k ≠ 0 := fun h0 => hv (by rw [h0] at hk; simpa using hk)
      have hmin : (N j) ^ (k - 1) *ᵥ v ≠ 0 := Nat.find_min hex (by omega)
      refine ⟨(N j) ^ (k - 1) *ᵥ v, hmin, fun e he => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
      · rw [Matrix.mulVec_mulVec, ((hc e (by omega) j (by omega)).pow_right (k - 1)).eq,
          ← Matrix.mulVec_mulVec, hv0 e he, Matrix.mulVec_zero]
      · rw [Matrix.mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), hk]
  exact key E le_rfl

theorem tw_pow {K : Type} [Field K] {a b : ℕ} {X : Matrix (Fin b) (Fin b) K} {Y : Matrix (Fin a) (Fin a) K}
    {q : Matrix (Fin b) (Fin a) K} {s : Matrix (Fin a) (Fin b) K} (hX : X * q = q * Y) (hqs : q * s = 1) (k : ℕ) :
    X ^ k = q * Y ^ k * s := by
  have h : ∀ k : ℕ, X ^ k * q = q * Y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hX, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  rw [← h k, Matrix.mul_assoc, hqs, Matrix.mul_one]

theorem tw_comm {K : Type} [Field K] {a b : ℕ} {X X' : Matrix (Fin b) (Fin b) K} {Y Y' : Matrix (Fin a) (Fin a) K}
    {q : Matrix (Fin b) (Fin a) K} {s : Matrix (Fin a) (Fin b) K} (hX : X * q = q * Y) (hX' : X' * q = q * Y')
    (hc : Commute Y Y') (hqs : q * s = 1) : Commute X X' := by
  have e1 : X * X' = q * (Y * Y') * s := by
    rw [← Matrix.mul_one (X * X'), ← hqs, ← Matrix.mul_assoc, Matrix.mul_assoc X, hX', ← Matrix.mul_assoc, hX,
      Matrix.mul_assoc q]
  have e2 : X' * X = q * (Y' * Y) * s := by
    rw [← Matrix.mul_one (X' * X), ← hqs, ← Matrix.mul_assoc, Matrix.mul_assoc X', hX, ← Matrix.mul_assoc, hX',
      Matrix.mul_assoc q]
  show X * X' = X' * X
  rw [e1, e2, hc.eq]

variable {H : Subgroup (Γ p)} {f E : ℕ}

theorem matrixFrobeniusSumKills_sub (h1 : SubQ p) (hf : ResidueFieldDegreeDivides H f) {n m : ℕ} {ρ : LRep p n} {τ : LRep p m}
    {T : ℕ → Matrix (Fin n) (Fin n) (Qp p)} {S : ℕ → Matrix (Fin m) (Fin m) (Qp p)}
    {R : Matrix (Fin m) (Fin n) (Qp p)} {I : Matrix (Fin n) (Fin m) (Qp p)} (hRI : R * I = 1)
    (he : ∀ g ∈ H, (ρ g).val * I = I * (τ g).val) (hT : ∀ e < E, T e * I = I * S e) (hc : Crys H ρ)
    (hk : MatrixFrobeniusSumKills H ρ f E T) : MatrixFrobeniusSumKills H τ f E S := by
  let A := LinearMap.range (Matrix.toLin' I)
  refine h1 n m H ρ τ f E T S A ((Matrix.toLin' R).comp A.subtype) hf (fun v => ⟨⟨I *ᵥ v, v, rfl⟩, ?_⟩) ?_ ?_ hc hk
  · simp [Matrix.mulVec_mulVec, hRI]
  · rintro g hg ⟨_, v, rfl⟩
    refine ⟨⟨(τ g).val *ᵥ v, ?_⟩, ?_⟩
    · simp [Matrix.mulVec_mulVec, he g hg]
    · simp [Matrix.mulVec_mulVec, he g hg, ← Matrix.mul_assoc, hRI]
  · rintro e he' ⟨_, v, rfl⟩
    refine ⟨⟨S e *ᵥ v, ?_⟩, ?_⟩
    · simp [Matrix.mulVec_mulVec, hT e he']
    · simp [Matrix.mulVec_mulVec, hT e he', ← Matrix.mul_assoc, hRI]

theorem matrixFrobeniusSumKills_quotient (h1 : SubQ p) (hf : ResidueFieldDegreeDivides H f) {n m : ℕ} {ρ : LRep p n} {τ : LRep p m}
    {T : ℕ → Matrix (Fin n) (Fin n) (Qp p)} {S : ℕ → Matrix (Fin m) (Fin m) (Qp p)}
    {q : Matrix (Fin m) (Fin n) (Qp p)} {s : Matrix (Fin n) (Fin m) (Qp p)} (hqs : q * s = 1)
    (he : ∀ g ∈ H, q * (ρ g).val = (τ g).val * q) (hT : ∀ e < E, q * T e = S e * q) (hc : Crys H ρ)
    (hk : MatrixFrobeniusSumKills H ρ f E T) : MatrixFrobeniusSumKills H τ f E S := by
  refine h1 n m H ρ τ f E T S ⊤ ((Matrix.toLin' q).comp (⊤ : Submodule (Qp p) (Fin n → Qp p)).subtype) hf
    (fun v => ⟨⟨s *ᵥ v, trivial⟩, ?_⟩) ?_ ?_ hc hk
  · simp [Matrix.mulVec_mulVec, hqs]
  · intro g hg x
    exact ⟨trivial, by simp [Matrix.mulVec_mulVec, he g hg]⟩
  · intro e he' x
    exact ⟨trivial, by simp [Matrix.mulVec_mulVec, hT e he']⟩

end EichlerShimuraIwahori.MatrixKilledSubquotient
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.CrystallineQuotientKilling EichlerShimuraIwahori.CrystallineKilledSubquotient EichlerShimuraIwahori.MatrixKilledSubquotient
noncomputable section
namespace EichlerShimuraIwahori.CommonKernelDecomposition
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ] {H : Subgroup (Γ p)} {i : H →* Δ} {f E : ℕ} {a : ℕ → Qp p}

theorem scal_mul {b n : ℕ} (c : Qp p) (q : Matrix (Fin b) (Fin n) (Qp p)) :
    Matrix.scalar (Fin b) c * q = q * Matrix.scalar (Fin n) c := by
  rw [Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, ← Matrix.smul_eq_mul_diagonal]

theorem sub_tw {b n : ℕ} {X : Matrix (Fin b) (Fin b) (Qp p)} {Y : Matrix (Fin n) (Fin n) (Qp p)}
    {q : Matrix (Fin b) (Fin n) (Qp p)} (c : Qp p) (h : X * q = q * Y) :
    (X - Matrix.scalar (Fin b) c) * q = q * (Y - Matrix.scalar (Fin n) c) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, h, scal_mul]

def commonEigenKernel {n : ℕ} (T : ℕ → Matrix (Fin n) (Fin n) (Qp p)) (E : ℕ) (a : ℕ → Qp p) : Submodule (Qp p) (Fin n → Qp p) :=
  ⨅ e : Fin E, LinearMap.ker (Matrix.toLin' (T e - Matrix.scalar (Fin n) (a e)))

theorem mem_commonEigenKernel {n : ℕ} (T : ℕ → Matrix (Fin n) (Fin n) (Qp p)) (v : Fin n → Qp p) :
    v ∈ commonEigenKernel T E a ↔ ∀ e < E, (T e - Matrix.scalar (Fin n) (a e)) *ᵥ v = 0 := by
  simp only [commonEigenKernel, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.toLin'_apply]
  exact ⟨fun h e he => h ⟨e, he⟩, fun h e => h e e.2⟩

theorem decomp (h1 : SubQ p) (h2 : Laws p) (hf : ResidueFieldDegreeDivides H f) : ∀ (n : ℕ) (τ : Δ →* Matrix (Fin n) (Fin n) (Qp p))
    (T : ℕ → Matrix (Fin n) (Fin n) (Qp p)), (∀ e < E, ∀ g, Commute (T e) (τ g)) →
    (∀ e < E, ∀ e' < E, Commute (T e) (T e')) → (∀ e < E, IsNilpotent (T e - Matrix.scalar _ (a e))) →
    Crys H (lift H i τ) → MatrixFrobeniusSumKills H (lift H i τ) f E T →
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ) (σ : ∀ j, Δ →* Matrix (Fin (m j)) (Fin (m j)) (Qp p)),
      (∀ j, WeilDeligneTheory.Irred (σ j)) ∧ (∀ j, IsCrystallineKilledBy H i f E a _ (σ j)) ∧
      (Finset.univ.val.map fun j => WeilDeligneTheory.trc (σ j)).sum = WeilDeligneTheory.trc τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ T hTτ hTT hN hc hk
  by_cases hn : n = 0
  · subst hn
    refine ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, fun j => j.elim, fun j => j.elim, ?_⟩
    funext g; simp [WeilDeligneTheory.trc]
  have hKs : ∀ g, WeilDeligneTheory.Stab (τ g) (commonEigenKernel T E a) := fun g v hv => (mem_commonEigenKernel T _).2 fun e he => by
    have hc' : Commute (T e - Matrix.scalar _ (a e)) (τ g) :=
      (hTτ e he g).sub_left (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _)
    rw [Matrix.mulVec_mulVec, hc'.eq, ← Matrix.mulVec_mulVec, (mem_commonEigenKernel T v).1 hv e he, Matrix.mulVec_zero]
  obtain ⟨v, hv0, hv⟩ := ker_ne (Nat.pos_of_ne_zero hn) (fun e => T e - Matrix.scalar _ (a e))
    (fun e he e' he' => ((hTT e he e' he').sub_left (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _)).sub_right
      (Matrix.scalar_commute _ (fun _ => Commute.all _ _) _).symm) hN
  have hK0 : commonEigenKernel T E a ≠ ⊥ := fun h => hv0 (by
    have := (mem_commonEigenKernel T v).2 hv
    rwa [h, Submodule.mem_bot] at this)
  obtain ⟨W, c⟩ := Submodule.exists_isCompl (commonEigenKernel T E a)
  obtain ⟨b1, σ, R, I, hb1, a1, a2, a3, -, -⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.piece τ hKs c
  have ha0 : 0 < b1 := hb1 ▸ Nat.pos_of_ne_zero fun e => hK0 (Submodule.finrank_eq_zero.1 e)
  obtain ⟨b, l, q, s, hb, l1, q1, q2, q3⟩ := PerfectRingCohomology.PhiModuleAlgebra.ex_split I R a1
  have hTI : ∀ e < E, T e * I = I * (Matrix.scalar (Fin b1) (a e) : Matrix (Fin b1) (Fin b1) (Qp p)) := fun e he => by
    have h0 : ((T e - Matrix.scalar (Fin n) (a e)) * I : Matrix (Fin n) (Fin b1) (Qp p)) = 0 :=
      Matrix.toLin'.injective (LinearMap.ext fun v => by
        rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, (mem_commonEigenKernel T _).1 (a3 v) e he, map_zero, LinearMap.zero_apply])
    rw [Matrix.sub_mul, sub_eq_zero] at h0
    rw [h0]; exact scal_mul (a e) I
  have e0 : ∀ g, q * τ g * I = 0 := fun g => by
    rw [Matrix.mul_assoc, a2, ← Matrix.mul_assoc, q2, Matrix.zero_mul]
  have sq : s * q = 1 - I * l := eq_sub_of_add_eq' q3
  let τ2 := WeilDeligneTheory.cmp τ q s q1 fun g g' => by
    rw [sq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, ← Matrix.mul_assoc, e0,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have tq : ∀ g, q * τ g = τ2 g * q := fun g => by
    show _ = q * τ g * s * q
    conv_lhs => rw [← Matrix.mul_one (q * τ g), ← q3]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e0, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]
  have eT : ∀ e < E, q * T e * I = 0 := fun e he => by
    rw [Matrix.mul_assoc, hTI e he, ← Matrix.mul_assoc, q2, Matrix.zero_mul]
  have tT : ∀ e < E, q * T e = (q * T e * s) * q := fun e he => by
    conv_lhs => rw [← Matrix.mul_one (q * T e), ← q3]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, eT e he, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]
  have qe : ∀ g ∈ H, q * (lift H i τ g).val = (lift H i τ2 g).val * q := fun g hg => by
    rw [lift_val i τ hg, lift_val i τ2 hg]; exact tq _
  obtain ⟨ι', _, m', σ'', d1, d2, d3⟩ := ih b (by omega) τ2 (fun e => q * T e * s)
    (fun e he g => tw_comm (tT e he).symm (tq g).symm (hTτ e he g) q1)
    (fun e he e' he' => tw_comm (tT e he).symm (tT e' he').symm (hTT e he e' he') q1)
    (fun e he => by
      obtain ⟨k, hk⟩ := hN e he
      exact ⟨k, by rw [tw_pow (sub_tw (a e) (tT e he).symm) q1 k, hk, Matrix.mul_zero, Matrix.zero_mul]⟩)
    (crystalline_quotient hc q1 qe) (matrixFrobeniusSumKills_quotient h1 hf q1 qe (fun e he => tT e he) hc hk)
  have se : ∀ g ∈ H, (lift H i τ g).val * I = I * (lift H i σ g).val := fun g hg => by
    rw [lift_val i τ hg, lift_val i σ hg]; exact a2 _
  have hσ : IsCrystallineKilledBy H i f E a b1 σ := ⟨crystalline_subrepresentation hc a1 se, (h2.scal _ _ _ _ _ _).2 (matrixFrobeniusSumKills_sub h1 hf a1 se hTI hc hk)⟩
  obtain ⟨ι, _, m, σ', c1, c2, c3⟩ := UnitarySimilitudeShimura.Cr.jh (IsCrystallineKilledBy H i f E a)
    (fun ρ σ R I hc h h' => isCrystallineKilledBy_sub h1 h2 hf ρ σ R I hc h h')
    (fun ρ σ q s hc h h' => isCrystallineKilledBy_quotient h1 h2 hf ρ σ q s hc h h') b1 σ hσ
  have tr : ∀ g, WeilDeligneTheory.trc τ g = WeilDeligneTheory.trc σ g + WeilDeligneTheory.trc τ2 g := fun g => by
    show (τ g).trace = (σ g).trace + (q * τ g * s).trace
    have e1 : σ g = l * (τ g * I) := by rw [a2, ← Matrix.mul_assoc, l1, Matrix.one_mul]
    calc (τ g).trace = (τ g * (I * l + s * q)).trace := by rw [q3, Matrix.mul_one]
      _ = (l * (τ g * I)).trace + (q * (τ g * s)).trace := by
        rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm l, Matrix.trace_mul_comm q,
          Matrix.mul_assoc, Matrix.mul_assoc]
      _ = _ := by rw [← e1, Matrix.mul_assoc q]
  refine ⟨ι ⊕ ι', inferInstance, Sum.rec m m', Sum.rec σ' σ'', Sum.rec c1 d1, Sum.rec c2 d2, ?_⟩
  rw [← Finset.sum_eq_multiset_sum, Fintype.sum_sum_type]
  show (∑ j, WeilDeligneTheory.trc (σ' j)) + ∑ j, WeilDeligneTheory.trc (σ'' j) = _
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, c3, d3]
  funext g
  exact (tr g).symm

end EichlerShimuraIwahori.CommonKernelDecomposition
end
end
section
open scoped TensorProduct Matrix
open PadicHodge Polynomial EichlerShimuraIwahori.CrystallineQuotientKilling
noncomputable section
namespace EichlerShimuraIwahori.KilledSumMatrixVector
variable {p : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ] {H : Subgroup (Γ p)} {i : H →* Δ} {f E : ℕ} {a : ℕ → Qp p}

theorem sum_smul_phi_mulVec {n m : ℕ} (M : Matrix (Fin m) (Fin n) (Qp p)) (x : Fin n → BQ p) :
    ∑ e ∈ Finset.range E, a e • phi (f * e) (M.map (algebraMap _ (BQ p)) *ᵥ x) =
      M.map (algebraMap _ (BQ p)) *ᵥ ∑ e ∈ Finset.range E, a e • phi (f * e) x := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mulVec_smul, mv_phi]

theorem kilC_of_sum_decomposition {ι : Type} [Fintype ι] {n : ℕ} {m : ι → ℕ} (σ : ∀ j, Δ →* Matrix (Fin (m j)) (Fin (m j)) (Qp p))
    (τ : Δ →* Matrix (Fin n) (Fin n) (Qp p)) (r : ∀ j, Matrix (Fin (m j)) (Fin n) (Qp p))
    (I : ∀ j, Matrix (Fin n) (Fin (m j)) (Qp p)) (rc : ∀ j g, r j * τ g = σ j g * r j) (d5 : ∑ j, I j * r j = 1)
    (hK : ∀ j, ScalarFrobeniusSumKills H (lift H i (σ j)) f E a) : ScalarFrobeniusSumKills H (lift H i τ) f E a := by
  intro x hx
  have hz : ∀ j, (r j).map (algebraMap _ (BQ p)) *ᵥ ∑ e ∈ Finset.range E, a e • phi (f * e) x = 0 := fun j => by
    rw [← sum_smul_phi_mulVec]
    refine hK j _ (mulVec_mem_dsp_of_intertwining (r j) (fun g hg => ?_) hx)
    rw [lift_val i τ hg, lift_val i (σ j) hg]; exact rc j _
  have h1 : (1 : Matrix (Fin n) (Fin n) (BQ p)) = ∑ j, (I j).map (algebraMap _ (BQ p)) * (r j).map (algebraMap _ (BQ p)) := by
    have := congrArg (algebraMap (Qp p) (BQ p)).mapMatrix d5
    rw [map_one, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_mul]
  rw [← Matrix.one_mulVec (∑ e ∈ Finset.range E, a e • phi (f * e) x), h1, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Matrix.mulVec_mulVec, hz j, Matrix.mulVec_zero]

end EichlerShimuraIwahori.KilledSumMatrixVector
end
end
section
open scoped TensorProduct Matrix Classical
open PadicHodge Polynomial EichlerShimuraIwahori.CrystallineQuotientKilling EichlerShimuraIwahori.CrystallineKilledSubquotient
noncomputable section
namespace EichlerShimuraIwahori.SemisimpleKilledReduction
variable {p : ℕ} [Fact p.Prime]

theorem semisimplificationKilling_of_subquotient (h1 : SubQ p) (h2 : Laws p) : EichlerShimuraIwahori.SemisimplificationKilling p := by
  intro n Δ _ H i R R' ρ ρ' f E T a hf hρ hss htr hTR hTT hN hc hk
  let τ : Δ →* Matrix (Fin n) (Fin n) (Qp p) := (Units.coeHom _).comp R
  let τ' : Δ →* Matrix (Fin n) (Fin n) (Qp p) := (Units.coeHom _).comp R'
  have e1 : ∀ g ∈ H, (ρ g).val * 1 = 1 * (lift H i τ g).val := fun g hg => by
    rw [lift_val i τ hg, Matrix.mul_one, Matrix.one_mul]
    exact congrArg Units.val (hρ ⟨g, hg⟩).1
  have hc' := crystalline_subrepresentation hc (Matrix.one_mul 1) e1
  have hk' := EichlerShimuraIwahori.MatrixKilledSubquotient.matrixFrobeniusSumKills_sub h1 hf (Matrix.one_mul 1) e1 (fun e _ => by rw [Matrix.mul_one, Matrix.one_mul]) hc hk
  obtain ⟨ι, _, m, σ, c1, cC, t⟩ := EichlerShimuraIwahori.CommonKernelDecomposition.decomp h1 h2 hf n τ T (fun e he g => hTR e he g) hTT hN hc' hk'
  have hss' : AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep τ' := fun U hU => by
    obtain ⟨W, w1, w2⟩ := hss U hU
    exact ⟨W, w2, w1⟩
  have e : WeilDeligneTheory.trc τ = WeilDeligneTheory.trc τ' := funext fun g => htr g
  obtain ⟨ι', _, m', s', r', i', d1, d2, d3, d4, d5⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.IsSemisimpleMatrixRep.dc n τ' hss'
  have tr' : (Finset.univ.val.map fun j => WeilDeligneTheory.trc (s' j)).sum = WeilDeligneTheory.trc τ' := by
    funext g
    rw [WeilDeligneTheory.trc, ← mul_one (τ' g), ← d5, Finset.mul_sum, Matrix.trace_sum, ← Finset.sum_eq_multiset_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, d2, Matrix.trace_mul_cycle, d3, Matrix.one_mul, WeilDeligneTheory.trc]
  obtain ⟨ε, hε⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ex_equiv _ _ (WeilDeligneTheory.multiset_eq_of_sum_irreducible_eq (by simpa using fun j => ⟨_, _, c1 j, rfl⟩)
    (by simpa using fun j => ⟨_, _, d1 j, rfl⟩) (t.trans (e.trans tr'.symm)))
  have key : ∀ j, IsCrystallineKilledBy H i f E a _ (s' (ε j)) := fun j => by
    obtain ⟨A, B, x1, x2, x3⟩ := WeilDeligneTheory.bn' (d1 (ε j)) (c1 j) (hε j)
    refine isCrystallineKilledBy_sub h1 h2 hf (σ j) (s' (ε j)) A B (cC j) x1 fun g => ?_
    calc σ j g * B = B * A * σ j g * B := by rw [x2, Matrix.one_mul]
      _ = B * (A * σ j g) * B := by simp only [Matrix.mul_assoc]
      _ = B * (s' (ε j) g * A) * B := by rw [x3]
      _ = B * s' (ε j) g := by rw [Matrix.mul_assoc, Matrix.mul_assoc, x1, Matrix.mul_one]
  have hK : ∀ j, ScalarFrobeniusSumKills H (lift H i (s' j)) f E a := fun j => by
    have := (key (ε.symm j)).2
    rwa [Equiv.apply_symm_apply] at this
  have rc : ∀ j g, r' j * τ' g = s' j g * r' j := fun j g => by
    rw [← Matrix.mul_one (r' j * τ' g), ← d5, Matrix.mul_sum, Finset.sum_eq_single j]
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (r' j), d2, ← Matrix.mul_assoc, d3, Matrix.one_mul]
    · intro k _ hk
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (r' j), d2, ← Matrix.mul_assoc, d4 _ _ hk.symm]; simp
    · simp
  have hKt := EichlerShimuraIwahori.KilledSumMatrixVector.kilC_of_sum_decomposition s' τ' r' i' rc d5 hK
  have e2 : ∀ g ∈ H, (ρ' g).val = (lift H i τ' g).val := fun g hg => by
    rw [lift_val i τ' hg]
    exact congrArg Units.val (hρ ⟨g, hg⟩).2
  intro x hx
  refine hKt x ?_
  intro g hg
  have := hx g hg
  rw [e2 g hg] at this
  exact this

end EichlerShimuraIwahori.SemisimpleKilledReduction
end
end
section
namespace EichlerShimuraIwahori

theorem ssT (p : ℕ) [Fact p.Prime] (h1 : EichlerShimuraIwahori.SubQ p) (h2 : Laws p) : EichlerShimuraIwahori.SemisimplificationKilling p := EichlerShimuraIwahori.SemisimpleKilledReduction.semisimplificationKilling_of_subquotient h1 h2

theorem cpT (p : ℕ) [Fact p.Prime] : EichlerShimuraIwahori.CharpolyOfKillingProduct₂ p := EichlerShimuraIwahori.CharpolyOfKillingProduct.charpolyOfKillingProduct_holds

end EichlerShimuraIwahori

end
section
open CategoryTheory Ideal PadicHodge PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori.IdempotentPieceLift
variable {p : ℕ} [Fact p.Prime]

structure IsIdempotentPiece (c : PerfectTestObject p) (e : c.A) (d : PerfectTestObject p) (a : c ⟶ d) : Prop where
  one : a.g e = 1
  fac : ∀ (c' : PerfectTestObject p) (v : c ⟶ c'), v.g e = 1 → ∃ w, a ≫ w = v
  epi : ∀ (c' : PerfectTestObject p) (w w' : d ⟶ c'), a ≫ w = a ≫ w' → w = w'

theorem sh_zero' (c : PerfectTestObject p) : c.sh 0 = 0 := by simp [PerfectTestObject.sh]

theorem huniq (c : PerfectTestObject p) {x y : c.T} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) (h : c.sh x = c.sh y) :
    x = y := ((basic c).idem _ (hy.map c.sh)).unique ⟨hx, h⟩ ⟨hy, rfl⟩

theorem exists_idempotent_piece (c : PerfectTestObject p) (e : c.A) (he : IsIdempotentElem e) : ∃ (ε : c.T) (d : PerfectTestObject p) (a : c ⟶ d),
    IsIdempotentElem ε ∧ c.sh ε = e ∧ IsIdempotentPiece c e d a ∧ Function.Surjective a.f.f ∧
      RingHom.ker a.f.f = span {1 - ε} := by
  obtain ⟨ε, ⟨hε, hse⟩, -⟩ := (basic c).idem e he
  obtain ⟨d, a, hs, hk, -, hkg, hu⟩ := (piece (p := p)).ob c ε hε
  have hf1 : a.f.f ε = 1 := by
    have : 1 - ε ∈ RingHom.ker a.f.f := by rw [hk]; exact mem_span_singleton_self _
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this; exact this.symm
  have key : ∀ (c' : PerfectTestObject p) (v : c ⟶ c'), v.g e = 1 → v.f.f ε = 1 := fun c' v hv => by
    rw [← hse, (basic c).hom_sh c' v] at hv
    exact huniq c' (hε.map v.f.f) IsIdempotentElem.one (by rw [hv, map_one])
  refine ⟨ε, d, a, hε, hse, ⟨?_, fun c' v hv => ?_, fun c' w w' h => ?_⟩, hs, hk⟩
  · have : 1 - c.sh ε ∈ RingHom.ker a.g := by rw [hkg]; exact mem_span_singleton_self _
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero, hse] at this; exact this.symm
  · obtain ⟨w, hw, -⟩ := hu c' v (key c' v hv)
    exact ⟨w, hw⟩
  · have h1 : (a ≫ w).f.f ε = 1 := by
      change w.f.f (a.f.f ε) = 1; rw [hf1, map_one]
    exact (hu c' (a ≫ w) h1).unique rfl h.symm

theorem piece_iso_of_same_idempotent {c : PerfectTestObject p} {e : c.A} {d d' : PerfectTestObject p} {a : c ⟶ d} {a' : c ⟶ d'} (h : IsIdempotentPiece c e d a)
    (h' : IsIdempotentPiece c e d' a') : ∃ (w : d' ⟶ d) (w' : d ⟶ d'), a' ≫ w = a ∧ a ≫ w' = a' ∧ w' ≫ w = 𝟙 d := by
  obtain ⟨w, hw⟩ := h'.fac d a h.one
  obtain ⟨w', hw'⟩ := h.fac d' a' h'.one
  refine ⟨w, w', hw, hw', h.epi d _ _ ?_⟩
  rw [← Category.assoc, hw', hw, Category.comp_id]

theorem lift_part (c : PerfectTestObject p) {k : ℕ} (e : Fin k → c.A) (he : CompleteOrthogonalIdempotents e) (ε : Fin k → c.T)
    (hε : ∀ i, IsIdempotentElem (ε i) ∧ c.sh (ε i) = e i) : CompleteOrthogonalIdempotents ε := by
  have orth : OrthogonalIdempotents ε := ⟨fun i => (hε i).1, fun i j hij =>
    huniq c ((hε i).1.mul (hε j).1) IsIdempotentElem.zero (by
      rw [map_mul, (hε i).2, (hε j).2, sh_zero']; exact he.ortho hij)⟩
  refine ⟨orth, ?_⟩
  have hd : IsIdempotentElem (1 - ∑ i, ε i) := orth.isIdempotentElem_sum.one_sub
  have h0 : ∀ i, (1 - ∑ j, ε j) * ε i = 0 := fun i => by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => orth.ortho hj) (by simp),
      (hε i).1.eq, sub_self]
  have h1 : c.sh (1 - ∑ j, ε j) = 0 := by
    rw [← mul_one (c.sh _), ← he.complete, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← (hε i).2, ← map_mul, h0, sh_zero']
  have := huniq c hd IsIdempotentElem.zero (by rw [h1, sh_zero'])
  exact (sub_eq_zero.1 this).symm
end EichlerShimuraIwahori.IdempotentPieceLift
end
end
section
open CategoryTheory Ideal PadicHodge PerfectRingCohomology EichlerShimuraIwahori.AmaxIdempotentQuotient EichlerShimuraIwahori.IdempotentPieceLift
noncomputable section
namespace EichlerShimuraIwahori.SeparationGluingFunctor
variable {p : ℕ} [Fact p.Prime]

def Sep (G : Fab (PerfectTestObject p)) : Prop := ∀ (c : PerfectTestObject p) (x : G.obj c), HoldsOnIdempotentPieces c (fun c' v => G.map v x = 0) → x = 0
def GluesAlongPartitions (G : Fab (PerfectTestObject p)) : Prop := ∀ (c : PerfectTestObject p) (k : ℕ) (e : Fin k → c.A), CompleteOrthogonalIdempotents e →
  ∀ (d : Fin k → PerfectTestObject p) (a : ∀ i, c ⟶ d i), (∀ i, IsIdempotentPiece c (e i) (d i) (a i)) →
    ∀ y : ∀ i, G.obj (d i), ∃ x, ∀ i, G.map (a i) x = y i

abbrev AmaxQuotientFunctor (p : ℕ) [Fact p.Prime] (n : ℕ) : Fab (PerfectTestObject p) := (ab (AmaxRing p)).obj (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n)
def dn {n : ℕ} {c : PerfectTestObject p} (x : (AmaxQuotientFunctor p n).obj c) : c.toPf.AmaxModPow n := x.down
theorem dn_fm_map_eq_mqm (n : ℕ) {c c' : PerfectTestObject p} (v : c ⟶ c') (x : (AmaxQuotientFunctor p n).obj c) :
    dn ((AmaxQuotientFunctor p n).map v x) = Pf.Mqm v.f n (dn x) := rfl
theorem dn_inj {n : ℕ} {c : PerfectTestObject p} {x y : (AmaxQuotientFunctor p n).obj c} (h : dn x = dn y) : x = y := ULift.ext _ _ h

theorem mqm_ee_eq_ee_map {B C : Pf p} (f : B ⟶ C) (ε : B.T) (n : ℕ) : Pf.Mqm f n (TeichmullerImage B ε n) = TeichmullerImage C (f.f ε) n := by
  rw [TeichmullerImage, Pf.amaxQuotientMap_mk]
  change C.mq n (Pf.mM f.f f.tI _) = _
  rw [CrystallinePoincareLemma.mM_algebraMap_eq_algebraMap_map, WittVector.map_teichmuller]; rfl
theorem ee_one_eq_one (B : Pf p) (n : ℕ) : TeichmullerImage B 1 n = 1 := by simp [TeichmullerImage]
theorem idempotentLift_zero (B : Pf p) (n : ℕ) : TeichmullerImage B 0 n = 0 := by simp [TeichmullerImage, WittVector.teichmuller_zero]

section
variable {c : PerfectTestObject p} {k : ℕ} {ε : Fin k → c.T} (hε : CompleteOrthogonalIdempotents ε)
  {d : Fin k → PerfectTestObject p} {a : ∀ i, c ⟶ d i} (hk : ∀ i, RingHom.ker (a i).f.f = span {1 - ε i})
include hε hk
theorem a_eps (i j : Fin k) : (a j).f.f (ε i) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact f_eps _ (hk i)
  · rw [← RingHom.mem_ker, hk j, mem_span_singleton']
    exact ⟨ε i, by rw [mul_sub, mul_one, hε.ortho h, sub_zero]⟩
theorem sum_idempotentLift_eq_one (n : ℕ) : ∑ i, TeichmullerImage c.toPf (ε i) n = 1 := by
  have inj : ∀ t : c.T, (∀ j, (a j).f.f t = 0) → t = 0 := fun t ht => by
    have : ∀ j, ε j * t = 0 := fun j => by
      have := ht j
      rw [← RingHom.mem_ker, hk j, mem_span_singleton'] at this
      obtain ⟨u, hu⟩ := this
      rw [← hu, mul_comm u, ← mul_assoc, mul_sub, mul_one, (hε.idem j).eq, sub_self, zero_mul]
    rw [← one_mul t, ← hε.complete, Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ => this j
  have hw : ∑ i, WittVector.teichmuller p (ε i) = 1 := by
    refine sub_eq_zero.1 (WittVector.ext fun m => ?_)
    rw [WittVector.zero_coeff]
    refine inj _ fun j => ?_
    rw [← WittVector.map_coeff, map_sub, map_sum, map_one]
    simp only [WittVector.map_teichmuller, a_eps hε hk]
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [if_neg hij, WittVector.teichmuller_zero]) (by simp),
      if_pos rfl, map_one, sub_self, WittVector.zero_coeff]
  simp only [TeichmullerImage, ← map_sum, hw, map_one]
end

theorem amaxQuotientFunctor_separated (n : ℕ) : Sep (AmaxQuotientFunctor p n) := by
  rintro c x ⟨k, e, he, H⟩
  choose ε d a hε hse hpc hs hk using fun i => exists_idempotent_piece c (e i) (he.idem i)
  have hc := lift_part c e he ε fun i => ⟨hε i, hse i⟩
  have h0 : ∀ i, TeichmullerImage c.toPf (ε i) n * dn x = 0 := fun i =>
    teichmullerImage_mul_eq_zero_of_mem_ker (a i).f (hs i) (hk i) (hε i) n _ (congrArg dn (H i _ (a i) (hpc i).one))
  refine dn_inj ?_
  change dn x = 0
  rw [← one_mul (dn x), ← sum_idempotentLift_eq_one hc hk n, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ => h0 i

theorem amaxQuotientFunctor_gluesAlongPartitions (n : ℕ) : GluesAlongPartitions (AmaxQuotientFunctor p n) := by
  intro c k e he d a hpc y
  choose ε d' a' hε hse hpc' hs hk using fun i => exists_idempotent_piece c (e i) (he.idem i)
  have hc := lift_part c e he ε fun i => ⟨hε i, hse i⟩
  choose w w' h1 h2 h3 using fun i => piece_iso_of_same_idempotent (hpc i) (hpc' i)
  choose z hz using fun i => periodRingQuotientMap_surjective (a' i).f (hs i) (hk i) (hε i) n (Pf.Mqm (w' i).f n (dn (y i)))
  let X : (AmaxQuotientFunctor p n).obj c := ULift.up (∑ i, TeichmullerImage c.toPf (ε i) n * z i)
  refine ⟨X, fun j => ?_⟩
  have e1 : (AmaxQuotientFunctor p n).map (a' j) X = (AmaxQuotientFunctor p n).map (w' j) (y j) := by
    refine dn_inj ?_
    rw [dn_fm_map_eq_mqm, dn_fm_map_eq_mqm]
    change Pf.Mqm (a' j).f n (∑ i, TeichmullerImage c.toPf (ε i) n * z i) = _
    rw [map_sum]
    simp only [map_mul, mqm_ee_eq_ee_map, a_eps hc hk]
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [if_neg hij, idempotentLift_zero, zero_mul]) (by simp),
      if_pos rfl, ee_one_eq_one, one_mul, hz]
  rw [← h1 j, InjectiveEmbeddingOfFunctors.functor_map_comp_apply, e1, ← InjectiveEmbeddingOfFunctors.functor_map_comp_apply, h3, InjectiveEmbeddingOfFunctors.map1]
end EichlerShimuraIwahori.SeparationGluingFunctor
end
end
section
open CategoryTheory Ideal PadicHodge PerfectRingCohomology EichlerShimuraIwahori.InjectiveEmbeddingOfFunctors EichlerShimuraIwahori.SeparationGluingFunctor
noncomputable section
namespace EichlerShimuraIwahori.PiecewiseZeroHomVanishing
variable {p : ℕ} [Fact p.Prime]

theorem piecewise_mono₃ {c : PerfectTestObject p} {P Q : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (h : ∀ c' v, P c' v → Q c' v) (hP : HoldsOnIdempotentPieces c P) :
    HoldsOnIdempotentPieces c Q := by
  obtain ⟨k, e, he, H⟩ := hP
  exact ⟨k, e, he, fun i c' v hv => h c' v (H i c' v hv)⟩

theorem piecewise_of_forall₂ {c : PerfectTestObject p} {P : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (h : ∀ c' v, P c' v) : HoldsOnIdempotentPieces c P :=
  ⟨1, fun _ => 1, ⟨⟨fun _ => IsIdempotentElem.one, fun i j h => (h (Subsingleton.elim i j)).elim⟩, by simp⟩,
    fun _ c' v _ => h c' v⟩

theorem cut {R : Type} [CommRing R] {x y : R} (hx : IsIdempotentElem x) (h : x * y = 1) : x = 1 := by
  calc x = x * (x * y) := by rw [h, mul_one]
    _ = 1 := by rw [← mul_assoc, hx.eq, h]

theorem cop_prod {R : Type} [CommRing R] {k k' : ℕ} {e : Fin k → R} {e' : Fin k' → R}
    (he : CompleteOrthogonalIdempotents e) (he' : CompleteOrthogonalIdempotents e') :
    CompleteOrthogonalIdempotents (fun q : Fin k × Fin k' => e q.1 * e' q.2) := by
  refine ⟨⟨fun q => (he.idem q.1).mul (he'.idem q.2), fun q q' h => ?_⟩, ?_⟩
  · by_cases h1 : q.1 = q'.1
    · have h2 : q.2 ≠ q'.2 := fun h2 => h (Prod.ext h1 h2)
      change e q.1 * e' q.2 * (e q'.1 * e' q'.2) = 0
      rw [mul_mul_mul_comm, he'.ortho h2, mul_zero]
    · change e q.1 * e' q.2 * (e q'.1 * e' q'.2) = 0
      rw [mul_mul_mul_comm, he.ortho h1, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only
    rw [← Finset.sum_mul_sum, he.complete, he'.complete, one_mul]

theorem piecewise_and₂ {c : PerfectTestObject p} {P Q : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop} (hP : HoldsOnIdempotentPieces c P) (hQ : HoldsOnIdempotentPieces c Q) :
    HoldsOnIdempotentPieces c (fun c' v => P c' v ∧ Q c' v) := by
  obtain ⟨k, e, he, H⟩ := hP
  obtain ⟨k', e', he', H'⟩ := hQ
  let f : Fin k × Fin k' → c.A := fun q => e q.1 * e' q.2
  refine ⟨k * k', f ∘ finProdFinEquiv.symm,
    (CompleteOrthogonalIdempotents.equiv finProdFinEquiv.symm).2 (cop_prod he he'), fun i c' v hv => ?_⟩
  change v.g (e _ * e' _) = 1 at hv
  rw [map_mul] at hv
  exact ⟨H (finProdFinEquiv.symm i).1 c' v (cut ((he.idem _).map v.g) hv),
    H' (finProdFinEquiv.symm i).2 c' v (cut ((he'.idem _).map v.g) (by rw [mul_comm]; exact hv))⟩

theorem piecewise_map {c c' : PerfectTestObject p} (v : c ⟶ c') {P : ∀ c'' : PerfectTestObject p, (c ⟶ c'') → Prop} (hP : HoldsOnIdempotentPieces c P) :
    HoldsOnIdempotentPieces c' (fun c'' w => P c'' (v ≫ w)) := by
  obtain ⟨k, e, he, H⟩ := hP
  exact ⟨k, fun i => v.g (e i), he.map v.g, fun i c'' w hw => H i c'' (v ≫ w) hw⟩

def tors (E : Fab (PerfectTestObject p)) : Sub E :=
  ⟨fun c => { carrier := {x | HoldsOnIdempotentPieces c (fun c' v => E.map v x = 0)}
              add_mem' := fun ha hb => piecewise_mono₃ (fun c' v h => by
                change E.map v (_ + _) = 0; rw [map_add, h.1, h.2, add_zero]) (piecewise_and₂ ha hb)
              zero_mem' := piecewise_of_forall₂ fun c' v => map_zero _
              neg_mem' := fun ha => piecewise_mono₃ (fun c' v h => by
                change E.map v (-_) = 0; rw [map_neg, h, neg_zero]) ha },
   fun v x hx => piecewise_mono₃ (fun c'' w h => by
     change E.map w (E.map v x) = 0; rw [← functor_map_comp_apply]; exact h) (piecewise_map v hx)⟩

theorem sep_ess {F E : Fab (PerfectTestObject p)} (hF : Sep F) (i : F ⟶ E) (hi : ∀ c, Function.Injective (i.app c))
    (hess : ∀ K : Sub E, SubfunctorsDisjoint K (Sub.rng i) → ∀ c x, x ∈ K.car c → x = 0) : Sep E := by
  refine fun c x hx => hess (tors E) (fun c y hy hr => ?_) c x hx
  obtain ⟨f, rfl⟩ := Sub.mem_rng.1 hr
  have : f = 0 := hF c f (piecewise_mono₃ (fun c' v h => hi c' (by
    change i.app c' (F.map v f) = i.app c' 0; rw [InjectiveEmbeddingOfFunctors.nat, map_zero]; exact h)) hy)
  rw [this, map_zero]

theorem triv {E : Fab (PerfectTestObject p)} (hE : Sep E) {c : PerfectTestObject p} (h : (1 : c.A) = 0) (x : E.obj c) : x = 0 :=
  hE c x ⟨0, Fin.elim0, ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, by simp [h]⟩, fun i => i.elim0⟩

theorem hom_zero {N E : Fab (PerfectTestObject p)} (hN : IsPiecewiseZero N) (hE : Sep E) (φ : N ⟶ E) (c : PerfectTestObject p) (x : N.obj c) :
    φ.app c x = 0 :=
  hE c _ (piecewise_mono₃ (fun c' v h => by
    change E.map v (φ.app c x) = 0; rw [← InjectiveEmbeddingOfFunctors.nat]; change φ.app c' (N.map v x) = 0; rw [h, map_zero]) (hN c x))
end EichlerShimuraIwahori.PiecewiseZeroHomVanishing
end
end
section
open CategoryTheory Ideal PadicHodge PerfectRingCohomology EichlerShimuraIwahori.InjectiveEmbeddingOfFunctors EichlerShimuraIwahori.IdempotentPieceLift EichlerShimuraIwahori.SeparationGluingFunctor EichlerShimuraIwahori.PiecewiseZeroHomVanishing
noncomputable section
namespace EichlerShimuraIwahori.GluingInjectivity
variable {p : ℕ} [Fact p.Prime]

section
variable (c : PerfectTestObject p) {k : ℕ} (e : Fin k → c.A)
abbrev PartitionSieveMaps (c' : PerfectTestObject p) : Type := {v : c ⟶ c' // ∃ i, v.g (e i) = 1}
theorem comp_map_eq_one_of_map_eq_one {c' c'' : PerfectTestObject p} (v : c ⟶ c') (u : c' ⟶ c'') {i : Fin k} (h : v.g (e i) = 1) :
    (v ≫ u).g (e i) = 1 := by
  change u.g (v.g (e i)) = 1; rw [h, map_one]
def rvPostcomp {c' c'' : PerfectTestObject p} (u : c' ⟶ c'') (r : ULift.{1} (PartitionSieveMaps c e c')) : ULift.{1} (PartitionSieveMaps c e c'') :=
  ⟨⟨r.down.1 ≫ u, r.down.2.imp fun _ h => comp_map_eq_one_of_map_eq_one c e _ u h⟩⟩

def PP : Fab (PerfectTestObject p) where
  obj c' := AddCommGrpCat.of (ULift.{1} (c ⟶ c') →₀ ℤ)
  map u := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom fun r => ULift.up (r.down ≫ u))
  map_id c' := AddCommGrpCat.ext fun x => by
    change Finsupp.mapDomain _ x = x
    simp only [Category.comp_id]; exact Finsupp.mapDomain_id
  map_comp u u' := AddCommGrpCat.ext fun x => by
    change Finsupp.mapDomain _ x = Finsupp.mapDomain _ (Finsupp.mapDomain _ x)
    rw [← Finsupp.mapDomain_comp]; simp only [Function.comp_def, Category.assoc]

def FreeAbelianPartitionSieve : Fab (PerfectTestObject p) where
  obj c' := AddCommGrpCat.of (ULift.{1} (PartitionSieveMaps c e c') →₀ ℤ)
  map u := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom (rvPostcomp c e u))
  map_id c' := AddCommGrpCat.ext fun x => by
    change Finsupp.mapDomain _ x = x
    have : rvPostcomp c e (𝟙 c') = id := funext fun r => ULift.ext _ _ (Subtype.ext (Category.comp_id _))
    rw [this]; exact Finsupp.mapDomain_id
  map_comp u u' := AddCommGrpCat.ext fun x => by
    change Finsupp.mapDomain _ x = Finsupp.mapDomain _ (Finsupp.mapDomain _ x)
    rw [← Finsupp.mapDomain_comp]
    congr 1

def incl : FreeAbelianPartitionSieve c e ⟶ PP c where
  app c' := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom fun r => ULift.up r.down.1)
  naturality c' c'' u := AddCommGrpCat.ext fun x => by
    have h (x : ULift.{1} (PartitionSieveMaps c e c') →₀ ℤ) :
        Finsupp.mapDomain (fun r : ULift.{1} (PartitionSieveMaps c e c'') => ULift.up r.down.1) (Finsupp.mapDomain (rvPostcomp c e u) x) =
          Finsupp.mapDomain (fun r : ULift.{1} (c ⟶ c') => ULift.up (r.down ≫ u))
            (Finsupp.mapDomain (fun r : ULift.{1} (PartitionSieveMaps c e c') => ULift.up r.down.1) x) := by
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
    exact h x

theorem incl_mono : Mono (incl c e) := (NatTrans.mono_iff_mono_app _).2 fun c' =>
  (AddCommGrpCat.mono_iff_injective _).2 (Finsupp.mapDomain_injective fun r r' h =>
    ULift.ext _ _ (Subtype.ext (congrArg ULift.down h)))
end

theorem glues_of_injective_separated (E : Fab (PerfectTestObject p)) [Injective E] (hE : Sep E) : GluesAlongPartitions E := by
  intro c k e he d a hpc y
  have key : ∀ (i j : Fin k) {c' c'' : PerfectTestObject p} (v : c ⟶ c') (u : c' ⟶ c'') (w1 : d i ⟶ c') (w2 : d j ⟶ c''),
      a i ≫ w1 = v → a j ≫ w2 = v ≫ u → E.map u (E.map w1 (y i)) = E.map w2 (y j) := by
    intro i j c' c'' v u w1 w2 h1 h2
    by_cases hij : i = j
    · subst hij
      have hw : w1 ≫ u = w2 := (hpc i).epi _ _ _ (by rw [← Category.assoc, h1, h2])
      rw [← functor_map_comp_apply, hw]
    · have hi : (v ≫ u).g (e i) = 1 := by
        rw [← h1, Category.assoc]; change (w1 ≫ u).g ((a i).g (e i)) = 1; rw [(hpc i).one, map_one]
      have hj : (v ≫ u).g (e j) = 1 := by
        rw [← h2]; change w2.g ((a j).g (e j)) = 1; rw [(hpc j).one, map_one]
      have h0 : (1 : c''.A) = 0 := by
        rw [← mul_one (1 : c''.A)]; nth_rewrite 1 [← hi]; rw [← hj, ← map_mul, he.ortho hij, map_zero]
      rw [triv hE h0 (E.map u _), triv hE h0 (E.map w2 _)]
  let ir : ∀ {c'}, PartitionSieveMaps c e c' → Fin k := fun r => Classical.choose r.2
  let wr : ∀ {c'} (r : PartitionSieveMaps c e c'), d (ir r) ⟶ c' := fun {c'} r =>
    Classical.choose ((hpc (ir r)).fac c' r.1 (Classical.choose_spec r.2))
  have hwr : ∀ {c'} (r : PartitionSieveMaps c e c'), a (ir r) ≫ wr r = r.1 := fun {c'} r =>
    Classical.choose_spec ((hpc (ir r)).fac c' r.1 (Classical.choose_spec r.2))
  let t : ∀ c', PartitionSieveMaps c e c' → E.obj c' := fun c' r => E.map (wr r) (y (ir r))
  have tnat : ∀ {c' c''} (u : c' ⟶ c'') (r : ULift.{1} (PartitionSieveMaps c e c')),
      t c'' (rvPostcomp c e u r).down = E.map u (t c' r.down) := fun u r =>
    (key _ _ r.down.1 u _ _ (hwr r.down) (hwr (rvPostcomp c e u r).down)).symm
  let φ : FreeAbelianPartitionSieve c e ⟶ E :=
    { app := fun c' => AddCommGrpCat.ofHom (Finsupp.liftAddHom fun r => zmultiplesHom (E.obj c') (t c' r.down))
      naturality := fun c' c'' u => by
        apply AddCommGrpCat.hom_ext
        apply Finsupp.addHom_ext
        intro r n
        change Finsupp.liftAddHom _ (Finsupp.mapDomain _ (Finsupp.single r n)) =
          E.map u (Finsupp.liftAddHom _ (Finsupp.single r n))
        rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single,
          zmultiplesHom_apply, zmultiplesHom_apply, map_zsmul, tnat] }
  have := incl_mono c e
  let g := Injective.factorThru φ (incl c e)
  have hg : incl c e ≫ g = φ := Injective.comp_factorThru _ _
  let s0 : (PP c).obj c := Finsupp.single (ULift.up (𝟙 c)) 1
  refine ⟨g.app c s0, fun i => ?_⟩
  let r : PartitionSieveMaps c e (d i) := ⟨a i, i, (hpc i).one⟩
  let s1 : (FreeAbelianPartitionSieve c e).obj (d i) := Finsupp.single (ULift.up r) 1
  have e1 : (PP c).map (a i) s0 = (incl c e).app (d i) s1 := by
    change Finsupp.mapDomain _ (Finsupp.single _ 1) = Finsupp.mapDomain _ (Finsupp.single _ 1)
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Category.id_comp]
  rw [← InjectiveEmbeddingOfFunctors.nat, e1, ← InjectiveHullComposition.abFunctor_comp_app_apply, hg]
  change Finsupp.liftAddHom _ (Finsupp.single _ 1) = _
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  have := key (ir r) i r.1 (𝟙 _) (wr r) (𝟙 _) (hwr r) (by rw [Category.comp_id])
  rw [map1, map1] at this
  exact this
end EichlerShimuraIwahori.GluingInjectivity
end
end
section
open CategoryTheory CategoryTheory.Abelian Ideal PadicHodge PerfectRingCohomology EichlerShimuraIwahori.InjectiveEmbeddingOfFunctors EichlerShimuraIwahori.IdempotentPieceLift EichlerShimuraIwahori.SeparationGluingFunctor EichlerShimuraIwahori.PiecewiseZeroHomVanishing EichlerShimuraIwahori.GluingInjectivity
noncomputable section
namespace EichlerShimuraIwahori.GluingSeparationQuotient
variable {p : ℕ} [Fact p.Prime]

theorem glues_quotient_by_range {G E : Fab (PerfectTestObject p)} (i : G ⟶ E) (hE : GluesAlongPartitions E) : GluesAlongPartitions (Sub.rng i).qt := by
  intro c k e he d a hpc y
  choose z hz using fun j => (Sub.rng i).pi_surj (d j) (y j)
  obtain ⟨x, hx⟩ := hE c k e he d a hpc z
  exact ⟨(Sub.rng i).pi.app c x, fun j => by rw [← InjectiveEmbeddingOfFunctors.nat, hx, hz]⟩

theorem sep_q {G E : Fab (PerfectTestObject p)} (i : G ⟶ E) (hG : GluesAlongPartitions G) (hE : Sep E) : Sep (Sub.rng i).qt := by
  rintro c x ⟨k, e, he, H⟩
  obtain ⟨z, rfl⟩ := (Sub.rng i).pi_surj c x
  choose ε d a hε hse hpc hs hk using fun j => exists_idempotent_piece c (e j) (he.idem j)
  have h1 : ∀ j, ∃ g, i.app (d j) g = E.map (a j) z := fun j => by
    have : (Sub.rng i).qt.map (a j) ((Sub.rng i).pi.app c z) = 0 := H j _ (a j) (hpc j).one
    rw [← InjectiveEmbeddingOfFunctors.nat] at this
    exact Sub.mem_rng.1 (Sub.pi_eq.1 this)
  choose g hg using h1
  obtain ⟨g0, hg0⟩ := hG c k e he d a hpc g
  have h2 : z - i.app c g0 = 0 := hE c _ ⟨k, e, he, fun j c' v hv => by
    obtain ⟨w, rfl⟩ := (hpc j).fac c' v hv
    rw [functor_map_comp_apply, map_sub, ← InjectiveEmbeddingOfFunctors.nat, hg0, hg, sub_self, map_zero]⟩
  rw [sub_eq_zero] at h2
  rw [h2]
  exact Sub.pi_eq.2 (Sub.mem_rng.2 ⟨g0, rfl⟩)

theorem main : ∀ (q : ℕ) (G : Fab (PerfectTestObject p)), Sep G → GluesAlongPartitions G → ∀ N : Fab (PerfectTestObject p), IsPiecewiseZero N →
    ∀ x : Ext.{2} N G q, x = 0
  | 0, G, hs, _, N, hN, x => by
    have h : Ext.homEquiv₀ x = 0 := by
      ext c y
      rw [hom_zero hN hs _ c y]; rfl
    rw [← Ext.mk₀_homEquiv₀_apply x, h, Ext.mk₀_zero]
  | q + 1, G, hs, hg, N, hN, x => by
    obtain ⟨E, hEi, i, hi, hess⟩ := InjectiveHullComposition.hull G
    have hEs := sep_ess hs i hi hess
    have hEg := glues_of_injective_separated E hEs
    have w : i ≫ (Sub.rng i).pi = 0 := by
      ext c y
      rw [InjectiveHullComposition.abFunctor_comp_app_apply]
      exact Sub.pi_eq.2 (Sub.mem_rng.2 ⟨y, rfl⟩)
    have hS := PerfectRingCohomology.shortExact_of i (Sub.rng i).pi w hi (Sub.rng i).pi_surj
      (fun c y hy => Sub.mem_rng.1 (Sub.pi_eq.1 hy))
    obtain ⟨x3, hx3⟩ := Ext.covariant_sequence_exact₁ (X := N) (hS := hS) x (Ext.eq_zero_of_injective _)
      (n₀ := q) rfl
    rw [← hx3, main q (Sub.rng i).qt (sep_q i hg hEs) (glues_quotient_by_range i hEg) N hN x3, Ext.zero_comp]
end EichlerShimuraIwahori.GluingSeparationQuotient
end
end
section
open CategoryTheory PerfectRingCohomology
noncomputable section
namespace EichlerShimuraIwahori

theorem locallyZeroVanishing_holds (p : ℕ) [Fact p.Prime] : EichlerShimuraIwahori.LocallyZeroVanishing p := fun N n q hN x =>
  GluingSeparationQuotient.main q (SeparationGluingFunctor.AmaxQuotientFunctor p n) (SeparationGluingFunctor.amaxQuotientFunctor_separated n) (SeparationGluingFunctor.amaxQuotientFunctor_gluesAlongPartitions n) N hN x

end EichlerShimuraIwahori
end
end
