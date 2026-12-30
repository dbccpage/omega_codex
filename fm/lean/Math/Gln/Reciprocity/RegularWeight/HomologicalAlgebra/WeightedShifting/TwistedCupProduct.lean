import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.ProductCochains
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CoboundaryAntisymmetrisation
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultilinearCocycle
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open ArithmeticGroupCohomology.LerayHirschCup (dG cupHomCochain)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LeftCupProduct

theorem hp_split {G : Type} [Group G] {m n : ℕ} (γ : Fin m → G) (r : ℕ) (δ : Fin n → G)
    (hδ : ∀ (i : ℕ) (h1 : i < n) (h2 : r + i < m), δ ⟨i, h1⟩ = γ ⟨r + i, h2⟩) :
    ∀ k, k ≤ n → r + k ≤ m → headProd γ (r + k) = headProd γ r * headProd δ k := by
  intro k
  induction k with
  | zero => intro _ _; simp [ArithmeticGroupCohomology.LerayHirschCup.hp_zero]
  | succ k ih =>
    intro h1 h2
    rw [← add_assoc, ArithmeticGroupCohomology.LerayHirschCup.hp_succ γ (r + k) (by omega), ih (by omega) (by omega),
      ArithmeticGroupCohomology.LerayHirschCup.hp_succ δ k (by omega), hδ k (by omega) (by omega), mul_assoc]

theorem cob_cast {T G : Type} [CommRing T] [Group G] (M : Rep.{0} T G) {n m : ℕ} (h : n = m)
    (f : (Fin n → G) → M.V) (hf : IsCob M n f) : IsCob M m (fun γ => f fun i => γ (Fin.cast h i)) := by
  subst h
  simpa using hf

theorem isCoc_cast {T G : Type} [CommRing T] [Group G] (M : Rep.{0} T G) {n m : ℕ} (h : n = m)
    (f : (Fin n → G) → M.V) (hf : IsCoc M n f) : IsCoc M m (fun γ => f fun i => γ (Fin.cast h i)) := by
  subst h
  simpa using hf

section cup
variable {T Λ G : Type} [CommRing T] [CommRing Λ] [Group G] (χ : G →* Λ) (φ : Λ → T) (M N : Rep.{0} T G)
  (j : M.V →ₗ[T] N.V)

def twistedCup {r n : ℕ} (a : (Fin r → G) → Λ) (B : (Fin n → G) → M.V) (γ : Fin (r + n) → G) : N.V :=
  φ (a fun i => γ (Fin.castAdd n i)) • j (M.ρ (headProd γ r) (B fun i => γ (Fin.natAdd r i)))

variable [Module Λ M.V] [Module Λ N.V] (hsM : ∀ (c : Λ) (x : M.V), c • x = φ c • x)
  (hsN : ∀ (c : Λ) (x : N.V), c • x = φ c • x)

def psiL : M.V →ₗ[Λ] (Λ →ₗ[Λ] N.V) where
  toFun v := LinearMap.toSpanSingleton Λ N.V (j v)
  map_add' v w := by
    refine LinearMap.ext fun c => ?_
    simp
  map_smul' c v := by
    refine LinearMap.ext fun w => ?_
    show w • j (c • v) = c • (w • j v)
    rw [hsM, map_smul, hsN w, hsN c, hsN w, smul_comm]

theorem psi_int (hN : Via φ N.V) (htw : ∀ x v, N.ρ x (j v) = φ (χ x) • j (M.ρ x v)) (g : G) (v : M.V) :
    psiL φ M N j hsM hsN (CoboundaryRestriction.changeScalarsRep φ M hsM g v) =
      Representation.linHom (chRep χ) (CoboundaryRestriction.changeScalarsRep φ N hsN) g (psiL φ M N j hsM hsN v) := by
  refine LinearMap.ext fun w => ?_
  show w • j (M.ρ g v) = N.ρ g ((χ g⁻¹ • w) • j v)
  rw [hsN, hsN, map_smul, htw, ← (hN.2 _ _ _).2]
  congr 2
  rw [smul_eq_mul, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem cupF_eq_twistedCup (hN : Via φ N.V) (htw : ∀ x v, N.ρ x (j v) = φ (χ x) • j (M.ρ x v)) {r n : ℕ}
    (a : (Fin r → G) → Λ) (B : (Fin n → G) → M.V) (γ : Fin (r + n) → G) :
    cupHomCochain (MonoidHom.id G) (chRep χ) (CoboundaryRestriction.changeScalarsRep φ N hsN) a (fun δ => psiL φ M N j hsM hsN (B δ)) γ =
      twistedCup φ M N j a B γ := by
  have e := congrArg (fun F : Λ →ₗ[Λ] N.V => F (a fun i => γ (Fin.castAdd n i)))
    (psi_int χ φ M N j hsM hsN hN htw (headProd γ r) (B fun i => γ (Fin.natAdd r i)))
  rw [twistedCup, ← hsN]
  exact e.symm

end cup

section cup2
variable {T Λ G : Type} [CommRing T] [CommRing Λ] [Group G] (χ : G →* Λ) (φ : Λ → T) (M N : Rep.{0} T G)
  (j : M.V →ₗ[T] N.V) [Module Λ M.V] [Module Λ N.V] (hsM : ∀ (c : Λ) (x : M.V), c • x = φ c • x)
  (hsN : ∀ (c : Λ) (x : N.V), c • x = φ c • x) (hN : Via φ N.V)
  (htw : ∀ x v, N.ρ x (j v) = φ (χ x) • j (M.ρ x v))

include hsM hsN hN htw in
theorem dG_twistedCup {r n : ℕ} (a : (Fin r → G) → Λ) (ha : IsCoc (Rep.of (chRep χ)) r a) (B : (Fin n → G) → M.V)
    (γ : Fin (r + n + 1) → G) :
    dG N.ρ (r + n) (twistedCup φ M N j a B) γ = (-1 : Λ) ^ r • twistedCup (n := n + 1) φ M N j a (dG M.ρ n B) γ := by
  have hc : twistedCup φ M N j a B = cupHomCochain (MonoidHom.id G) (chRep χ) (CoboundaryRestriction.changeScalarsRep φ N hsN) a
      (fun δ => psiL φ M N j hsM hsN (B δ)) := funext fun γ => (cupF_eq_twistedCup χ φ M N j hsM hsN hN htw a B γ).symm
  have ha' : ∀ g, dG ((chRep χ).comp (MonoidHom.id G)) r a g = 0 := fun g => congrFun ha g
  rw [← CoboundaryRestriction.dG_congr₂ (CoboundaryRestriction.changeScalarsRep φ N hsN) N.ρ (fun _ _ => rfl), hc]
  have e1 := ArithmeticGroupCohomology.LerayHirschCup.cup_d (MonoidHom.id G) (chRep χ) (CoboundaryRestriction.changeScalarsRep φ N hsN) a ha'
    (fun δ => psiL φ M N j hsM hsN (B δ)) γ
  refine e1.trans ?_
  rw [ArithmeticGroupCohomology.LerayHirschCup.dG_postcomp_equivariant (CoboundaryRestriction.changeScalarsRep φ M hsM) _ (psiL φ M N j hsM hsN) (psi_int χ φ M N j hsM hsN hN htw),
    cupF_eq_twistedCup χ φ M N j hsM hsN hN htw, CoboundaryRestriction.dG_congr₂ (CoboundaryRestriction.changeScalarsRep φ M hsM) M.ρ (fun _ _ => rfl)]

include hsM hsN hN htw in
theorem isCoc_cupT {r n : ℕ} (a : (Fin r → G) → Λ) (ha : IsCoc (Rep.of (chRep χ)) r a) (B : (Fin n → G) → M.V)
    (hB : IsCoc M n B) : IsCoc N (r + n) (twistedCup φ M N j a B) := by
  unfold IsCoc
  funext γ
  show dG N.ρ (r + n) (twistedCup φ M N j a B) γ = 0
  have hB' : dG M.ρ n B = 0 := hB
  rw [dG_twistedCup χ φ M N j hsM hsN hN htw a ha B γ, hB']
  simp [twistedCup]

include hsM hsN hN htw in
theorem isCob_twistedCup {r n : ℕ} (a : (Fin r → G) → Λ) (ha : IsCoc (Rep.of (chRep χ)) r a) (B : (Fin n → G) → M.V)
    (hB : IsCob M n B) : IsCob N (r + n) (twistedCup φ M N j a B) := by
  cases n with
  | zero =>
    have e : B = 0 := hB
    subst e
    have e2 : twistedCup φ M N j a (0 : (Fin 0 → G) → M.V) = 0 := by funext γ; simp [twistedCup]
    rw [e2]
    exact CupInjectivity.cob_zero _ _
  | succ n =>
    obtain ⟨v, hv⟩ := hB
    have hv' : dG M.ρ n v = B := hv
    show ∃ g, (inhomogeneousCochains.d N (r + n)).hom g = _
    refine ⟨((-1 : Λ) ^ r) • twistedCup φ M N j a v, ?_⟩
    funext γ
    show dG N.ρ (r + n) (((-1 : Λ) ^ r) • twistedCup φ M N j a v) γ = _
    rw [← CoboundaryRestriction.dG_congr₂ (CoboundaryRestriction.changeScalarsRep φ N hsN) N.ρ (fun _ _ => rfl), ArithmeticGroupCohomology.LerayHirschCup.cochain_differential_smul,
      CoboundaryRestriction.dG_congr₂ (CoboundaryRestriction.changeScalarsRep φ N hsN) N.ρ (fun _ _ => rfl)]
    show ((-1 : Λ) ^ r) • dG N.ρ (r + n) (twistedCup φ M N j a v) γ = _
    rw [dG_twistedCup χ φ M N j hsM hsN hN htw a ha v γ, hv', smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end cup2

section cup3
variable {T Λ G : Type} [CommRing T] [CommRing Λ] [Group G] (χ : G →* Λ) (φ : Λ → T) (M N : Rep.{0} T G)
  (j : M.V →ₗ[T] N.V) (hM : Via φ M.V) (hN : Via φ N.V) (htw : ∀ x v, N.ρ x (j v) = φ (χ x) • j (M.ρ x v))

include hM hN htw in
theorem isCoc_cupT_of_isCoc {r n : ℕ} (a : (Fin r → G) → Λ) (ha : IsCoc (Rep.of (chRep χ)) r a) (B : (Fin n → G) → M.V)
    (hB : IsCoc M n B) : IsCoc N (r + n) (twistedCup φ M N j a B) := by
  let _ : Module Λ M.V := CoboundaryRestriction.scalarModuleVia φ hM
  let _ : Module Λ N.V := CoboundaryRestriction.scalarModuleVia φ hN
  exact isCoc_cupT χ φ M N j (fun _ _ => rfl) (fun _ _ => rfl) hN htw a ha B hB

include hM hN htw in
theorem isCob_twistedCup_of_isCob {r n : ℕ} (a : (Fin r → G) → Λ) (ha : IsCoc (Rep.of (chRep χ)) r a) (B : (Fin n → G) → M.V)
    (hB : IsCob M n B) : IsCob N (r + n) (twistedCup φ M N j a B) := by
  let _ : Module Λ M.V := CoboundaryRestriction.scalarModuleVia φ hM
  let _ : Module Λ N.V := CoboundaryRestriction.scalarModuleVia φ hN
  exact isCob_twistedCup χ φ M N j (fun _ _ => rfl) (fun _ _ => rfl) hN htw a ha B hB

end cup3
end LeftCupProduct
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CupProductEvaluation
open LeftCupProduct

variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (φ : Λ → T)
  (M M' : Rep.{0} T Q) (j : M.V →ₗ[T] M'.V) (hv : Via φ M.V) (hv' : Via φ M'.V) (χ : Q →* Λ)

theorem hp_cast {r m : ℕ} (γ : Fin m → Γ) (n : ℕ) (h : n = m) (hr : r ≤ n) :
    headProd (fun i : Fin n => γ (Fin.cast h i)) r = headProd γ r :=
  ArithmeticGroupCohomology.LerayHirschCup.hp_congr _ _ r hr (by omega) fun _ _ _ _ => rfl

theorem hp_castAdd {r m : ℕ} (q : ℕ) (γ : Fin (m + q) → Γ) (hr : r ≤ m) :
    headProd (fun i : Fin m => γ (Fin.castAdd q i)) r = headProd γ r :=
  ArithmeticGroupCohomology.LerayHirschCup.hp_congr _ _ r hr (by omega) fun _ _ _ _ => rfl

include hv hv' in
theorem evalT (htw : ∀ x v, M'.ρ x (j v) = φ (χ x) • j (M.ρ x v)) {r s q : ℕ} (h : r + (s + q) = r + s + q)
    (a : (Fin r → Γ) → Λ) (g : (Fin s → Γ) → Λ) (z : (Fin q → Q) → M.V) (γ : Fin (r + s + q) → Γ) :
    twistedCup φ (Rep.res π M') (Rep.res π M') LinearMap.id a
      (fun δ : Fin (s + q) → Γ => φ (g fun i => δ (Fin.castAdd q i)) •
        j (M.ρ (π (headProd δ s)) (z fun i => π (δ (Fin.natAdd s i))))) (fun i => γ (Fin.cast h i)) =
      φ (a (fun i => γ (Fin.castAdd q (Fin.castAdd s i))) * (χ (π (headProd (fun i => γ (Fin.castAdd q i)) r)) *
        g (fun i => γ (Fin.castAdd q (Fin.natAdd r i))))) •
        j (M.ρ (π (headProd γ (r + s))) (z fun i => π (γ (Fin.natAdd (r + s) i)))) := by
  have e3 : headProd γ (r + s) = headProd γ r * headProd (fun i : Fin (s + q) => γ (Fin.cast h (Fin.natAdd r i))) s :=
    hp_split γ r _ (fun i h1 h2 => rfl) s (by omega) (by omega)
  have e4 : (fun i : Fin q => π (γ (Fin.cast h (Fin.natAdd r (Fin.natAdd s i))))) =
      fun i => π (γ (Fin.natAdd (r + s) i)) := funext fun i => by
    congr 2
    ext
    simp only [Fin.val_cast, Fin.val_natAdd]
    omega
  rw [hp_castAdd q γ (by omega), e3, map_mul, map_mul, Module.End.mul_apply, ← e4, (hv'.2 _ _ _).2, (hv'.2 _ _ _).2]
  show φ _ • M'.ρ (π (headProd (fun i => γ (Fin.cast h i)) r)) (φ _ • j _) = _
  rw [hp_cast γ _ h (by omega), map_smul, htw, smul_comm (φ (g _)) (φ (χ _))]
  rfl

include hv hv' in
theorem evalL {r s q : ℕ} (h : r + (s + q) = r + s + q)
    (a : (Fin r → Γ) → Λ) (g : (Fin s → Γ) → Λ) (z : (Fin q → Q) → M.V) (γ : Fin (r + s + q) → Γ) :
    twistedCup φ (Rep.res π M) (Rep.res π M') j a
      (fun δ : Fin (s + q) → Γ => φ (g fun i => δ (Fin.castAdd q i)) •
        M.ρ (π (headProd δ s)) (z fun i => π (δ (Fin.natAdd s i)))) (fun i => γ (Fin.cast h i)) =
      φ (a (fun i => γ (Fin.castAdd q (Fin.castAdd s i))) * g (fun i => γ (Fin.castAdd q (Fin.natAdd r i)))) •
        j (M.ρ (π (headProd γ (r + s))) (z fun i => π (γ (Fin.natAdd (r + s) i)))) := by
  have e3 : headProd γ (r + s) = headProd γ r * headProd (fun i : Fin (s + q) => γ (Fin.cast h (Fin.natAdd r i))) s :=
    hp_split γ r _ (fun i h1 h2 => rfl) s (by omega) (by omega)
  have e4 : (fun i : Fin q => π (γ (Fin.cast h (Fin.natAdd r (Fin.natAdd s i))))) =
      fun i => π (γ (Fin.natAdd (r + s) i)) := funext fun i => by
    congr 2
    ext
    simp only [Fin.val_cast, Fin.val_natAdd]
    omega
  rw [e3, map_mul, map_mul, Module.End.mul_apply, ← e4]
  show φ _ • j (M.ρ (π (headProd (fun i => γ (Fin.cast h i)) r)) (φ _ • _)) = _
  rw [hp_cast γ _ h (by omega), map_smul, map_smul, (hv'.2 _ _ _).2]
  rfl

end CupProductEvaluation
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace DeterminantCocycleKernel
variable {Γ Q Λ : Type} [Group Γ] [Group Q] [CommRing Λ] {R : ℕ}

def matrixCompRep (π : Γ →* Q) (A : Q →* Matrix (Fin R) (Fin R) Λ) : Representation Λ Γ (Fin R → Λ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin R) (Fin R) Λ ≃ₐ[Λ] Module.End Λ (Fin R → Λ)).toRingEquiv.toMonoidHom.comp
    (A.comp π)

theorem matrixCompRep_apply (π : Γ →* Q) (A : Q →* Matrix (Fin R) (Fin R) Λ) (g : Γ) (v : Fin R → Λ) :
    matrixCompRep π A g v = (A (π g)).mulVec v := by
  simp [matrixCompRep, Matrix.toLinAlgEquiv'_apply]

theorem row_id (X : Matrix (Fin R) (Fin R) Λ) (i : Fin R) (hX : ∀ i', X i i' = if i = i' then 1 else 0)
    (v : Fin R → Λ) : X.mulVec v i = v i := by
  simp [Matrix.mulVec, dotProduct, hX]

theorem isCoc_chRep_one_mono (π : Γ →* Q) (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ)
    (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) {b : ℕ} (e : Fin b → Fin R)
    (he : ∀ x k i', A x (e k) i' = if e k = i' then 1 else 0) :
    IsCoc (Rep.of (chRep (1 : Γ →* Λ))) b (mono y e) := by
  let μ : MultilinearMap Λ (fun _ : Fin b => Fin R → Λ) Λ :=
    (MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun k => LinearMap.proj (e k)
  have hμ : ∀ v, μ v = ∏ k, v k (e k) := fun v => by simp [μ]
  have h := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.of (chRep (1 : Γ →* Λ))) (matrixCompRep π A) y
    (fun g h => by rw [hy, matrixCompRep_apply]) μ (fun g v => by
      rw [hμ, hμ]
      show _ = (1 : Γ →* Λ) g • (∏ k, v k (e k) : Λ)
      simp only [MonoidHom.one_apply, one_smul]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [matrixCompRep_apply, row_id _ _ (he _ k)])
  have e2 : (fun γ : Fin b → Γ => μ fun k => matrixCompRep π A (headProd γ k) (y (γ k))) = mono y e := by
    funext γ
    rw [hμ]
    unfold mono
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [matrixCompRep_apply, row_id _ _ (he _ k)]
  rwa [e2] at h

theorem hp_ker (π : Γ →* Q) {c : ℕ} (γ : Fin c → Γ) (hγ : ∀ i, π (γ i) = 1) (k : ℕ) : π (headProd γ k) = 1 := by
  rw [ArithmeticGroupCohomology.LerayHirschCup.hp_map π γ k]
  simp [headProd, hγ]

theorem determinantCochain_of_mem_ker (π : Γ →* Q) (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) {c : ℕ} (f : Fin c → Fin R)
    (γ : Fin c → Γ) (hγ : ∀ i, π (γ i) = 1) :
    determinantCochain π y A f γ = ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : Λ) * mono y (f ∘ σ) γ := by
  unfold determinantCochain
  simp only [hp_ker π γ hγ, map_one, Matrix.one_mulVec]
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

theorem mono_append (y : Γ → Fin R → Λ) {m n : ℕ} (u : Fin m → Fin R) (v : Fin n → Fin R) (γ : Fin (m + n) → Γ) :
    mono y (Fin.append u v) γ = mono y u (fun i => γ (Fin.castAdd n i)) * mono y v (fun i => γ (Fin.natAdd m i)) := by
  unfold mono
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

end DeterminantCocycleKernel
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace OmegaCocycleTransport
open LeftCupProduct DeterminantCocycleKernel

theorem via_id {Γ Λ : Type} [Group Γ] [CommRing Λ] (χ : Γ →* Λ) : Via (id : Λ → Λ) (Rep.of (chRep χ)).V :=
  ⟨fun x => one_smul Λ x, fun a b x => ⟨add_smul a b x, mul_smul a b x⟩⟩

theorem via_equiv {T Λ V W : Type} [CommRing T] [CommRing Λ] [AddCommGroup V] [Module T V] [AddCommGroup W]
    [Module T W] (φ : Λ → T) (j : V ≃ₗ[T] W) (hv : Via φ V) : Via φ W := by
  refine ⟨fun x => ?_, fun a b x => ⟨?_, ?_⟩⟩ <;> obtain ⟨v, rfl⟩ := j.surjective x
  · rw [← map_smul, hv.1]
  · rw [← map_smul, ← map_smul, ← map_smul, ← map_add, (hv.2 a b v).1]
  · rw [← map_smul, ← map_smul, ← map_smul, (hv.2 a b v).2]

theorem hp_one {G : Type} [Group G] {n : ℕ} (δ : Fin n → G) (h : 0 < n) : headProd δ 1 = δ ⟨0, h⟩ := by
  rw [ArithmeticGroupCohomology.LerayHirschCup.hp_succ δ 0 h, ArithmeticGroupCohomology.LerayHirschCup.hp_zero, one_mul]

variable {Γ Q Λ : Type} [Group Γ] [Group Q] [CommRing Λ] {R c b : ℕ} (π : Γ →* Q) (y : Γ → Fin R → Λ)
  (A : Q →* Matrix (Fin R) (Fin R) Λ) (i₀ : Fin R) (f : Fin c → Fin R) (e : Fin b → Fin R)

def gS (δ : Fin (1 + c + b) → Γ) : Λ := y (δ ⟨0, by omega⟩) i₀ * (A (π (δ ⟨0, by omega⟩))).det *
  determinantCochain π y A f (fun i => δ ⟨1 + i.val, by omega⟩) * mono y e (fun i => δ ⟨1 + c + i.val, by omega⟩)

theorem cupProduct_determinantCochain_eq : gS π y A i₀ f e = twistedCup id (Rep.of (chRep (1 : Γ →* Λ))) (Rep.of (chRep ((Matrix.detMonoidHom.comp A).comp π)))
    LinearMap.id (twistedCup id (Rep.of (chRep ((Matrix.detMonoidHom.comp A).comp π)))
      (Rep.of (chRep ((Matrix.detMonoidHom.comp A).comp π))) LinearMap.id (mono y (fun _ : Fin 1 => i₀))
      (determinantCochain π y A f)) (mono y e) := by
  funext δ
  unfold twistedCup
  rw [hp_one _ (by omega)]
  have hm1 : ∀ ε : Fin 1 → Γ, mono y (fun _ : Fin 1 => i₀) ε = y (ε ⟨0, by omega⟩) i₀ := fun ε => by
    simp [mono]
  rw [hm1]
  show y (δ ⟨0, by omega⟩) i₀ * (A (π (δ ⟨0, by omega⟩))).det * determinantCochain π y A f (fun i => δ ⟨1 + i.val, by omega⟩) *
      mono y e (fun i => δ ⟨1 + c + i.val, by omega⟩) = y (δ ⟨0, by omega⟩) i₀ * ((A (π (δ ⟨0, by omega⟩))).det *
      determinantCochain π y A f (fun i => δ ⟨1 + i.val, by omega⟩)) * ((1 : Γ →* Λ) (headProd δ (1 + c)) *
      mono y e (fun i => δ ⟨1 + c + i.val, by omega⟩))
  rw [MonoidHom.one_apply, one_mul]
  ring


theorem mono_one (ε : Fin 1 → Γ) : mono y (fun _ : Fin 1 => i₀) ε = y (ε ⟨0, by omega⟩) i₀ := by
  simp [mono]

theorem castAdd_eq {m : ℕ} (n : ℕ) (i : Fin m) : Fin.castAdd n i = ⟨i.val, by omega⟩ := rfl

theorem natAdd_eq {m : ℕ} (n : ℕ) (i : Fin m) : Fin.natAdd n i = ⟨n + i.val, by omega⟩ := rfl

theorem isCoc_gS (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) (hf : Function.Injective f)
    (hA : ∀ x i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A x i i' = if i = i' then 1 else 0)
    (hi0f : i₀ ∉ Set.range f) (hfe : Disjoint (Set.range f) (Set.range e)) (h3 : DeterminantCochainIsCocycle) :
    IsCoc (Rep.of (chRep ((Matrix.detMonoidHom.comp A).comp π))) (1 + c + b) (gS π y A i₀ f e) := by
  set χ := (Matrix.detMonoidHom.comp A).comp π
  have hY := isCoc_cupT_of_isCoc (1 : Γ →* Λ) id (Rep.of (chRep χ)) (Rep.of (chRep χ)) LinearMap.id (via_id _) (via_id _)
    (fun x v => by
      show χ x • v = (1 : Γ →* Λ) x • χ x • v
      rw [MonoidHom.one_apply, one_smul])
    _ (isCoc_chRep_one_mono π y A hy (fun _ : Fin 1 => i₀) (fun x _ i' => hA x i₀ i' (Or.inl hi0f))) _
    (h3 Γ Q Λ R c π y A f hf hy hA)
  have hZ := isCoc_cupT_of_isCoc χ id (Rep.of (chRep (1 : Γ →* Λ))) (Rep.of (chRep χ)) LinearMap.id (via_id _) (via_id _)
    (fun x v => by
      show χ x • v = χ x • (1 : Γ →* Λ) x • v
      rw [MonoidHom.one_apply, one_smul])
    _ hY (mono y e) (isCoc_chRep_one_mono π y A hy e (fun x k i' => hA x (e k) i'
      (Or.inl fun hk => Set.disjoint_left.mp hfe hk ⟨k, rfl⟩)))
  rw [cupProduct_determinantCochain_eq]
  exact hZ

def twistedMonomialCup {r : ℕ} (e'' : Fin r → Fin R) (γ : Fin (r + (1 + c + b)) → Γ) : Λ :=
  mono y e'' (fun i => γ (Fin.castAdd (1 + c + b) i)) *
    ((Matrix.detMonoidHom.comp A) (π (headProd γ r)) * gS π y A i₀ f e (fun i => γ (Fin.natAdd r i)))

theorem isCoc_twistedMonomialCup (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) (hf : Function.Injective f)
    (hA : ∀ x i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A x i i' = if i = i' then 1 else 0)
    (hi0f : i₀ ∉ Set.range f) (hfe : Disjoint (Set.range f) (Set.range e)) (h3 : DeterminantCochainIsCocycle) {r : ℕ}
    (e'' : Fin r → Fin R) (he'' : ∀ k, e'' k ∉ Set.range f) :
    IsCoc (Rep.of (chRep ((Matrix.detMonoidHom.comp A).comp π))) (r + (1 + c + b)) (twistedMonomialCup π y A i₀ f e e'') := by
  set χ := (Matrix.detMonoidHom.comp A).comp π
  have h := isCoc_cupT_of_isCoc (1 : Γ →* Λ) id (Rep.of (chRep χ)) (Rep.of (chRep χ)) LinearMap.id (via_id _) (via_id _)
    (fun x v => by
      show χ x • v = (1 : Γ →* Λ) x • χ x • v
      rw [MonoidHom.one_apply, one_smul])
    _ (isCoc_chRep_one_mono π y A hy e'' (fun x k i' => hA x (e'' k) i' (Or.inl (he'' k)))) _
    (isCoc_gS π y A i₀ f e hy hf hA hi0f hfe h3)
  exact h

theorem omg_eq_sum_sign_mono {r : ℕ} (e'' : Fin r → Fin R) (γ : Fin (r + (1 + c + b)) → Γ) (hγ : ∀ i, π (γ i) = 1) :
    twistedMonomialCup π y A i₀ f e e'' γ = ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : Λ) *
      mono y (Fin.append e'' (Fin.append (Fin.append (fun _ : Fin 1 => i₀) (f ∘ σ)) e)) γ := by
  simp only [twistedMonomialCup, gS, hp_ker π γ hγ, hγ, map_one, Matrix.det_one, one_mul, mul_one]
  rw [determinantCochain_of_mem_ker π y A f _ (fun i => hγ _)]
  simp only [mono_append, mono_one, natAdd_eq, castAdd_eq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

end OmegaCocycleTransport
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TopCupSign
open LeftCupProduct DeterminantCocycleKernel CoboundaryFactorization CupProductEvaluation OmegaCocycleTransport

theorem sq_sign (s : ℤˣ) (n : ℕ) : ((s : ℤ) * n) ^ 2 = ((n ^ 2 : ℕ) : ℤ) := by
  rw [mul_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, one_mul]
  push_cast
  ring

theorem coreT (h1 : TopDegreeLerayHirsch) (h2 : MonoPerm) (h3 : DeterminantCochainIsCocycle) (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ]
    [Group Q] (π : Γ →* Q) (R c b q r : ℕ) (hR : R = r + (1 + c + b)) (y : Γ → Fin R → Λ)
    (A : Q →* Matrix (Fin R) (Fin R) Λ) (i₀ : Fin R) (f : Fin c → Fin R) (e : Fin b → Fin R) (e'' : Fin r → Fin R)
    (φ : Λ → T) (M M' : Rep.{0} T Q) (j : M.V ≃ₗ[T] M'.V) (hπ : Function.Surjective π) (hf : Function.Injective f)
    (hi0f : i₀ ∉ Set.range f) (hfe : Disjoint (Set.range f) (Set.range e))
    (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
    (hA : ∀ x i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A x i i' = if i = i' then 1 else 0)
    (hm : HasMonomialCohomologyBasis Λ π.ker y) (hv : Via φ M.V) (htw : ∀ x v, M'.ρ x (j v) = φ (A x).det • j (M.ρ x v))
    (he'' : ∀ k, e'' k ∉ Set.range f)
    (hinj : Function.Injective (Fin.append e'' (Fin.append (Fin.append (fun _ : Fin 1 => i₀) f) e)))
    (z : (Fin q → Q) → M.V) (hz : IsCoc M q z)
    (hG : IsCob (Rep.res π M') (1 + c + b + q) (fun γ => φ (gS π y A i₀ f e (fun i => γ (Fin.castAdd q i))) •
      j (M.ρ (π (headProd γ (1 + c + b))) (z fun i => π (γ (Fin.natAdd (1 + c + b) i)))))) :
    IsCob M q ((c.factorial ^ 2) • z) := by
  subst hR
  have hv' := via_equiv φ j hv
  have hb := isCob_twistedCup_of_isCob (1 : Γ →* Λ) φ (Rep.res π M') (Rep.res π M') LinearMap.id hv' hv'
    (fun x v => by
      show M'.ρ (π x) v = φ ((1 : Γ →* Λ) x) • M'.ρ (π x) v
      rw [MonoidHom.one_apply, hv'.1])
    (mono y e'') (isCoc_chRep_one_mono π y A hy e'' (fun x k i' => hA x (e'' k) i' (Or.inl (he'' k)))) _ hG
  have hq : r + (1 + c + b + q) = r + (1 + c + b) + q := by omega
  have hc := cob_cast _ hq _ hb
  have cupProductCompat : IsCob (Rep.res π M') (r + (1 + c + b) + q) (fun γ => φ (twistedMonomialCup π y A i₀ f e e'' fun i => γ (Fin.castAdd q i)) •
      j (M.ρ (π (headProd γ (r + (1 + c + b)))) (z fun i => π (γ (Fin.natAdd (r + (1 + c + b)) i))))) :=
    cob_congr' _ hc (funext fun γ => evalT π φ M M' j.toLinearMap hv hv' (Matrix.detMonoidHom.comp A) htw hq
      (mono y e'') (gS π y A i₀ f e) z γ)
  have hωc := isCoc_twistedMonomialCup π y A i₀ f e hy hf hA hi0f hfe h3 e'' he''
  let P : Equiv.Perm (Fin (r + (1 + c + b))) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hyK : ∀ g h : π.ker, y (g * h).1 = y g.1 + y h.1 := fun g h => by
    rw [Subgroup.coe_mul, hy, MonoidHom.mem_ker.mp g.2, map_one, Matrix.one_mulVec]
  have hE : ∀ (σ : Equiv.Perm (Fin c)) k, Fin.append e'' (Fin.append (Fin.append (fun _ : Fin 1 => i₀) (f ∘ σ)) e) k =
      σ.viaFintypeEmbedding ⟨f, hf⟩ (P k) := fun σ k =>
    (via_right f hf σ e'' he'' _ _ (via_left' f hf σ _ _ (via_right f hf σ _ (fun _ => hi0f) f (f ∘ σ) (via_f f hf σ))
      e (fun k hk => Set.disjoint_left.mp hfe hk ⟨k, rfl⟩)) k).symm
  have hωN : IsCob (Rep.trivial Λ π.ker Λ) (r + (1 + c + b)) (fun γ => twistedMonomialCup π y A i₀ f e e'' (fun i => (γ i).1) -
      ((((Equiv.Perm.sign P : ℤ) * c.factorial : ℤ) : Λ)) * mono y id fun i => (γ i).1) := by
    have hp := perm_sum h2 (fun g : π.ker => y g.1) hyK f hf P _ hE
    refine cob_congr' _ hp (funext fun γ => ?_)
    rw [omg_eq_sum_sign_mono π y A i₀ f e e'' _ (fun i => MonoidHom.mem_ker.mp (γ i).2)]
    rfl
  have key := h1 T Λ Γ Q π (r + (1 + c + b)) q ((Equiv.Perm.sign P : ℤ) * c.factorial) y (Matrix.detMonoidHom.comp A)
    (twistedMonomialCup π y A i₀ f e e'') φ M M' j hπ hm hv htw hωc hωN z hz cupProductCompat
  rw [sq_sign, natCast_zsmul] at key
  exact key

end TopCupSign
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TwistedOmegaCocycle
open LeftCupProduct DeterminantCocycleKernel CoboundaryFactorization CupProductEvaluation OmegaCocycleTransport

def twRep {T Λ Q : Type} [CommRing T] [CommRing Λ] [Group Q] (φ : Λ → T) (M : Rep.{0} T Q) (hv : Via φ M.V)
    (χ : Q →* Λ) : Representation T Q M.V where
  toFun x := φ (χ x) • M.ρ x
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp [hv.1]
  map_mul' x x' := by
    refine LinearMap.ext fun v => ?_
    simp only [map_mul, LinearMap.smul_apply, Module.End.mul_apply, map_smul]
    rw [(hv.2 _ _ _).2, smul_comm]

variable {Γ Q Λ : Type} [Group Γ] [Group Q] [CommRing Λ] {R c b : ℕ} (π : Γ →* Q) (y : Γ → Fin R → Λ)
  (A : Q →* Matrix (Fin R) (Fin R) Λ) (f : Fin c → Fin R) (e : Fin b → Fin R)

def omL (γ : Fin (c + b) → Γ) : Λ := determinantCochain π y A f (fun i => γ (Fin.castAdd b i)) * mono y e (fun i => γ (Fin.natAdd c i))

theorem isCoc_omL (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h)) (hf : Function.Injective f)
    (hA : ∀ x i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A x i i' = if i = i' then 1 else 0)
    (hef : ∀ k, e k ∉ Set.range f) (h3 : DeterminantCochainIsCocycle) :
    IsCoc (Rep.of (chRep ((Matrix.detMonoidHom.comp A).comp π))) (c + b) (omL π y A f e) := by
  set χ := (Matrix.detMonoidHom.comp A).comp π
  have hZ := isCoc_cupT_of_isCoc χ id (Rep.of (chRep (1 : Γ →* Λ))) (Rep.of (chRep χ)) LinearMap.id (via_id _) (via_id _)
    (fun x v => by
      show χ x • v = χ x • (1 : Γ →* Λ) x • v
      rw [MonoidHom.one_apply, one_smul])
    _ (h3 Γ Q Λ R c π y A f hf hy hA) (mono y e) (isCoc_chRep_one_mono π y A hy e (fun x k i' => hA x (e k) i' (Or.inl (hef k))))
  have he : omL π y A f e = twistedCup id (Rep.of (chRep (1 : Γ →* Λ))) (Rep.of (chRep χ)) LinearMap.id (determinantCochain π y A f)
      (mono y e) := funext fun δ => by
    unfold twistedCup omL
    show _ = _ * ((1 : Γ →* Λ) (headProd δ c) • (mono y e fun i => δ (Fin.natAdd c i) : Λ))
    rw [MonoidHom.one_apply, one_smul]
    rfl
  rw [he]
  exact hZ

theorem omL_of_mem_ker (γ : Fin (c + b) → Γ) (hγ : ∀ i, π (γ i) = 1) :
    omL π y A f e γ = ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : Λ) * mono y (Fin.append (f ∘ σ) e) γ := by
  unfold omL
  rw [determinantCochain_of_mem_ker π y A f _ (fun i => hγ _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mono_append, mul_assoc]

end TwistedOmegaCocycle
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LowerCupCore
open LeftCupProduct DeterminantCocycleKernel CoboundaryFactorization CupProductEvaluation OmegaCocycleTransport TwistedOmegaCocycle

theorem coreL (h1 : TopDegreeLerayHirsch) (h2 : MonoPerm) (h3 : DeterminantCochainIsCocycle) (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ]
    [Group Q] (π : Γ →* Q) (R c b q : ℕ) (hR : R = c + b) (y : Γ → Fin R → Λ)
    (A : Q →* Matrix (Fin R) (Fin R) Λ) (f : Fin c → Fin R) (e : Fin b → Fin R) (φ : Λ → T) (M : Rep.{0} T Q)
    (hπ : Function.Surjective π) (hf : Function.Injective f) (hef : ∀ k, e k ∉ Set.range f)
    (hinj : Function.Injective (Fin.append f e))
    (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
    (hA : ∀ x i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A x i i' = if i = i' then 1 else 0)
    (hm : HasMonomialCohomologyBasis Λ π.ker y) (hv : Via φ M.V) (z : (Fin q → Q) → M.V) (hz : IsCoc M q z)
    (hB : IsCob (Rep.res π M) (b + q) (fun γ => φ (mono y e (fun i => γ (Fin.castAdd q i))) •
      M.ρ (π (headProd γ b)) (z fun i => π (γ (Fin.natAdd b i))))) :
    IsCob M q ((c.factorial ^ 2) • z) := by
  subst hR
  let M' : Rep.{0} T Q := Rep.of (twRep φ M hv (Matrix.detMonoidHom.comp A))
  let j : M.V ≃ₗ[T] M'.V := LinearEquiv.refl T M.V
  have hv' : Via φ M'.V := hv
  have hb := isCob_twistedCup_of_isCob ((Matrix.detMonoidHom.comp A).comp π) φ (Rep.res π M) (Rep.res π M') j.toLinearMap hv hv'
    (fun x v => rfl) (determinantCochain π y A f) (h3 Γ Q Λ (c + b) c π y A f hf hy hA) _ hB
  have hq : c + (b + q) = c + b + q := by omega
  have hc := cob_cast _ hq _ hb
  have cupProductCompat : IsCob (Rep.res π M') (c + b + q) (fun γ => φ (omL π y A f e fun i => γ (Fin.castAdd q i)) •
      j (M.ρ (π (headProd γ (c + b))) (z fun i => π (γ (Fin.natAdd (c + b) i))))) :=
    cob_congr' _ hc (funext fun γ => evalL π φ M M' j.toLinearMap hv hv' hq (determinantCochain π y A f) (mono y e) z γ)
  have hωc := isCoc_omL π y A f e hy hf hA hef h3
  let P : Equiv.Perm (Fin (c + b)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hyK : ∀ g h : π.ker, y (g * h).1 = y g.1 + y h.1 := fun g h => by
    rw [Subgroup.coe_mul, hy, MonoidHom.mem_ker.mp g.2, map_one, Matrix.one_mulVec]
  have hE : ∀ (σ : Equiv.Perm (Fin c)) k, Fin.append (f ∘ σ) e k = σ.viaFintypeEmbedding ⟨f, hf⟩ (P k) :=
    fun σ k => (via_left' f hf σ f (f ∘ σ) (via_f f hf σ) e hef k).symm
  have hωN : IsCob (Rep.trivial Λ π.ker Λ) (c + b) (fun γ => omL π y A f e (fun i => (γ i).1) -
      ((((Equiv.Perm.sign P : ℤ) * c.factorial : ℤ) : Λ)) * mono y id fun i => (γ i).1) := by
    have hp := perm_sum h2 (fun g : π.ker => y g.1) hyK f hf P _ hE
    refine cob_congr' _ hp (funext fun γ => ?_)
    rw [omL_of_mem_ker π y A f e _ (fun i => MonoidHom.mem_ker.mp (γ i).2)]
    rfl
  have key := h1 T Λ Γ Q π (c + b) q ((Equiv.Perm.sign P : ℤ) * c.factorial) y (Matrix.detMonoidHom.comp A)
    (omL π y A f e) φ M M' j hπ hm hv (fun x v => rfl) hωc hωN z hz cupProductCompat
  rw [TopCupSign.sq_sign, natCast_zsmul] at key
  exact key

end LowerCupCore
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (IsCoc IsCob headProd)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CupProductAnnihilation
open DeterminantCocycleKernel CoboundaryFactorization

theorem kill (h1 : TopDegreeLerayHirsch) (h2 : MonoPerm) (h3 : DeterminantCochainIsCocycle) (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ]
    [Group Q] (π : Γ →* Q) (R b q : ℕ) (y : Γ → Fin R → Λ) (A : Q →* Matrix (Fin R) (Fin R) Λ) (e : Fin b → Fin R)
    (φ : Λ → T) (M : Rep.{0} T Q) (hπ : Function.Surjective π) (he : StrictMono e)
    (hy : ∀ g h, y (g * h) = y g + (A (π g)).mulVec (y h))
    (hA : ∀ x i j, (i ∈ Set.range e ∨ j ∈ Set.range e) → A x i j = if i = j then 1 else 0)
    (hm : HasMonomialCohomologyBasis Λ π.ker y) (hv : Via φ M.V) (z : (Fin q → Q) → M.V) (hz : IsCoc M q z)
    (hB : IsCob (Rep.res π M) (b + q) (fun γ => φ (mono y e (fun i => γ (Fin.castAdd q i))) •
      M.ρ (π (headProd γ b)) (z fun i => π (γ (Fin.natAdd b i))))) :
    IsCob M q ((R.factorial ^ (2 * (b + q) + 1)) • z) := by
  rcases Nat.eq_zero_or_pos (b + q) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : b = 0 ∧ q = 0 := ⟨by omega, by omega⟩
    have e0 := congrFun (show _ = (0 : (Fin (0 + 0) → Γ) → M.V) from hB) Fin.elim0
    have hz0 : z = 0 := by
      funext δ
      have hδ : δ = fun i => π ((Fin.elim0 : Fin (0 + 0) → Γ) (Fin.natAdd 0 i)) := funext fun i => i.elim0
      rw [hδ]
      simpa [mono, ArithmeticGroupCohomology.LerayHirschCup.hp_zero, hv.1] using e0
    show (R.factorial ^ (2 * (0 + 0) + 1)) • z = 0
    rw [hz0, smul_zero]
  · let S : Finset (Fin R) := Finset.univ.image e
    have hS : S.card = b := by
      rw [Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
    have hle : b ≤ R := by
      have := S.card_le_univ
      rw [hS, Fintype.card_fin] at this
      exact this
    have hSc : Sᶜ.card = R - b := by rw [Finset.card_compl, hS, Fintype.card_fin]
    let f : Fin (R - b) → Fin R := fun k => Sᶜ.orderEmbOfFin hSc k
    have hfS : ∀ k, f k ∉ S := fun k => Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ _ k)
    have hef : ∀ k, e k ∉ Set.range f := fun k ⟨i, hi⟩ =>
      hfS i (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hcov : ∀ i, i ∉ Set.range f → i ∈ Set.range e := fun i hi => by
      by_contra hne
      have hiS : i ∈ Sᶜ := Finset.mem_compl.2 fun h => by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.1 h
        exact hne ⟨k, hk⟩
      have hiS' : i ∈ ((Sᶜ : Finset (Fin R)) : Set (Fin R)) := Finset.mem_coe.2 hiS
      rw [← Finset.range_orderEmbOfFin Sᶜ hSc] at hiS'
      exact hi hiS'
    have hinj : Function.Injective (Fin.append f e) := Fin.append_injective_iff.2
      ⟨(Sᶜ.orderEmbOfFin hSc).injective, he.injective, fun i k h => hef k ⟨i, h⟩⟩
    have hA' : ∀ x i i', (i ∉ Set.range f ∨ i' ∉ Set.range f) → A x i i' = if i = i' then 1 else 0 :=
      fun x i i' h => hA x i i' (h.imp (hcov i) (hcov i'))
    have key := LowerCupCore.coreL h1 h2 h3 T Λ Γ Q π R (R - b) b q (by omega) y A f e φ M hπ
      (Sᶜ.orderEmbOfFin hSc).injective hef hinj hy hA' hm hv z hz hB
    obtain ⟨k, hk⟩ : (R - b).factorial ^ 2 ∣ R.factorial ^ (2 * (b + q) + 1) :=
      (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega)) 2).trans (pow_dvd_pow _ (by omega))
    rw [hk]
    have e2 := cob_smul' M (k : T) _ key
    convert e2 using 1
    rw [Nat.cast_smul_eq_nsmul, smul_smul, mul_comm]

end CupProductAnnihilation
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace WeightedShiftLattice
open MixedMapInjectivity
def yMix {Γ Λ : Type} {R : ℕ} (ψ : Γ → Fin R → Λ) (ℓ : Γ → Λ) (z j : Fin R) : Γ → Fin R → Λ :=
  fun γ => Function.update (fun t => ψ γ (Equiv.swap z j t)) z (ℓ γ)
theorem yMix_z {Γ Λ : Type} {R : ℕ} (ψ : Γ → Fin R → Λ) (ℓ : Γ → Λ) (z j : Fin R) (γ : Γ) :
    yMix ψ ℓ z j γ z = ℓ γ := by simp [yMix]
theorem yMix_ne {Γ Λ : Type} {R : ℕ} (ψ : Γ → Fin R → Λ) (ℓ : Γ → Λ) (z j : Fin R) (γ : Γ) (t : Fin R) (ht : t ≠ z) :
    yMix ψ ℓ z j γ t = ψ γ (Equiv.swap z j t) := by simp [yMix, Function.update_of_ne ht]
theorem rowId {Λ : Type} [CommRing Λ] {R : ℕ} (M : Matrix (Fin R) (Fin R) Λ) (v : Fin R → Λ) (t : Fin R)
    (h : ∀ s, M t s = if t = s then 1 else 0) : M.mulVec v t = v t := by
  simp [Matrix.mulVec, dotProduct, h]
theorem swapLow {R c : ℕ} (z j t : Fin R) (hz : z.val < c) (hj : j.val < c) :
    ((Equiv.swap z j t).val < c ↔ t.val < c) := by
  rcases eq_or_ne t z with h | h
  · subst h; simp [hz, hj]
  rcases eq_or_ne t j with h' | h'
  · subst h'; simp [hz, hj]
  · rw [Equiv.swap_apply_of_ne_of_ne h h']
theorem crossed {Γ M : Type} [Group Γ] {Λ : Type} [CommRing Λ] {R c : ℕ} (A : M → Matrix (Fin R) (Fin R) Λ)
    (π : Γ → M) (ψ : Γ → Fin R → Λ) (ℓ : Γ → Λ) (hψ : ∀ g h, ψ (g * h) = ψ g + (A (π g)).mulVec (ψ h))
    (hA : ∀ x (i j : Fin R), (i.val < c ∨ j.val < c) → A x i j = if i = j then 1 else 0)
    (hℓ : ∀ g h, ℓ (g * h) = ℓ g + ℓ h) (z j : Fin R) (hz : z.val < c) (hj : j.val < c) (g h : Γ) :
    yMix ψ ℓ z j (g * h) = yMix ψ ℓ z j g + (A (π g)).mulVec (yMix ψ ℓ z j h) := by
  ext t
  rw [Pi.add_apply]
  by_cases htz : t = z
  · subst htz
    rw [yMix_z, yMix_z, rowId _ _ _ (fun s => hA _ _ _ (Or.inl hz)), yMix_z, hℓ]
  rw [yMix_ne _ _ _ _ _ _ htz, yMix_ne _ _ _ _ _ _ htz, hψ, Pi.add_apply]
  congr 1
  by_cases hlow : t.val < c
  · have h2 : (Equiv.swap z j t).val < c := (swapLow z j t hz hj).2 hlow
    rw [rowId _ _ _ (fun s => hA _ _ _ (Or.inl h2)), rowId _ _ _ (fun s => hA _ _ _ (Or.inl hlow)),
      yMix_ne _ _ _ _ _ _ htz]
  · have htj : t ≠ j := fun e : t = j => hlow (e ▸ hj)
    rw [Equiv.swap_apply_of_ne_of_ne htz htj]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s.val < c
    · rw [hA _ _ _ (Or.inr hs), if_neg (fun e : t = s => hlow (e ▸ hs)), zero_mul, zero_mul]
    · have hsz : s ≠ z := fun e : s = z => hs (e ▸ hz)
      have hsj : s ≠ j := fun e : s = j => hs (e ▸ hj)
      rw [yMix_ne _ _ _ _ _ _ hsz, Equiv.swap_apply_of_ne_of_ne hsz hsj]
theorem addMonoidHom_int_pi_eq_sum_single {M : Type} [AddCommGroup M] {r : ℕ} (φ : (Fin r → ℤ) →+ M) (x : Fin r → ℤ) :
    φ x = ∑ i, x i • φ (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_zsmul]
  congr 1
  ext t
  by_cases h : t = i
  · subst h; simp
  · simp [h]
def onLat {Γ Λ : Type} [Group Γ] [CommRing Λ] {R r : ℕ} (N₀ : Subgroup Γ) (e : Multiplicative (Fin r → ℤ) ≃* N₀)
    (ψ : Γ → Fin R → Λ) (h0 : ψ 1 = 0) (hadd : ∀ a ∈ N₀, ∀ b ∈ N₀, ψ (a * b) = ψ a + ψ b) : (Fin r → ℤ) →+ (Fin R → Λ) where
  toFun x := ψ (e (Multiplicative.ofAdd x)).1
  map_zero' := by simp [h0]
  map_add' x y := by
    rw [ofAdd_add, map_mul, Subgroup.coe_mul]
    exact hadd _ (e _).2 _ (e _).2
theorem map_pow_eq_nsmul_of_mem {Γ M : Type} [Group Γ] [AddCommGroup M] (N : Subgroup Γ) (f : Γ → M)
    (hf : ∀ a ∈ N, ∀ b ∈ N, f (a * b) = f a + f b) (a : Γ) (ha : a ∈ N) (n : ℕ) : f (a ^ n) = n • f a := by
  have h0 : f 1 = 0 := by
    have := hf 1 N.one_mem 1 N.one_mem
    simp only [mul_one] at this
    simpa using this
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [pow_succ, hf _ (pow_mem ha n) _ ha, ih, succ_nsmul]
theorem exists_lattice_mixedCoordinates {Γ : Type} [Group Γ] {p k R c : ℕ} [Fact p.Prime] (hk : 0 < k) (N : Subgroup Γ)
    (ψ : Γ → Fin R → ZMod (p ^ k)) (ℓ : Γ → ZMod (p ^ k)) (hℓ : ∀ g h, ℓ (g * h) = ℓ g + ℓ h)
    (hP : HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) N ψ) (a : Γ) (ha : a ∈ N) (h1 : ℓ a = 1) (hw : ∀ i : Fin R, c ≤ i.val → ψ a i = 0)
    (z : Fin R) (hz : z.val < c) : ∃ j : Fin R, j.val < c ∧ HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) N (yMix ψ ℓ z j) := by
  obtain ⟨hcomm, htor, N₀, hN₀, ⟨r, e, B, hB⟩, hpow⟩ := hP
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
  have hrR : r = R := by
    have := Module.finrank_eq_card_basis B
    simpa using this.symm
  subst hrR
  have haddN : ∀ a ∈ N, ∀ b ∈ N, ψ (a * b) = ψ a + ψ b := fun a ha b hb => (hcomm a ha b hb).2
  have h0 : ψ 1 = 0 := by
    have := haddN 1 N.one_mem 1 N.one_mem
    simp only [mul_one] at this
    simpa using this
  let φψ := onLat N₀ e ψ h0 (fun a ha b hb => haddN a (hN₀ ha) b (hN₀ hb))
  let cc : Fin r → ZMod (p ^ k) := fun i => toZ e ℓ hℓ (Pi.single i 1)
  let f : (Fin r → ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] ZMod (p ^ k) := ∑ i, cc i • B.coord i
  have hfB : ∀ i, f (B i) = cc i := by
    intro i
    simp [f, Module.Basis.coord_apply, Finsupp.single_apply]
  have hφB : ∀ i, φψ (Pi.single i 1) = B i := fun i => (hB i).symm
  have hfx : ∀ x, f (φψ x) = toZ e ℓ hℓ x := by
    intro x
    rw [addMonoidHom_int_pi_eq_sum_single φψ x, additiveMap_eq_sum_smul_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hφB, hfB]
  obtain ⟨n, hn, hnN⟩ := hpow a ha
  let x : Fin r → ℤ := Multiplicative.toAdd (e.symm ⟨a ^ n, hnN⟩)
  have hex : (e (Multiplicative.ofAdd x)).1 = a ^ n := by simp [x]
  have hfa : (n : ZMod (p ^ k)) * f (ψ a) = n := by
    have e1 := hfx x
    have e2 : φψ x = ψ (a ^ n) := by show ψ (e (Multiplicative.ofAdd x)).1 = _; rw [hex]
    have e3 : toZ e ℓ hℓ x = ℓ (a ^ n) := by show ℓ (e (Multiplicative.ofAdd x)).1 = _; rw [hex]
    rw [e2, e3, map_pow_eq_nsmul_of_mem N ψ haddN a ha, addPow ℓ hℓ, h1, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one] at e1
    exact e1
  have hnu : IsUnit (n : ZMod (p ^ k)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ hn
  have hf1 : f (ψ a) = 1 := by
    exact hnu.mul_left_cancel (hfa.trans (mul_one _).symm)
  let c' : Fin r → ZMod (p ^ k) := fun t => f (Pi.single t 1)
  have hfsum : ∀ v, f v = ∑ t, c' t * v t := by
    intro v
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext s; simp [Pi.single_apply, eq_comm]
  let φp := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hex2 : ∃ j : Fin r, j.val < c ∧ φp (c' j) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hs := congrArg φp (hfsum (ψ a))
    rw [hf1, map_one, map_sum, Finset.sum_eq_zero] at hs
    · exact one_ne_zero hs
    intro t _
    rw [map_mul]
    by_cases ht : t.val < c
    · rw [hcon t ht, zero_mul]
    · rw [hw t (not_lt.1 ht), map_zero, mul_zero]
  obtain ⟨j, hjc, hj⟩ := hex2
  have hcj : IsUnit (c' j) := unitOfCast hk _ hj
  have hM : Function.Bijective (updateWithLinearCombination c' (Equiv.swap z j) z) := (mixInj c' j z hcj).bijective_of_finite
  refine ⟨j, hjc, fun a ha b hb => ⟨(hcomm a ha b hb).1, ?_⟩, htor, N₀, hN₀,
    ⟨r, e, B.map (LinearEquiv.ofBijective _ hM), fun i => ?_⟩, hpow⟩
  · ext t
    by_cases ht : t = z
    · subst ht; simp only [yMix_z, Pi.add_apply, hℓ]
    · simp only [yMix_ne _ _ _ _ _ _ ht, Pi.add_apply, haddN a ha b hb]
  · ext t
    rw [Module.Basis.map_apply, LinearEquiv.ofBijective_apply]
    by_cases ht : t = z
    · subst ht
      rw [yMix_z]
      simp only [updateWithLinearCombination, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self]
      rw [← hfsum, hfB]
      rfl
    · rw [yMix_ne _ _ _ _ _ _ ht, ← hB]
      simp only [updateWithLinearCombination, LinearMap.coe_mk, AddHom.coe_mk, Function.update_of_ne ht]
end WeightedShiftLattice
end WeightedShifting
end
end
