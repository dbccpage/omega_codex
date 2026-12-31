import Gln.GaussianModel.Varieties.Transfer.ApproximateIsomorphism
import Gln.GaussianModel.Varieties.Transfer.IntegralChart
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Module
open scoped Matrix
open Fintype (linearCombination linearCombination_apply)
variable {B B' K K' σ Ω Ω' J V : Type} [CommRing B] [CommRing B'] [Field K] [Field K'] [Fintype Ω] [Fintype Ω'] [Fintype V] [DecidableEq V]

variable (B) in
abbrev poly (μ : Ω → σ →₀ ℕ) : (Ω → B) →ₗ[B] MvPolynomial σ B := linearCombination B fun ω => monomial (μ ω) 1

theorem poly_injective {μ : Ω → σ →₀ ℕ} (h : μ.Injective) : (poly B μ).toFun.Injective := fun x y e => funext fun ω => by
  classical simpa [linearCombination_apply, coeff_sum, h.eq_iff] using congr(($e).coeff (μ ω))

theorem range_poly (μ : Ω → σ →₀ ℕ) : (poly B μ).range = restrictSupport B (.range μ) := by
  rw [restrictSupport_eq_span, ← Set.range_comp, Fintype.range_linearCombination]; rfl

theorem map_combination (e : B →+* B') (s : Ω → MvPolynomial σ B) (x) : map e (linearCombination B s x) = linearCombination B' (fun ω => map e (s ω)) (e <| x ·) := by
  simp [linearCombination_apply, smul_eq_C_mul]

theorem exists_comp {E F G : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G] (f : E →ₗ[K] F) (g : E →ₗ[K] G)
    (l : f.ker ≤ g.ker) : ∃ h : F →ₗ[K] G, ∀ x, h (f x) = g x :=
  (f.ker.liftQ g l ∘ₗ f.quotKerEquivRange.symm.toLinearMap).exists_extend.imp fun _ e x => congr($e ⟨f x, x, rfl⟩).trans (congrArg (f.ker.liftQ g l) (f.quotKerEquivRange_symm_apply_image ..))

def Cuts (s : Ω → MvPolynomial σ K) (N : Ideal (MvPolynomial σ K)) (Q : Matrix Ω Ω K) : Prop := ∀ x, x ᵥ* Q = 0 ↔ linearCombination K s x ∈ N

theorem Cuts.map {s : Ω → MvPolynomial σ K} {N Q} (h : Cuts s N Q) (e : K →+* K') : Cuts (fun ω => map e (s ω)) (N.map (map e)) (Q.map e) := fun x => by
  let := e.toAlgebra
  have m (φ : K' →ₗ[K] K) (a b) : φ (a * e b) = φ a * b := by rw [mul_comm, mul_comm _ b]; exact φ.map_smul b a
  refine Iff.trans ?_ (mem_map_iff (K' := K')).symm
  have (φ : K' →ₗ[K] K) : down φ (linearCombination K' (fun ω => MvPolynomial.map e (s ω)) x) = linearCombination K s (φ <| x ·) := by
    ext; simp [linearCombination_apply, coeff_sum, coeff_map, m]
  simp only [this, ← h _, funext_iff]
  rw [forall_comm]
  exact forall_congr' fun ω => (forall_dual_apply_eq_zero_iff K _).symm.trans (by simp [Matrix.vecMul, dotProduct, m])

theorem monomial_sigma {σ : V → Type} (m : (Σ k, σ k) →₀ ℕ) : monomial m (1 : B) = ∏ k, rename (Sigma.mk k) (monomial (m.split k) 1) := by
  simp only [rename_monomial, ← monomial_sum_one]
  congr; ext ⟨k, j⟩
  rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single k fun _ n => Finsupp.mapDomain_of_notMem_range _ _ (by simp [n.symm])]
  simp [sigma_mk_injective, Finsupp.split_apply]

theorem Cuts.kron {σ Ω : V → Type} [∀ k, Fintype (Ω k)] {s : ∀ k, Ω k → MvPolynomial (σ k) K} {N Q} (h : ∀ k, Cuts (s k) ((N : ∀ _, _) k) ((Q : ∀ _, _) k)) :
    Cuts (fun ω : ∀ k, Ω k => ∏ k, rename (Sigma.mk k) (s k (ω k))) (⨆ k, (N k).map (rename (R := K) (Sigma.mk k))) (kron Q) := fun x => by
  classical
  constructor
  · choose t ht using fun k => exists_comp (Q k).vecMulLinear ((Ideal.Quotient.mkₐ K (⨆ k, (N k).map (rename (R := K) (Sigma.mk k)))).toLinearMap ∘ₗ
      (rename (Sigma.mk k)).toLinearMap ∘ₗ linearCombination K (s k)) fun x z =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_iSup_of_mem k (Ideal.mem_map_of_mem _ ((h k x).1 z)))
    replace ht (k ω) := ((t k).pi_apply_eq_sum_univ _).symm.trans (ht k (Pi.single ω 1))
    simp at ht
    intro z
    have := congr(∑ ω, $z ω • ∏ k, t k fun j => if ω k = j then 1 else 0)
    simp only [Matrix.vecMul, dotProduct, Finset.sum_smul] at this
    rw [Finset.sum_comm] at this
    simpa [← Ideal.Quotient.eq_zero_iff_mem, linearCombination_apply, ↓← Ideal.Quotient.mkₐ_eq_mk K, -Ideal.Quotient.mkₐ_eq_mk] using
      show ∑ ω : ∀ k, Ω k, x ω • ∏ k, Ideal.Quotient.mk (⨆ k, (N k).map (rename (R := K) (Sigma.mk k))) (rename (Sigma.mk k) (s k (ω k))) = 0 by
        simpa [← ht, Fintype.prod_sum, Finset.prod_smul, Finset.smul_sum, Transfer.kron, mul_smul] using this
  choose c hc using fun k => exists_comp (((N k).restrictScalars K).mkQ ∘ₗ linearCombination K (s k)) (Q k).vecMulLinear fun x z => (h k x).2 (by simpa using z)
  refine fun m => funext fun ω => ?_
  let φ (k) := LinearMap.proj (ω k) ∘ₗ c k ∘ₗ Submodule.mkQ _
  obtain ⟨C, key⟩ : ∃ C : MvPolynomial (Σ k, σ k) K →ₗ[K] K, ∀ F : ∀ _, _, C (∏ k, rename (Sigma.mk k) (F k)) = ∏ k, φ k (F k) := by
    let C := (basisMonomials (Σ k, σ k) K).constr K fun m => ∏ k, φ k (monomial (m.split k) 1)
    have : C.compMultilinearMap ((MultilinearMap.mkPiAlgebra ..).compLinearMap fun k => (rename (Sigma.mk k)).toLinearMap) = (MultilinearMap.mkPiAlgebra ..).compLinearMap φ :=
      Basis.ext_multilinear (fun k => basisMonomials (σ k) K) (Finsupp.sigmaFinsuppEquivPiFinsupp.surjective.forall.2 fun m =>
        (congrArg C (monomial_sigma m)).symm.trans ((basisMonomials ..).constr_basis ..))
    exact ⟨C, fun F => congr($this F)⟩
  have kill {F} (m : F ∈ ⨆ k, (N k).map (rename (R := K) (Sigma.mk k))) : ∀ G, C (G * F) = 0 := by
    refine Submodule.iSup_induction _ (motive := fun F => ∀ G, C (G * F) = 0) m (fun k F m => ?_) (by simp) (by simp +contextual [mul_add])
    refine Submodule.span_induction (Set.forall_mem_image.2 fun f m G => ?_) (by simp) (by simp +contextual [mul_add]) (by simp +contextual [← mul_assoc]) m
    refine G.induction_on' (fun n a => ?_) (by simp +contextual [add_mul])
    have := key fun k' => monomial (n.split k') 1 * Pi.mulSingle (M := fun k => MvPolynomial (σ k) K) k f k'
    simp only [map_mul (rename _), Finset.prod_mul_distrib, ← monomial_sigma] at this
    rw [Fintype.prod_eq_single k (by simp +contextual), Finset.prod_eq_zero (Finset.mem_univ k)
      (by simp [φ, (Submodule.Quotient.mk_eq_zero ((N k).restrictScalars K)).2 ((N k).mul_mem_left _ m)]), Pi.mulSingle_eq_same] at this
    rw [← mul_one a, ← smul_eq_mul a, map_smul, smul_mul_assoc, map_smul, this, smul_zero]
  replace hc (k ω') : φ k (s k ω') = Q k ω' (ω k) := by simpa [φ] using congr($(hc k (Pi.single ω' 1)) (ω k))
  simpa [linearCombination_apply, key, hc, Matrix.vecMul, dotProduct, Transfer.kron] using kill m 1

def Presents (e : B →+* K) (M : Set (σ →₀ ℕ)) (N : J → Ideal (MvPolynomial σ K)) (q : J → Matrix Ω Ω B) : Prop := ∃ s : Ω → MvPolynomial σ B,
  (∀ ω, s ω ∈ restrictSupport B M) ∧ (∀ m ∈ M, ∃ c, ∀ j, map e (monomial m 1 - linearCombination B s c) ∈ N j) ∧
    ∀ j, (∃ y, q j * y * q j = q j) ∧ Cuts (fun ω => map e (s ω)) (N j) ((q j).map e)

variable {e : B →+* K} {M : Set (σ →₀ ℕ)} {N : J → Ideal (MvPolynomial σ K)} {q : J → Matrix Ω Ω B} {q' : J → Matrix Ω' Ω' B}

theorem map_mem_support (e : B →+* B') {F} (m : F ∈ restrictSupport B M) : map e F ∈ restrictSupport B' M := fun _ h => m (support_map_subset _ _ h)

theorem exists_coords {s : Ω → MvPolynomial σ B} (h : ∀ m ∈ M, ∃ c, ∀ j, map e (monomial m 1 - linearCombination B s c) ∈ N j) {F} (m : F ∈ restrictSupport B M) :
    ∃ c, ∀ j, map e (F - linearCombination B s c) ∈ N j := by
  rw [restrictSupport_eq_span] at m
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨m, k, rfl⟩ := m; exact h m k
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨c, a⟩ := a; obtain ⟨c', b⟩ := b; exact ⟨c + c', fun j => by simpa [add_sub_add_comm] using add_mem (a j) (b j)⟩
  | smul r _ _ a => obtain ⟨c, a⟩ := a; exact ⟨r • c, fun j => by simpa [smul_eq_C_mul, mul_sub] using (N j).mul_mem_left (C (e r)) (a j)⟩

theorem combination_sub {s : Ω → MvPolynomial σ B} {s' : Ω' → MvPolynomial σ B} {G : Matrix Ω Ω' B} {N : Ideal _} (h : ∀ ω, map e (s ω - linearCombination B s' (G ω)) ∈ N) (x) :
    linearCombination K (fun ω => map e (s ω)) x - linearCombination K (fun ω => map e (s' ω)) (x ᵥ* G.map e) ∈ N := by
  rw [linearCombination_apply, Matrix.vecMul_eq_sum, map_sum, ← Finset.sum_sub_distrib]
  exact sum_mem fun ω _ => by rw [map_smul, ← smul_sub]; exact N.smul_of_tower_mem _ (by have := h ω; rwa [map_sub, map_combination] at this)

theorem eq_of_vecMul {ι κ : Type} [Fintype ι] (inj : Function.Injective e) {A A' : Matrix ι κ B} (h : ∀ x, x ᵥ* A.map e = x ᵥ* A'.map e) : A = A' :=
  Matrix.map_injective inj (Matrix.ext_iff_vecMul.2 h)

namespace Presents

theorem below (inj : Function.Injective e) : Presents e M N q → Presents e M N q' → Below 0 q q' := fun ⟨s, m, sp, h⟩ ⟨s', m', sp', h'⟩ => by
  obtain ⟨G, hG⟩ : ∃ G : Matrix Ω Ω' B, _ := Classical.skolem.1 fun ω => exists_coords sp' (m ω)
  obtain ⟨G', hG'⟩ : ∃ G : Matrix Ω' Ω B, _ := Classical.skolem.1 fun ω => exists_coords sp (m' ω)
  refine ⟨G, fun j => (h' j).1.elim fun y hy => ⟨y * G' * q j, ?_⟩⟩
  suffices (q j - G * q' j * (y * G' * q j)) = 0 from this ▸ .zero
  refine eq_of_vecMul inj fun x => ?_
  have a := ((h' j).2 (x ᵥ* G.map e - x ᵥ* (G * q' j * y).map e)).1 (by
    simp only [Matrix.sub_vecMul, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.mul_assoc G, hy, sub_self])
  have := ((h j).2 (x - x ᵥ* (G * q' j * y).map e ᵥ* G'.map e)).2 (by
    simpa only [map_sub, sub_add_sub_cancel] using add_mem (add_mem (combination_sub (G := G) (hG · j) x) a) (combination_sub (G := G') (hG' · j) (x ᵥ* (G * q' j * y).map e)))
  simpa [Matrix.map_sub, Matrix.vecMul_sub, Matrix.sub_vecMul, Matrix.mul_assoc] using this

theorem map {e' : B' →+* K'} (φ : B →+* B') (ψ : K →+* K') (w : e'.comp φ = ψ.comp e) :
    Presents e M N q → Presents e' M (fun j => (N j).map (map ψ)) fun j => (q j).map φ := fun ⟨s, m, sp, h⟩ => by
  have c (F : MvPolynomial σ B) : MvPolynomial.map e' (.map φ F) = .map ψ (.map e F) := by simp only [map_map, w]
  refine ⟨fun ω => .map φ (s ω), fun ω => map_mem_support _ (m ω), fun m k => (sp m k).elim fun x h => ⟨(φ <| x ·), fun j => ?_⟩,
    fun j => ⟨(h j).1.elim fun y e => ⟨y.map φ, by simp only [← Matrix.map_mul, e]⟩, ?_⟩⟩
  · simpa [← map_combination, c] using Ideal.mem_map_of_mem (MvPolynomial.map ψ) (h j)
  · simpa only [c, Matrix.map_map, ← RingHom.coe_comp, w] using (h j).2.map ψ

theorem kron {σ Ω : V → Type} [∀ k, Fintype (Ω k)] {M : ∀ k, Set (σ k →₀ ℕ)} {N : ∀ k, J → Ideal (MvPolynomial (σ k) K)} {q : ∀ k, J → Matrix (Ω k) (Ω k) B}
    (h : ∀ k, Presents e (M k) (N k) (q k)) :
    Presents e {m : (Σ k, σ k) →₀ ℕ | ∀ k, m.split k ∈ M k} (fun j => ⨆ k, (N k j).map (rename (R := K) (Sigma.mk k))) fun j => kron (q · j) := by
  choose s m sp y cut using h
  choose y hy using y
  refine ⟨fun ω => ∏ k, rename (Sigma.mk k) (s k (ω k)), fun ω => ?_, fun n h => ?_,
    fun j => ⟨⟨Transfer.kron (y · j), by simp only [kron_mul, hy]⟩, by simpa only [map_prod, map_rename, kron_map] using Cuts.kron (cut · j)⟩⟩
  · dsimp only
    rw [Finset.prod_congr rfl fun k _ => (congrArg (rename (Sigma.mk k)) (s k (ω k)).as_sum).trans (map_sum ..), Finset.prod_univ_sum]
    refine sum_mem (Finsupp.sigmaFinsuppEquivPiFinsupp.surjective.forall.2 fun n h => ?_)
    convert Submodule.smul_mem _ (∏ k, (s k (ω k)).coeff (n.split k))
      ((monomial_mem_restrictSupport (R := B) (r := 1) (s := {m : (Σ k, σ k) →₀ ℕ | ∀ k, m.split k ∈ M k})).2 (.inl fun k => m k _ (Fintype.mem_piFinset.1 h k)))
    rw [monomial_sigma, ← Finset.prod_smul]; simp only [← map_smul, smul_eq_mul, mul_one]; rfl
  choose c hc using fun k => sp k _ (h k)
  refine ⟨fun ω => ∏ k, c k (ω k), fun j => ?_⟩
  rw [show linearCombination B _ _ = ∏ k, rename (Sigma.mk k) (linearCombination B (s k) (c k)) by simp [linearCombination_apply, Fintype.prod_sum, Finset.prod_smul],
    monomial_sigma, map_sub, ← Ideal.Quotient.eq]
  simp only [map_prod, map_rename]
  exact Finset.prod_congr rfl fun k _ => Ideal.Quotient.eq.2 (Ideal.mem_iSup_of_mem k (by simpa only [map_sub] using Ideal.mem_map_of_mem (rename (Sigma.mk k)) (hc k j)))

theorem rank (j) : Presents e M N q → ((q j).map e).rank = finrank K ((restrictSupport K M).map ((N j).restrictScalars K).mkQ) := fun ⟨s, m, sp, h⟩ => by
  let f := ((N j).restrictScalars K).mkQ ∘ₗ linearCombination K fun ω => MvPolynomial.map e (s ω)
  have a : (restrictSupport K M).map ((N j).restrictScalars K).mkQ = f.range := by
    refine le_antisymm ?_ fun _ ⟨x, h⟩ => ⟨_, sum_mem fun ω _ => Submodule.smul_mem _ (x ω) (map_mem_support e (m ω)), h⟩
    rw [restrictSupport_eq_span, Submodule.map_span_le, Set.forall_mem_image]
    exact fun m k => (sp m k).elim fun c h => ⟨(e <| c ·), ((Submodule.Quotient.eq _).2 (by simpa [map_combination] using h j)).symm⟩
  have b : f.ker = ((q j).map e).vecMulLinear.ker := by ext x; simp [f, (h j).2 x]
  rw [rank_rows, a]; linarith [b ▸ f.finrank_range_add_finrank_ker, ((q j).map e).vecMulLinear.finrank_range_add_finrank_ker]

end Presents

theorem exists_presents [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K] (s : Ω → MvPolynomial σ B) (m : ∀ ω, s ω ∈ restrictSupport B M)
    (sp : ∀ m ∈ M, ∃ c, ∀ j, map (algebraMap B K) (monomial m 1 - linearCombination B s c) ∈ N j) : ∃ q : J → Matrix Ω Ω B, Presents (algebraMap B K) M N q := by
  classical
  choose p h using fun j => exists_proj B (((N j).restrictScalars K).comap (linearCombination K fun ω => map (algebraMap B K) (s ω)))
  refine ⟨(1 - p ·), s, m, sp, fun j => ⟨⟨1, ?_⟩, fun x => Iff.trans ?_ (h j).mem_iff_map_id.symm⟩⟩
  · rw [mul_one]; exact IsIdempotentElem.one_sub (eq_of_vecMul (IsFractionRing.injective B K) fun x => by simpa using (h j).2 _ ((h j).1 x))
  · simp [Matrix.map_sub, Matrix.vecMul_sub, sub_eq_zero, eq_comm]

variable (B N) in
theorem exists_presents_self [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K] (fin : M.Finite) :
    ∃ (n : ℕ) (q : J → Matrix (Fin n) (Fin n) B), Presents (algebraMap B K) M N q := by
  obtain ⟨n, μ, rfl⟩ := fin.fin_embedding
  exact ⟨n, exists_presents (fun ω => monomial (μ ω) 1) (by simp) (Set.forall_mem_range.2 fun ω => ⟨Pi.single ω 1, by simp⟩)⟩

end GaussianVarieties.Transfer
