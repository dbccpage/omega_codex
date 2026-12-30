import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.AttachedRepresentation
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
section
open scoped Classical
open Module LinearMap WeilDeligneTheory.P
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.PrimitiveSumExponent
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {W : Type} [AddCommGroup W] [Module E W] [FiniteDimensional E W]

theorem blk_comm_pow (N : End E V) (R : V →ₗ[E] W) (I : W →ₗ[E] V)
    (hN : ∀ v, I (R (N v)) = N (I (R v))) (j : ℕ) (v : V) : I (R ((N ^ j) v)) = (N ^ j) (I (R v)) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hN]

theorem blk_pow (N : End E V) (R : V →ₗ[E] W) (I : W →ₗ[E] V) (hRI : ∀ u, R (I u) = u)
    (hN : ∀ v, I (R (N v)) = N (I (R v))) (j : ℕ) (u : W) :
    ((R ∘ₗ N ∘ₗ I) ^ j) u = R ((N ^ j) (I u)) := by
  induction j generalizing u with
  | zero => simp [hRI]
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    simp only [LinearMap.comp_apply]
    rw [hN, hRI]

theorem blk_mem_I (N : End E V) (R : V →ₗ[E] W) (I : W →ₗ[E] V) (hRI : ∀ u, R (I u) = u)
    (hN : ∀ v, I (R (N v)) = N (I (R v))) (j : ℕ) {u : W} (hu : u ∈ KerInfRangePow₂ (R ∘ₗ N ∘ₗ I) j) : I u ∈ KerInfRangePow₂ N j := by
  obtain ⟨h1, z, hz⟩ := hu
  have h1' : R (N (I u)) = 0 := h1
  refine ⟨?_, ?_⟩
  · change N (I u) = 0
    have := hN (I u)
    rw [hRI, h1', map_zero] at this
    exact this.symm
  · refine ⟨I z, ?_⟩
    rw [← hz, blk_pow N R I hRI hN, blk_comm_pow N R I hN, hRI]

theorem blk_mem_R (N : End E V) (R : V →ₗ[E] W) (I : W →ₗ[E] V) (hRI : ∀ u, R (I u) = u)
    (hN : ∀ v, I (R (N v)) = N (I (R v))) (j : ℕ) {v : V} (hv : v ∈ KerInfRangePow₂ N j) : R v ∈ KerInfRangePow₂ (R ∘ₗ N ∘ₗ I) j := by
  obtain ⟨h1, z, hz⟩ := hv
  have h1' : N v = 0 := h1
  refine ⟨?_, ?_⟩
  · change R (N (I (R v))) = 0
    rw [← hN, hRI, h1', map_zero]
  · refine ⟨R z, ?_⟩
    rw [blk_pow N R I hRI hN, ← blk_comm_pow N R I hN, hRI, hz]

theorem blk_rel {A N : End E V} (R : V →ₗ[E] W) (I : W →ₗ[E] V) (hRI : ∀ u, R (I u) = u)
    (hA : ∀ v, I (R (A v)) = A (I (R v))) (hN : ∀ v, I (R (N v)) = N (I (R v))) {ν : E}
    (h : A * N = ν • (N * A)) : (R ∘ₗ A ∘ₗ I) * (R ∘ₗ N ∘ₗ I) = ν • ((R ∘ₗ N ∘ₗ I) * (R ∘ₗ A ∘ₗ I)) := by
  ext u
  have e := congrArg (fun f : End E V => R (f (I u))) h
  simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul] at e
  simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearMap.smul_apply, ← hA, ← hN, hRI]
  exact e

theorem trace_ker_inf_range_eq_sum_blocks {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module E (W i)]
    [∀ i, FiniteDimensional E (W i)] (A N : End E V) (R : ∀ i, V →ₗ[E] W i) (I : ∀ i, W i →ₗ[E] V)
    (hRI : ∀ i u, R i (I i u) = u) (hs : ∀ v, ∑ i, I i (R i v) = v)
    (hA : ∀ i v, I i (R i (A v)) = A (I i (R i v))) (hN : ∀ i v, I i (R i (N v)) = N (I i (R i v)))
    {ν : E} (hν : ν ≠ 0) (h : A * N = ν • (N * A)) (j : ℕ) :
    tO A (KerInfRangePow₂ N j) = ∑ i, tO (R i ∘ₗ A ∘ₗ I i) (KerInfRangePow₂ (R i ∘ₗ N ∘ₗ I i) j) := by
  have hp := fun i => exists_proj (KerInfRangePow₂ (R i ∘ₗ N ∘ₗ I i) j)
  choose π h1 h2 using hp
  let P : End E V := ∑ i, I i ∘ₗ π i ∘ₗ R i
  have hP : ∀ v, P v = ∑ i, I i (π i (R i v)) := fun v => by simp [P]
  rw [traceOn_eq_trace_mul_proj (stable_kerInfRangePow h hν j) (π := P) (fun v => by
      rw [hP]; exact Submodule.sum_mem _ fun i _ => blk_mem_I N (R i) (I i) (hRI i) (hN i) j (h1 i _))
    (fun v hv => by
      rw [hP]
      conv_rhs => rw [← hs v]
      exact Finset.sum_congr rfl fun i _ => by rw [h2 i _ (blk_mem_R N (R i) (I i) (hRI i) (hN i) j hv)])]
  have eP : A * P = ∑ i, (A ∘ₗ I i ∘ₗ π i) ∘ₗ R i := by
    ext v; simp [P, Module.End.mul_apply]
  rw [eP, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', traceOn_eq_trace_mul_proj (stable_kerInfRangePow (blk_rel (R i) (I i) (hRI i) (hA i) (hN i) h) hν j) (h1 i) (h2 i)]
  rfl

end RegularReciprocity.PrimitiveSumExponent
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsNilpotent WeilDeligneTheory
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RegularReciprocity.PrimitiveSumExponent
variable {E : Type} [Field E] [CharZero E] {n m : ℕ} {x : Pt}

theorem comm_exp (N : Mat n E) (c : E) (hN : IsNilpotent N) : N * exp (c • N) = exp (c • N) * N :=
  exp_semi (by rw [mul_smul_comm, smul_mul_assoc]) (hN.smul c) (hN.smul c)

theorem algebraicWeilDeligne_monodromy_rel {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V) (w : x.W) :
    WeilDeligneTheory.P.L (r w) * WeilDeligneTheory.P.L V.N = (GaloisComparison.qq x.k x.P : E) ^ deg x.k x.P w • (WeilDeligneTheory.P.L V.N * WeilDeligneTheory.P.L (r w)) := by
  obtain ⟨c, hc⟩ := a.w w
  rw [← WeilDeligneTheory.P.L_mul, ← WeilDeligneTheory.P.L_mul, ← WeilDeligneTheory.P.L_smul, hc, mul_assoc, ← comm_exp V.N c V.nil, ← mul_assoc, V.rel,
    smul_mul_assoc, mul_assoc]

theorem algebraicWeilDeligne_block (hW : T.Weil) {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V)
    {R : Matrix (Fin m) (Fin n) E} {I : Matrix (Fin n) (Fin m) E} (h1 : R * I = 1)
    (h : ∀ g ∈ Gal x.k, I * R * r g = r g * (I * R)) :
    I * R * V.N = V.N * (I * R) ∧ ∃ V₁ : WeilDeligneRep₂ x.k x.P E m, AlgebraicWeilDeligne (fun g => R * r g * I) V₁ ∧ V₁.N = R * V.N * I := by
  have he : I * R * (I * R) = I * R := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h1, Matrix.one_mul]
  obtain ⟨t, N, t1, t2, t3⟩ := a.t
  obtain ⟨σ, u, v, z⟩ := t3 N t1
  have hN : I * R * V.N = V.N * (I * R) := by
    have := comm_of_exp he (V.nil.smul (t σ)) (t2 σ u v ▸ h σ u.2)
    rw [mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ z this
  refine ⟨hN, ?_⟩
  obtain ⟨V₁, b, c⟩ := a.cmp hW h1 h
  refine ⟨V₁, ⟨fun w => (a.w w).imp (b w), t, N, t1, fun σ u v => c σ _ (t2 σ u v), t3⟩, ?_⟩
  have e1 := c σ _ (t2 σ u v)
  rw [t2 σ u v, ← cmp_exp h1 (by rw [mul_smul_comm, smul_mul_assoc, hN]) (V.nil.smul (t σ)),
    Matrix.mul_smul, Matrix.smul_mul] at e1
  have hn : IsNilpotent (R * V.N * I) := V.nil.imp fun j hj => by rw [cmp_pow h1 hN, hj]; simp
  have := exp_inj (V₁.nil.smul (t σ)) (hn.smul (t σ)) e1.symm
  exact smul_right_injective _ z this

theorem L_cmp {d : ℕ} (R : Matrix (Fin d) (Fin n) E) (A : Mat n E) (I : Matrix (Fin n) (Fin d) E) :
    R.mulVecLin ∘ₗ WeilDeligneTheory.P.L A ∘ₗ I.mulVecLin = WeilDeligneTheory.P.L (R * A * I) := by
  ext u : 1
  simp [Matrix.mul_assoc]

theorem pr_eq_sum_blocks {t : ℕ} {d : Fin t → ℕ} (A N : Mat n E) (R : ∀ i, Matrix (Fin (d i)) (Fin n) E)
    (I : ∀ i, Matrix (Fin n) (Fin (d i)) E) (h1 : ∀ i, R i * I i = 1) (hs : ∑ i, I i * R i = 1)
    (hA : ∀ i, I i * R i * A = A * (I i * R i)) (hN : ∀ i, I i * R i * N = N * (I i * R i)) {ν : E} (hν : ν ≠ 0)
    (h : WeilDeligneTheory.P.L A * WeilDeligneTheory.P.L N = ν • (WeilDeligneTheory.P.L N * WeilDeligneTheory.P.L A)) (j : ℕ) :
    WeilDeligneTheory.P.pr (WeilDeligneTheory.P.L A) (WeilDeligneTheory.P.L N) j = ∑ i, WeilDeligneTheory.P.pr (WeilDeligneTheory.P.L (R i * A * I i)) (WeilDeligneTheory.P.L (R i * N * I i)) j := by
  have hRI : ∀ i u, (R i).mulVecLin ((I i).mulVecLin u) = u := fun i u => by
    simp [Matrix.mulVec_mulVec, h1 i]
  have hS : ∀ v, ∑ i, (I i).mulVecLin ((R i).mulVecLin v) = v := fun v => by
    have : (∑ i, I i * R i) *ᵥ v = v := by rw [hs, Matrix.one_mulVec]
    rw [Matrix.sum_mulVec] at this
    simpa [Matrix.mulVec_mulVec] using this
  have cA : ∀ i v, (I i).mulVecLin ((R i).mulVecLin (WeilDeligneTheory.P.L A v)) = WeilDeligneTheory.P.L A ((I i).mulVecLin ((R i).mulVecLin v)) :=
    fun i v => by simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using congrArg (· *ᵥ v) (hA i)
  have cN : ∀ i v, (I i).mulVecLin ((R i).mulVecLin (WeilDeligneTheory.P.L N v)) = WeilDeligneTheory.P.L N ((I i).mulVecLin ((R i).mulVecLin v)) :=
    fun i v => by simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using congrArg (· *ᵥ v) (hN i)
  rw [WeilDeligneTheory.P.pr, trace_ker_inf_range_eq_sum_blocks _ _ (fun i => (R i).mulVecLin) (fun i => (I i).mulVecLin) hRI hS cA cN hν h j,
    trace_ker_inf_range_eq_sum_blocks _ _ (fun i => (R i).mulVecLin) (fun i => (I i).mulVecLin) hRI hS cA cN hν h (j + 1),
    ← Finset.sum_sub_distrib]
  simp only [L_cmp]
  rfl

theorem prim_blk (hW : T.Weil) {t : ℕ} {d : Fin t → ℕ} {r : G → Mat n E} {V : WeilDeligneRep₂ x.k x.P E n} (a : AlgebraicWeilDeligne r V)
    (R : ∀ i, Matrix (Fin (d i)) (Fin n) E) (I : ∀ i, Matrix (Fin n) (Fin (d i)) E) (h1 : ∀ i, R i * I i = 1)
    (hs : ∑ i, I i * R i = 1) (h : ∀ i, ∀ g ∈ Gal x.k, I i * R i * r g = r g * (I i * R i))
    (σ : ∀ i, G → Mat (d i) E) (hσ : ∀ i, ∀ g ∈ Gal x.k, σ i g = R i * r g * I i)
    (hh : ∀ i, IsHom (Gal x.k) (σ i)) (h1' : ∀ i, σ i 1 = 1)
    (Vs : ∀ i, WeilDeligneRep₂ x.k x.P E (d i)) (as : ∀ i, AlgebraicWeilDeligne (σ i) (Vs i)) (j : ℕ) (g : G) :
    V.prim j g = ∑ i, (Vs i).prim j g := by
  by_cases hg : g ∈ x.W
  · have hG : g ∈ Gal x.k := ((hW.le x).2 hg).2
    have B := fun i => algebraicWeilDeligne_block hW a (h1 i) (h i)
    choose hN V₁ a₁ e₁ using B
    have e : ∀ i, (Vs i).prim j g = (V₁ i).prim j g := fun i => by
      have := ((a₁ i).congr hW fun g hg => hσ i g hg).res hW ⟨le_rfl, one_mem _, by simp⟩ (hh i) (h1' i) (as i) j hg
      simpa using this
    rw [Finset.sum_congr rfl fun i _ => e i]
    change V.prim j (⟨g, hg⟩ : x.W) = ∑ i, (V₁ i).prim j (⟨g, hg⟩ : x.W)
    rw [a.pr j ⟨g, hg⟩, pr_eq_sum_blocks _ _ R I h1 hs (fun i => h i g hG) hN (WeilDeligneTheory.P.nu_ne E x _) (algebraicWeilDeligne_monodromy_rel a ⟨g, hg⟩) j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(a₁ i).pr j ⟨g, hg⟩, e₁ i]
  · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]

end RegularReciprocity.PrimitiveSumExponent
end
end
section
open scoped Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity.PrimitiveSumExponent
variable {K : Type} [Field K] {n t : ℕ} {d : Fin t → ℕ}

def projectionMatrix (e : (Fin n → K) ≃ₗ[K] ∀ i, Fin (d i) → K) (i : Fin t) : Matrix (Fin (d i)) (Fin n) K :=
  LinearMap.toMatrix' ((LinearMap.proj i : (∀ i, Fin (d i) → K) →ₗ[K] _) ∘ₗ e.toLinearMap)
def inclusionMatrix₂ (e : (Fin n → K) ≃ₗ[K] ∀ i, Fin (d i) → K) (i : Fin t) : Matrix (Fin n) (Fin (d i)) K :=
  LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ LinearMap.single K (fun i => Fin (d i) → K) i)

variable (e : (Fin n → K) ≃ₗ[K] ∀ i, Fin (d i) → K)

theorem rmat_mulVec_eq_component (i) (v : Fin n → K) : projectionMatrix e i *ᵥ v = e v i := by
  simp [projectionMatrix, LinearMap.toMatrix'_mulVec]
theorem imat_mulVec_eq_symm_single (i) (u : Fin (d i) → K) : inclusionMatrix₂ e i *ᵥ u = e.symm (Pi.single i u) := by
  simp [inclusionMatrix₂, LinearMap.toMatrix'_mulVec]

theorem mat_ext {a b : ℕ} {M M' : Matrix (Fin a) (Fin b) K} (h : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simp [Matrix.toLin'_apply, h])

theorem rmat_mul_imat (i) : projectionMatrix e i * inclusionMatrix₂ e i = 1 :=
  mat_ext fun u => by rw [← Matrix.mulVec_mulVec, imat_mulVec_eq_symm_single, rmat_mulVec_eq_component, e.apply_symm_apply]; simp

theorem sum_imat_mul_rmat : ∑ i, inclusionMatrix₂ e i * projectionMatrix e i = 1 :=
  mat_ext fun v => by
    rw [Matrix.sum_mulVec, Matrix.one_mulVec]
    simp only [← Matrix.mulVec_mulVec, rmat_mulVec_eq_component, imat_mulVec_eq_symm_single]
    rw [← map_sum, Finset.univ_sum_single, e.symm_apply_apply]

variable {A : Matrix (Fin n) (Fin n) K} {B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K}

theorem rmat_mul_eq_block_mul_rmat (hA : ∀ v i, e (A *ᵥ v) i = B i *ᵥ e v i) (i) : projectionMatrix e i * A = B i * projectionMatrix e i :=
  mat_ext fun v => by simp only [← Matrix.mulVec_mulVec, rmat_mulVec_eq_component, hA]

theorem mul_imat_eq_imat_mul_block (hA : ∀ v i, e (A *ᵥ v) i = B i *ᵥ e v i) (i) : A * inclusionMatrix₂ e i = inclusionMatrix₂ e i * B i :=
  mat_ext fun u => by
    simp only [← Matrix.mulVec_mulVec, imat_mulVec_eq_symm_single]
    apply e.injective
    funext k
    rw [hA, e.apply_symm_apply, e.apply_symm_apply]
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]

theorem blk_comm (hA : ∀ v i, e (A *ᵥ v) i = B i *ᵥ e v i) (i) :
    inclusionMatrix₂ e i * projectionMatrix e i * A = A * (inclusionMatrix₂ e i * projectionMatrix e i) := by
  rw [Matrix.mul_assoc, rmat_mul_eq_block_mul_rmat e hA, ← Matrix.mul_assoc, ← mul_imat_eq_imat_mul_block e hA, Matrix.mul_assoc]

theorem blk_eq (hA : ∀ v i, e (A *ᵥ v) i = B i *ᵥ e v i) (i) : projectionMatrix e i * A * inclusionMatrix₂ e i = B i := by
  rw [rmat_mul_eq_block_mul_rmat e hA, Matrix.mul_assoc, rmat_mul_imat, Matrix.mul_one]

end RegularReciprocity.PrimitiveSumExponent
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RegularReciprocity.PrimitiveSumExponent

theorem gen_hom {l m : ℕ} [Fact l.Prime] {H : Subgroup G} {τ : Rep m (Ol l)} (h : IsHom H τ) :
    ∀ a ∈ H, ∀ b ∈ H, (gen τ (a * b)).val = (gen τ a).val * (gen τ b).val := fun a ha b hb => by
  simp [gen, h a ha b hb]

theorem gen_one {l m : ℕ} [Fact l.Prime] {H : Subgroup G} {τ : Rep m (Ol l)} (h : IsHom H τ) :
    (gen τ 1).val = 1 := by
  have : τ 1 = 1 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  simp [gen, this]

theorem algebraicWeilDeligne_of_isRep (hG : T.GrothendieckMonodromyTheorem) {l m : ℕ} [Fact l.Prime] {y : Pt} {τ : Rep m (Ol l)} (h : IsRep (Gal y.k) τ)
    (hl : (l : Zb) ∉ y.P) : AlgebraicWeilDeligne (fun g => (gen τ g).val) (wd y.k y.P fun g => (gen τ g).val) :=
  IsAttachedWeilDeligne.awd (Classical.epsilon_spec (hG l m y _ hl (fun a ha b hb => gen_hom h.1 a ha.2 b hb.2) (gen_one h.1)
    (h.2.mono fun _ hg => hg.2)).1)

theorem matrix_map_mul_mul₂ {a b c : ℕ} {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (M : Matrix (Fin a) (Fin b) (Ql l))
    (M' : Matrix (Fin b) (Fin b) (Ql l)) (M'' : Matrix (Fin b) (Fin c) (Ql l)) :
    (M * M' * M'').map ι.toRingHom = M.map ι.toRingHom * M'.map ι.toRingHom * M''.map ι.toRingHom := by
  rw [Matrix.map_mul, Matrix.map_mul]

theorem primSum' (hW : T.Weil) (hG : T.GrothendieckMonodromyTheorem) (l n : ℕ) [Fact l.Prime] (y : Pt) (ι : Ql l ≃+* ℂ)
    (ρ : Rep n (Ol l)) (t : ℕ) (d : Fin t → ℕ) (σ : ∀ i, Rep (d i) (Ol l)) (hr : IsRep (Gal y.k) ρ)
    (hσ : ∀ i, IsRep (Gal y.k) (σ i)) (hl : (l : Zb) ∉ y.P)
    (hs : RegularReciprocity.IsSum (Gal y.k) (gen ρ) (fun i => gen (σ i))) (j : ℕ) :
    ((wd y.k y.P fun g => (gen ρ g).val).map ι.toRingHom).prim j =
      ∑ i, ((wd y.k y.P fun g => (gen (σ i) g).val).map ι.toRingHom).prim j := by
  obtain ⟨e, he⟩ := hs
  let f := ι.toRingHom
  have a := (algebraicWeilDeligne_of_isRep hG hr hl).map f
  funext g
  rw [Finset.sum_apply]
  refine prim_blk hW a (fun i => (projectionMatrix e i).map f) (fun i => (inclusionMatrix₂ e i).map f) (fun i => ?_) ?_ (fun i g hg => ?_)
    (fun i g => ((gen (σ i) g).val).map f) (fun i g hg => ?_) (fun i a ha b hb => ?_) (fun i => ?_)
    (fun i => _) (fun i => (algebraicWeilDeligne_of_isRep hG (hσ i) hl).map f) j g
  · rw [← Matrix.map_mul, rmat_mul_imat, Matrix.map_one _ f.map_zero f.map_one]
  · have : ∀ i, (inclusionMatrix₂ e i).map f * (projectionMatrix e i).map f = f.mapMatrix (inclusionMatrix₂ e i * projectionMatrix e i) := fun i => by
      rw [RingHom.mapMatrix_apply, Matrix.map_mul]
    simp only [this]
    rw [← map_sum, sum_imat_mul_rmat, map_one]
  · have := blk_comm e (he g hg) i
    have := congrArg (fun M => M.map f) this
    simpa only [Matrix.map_mul] using this
  · have := blk_eq e (he g hg) i
    rw [← this, matrix_map_mul_mul₂]
  · show ((gen (σ i) (a * b)).val).map f = ((gen (σ i) a).val).map f * ((gen (σ i) b).val).map f
    rw [gen_hom (hσ i).1 a ha b hb, Matrix.map_mul]
  · show ((gen (σ i) 1).val).map f = 1
    rw [gen_one (hσ i).1, Matrix.map_one _ f.map_zero f.map_one]

end RegularReciprocity.PrimitiveSumExponent
end
end
section
open scoped TensorProduct Matrix
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.WeilGroupConjugation

section gen
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {n : ℕ}

theorem map_alg_mul (f : A →ₐ[K] A) (M : Matrix (Fin n) (Fin n) K) (W : Matrix (Fin n) (Fin n) A) :
    (M.map (algebraMap K A) * W).map f = M.map (algebraMap K A) * W.map f := by
  ext a b
  simp [Matrix.mul_apply, map_sum, map_mul, AlgHom.commutes]

theorem map_alg_mul_lin (L : A →ₗ[K] A) (M : Matrix (Fin n) (Fin n) K) (W : Matrix (Fin n) (Fin n) A) :
    (M.map (algebraMap K A) * W).map L = M.map (algebraMap K A) * W.map L := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← Algebra.smul_def, map_smul]

theorem map_alg_mul_iter (f : A →ₐ[K] A) (M : Matrix (Fin n) (Fin n) K) (W : Matrix (Fin n) (Fin n) A) (b : ℕ) :
    (M.map (algebraMap K A) * W).map (⇑f)^[b] = M.map (algebraMap K A) * W.map (⇑f)^[b] := by
  induction b generalizing W with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ, ← Matrix.map_map, map_alg_mul, ih, Matrix.map_map]

end gen

open PadicHodge in
theorem isWeilDeligne_conj {p n : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {ρ ρ' : LRep p n}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)} (X : GL (Fin n) (Qp p))
    (hX : ∀ g ∈ H, ρ' g = X⁻¹ * ρ g * X) (h : IsWeilDeligneRepOf H ρ r N) : IsWeilDeligneRepOf H ρ' r N := by
  obtain ⟨⟨hop, hmul, hcont⟩, H', W, hH'o, hH'le, hinv, hN, hφ⟩ := h
  let Y : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p) :=
    Units.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)).mapMatrix.toMonoidHom X⁻¹
  have hY : Y.val = (X⁻¹).val.map (algebraMap _ _) := rfl
  have key : ∀ g ∈ H, act σS ρ' g (Y * W).val = (X⁻¹).val.map (algebraMap _ _) * act σS ρ g W.val := by
    intro g hg
    unfold act
    rw [hX g hg, show (Y * W).val = Y.val * W.val from rfl, hY, map_alg_mul (algClosureTensorMap (σS g))]
    calc (X⁻¹ * ρ g * X).val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) *
          ((X⁻¹).val.map (algebraMap _ _) * W.val.map (algClosureTensorMap (σS g)))
        = ((X⁻¹ * ρ g * X) * X⁻¹).val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) * W.val.map (algClosureTensorMap (σS g)) := by
          rw [← Matrix.mul_assoc, ← Matrix.map_mul, ← Units.val_mul]
      _ = (X⁻¹ * ρ g).val.map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) * W.val.map (algClosureTensorMap (σS g)) := by
          rw [mul_inv_cancel_right]
      _ = _ := by rw [Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]
  refine ⟨⟨hop, fun a ha b hb => ?_, ?_⟩, H', Y * W, hH'o, hH'le, fun g hg => ?_, ?_, fun g hg a b hd => ?_⟩
  · rw [hX _ (H.mul_mem ha hb), hX a ha, hX b hb, hmul a ha b hb]
    group
  · refine (((continuousOn_const (c := (X⁻¹).val)).mul hcont).mul (continuousOn_const (c := X.val))).congr
      fun g hg => ?_
    simp only [hX g hg, Units.val_mul]
    rfl
  · rw [key g (hH'le hg), hinv g hg, Units.val_mul, hY]
  · rw [Units.val_mul, hY, map_alg_mul_lin, hN, Matrix.mul_assoc]
  · rw [key g hg, map_alg_mul_iter, hφ g hg a b hd, Units.val_mul, hY, map_alg_mul_iter, Matrix.mul_assoc]

end RegularReciprocity.WeilGroupConjugation
end
end
