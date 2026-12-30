import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
section
open scoped Classical
open Module LinearMap WeilDeligneTheory.P
noncomputable section
namespace WeilDeligneDictionary.BlockPermutationTrace
variable {E V W I : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W] [Fintype I]

theorem exists_eqv (J : I → W →ₗ[E] V) (hd : finrank E V = Fintype.card I * finrank E W)
    (hs : ⨆ p, LinearMap.range (J p) = ⊤) :
    ∃ e : (I → W) ≃ₗ[E] V, ∀ a, e a = ∑ p, J p (a p) := by
  let F : (I → W) →ₗ[E] V := ∑ p, J p ∘ₗ LinearMap.proj p
  have hF : ∀ a, F a = ∑ p, J p (a p) := fun a => by simp [F, LinearMap.sum_apply]
  have h1 : Function.Surjective F := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs]
    refine iSup_le fun p => ?_
    rintro _ ⟨w, rfl⟩
    refine ⟨Pi.single p w, ?_⟩
    rw [hF, Finset.sum_eq_single p]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  have h2 : finrank E (I → W) = finrank E V := by
    rw [hd, Module.finrank_pi_fintype]; simp
  exact ⟨LinearEquiv.ofBijective F
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).2 h1, h1⟩, hF⟩

theorem traceOn_eq_sum_fixed_blocks (J : I → W →ₗ[E] V) (hd : finrank E V = Fintype.card I * finrank E W)
    (hs : ⨆ p, LinearMap.range (J p) = ⊤) (N A : End E V) (M B : I → End E W) (c : I → E)
    (σ : I → I) (hc : ∀ p, c p ≠ 0) (hN : ∀ p w, N (J p w) = c p • J p (M p w))
    (hA : ∀ p w, A (J p w) = J (σ p) (B p w)) (j : ℕ) (sA : IsStableUnderEnd A (KerInfRangePow₂ N j))
    (sB : ∀ p, σ p = p → IsStableUnderEnd (B p) (KerInfRangePow₂ (M p) j)) :
    tO A (KerInfRangePow₂ N j) = ∑ p, if σ p = p then tO (B p) (KerInfRangePow₂ (M p) j) else 0 := by
  obtain ⟨e, he⟩ := exists_eqv J hd hs
  have h1 : ∀ a, N (e a) = e fun p => c p • M p (a p) := fun a => by
    simp only [he, map_sum, hN, map_smul]
  have h2 : ∀ (k : ℕ) a, (N ^ k) (e a) = e fun p => c p ^ k • (M p ^ k) (a p) := fun k => by
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [pow_succ', End.mul_apply, ih, h1]
      congr 1; funext p
      rw [pow_succ' (M p), End.mul_apply, map_smul, smul_smul, pow_succ']
  have h3 : ∀ a, e a ∈ KerInfRangePow₂ N j ↔ ∀ p, a p ∈ KerInfRangePow₂ (M p) j := fun a => by
    constructor
    · rintro ⟨k1, v, k2⟩ p
      obtain ⟨b, rfl⟩ := e.surjective v
      have k1' : N (e a) = 0 := k1
      rw [h1, e.map_eq_zero_iff] at k1'
      rw [h2] at k2
      refine ⟨(smul_eq_zero_iff_right (hc p)).1 (congrFun k1' p), c p ^ j • b p, ?_⟩
      rw [map_smul]; exact congrFun (e.injective k2) p
    · intro h
      choose b hb using fun p => (h p).2
      refine ⟨?_, e fun p => (c p ^ j)⁻¹ • b p, ?_⟩
      · show N (e a) = 0
        rw [h1, e.map_eq_zero_iff]
        funext p
        have : M p (a p) = 0 := (h p).1
        simp [this]
      · rw [h2]; congr 1; funext p
        rw [map_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (hc p)), one_smul, hb]
  choose π p1 p2 using fun p => exists_proj (KerInfRangePow₂ (M p) j)
  have h4 : ∀ q w, e.symm (J q w) = Pi.single q w := fun q w => by
    rw [e.symm_apply_eq, he, Finset.sum_eq_single q]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  let Q : End E V := ∑ p, (J p ∘ₗ π p) ∘ₗ (LinearMap.proj p ∘ₗ e.symm.toLinearMap)
  have hQ : ∀ a, Q (e a) = e fun p => π p (a p) := fun a => by
    rw [he fun p => π p (a p)]
    simp [Q, LinearMap.sum_apply]
  rw [traceOn_eq_trace_mul_proj (π := Q) sA, Finset.mul_sum, map_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [End.mul_eq_comp, ← LinearMap.comp_assoc, trace_comp_comm']
    split_ifs with h
    · rw [traceOn_eq_trace_mul_proj (sB p h) (p1 p) (p2 p)]
      congr 1; ext w
      simp [hA, h4, h]
    · rw [← map_zero (trace E W)]
      congr 1; ext w
      simp [hA, h4, Pi.single_eq_of_ne (Ne.symm h)]
  · intro v
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [hQ, h3]; exact fun p => p1 p _
  · intro v hv
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [hQ]; congr 1; funext p
    exact p2 p _ ((h3 a).1 hv p)

theorem pr_eq_sum_fixed_blocks (J : I → W →ₗ[E] V) (hd : finrank E V = Fintype.card I * finrank E W)
    (hs : ⨆ p, LinearMap.range (J p) = ⊤) (N A : End E V) (M B : I → End E W) (c : I → E)
    (σ : I → I) (hc : ∀ p, c p ≠ 0) (hN : ∀ p w, N (J p w) = c p • J p (M p w))
    (hA : ∀ p w, A (J p w) = J (σ p) (B p w)) (sA : ∀ j, IsStableUnderEnd A (KerInfRangePow₂ N j))
    (sB : ∀ j p, σ p = p → IsStableUnderEnd (B p) (KerInfRangePow₂ (M p) j)) (j : ℕ) :
    pr A N j = ∑ p, if σ p = p then pr (B p) (M p) j else 0 := by
  rw [pr, traceOn_eq_sum_fixed_blocks J hd hs N A M B c σ hc hN hA j (sA _) (sB _),
    traceOn_eq_sum_fixed_blocks J hd hs N A M B c σ hc hN hA (j + 1) (sA _) (sB _), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · rfl
  · simp
end WeilDeligneDictionary.BlockPermutationTrace
end
end
section
open scoped Classical Matrix
open Module WeilDeligneTheory WeilDeligneTheory.P CharactersWithLocalConditions
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.BlockPermutationTrace
variable {x y : Pt} {s : G} {m n : ℕ}

def uu (h : Ov x y s) {T : Type} {r : T → G} (hr : Reps (WW x.k y.P) y.W r) (t : T) : x.W :=
  ⟨s⁻¹ * r t * s, (h.memW weil).1 (hr.mem t)⟩

theorem step (h : Ov x y s) {T : Type} {r : T → G} (hr : Reps (WW x.k y.P) y.W r)
    {V : WeilDeligneRep₂ y.k y.P ℂ m} {U : WeilDeligneRep₂ x.k x.P ℂ n} {j : Matrix (Fin n) (Fin m) ℂ} (hj : IsWeilDeligneIntertwiner x y s V U j)
    (w : x.W) : ∃ (τ : T) (b : y.W), (b : G) = (r τ)⁻¹ * (s * w * s⁻¹) ∧
      U.ρ w * j = U.ρ (uu h hr τ) * j * V.ρ b := by
  obtain ⟨τ, hτ⟩ := hr.ex (s * w * s⁻¹) ((h.memW weil).2 (by simp [mul_assoc]))
  refine ⟨τ, ⟨_, hτ⟩, rfl, ?_⟩
  rw [Matrix.mul_assoc, ← hj.2 ⟨_, hτ⟩ ((uu h hr τ)⁻¹ * w) (by simp [uu, mul_assoc]),
    ← Matrix.mul_assoc, ← map_mul, mul_inv_cancel_left]

theorem prim_ind {ι : Type} [Fintype ι] {y : ι → Pt} {s : ι → G} {V : ∀ i, WeilDeligneRep₂ (y i).k (y i).P ℂ m}
    {U : WeilDeligneRep₂ x.k x.P ℂ n} {j : ι → Matrix (Fin n) (Fin m) ℂ} (h : ∀ i, Ov x (y i) (s i))
    (hj : ∀ i, IsWeilDeligneIntertwiner x (y i) (s i) (V i) U (j i)) {T : ι → Type} [∀ i, Fintype (T i)] {r : ∀ i, T i → G}
    (hr : ∀ i, Reps (WW x.k (y i).P) (y i).W (r i))
    (hn : n = ∑ i, (y i).W.relIndex (WW x.k (y i).P) * m)
    (hs : ⨆ i, ⨆ w, LinearMap.range (U.ρ w * j i).mulVecLin = ⊤) (k : ℕ) (g : G) :
    U.prim k g = ∑ i, ∑ t, (V i).prim k (((s i)⁻¹ * r i t)⁻¹ * g * ((s i)⁻¹ * r i t)) := by
  by_cases hg : g ∈ x.W
  swap
  · rw [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]
    refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ => subgroupExtendByZero_of_not_mem _ fun e => hg ?_).symm
    have := ((h i).memW weil).1 (mul_mem (mul_mem ((hr i).mem t) ((h i).leW weil e)) (inv_mem ((hr i).mem t)))
    simpa [mul_assoc] using this
  lift g to x.W using hg
  choose τ b hb1 hb2 using fun p : Σ i, T i =>
    step (h p.1) (hr p.1) (hj p.1) (g * uu (h p.1) (hr p.1) p.2)
  have hb3 : ∀ p : Σ i, T i, (b p : G) = ((s p.1)⁻¹ * r p.1 (τ p))⁻¹ * g * ((s p.1)⁻¹ * r p.1 p.2) :=
    fun p => by rw [hb1]; simp [uu, mul_assoc]
  have key := pr_eq_sum_fixed_blocks (E := ℂ) (I := Σ i, T i)
    (fun p => (U.ρ (uu (h p.1) (hr p.1) p.2) * j p.1).mulVecLin)
    (by simp [hn, ← (hr _).card, Finset.sum_mul]) ?_ (L U.N) (L (U.ρ g)) (fun p => L (V p.1).N)
    (fun p => L ((V p.1).ρ (b p)))
    (fun p => ((GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P (uu (h p.1) (hr p.1) p.2))⁻¹)
    (fun p => ⟨p.1, τ p⟩) (fun p => inv_ne_zero (nu_ne ℂ x _)) ?_ ?_
    (stable_kerInfRangePow (rel U g) (nu_ne ℂ x _)) (fun k p _ => stable_kerInfRangePow (rel (V p.1) _) (nu_ne ℂ (y p.1) _) k) k
  · rw [prim_eq, key, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases e : τ ⟨i, t⟩ = t
    · rw [if_pos (by simp [e]), ← prim_eq, hb3, e]
    · rw [if_neg (by simpa using e)]
      refine (subgroupExtendByZero_of_not_mem _ fun e' => e ((hr i).inj _ _ ?_)).symm
      have := mul_mem (b ⟨i, t⟩).2 (inv_mem e')
      rw [hb3] at this
      simpa [mul_assoc] using this
  · rw [eq_top_iff, ← hs]
    refine iSup_le fun i => iSup_le fun w => ?_
    obtain ⟨t, c, -, hc⟩ := step (h i) (hr i) (hj i) w
    refine le_iSup_of_le (⟨i, t⟩ : Σ i, T i) ?_
    rw [hc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · intro p w
    have h1 := congrArg (· * j p.1) (U.rel (uu (h p.1) (hr p.1) p.2))
    simp only [Matrix.mul_assoc, (hj p.1).1, Matrix.smul_mul] at h1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ (nu_ne ℂ x _), one_smul]
  · intro p w
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [← hb2, map_mul, Matrix.mul_assoc]
end WeilDeligneDictionary.BlockPermutationTrace

namespace WeilDeligneDictionary
theorem indPar : IndPar := by
  intro x ι _ y s m n V U j h hn hs
  choose T hT r hr using fun i => (h i).1.reps weil
  refine Z_inj weil x ?_
  funext t g
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, Z_par U (Nat.le_add_right n m)]
  simp only [BlockPermutationTrace.prim_ind (fun i => (h i).1) (fun i => (h i).2) hr hn hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (Z_ind weil (h i).1 (hr i) (V i).par t g).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Z_par (V i) (Nat.le_add_left m n)]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases e : ((s i)⁻¹ * r i τ)⁻¹ * g * ((s i)⁻¹ * r i τ) ∈ (y i).W
  · rw [(h i).1.nrm weil _ e, ← nrm_conj weil _
      ((weil.le x).2 (((h i).1.memW weil).1 ((hr i).mem τ))) g]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  · rw [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ e]; simp
end WeilDeligneDictionary
end
end
section
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneInductionTransport
variable {x : LF} {m n : ℕ}

theorem flat_rho_weilIso_eq {n : ℕ} (M : LocalFieldModel x) (V : WD x n) (w : x.W) : (M.fl V).ρ (M.θ w) = V.ρ w := by
  simp [LocalFieldModel.fl]

theorem flat_monodromy {n : ℕ} (M : LocalFieldModel x) (V : WD x n) : (M.fl V).N = V.N := rfl

theorem iSup_range_flat (M : LocalFieldModel x) (U : WD x n) (j : Matrix (Fin n) (Fin m) ℂ) :
    ⨆ w, LinearMap.range ((M.fl U).ρ w * j).mulVecLin = ⨆ w, LinearMap.range (U.ρ w * j).mulVecLin := by
  refine (Equiv.iSup_congr M.θ.toEquiv fun w => ?_).symm
  change LinearMap.range ((M.fl U).ρ (M.θ w) * j).mulVecLin = _
  rw [flat_rho_weilIso_eq]

theorem wmap_of_intertwines {y : LF} {e : Ext x y} {M : LocalFieldModel x} {M' : LocalFieldModel y} {s : CharactersWithLocalConditions.G}
    (h : ∀ w' w, e.Im w' w ↔ (M'.θ w' : CharactersWithLocalConditions.G) = s * M.θ w * s⁻¹) {V : WD y m} {U : WD x n}
    {j : Matrix (Fin n) (Fin m) ℂ} (h1 : U.N * j = j * V.N)
    (h2 : ∀ w' w, e.Im w' w → U.ρ w * j = j * V.ρ w') : IsWeilDeligneIntertwiner M.pt M'.pt s (M'.fl V) (M.fl U) j := by
  refine ⟨h1, fun w' w hw => ?_⟩
  obtain ⟨a, rfl⟩ := M'.θ.surjective w'
  obtain ⟨b, rfl⟩ := M.θ.surjective w
  rw [flat_rho_weilIso_eq, flat_rho_weilIso_eq]
  exact h2 a b ((h a b).2 hw)

theorem intertwines_of_wmap {y : LF} {e : Ext x y} {M : LocalFieldModel x} {M' : LocalFieldModel y} {s : CharactersWithLocalConditions.G}
    (h : ∀ w' w, e.Im w' w ↔ (M'.θ w' : CharactersWithLocalConditions.G) = s * M.θ w * s⁻¹) {V : WD y m} {U : WD x n}
    {j : Matrix (Fin n) (Fin m) ℂ} (hj : IsWeilDeligneIntertwiner M.pt M'.pt s (M'.fl V) (M.fl U) j) :
    U.N * j = j * V.N ∧ ∀ w' w, e.Im w' w → U.ρ w * j = j * V.ρ w' := by
  refine ⟨hj.1, fun w' w hw => ?_⟩
  have := hj.2 (M'.θ w') (M.θ w) ((h w' w).1 hw)
  rwa [flat_rho_weilIso_eq, flat_rho_weilIso_eq] at this

theorem span_mul {T : Type} {a b : ℕ} (A : Matrix (Fin n) (Fin a) ℂ)
    (B : T → Matrix (Fin a) (Fin b) ℂ) :
    ⨆ w, LinearMap.range (A * B w).mulVecLin =
      (⨆ w, LinearMap.range (B w).mulVecLin).map A.mulVecLin := by
  rw [Submodule.map_iSup]
  refine iSup_congr fun w => ?_
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem parameterDim_sum {l : SymmetricPowerDeduction.Loc} {ι : Type} (S : Finset ι) (f : ι → l.Par) :
    parameterDim (∑ i ∈ S, f i) = ∑ i ∈ S, parameterDim (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, parameterDim_add, ih]

theorem fwd (hO : ModelExtensionCompat) (hP : IndPar) (M : LocalFieldModel x) {ι : Type} [Fintype ι] {y : ι → LF}
    {e : ∀ i, Ext x (y i)} {M' : ∀ i, LocalFieldModel (y i)} {s : ι → CharactersWithLocalConditions.G}
    (hov : ∀ i, ModelLiesOver (e i) M (M' i) (s i)) {V : ∀ i, WD (y i) m} {U : WD x n}
    (h : WD.IsInd e V U) : M.par U = ∑ i, AutomorphicRepresentationsGL.indP M.pt (M' i).pt (s i) ((M' i).par (V i)) := by
  obtain ⟨hn, j, hs, hj⟩ := h
  refine hP M.pt ι (fun i => (M' i).pt) s m n (fun i => (M' i).fl (V i)) (M.fl U) j
    (fun i => ⟨(hO _ _ _ _ _ _ (hov i)).1, wmap_of_intertwines (hO _ _ _ _ _ _ (hov i)).2.2 (hj i).1 (hj i).2⟩) ?_ ?_
  · rw [hn]
    exact Finset.sum_congr rfl fun i _ => by rw [(hO _ _ _ _ _ _ (hov i)).2.1]
  · simp only [iSup_range_flat]
    exact hs

theorem bwd (hF : Flat) (hI : LocalCorrespondence.WeilDeligneParameterBijection) (hS : LocalCorrespondence.PSum) (hO : ModelExtensionCompat) (hE : InducedWeilDeligneExistence) (hP : IndPar)
    (M : LocalFieldModel x) {ι : Type} [Fintype ι] {y : ι → LF}
    {e : ∀ i, Ext x (y i)} {M' : ∀ i, LocalFieldModel (y i)} {s : ι → CharactersWithLocalConditions.G}
    (hov : ∀ i, ModelLiesOver (e i) M (M' i) (s i)) {V : ∀ i, WD (y i) m} {U : WD x n}
    (h : M.par U = ∑ i, AutomorphicRepresentationsGL.indP M.pt (M' i).pt (s i) ((M' i).par (V i))) : WD.IsInd e V U := by
  have hdeg : ∀ i, (M' i).pt.W.relIndex (WeilDeligneTheory.WW M.pt.k (M' i).pt.P) = (e i).deg :=
    fun i => (hO _ _ _ _ _ _ (hov i)).2.1.symm
  have key := fun i => hE M.pt (M' i).pt (s i) m ((M' i).fl (V i)) (hO _ _ _ _ _ _ (hov i)).1
    (((hF (y i) (M' i)).2 m).1 (V i)).1
  choose U' j' hfss hw hsp using key
  have hlift := fun i => ((hF x M).2 _).2 (U' i) (hfss i)
  choose Ui hUi using hlift
  have hw' : ∀ i, IsWeilDeligneIntertwiner M.pt (M' i).pt (s i) ((M' i).fl (V i)) (M.fl (Ui i)) (j' i) :=
    fun i => by rw [hUi]; exact hw i
  have hsp' : ∀ i, ⨆ w, LinearMap.range ((Ui i).ρ w * j' i).mulVecLin = ⊤ := fun i => by
    rw [← iSup_range_flat M, hUi]; exact hsp i
  have hmap := fun i => intertwines_of_wmap (hO _ _ _ _ _ _ (hov i)).2.2 (hw' i)
  have hdim : ∀ i, parameterDim (M.par (Ui i)) = (M' i).pt.W.relIndex (WeilDeligneTheory.WW M.pt.k (M' i).pt.P) * m :=
    fun i => (((hF x M).2 _).1 (Ui i)).2.1
  obtain ⟨U0, hU0⟩ := (hI x M (∑ i, (M' i).pt.W.relIndex (WeilDeligneTheory.WW M.pt.k (M' i).pt.P) * m)).2
    (∑ i, M.par (Ui i)) (by rw [parameterDim_sum]; exact Finset.sum_congr rfl fun i _ => hdim i)
  obtain ⟨-, J, hJs, hJ⟩ := (hS x M ι _ Ui (fun _ => 0) _ U0).2 (by simp [shift_zero, hU0])
  have hJ2 : ∀ i w, U0.ρ w * J i = J i * (Ui i).ρ w := fun i w => by
    have := (hJ i).2 w
    simpa [nrm] using this
  have ind0 : WD.IsInd e V U0 := by
    refine ⟨Finset.sum_congr rfl fun i _ => by rw [hdeg], fun i => J i * j' i, ?_, fun i => ⟨?_, ?_⟩⟩
    · have : ∀ i, ⨆ w, LinearMap.range (U0.ρ w * (J i * j' i)).mulVecLin =
          LinearMap.range (J i).mulVecLin := fun i => by
        have e1 : ∀ w, U0.ρ w * (J i * j' i) = J i * ((Ui i).ρ w * j' i) := fun w => by
          rw [← Matrix.mul_assoc, hJ2, Matrix.mul_assoc]
        simp only [e1]
        rw [span_mul, hsp', Submodule.map_top]
      simp only [this]
      exact hJs
    · rw [← Matrix.mul_assoc, (hJ i).1, Matrix.mul_assoc, (hmap i).1, Matrix.mul_assoc]
    · intro w' w hi
      rw [← Matrix.mul_assoc, hJ2, Matrix.mul_assoc, (hmap i).2 w' w hi, Matrix.mul_assoc]
  have par0 := fwd hO hP M hov ind0
  have hn : n = ∑ i, (M' i).pt.W.relIndex (WeilDeligneTheory.WW M.pt.k (M' i).pt.P) * m := by
    have a := (((hF x M).2 _).1 U).2.1
    have b := (((hF x M).2 _).1 U0).2.1
    rw [← a, h, ← par0, b]
  subst hn
  obtain ⟨X, hX1, hX2⟩ := ((hI x M _).1 U0 U).2 (par0.trans h.symm)
  obtain ⟨hn0, j, hs, hj⟩ := ind0
  refine ⟨hn0, fun i => X.val * j i, ?_, fun i => ⟨?_, ?_⟩⟩
  · have e1 : ∀ i w, U.ρ w * (X.val * j i) = X.val * (U0.ρ w * j i) := fun i w => by
      rw [← Matrix.mul_assoc, hX2, Matrix.mul_assoc]
    simp only [e1]
    simp only [span_mul (T := x.W)]
    rw [← Submodule.map_iSup, hs, Submodule.map_top]
    exact LinearMap.range_eq_top.2 (Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (by
      exact (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit)))
  · rw [← Matrix.mul_assoc, hX1, Matrix.mul_assoc, (hj i).1, Matrix.mul_assoc]
  · intro w' w hi
    rw [← Matrix.mul_assoc, hX2, Matrix.mul_assoc, (hj i).2 w' w hi, Matrix.mul_assoc]

end WeilDeligneDictionary.WeilDeligneInductionTransport
namespace WeilDeligneDictionary
theorem pInd (hF : Flat) (hI : LocalCorrespondence.WeilDeligneParameterBijection) (hS : LocalCorrespondence.PSum) (hO : ModelExtensionCompat) (hE : InducedWeilDeligneExistence) (hP : IndPar) : LocalCorrespondence.ParameterInductionCompat :=
  fun _ M _ _ _ _ _ _ hov _ _ _ _ => ⟨WeilDeligneInductionTransport.fwd hO hP M hov, WeilDeligneInductionTransport.bwd hF hI hS hO hE hP M hov⟩
end WeilDeligneDictionary
end
end
section
open NumberField LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions Polynomial Filter Topology
open scoped Pointwise
noncomputable section
namespace WeilDeligneDictionary.ExtensionDegreeIndex

theorem spectralValue_lt_one_iff_coeff {R : Type} [NormedField R] (p : R[X]) :
    spectralValue p < 1 ↔ ∀ n < p.natDegree, ‖p.coeff n‖ < 1 := by
  rw [spectralValue, iSup, Set.Finite.csSup_lt_iff (spectralValueTerms_finite_range p)
    (Set.range_nonempty (spectralValueTerms p)), Set.forall_mem_range]
  refine forall_congr' fun n => ?_
  by_cases hn : n < p.natDegree
  · have h0 : (0 : ℝ) < 1 / (p.natDegree - n : ℝ) := by
      have : (n : ℝ) < p.natDegree := by exact_mod_cast hn
      exact one_div_pos.2 (sub_pos.2 this)
    rw [spectralValueTerms_of_lt_natDegree _ hn, Real.rpow_lt_one_iff' (norm_nonneg _) h0]
    simp [hn]
  · rw [spectralValueTerms_of_natDegree_le _ (not_lt.1 hn)]
    simp [hn]

theorem cont_lt {K L : Type} [NormedField K] [NormedField L] (f : K →+* L) (hf : Continuous f) {a : K}
    (h : ‖a‖ < 1) : ‖f a‖ < 1 := by
  have h1 := (hf.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
  rw [map_zero] at h1
  refine tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (h1.congr fun n => ?_)
  simp

theorem spec_lt {K L E E' : Type} [NormedField K] [NormedField L] [IsUltrametricDist L] [Field E] [Field E']
    [Algebra K E] [Algebra L E'] [Algebra.IsAlgebraic K E] [Algebra.IsAlgebraic L E'] (f : K →+* L) (hf : Continuous f)
    (b : E →+* E') (hb : ∀ a, b (algebraMap K E a) = algebraMap L E' (f a)) {z : E}
    (h : spectralNorm K E z < 1) : spectralNorm L E' (b z) < 1 := by
  have hm : (minpoly K z).Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have h1 : aeval (b z) ((minpoly K z).map f) = 0 := by
    rw [aeval_def, eval₂_map, show (algebraMap L E').comp f = b.comp (algebraMap K E) from
      RingHom.ext fun a => (hb a).symm, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have h2 := norm_root_le_spectralValue (f := spectralAlgNorm L E') spectralAlgNorm_isPowMul
    isNonarchimedean_spectralNorm (hm.map f) h1
  refine h2.trans_lt ((spectralValue_lt_one_iff_coeff _).2 fun n hn => ?_)
  rw [coeff_map]
  rw [natDegree_map] at hn
  exact cont_lt f hf ((spectralValue_lt_one_iff_coeff _).1 h n hn)

variable {x y : LF} {e : Ext x y} {M : LocalFieldModel x} {M' : LocalFieldModel y} {s : CharactersWithLocalConditions.G}

theorem point_over_of_model_over (h : ModelLiesOver e M M' s) : WeilDeligneTheory.Ov M.pt M'.pt s := by
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 : M.pt.P ≤ s⁻¹ • M'.pt.P := fun z hz => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, M'.ind, coe_smul, ← h.2.2]
    exact spec_lt e.f e.cont e.b.toRingHom e.comm ((M.ind z).1 hz)
  have h2 : s⁻¹ • M'.pt.P ≠ ⊤ := fun h2 => M'.pt.max.ne_top (by
    rw [Ideal.eq_top_iff_one] at h2 ⊢
    simpa [Ideal.mem_pointwise_smul_iff_inv_smul_mem] using h2)
  rw [M.pt.max.eq_of_le h2 h1, smul_inv_smul]

theorem im_iff (hR : ResInj) (h : ModelLiesOver e M M' s) (w' : y.W) (w : x.W) :
    e.Im w' w ↔ (M'.θ w' : CharactersWithLocalConditions.G) = s * M.θ w * s⁻¹ := by
  constructor
  · intro hi
    rw [eq_mul_inv_iff_mul_eq]
    refine AlgEquiv.ext fun u => M'.ι.injective ?_
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, M'.eq, ← h.2.2, ← h.2.2, ← hi, M.eq]
  · intro hs
    let γ : x.Kb ≃ₐ[x.K] x.Kb := AlgEquiv.ofRingEquiv (f := (e.b.trans w'.1.1.toRingEquiv).trans e.b.symm) fun a => by
      simp [e.comm, RingEquiv.symm_apply_eq]
    have hγ : ∀ z, e.b (γ z) = w'.1.1 (e.b z) := fun z => by simp [γ]
    have h1 := hR x M.ι (w.1.1⁻¹ * γ) fun u => by
      rw [AlgEquiv.mul_apply]
      have : γ (M.ι u) = w.1.1 (M.ι u) := e.b.injective (by
        rw [hγ, h.2.2, ← M'.eq, ← M.eq, h.2.2, hs, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel_right])
      rw [this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    intro z
    rw [inv_mul_eq_one.1 h1, hγ]

theorem relIndex_decomposition_eq_relIndex_weil {a b : WeilDeligneTheory.Pt} (h : a.IsLocalExtension b) : b.D.relIndex a.D = b.W.relIndex a.W := by
  have : FiniteDimensional ℚ b.k := b.fd
  rw [(WeilDeligneTheory.weil.sub a b h).1, Subgroup.inf_relIndex_left, WeilDeligneTheory.F.ab_D h, Subgroup.inf_relIndex_left]
  exact WeilDeligneTheory.relIndex_eq_of_mul (WeilDeligneTheory.weil.le a).2 fun g hg => WeilDeligneTheory.weil.dense a b.k b.fd g hg

theorem deg_eq (h : ModelLiesOver e M M' s) : e.deg = M'.pt.W.relIndex (WeilDeligneTheory.WW M.pt.k M'.pt.P) := by
  have h0 := point_over_of_model_over h
  let f : M.pt.K →+* M'.pt.K := M'.c.symm.toRingHom.comp (e.f.comp M.c.toRingHom)
  have hf : h0.mid.IsExt M'.pt f := by
    refine ⟨M'.tp.symm.cont.comp (e.cont.comp M.tp.cont), fun a b hab => ?_⟩
    change M'.c.symm (e.f (M.c (algebraMap M.pt.k M.pt.K a))) = _
    rw [RingEquiv.symm_apply_eq]
    refine (algebraMap y.K y.Kb).injective ?_
    rw [← e.comm, ← M'.alg, ← hab]
    exact (congrArg e.b (M.alg a)).symm.trans ((h.2.2 _).trans (congrArg _ (mem_Gal.1 h.2.1 _ a.2)))
  have h1 := (WeilDeligneTheory.locDeg h0.mid_le hf).trans (relIndex_decomposition_eq_relIndex_weil h0.mid_le)
  refine Eq.trans ?_ h1
  let _ := e.f.toAlgebra
  let _ := f.toAlgebra
  refine (Algebra.finrank_eq_of_equiv_equiv M.c M'.c (RingHom.ext fun a => ?_)).symm
  change e.f (M.c a) = M'.c (M'.c.symm (e.f (M.c a)))
  rw [RingEquiv.apply_symm_apply]

end WeilDeligneDictionary.ExtensionDegreeIndex
namespace WeilDeligneDictionary
theorem ovFact : ResInj → ModelExtensionCompat := fun hR _ _ _ _ _ _ h =>
  ⟨ExtensionDegreeIndex.point_over_of_model_over h, ExtensionDegreeIndex.deg_eq h, ExtensionDegreeIndex.im_iff hR h⟩
end WeilDeligneDictionary
end
end
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneExtensionRestriction

lemma par_res {x y : LF} {e : Ext x y} {M : LocalFieldModel x} {M' : LocalFieldModel y} {t : CharactersWithLocalConditions.G} {p p' : WeilDeligneTheory.Pt} (h : M.pt = p)
    (h' : M'.pt = p') {n : ℕ} {V : WD x n} {U : WD y n} {φ : WeilDeligneTheory.Par p} {φ' : WeilDeligneTheory.Par p'}
    (hφ : h ▸ M.par V = φ) (hφ' : h' ▸ M'.par U = φ') (hr : φ' = AutomorphicRepresentationsGL.resP p p' t φ)
    (ho : LocalCorrespondence.ModelLiesOver e M M' t) (hP : LocalCorrespondence.ParameterRestrictionCompat) : WD.IsRes e V U := by
  subst h h'
  subst hφ hφ'
  exact (hP x y e M M' t ho n V U).2 hr

lemma point_over_congr {p q p' q' : WeilDeligneTheory.Pt} {t : CharactersWithLocalConditions.G} (h : p = p') (h' : q = q') (o : WeilDeligneTheory.Ov p q t) : WeilDeligneTheory.Ov p' q' t := by
  subst h h'
  exact o

end WeilDeligneDictionary.WeilDeligneExtensionRestriction
namespace WeilDeligneDictionary
open WeilDeligneExtensionRestriction

theorem gExt : CompletionExtensionExistence := fun _ _ _ _ _ _ _ => ⟨ex_ext, fun _ _ e he => under_eq e he⟩

theorem gRes : LocalModelExistence → Indep → ModelExtensionCompat → LocalCorrespondence.ParameterRestrictionCompat → GlobalRestrictionCompat := by
  intro hM hI hO hP f k _ _ F K _ _ _ _ _ h s σ hc φ φ' hφ v w e n V U he hV hU
  obtain ⟨M, m1, m2⟩ := hM f F s v
  obtain ⟨M', m1', m2'⟩ := hM k K σ w
  obtain ⟨t, ht⟩ := hI.1 _ (e.b.toRingHom.comp M.ι) M'.ι
  have ht' : ∀ z, e.b (M.ι z) = M'.ι (t z) := ht
  have hk : M.pt.k = f := congrArg WeilDeligneTheory.Pt.k m1
  have hk' : M'.pt.k = k := congrArg WeilDeligneTheory.Pt.k m1'
  have fix : ∀ a : f, t (a : Qb) = a := fun a => by
    have ma : (a : Qb) ∈ M.pt.k := hk ▸ a.2
    have mb : (a : Qb) ∈ M'.pt.k := hk'.symm ▸ h a.2
    have e1 : M.ι (a : Qb) = algebraMap _ _ (algebraMap F (lf v).K (s a)) := by
      have := M.alg ⟨a, ma⟩
      rw [m2 ⟨a, ma⟩ a rfl] at this
      exact this
    have e2 : M'.ι (a : Qb) = algebraMap _ _ (algebraMap K (lf w).K (σ (AutomorphicRepresentationsGL.incl h a))) := by
      have := M'.alg ⟨a, mb⟩
      rw [m2' ⟨a, mb⟩ (AutomorphicRepresentationsGL.incl h a) rfl] at this
      exact this
    apply M'.ι.injective
    rw [← ht', e1, e.comm, e2, hc, he]
  have mem : t ∈ Gal f := IntermediateField.mem_fixingSubgroup_iff _ _ |>.2 fun a ha => fix ⟨a, ha⟩
  have ov : LocalCorrespondence.ModelLiesOver e M M' t := ⟨by rw [hk, hk']; exact h, by rw [hk]; exact mem, ht'⟩
  have wov : WeilDeligneTheory.Ov (ptOf s v) (ptOf σ w) t := point_over_congr m1 m1' (hO _ _ e M M' t ov).1
  have hov : AutomorphicRepresentationsGL.PlaceLiesOver₆ h (AutomorphicRepresentationsGL.plE s v) (AutomorphicRepresentationsGL.plE σ w) :=
    WeilDeligneTheory.F.liesOver_of_smul_eq (x := ptOf s v) (y := ptOf σ w) (AutomorphicRepresentationsGL.incl h) t (fun a => (fix a).symm) wov.eq
  have mvO : WeilDeligneTheory.Ov (ptOf s v) (ptOf σ w) (WeilDeligneTheory.mv (ptOf s v) (ptOf σ w)) :=
    ⟨h, (WeilDeligneTheory.weil.mv (ptOf s v) (ptOf σ w) h wov.mid.ov).1, (WeilDeligneTheory.weil.mv (ptOf s v) (ptOf σ w) h wov.mid.ov).2⟩
  have res := hφ _ _ hov
  rw [← congrFun (hI.2.1 _ _ t _ wov mvO).1] at res
  exact par_res m1 m1' (hV M m1 m2) (hU M' m1' m2') res ov hP

end WeilDeligneDictionary
end
end
section
open scoped Classical Matrix
open Module Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneDirectSum₂
open WeilDeligneTheory.P
section la
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module E (V i)]

def bm (A : ∀ i, End E (V i)) : End E (∀ i, V i) := LinearMap.pi fun i => (A i).comp (LinearMap.proj i)
theorem blockOperator_apply (A : ∀ i, End E (V i)) (v i) : bm A v i = A i (v i) := rfl
def blockOperatorAlgHom : (∀ i, End E (V i)) →ₐ[E] End E (∀ i, V i) := AlgHom.ofLinearMap
  { toFun := bm
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } rfl fun _ _ => rfl
theorem blockOperatorAlgHom_apply (A : ∀ i, End E (V i)) : blockOperatorAlgHom A = bm A := rfl
theorem blockOperator_mul (A B : ∀ i, End E (V i)) : bm (A * B) = bm A * bm B := rfl
theorem blockOperator_pow (A : ∀ i, End E (V i)) (j : ℕ) : bm A ^ j = bm (A ^ j) := (map_pow blockOperatorAlgHom A j).symm

variable [∀ i, FiniteDimensional E (V i)]
theorem trace_blockOperator (A : ∀ i, End E (V i)) : LinearMap.trace E _ (bm A) = ∑ i, LinearMap.trace E _ (A i) := by
  have h1 : (LinearMap.id : End E (∀ i, V i)) = ∑ i, (LinearMap.single E V i).comp (LinearMap.proj i) :=
    (LinearMap.lsum_single E V E).symm
  have h2 : bm A = ∑ i, (bm A ∘ₗ LinearMap.single E V i) ∘ₗ LinearMap.proj i := by
    refine LinearMap.ext fun v => ?_
    have := LinearMap.congr_fun h1 v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] at this ⊢
    conv_lhs => rw [this]
    rw [map_sum]
  rw [h2, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  ext v
  simp [blockOperator_apply]
theorem traceOn_blockOperator_pi {A : ∀ i, End E (V i)} {U : ∀ i, Submodule E (V i)} (h : ∀ i, ∀ v ∈ U i, A i v ∈ U i) :
    tO (bm A) (Submodule.pi Set.univ U) = ∑ i, tO (A i) (U i) := by
  choose π h1 h2 using fun i => exists_proj (U i)
  rw [traceOn_eq_trace_mul_proj (U := Submodule.pi Set.univ U) (π := bm π)
    (fun v hv => Submodule.mem_pi.2 fun i _ => h i _ (Submodule.mem_pi.1 hv i (Set.mem_univ i)))
    (fun v => Submodule.mem_pi.2 fun i _ => h1 i _)
    (fun v hv => funext fun i => h2 i _ (Submodule.mem_pi.1 hv i (Set.mem_univ i))), ← blockOperator_mul, trace_blockOperator]
  exact sum_congr rfl fun i _ => (traceOn_eq_trace_mul_proj (h i) (h1 i) (h2 i)).symm
theorem KK_blockOperator_eq_pi (N : ∀ i, End E (V i)) (j : ℕ) : KerInfRangePow₂ (bm N) j = Submodule.pi Set.univ fun i => KerInfRangePow₂ (N i) j := by
  ext v
  simp only [KerInfRangePow₂, blockOperator_pow, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_pi, Set.mem_univ, forall_true_left,
    LinearMap.mem_range]
  constructor
  · rintro ⟨a, u, rfl⟩ i
    exact ⟨congrFun a i, u i, rfl⟩
  · intro a
    choose u hu using fun i => (a i).2
    exact ⟨funext fun i => (a i).1, u, funext hu⟩
theorem pr_blockOperator_eq_sum {A N : ∀ i, End E (V i)} {ν : E} (hν : ν ≠ 0) (h : ∀ i, A i * N i = ν • (N i * A i)) (j : ℕ) :
    pr (bm A) (bm N) j = ∑ i, pr (A i) (N i) j := by
  simp only [pr, KK_blockOperator_eq_pi, sum_sub_distrib]
  rw [traceOn_blockOperator_pi fun i => stable_kerInfRangePow (h i) hν j, traceOn_blockOperator_pi fun i => stable_kerInfRangePow (h i) hν (j + 1)]
theorem primitiveTrace_smul {W : Type} [AddCommGroup W] [Module E W] [FiniteDimensional E W] {A N : End E W} {ν : E} (hν : ν ≠ 0)
    (h : A * N = ν • (N * A)) (c : E) (j : ℕ) : pr (c • A) N j = c * pr A N j := by
  rw [pr, pr, traceOn_smul (stable_kerInfRangePow h hν j), traceOn_smul (stable_kerInfRangePow h hν (j + 1)), mul_sub]
end la
section ss
variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]
theorem isSemisimple_blockOperator {A : ∀ i, End ℂ (V i)} (h : ∀ i, (A i).IsSemisimple) : (bm A).IsSemisimple := by
  have hm : ∀ i, minpoly ℂ (A i) ≠ 0 := fun i => minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have hP : (∏ i, minpoly ℂ (A i)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hm i
  refine End.isSemisimple_of_squarefree_aeval_eq_zero
    (UniqueFactorizationMonoid.squarefree_radical (a := ∏ i, minpoly ℂ (A i))) ?_
  rw [← blockOperatorAlgHom_apply, Polynomial.aeval_algHom_apply]
  convert map_zero (blockOperatorAlgHom (E := ℂ) (V := V))
  funext i
  have e := Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun i => End ℂ (V i)) i) A
    (UniqueFactorizationMonoid.radical (∏ i, minpoly ℂ (A i)))
  simp only [Pi.evalAlgHom_apply] at e
  rw [Pi.zero_apply, ← e]
  obtain ⟨c, hc⟩ : minpoly ℂ (A i) ∣ UniqueFactorizationMonoid.radical (∏ i, minpoly ℂ (A i)) :=
    ((h i).minpoly_squarefree.isRadical.dvd_radical (hm i)).trans
      (UniqueFactorizationMonoid.radical_dvd_radical (dvd_prod_of_mem _ (mem_univ i)) hP)
  rw [hc, map_mul, minpoly.aeval, zero_mul]
end ss
end WeilDeligneDictionary.WeilDeligneDirectSum₂
section par
open CharactersWithLocalConditions
set_option backward.isDefEq.respectTransparency false
namespace WeilDeligneDictionary.WeilDeligneDirectSum₂
open WeilDeligneTheory WeilDeligneTheory.P
variable {x : WeilDeligneTheory.Pt} {ι : Type} [Fintype ι] {d : ι → ℕ} {n : ℕ}

theorem Z_shift (r : ℝ) (φ : WeilDeligneTheory.Par x) (t g) :
    WeilDeligneTheory.Z x (SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) r φ) t g = WeilDeligneTheory.Z x φ t g * WeilDeligneTheory.nrm x.k x.P r g := by
  rw [SymmetricPowerDeduction.Loc.shift, Z_apply, Z_apply, ← Multiset.sum_map_mul_right, Multiset.map_map]
  congr 2
  funext a
  simp only [Function.comp, WeilDeligneTheory.TwistedIrreducibleInvariant, Pi.mul_apply, Complex.ofReal_add, WeilDeligneTheory.nrm_add WeilDeligneTheory.weil]
  ring

def SumMulVec₂ (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] Fin n → ℂ :=
  ∑ i, (j i).mulVecLin ∘ₗ LinearMap.proj i
theorem sumMulVec_apply (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (v) : SumMulVec₂ j v = ∑ i, j i *ᵥ v i := by
  simp [SumMulVec₂, LinearMap.sum_apply]
theorem sumMulVec_bijective {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (hn : n = ∑ i, d i)
    (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) : Function.Bijective (SumMulVec₂ j) := by
  have hs : Function.Surjective (SumMulVec₂ j) := by
    refine LinearMap.range_eq_top.1 (eq_top_iff.2 (h ▸ iSup_le fun i => ?_))
    rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single i a, ?_⟩
    rw [sumMulVec_apply, sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  simp [hn, Module.finrank_pi_fintype]

theorem prim_sum (U : WeilDeligneRep₂ x.k x.P ℂ n) (V : ∀ i, WeilDeligneRep₂ x.k x.P ℂ (d i)) (s : ι → ℂ) (hn : n = ∑ i, d i)
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (hj : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤)
    (hN : ∀ i, U.N * j i = j i * (V i).N)
    (hr : ∀ i (w : WW x.k x.P), U.ρ w * j i = nrm x.k x.P (s i) w • (j i * (V i).ρ w)) (m : ℕ) (g : G) :
    U.prim m g = ∑ i, nrm x.k x.P (s i) g * (V i).prim m g := by
  by_cases hg : g ∈ WW x.k x.P
  · lift g to WW x.k x.P using hg
    simp only [prim_eq]
    let e := LinearEquiv.ofBijective (SumMulVec₂ j) (sumMulVec_bijective hn hj)
    let A : ∀ i, End ℂ (Fin (d i) → ℂ) := fun i => nrm x.k x.P (s i) g • L ((V i).ρ g)
    let N : ∀ i, End ℂ (Fin (d i) → ℂ) := fun i => L (V i).N
    have hν := nu_ne ℂ x (deg x.k x.P g)
    have hAN : ∀ i, A i * N i = (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P g • (N i * A i) := fun i => by
      simp only [A, N, smul_mul_assoc, mul_smul_comm, rel (V i) g]
      rw [smul_comm]
    have hb : bm A * bm N = (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P g • (bm N * bm A) := by
      rw [← blockOperator_mul, ← blockOperator_mul, show A * N = (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P g • (N * A) from funext hAN]
      rfl
    have hA : ∀ v, e (bm A v) = L (U.ρ g) (e v) := fun v => by
      change SumMulVec₂ j _ = U.ρ g *ᵥ SumMulVec₂ j v
      rw [sumMulVec_apply, sumMulVec_apply, Matrix.mulVec_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_mulVec, hr i g, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
      rfl
    have hN' : ∀ v, e (bm N v) = L U.N (e v) := fun v => by
      change SumMulVec₂ j _ = U.N *ᵥ SumMulVec₂ j v
      rw [sumMulVec_apply, sumMulVec_apply, Matrix.mulVec_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_mulVec, hN i, ← Matrix.mulVec_mulVec]
      rfl
    rw [← primitiveTrace_eq_of_equiv e hb hν hA hN' m, pr_blockOperator_eq_sum hν hAN]
    exact sum_congr rfl fun i _ => primitiveTrace_smul hν (rel (V i) g) _ m
  · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]

theorem par_sum (U : WeilDeligneRep₂ x.k x.P ℂ n) (V : ∀ i, WeilDeligneRep₂ x.k x.P ℂ (d i)) (s : ι → ℝ) (hn : n = ∑ i, d i)
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (hj : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤)
    (hN : ∀ i, U.N * j i = j i * (V i).N)
    (hr : ∀ i (w : WW x.k x.P), U.ρ w * j i = nrm x.k x.P (s i) w • (j i * (V i).ρ w)) :
    U.par = ∑ i, SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) (s i) (V i).par := by
  refine Z_inj weil x ?_
  funext t g
  have hd : ∀ i, d i ≤ n := fun i => hn ▸ single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [Z_shift, Z_par U le_rfl, fun i => Z_par (V i) (hd i) t g]
  simp only [prim_sum U V (fun i => (s i : ℂ)) hn j hj hN hr, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun m _ => ?_
  ring
end WeilDeligneDictionary.WeilDeligneDirectSum₂
end par
end
end
section
open scoped Classical Matrix
open Module Finset LocalCorrespondence LocalCorrespondence.LF SymmetricPowerDeduction.Loc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneDirectSum₂
variable {x : LocalCorrespondence.LF} {ι : Type} [Fintype ι] {d : ι → ℕ} {n : ℕ}

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  refine Nat.cast_ne_zero.2 fun h => x.v.ne_bot ?_
  exact Ideal.absNorm_eq_zero_iff.1 h
theorem deg_mul' (w w' : x.W) : deg (w * w') = deg w + deg w' := rfl
theorem deg_one' : deg (1 : x.W) = 0 := rfl
theorem nrm_mul' (s : ℂ) (w w' : x.W) : nrm s (w * w') = nrm s w * nrm s w' := by
  rw [nrm, nrm, nrm, deg_mul', ← Complex.cpow_add _ _ (q_ne x)]
  push_cast
  ring_nf
theorem nrm_one' (s : ℂ) : nrm s (1 : x.W) = 1 := by simp [nrm, deg_one']

theorem open_of {ρ : x.W →* Mat n} {S : Set x.W} (hS : IsOpen S) (h1 : (1 : x.W) ∈ S)
    (h : ∀ w ∈ S, ρ w = 1) : IsOpen {w | ρ w = 1} := by
  let H : Subgroup x.W :=
    { carrier := {w | ρ w = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, ha, hb, one_mul]
      one_mem' := map_one ρ
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := map_mul ρ a⁻¹ a
        rwa [inv_mul_cancel, map_one, ha, mul_one, eq_comm] at this }
  exact H.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset (hS.mem_nhds h1) h)
theorem deg_open : IsOpen {w : x.W | deg w = 0} := by
  have hc : Continuous fun w : x.W => w.1.2 := continuous_snd.comp continuous_subtype_val
  exact (isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage hc

theorem mat_ext {m : ℕ} {A B : Matrix (Fin n) (Fin m) ℂ} (h : ∀ a, A *ᵥ a = B *ᵥ a) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext h)

section cons
variable (T : (∀ i, Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
def psi : (∀ i, Mat (d i)) →ₐ[ℂ] Mat n :=
  (Matrix.toLinAlgEquiv'.symm.toAlgHom.comp (T.conjAlgEquiv ℂ).toAlgHom).comp
    (blockOperatorAlgHom.comp (AlgHom.pi fun i => Matrix.toLinAlgEquiv'.toAlgHom.comp (Pi.evalAlgHom ℂ _ i)))
theorem psi_L (B : ∀ i, Mat (d i)) :
    (psi T B).mulVecLin = T.conjAlgEquiv ℂ (bm fun i => (B i).mulVecLin) :=
  Matrix.toLinAlgEquiv'.apply_symm_apply _
theorem psi_ap (B : ∀ i, Mat (d i)) (v) : psi T B *ᵥ T v = T (bm (fun i => (B i).mulVecLin) v) := by
  have := LinearMap.congr_fun (psi_L T B) (T v)
  simpa using this
def jj (i : ι) : Matrix (Fin n) (Fin (d i)) ℂ :=
  LinearMap.toMatrix' (T.toLinearMap ∘ₗ LinearMap.single ℂ (fun i => Fin (d i) → ℂ) i)
theorem blockInclusion_mulVec (i : ι) (a) : jj T i *ᵥ a = T (Pi.single i a) := by
  simp [jj, LinearMap.toMatrix'_mulVec]
theorem blockMatrix_mul_blockInclusion (B : ∀ i, Mat (d i)) (i : ι) : psi T B * jj T i = jj T i * B i := by
  refine mat_ext fun a => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, blockInclusion_mulVec, psi_ap, blockInclusion_mulVec]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp [blockOperator_apply]
  · simp [blockOperator_apply, Pi.single_eq_of_ne hk]
theorem iSup_range_jj_eq_top : ⨆ i, LinearMap.range (jj T i).mulVecLin = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have : y = ∑ i, jj T i *ᵥ T.symm y i := by
    simp only [blockInclusion_mulVec, ← map_sum, Finset.univ_sum_single, LinearEquiv.apply_symm_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
theorem isSemisimple_blockMatrix {B : ∀ i, Mat (d i)} (h : ∀ i, End.IsSemisimple (B i).mulVecLin) :
    End.IsSemisimple (psi T B).mulVecLin :=
  (LinearEquiv.isSemisimple_iff _ _ T (LinearMap.ext fun v => (psi_ap T B v).symm)).1 (isSemisimple_blockOperator h)
end cons

def blk (V : ∀ i, WD x (d i)) (s : ι → ℂ) : x.W →* ∀ i, Mat (d i) where
  toFun w i := nrm (s i) w • (V i).ρ w
  map_one' := by funext i; simp [nrm_one']
  map_mul' w w' := by
    funext i
    simp only [map_mul, nrm_mul', Pi.mul_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]

theorem exSum' (V : ∀ i, WD x (d i)) (s : ι → ℂ) : ∃ U : WD x (∑ i, d i), WD.IsSum V s U := by
  let T : (∀ i, Fin (d i) → ℂ) ≃ₗ[ℂ] (Fin (∑ i, d i) → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_pi_fintype])
  have nl : IsNilpotent (fun i => (V i).N : ∀ i, Mat (d i)) := by
    choose k hk using fun i => (V i).nil
    refine ⟨∑ i, k i, funext fun i => ?_⟩
    exact pow_eq_zero_of_le (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)) (hk i)
  let U : WD x (∑ i, d i) :=
    { ρ := (psi T).toMonoidHom.comp (blk V s)
      N := psi T fun i => (V i).N
      smooth := ?_
      nil := nl.map (psi T)
      rel := fun w => ?_
      ss := fun w => isSemisimple_blockMatrix T fun i => ?_ }
  · refine ⟨U, rfl, jj T, iSup_range_jj_eq_top T, fun i => ⟨blockMatrix_mul_blockInclusion T _ i, fun w => ?_⟩⟩
    change psi T (blk V s w) * jj T i = _
    rw [blockMatrix_mul_blockInclusion]
    exact Matrix.mul_smul (jj T i) (nrm (s i) w) ((V i).ρ w)
  · refine open_of (S := {w | deg w = 0} ∩ ⋂ i, {w | (V i).ρ w = 1})
      (deg_open.inter (isOpen_iInter_of_finite fun i => (V i).smooth)) ⟨deg_one', ?_⟩ ?_
    · simp
    · rintro w ⟨h1, h2⟩
      change psi T (blk V s w) = 1
      rw [← map_one (psi T)]
      congr 1
      funext i
      have : (V i).ρ w = 1 := Set.mem_iInter.1 h2 i
      simp only [blk, MonoidHom.coe_mk, OneHom.coe_mk, this, Pi.one_apply]
      have h3 : nrm (s i) w = 1 := by simp [nrm, show deg w = 0 from h1]
      rw [h3, one_smul]
  · change psi T (blk V s w) * psi T _ = _ • (psi T _ * psi T (blk V s w))
    rw [← map_mul, ← map_mul, ← map_smul]
    congr 1
    funext i
    simp only [blk, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.smul_apply, smul_mul_assoc,
      mul_smul_comm, (V i).rel w]
    rw [smul_comm]
  · have := (V i).ss w
    have e : (nrm (s i) w • (V i).ρ w).mulVecLin = nrm (s i) w • ((V i).ρ w).mulVecLin := WeilDeligneTheory.P.L_smul _ _
    change End.IsSemisimple ((nrm (s i) w • (V i).ρ w).mulVecLin)
    rw [e]
    exact End.IsSemisimple_smul _ this
end WeilDeligneDictionary.WeilDeligneDirectSum₂
namespace WeilDeligneDictionary.WeilDeligneDirectSum₂
theorem gen_mul {n : ℕ} {ι : Type} {d : ι → ℕ} {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (X : GL (Fin n) ℂ)
    (h : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) :
    ⨆ i, LinearMap.range (X.val * j i).mulVecLin = ⊤ := by
  have hs : Function.Surjective X.val.mulVecLin := fun y =>
    ⟨(X⁻¹).val *ᵥ y, by simp [Matrix.mulVec_mulVec]⟩
  simp only [Matrix.mulVecLin_mul, LinearMap.range_comp]
  rw [← Submodule.map_iSup, h, Submodule.map_top, LinearMap.range_eq_top.2 hs]
end WeilDeligneDictionary.WeilDeligneDirectSum₂
namespace WeilDeligneDictionary
theorem exSum (x : LocalCorrespondence.LF) (ι : Type) [Fintype ι] (d : ι → ℕ) (V : ∀ i, LocalCorrespondence.WD x (d i)) (s : ι → ℂ) :
    ∃ U : LocalCorrespondence.WD x (∑ i, d i), LocalCorrespondence.WD.IsSum V s U := WeilDeligneDirectSum₂.exSum' V s
end WeilDeligneDictionary
namespace WeilDeligneDictionary.WeilDeligneDirectSum₂
theorem fwd {x : LocalCorrespondence.LF} (M : LocalFieldModel x) (h0 : ∀ s w, WeilDeligneTheory.nrm M.pt.k M.pt.P s (M.θ w) = nrm s w) {ι : Type} [Fintype ι]
    {d : ι → ℕ} (V : ∀ i, LocalCorrespondence.WD x (d i)) (s : ι → ℝ) {n} (U : LocalCorrespondence.WD x n)
    (h : LocalCorrespondence.WD.IsSum V (fun i => (s i : ℂ)) U) : M.par U = ∑ i, shift (s i) (M.par (V i)) := by
  obtain ⟨hn, j, hj, h⟩ := h
  refine par_sum (M.fl U) (fun i => M.fl (V i)) s hn j hj (fun i => (h i).1) fun i w => ?_
  obtain ⟨w, rfl⟩ := M.θ.surjective w
  have := (h i).2 w
  simpa [LocalFieldModel.fl, h0] using this
theorem bwd {x : LocalCorrespondence.LF} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, LocalCorrespondence.WD x (d i)} {s : ι → ℂ}
    {n : ℕ} {U0 U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum V s U0) (hX : U0.Iso U) : LocalCorrespondence.WD.IsSum V s U := by
  obtain ⟨X, x1, x2⟩ := hX
  obtain ⟨hn, j, hj, hh⟩ := h
  refine ⟨hn, fun i => X.val * j i, gen_mul X hj, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [← Matrix.mul_assoc, x1, Matrix.mul_assoc, (hh i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, x2 w, Matrix.mul_assoc, (hh i).2 w, Matrix.mul_smul, Matrix.mul_assoc]
end WeilDeligneDictionary.WeilDeligneDirectSum₂
namespace WeilDeligneDictionary
theorem pSum (hF : Flat) (hI : LocalCorrespondence.WeilDeligneParameterBijection) : LocalCorrespondence.PSum := by
  intro x M ι _ d V s n U
  obtain ⟨h0, h1⟩ := hF x M
  refine ⟨WeilDeligneDirectSum₂.fwd M h0 V s U, fun hp => ?_⟩
  obtain ⟨U0, hU0⟩ := exSum x ι d V fun i => (s i : ℂ)
  have e := WeilDeligneDirectSum₂.fwd M h0 V s U0 hU0
  have hn : n = ∑ i, d i := by
    have a := ((h1 n).1 U).2.1
    have b := ((h1 _).1 U0).2.1
    rw [hp, ← e, b] at a
    exact a.symm
  subst hn
  exact WeilDeligneDirectSum₂.bwd hU0 (((hI x M _).1 U0 U).2 (e.trans hp.symm))
end WeilDeligneDictionary
end
end
section
open Polynomial Finset
open scoped Matrix
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneSymmetricPower
open TotallyRealAndCMFunctoriality
def lin (a : Fin 2 → ℂ) : ℂ[X] := C (a 0) + C (a 1) * X
def cf (k : ℕ) (p : ℂ[X]) : Fin (k + 1) → ℂ := fun j => p.coeff j
def firstColumnForm (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ[X] := C (g 0 0) + C (g 1 0) * X
def secondColumnForm (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ[X] := C (g 0 1) + C (g 1 1) * X
theorem lin_mulVec (g : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 → ℂ) :
    lin (g *ᵥ a) = C (a 0) * firstColumnForm g + C (a 1) * secondColumnForm g := by
  simp only [lin, firstColumnForm, secondColumnForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]
  ring
theorem lin_natDegree (a : Fin 2 → ℂ) : (lin a).natDegree ≤ 1 := lin_deg _ _
theorem homogenize_linearForm (u v : ℂ[X]) (a : Fin 2 → ℂ) : hm u v 1 (lin a) = C (a 0) * u + C (a 1) * v := by
  rw [hm_eq]; simp [lin, Fin.sum_univ_two, coeff_X]
theorem prod_natDegree {ι : Type} (s : Finset ι) (a : ι → Fin 2 → ℂ) : (∏ l ∈ s, lin (a l)).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 fun l _ => lin_natDegree _).trans ?_
  simp
theorem hm_prod_lin_eq_prod {ι : Type} [DecidableEq ι] (u v : ℂ[X]) (s : Finset ι) (a : ι → Fin 2 → ℂ) :
    hm u v s.card (∏ l ∈ s, lin (a l)) = ∏ l ∈ s, (C (a l 0) * u + C (a l 1) * v) := by
  induction s using Finset.induction_on with
  | empty => simp [hm]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.add_comm s.card 1,
      homogenize_mul₂ u v (lin_natDegree _) (prod_natDegree s a), homogenize_linearForm, ih]
theorem symPowerMatrix_mulVec_coeffs (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ[X]) :
    symPowerMatrix k g *ᵥ cf k p = cf k (hm (firstColumnForm g) (secondColumnForm g) k p) := by
  funext i
  rw [cf, hm_eq, finsetSum_coeff]
  simp only [Matrix.mulVec, dotProduct, symPowerMatrix, Matrix.of_apply, cf, coeff_C_mul, firstColumnForm, secondColumnForm]
  exact sum_congr rfl fun l _ => mul_comm _ _
theorem symPowerMatrix_mulVec_prod (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin k → Fin 2 → ℂ) :
    symPowerMatrix k g *ᵥ cf k (∏ l, lin (a l)) = cf k (∏ l, lin (g *ᵥ a l)) := by
  have h := hm_prod_lin_eq_prod (firstColumnForm g) (secondColumnForm g) univ a
  rw [card_univ, Fintype.card_fin] at h
  rw [symPowerMatrix_mulVec_coeffs, h]
  simp only [lin_mulVec]
def dd (k : ℕ) (u v p : ℂ[X]) : ℂ[X] := C (k : ℂ) * u * p + (v - X * u) * derivative p
theorem symDerivation_mul (m n : ℕ) (u v p q : ℂ[X]) : dd (m + n) u v (p * q) = dd m u v p * q + p * dd n u v q := by
  simp only [dd, derivative_mul, Nat.cast_add, map_add]; ring
theorem symDerivation_linearForm (u v : ℂ[X]) (a : Fin 2 → ℂ) : dd 1 u v (lin a) = C (a 0) * u + C (a 1) * v := by
  simp [dd, lin]; ring
theorem symDerivation_sum {ι : Type} (k : ℕ) (u v : ℂ[X]) (s : Finset ι) (f : ι → ℂ[X]) :
    dd k u v (∑ i ∈ s, f i) = ∑ i ∈ s, dd k u v (f i) := by
  simp only [dd, derivative_sum, mul_sum, sum_add_distrib]
theorem dd_C_mul_eq_C_mul (k : ℕ) (u v p : ℂ[X]) (c : ℂ) : dd k u v (C c * p) = C c * dd k u v p := by
  simp only [dd, derivative_C_mul]; ring
theorem dd_X_pow_eq_add (k j : ℕ) (h : j ≤ k) (u v : ℂ[X]) : dd k u v (X ^ j) =
    C ((k - j : ℕ) : ℂ) * u * X ^ j + C (j : ℂ) * v * X ^ (j - 1) := by
  rcases j with _ | j
  · simp [dd]
  · rw [dd, derivative_X_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_sub h, map_sub, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring
theorem symDerivation_prod {ι : Type} [DecidableEq ι] (N : Matrix (Fin 2) (Fin 2) ℂ) (s : Finset ι) (a : ι → Fin 2 → ℂ) :
    dd s.card (firstColumnForm N) (secondColumnForm N) (∏ l ∈ s, lin (a l)) =
      ∑ i ∈ s, ∏ l ∈ s, lin (Function.update a i (N *ᵥ a i) l) := by
  induction s using Finset.induction_on with
  | empty => simp [dd]
  | insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.add_comm s.card 1, symDerivation_mul, symDerivation_linearForm, ih, sum_insert hi, prod_insert hi,
      Function.update_self, lin_mulVec, mul_sum]
    have h1 : ∏ l ∈ s, lin (a l) = ∏ l ∈ s, lin (Function.update a i (N *ᵥ a i) l) :=
      prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hl hi)]
    have h2 : ∀ j ∈ s, lin (a i) * ∏ l ∈ s, lin (Function.update a j (N *ᵥ a j) l) =
        ∏ l ∈ insert i s, lin (Function.update a j (N *ᵥ a j) l) := fun j hj => by
      rw [prod_insert hi, Function.update_of_ne (ne_of_mem_of_not_mem hj hi).symm]
    rw [← h1, sum_congr rfl h2]
theorem symPowerLie_mulVec_coeffs (k : ℕ) (N : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ[X]) (hp : p.natDegree ≤ k) :
    symPowerDerivation k N *ᵥ cf k p = cf k (dd k (firstColumnForm N) (secondColumnForm N) p) := by
  funext i
  have e : p = ∑ j : Fin (k + 1), C (p.coeff j) * X ^ j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) (k + 1)]
    simp only [C_mul_X_pow_eq_monomial]
    exact as_sum_range' p (k + 1) (by omega)
  conv_rhs => rw [e, symDerivation_sum]
  simp only [dd_C_mul_eq_C_mul]
  rw [cf, finsetSum_coeff]
  simp only [Matrix.mulVec, dotProduct, symPowerDerivation, Matrix.of_apply, cf, coeff_C_mul, firstColumnForm, secondColumnForm]
  refine sum_congr rfl fun j _ => ?_
  rw [dd_X_pow_eq_add k j.val (by omega), mul_comm]
theorem symPowerLie_mulVec_prod (k : ℕ) (N : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin k → Fin 2 → ℂ) :
    symPowerDerivation k N *ᵥ cf k (∏ l, lin (a l)) = ∑ i, cf k (∏ l, lin (Function.update a i (N *ᵥ a i) l)) := by
  have hd := prod_natDegree univ a
  rw [card_univ, Fintype.card_fin] at hd
  have h := symDerivation_prod N univ a
  rw [card_univ, Fintype.card_fin] at h
  rw [symPowerLie_mulVec_coeffs k N _ hd, h]
  funext i
  simp [cf]
theorem prod_mono (k j : ℕ) (h : j ≤ k) :
    ∏ l : Fin k, lin (if l.val < j then ![0, 1] else ![1, 0]) = X ^ j := by
  have e : ∀ l : Fin k, lin (if l.val < j then ![0, 1] else ![1, 0]) = if l.val < j then X else 1 := fun l => by
    split_ifs <;> simp [lin]
  simp only [e]
  rw [Fin.prod_univ_eq_prod_range (fun l => if l < j then (X : ℂ[X]) else 1) k, prod_ite]
  have : (range k).filter (· < j) = range j := by
    ext l; simp only [mem_filter, mem_range]; omega
  simp [this]
theorem cf_X_pow_eq_single (k : ℕ) (j : Fin (k + 1)) : cf k (X ^ j.val) = Pi.single j 1 := by
  funext i
  simp [cf, coeff_X_pow, Pi.single_apply, Fin.ext_iff]
def linearFormMap : (Fin 2 → ℂ) →ₗ[ℂ] ℂ[X] where
  toFun := lin
  map_add' a b := by simp only [lin, Pi.add_apply, map_add]; ring
  map_smul' c a := by
    simp only [lin, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul]; ring
def cfL (k : ℕ) : ℂ[X] →ₗ[ℂ] (Fin (k + 1) → ℂ) := LinearMap.pi fun j => lcoeff ℂ j.val
def tM (k : ℕ) : MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ) :=
  (cfL k).compMultilinearMap ((MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ[X]).compLinearMap fun _ => linearFormMap)
theorem tM_eq_cf_prod_lin (k : ℕ) (a : Fin k → Fin 2 → ℂ) : tM k a = cf k (∏ l, lin (a l)) := by
  funext j
  simp [tM, cfL, cf, linearFormMap]
theorem tM_comp_perm (k : ℕ) (a : Fin k → Fin 2 → ℂ) (σ : Equiv.Perm (Fin k)) : tM k (a ∘ σ) = tM k a := by
  rw [tM_eq_cf_prod_lin, tM_eq_cf_prod_lin]
  congr 1
  exact Equiv.prod_comp σ fun l => lin (a l)
theorem span_range_tM_eq_top (k : ℕ) : Submodule.span ℂ (Set.range (tM k)) = ⊤ := by
  rw [eq_top_iff]
  intro c _
  have hs : ∀ j : Fin (k + 1), (Pi.single j 1 : Fin (k + 1) → ℂ) ∈ Submodule.span ℂ (Set.range (tM k)) := fun j => by
    refine Submodule.subset_span ⟨fun l => if l.val < j.val then ![0, 1] else ![1, 0], ?_⟩
    rw [tM_eq_cf_prod_lin, prod_mono k j.val (by omega), cf_X_pow_eq_single]
  have e : c = ∑ j, c j • (Pi.single j 1 : Fin (k + 1) → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hs j)
theorem symPowerMatrix_mulVec_symTensor (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin k → Fin 2 → ℂ) :
    symPowerMatrix k g *ᵥ tM k a = tM k fun l => g *ᵥ a l := by
  rw [tM_eq_cf_prod_lin, tM_eq_cf_prod_lin, symPowerMatrix_mulVec_prod]
theorem symPowerLie_mulVec_symTensor (k : ℕ) (N : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin k → Fin 2 → ℂ) :
    symPowerDerivation k N *ᵥ tM k a = ∑ i, tM k (Function.update a i (N *ᵥ a i)) := by
  simp only [tM_eq_cf_prod_lin]
  exact symPowerLie_mulVec_prod k N a
end WeilDeligneDictionary.WeilDeligneSymmetricPower
end
end
section
open Polynomial Finset Matrix
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneSymmetricPower
open TotallyRealAndCMFunctoriality
theorem diag2 (g : Matrix (Fin 2) (Fin 2) ℂ) (h : Module.End.IsSemisimple g.mulVecLin) :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2 → ℂ), P * Q = 1 ∧ Q * P = 1 ∧ g = P * diagonal μ * Q := by
  have top : ⨆ μ, Module.End.eigenspace g.mulVecLin μ = ⊤ := by
    have := Module.End.iSup_maxGenEigenspace_eq_top g.mulVecLin
    simpa [h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] using this
  let s : Set (Fin 2 → ℂ) := {v | ∃ μ : ℂ, g.mulVecLin v = μ • v}
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rw [← top]
    exact iSup_le fun μ v hv => Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.1 hv⟩
  let b0 := Module.Basis.ofSpan hs
  let b := b0.reindex (b0.indexEquiv (Pi.basisFun ℂ (Fin 2)))
  have hb : ∀ i, ∃ μ : ℂ, g.mulVecLin (b i) = μ • b i := fun i => by
    have : b i ∈ s := Module.Basis.ofSpan_subset hs ⟨(b0.indexEquiv (Pi.basisFun ℂ (Fin 2))).symm i, by simp [b, b0]⟩
    exact this
  choose μ hμ using hb
  let E := Pi.basisFun ℂ (Fin 2)
  have h1 : E.toMatrix b * b.toMatrix E = 1 := Module.Basis.toMatrix_mul_toMatrix_flip E b
  have h2 : b.toMatrix E * E.toMatrix b = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b E
  have h3 : g * E.toMatrix b = E.toMatrix b * diagonal μ := by
    ext i j
    have e := congrFun (hμ j) i
    simp only [mulVecLin_apply, Pi.smul_apply, smul_eq_mul] at e
    have e2 : ∀ i j, E.toMatrix b i j = b j i := fun i j => by simp [E, Module.Basis.toMatrix_apply]
    rw [mul_diagonal, e2, mul_comm, ← e]
    simp only [Matrix.mul_apply, mulVec, dotProduct, e2]
  refine ⟨_, _, μ, h1, h2, ?_⟩
  rw [← h3, mul_assoc, h1, mul_one]
theorem symPowerMatrix_diagonal (k : ℕ) (μ : Fin 2 → ℂ) :
    symPowerMatrix k (diagonal μ) = diagonal fun j : Fin (k + 1) => μ 0 ^ (k - j.val) * μ 1 ^ j.val := by
  ext i j
  have e : (C (μ 0) + C 0 * X) ^ (k - j.val) * (C 0 + C (μ 1) * X) ^ j.val =
      C (μ 0 ^ (k - j.val) * μ 1 ^ j.val) * X ^ j.val := by
    simp only [map_zero, zero_mul, add_zero, zero_add, mul_pow, map_mul, map_pow, mul_assoc]
  simp only [symPowerMatrix, Matrix.of_apply, diagonal_apply_eq, diagonal_apply]
  have z : (1 : Fin 2) ≠ 0 := by decide
  simp only [z, z.symm, if_false, e, coeff_C_mul, coeff_X_pow, Fin.ext_iff]
  by_cases c : i.val = j.val <;> simp [c]
theorem sq_diag {n : ℕ} (d : Fin n → ℂ) : ∃ p : ℂ[X], Squarefree p ∧ aeval (diagonal d) p = 0 := by
  refine ⟨∏ c ∈ univ.image d, (X - C c), ?_, ?_⟩
  · exact (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ e => e).squarefree
  · have e : (diagonal d : Matrix (Fin n) (Fin n) ℂ) = diagonalAlgHom ℂ d := rfl
    rw [e, aeval_algHom_apply]
    have : aeval d (∏ c ∈ univ.image d, (X - C c)) = 0 := by
      funext i
      have e2 := aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : Fin n => ℂ) i) d (∏ c ∈ univ.image d, (X - C c))
      simp only [Pi.evalAlgHom_apply] at e2
      rw [Pi.zero_apply, ← e2, map_prod]
      exact prod_eq_zero (mem_image_of_mem d (mem_univ i)) (by simp)
    rw [this, map_zero]
theorem aeval_conj {n : ℕ} (P Q D : Matrix (Fin n) (Fin n) ℂ) (h1 : P * Q = 1) (h2 : Q * P = 1) (p : ℂ[X]) :
    aeval (P * D * Q) p = P * aeval D p * Q := by
  have pw : ∀ m : ℕ, (P * D * Q) ^ m = P * D ^ m * Q := fun m => by
    induction m with
    | zero => simpa using h1.symm
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc P * D ^ m * Q * (P * D * Q) = P * D ^ m * (Q * P) * D * Q := by simp only [mul_assoc]
        _ = P * (D ^ m * D) * Q := by rw [h2]; simp only [mul_one, mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]
  | monomial m a =>
    rw [aeval_monomial, aeval_monomial, pw]
    simp only [← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]
theorem isSemisimple_symPowerMatrix (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℂ) (h : Module.End.IsSemisimple g.mulVecLin) :
    Module.End.IsSemisimple (symPowerMatrix k g).mulVecLin := by
  obtain ⟨P, Q, μ, h1, h2, rfl⟩ := diag2 g h
  obtain ⟨p, sq, hp⟩ := sq_diag fun j : Fin (k + 1) => μ 0 ^ (k - j.val) * μ 1 ^ j.val
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero sq ?_
  have a1 : symPowerMatrix k P * symPowerMatrix k Q = 1 := by rw [← symPowerMatrix_mul, h1, symPowerMatrix_one]
  have a2 : symPowerMatrix k Q * symPowerMatrix k P = 1 := by rw [← symPowerMatrix_mul, h2, symPowerMatrix_one]
  have e : aeval (symPowerMatrix k (P * diagonal μ * Q)) p = 0 := by
    rw [symPowerMatrix_mul, symPowerMatrix_mul, aeval_conj _ _ _ a1 a2, symPowerMatrix_diagonal, hp, mul_zero, zero_mul]
  have e2 := aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin (k + 1))).toAlgHom (symPowerMatrix k (P * diagonal μ * Q)) p
  rw [e, map_zero] at e2
  exact e2
def tC (k : ℕ) (X : GL (Fin 2) ℂ) (Y : GL (Fin (k + 1)) ℂ) :
    MultilinearMap ℂ (fun _ : Fin k => Fin 2 → ℂ) (Fin (k + 1) → ℂ) :=
  (Y.val.mulVecLin).compMultilinearMap ((tM k).compLinearMap fun _ => X.val.mulVecLin)
theorem tC_eq_mulVec_tM (k : ℕ) (X : GL (Fin 2) ℂ) (Y : GL (Fin (k + 1)) ℂ) (a : Fin k → Fin 2 → ℂ) :
    tC k X Y a = Y.val *ᵥ tM k fun l => X.val *ᵥ a l := rfl
theorem span_range_tC_eq_top (k : ℕ) (X : GL (Fin 2) ℂ) (Y : GL (Fin (k + 1)) ℂ) : Submodule.span ℂ (Set.range (tC k X Y)) = ⊤ := by
  have e : Set.range (tC k X Y) = Y.val.mulVecLin '' Set.range (tM k) := by
    ext c
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨fun l => (X⁻¹).val *ᵥ b l, ?_⟩
      rw [tC_eq_mulVec_tM]
      simp only [mulVec_mulVec, Units.mul_inv, one_mulVec, mulVecLin_apply]
  rw [e, ← Submodule.map_span, span_range_tM_eq_top, Submodule.map_top, LinearMap.range_eq_top]
  intro c
  refine ⟨(Y⁻¹).val *ᵥ c, ?_⟩
  simp [mulVec_mulVec]
end WeilDeligneDictionary.WeilDeligneSymmetricPower
end
end
section
open Matrix LocalCorrespondence LocalCorrespondence.LF TotallyRealAndCMFunctoriality
noncomputable section
namespace WeilDeligneDictionary
open WeilDeligneSymmetricPower in
theorem WeilDeligneSymmetricPower.isSym_of {x : LF} {k : ℕ} {V V1 : WD x 2} {U U1 : WD x (k + 1)} (iV : V.Iso V1) (iU : U1.Iso U)
    (hρ : ∀ w, U1.ρ w = symPowerMatrix k (V1.ρ w)) (hN : U1.N = symPowerDerivation k V1.N) : V.IsSym k U := by
  obtain ⟨X, x1, x2⟩ := iV
  obtain ⟨Y, y1, y2⟩ := iU
  refine ⟨rfl, rfl, tC k X Y, span_range_tC_eq_top k X Y, fun a => ⟨fun σ => ?_, ?_, fun w => ?_⟩⟩
  · rw [tC_eq_mulVec_tM, tC_eq_mulVec_tM]
    exact congrArg _ (tM_comp_perm k (fun l => X.val *ᵥ a l) σ)
  · have e : ∀ i, (fun l => X.val *ᵥ Function.update a i (V.N *ᵥ a i) l) =
        Function.update (fun l => X.val *ᵥ a l) i (V1.N *ᵥ (X.val *ᵥ a i)) := fun i => by
      funext l
      by_cases c : l = i
      · subst c
        simp only [Function.update_self, mulVec_mulVec, x1]
      · simp only [Function.update_of_ne c]
    simp only [tC_eq_mulVec_tM, e]
    rw [mulVec_mulVec, y1, ← mulVec_mulVec, hN, symPowerLie_mulVec_symTensor, ← mulVecLin_apply, map_sum]
    rfl
  · have e : (fun l => X.val *ᵥ V.ρ w *ᵥ a l) = fun l => V1.ρ w *ᵥ (X.val *ᵥ a l) := by
      funext l
      simp only [mulVec_mulVec, x2]
    rw [tC_eq_mulVec_tM, tC_eq_mulVec_tM, mulVec_mulVec, y2, ← mulVec_mulVec, hρ, symPowerMatrix_mulVec_symTensor, e]
theorem pSym (hF : Flat) (hI : LocalCorrespondence.WeilDeligneParameterBijection) : LocalCorrespondence.WeilDeligneParameterSymPower := by
  rintro x M k V U ⟨V0, U0, f, p, hr, hn, q⟩
  have fU : U0.IsFrobeniusSemisimple := fun w hw => by
    rw [hr]
    exact WeilDeligneSymmetricPower.isSemisimple_symPowerMatrix k _ (f w hw)
  obtain ⟨V1, rfl⟩ := ((hF x M).2 2).2 V0 f
  obtain ⟨U1, rfl⟩ := ((hF x M).2 (k + 1)).2 U0 fU
  have iV : V.Iso V1 := ((hI x M 2).1 V V1).2 p.symm
  have iU : U1.Iso U := ((hI x M (k + 1)).1 U1 U).2 q
  refine WeilDeligneSymmetricPower.isSym_of iV iU (fun w => ?_) hn
  have := hr (M.θ w)
  simpa [LocalFieldModel.fl] using this
end WeilDeligneDictionary
end
end
section
open scoped Classical Matrix
open Module LinearMap Finset Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneDualParameter
open WeilDeligneTheory.P
section gen
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
variable {A N : End E V} {ν : E}

theorem map_ker (j : ℕ) : (ker (N ^ (j + 1))).map (N ^ j) = KerInfRangePow₂ N j := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, u, rfl⟩
    have : (N ^ (j + 1)) u = 0 := hu
    rw [pow_succ', Module.End.mul_apply] at this
    exact this
  · rintro ⟨h1, u, rfl⟩
    refine ⟨u, ?_, rfl⟩
    show (N ^ (j + 1)) u = 0
    rw [pow_succ', Module.End.mul_apply]
    exact h1

theorem ker_inf (j : ℕ) : ker (N ^ j) ⊓ ker (N ^ (j + 1)) = ker (N ^ j) := by
  refine inf_eq_left.2 fun v hv => ?_
  show (N ^ (j + 1)) v = 0
  rw [pow_succ', Module.End.mul_apply, show (N ^ j) v = 0 from hv, map_zero]

theorem traceOn_ker_inf_range_eq_ker_pow (h : A * N = ν • (N * A)) (hν : ν ≠ 0) (j : ℕ) :
    tO A (KerInfRangePow₂ N j) = ν ^ j * (tO A (ker (N ^ (j + 1))) - tO A (ker (N ^ j))) := by
  have hj : ν ^ j ≠ 0 := pow_ne_zero j hν
  have e := traceOn_eq_ker_inf_add_map (A' := (ν ^ j)⁻¹ • A) (N ^ j) (st_ker h hν (j + 1)) (fun v _ => by
    rw [LinearMap.smul_apply, rel_ap h j v, smul_smul, inv_mul_cancel₀ hj, one_smul])
  rw [ker_inf, map_ker, traceOn_smul (stable_kerInfRangePow h hν j)] at e
  rw [e]
  field_simp
  ring

theorem traceOn_ker_inf_range_eq_range_pow (h : A * N = ν • (N * A)) (hν : ν ≠ 0) (j : ℕ) :
    tO A (KerInfRangePow₂ N j) = tO A (LinearMap.range (N ^ j)) - ν⁻¹ * tO A (LinearMap.range (N ^ (j + 1))) := by
  rw [traceOn_eq_ker_add_inv_mul_map h hν (st_range h j), ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← pow_succ', KerInfRangePow₂]
  ring

theorem KK_neg_eq_self (j : ℕ) : KerInfRangePow₂ (-N) j = KerInfRangePow₂ N j := by
  rw [KerInfRangePow₂, KerInfRangePow₂, LinearMap.ker_neg]
  congr 1
  rcases j.even_or_odd with hj | hj
  · rw [hj.neg_pow]
  · rw [hj.neg_pow, LinearMap.range_neg]

end gen

variable {E : Type} [Field E] {n : ℕ}

theorem L_toMatrix (π : End E (Fin n → E)) : L (LinearMap.toMatrix' π) = π :=
  (Matrix.toLin'_apply' _).symm.trans (Matrix.toLin'_toMatrix' π)

theorem L_zero : L (0 : WeilDeligneTheory.Mat n E) = 0 := map_zero (Matrix.toLin' (R := E) (m := Fin n) (n := Fin n))

theorem L_neg (A : WeilDeligneTheory.Mat n E) : L (-A) = -L A := LinearMap.ext fun v => by simp

theorem vec_eq_zero {u : Fin n → E} (h : ∀ v, u ⬝ᵥ v = 0) : u = 0 := by
  funext i
  simpa [dotProduct_single] using h (Pi.single i 1)

theorem traceOn_ker_transpose (C M : WeilDeligneTheory.Mat n E) (h1 : IsStableUnderEnd (L C) (LinearMap.range (L M))) (h2 : IsStableUnderEnd (L Cᵀ) (ker (L Mᵀ))) :
    tO (L Cᵀ) (ker (L Mᵀ)) = C.trace - tO (L C) (LinearMap.range (L M)) := by
  obtain ⟨π, p1, p2⟩ := exists_proj (LinearMap.range (L M))
  set P := LinearMap.toMatrix' π with hPdef
  have hP : L P = π := L_toMatrix π
  have PM : P * M = M := L_inj (by
    rw [WeilDeligneTheory.P.L_mul, hP]; exact LinearMap.ext fun v => p2 _ ⟨v, rfl⟩)
  have PT : ∀ u, Mᵀ *ᵥ u = 0 → Pᵀ *ᵥ u = 0 := fun u hu => vec_eq_zero fun v => by
    obtain ⟨w, hw⟩ := p1 v
    have hv : P *ᵥ v = M *ᵥ w := by
      have : L P v = L M w := by rw [hP]; exact hw.symm
      exact this
    rw [mulVec_transpose, ← dotProduct_mulVec, hv, dotProduct_mulVec, ← mulVec_transpose, hu, zero_dotProduct]
  have q1 : ∀ v, L (1 - Pᵀ) v ∈ ker (L Mᵀ) := fun v => by
    show Mᵀ *ᵥ ((1 - Pᵀ) *ᵥ v) = 0
    rw [mulVec_mulVec, mul_sub, mul_one, ← transpose_mul, PM, sub_self, zero_mulVec]
  have q2 : ∀ u ∈ ker (L Mᵀ), L (1 - Pᵀ) u = u := fun u hu => by
    show (1 - Pᵀ) *ᵥ u = u
    rw [sub_mulVec, one_mulVec, PT u hu, sub_zero]
  rw [traceOn_eq_trace_mul_proj h2 q1 q2, traceOn_eq_trace_mul_proj h1 p1 p2, ← hP, ← WeilDeligneTheory.P.L_mul, ← WeilDeligneTheory.P.L_mul, L_trace, L_trace, mul_sub, mul_one,
    trace_sub, ← transpose_mul, Matrix.trace_transpose, Matrix.trace_transpose, trace_mul_comm C P]

theorem primitiveTrace_transpose (C N : WeilDeligneTheory.Mat n E) {μ : E} (hμ : μ ≠ 0) (h : C * N = μ • (N * C)) (j : ℕ) :
    pr (L Cᵀ) (L (-Nᵀ)) j = μ⁻¹ ^ j * pr (L C) (L N) j := by
  have hL : L C * L N = μ • (L N * L C) := by rw [← WeilDeligneTheory.P.L_mul, ← WeilDeligneTheory.P.L_mul, h, L_smul]
  have hT : Cᵀ * Nᵀ = μ⁻¹ • (Nᵀ * Cᵀ) := by
    have := congrArg transpose h
    rw [transpose_mul, transpose_smul, transpose_mul] at this
    rw [this, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hLT : L Cᵀ * L Nᵀ = μ⁻¹ • (L Nᵀ * L Cᵀ) := by rw [← WeilDeligneTheory.P.L_mul, ← WeilDeligneTheory.P.L_mul, hT, L_smul]
  have hR : ∀ i, tO (L Cᵀ) (ker (L Nᵀ ^ i)) = C.trace - tO (L C) (LinearMap.range (L N ^ i)) := fun i => by
    have := traceOn_ker_transpose C (N ^ i) (by rw [L_pow]; exact st_range hL i)
      (by rw [transpose_pow, L_pow]; exact st_ker hLT (inv_ne_zero hμ) i)
    simpa only [transpose_pow, L_pow] using this
  rw [pr, pr, L_neg, KK_neg_eq_self, KK_neg_eq_self, traceOn_ker_inf_range_eq_ker_pow hLT (inv_ne_zero hμ), traceOn_ker_inf_range_eq_ker_pow hLT (inv_ne_zero hμ), hR, hR, hR,
    traceOn_ker_inf_range_eq_range_pow hL hμ, traceOn_ker_inf_range_eq_range_pow hL hμ]
  ring

theorem aeval_tr (A : WeilDeligneTheory.Mat n E) (p : Polynomial E) : Polynomial.aeval Aᵀ p = (Polynomial.aeval A p)ᵀ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp [Algebra.algebraMap_eq_smul_one, transpose_pow]

theorem aeval_L (A : WeilDeligneTheory.Mat n E) (p : Polynomial E) : Polynomial.aeval (L A) p = L (Polynomial.aeval A p) :=
  Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := E) (n := Fin n)).toAlgHom A p

theorem isSemisimple_transpose (A : WeilDeligneTheory.Mat n E) (h : (L A).IsSemisimple) : (L Aᵀ).IsSemisimple := by
  have h0 : Polynomial.aeval A (minpoly E (L A)) = 0 := L_inj (by rw [← aeval_L, minpoly.aeval, L_zero])
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree ?_
  rw [aeval_L, aeval_tr, h0, transpose_zero, L_zero]

end WeilDeligneDictionary.WeilDeligneDualParameter
end
end
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open scoped Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneDualParameter
variable {x : LF} {n : ℕ}

theorem rho_inv_one (V : WD x n) (w : x.W) : V.ρ w⁻¹ = 1 ↔ V.ρ w = 1 :=
  ⟨fun h => by
    have := map_mul V.ρ w⁻¹ w
    rw [inv_mul_cancel, map_one, h, one_mul] at this
    exact this.symm,
   fun h => by
    have := map_mul V.ρ w⁻¹ w
    rw [inv_mul_cancel, map_one, h, mul_one] at this
    exact this.symm⟩

theorem rel_inv (V : WD x n) (w : x.W) : V.N * V.ρ w⁻¹ = nrm 1 w • (V.ρ w⁻¹ * V.N) := by
  calc V.N * V.ρ w⁻¹ = V.ρ w⁻¹ * (V.ρ w * V.N) * V.ρ w⁻¹ := by
        rw [← mul_assoc (V.ρ w⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
    _ = nrm 1 w • (V.ρ w⁻¹ * V.N) := by
        rw [V.rel w, mul_smul_comm, smul_mul_assoc]
        congr 1
        simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

def dualWeilDeligne (V : WD x n) : WD x n where
  ρ := { toFun := fun w => (V.ρ w⁻¹)ᵀ
         map_one' := by simp
         map_mul' := fun a b => by simp [_root_.mul_inv_rev, Matrix.transpose_mul] }
  N := -V.Nᵀ
  smooth := by
    have : {w : x.W | (V.ρ w⁻¹)ᵀ = 1} = {w | V.ρ w = 1} := by
      ext w
      show (V.ρ w⁻¹)ᵀ = 1 ↔ V.ρ w = 1
      rw [← rho_inv_one V w, ← Matrix.transpose_one, Matrix.transpose_inj, Matrix.transpose_one]
    exact this ▸ V.smooth
  nil := by
    obtain ⟨k, hk⟩ := V.nil
    exact ⟨k, by rw [neg_pow, ← Matrix.transpose_pow, hk, Matrix.transpose_zero, mul_zero]⟩
  rel w := by
    show (V.ρ w⁻¹)ᵀ * -V.Nᵀ = nrm 1 w • (-V.Nᵀ * (V.ρ w⁻¹)ᵀ)
    rw [mul_neg, neg_mul, ← Matrix.transpose_mul, rel_inv, Matrix.transpose_smul, Matrix.transpose_mul, smul_neg]
  ss w := isSemisimple_transpose _ (V.ss w⁻¹)

theorem dualWD_rho_eq_transpose_inv (V : WD x n) (w : x.W) : (dualWeilDeligne V).ρ w = (V.ρ w⁻¹)ᵀ := rfl
theorem dualWD_monodromy_eq_neg_transpose (V : WD x n) : (dualWeilDeligne V).N = -V.Nᵀ := rfl


theorem fl_dualWD_rho_eq_transpose_inv (M : LocalFieldModel x) (V : WD x n) (g : M.pt.W) : (M.fl (dualWeilDeligne V)).ρ g = ((M.fl V).ρ g⁻¹)ᵀ := by
  show (V.ρ (M.θ.symm g)⁻¹)ᵀ = (V.ρ (M.θ.symm g⁻¹))ᵀ
  rw [map_inv M.θ.symm g]

theorem par_dualWD_eq_dualP (M : LocalFieldModel x) (V : WD x n) : M.par (dualWeilDeligne V) = dualP (M.par V) := by
  refine WeilDeligneTheory.Z_inj WeilDeligneTheory.weil M.pt (funext fun t => funext fun g => ?_)
  rw [WeilDeligneTheory.Z_dual WeilDeligneTheory.weil]
  show WeilDeligneTheory.Z M.pt (M.fl (dualWeilDeligne V)).par t g = WeilDeligneTheory.Z M.pt (M.fl V).par t g⁻¹
  rw [WeilDeligneTheory.P.Z_par _ le_rfl, WeilDeligneTheory.P.Z_par _ le_rfl]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hg : g ∈ M.pt.W
  · have p1 := WeilDeligneTheory.P.prim_eq (M.fl (dualWeilDeligne V)) j ⟨g, hg⟩
    have p2 := WeilDeligneTheory.P.prim_eq (M.fl V) j (⟨g, hg⟩ : M.pt.W)⁻¹
    rw [Subgroup.coe_inv] at p2
    have e2 : (M.fl (dualWeilDeligne V)).N = -(M.fl V).Nᵀ := rfl
    rw [show g = ((⟨g, hg⟩ : M.pt.W) : G) from rfl, p1, p2, fl_dualWD_rho_eq_transpose_inv, e2,
      primitiveTrace_transpose _ _ (WeilDeligneTheory.P.nu_ne ℂ M.pt _) ((M.fl V).rel _), ← WeilDeligneTheory.P.nrm_neg]
    have hc : (((⟨g, hg⟩ : M.pt.W)⁻¹ : M.pt.W) : G) = g⁻¹ := rfl
    have hc' : ((⟨g, hg⟩ : M.pt.W) : G) = g := rfl
    rw [hc, hc', WeilDeligneTheory.nrm_inv WeilDeligneTheory.weil M.pt _ hg, WeilDeligneTheory.nrm_inv WeilDeligneTheory.weil M.pt _ hg, neg_neg, neg_neg]
    have e3 : WeilDeligneTheory.nrm M.pt.k M.pt.P (j : ℂ) g * WeilDeligneTheory.nrm M.pt.k M.pt.P (-((j : ℂ) / 2)) g =
        WeilDeligneTheory.nrm M.pt.k M.pt.P ((j : ℂ) / 2) g := by
      rw [← Pi.mul_apply (WeilDeligneTheory.nrm M.pt.k M.pt.P (j : ℂ)), ← WeilDeligneTheory.nrm_add WeilDeligneTheory.weil M.pt]
      congr 1; ring_nf
    rw [← e3]
    ring
  · have hg' : g⁻¹ ∉ M.pt.W := fun h => hg (inv_mem_iff.1 h)
    simp [WeilDeligneTheory.WeilDeligneRep₂.prim, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hg, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hg']

end WeilDeligneDictionary.WeilDeligneDualParameter

namespace WeilDeligneDictionary
open WeilDeligneDictionary.WeilDeligneDualParameter

theorem pDual : Flat → LocalCorrespondence.WeilDeligneParameterBijection → LocalCorrespondence.WeilDeligneParameterDual := by
  intro _ hI x M n V U
  rw [← par_dualWD_eq_dualP M V]
  constructor
  · rintro ⟨B, h1, h2⟩
    refine ((hI x M n).1 U (dualWeilDeligne V)).1 ⟨B, ?_, fun w => ?_⟩
    · rw [dualWD_monodromy_eq_neg_transpose, neg_mul, h1, neg_neg]
    · rw [dualWD_rho_eq_transpose_inv]
      calc (V.ρ w⁻¹)ᵀ * B.val = (V.ρ w⁻¹)ᵀ * ((V.ρ w)ᵀ * B.val * U.ρ w) := by rw [h2 w]
        _ = B.val * U.ρ w := by
          rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one,
            Matrix.transpose_one, one_mul]
  · intro h
    obtain ⟨X, h1, h2⟩ := ((hI x M n).1 U (dualWeilDeligne V)).2 h
    refine ⟨X, ?_, fun w => ?_⟩
    · rw [dualWD_monodromy_eq_neg_transpose] at h1
      rw [← h1, neg_mul, neg_neg]
    · have h3 := h2 w
      rw [dualWD_rho_eq_transpose_inv] at h3
      rw [mul_assoc, ← h3, ← mul_assoc, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel, map_one,
        Matrix.transpose_one, one_mul]

end WeilDeligneDictionary

end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc
open scoped Matrix Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.WeilDeligneConjugateParameter
open WeilDeligneTheory

theorem emb_conj (L : Type) [Field L] (ι ι' : Qb →+* L) : ∃ s : CharactersWithLocalConditions.G, ∀ z, ι z = ι' (s z) := by
  have : CharZero L := (RingHom.charZero_iff ι'.injective).1 inferInstance
  letI : Algebra ℚ L := DivisionRing.toRatAlgebra
  letI : Algebra Qb L := ι'.toAlgebra
  have : IsScalarTower ℚ Qb L := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have key := AlgHom.restrictNormal_commutes (ι.toRatAlgHom) Qb
  refine ⟨(ι.toRatAlgHom).restrictNormal' Qb, fun z => ?_⟩
  exact (key z).symm

variable {x y : Pt} {s s' : G}

theorem mem_dec (h : Ov x y s) (h' : Ov x y s') : s⁻¹ * s' ∈ x.D := by
  refine Subgroup.mem_inf.2 ⟨?_, mul_mem (inv_mem h.mem) h'.mem⟩
  show _ ∈ Dec _
  rw [mem_Dec, mul_smul, ← h'.eq, h.eq, inv_smul_smul]

theorem res_indep (h : Ov x y s) (h' : Ov x y s') : AutomorphicRepresentationsGL.resP x y s = AutomorphicRepresentationsGL.resP x y s' := by
  funext φ
  refine Z_inj weil y ?_
  funext t g
  show Z y (restrictParameter₂ x y s φ) t g = Z y (restrictParameter₂ x y s' φ) t g
  rw [Z_res weil h, Z_res weil h']
  by_cases hg : g ∈ y.W
  · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, ← Z_cls weil φ t (mem_dec h h') (s⁻¹ * g * s)]
    group
  · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg]

theorem ind_indep (h : Ov x y s) (h' : Ov x y s') : AutomorphicRepresentationsGL.indP x y s = AutomorphicRepresentationsGL.indP x y s' := by
  funext φ
  refine Z_inj weil x ?_
  funext t g
  obtain ⟨T, _, r, hr⟩ := h.reps weil
  show Z x (induceParameter₂ x y s φ) t g = Z x (induceParameter₂ x y s' φ) t g
  rw [← Z_cls weil (induceParameter₂ x y s φ) t (inv_mem (mem_dec h h')) g, Z_ind weil h hr, Z_ind weil h' hr]
  refine Finset.sum_congr rfl fun τ _ => ?_
  group

theorem res_one (x : Pt) (φ : Par x) : AutomorphicRepresentationsGL.resP x x 1 φ = φ := by
  have h : Ov x x 1 := ⟨le_rfl, one_mem _, by simp⟩
  refine Z_inj weil x ?_
  funext t g
  show Z x (restrictParameter₂ x x 1 φ) t g = _
  rw [Z_res weil h]
  by_cases hg : g ∈ x.W
  · rw [restrictConjCharacter_of_mem hg]; simp
  · rw [restrictConjCharacter_of_not_mem hg, Z_not _ _ _ hg]

def cjW (h : Ov x y s) {n : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ n) : WeilDeligneRep₂ y.k y.P ℂ n where
  ρ := V.ρ.comp (cjH s y.W x.W fun _ hg => (h.memW weil).1 (h.leW weil hg))
  N := V.N
  smooth := V.smooth.cj _ fun _ hg => h.memI.1 (h.leI hg)
  nil := V.nil
  rel w := by
    have e := h.nrm weil 1 w.2
    simp only [nrm, mul_one, Complex.cpow_intCast] at e
    have r := V.rel (cjH s y.W x.W (fun _ hg => (h.memW weil).1 (h.leW weil hg)) w)
    rw [e]
    exact r

theorem par_conjWeilDeligne (h : Ov x y s) {n : ℕ} (V : WeilDeligneRep₂ x.k x.P ℂ n) : (cjW h V).par = AutomorphicRepresentationsGL.resP x y s V.par := by
  refine Z_inj weil y ?_
  funext t g
  show _ = Z y (restrictParameter₂ x y s V.par) t g
  rw [Z_res weil h]
  by_cases hg : g ∈ y.W
  · rw [restrictConjCharacter_of_mem hg, WeilDeligneTheory.P.Z_par _ le_rfl, WeilDeligneTheory.P.Z_par _ le_rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := WeilDeligneTheory.P.prim_eq (cjW h V) j ⟨g, hg⟩
    have e' : V.prim j (s⁻¹ * g * s) = _ := WeilDeligneTheory.P.prim_eq V j
      (cjH s y.W x.W (fun _ hg => (h.memW weil).1 (h.leW weil hg)) ⟨g, hg⟩)
    have e2 : (cjW h V).prim j g = V.prim j (s⁻¹ * g * s) := e.trans e'.symm
    rw [e2, h.nrm weil _ hg]
  · rw [restrictConjCharacter_of_not_mem hg, Z_not _ _ _ hg]

end WeilDeligneDictionary.WeilDeligneConjugateParameter
namespace WeilDeligneDictionary
open WeilDeligneDictionary.WeilDeligneConjugateParameter

theorem indep : Indep :=
  ⟨fun L _ ι ι' => emb_conj L ι ι', fun _ _ _ _ h h' => ⟨res_indep h h', ind_indep h h'⟩, res_one⟩

theorem pRes : Flat → LocalCorrespondence.WeilDeligneParameterBijection → ModelExtensionCompat → LocalCorrespondence.ParameterRestrictionCompat := by
  intro hF hI hO x y e M M' s hov n V U
  obtain ⟨ho, -, him⟩ := hO x y e M M' s hov
  obtain ⟨U0, hU0⟩ := ((hF y M').2 n).2 (cjW ho (M.fl V)) fun w _ => V.ss _
  have hp : M'.par U0 = AutomorphicRepresentationsGL.resP M.pt M'.pt s (M.par V) := by
    show (M'.fl U0).par = _
    rw [hU0, par_conjWeilDeligne]
  have hN : U0.N = V.N := congrArg WeilDeligneTheory.WeilDeligneRep₂.N hU0
  have hm : ∀ w' : y.W, s⁻¹ * (M'.θ w' : CharactersWithLocalConditions.G) * s ∈ M.pt.W := fun w' =>
    (ho.memW WeilDeligneTheory.weil).1 (ho.leW WeilDeligneTheory.weil (M'.θ w').2)
  have hρ : ∀ w' : y.W, U0.ρ w' = V.ρ (M.θ.symm ⟨_, hm w'⟩) := fun w' => by
    have := congrArg (fun A => A.ρ (M'.θ w')) hU0
    simp only [LocalCorrespondence.LocalFieldModel.fl, WeilDeligneConjugateParameter.cjW, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at this
    exact this
  have hI' : ∀ w' : y.W, e.Im w' (M.θ.symm ⟨_, hm w'⟩) := fun w' => by
    rw [him]; simp [mul_assoc]
  rw [← hp, eq_comm, ← (hI y M' n).1 U0 U]
  constructor
  · rintro ⟨X, h1, h2⟩
    refine ⟨X, by rw [hN]; exact h1, fun w' => ?_⟩
    rw [hρ]; exact h2 _ _ (hI' w')
  · rintro ⟨X, h1, h2⟩
    refine ⟨X, by rw [← hN]; exact h1, fun w' w hw => ?_⟩
    have e1 : M.θ.symm ⟨_, hm w'⟩ = w := by
      rw [MulEquiv.symm_apply_eq]
      ext1
      show s⁻¹ * (M'.θ w' : CharactersWithLocalConditions.G) * s = _
      rw [(him w' w).1 hw]
      simp [mul_assoc]
    rw [← e1, ← hρ]; exact h2 w'

end WeilDeligneDictionary
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace WeilDeligneDictionary.InductionFrobeniusSemisimple
section blk
variable {T : Type} [Fintype T] {m n : ℕ}
def bdL : (T → Mat m ℂ) →ₗ[ℂ] Matrix (T × Fin m) (T × Fin m) ℂ where
  toFun f := Matrix.of fun p q => if p.1 = q.1 then f p.1 p.2 q.2 else 0
  map_add' f g := by
    ext p q
    by_cases h : p.1 = q.1 <;> simp [h]
  map_smul' c f := by
    ext p q
    by_cases h : p.1 = q.1 <;> simp [h]
theorem blockDiag_apply₂ (f : T → Mat m ℂ) (p q : T × Fin m) :
    bdL f p q = if p.1 = q.1 then f p.1 p.2 q.2 else 0 := rfl
theorem mul_blockDiag_apply {ι : Type} (A : Matrix ι (T × Fin m) ℂ) (f : T → Mat m ℂ) (a : ι) (t' : T) (j : Fin m) :
    (A * bdL f) a (t', j) = ∑ l, A a (t', l) * f t' l j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiag_apply₂]
  rw [Finset.sum_eq_single t']
  · simp
  · intro b _ hb
    simp [hb]
  · simp
theorem blockDiag_mul_apply {ι : Type} (f : T → Mat m ℂ) (A : Matrix (T × Fin m) ι ℂ) (t : T) (i : Fin m) (b : ι) :
    (bdL f * A) (t, i) b = ∑ l, f t i l * A (t, l) b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiag_apply₂]
  rw [Finset.sum_eq_single t]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp
def bd : (T → Mat m ℂ) →ₐ[ℂ] Matrix (T × Fin m) (T × Fin m) ℂ :=
  AlgHom.ofLinearMap bdL
    (by
      ext ⟨t, i⟩ ⟨t', j⟩
      by_cases h : t = t'
      · subst h
        simp [blockDiag_apply₂, Matrix.one_apply]
      · simp [blockDiag_apply₂, Matrix.one_apply, h])
    (fun f g => by
      ext ⟨t, i⟩ ⟨t', j⟩
      rw [mul_blockDiag_apply]
      by_cases h : t = t'
      · subst h
        simp [blockDiag_apply₂, Matrix.mul_apply]
      · simp [blockDiag_apply₂, h])
theorem bd_apply (f : T → Mat m ℂ) : bd f = bdL f := rfl
theorem aeval_L (A : Mat n ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval (P.L A) p = Matrix.toLinAlgEquiv' (Polynomial.aeval A p) :=
  Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n)).toAlgHom A p
theorem isSemisimple_reindex_blockDiag (e : T × Fin m ≃ Fin n) (f : T → Mat m ℂ) (hf : ∀ t, (P.L (f t)).IsSemisimple) :
    (P.L (Matrix.reindexAlgEquiv ℂ ℂ e (bd f))).IsSemisimple := by
  have h0 : (∏ t, minpoly ℂ (P.L (f t))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun t _ => minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have hd : ∀ t, minpoly ℂ (P.L (f t)) ∣ UniqueFactorizationMonoid.radical (∏ t, minpoly ℂ (P.L (f t))) :=
    fun t => (UniqueFactorizationMonoid.dvd_radical_iff (hf t).minpoly_squarefree.isRadical h0).2
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))
  have ha : ∀ t, Polynomial.aeval (f t) (UniqueFactorizationMonoid.radical (∏ t, minpoly ℂ (P.L (f t)))) = 0 := by
    intro t
    obtain ⟨c, hc⟩ := hd t
    apply (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin m)).injective
    rw [← aeval_L, hc, map_mul, minpoly.aeval, zero_mul, map_zero]
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (UniqueFactorizationMonoid.squarefree_radical (a := ∏ t, minpoly ℂ (P.L (f t)))) ?_
  generalize UniqueFactorizationMonoid.radical (∏ t, minpoly ℂ (P.L (f t))) = p at ha
  have e3 : Polynomial.aeval f p = 0 := funext fun t =>
    (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ : T => Mat m ℂ) t) f p).symm.trans (ha t)
  have e1 := Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom (bd f) p
  have e2 := Polynomial.aeval_algHom_apply bd f p
  rw [e3, map_zero] at e2
  rw [aeval_L]
  have e4 : Polynomial.aeval (Matrix.reindexAlgEquiv ℂ ℂ e (bd f)) p = 0 := by
    refine e1.trans ?_
    rw [e2, map_zero]
  rw [e4, map_zero]
end blk
end WeilDeligneDictionary.InductionFrobeniusSemisimple
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneDictionary.InductionFrobeniusSemisimple
variable {x y : Pt} {s : G} {m n : ℕ} {T : Type} [Fintype T] {r : T → G}
def cj (h : Ov x y s) : x.W →* WW x.k y.P where
  toFun g := ⟨s * g * s⁻¹, (h.memW weil).2 (by simp [mul_assoc])⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp [mul_assoc]
theorem coe_weilConj (h : Ov x y s) (w : x.W) : ((cj h w : WW x.k y.P) : G) = s * w * s⁻¹ := rfl
theorem deg_mul' (h : Ov x y s) {a b : G} (ha : a ∈ WW x.k y.P) (hb : b ∈ WW x.k y.P) :
    deg x.k y.P (a * b) = deg x.k y.P a + deg x.k y.P b := weil.mul h.mid a ha b hb
theorem deg_inv' (h : Ov x y s) {a : G} (ha : a ∈ WW x.k y.P) : deg x.k y.P a⁻¹ = -deg x.k y.P a :=
  weil_deg_inv₂ weil h.mid ha
theorem deg_pow' (h : Ov x y s) {a : G} (ha : a ∈ WW x.k y.P) (j : ℕ) :
    deg x.k y.P (a ^ j) = j * deg x.k y.P a := by
  have := weil_deg_zpow₃ weil h.mid ha j
  rw [zpow_natCast] at this
  exact this
theorem deg_one' (h : Ov x y s) : deg x.k y.P 1 = 0 :=
  (weil.ker h.mid 1 (one_mem _)).1.2 (one_mem _)
theorem deg_weilConj (h : Ov x y s) (w : x.W) : deg x.k y.P (cj h w : WW x.k y.P) = deg x.k x.P w := by
  rw [h.deg weil, coe_weilConj]
  simp [mul_assoc]
theorem q_ne (x : Pt) : (x.q : ℂ) ≠ 0 := by
  have := (weil.phi x).2.2.1
  exact_mod_cast (by omega : x.q ≠ 0)
theorem q_y (h : Ov x y s) {u : G} (hu : u ∈ y.W) :
    (y.q : ℂ) ^ deg y.k y.P u = (x.q : ℂ) ^ deg x.k y.P u := by
  obtain ⟨f, -, h1, h2, -⟩ := (weil.sub _ _ h.mid_le).2
  rw [show deg x.k y.P u = _ from h2 u hu, show y.q = _ from h1, show h.mid.q = x.q from h.q, Nat.cast_pow,
    zpow_mul, zpow_natCast]
def cc (x y : Pt) (r : T → G) (t : T) : ℂ := (x.q : ℂ) ^ (-deg x.k y.P (r t))
def InducedMonodromyMatrix (x : Pt) (r : T → G) (V : WeilDeligneRep₂ y.k y.P ℂ m) : Matrix (T × Fin m) (T × Fin m) ℂ :=
  bdL fun t => cc x y r t • V.N
theorem rel_T (h : Ov x y s) (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) (g : WW x.k y.P) :
    inducedMatrixRep₃ hr V.ρ g * InducedMonodromyMatrix x r V = (x.q : ℂ) ^ deg x.k y.P g • (InducedMonodromyMatrix x r V * inducedMatrixRep₃ hr V.ρ g) := by
  ext ⟨t, i⟩ ⟨t', j⟩
  rw [Matrix.smul_apply, InducedMonodromyMatrix, mul_blockDiag_apply, blockDiag_mul_apply]
  have e1 : ∀ a b, inducedMatrixRep₃ hr V.ρ g (t, a) (t', b) = subgroupExtendByZero₃ V.ρ ((r t)⁻¹ * g * r t') a b := fun _ _ => rfl
  simp only [e1]
  by_cases hu : (r t)⁻¹ * g * r t' ∈ y.W
  · rw [subgroupExtendByZero_of_mem₂ _ hu, ← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_smul, Matrix.smul_mul,
      V.rel ⟨_, hu⟩, q_y h hu]
    have hS : ∀ t, r t ∈ WW x.k y.P := hr.mem
    have hd : deg x.k y.P ((r t)⁻¹ * g * r t') = -deg x.k y.P (r t) + deg x.k y.P g + deg x.k y.P (r t') := by
      rw [deg_mul' h (mul_mem (inv_mem (hS t)) g.2) (hS t'), deg_mul' h (inv_mem (hS t)) g.2, deg_inv' h (hS t)]
    have key : cc x y r t' * (x.q : ℂ) ^ deg x.k y.P ((r t)⁻¹ * g * r t') =
        (x.q : ℂ) ^ deg x.k y.P g * cc x y r t := by
      unfold cc
      rw [← zpow_add₀ (q_ne x), ← zpow_add₀ (q_ne x), hd]
      congr 1
      ring
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, key]
  · rw [subgroupExtendByZero_of_not_mem _ hu]
    simp
def rT (h : Ov x y s) (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) :
    x.W →* Matrix (T × Fin m) (T × Fin m) ℂ := (inducedMatrixRep₃ hr V.ρ).comp (cj h)
theorem inducedRho_eq_one_of_mem_inertia (h : Ov x y s) (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) {N : Fld}
    (hn : (Gal N).Normal) (hy : Gal N ≤ Gal y.k) (h1 : ∀ g : y.W, (g : G) ∈ LocalInertiaGroup y.k y.P → (g : G) ∈ Gal N → V.ρ g = 1)
    (g : x.W) (u : (g : G) ∈ LocalInertiaGroup x.k x.P) (v : (g : G) ∈ Gal N) : rT h hr V g = 1 := by
  have u' : s * (g : G) * s⁻¹ ∈ LocalInertiaGroup x.k y.P := h.memI.2 (by simpa [mul_assoc] using u)
  have v' : s * (g : G) * s⁻¹ ∈ Gal N := hn.conj_mem _ v s
  show inducedMatrixRep₃ hr V.ρ (cj h g) = 1
  rw [← map_one (inducedMatrixRep₃ hr V.ρ)]
  ext p q
  have k1 : (r p.1)⁻¹ * (s * (g : G) * s⁻¹) * r p.1 ∈ Gal N := by simpa using hn.conj_mem _ v' (r p.1)⁻¹
  have k2 : (r p.1)⁻¹ * (s * (g : G) * s⁻¹) * r p.1 ∈ LocalInertiaGroup y.k y.P := ⟨by
    show _ ∈ Ine y.P
    have hd : r p.1 • y.P = y.P := mem_Dec.1 ((weil.le h.mid).2 (hr.mem _)).1
    rw [← mem_Ine_smul, hd]; exact u'.1, hy k1⟩
  have := subgroupExtendByZero_coe_mul V.ρ ⟨_, (weil.le y).1 k2⟩ ((r p.1)⁻¹ * r q.1)
  rw [h1 ⟨_, (weil.le y).1 k2⟩ k2 k1, one_mul] at this
  simp only [inducedMatrixRep₃, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, OneMemClass.coe_one, mul_one, ← this, coe_weilConj]
  simp [mul_assoc]
theorem isNilpotent_inducedMonodromy (V : WeilDeligneRep₂ y.k y.P ℂ m) : IsNilpotent (InducedMonodromyMatrix (T := T) x r V) := by
  obtain ⟨k, hk⟩ := V.nil
  have hf : IsNilpotent (fun t => cc x y r t • V.N : T → Mat m ℂ) :=
    ⟨k, funext fun t => by simp [smul_pow, hk]⟩
  exact hf.map (bd (T := T) (m := m))
variable (e : T × Fin m ≃ Fin n)
def InducedWeilDeligne₂ (h : Ov x y s) (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) : WeilDeligneRep₂ x.k x.P ℂ n where
  ρ := (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp (rT h hr V)
  N := Matrix.reindexAlgEquiv ℂ ℂ e (InducedMonodromyMatrix x r V)
  smooth := by
    obtain ⟨N, a, a'⟩ := V.smooth
    obtain ⟨M, m1, m2, m3, m4⟩ := exists_normal_gal_le_gal a y.fd
    refine ⟨M, m1, fun g u v => ?_⟩
    have := inducedRho_eq_one_of_mem_inertia h hr V m2 m4 (fun g u v => a' g u (m3 v)) g u v
    simp [this]
  nil := (isNilpotent_inducedMonodromy V).map (Matrix.reindexAlgEquiv ℂ ℂ e)
  rel w := by
    have := rel_T h hr V (cj h w)
    rw [deg_weilConj] at this
    show Matrix.reindexAlgEquiv ℂ ℂ e (rT h hr V w) * Matrix.reindexAlgEquiv ℂ ℂ e (InducedMonodromyMatrix x r V) =
      _ • (Matrix.reindexAlgEquiv ℂ ℂ e (InducedMonodromyMatrix x r V) * Matrix.reindexAlgEquiv ℂ ℂ e (rT h hr V w))
    rw [← map_mul, ← map_mul, ← map_smul]
    exact congrArg _ this
theorem UU_rho_eq_reindex_indR (h : Ov x y s) (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) (w : x.W) :
    (InducedWeilDeligne₂ e h hr V).ρ w = Matrix.reindexAlgEquiv ℂ ℂ e (inducedMatrixRep₃ hr V.ρ (cj h w)) := rfl
theorem frobeniusSemisimple_induced (h : Ov x y s) (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) (hF : V.IsFrobeniusSemisimple) :
    (InducedWeilDeligne₂ e h hr V).IsFrobeniusSemisimple := by
  intro w hw
  have hfi : (y.W.subgroupOf (WW x.k y.P)).FiniteIndex := by
    obtain ⟨_, _, _, _, hfi, _⟩ := (weil.sub _ _ h.mid_le).2
    exact hfi
  have hp : (cj h w) ^ (y.W.subgroupOf (WW x.k y.P)).normalCore.index ∈
      (y.W.subgroupOf (WW x.k y.P)).normalCore := Subgroup.pow_index_mem _ _
  have he : (y.W.subgroupOf (WW x.k y.P)).normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  generalize (y.W.subgroupOf (WW x.k y.P)).normalCore.index = c at hp he
  have hd : deg x.k x.P w ≠ 0 := fun e => hw ((weil.ker x _ w.2).1.1 e)
  have hu : ∀ t, (r t)⁻¹ * ((cj h w ^ c : WW x.k y.P) : G) * r t ∈ y.W := fun t => by
    have := (Subgroup.normalCore_normal _).conj_mem _ hp (⟨r t, hr.mem t⟩ : WW x.k y.P)⁻¹
    have := Subgroup.normalCore_le _ this
    simpa using Subgroup.mem_subgroupOf.1 this
  have hb : inducedMatrixRep₃ hr V.ρ (cj h w ^ c) = bd fun t => V.ρ ⟨_, hu t⟩ := by
    ext ⟨t, i⟩ ⟨t', j⟩
    rw [bd_apply, blockDiag_apply₂]
    show subgroupExtendByZero₃ V.ρ ((r t)⁻¹ * ((cj h w ^ c : WW x.k y.P) : G) * r t') i j = _
    by_cases e : t = t'
    · subst e
      rw [subgroupExtendByZero_of_mem₂ _ (hu t)]
      simp
    · rw [subgroupExtendByZero_of_not_mem]
      · simp [e]
      · intro hc
        refine e (hr.inj _ _ ?_)
        simpa [mul_assoc] using mul_mem (inv_mem (hu t)) hc
  have hss : ∀ t, (P.L (V.ρ ⟨_, hu t⟩)).IsSemisimple := fun t => hF _ fun hI => by
    have h0 := (weil.ker h.mid _ (h.leW weil (hu t))).1.2 (h.leI hI)
    have hS := hr.mem t
    have h1 : deg x.k y.P ((r t)⁻¹ * ((cj h w ^ c : WW x.k y.P) : G) * r t) =
        -deg x.k y.P (r t) + c * deg x.k x.P w + deg x.k y.P (r t) := by
      rw [deg_mul' h (mul_mem (inv_mem hS) (Subtype.prop _)) hS, deg_mul' h (inv_mem hS) (Subtype.prop _),
        deg_inv' h hS, Subgroup.coe_pow, deg_pow' h (Subtype.prop _), deg_weilConj]
    have h2 : (c : ℤ) * deg x.k x.P w = 0 := by
      have : deg x.k y.P ((r t)⁻¹ * ((cj h w ^ c : WW x.k y.P) : G) * r t) = 0 := h0
      omega
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact he (by exact_mod_cast h3)
    · exact hd h3
  refine P.isSemisimple_of_isUnit_of_pow (A := P.L ((InducedWeilDeligne₂ e h hr V).ρ w)) ((Group.isUnit w).map (P.ToEndHom₂ (InducedWeilDeligne₂ e h hr V).ρ)) he ?_
  rw [← P.L_pow, ← map_pow, UU_rho_eq_reindex_indR, map_pow, hb]
  exact isSemisimple_reindex_blockDiag e _ hss
end WeilDeligneDictionary.InductionFrobeniusSemisimple
end
end
end
section
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneDictionary.InductionFrobeniusSemisimple
variable {x y : Pt} {s : G} {m n : ℕ} {T : Type} [Fintype T] {r : T → G}
def blockInclusionMatrix (m : ℕ) (t0 : T) : Matrix (T × Fin m) (Fin m) ℂ :=
  Matrix.of fun p l => if p.1 = t0 then (1 : Mat m ℂ) p.2 l else 0
theorem ind_j (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) {t0 : T} (h0 : r t0 = 1)
    (g : WW x.k y.P) (t : T) (i l : Fin m) :
    (inducedMatrixRep₃ hr V.ρ g * blockInclusionMatrix m t0) (t, i) l = subgroupExtendByZero₃ V.ρ ((r t)⁻¹ * g) i l := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockInclusionMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single t0]
  · have e1 : ∀ a, inducedMatrixRep₃ hr V.ρ g (t, i) (t0, a) = subgroupExtendByZero₃ V.ρ ((r t)⁻¹ * g) i a := fun a => by
      show subgroupExtendByZero₃ V.ρ ((r t)⁻¹ * g * r t0) i a = _
      rw [h0, mul_one]
    simp [e1, Matrix.one_apply]
  · intro b _ hb
    simp [hb]
  · simp
theorem NT_mul_jT_eq_jT_mul_monodromy (V : WeilDeligneRep₂ y.k y.P ℂ m) {t0 : T} (h0 : cc x y r t0 = 1) :
    InducedMonodromyMatrix x r V * blockInclusionMatrix m t0 = blockInclusionMatrix m t0 * V.N := by
  ext ⟨t, i⟩ l
  rw [InducedMonodromyMatrix, blockDiag_mul_apply]
  by_cases e : t = t0
  · subst e
    simp [blockInclusionMatrix, Matrix.mul_apply, Matrix.one_apply, h0]
  · simp [blockInclusionMatrix, Matrix.mul_apply, e]
theorem rho_j (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) {t0 : T} (h0 : r t0 = 1)
    (g : WW x.k y.P) (hg : (g : G) ∈ y.W) :
    inducedMatrixRep₃ hr V.ρ g * blockInclusionMatrix m t0 = blockInclusionMatrix m t0 * V.ρ ⟨g, hg⟩ := by
  ext ⟨t, i⟩ l
  rw [ind_j hr V h0]
  by_cases e : t = t0
  · subst e
    rw [h0]
    simp [blockInclusionMatrix, Matrix.mul_apply, Matrix.one_apply, subgroupExtendByZero_of_mem₂ _ hg]
  · rw [subgroupExtendByZero_of_not_mem]
    · simp [blockInclusionMatrix, Matrix.mul_apply, e]
    · intro hc
      refine e (hr.inj _ _ ?_)
      rw [h0, mul_one]
      simpa [mul_assoc] using mul_mem hc (inv_mem hg)
variable (e : T × Fin m ≃ Fin n)
theorem UU_monodromy_eq_reindex_NT (h : Ov x y s) (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) :
    (InducedWeilDeligne₂ e h hr V).N = Matrix.reindexAlgEquiv ℂ ℂ e (InducedMonodromyMatrix x r V) := rfl
theorem R_mul {k : ℕ} (A : Matrix (T × Fin m) (T × Fin m) ℂ) (B : Matrix (T × Fin m) (Fin k) ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ e A * Matrix.reindex e (Equiv.refl _) B =
      Matrix.reindex e (Equiv.refl _) (A * B) := by
  simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
  exact Matrix.submatrix_mul_equiv _ _ _ _ _
theorem R_mul' {k : ℕ} (B : Matrix (T × Fin m) (Fin k) ℂ) (C : Matrix (Fin k) (Fin k) ℂ) :
    Matrix.reindex e (Equiv.refl _) B * C = Matrix.reindex e (Equiv.refl _) (B * C) := by
  ext i j
  simp [Matrix.mul_apply]
theorem span_T (h : Ov x y s) (hr : Reps (WW x.k y.P) y.W r) (V : WeilDeligneRep₂ y.k y.P ℂ m) {t0 : T} (h0 : r t0 = 1) :
    ⨆ w, LinearMap.range ((InducedWeilDeligne₂ e h hr V).ρ w * Matrix.reindex e (Equiv.refl _) (blockInclusionMatrix m t0)).mulVecLin = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ' v]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  obtain ⟨⟨t, i⟩, rfl⟩ := e.surjective a
  refine Submodule.mem_iSup_of_mem ⟨s⁻¹ * r t * s, (h.memW weil).1 (hr.mem t)⟩ ⟨Pi.single i 1, ?_⟩
  have hc : ((cj h ⟨s⁻¹ * r t * s, (h.memW weil).1 (hr.mem t)⟩ : WW x.k y.P) : G) = r t := by
    rw [coe_weilConj]
    simp [mul_assoc]
  funext b
  obtain ⟨⟨t', i'⟩, rfl⟩ := e.surjective b
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, UU_rho_eq_reindex_indR, R_mul]
  simp only [Matrix.col_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  rw [ind_j hr V h0, hc]
  by_cases ht : t' = t
  · subst ht
    have h1 : subgroupExtendByZero₃ V.ρ 1 = 1 := by
      rw [subgroupExtendByZero_of_mem₂ _ (one_mem _)]
      exact map_one V.ρ
    rw [inv_mul_cancel, h1]
    simp [Matrix.one_apply, Pi.single_apply]
  · rw [subgroupExtendByZero_of_not_mem _ fun c => ht (hr.inj _ _ c)]
    simp [ht]
end WeilDeligneDictionary.InductionFrobeniusSemisimple
namespace WeilDeligneDictionary
theorem inducedWeilDeligneExistence_holds : InducedWeilDeligneExistence := by
  intro x y s m V h hF
  obtain ⟨T, _, r0, hr0⟩ := h.reps weil
  obtain ⟨t0, ht0⟩ := hr0.ex 1 (one_mem _)
  have ha : (r0 t0)⁻¹ ∈ WW x.k y.P := h.leW weil (by simpa using ht0)
  have hr := hr0.mul_left ha
  have h1 : (r0 t0)⁻¹ * r0 t0 = 1 := by simp
  have hc : InductionFrobeniusSemisimple.cc x y (fun t => (r0 t0)⁻¹ * r0 t) t0 = 1 := by
    simp [InductionFrobeniusSemisimple.cc, InductionFrobeniusSemisimple.deg_one' h]
  have hcard : Fintype.card (T × Fin m) = y.W.relIndex (WW x.k y.P) * m := by simp [hr.card]
  refine ⟨InductionFrobeniusSemisimple.InducedWeilDeligne₂ (Fintype.equivFinOfCardEq hcard) h hr V,
    Matrix.reindex (Fintype.equivFinOfCardEq hcard) (Equiv.refl _) (InductionFrobeniusSemisimple.blockInclusionMatrix m t0),
    InductionFrobeniusSemisimple.frobeniusSemisimple_induced _ h hr V hF, ⟨?_, fun w' w e => ?_⟩, InductionFrobeniusSemisimple.span_T _ h hr V h1⟩
  · rw [InductionFrobeniusSemisimple.UU_monodromy_eq_reindex_NT, InductionFrobeniusSemisimple.R_mul, InductionFrobeniusSemisimple.R_mul', InductionFrobeniusSemisimple.NT_mul_jT_eq_jT_mul_monodromy V hc]
  · have hg : ((InductionFrobeniusSemisimple.cj h w : WW x.k y.P) : G) ∈ y.W := by
      rw [InductionFrobeniusSemisimple.coe_weilConj, ← e]
      exact w'.2
    rw [InductionFrobeniusSemisimple.UU_rho_eq_reindex_indR, InductionFrobeniusSemisimple.R_mul, InductionFrobeniusSemisimple.R_mul', InductionFrobeniusSemisimple.rho_j hr V h1 _ hg]
    congr 3
    exact Subtype.ext (by rw [InductionFrobeniusSemisimple.coe_weilConj, e])
end WeilDeligneDictionary
end
end
section
namespace WeilDeligneDictionary.Fin1
theorem pSum : LocalCorrespondence.PSum := WeilDeligneDictionary.pSum flat pIso
theorem parameterTwistCompat_holds : ParameterTwistCompat := WeilDeligneDictionary.parameterTwistCompat_of_flat flat pIso
theorem parameterTensorCompat_holds : LocalCorrespondence.ParameterTensorCompat := WeilDeligneDictionary.parameterTensorCompat_of_flat flat pIso
theorem pDual : LocalCorrespondence.WeilDeligneParameterDual := WeilDeligneDictionary.pDual flat pIso
theorem pSym : LocalCorrespondence.WeilDeligneParameterSymPower := WeilDeligneDictionary.pSym flat pIso
theorem pIrr : ParameterIrreducibleCompat := WeilDeligneDictionary.pIrr flat
theorem parameterSpecialCompat_holds : ParameterSpecialCompat := WeilDeligneDictionary.parameterSpecialCompat_of_tensorCompat flat pIso pIrr parameterTensorCompat_holds
theorem pSp : LocalCorrespondence.PSp := WeilDeligneDictionary.pSp flat pIso pIrr parameterSpecialCompat_holds
theorem parameterTemperedCompat_holds : ParameterTemperedCompat := WeilDeligneDictionary.parameterTemperedCompat_of_flat flat pIso pSum pSp
theorem pUnr : ParameterUnramifiedCompat := WeilDeligneDictionary.pUnr flat pIso
theorem pLE : LocalCorrespondence.ParameterLFactorCompat := WeilDeligneDictionary.pLE flat
theorem pEps : EpsilonDetFrobeniusIndependence := WeilDeligneDictionary.pEps flat
theorem ovFact : ModelExtensionCompat := WeilDeligneDictionary.ovFact LocalCorrespondence.resInj
theorem pRes : LocalCorrespondence.ParameterRestrictionCompat := WeilDeligneDictionary.pRes flat pIso ovFact
theorem pInd : LocalCorrespondence.ParameterInductionCompat := WeilDeligneDictionary.pInd flat pIso pSum ovFact inducedWeilDeligneExistence_holds indPar
end WeilDeligneDictionary.Fin1
end
