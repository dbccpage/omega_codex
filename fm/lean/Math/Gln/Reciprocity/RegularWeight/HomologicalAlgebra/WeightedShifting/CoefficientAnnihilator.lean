import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Mathlib
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.IdealAnnihilatesCohomology
open ArithmeticGroupCohomology.HochschildSerrePairMaps
theorem smul_coh {T G : Type} [CommRing T] [Group G] (A : Rep T G) (t : T) (ht : ∀ v : A.V, t • v = 0) (n : ℕ)
    (x : groupCohomology A n) : t • x = 0 := by
  induction x using groupCohomology_induction_on with
  | h z =>
    have hz : t • z = 0 := by
      apply (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance
      rw [map_smul, map_zero]
      funext γ
      exact ht _
    rw [← map_smul, hz, map_zero]
variable {T Γ : Type} [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal]
theorem step (I : Ideal T) (n : ℕ) : ∀ M : Rep T Γ,
    (∀ b c, b + 1 + c = n → ∀ t ∈ I, ∀ z : groupCohomology (cohomologyQuotientRep N M (b + 1)) c, t • z = 0) →
    ∀ t ∈ I ^ n, ∀ x : groupCohomology M n, t • x ∈ LinearMap.range ((inflationRepMap N M).coh n) := by
  induction n with
  | zero => exact fun M _ t _ x => inf_surj N M _
  | succ n ih =>
    intro M h t ht
    rw [pow_succ] at ht
    refine Submodule.mul_induction_on ht (fun r hr s hs x => ?_) (fun u v hu hv x => ?_)
    · obtain ⟨y, rfl⟩ := ((dimensionShiftShortExact M).ex1 n x).1 (groupCohomology_coind_succ_eq_zero M n _)
      obtain ⟨a, ha⟩ := ih (shift M) (fun b c e u hu z =>
        coh_inj (cohomologyQuotientConnecting N (dimensionShiftShortExact M) (b + 1)) ⟨dimensionShift_res_connecting_injective N M b, dimensionShift_res_connecting_surjective N M (b + 1)⟩ c _ (by
          rw [map_smul]
          exact h (b + 1) c (by omega) u hu _)) r hr y
      rw [mul_comm, mul_smul, ← map_smul, ← ha, ← map_smul, ← map_smul]
      refine lowStep N M n _ ?_
      rw [map_smul]
      exact h 0 n (by omega) s hs _
    · rw [add_smul]
      exact Submodule.add_mem _ (hu x) (hv x)
end WeightedShifting.IdealAnnihilatesCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting.CohomologyVanishingBijection
open ArithmeticGroupCohomology.HochschildSerrePairMaps
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem coh_sub (A : Rep T Γ) [Subsingleton A.V] (n : ℕ) : Subsingleton (groupCohomology A n) := by
  have hc : ∀ z : cocycles A n, z = 0 := fun z =>
    (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance (Subsingleton.elim _ _)
  refine ⟨fun x y => ?_⟩
  induction x using groupCohomology_induction_on with
  | h z =>
    induction y using groupCohomology_induction_on with
    | h w => rw [hc z, hc w]

theorem sub_of_zero {X : Type} [AddCommGroup X] (h : ∀ x : X, x = 0) : Subsingleton X :=
  ⟨fun a b => (h a).trans (h b).symm⟩

theorem zero_of_N (N : Subgroup Γ) [N.Normal] (M : Rep T Γ)
    (h : ∀ b, Subsingleton (groupCohomology (Rep.res N.subtype M) b)) (n : ℕ) :
    Subsingleton (groupCohomology M n) := by
  obtain ⟨G, h0, hn, hG⟩ := filt N n M
  have hs : ∀ b c, Subsingleton (groupCohomology (cohomologyQuotientRep N M b) c) := fun b c => by
    haveI : Subsingleton (cohomologyQuotientRep N M b).V := h b
    exact coh_sub _ c
  have key : ∀ b ≤ n, G b = ⊥ := by
    intro b
    induction b with
    | zero =>
      intro _
      rw [h0, LinearMap.range_eq_bot]
      ext x
      simp [Subsingleton.elim x 0]
    | succ b ih =>
      intro hb
      obtain ⟨R, hR, hR'⟩ := hG b (n - (b + 1)) (by omega)
      rw [eq_bot_iff]
      intro v hv
      obtain ⟨a, ha⟩ := hR v hv
      rw [Subsingleton.elim a 0] at ha
      have := hR' v ha
      rwa [ih (by omega)] at this
  have := key n le_rfl
  rw [hn] at this
  exact sub_of_zero fun x => by
    have hx : x ∈ (⊤ : Submodule T (groupCohomology M n)) := trivial
    rw [this] at hx
    exact (Submodule.mem_bot T).1 hx

variable {A B C : Rep T Γ}

theorem bij_of_zero (E : RepShortExact A B C) (h : ∀ n, Subsingleton (groupCohomology C n)) (n : ℕ) :
    Function.Bijective (E.i.coh n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · cases n with
    | zero =>
      apply cohomologyZeroIncl_injective A
      apply E.inj
      rw [← cohomologyZeroIncl_coh, hx, map_zero, map_zero, map_zero]
    | succ n =>
      obtain ⟨c, rfl⟩ := (E.ex1 n x).1 hx
      rw [Subsingleton.elim c 0, map_zero]
  · exact (E.ex2 n y).1 (Subsingleton.elim _ _)

theorem zero_of_bij (E : RepShortExact A B C) (h : ∀ n, Function.Bijective (E.i.coh n)) (n : ℕ) :
    Subsingleton (groupCohomology C n) := by
  refine sub_of_zero fun x => ?_
  have h1 : E.dl n x = 0 := (h (n + 1)).1 (by
    rw [map_zero]
    exact (E.ex1 n (E.dl n x)).2 ⟨x, rfl⟩)
  obtain ⟨y, rfl⟩ := (E.ex3 n x).1 h1
  obtain ⟨w, rfl⟩ := (h n).2 y
  exact (E.ex2 n _).2 ⟨w, rfl⟩

end WeightedShifting.CohomologyVanishingBijection
end
end
section
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LeftCosetSum
open Classical
variable {S G : Type} [CommRing S] [Group G] (K : Subgroup G)

def leftCosetCoeffSum (g : G) (x : MonoidAlgebra S G) : S :=
  ∑ h ∈ x.coeff.support.filter (fun h => g⁻¹ * h ∈ K), x.coeff h

theorem csum_eq_sum_ite (g : G) (x : MonoidAlgebra S G) :
    leftCosetCoeffSum K g x = x.coeff.sum (fun h c => if g⁻¹ * h ∈ K then c else 0) := by
  rw [leftCosetCoeffSum, Finset.sum_filter]; rfl

theorem csum_map_add (g : G) (x y : MonoidAlgebra S G) : leftCosetCoeffSum K g (x + y) = leftCosetCoeffSum K g x + leftCosetCoeffSum K g y := by
  rw [csum_eq_sum_ite, csum_eq_sum_ite, csum_eq_sum_ite, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

theorem csum_map_zero (g : G) : leftCosetCoeffSum K g (0 : MonoidAlgebra S G) = 0 := by
  rw [csum_eq_sum_ite]; simp

theorem leftCosetCoeffSum_sub (g : G) (x y : MonoidAlgebra S G) : leftCosetCoeffSum K g (x - y) = leftCosetCoeffSum K g x - leftCosetCoeffSum K g y := by
  rw [eq_sub_iff_add_eq, ← csum_map_add, sub_add_cancel]

theorem csum_single_eq_ite (g m : G) (c : S) :
    leftCosetCoeffSum K g (MonoidAlgebra.single m c) = if g⁻¹ * m ∈ K then c else 0 := by
  rw [csum_eq_sum_ite, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem leftCosetCoeffSum_mul_single (g : G) {k : G} (hk : k ∈ K) (c : MonoidAlgebra S G) :
    leftCosetCoeffSum K g (c * MonoidAlgebra.single k 1) = leftCosetCoeffSum K g c := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp [csum_map_zero]
  | add x y hx hy => rw [add_mul, csum_map_add, csum_map_add, hx, hy]
  | single m r =>
    rw [MonoidAlgebra.single_mul_single, mul_one, csum_single_eq_ite, csum_single_eq_ite, ← mul_assoc,
      Subgroup.mul_mem_cancel_right _ hk]

theorem csum_eq_zero_of_mem_ideal (g : G) {x : MonoidAlgebra S G} (hx : x ∈ (Level.triv S K).ideal) : leftCosetCoeffSum K g x = 0 := by
  suffices H : ∀ c, leftCosetCoeffSum K g (c * x) = 0 by simpa using H 1
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    intro c
    have e : ((Level.triv S K).χ k).val = 1 := rfl
    show leftCosetCoeffSum K g (c * (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 ((Level.triv S K).χ k).val)) = 0
    rw [e, mul_sub, leftCosetCoeffSum_sub, leftCosetCoeffSum_mul_single K g (show k.1 ∈ K from k.2), ← MonoidAlgebra.one_def,
      mul_one, sub_self]
  | zero => intro c; rw [mul_zero, csum_map_zero]
  | add y z _ _ hy hz => intro c; rw [mul_add, csum_map_add, hy, hz, add_zero]
  | smul a y _ hy => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hy _

def rep (h : G) : G := (QuotientGroup.mk h : G ⧸ K).out

theorem rep_mk (h : G) : (QuotientGroup.mk (rep K h) : G ⧸ K) = QuotientGroup.mk h :=
  Quotient.out_eq' _

theorem rep_inv_mul (h : G) : (rep K h)⁻¹ * h ∈ K := QuotientGroup.eq.1 (rep_mk K h)

theorem rep_eq_iff (h g : G) : rep K h = rep K g ↔ (QuotientGroup.mk h : G ⧸ K) = QuotientGroup.mk g := by
  constructor
  · intro e; rw [← rep_mk K h, e, rep_mk]
  · intro e; unfold rep; rw [e]

def push (x : MonoidAlgebra S G) : MonoidAlgebra S G :=
  x.coeff.sum fun h c => MonoidAlgebra.single (rep K h) c

theorem push_add (x y : MonoidAlgebra S G) : push K (x + y) = push K x + push K y := by
  unfold push; rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [MonoidAlgebra.single_add])

theorem sub_push_mem (x : MonoidAlgebra S G) : x - push K x ∈ (Level.triv S K).ideal := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [push]
  | add x y hx hy =>
    rw [push_add, add_sub_add_comm]; exact add_mem hx hy
  | single m r =>
    have e : push K (MonoidAlgebra.single m r) = MonoidAlgebra.single (rep K m) r := by
      unfold push; rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    have e2 : MonoidAlgebra.single m r - MonoidAlgebra.single (rep K m) r =
        MonoidAlgebra.single (rep K m) r *
          (MonoidAlgebra.single ((rep K m)⁻¹ * m) 1 - MonoidAlgebra.single 1 ((Level.triv S K).χ
            ⟨(rep K m)⁻¹ * m, rep_inv_mul K m⟩).val) := by
      have e3 : ((Level.triv S K).χ ⟨(rep K m)⁻¹ * m, rep_inv_mul K m⟩).val = 1 := rfl
      rw [e3, mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one,
        mul_inv_cancel_left]
    rw [e, e2]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨_, rep_inv_mul K m⟩, rfl⟩)

theorem push_eq_zero (x : MonoidAlgebra S G) (H : ∀ g : G, leftCosetCoeffSum K g x = 0) : push K x = 0 := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  have e : (push K x).coeff g = ∑ h ∈ x.coeff.support, if rep K h = g then x.coeff h else 0 := by
    unfold push Finsupp.sum
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [e, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hg : rep K g = g
  · have hc : ∀ h, (if rep K h = g then x.coeff h else 0) = if g⁻¹ * h ∈ K then x.coeff h else 0 := by
      intro h
      have : rep K h = g ↔ g⁻¹ * h ∈ K := by
        rw [← QuotientGroup.eq, ← rep_eq_iff, hg]; exact ⟨fun e => e.symm, fun e => e.symm⟩
      simp only [this]
    rw [Finset.sum_congr rfl fun h _ => hc h, ← Finset.sum_filter]
    exact H g
  · refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg]
    intro e
    apply hg
    rw [← e, rep_eq_iff, ← rep_mk K h, e]

theorem mem_iff (x : MonoidAlgebra S G) :
    x ∈ (Level.triv S K).ideal ↔ ∀ g : G, leftCosetCoeffSum K g x = 0 := by
  refine ⟨fun hx g => csum_eq_zero_of_mem_ideal K g hx, fun H => ?_⟩
  have := sub_push_mem K x
  rwa [push_eq_zero K x H, sub_zero] at this

end LeftCosetSum
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace CongruenceExtension
open ArithmeticGroupCohomology (Level)
section gen
variable {R G : Type} [CommRing R] [Group G]
theorem cong_mul (L : Level R G) {x x' y y' : MonoidAlgebra R G} (hx : x - x' ∈ L.ideal) (hy : y - y' ∈ L.ideal)
    (h : y ∈ L.hecke) : x * y - x' * y' ∈ L.ideal := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by noncomm_ring
  rw [e]; exact add_mem (h _ hx) (L.ideal.mul_mem_left _ hy)
end gen
variable {R : Type} [CommRing R] {σ : Type} {T : Type} [CommRing T] [Algebra R T]
  {G H P : Type} [Group G] [Group H] [Group P]
theorem extend (L1 : Level R G) (L2 : Level R H) (ι : P →* G) (π : P →* H)
    (A : L1.Act (MvPolynomial σ R)) (B : L2.Act T) (φ : MvPolynomial σ R →ₐ[R] T)
    (gen : ∀ n, ∃ y : MonoidAlgebra R P, A.op (MvPolynomial.X n) - MonoidAlgebra.mapDomain ι y ∈ L1.ideal ∧
      B.op (φ (MvPolynomial.X n)) - MonoidAlgebra.mapDomain π y ∈ L2.ideal) :
    ∃ o : MvPolynomial σ R → MonoidAlgebra R P, (∀ t, A.op t - MonoidAlgebra.mapDomain ι (o t) ∈ L1.ideal) ∧
      ∀ t, B.op (φ t) - MonoidAlgebra.mapDomain π (o t) ∈ L2.ideal := by
  classical
  let ιa := MonoidAlgebra.mapDomainAlgHom R R ι
  let πa := MonoidAlgebra.mapDomainAlgHom R R π
  have ex : ∀ s, ∃ y : MonoidAlgebra R P, A.op s - ιa y ∈ L1.ideal ∧ B.op (φ s) - πa y ∈ L2.ideal := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C c =>
      refine ⟨algebraMap R _ c, ?_, ?_⟩
      · rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq]; exact A.alg c
      · rw [AlgHom.commutes, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact B.alg c
    | add s t hs ht =>
      obtain ⟨y, h2, h3⟩ := hs
      obtain ⟨z, k2, k3⟩ := ht
      refine ⟨y + z, ?_, ?_⟩
      · rw [map_add]
        have e : A.op (s + t) - (ιa y + ιa z) = (A.op (s + t) - (A.op s + A.op t)) + (A.op s - ιa y) + (A.op t - ιa z) := by
          abel
        rw [e]; exact add_mem (add_mem (A.add s t) h2) k2
      · rw [map_add, map_add]
        have e : B.op (φ s + φ t) - (πa y + πa z) = (B.op (φ s + φ t) - (B.op (φ s) + B.op (φ t))) +
          (B.op (φ s) - πa y) + (B.op (φ t) - πa z) := by abel
        rw [e]; exact add_mem (add_mem (B.add _ _) h3) k3
    | mul_X s n hs =>
      obtain ⟨y, h2, h3⟩ := hs
      obtain ⟨x, g2, g3⟩ := gen n
      refine ⟨y * x, ?_, ?_⟩
      · rw [map_mul]
        have e : A.op (s * MvPolynomial.X n) - ιa y * ιa x = (A.op (s * MvPolynomial.X n) - A.op s * A.op (MvPolynomial.X n)) +
          (A.op s * A.op (MvPolynomial.X n) - ιa y * ιa x) := by abel
        rw [e]
        exact add_mem (A.mul _ _) (cong_mul _ h2 g2 (A.mem _))
      · rw [map_mul, map_mul]
        have e : B.op (φ s * φ (MvPolynomial.X n)) - πa y * πa x = (B.op (φ s * φ (MvPolynomial.X n)) -
          B.op (φ s) * B.op (φ (MvPolynomial.X n))) + (B.op (φ s) * B.op (φ (MvPolynomial.X n)) - πa y * πa x) := by abel
        rw [e]
        exact add_mem (B.mul _ _) (cong_mul _ h3 g3 (B.mem _))
  choose y hy using ex
  exact ⟨y, fun t => (hy t).1, fun t => (hy t).2⟩
end CongruenceExtension
end WeightedShifting
end
end
section
open Matrix Module
noncomputable section
namespace WeightedShifting.IsotropicSubspaceRank
variable {E ι : Type} [Field E] [Fintype ι] [DecidableEq ι]

theorem dot_perp (U U' : Submodule E (ι → E)) (h : ∀ u ∈ U, ∀ u' ∈ U', u' ⬝ᵥ u = 0) :
    finrank E U + finrank E U' ≤ Fintype.card ι := by
  have hle : U'.map (dotProductEquiv E ι).toLinearMap ≤ U.dualAnnihilator := by
    rintro _ ⟨u', hu', rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    exact h u hu u' hu'
  have h1 := Submodule.finrank_mono hle
  rw [LinearEquiv.finrank_map_eq] at h1
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

variable [StarRing E]

def conjugateSubmodule (W : Submodule E (ι → E)) : Submodule E (ι → E) where
  carrier := {x | star x ∈ W}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, star_add] at *
    exact W.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, star_smul] at *
    exact W.smul_mem _ hx

theorem finrank_conjugateSubmodule (W : Submodule E (ι → E)) : finrank E (conjugateSubmodule W) = finrank E W := by
  let j : W ≃+ conjugateSubmodule W :=
    { toFun := fun w => ⟨star w.1, show star (star w.1) ∈ W by rw [star_star]; exact w.2⟩
      invFun := fun x => ⟨star x.1, x.2⟩
      left_inv := fun w => Subtype.ext (star_star _)
      right_inv := fun x => Subtype.ext (star_star _)
      map_add' := fun a b => Subtype.ext (star_add _ _) }
  have := rank_eq_of_equiv_equiv (star : E → E) j (Function.Involutive.bijective star_star)
    (fun r m => Subtype.ext (star_smul r m.1))
  unfold Module.finrank
  rw [this]

theorem iso_le (S : Matrix ι ι E) (hS : S * S = 1) (W : Submodule E (ι → E))
    (h : ∀ v ∈ W, ∀ w ∈ W, star v ⬝ᵥ (S *ᵥ w) = 0) : 2 * finrank E W ≤ Fintype.card ι := by
  have hinj : Function.Injective S.mulVecLin := by
    intro a b e
    have e' : S *ᵥ (S *ᵥ a) = S *ᵥ (S *ᵥ b) := by
      simp only [Matrix.mulVecLin_apply] at e; rw [e]
    simpa [Matrix.mulVec_mulVec, hS] using e'
  have h1 := dot_perp (conjugateSubmodule W) (W.map S.mulVecLin) (by
    rintro u hu _ ⟨w, hw, rfl⟩
    rw [dotProduct_comm]
    have := h (star u) hu w hw
    rwa [star_star] at this)
  rw [finrank_conjugateSubmodule, (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm] at h1
  omega

end WeightedShifting.IsotropicSubspaceRank
end
end
section
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SelectionMatrixOfMap
variable {S : Type} [CommRing S] {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
def sel (f : β → α) : Matrix α β S := fun i k => if i = f k then 1 else 0
theorem mul_sel_apply (f : β → α) (M : Matrix α α S) (i : α) (k : β) : (M * (sel f : Matrix α β S)) i k = M i (f k) := by
  simp [sel, Matrix.mul_apply]
theorem sel_mul_apply (f : β → α) (hf : Function.Injective f) (N : Matrix β β S) (k' k : β) : ((sel f : Matrix α β S) * N) (f k') k = N k' k := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k']
  · simp [sel]
  · intro j _ hj; simp [sel, hf.ne (Ne.symm hj)]
  · simp
theorem sel_mul_apply_eq_zero (f : β → α) (N : Matrix β β S) (i : α) (hi : ∀ k', i ≠ f k') (k : β) : ((sel f : Matrix α β S) * N) i k = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ => by simp [sel, hi j]
theorem sel_transpose_mul_sel (f : β → α) (hf : Function.Injective f) : (sel f : Matrix α β S)ᵀ * (sel f : Matrix α β S) = 1 := by
  ext k1 k2
  rw [Matrix.mul_apply, Finset.sum_eq_single (f k1)]
  · by_cases h : k1 = k2
    · subst h; simp [sel]
    · simp [sel, hf.ne h, Matrix.one_apply, h]
  · intro j _ hj; simp [sel, hj]
  · simp
theorem squareProjection_mul (f : β → α) (M : Matrix α α S) (k : β) (j : α) : ((sel f : Matrix α β S)ᵀ * M) k j = M (f k) j := by
  simp [sel, Matrix.mul_apply]
theorem mul_squareProjection (f : β → α) (hf : Function.Injective f) (N : Matrix β β S) (k k' : β) : (N * (sel f : Matrix α β S)ᵀ) k (f k') = N k k' := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k']
  · simp [sel]
  · intro j _ hj; simp [sel, hf.ne (Ne.symm hj)]
  · simp
theorem mul_sel_transpose_apply_eq_zero (f : β → α) (N : Matrix β β S) (k : β) (j : α) (hj : ∀ k', j ≠ f k') : (N * (sel f : Matrix α β S)ᵀ) k j = 0 := by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ => by simp [sel, hj l]
theorem sel_map_mulVec_apply {T : Type} [CommRing T] (φ : S → T) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) (f : β → α) (hf : Function.Injective f)
    (v : β → T) (k : β) : ((sel f : Matrix α β S).map φ *ᵥ v) (f k) = v k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_eq_single k]
  · simp [sel, hφ1]
  · intro j _ hj; simp [sel, hf.ne (Ne.symm hj), hφ0]
  · simp
theorem map_sel_mulVec_apply_eq_zero {T : Type} [CommRing T] (φ : S → T) (hφ0 : φ 0 = 0) (f : β → α) (v : β → T) (i : α) (hi : ∀ k', i ≠ f k') :
    ((sel f : Matrix α β S).map φ *ᵥ v) i = 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact Finset.sum_eq_zero fun j _ => by simp [sel, hi j, hφ0]
theorem vec_squareProjection {T : Type} [CommRing T] (φ : S → T) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) (f : β → α) (v : α → T) (k : β) :
    ((sel f : Matrix α β S)ᵀ.map φ *ᵥ v) k = v (f k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (f k)]
  · simp [sel, hφ1]
  · intro j _ hj; simp [sel, hj, hφ0]
  · simp
end SelectionMatrixOfMap
end WeightedShifting
end
end
