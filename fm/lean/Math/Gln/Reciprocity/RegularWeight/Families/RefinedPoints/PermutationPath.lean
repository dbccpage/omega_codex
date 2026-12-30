import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.LocalDataOverP
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedBlockLimits
section

open scoped Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
namespace EigenvalueSwapOrdering
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp)

def eigenvalueNormalizingConstant (lam : Em → Fin m → ℤ) (v : Pd.V) (i : ℕ) : Qp p :=
  ((p : Qp p) ^ Pd.f v) ^ (i * (i - 1) / 2) *
    ∏ δ ∈ Pd.T v, Pd.π v δ ^ PeriodModule.partialWeightSum (fun a : Fin m => lam (Pd.em v δ) a.rev) i

theorem aU_eq_eigenvalueNormalizingConstant_mul (lam : Em → Fin m → ℤ) (u : Tp → Qp p) (v : Pd.V) (i : ℕ) :
    Pd.aU lam u v i = eigenvalueNormalizingConstant Pd lam v i * u (Pd.tU v i) := by
  unfold PlacesOverPData.aU eigenvalueNormalizingConstant; ring

theorem cst_ne (lam : Em → Fin m → ℤ) (hπ : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0) (v : Pd.V) (i : ℕ) :
    eigenvalueNormalizingConstant Pd lam v i ≠ 0 := by
  unfold eigenvalueNormalizingConstant
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_))
    (Finset.prod_ne_zero_iff.2 fun δ hδ => zpow_ne_zero _ (hπ v δ hδ))
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem cst_zero (lam : Em → Fin m → ℤ) (v : Pd.V) : eigenvalueNormalizingConstant Pd lam v 0 = 1 := by
  simp [eigenvalueNormalizingConstant, PeriodModule.partialWeightSum]

def familyOfTorusValues (b : Pd.V → ℕ → Qp p) (t : Tp) : Qp p :=
  ∏ v, ∏ i : Fin (m + 1), (if i.val = 0 then 1 else b v i) ^ Pd.ex t v i

variable {Pd}

theorem familyOfTorusValues_tU (hex : ∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0)
    (b : Pd.V → ℕ → Qp p) (v : Pd.V) (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ m) : familyOfTorusValues Pd b (Pd.tU v i) = b v i := by
  have e := hex v ⟨i, by omega⟩
  simp only at e
  unfold familyOfTorusValues
  simp_rw [e _ _ (by omega : 0 < i)]
  rw [Finset.prod_eq_single v (fun v' _ hv => Finset.prod_eq_one fun i' _ => by simp [hv]) (by simp)]
  rw [Finset.prod_eq_single (⟨i, by omega⟩ : Fin (m + 1)) (fun i' _ hi => by simp [hi]) (by simp)]
  simp only [and_self, if_true, pow_one]
  rw [if_neg (by omega)]

theorem familyOfTorusValues_tU_zero (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) (b : Pd.V → ℕ → Qp p) (v : Pd.V) :
    familyOfTorusValues Pd b (Pd.tU v 0) = 1 := by
  simp [familyOfTorusValues, eq_zero_of_refineMap_eq_zero_of_cocycle]

theorem familyOfTorusValues_tU_fin (hex : ∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0)
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) (b : Pd.V → ℕ → Qp p) (v : Pd.V) (i : Fin (m + 1)) :
    familyOfTorusValues Pd b (Pd.tU v i) = if i.val = 0 then 1 else b v i := by
  split_ifs with h
  · rw [h]; exact familyOfTorusValues_tU_zero eq_zero_of_refineMap_eq_zero_of_cocycle b v
  · exact familyOfTorusValues_tU hex b v i (by omega) (by omega)

theorem mulU_familyOfTorusValues (hex : ∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0)
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) (b : Pd.V → ℕ → Qp p) : Pd.IsMultiplicativelyDetermined (familyOfTorusValues Pd b) := by
  refine ⟨fun v => familyOfTorusValues_tU_zero eq_zero_of_refineMap_eq_zero_of_cocycle b v, fun t => ?_⟩
  simp_rw [familyOfTorusValues_tU_fin hex eq_zero_of_refineMap_eq_zero_of_cocycle b]
  rfl

theorem mulU_ext {u u' : Tp → Qp p} (hu : Pd.IsMultiplicativelyDetermined u) (hu' : Pd.IsMultiplicativelyDetermined u')
    (h : ∀ v i, 1 ≤ i → i ≤ m → u (Pd.tU v i) = u' (Pd.tU v i)) : u = u' := by
  funext t
  rw [hu.2 t, hu'.2 t]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => ?_
  congr 1
  by_cases h0 : i.val = 0
  · rw [h0, hu.1, hu'.1]
  · exact h v i (by omega) (by omega)

theorem real (lam : Em → Fin m → ℤ) (hπ : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0)
    (hex : ∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0)
    (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0) (A : Pd.V → ℕ → Qp p) (hA : ∀ v, A v 0 = 1) :
    ∃ u, Pd.IsMultiplicativelyDetermined u ∧ ∀ v, ∀ i ≤ m, Pd.aU lam u v i = A v i := by
  refine ⟨familyOfTorusValues Pd (fun v i => A v i / eigenvalueNormalizingConstant Pd lam v i), mulU_familyOfTorusValues hex eq_zero_of_refineMap_eq_zero_of_cocycle _, fun v i hi => ?_⟩
  rw [aU_eq_eigenvalueNormalizingConstant_mul]
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [familyOfTorusValues_tU_zero eq_zero_of_refineMap_eq_zero_of_cocycle, cst_zero, hA, mul_one]
  · rw [familyOfTorusValues_tU hex _ v i h hi]
    field_simp [cst_ne Pd lam hπ v i]

def intIndicator₂ (I : Finset (Fin m)) (l : Fin m) : ℤ := if l ∈ I then 1 else 0

theorem prod_ind (α : Fin m → Qp p) (I : Finset (Fin m)) : ∏ l ∈ I, α l = ∏ l, α l ^ intIndicator₂ I l := by
  have : ∀ l, α l ^ intIndicator₂ I l = if l ∈ I then α l else 1 := fun l => by unfold intIndicator₂; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem ind_eq {q : Qp p} {α : Fin m → Qp p} (hα : ∀ l, α l ≠ 0)
    (hind : ∀ (c : Fin m → ℤ) (e : ℤ), ∏ l, α l ^ c l = q ^ e → c = 0) {c d : Fin m → ℤ} {e : ℤ}
    (h : ∏ l, α l ^ c l = q ^ e * ∏ l, α l ^ d l) : c = d := by
  have hD : ∏ l, α l ^ d l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hα l)
  refine sub_eq_zero.1 (hind (c - d) e ?_)
  have : ∏ l, α l ^ (c - d) l = (∏ l, α l ^ c l) / ∏ l, α l ^ d l := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun l _ => zpow_sub₀ (hα l) _ _
  rw [this, h]
  field_simp

theorem ind_inj {I J : Finset (Fin m)} (h : intIndicator₂ I = intIndicator₂ J) : I = J := by
  ext l
  have := congrFun h l
  unfold intIndicator₂ at this
  split_ifs at this <;> simp_all

end EigenvalueSwapOrdering
end ChangeOfWeight
end
end
section

open scoped Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
namespace EigenvalueSwapOrdering
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def initialProduct₂ (θ : Fin m → Qp p) (i : ℕ) : Qp p := ∏ l : Fin m, if l.val < i then θ l else 1

theorem pre_zero (θ : Fin m → Qp p) : initialProduct₂ θ 0 = 1 := by simp [initialProduct₂]

theorem pre_succ (θ : Fin m → Qp p) (k : ℕ) (hk : k < m) : initialProduct₂ θ (k + 1) = initialProduct₂ θ k * θ ⟨k, hk⟩ := by
  unfold initialProduct₂
  have : ∀ l : Fin m, (if l.val < k + 1 then θ l else 1) =
      (if l.val < k then θ l else 1) * (if l = ⟨k, hk⟩ then θ l else 1) := by
    intro l
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | simp
  rw [Finset.prod_congr rfl (fun l _ => this l), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

theorem pre_ne (θ : Fin m → Qp p) (hθ : ∀ l, θ l ≠ 0) (i : ℕ) : initialProduct₂ θ i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => by split_ifs <;> simp [hθ l]

def adjacentSwap (j : ℕ) (hj : j + 1 < m) : Equiv.Perm (Fin m) := Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩

theorem pre_adj (θ : Fin m → Qp p) (j : ℕ) (hj : j + 1 < m) (k : ℕ) (hk : k ≠ j + 1) :
    initialProduct₂ (fun l => θ (adjacentSwap j hj l)) k = initialProduct₂ θ k := by
  unfold initialProduct₂
  have key : ∀ l : Fin m, (adjacentSwap j hj l).val < k ↔ l.val < k := by
    intro l
    unfold adjacentSwap
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; simp only; omega
    · subst h2; simp only; omega
    · exact Iff.rfl
  conv_rhs => rw [← Equiv.prod_comp (adjacentSwap j hj)]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [key l]

theorem adj_j (j : ℕ) (hj : j + 1 < m) : adjacentSwap j hj ⟨j, by omega⟩ = ⟨j + 1, hj⟩ := by
  simp [adjacentSwap]

theorem genAdj (σ : Equiv.Perm (Fin m)) :
    σ ∈ Submonoid.closure {τ | ∃ j, ∃ h : j + 1 < m, τ = adjacentSwap j h} := by
  cases m with
  | zero => rw [Subsingleton.elim σ 1]; exact Submonoid.one_mem _
  | succ n =>
    refine Submonoid.closure_mono ?_ (by rw [Equiv.Perm.mclosure_swap_castSucc_succ n]; trivial)
    rintro _ ⟨i, rfl⟩
    exact ⟨i.val, by omega, rfl⟩

end EigenvalueSwapOrdering
end ChangeOfWeight
end
end
section

open scoped Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
namespace EigenvalueSwapOrdering
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] {Pd : PlacesOverPData p m R Em Tp}
  {lam : Em → Fin m → ℤ} {α : Pd.V → Fin m → Qp p}

section
variable (hπ : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0)
  (hex : ∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0)
  (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0)

include hπ in
theorem ord_unique {o : Pd.V → Equiv.Perm (Fin m)} {u u' : Tp → Qp p} (h : Pd.Ord lam α o u)
    (h' : Pd.Ord lam α o u') : u = u' :=
  mulU_ext h.1 h'.1 fun v i _ hi => by
    have := (h.2 v i hi).trans (h'.2 v i hi).symm
    rw [aU_eq_eigenvalueNormalizingConstant_mul, aU_eq_eigenvalueNormalizingConstant_mul] at this
    exact mul_left_cancel₀ (cst_ne Pd lam hπ v i) this

include hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle in
theorem ord_exists (o : Pd.V → Equiv.Perm (Fin m)) : ∃ u, Pd.Ord lam α o u := by
  obtain ⟨u, hu, hA⟩ := real (Pd := Pd) lam hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle (fun v i => initialProduct₂ (fun l => α v (o v l)) i)
    (fun v => pre_zero _)
  exact ⟨u, hu, fun v i hi => hA v i hi⟩

include hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle in
theorem step (hα : Pd.Ind α) {o : Pd.V → Equiv.Perm (Fin m)} {u : Tp → Qp p} (hu : Pd.Ord lam α o u)
    (v : Pd.V) (j : ℕ) (hj : j + 1 < m) :
    ∃ u', Pd.Ord lam α (Function.update o v (o v * adjacentSwap j hj)) u' ∧ Pd.IsAdjacentSwap lam u u' := by
  obtain ⟨u', hu'⟩ := ord_exists hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle (lam := lam) (α := α) (Function.update o v (o v * adjacentSwap j hj))
  set θ : Fin m → Qp p := fun l => α v (o v l) with hθ
  have hA : ∀ k ≤ m, Pd.aU lam u v k = initialProduct₂ θ k := fun k hk => hu.2 v k hk
  have hA' : ∀ k ≤ m, Pd.aU lam u' v k = initialProduct₂ (fun l => θ (adjacentSwap j hj l)) k := by
    intro k hk
    rw [hu'.2 v k hk]
    simp only [initialProduct₂, hθ, Function.update_self, Equiv.Perm.mul_apply]
  have hθ0 : ∀ l, θ l ≠ 0 := fun l => (hα v).1 _
  refine ⟨u', hu', hu.1, hu'.1, ?_, v, j + 1, by omega, hj, ?_, ?_, ?_⟩
  · intro v₁ k hk h
    have := hu.2 v₁ k hk
    rw [aU_eq_eigenvalueNormalizingConstant_mul, h, mul_zero] at this
    exact pre_ne (fun l => α v₁ (o v₁ l)) (fun l => (hα v₁).1 _) k this.symm
  · intro e _ _ h
    simp only [Nat.add_sub_cancel] at h
    rw [hA _ (by omega), hA _ (by omega), hA _ (by omega), pre_succ θ (j + 1) hj, pre_succ θ j (by omega)] at h
    set a := initialProduct₂ θ j
    set x := θ ⟨j, by omega⟩
    set y := θ ⟨j + 1, hj⟩
    have ha : a ≠ 0 := pre_ne θ hθ0 j
    have hx : x = ((p : Qp p) ^ Pd.f v) ^ e * y := by
      have h3 : a * a * x ≠ 0 := mul_ne_zero (mul_ne_zero ha ha) (hθ0 _)
      refine mul_left_cancel₀ h3 ?_
      linear_combination h
    have hc := ind_eq (hα v).1 (hα v).2 (c := intIndicator₂ {o v ⟨j, by omega⟩}) (d := intIndicator₂ {o v ⟨j + 1, hj⟩}) (e := e)
      (by rw [← prod_ind, ← prod_ind, Finset.prod_singleton, Finset.prod_singleton]; exact hx)
    have h4 := (o v).injective (Finset.singleton_inj.1 (ind_inj hc))
    simp [Fin.ext_iff] at h4
  · simp only [Nat.add_sub_cancel]
    rw [hA' _ (by omega), hA _ (by omega), hA _ (by omega), hA _ (by omega), pre_succ _ j (by omega),
      pre_adj θ j hj j (by omega), pre_succ θ (j + 1) hj, pre_succ θ j (by omega), adj_j]
    ring
  · intro v₁ k hk hne
    have e : Pd.aU lam u' v₁ k = Pd.aU lam u v₁ k := by
      rcases eq_or_ne v₁ v with rfl | hv
      · have hk1 : k ≠ j + 1 := fun h => hne (by rw [h])
        rw [hA' k hk, hA k hk, pre_adj θ j hj k hk1]
      · rw [hu'.2 v₁ k hk, hu.2 v₁ k hk, Function.update_of_ne hv]
    rw [aU_eq_eigenvalueNormalizingConstant_mul, aU_eq_eigenvalueNormalizingConstant_mul] at e
    exact mul_left_cancel₀ (cst_ne Pd lam hπ v₁ k) e

end

end EigenvalueSwapOrdering
end ChangeOfWeight
end
end
section

open scoped Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
namespace SwapPathPlaces
open EigenvalueSwapOrdering
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R]

def RefinesSequence (Pd : PlacesOverPData p m R Em Tp) (lam : Em → Fin m → ℤ) (θ : Pd.V → Fin m → Qp p) (u : Tp → Qp p) : Prop :=
  Pd.IsMultiplicativelyDetermined u ∧ ∀ v, ∀ i ≤ m, Pd.aU lam u v i = initialProduct₂ (θ v) i

variable {Pd : PlacesOverPData p m R Em Tp} {lam : Em → Fin m → ℤ}

section
variable (hπ : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0)
  (hex : ∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0)
  (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0)

include hπ in
theorem refinesSequence_unique {θ : Pd.V → Fin m → Qp p} {u u' : Tp → Qp p} (h : RefinesSequence Pd lam θ u)
    (h' : RefinesSequence Pd lam θ u') : u = u' :=
  mulU_ext h.1 h'.1 fun v i _ hi => by
    have := (h.2 v i hi).trans (h'.2 v i hi).symm
    rw [aU_eq_eigenvalueNormalizingConstant_mul, aU_eq_eigenvalueNormalizingConstant_mul] at this
    exact mul_left_cancel₀ (cst_ne Pd lam hπ v i) this

include hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle in
theorem exists_refinesSequence (θ : Pd.V → Fin m → Qp p) : ∃ u, RefinesSequence Pd lam θ u := by
  obtain ⟨u, hu, hA⟩ := real (Pd := Pd) lam hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle (fun v i => initialProduct₂ (θ v) i) (fun v => pre_zero _)
  exact ⟨u, hu, fun v i hi => hA v i hi⟩

theorem refinesSequence_of_ord {α : Pd.V → Fin m → Qp p} {u : Tp → Qp p} (h : Pd.Ord lam α (fun _ => 1) u) :
    RefinesSequence Pd lam α u :=
  ⟨h.1, fun v i hi => by rw [h.2 v i hi]; rfl⟩

include hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle in
theorem exists_refinesSequence_adjacentSwap {θ : Pd.V → Fin m → Qp p} (hθ : ∀ v l, θ v l ≠ 0) {u : Tp → Qp p} (hu : RefinesSequence Pd lam θ u)
    (v : Pd.V) (j : ℕ) (hj : j + 1 < m)
    (h1 : θ v ⟨j, by omega⟩ ≠ θ v ⟨j + 1, hj⟩)
    (h2 : θ v ⟨j, by omega⟩ ≠ (p : Qp p) ^ Pd.f v * θ v ⟨j + 1, hj⟩)
    (h3 : θ v ⟨j + 1, hj⟩ ≠ (p : Qp p) ^ Pd.f v * θ v ⟨j, by omega⟩) :
    ∃ u', RefinesSequence Pd lam (Function.update θ v fun l => θ v (adjacentSwap j hj l)) u' ∧ Pd.IsAdjacentSwap lam u u' := by
  obtain ⟨u', hu'⟩ := exists_refinesSequence hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle (lam := lam) (Function.update θ v fun l => θ v (adjacentSwap j hj l))
  have hA : ∀ k ≤ m, Pd.aU lam u v k = initialProduct₂ (θ v) k := fun k hk => hu.2 v k hk
  have hA' : ∀ k ≤ m, Pd.aU lam u' v k = initialProduct₂ (fun l => θ v (adjacentSwap j hj l)) k := by
    intro k hk
    rw [hu'.2 v k hk, Function.update_self]
  have hq : ((p : Qp p) ^ Pd.f v) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨u', hu', hu.1, hu'.1, ?_, v, j + 1, by omega, hj, ?_, ?_, ?_⟩
  · intro v₁ k hk h
    have := hu.2 v₁ k hk
    rw [aU_eq_eigenvalueNormalizingConstant_mul, h, mul_zero] at this
    exact pre_ne (θ v₁) (hθ v₁) k this.symm
  · intro e he1 he2 h
    simp only [Nat.add_sub_cancel] at h
    rw [hA _ (by omega), hA _ (by omega), hA _ (by omega), pre_succ (θ v) (j + 1) hj,
      pre_succ (θ v) j (by omega)] at h
    set a := initialProduct₂ (θ v) j
    set x := θ v ⟨j, by omega⟩
    set y := θ v ⟨j + 1, hj⟩
    have ha : a ≠ 0 := pre_ne (θ v) (hθ v) j
    have hx : x = ((p : Qp p) ^ Pd.f v) ^ e * y := by
      have h3 : a * a * x ≠ 0 := mul_ne_zero (mul_ne_zero ha ha) (hθ v _)
      refine mul_left_cancel₀ h3 ?_
      linear_combination h
    interval_cases e
    · apply h3
      rw [hx, zpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
    · exact h1 (by rw [hx, zpow_zero, one_mul])
    · exact h2 (by rw [hx, zpow_one])
  · simp only [Nat.add_sub_cancel]
    rw [hA' _ (by omega), hA _ (by omega), hA _ (by omega), hA _ (by omega), pre_succ _ j (by omega),
      pre_adj (θ v) j hj j (by omega), pre_succ (θ v) (j + 1) hj, pre_succ (θ v) j (by omega), adj_j]
    ring
  · intro v₁ k hk hne
    have e : Pd.aU lam u' v₁ k = Pd.aU lam u v₁ k := by
      rcases eq_or_ne v₁ v with rfl | hv
      · have hk1 : k ≠ j + 1 := fun h => hne (by rw [h])
        rw [hA' k hk, hA k hk, pre_adj (θ v₁) j hj k hk1]
      · rw [hu'.2 v₁ k hk, hu.2 v₁ k hk, Function.update_of_ne hv]
    rw [aU_eq_eigenvalueNormalizingConstant_mul, aU_eq_eigenvalueNormalizingConstant_mul] at e
    exact mul_left_cancel₀ (cst_ne Pd lam hπ v₁ k) e

end

end SwapPathPlaces
end ChangeOfWeight
end
end
section

open scoped Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace ChangeOfWeight
namespace SwapPathPlaces
open EigenvalueSwapOrdering
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R]

theorem ne_zero_of_swapPath {N : ℕ} {q : Qp p} {β β' : Fin N → Qp p} (h : SemistableCompatibility.SwapPath q β β') (hβ : ∀ l, β l ≠ 0) :
    ∀ l, β' l ≠ 0 := by
  unfold SemistableCompatibility.SwapPath at h
  induction h with
  | refl => exact hβ
  | tail _ hs ih =>
    obtain ⟨i, j, _, rfl, _⟩ := hs
    exact fun l => ih _

variable {Pd : PlacesOverPData p m R Em Tp} {lam : Em → Fin m → ℤ}

section
variable (hπ : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ≠ 0)
  (hex : ∀ v (i : Fin (m + 1)) v' i', 0 < i.val → Pd.ex (Pd.tU v i) v' i' = if v' = v ∧ i' = i then 1 else 0)
  (eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ v v' i', Pd.ex (Pd.tU v 0) v' i' = 0)

include hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle in
theorem pathOne (v : Pd.V) {β β' : Fin m → Qp p} (h : SemistableCompatibility.SwapPath ((p : Qp p) ^ Pd.f v) β β')
    (θ : Pd.V → Fin m → Qp p) (hθv : θ v = β) (hθ : ∀ v l, θ v l ≠ 0) (u : Tp → Qp p) (hu : RefinesSequence Pd lam θ u) :
    ∃ u', RefinesSequence Pd lam (Function.update θ v β') u' ∧ Relation.ReflTransGen (Pd.IsAdjacentSwap lam) u u' := by
  have hβ : ∀ l, β l ≠ 0 := fun l => hθv ▸ hθ v l
  unfold SemistableCompatibility.SwapPath at h
  induction h with
  | refl => exact ⟨u, by rw [← hθv, Function.update_eq_self]; exact hu, Relation.ReflTransGen.refl⟩
  | @tail b c hbc hs ih =>
    obtain ⟨u1, hu1, hr1⟩ := ih
    have hb : ∀ l, b l ≠ 0 := ne_zero_of_swapPath hbc hβ
    obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩, hkk, rfl, n1, n2, n3⟩ := hs
    simp only at hkk
    subst hkk
    have hne1 : ∀ v' l, Function.update θ v b v' l ≠ 0 := by
      intro v' l
      rcases eq_or_ne v' v with rfl | hv
      · rw [Function.update_self]; exact hb l
      · rw [Function.update_of_ne hv]; exact hθ v' l
    obtain ⟨u2, hu2, hs2⟩ := exists_refinesSequence_adjacentSwap hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle hne1 hu1 v k hk'
      (by rw [Function.update_self]; exact n1) (by rw [Function.update_self]; exact n2)
      (by rw [Function.update_self]; exact n3)
    refine ⟨u2, ?_, hr1.tail hs2⟩
    rw [Function.update_idem, Function.update_self] at hu2
    exact hu2

include hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle in
theorem places {α α' : Pd.V → Fin m → Qp p} (hα : ∀ v l, α v l ≠ 0)
    (hp : ∀ v, SemistableCompatibility.SwapPath ((p : Qp p) ^ Pd.f v) (α v) (α' v)) {u : Tp → Qp p} (hu : RefinesSequence Pd lam α u)
    (s : Finset Pd.V) :
    ∃ u', RefinesSequence Pd lam (fun v => if v ∈ s then α' v else α v) u' ∧ Relation.ReflTransGen (Pd.IsAdjacentSwap lam) u u' := by
  induction s using Finset.induction_on with
  | empty => exact ⟨u, by simpa using hu, Relation.ReflTransGen.refl⟩
  | @insert a s ha ih =>
    obtain ⟨u1, hu1, hr1⟩ := ih
    have hne : ∀ v l, (if v ∈ s then α' v else α v) l ≠ 0 := by
      intro v l
      split_ifs
      · exact ne_zero_of_swapPath (hp v) (hα v) l
      · exact hα v l
    obtain ⟨u2, hu2, hr2⟩ := pathOne hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle a (hp a) _ (by simp [ha]) hne u1 hu1
    refine ⟨u2, ?_, hr1.trans hr2⟩
    have e : (fun v => if v ∈ insert a s then α' v else α v) =
        Function.update (fun v => if v ∈ s then α' v else α v) a (α' a) := by
      funext v
      by_cases hv : v = a
      · subst hv; simp
      · rw [Function.update_of_ne hv]; simp [hv]
    rw [e]
    exact hu2

end

end SwapPathPlaces
end ChangeOfWeight
end
end
section

open scoped Classical

noncomputable section
namespace ChangeOfWeight

theorem swapPath_holds (p : ℕ) [Fact p.Prime] : T.AllowedSwapPath p := by
  intro m R Em Tp _ Pd lam α α' u u' hπ _ hex eq_zero_of_refineMap_eq_zero_of_cocycle hα hp hu hu'
  obtain ⟨u2, hu2, hr⟩ := SwapPathPlaces.places hπ hex eq_zero_of_refineMap_eq_zero_of_cocycle hα hp (SwapPathPlaces.refinesSequence_of_ord hu) Finset.univ
  have e : (fun v => if v ∈ Finset.univ then α' v else α v) = α' := by
    funext v
    simp
  rw [e] at hu2
  rw [SwapPathPlaces.refinesSequence_unique hπ (SwapPathPlaces.refinesSequence_of_ord hu') hu2]
  exact hr

end ChangeOfWeight
end
end
