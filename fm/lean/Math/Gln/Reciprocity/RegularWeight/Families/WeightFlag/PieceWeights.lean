import Gln.Reciprocity.RegularWeight.Families.Classicality.MixedTwistedModules
import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedExponents
import Gln.Reciprocity.RegularWeight.Families.Distributions.ProductSums
section

noncomputable section
namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates PhiModuleTheory.D

section
variable {m : ℕ}

theorem domLe_refl (a : Fin m → ℤ) : DomLe a a := ⟨rfl, fun _ => le_rfl⟩

theorem domLe_add {b a d c : Fin m → ℤ} (h : DomLe b a) (h' : DomLe d c) : DomLe (b + d) (a + c) := by
  refine ⟨?_, fun r => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, h.1, h'.1]
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact add_le_add (h.2 r) (h'.2 r)

theorem domLe_sum {X : Type} (K : Finset X) (f : X → Fin m → ℤ) (h : ∀ v ∈ K, DomLe (f v) 0) :
    DomLe (∑ v ∈ K, f v) 0 := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using domLe_refl (0 : Fin m → ℤ)
  | insert x K hx ih =>
    rw [Finset.sum_insert hx]
    have := domLe_add (h x (Finset.mem_insert_self x K)) (ih fun v hv => h v (Finset.mem_insert_of_mem hv))
    simpa using this
end

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (S D : Finset L.Emb)

def pieceW (i μ : L.Emb → Fin L.m → ℤ) (K : Finset (PositiveRootVariables L S)) : L.Emb → Fin L.m → ℤ :=
  fun e k => offD L D i e k + (if e ∈ D then μ e k else 0) + ∑ v ∈ K, rtW L S v e k

theorem rootWeight_eq_zero_of_ne (v : PositiveRootVariables L S) {e : L.Emb} (he : e ≠ v.1.1) (k : Fin L.m) : rtW L S v e k = 0 := by
  simp [rtW, he]

theorem pieceW_off (i μ : L.Emb → Fin L.m → ℤ) {K : Finset (PositiveRootVariables L S)} (hK : ∀ v ∈ K, v.1.1 ∈ D)
    {e : L.Emb} (he : e ∉ D) : pieceW L S D i μ K e = i e := by
  funext k
  have h0 : ∑ v ∈ K, rtW L S v e k = 0 :=
    Finset.sum_eq_zero fun v hv => rootWeight_eq_zero_of_ne L S v (fun h => he (by rw [h]; exact hK v hv)) k
  simp [pieceW, offD, he, h0]

theorem pieceW_on (i μ : L.Emb → Fin L.m → ℤ) (K : Finset (PositiveRootVariables L S)) {e : L.Emb} (he : e ∈ D) :
    pieceW L S D i μ K e = μ e + ∑ v ∈ K, rtW L S v e := by
  funext k
  simp [pieceW, offD, he, Finset.sum_apply]

theorem sum_rootWeight_le (v : PositiveRootVariables L S) (e : L.Emb) (r : Fin L.m) :
    ∑ k ∈ Finset.univ.filter (· ≤ r), rtW L S v e k =
      if e = v.1.1 then ((if v.2.1.1.rev ≤ r then 1 else 0) - (if v.2.1.2.rev ≤ r then 1 else 0)) else 0 := by
  unfold rtW
  by_cases h : e = v.1.1
  · subst h
    simp only [if_true]
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']
  · simp [h]

theorem sum_rootWeight_eq_zero (v : PositiveRootVariables L S) (e : L.Emb) : ∑ k, rtW L S v e k = 0 := by
  unfold rtW
  split_ifs <;> simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem rootIndex_rev_lt (v : PositiveRootVariables L S) : v.2.1.2.rev < v.2.1.1.rev := Fin.rev_lt_rev.mpr v.2.2

theorem partialSum_rootWeight_nonpos (v : PositiveRootVariables L S) (e : L.Emb) (r : Fin L.m) :
    ∑ k ∈ Finset.univ.filter (· ≤ r), rtW L S v e k ≤ 0 := by
  rw [sum_rootWeight_le]
  have := rootIndex_rev_lt L S v
  split_ifs <;> omega

theorem domLe_rootWeight_zero (v : PositiveRootVariables L S) (e : L.Emb) : DomLe (rtW L S v e) 0 := by
  refine ⟨by simpa using sum_rootWeight_eq_zero L S v e, fun r => ?_⟩
  simpa using partialSum_rootWeight_nonpos L S v e r

theorem domLe_sum_rootWeight_zero (K : Finset (PositiveRootVariables L S)) (e : L.Emb) : DomLe (∑ v ∈ K, rtW L S v e) 0 :=
  domLe_sum K _ fun v _ => domLe_rootWeight_zero L S v e

theorem piece_dom {μ lam : Fin L.m → ℤ} (h : DomLe μ lam) (K : Finset (PositiveRootVariables L S)) (e : L.Emb) :
    DomLe (μ + ∑ v ∈ K, rtW L S v e) lam := by
  simpa using domLe_add h (domLe_sum_rootWeight_zero L S K e)
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor

namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (S : Finset L.Emb)

theorem card_first (K : Finset (PositiveRootVariables L S)) (e : L.Emb) (k : Fin L.m) :
    (K.filter fun v => e = v.1.1 ∧ k = v.2.1.1.rev).card ≤ L.m := by
  have h := Finset.card_le_card_of_injOn (fun v : PositiveRootVariables L S => v.2.1.2)
    (s := K.filter fun v => e = v.1.1 ∧ k = v.2.1.1.rev) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro v hv v' hv' hvv
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv hv'
      have h1 : v.1 = v'.1 := Subtype.ext (hv.2.1.symm.trans hv'.2.1)
      have h2 : v.2.1.1 = v'.2.1.1 := Fin.rev_injective (hv.2.2.symm.trans hv'.2.2)
      exact Prod.ext h1 (Subtype.ext (Prod.ext h2 hvv)))
  simpa using h

theorem card_second (K : Finset (PositiveRootVariables L S)) (e : L.Emb) (k : Fin L.m) :
    (K.filter fun v => e = v.1.1 ∧ k = v.2.1.2.rev).card ≤ L.m := by
  have h := Finset.card_le_card_of_injOn (fun v : PositiveRootVariables L S => v.2.1.1)
    (s := K.filter fun v => e = v.1.1 ∧ k = v.2.1.2.rev) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (by
      intro v hv v' hv' hvv
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv hv'
      have h1 : v.1 = v'.1 := Subtype.ext (hv.2.1.symm.trans hv'.2.1)
      have h2 : v.2.1.2 = v'.2.1.2 := Fin.rev_injective (hv.2.2.symm.trans hv'.2.2)
      exact Prod.ext h1 (Subtype.ext (Prod.ext hvv h2)))
  simpa using h

theorem sum_rootWeight_le₂ (K : Finset (PositiveRootVariables L S)) (e : L.Emb) (k : Fin L.m) :
    ∑ v ∈ K, rtW L S v e k ≤ L.m := by
  calc ∑ v ∈ K, rtW L S v e k ≤ ∑ v ∈ K, (if e = v.1.1 ∧ k = v.2.1.1.rev then 1 else 0 : ℤ) :=
        Finset.sum_le_sum fun v _ => by
          unfold rtW
          by_cases h1 : e = v.1.1 <;> by_cases h2 : k = v.2.1.1.rev <;> simp only [h1, h2,
            and_true, and_false, if_true, if_false] <;> (try split_ifs) <;> omega
    _ = ((K.filter fun v => e = v.1.1 ∧ k = v.2.1.1.rev).card : ℤ) := by rw [Finset.sum_boole]
    _ ≤ L.m := by exact_mod_cast card_first L S K e k

theorem neg_le_sum_rootWeight (K : Finset (PositiveRootVariables L S)) (e : L.Emb) (k : Fin L.m) :
    -(L.m : ℤ) ≤ ∑ v ∈ K, rtW L S v e k := by
  have hc : ((K.filter fun v => e = v.1.1 ∧ k = v.2.1.2.rev).card : ℤ) ≤ L.m := by
    exact_mod_cast card_second L S K e k
  have : -((K.filter fun v => e = v.1.1 ∧ k = v.2.1.2.rev).card : ℤ) ≤ ∑ v ∈ K, rtW L S v e k := by
    rw [← Finset.sum_boole, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    unfold rtW
    by_cases h1 : e = v.1.1 <;> by_cases h2 : k = v.2.1.2.rev <;> simp only [h1, h2,
      and_true, and_false, if_true, if_false] <;> (try split_ifs) <;> omega
  omega

theorem piece_box {μ lam : Fin L.m → ℤ} (h : ∀ k, ∃ x y, lam x ≤ μ k ∧ μ k ≤ lam y)
    (K : Finset (PositiveRootVariables L S)) (e : L.Emb) : InBox (μ + ∑ v ∈ K, rtW L S v e) lam := by
  intro k
  obtain ⟨x, y, hx, hy⟩ := h k
  refine ⟨x, y, ?_, ?_⟩
  · simp only [Pi.add_apply, Finset.sum_apply]
    have := neg_le_sum_rootWeight L S K e k
    omega
  · simp only [Pi.add_apply, Finset.sum_apply]
    have := sum_rootWeight_le₂ L S K e k
    omega

theorem piece_ne {μ lam : Fin L.m → ℤ} (h : DomLe μ lam) {K : Finset (PositiveRootVariables L S)} {v : PositiveRootVariables L S}
    (hv : v ∈ K) : μ + ∑ v' ∈ K, rtW L S v' v.1.1 ≠ lam := by
  classical
  intro heq
  set r := v.2.1.2.rev
  have h1 := congrArg (fun b : Fin L.m → ℤ => ∑ k ∈ Finset.univ.filter (· ≤ r), b k) heq
  simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_add_distrib] at h1
  rw [Finset.sum_comm] at h1
  have hv1 : ∑ k ∈ Finset.univ.filter (· ≤ r), rtW L S v v.1.1 k = -1 := by
    rw [sum_rootWeight_le]
    have := rootIndex_rev_lt L S v
    simp only [if_true]
    split_ifs <;> omega
  have h2 : ∑ v' ∈ K, ∑ k ∈ Finset.univ.filter (· ≤ r), rtW L S v' v.1.1 k ≤ -1 := by
    rw [← Finset.add_sum_erase K _ hv, hv1]
    have : ∑ v' ∈ K.erase v, ∑ k ∈ Finset.univ.filter (· ≤ r), rtW L S v' v.1.1 k ≤ 0 :=
      Finset.sum_nonpos fun v' _ => partialSum_rootWeight_nonpos L S v' _ r
    omega
  have h3 := h.2 r
  omega
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor
end
end
section

noncomputable section
namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn PhiModuleTheory.D PhiModuleTheory.O.TwistedExponentWeight

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S D : Finset L.Emb}

theorem prod_res {M : Type} [CommMonoid M] (hD : D ⊆ S) (f : D → M) :
    ∏ e : D, f e = ∏ e : S, (if h : e.1 ∈ D then f ⟨e.1, h⟩ else 1) := by
  refine Fintype.prod_of_injective (fun e : D => (⟨e.1, hD e.2⟩ : S))
    (fun a b h => Subtype.ext (by have := congrArg Subtype.val h; simpa using this)) f _ ?_ ?_
  · intro e he
    rw [dif_neg]
    intro h
    exact he ⟨⟨e.1, h⟩, rfl⟩
  · intro e
    rw [dif_pos e.2]

theorem ptAct_res (hD : D ⊆ S) (γ : L.IntegralMatrix₂) (p : Pt L s S) :
    ptAct γ (resP L s S hD p) = resP L s S hD (ptAct γ p) := rfl

theorem lowerFactor_restrictPoint_of_subset (hD : D ⊆ S) (γ : L.IntegralMatrix₂) (p : Pt L s S) (e : D) :
    lowB γ (resP L s S hD p) e = lowB γ p ⟨e.1, hD e.2⟩ := rfl

theorem upt_resP_of_subset (hD : D ⊆ S) (γ : L.IntegralMatrix₂) (p : Pt L s S) (q : D × Fin L.m) :
    upt γ (resP L s S hD p) q = upt γ p (⟨q.1.1, hD q.1.2⟩, q.2) := rfl
end

section
variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B] {J : Type} [Fintype J]

theorem kap_add (f g : J → ℤ) (u : J → Oˣ) :
    (kapPow (A := B) (f + g) u : B) = (kapPow (A := B) f u : B) * (kapPow (A := B) g u : B) := by
  rw [← Units.val_mul]
  congr 1
  show (∏ j, Units.map (algebraMap O B).toMonoidHom (u j) ^ (f j + g j)) =
    (∏ j, Units.map (algebraMap O B).toMonoidHom (u j) ^ f j) *
      ∏ j, Units.map (algebraMap O B).toMonoidHom (u j) ^ g j
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => zpow_add _ _ _

theorem kap_zero (u : J → Oˣ) : (kapPow (A := B) (0 : J → ℤ) u : B) = 1 := by
  show ((∏ j, Units.map (algebraMap O B).toMonoidHom (u j) ^ (0 : ℤ) : Bˣ) : B) = 1
  simp

theorem kap_sum {X : Type} (K : Finset X) (f : X → J → ℤ) (u : J → Oˣ) :
    (kapPow (A := B) (∑ v ∈ K, f v) u : B) = ∏ v ∈ K, (kapPow (A := B) (f v) u : B) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using kap_zero (B := B) u
  | insert x K hx ih => rw [Finset.sum_insert hx, kap_add, ih, Finset.prod_insert hx]

end

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S D : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B]

omit [IsLocalRing O] in
theorem kap_res (hD : D ⊆ S) (γ : L.IntegralMatrix₂) (p : Pt L s S) (μ : L.Emb → Fin L.m → ℤ) :
    (kapPow (A := B) (fun q : D × Fin L.m => μ q.1 q.2.rev) (upt γ (resP L s S hD p)) : B) =
      (kapPow (A := B) (fun q : S × Fin L.m => if q.1.1 ∈ D then μ q.1 q.2.rev else 0) (upt γ p) : B) := by
  congr 1
  show (∏ q : D × Fin L.m, Units.map (algebraMap O B).toMonoidHom (upt γ (resP L s S hD p) q) ^
      μ q.1 q.2.rev) = ∏ q : S × Fin L.m, Units.map (algebraMap O B).toMonoidHom (upt γ p q) ^
      (if q.1.1 ∈ D then μ q.1 q.2.rev else 0)
  refine Fintype.prod_of_injective (fun q : D × Fin L.m => ((⟨q.1.1, hD q.1.2⟩ : S), q.2)) ?_ _ _ ?_ ?_
  · intro a b h
    have h1 := congrArg (fun x : S × Fin L.m => x.1.1) h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  · intro q hq
    have : q.1.1 ∉ D := fun h => hq ⟨(⟨q.1.1, h⟩, q.2), rfl⟩
    simp [this]
  · intro q
    simp only [q.1.2, if_true]
    rfl

omit [IsLocalRing O] in
theorem exp_piece (hD : D ⊆ S) (γ : L.IntegralMatrix₂) (p : Pt L s S) (lam lamA i μ : L.Emb → Fin L.m → ℤ)
    {K : Finset (PositiveRootVariables L S)} (hK : ∀ v ∈ K, v.1.1 ∈ D) (hlam : ∀ e ∈ D, lam e = lamA e) (e : S) :
    twExp (offD L D lam) (offD L D i) γ p e +
      (if h : e.1 ∈ D then twExp lamA μ γ (resP L s S hD p) ⟨e.1, h⟩ else 0) +
      ∑ v ∈ K, twExp 0 (rtW L S v) γ p e = twExp lam (pieceW L S D i μ K) γ p e := by
  unfold twExp
  by_cases he : e.1 ∈ D
  · rw [dif_pos he, Finset.sum_comm (s := K), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pieceW_on L S D i μ K he]
    simp only [offD, he, if_true, Pi.zero_apply, sub_zero, Pi.add_apply, Finset.sum_apply,
      ← Finset.sum_mul, hlam _ he]
    rw [show lowB γ (resP L s S hD p) ⟨e.1, he⟩ k k = lowB γ p e k k from rfl]
    ring
  · rw [dif_neg he, pieceW_off L S D i μ hK he]
    rw [Finset.sum_eq_zero (s := K) fun v hv => Finset.sum_eq_zero fun k _ => by
      rw [rootWeight_eq_zero_of_ne L S v (fun h => he (by rw [h]; exact hK v hv))]; simp]
    simp [offD, he]
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor

namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn PhiModuleTheory.D PhiModuleTheory.O.TwistedExponentWeight

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ} {S D : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B]

omit [IsLocalRing O] in
theorem toNat_sum {X : Type} (K : Finset X) (c : X → ℤ) (hc : ∀ v ∈ K, 0 ≤ c v) :
    (∑ v ∈ K, c v).toNat = ∑ v ∈ K, (c v).toNat := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert x K hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      Int.toNat_add (hc x (Finset.mem_insert_self x K))
        (Finset.sum_nonneg fun v hv => hc v (Finset.mem_insert_of_mem hv)),
      ih fun v hv => hc v (Finset.mem_insert_of_mem hv)]

theorem twistedWeight_mul_prod_eq_pieceWeight (hh : Hyp L s) (hUS : LowUp L s S) (hUD : LowUp L s D) (hD : D ⊆ S) {γ : L.IntegralMatrix₂}
    (hγ : γ ∈ L.IwahoriTorusMonoid) (p : Pt L s S) (lam lamA i μ : L.Emb → Fin L.m → ℤ) {K : Finset (PositiveRootVariables L S)}
    (hK : ∀ v ∈ K, v.1.1 ∈ D) (hlam : ∀ e ∈ D, lam e = lamA e) (hi : ∀ e, e ∉ D → DomLe (i e) (lam e))
    (hμ : ∀ e, DomLe (μ e) (lamA e)) :
    twW L s S B (offD L D lam) (offD L D i) γ p * twW L s D B lamA μ γ (resP L s S hD p) *
      ∏ v ∈ K, twW L s S B 0 (rtW L S v) γ p = twW L s S B lam (pieceW L S D i μ K) γ p := by
  have hi' : ∀ e, DomLe (offD L D i e) (offD L D lam e) := by
    intro e
    by_cases he : e ∈ D
    · simp only [offD, he, if_true]; exact domLe_refl _
    · simp only [offD, he, if_false]; exact hi e he
  have nX : ∀ e : S, 0 ≤ twExp (offD L D lam) (offD L D i) γ p e := fun e =>
    twExp_nonneg _ _ hh hUS hi' hγ p e
  have nY : ∀ e : S, 0 ≤ (if h : e.1 ∈ D then twExp lamA μ γ (resP L s S hD p) ⟨e.1, h⟩ else 0) := by
    intro e
    split_ifs
    · exact twExp_nonneg _ _ hh hUD hμ hγ _ _
    · exact le_rfl
  have nZ : ∀ e : S, ∀ v ∈ K, 0 ≤ twExp 0 (rtW L S v) γ p e := fun e v _ =>
    twExp_nonneg _ _ hh hUS (fun e' => by simpa using domLe_rootWeight_zero L S v e') hγ p e
  have hX : ∀ e : S, (twExp lam (pieceW L S D i μ K) γ p e).toNat =
      (twExp (offD L D lam) (offD L D i) γ p e).toNat +
      (if h : e.1 ∈ D then twExp lamA μ γ (resP L s S hD p) ⟨e.1, h⟩ else 0).toNat +
      ∑ v ∈ K, (twExp 0 (rtW L S v) γ p e).toNat := by
    intro e
    rw [← exp_piece hD γ p lam lamA i μ hK hlam e,
      Int.toNat_add (add_nonneg (nX e) (nY e)) (Finset.sum_nonneg (nZ e)),
      Int.toNat_add (nX e) (nY e), toNat_sum K _ (nZ e)]
  have hYD : ∏ e : D, algebraMap O B (L.τ e L.ϖp) ^ (twExp lamA μ γ (resP L s S hD p) e).toNat =
      ∏ e : S, algebraMap O B (L.τ e L.ϖp) ^
        (if h : e.1 ∈ D then twExp lamA μ γ (resP L s S hD p) ⟨e.1, h⟩ else 0).toNat := by
    rw [prod_res hD]
    refine Finset.prod_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have hk : (kapPow (A := B) (fun q : S × Fin L.m => offD L D i q.1 q.2.rev) (upt γ p) : B) *
      (kapPow (A := B) (fun q : D × Fin L.m => μ q.1 q.2.rev) (upt γ (resP L s S hD p)) : B) *
      ∏ v ∈ K, (kapPow (A := B) (fun q : S × Fin L.m => rtW L S v q.1 q.2.rev) (upt γ p) : B) =
      (kapPow (A := B) (fun q : S × Fin L.m => pieceW L S D i μ K q.1 q.2.rev) (upt γ p) : B) := by
    rw [kap_res hD γ p μ, ← kap_sum, ← kap_add, ← kap_add]
    congr 3
    funext q
    simp [pieceW, Finset.sum_apply]
  have hx : (∏ e : S, algebraMap O B (L.τ e L.ϖp) ^ (twExp (offD L D lam) (offD L D i) γ p e).toNat) *
      (∏ e : D, algebraMap O B (L.τ e L.ϖp) ^ (twExp lamA μ γ (resP L s S hD p) e).toNat) *
      ∏ v ∈ K, ∏ e : S, algebraMap O B (L.τ e L.ϖp) ^ (twExp 0 (rtW L S v) γ p e).toNat =
      ∏ e : S, algebraMap O B (L.τ e L.ϖp) ^ (twExp lam (pieceW L S D i μ K) γ p e).toNat := by
    rw [hYD, Finset.prod_comm (s := K)]
    simp only [hX, pow_add, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  simp only [twistedWeight_eq_kappaPow]
  rw [Finset.prod_mul_distrib (s := K), ← hk, ← hx]
  ring
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor
end
end
section

noncomputable section
namespace PhiModuleTheory.O.FormReindexChain
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

def formIndexEquiv (β : Type) (k : ℕ) : FxD L s S S β k ≃ FIx L s S β k where
  toFun j := (j.1, (j.2.1, ⟨j.2.2.1, j.2.2.2.1⟩))
  invFun j := (j.1, (j.2.1, ⟨j.2.2.1, j.2.2.2, fun v _ => v.1.2⟩))
  left_inv _ := rfl
  right_inv _ := rfl

theorem partialFormDegree_eq_fdeg_reix {β : Type} (k : ℕ) (j : FxD L s S S β k) :
    partialFormDegree L s S S k j = formMonomialDegree L s S k (formIndexEquiv L s S β k j) := rfl

theorem partialFormKernel_scalar_one_eq_formKernel {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] [Algebra O B] (ϖ : A)
    [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {β : Type}
    (R : L.IntegralMatrix₂ → Matrix β β B)
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    (k : ℕ) (γ : L.IntegralMatrix₂) (j l : FxD L s S S β k) :
    partialFormKernel L s S S ϖ R (fun _ _ => 1) ch k γ j l =
      fKer L s S ϖ R ch k γ (formIndexEquiv L s S β k j) (formIndexEquiv L s S β k l) := by
  simp only [partialFormKernel, fKer, one_mul]
  rfl
end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J J' : Type}

theorem distributionModule_reindex [IsHausdorff (Ideal.span {algebraMap A B ϖ}) B] (σ : J' ≃ J) {deg : J → ℕ}
    {K : Δ → J → J → B} {M : ProfiniteCoefficientModule A Δ} {ε : M.X ≃ₗ[A] (J → B)} (hM : IsDistributionModule ϖ 𝔪 deg K M ε)
    {deg' : J' → ℕ} {K' : Δ → J' → J' → B} (hd : ∀ j, deg' j = deg (σ j))
    (hK : ∀ δ j l, K' δ j l = K δ (σ j) (σ l)) :
    IsDistributionModule ϖ 𝔪 deg' K' M (ε.trans (LinearEquiv.funCongrLeft A B σ)) where
  act δ x j := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    rw [hM.act]
    unfold pair
    rw [← CoordinateReindexEquiv.adicSum_equiv₂ _ σ]
    congr 1
    funext l
    rw [hK]
    rfl
  fil i x := by
    rw [hM.fil]
    simp only [LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    constructor
    · intro h j
      rw [hd]
      exact h (σ j)
    · intro h j
      have := h (σ.symm j)
      rwa [hd, σ.apply_symm_apply] at this
end

end PhiModuleTheory.O.FormReindexChain
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

namespace PointExtensionRestriction

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

open Classical in
def extP (p : Pt L s S) : Pt L s Finset.univ :=
  (p.1, fun e => if h : e.1 ∈ S then p.2 ⟨e.1, h⟩ else 0)

theorem restrictPoint_extendPoint (p : Pt L s S) : resP L s Finset.univ (Finset.subset_univ S) (extP L s S p) = p := by
  obtain ⟨c, x⟩ := p
  refine Prod.ext rfl (funext fun e => ?_)
  show (if h : e.1 ∈ S then x ⟨e.1, h⟩ else 0) = x e
  rw [dif_pos e.2]

theorem restrictPoint_pointAction (γ : L.IntegralMatrix₂) (p : Pt L s Finset.univ) :
    resP L s Finset.univ (Finset.subset_univ S) (ptAct γ p) =
      ptAct γ (resP L s Finset.univ (Finset.subset_univ S) p) := rfl

theorem lowerFactor_restrictPoint_univ (γ : L.IntegralMatrix₂) (p : Pt L s Finset.univ) (e : S) :
    lowB γ (resP L s Finset.univ (Finset.subset_univ S) p) e = lowB γ p ⟨e.1, Finset.mem_univ _⟩ := rfl

theorem upt_resP_univ (γ : L.IntegralMatrix₂) (p : Pt L s Finset.univ) (e : S) (k : Fin L.m) :
    upt γ (resP L s Finset.univ (Finset.subset_univ S) p) (e, k) = upt γ p (⟨e.1, Finset.mem_univ _⟩, k) := rfl

end
end PointExtensionRestriction
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular Matrix MvPolynomial

section gen
variable {R : Type} [CommRing R] {m : ℕ}

def upEnt (M : Matrix (Fin m) (Fin m) R) : UnipotentCoordinates.PositiveRoot m → R := fun r => M r.1.1 r.1.2

theorem unitriangularOfCoords_upperEntries {M : Matrix (Fin m) (Fin m) R} (hM : ChangeOfWeight.IwahoriLUDecomposition.IsUni M) : UnitriangularOfCoords (upEnt M) = M := by
  ext i j
  simp only [UnitriangularOfCoords, upEnt, of_apply]
  split_ifs with h h'
  · rfl
  · subst h'; exact (hM.2 i).symm
  · exact (hM.1 (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h'))).symm

theorem upperEntries_unitriangularOfCoords (y : UnipotentCoordinates.PositiveRoot m → R) : upEnt (UnitriangularOfCoords y) = y := by
  funext r
  simp only [upEnt, UnitriangularOfCoords, of_apply, dif_pos r.2]
  rfl

theorem map_unitriangularOfCoords {S : Type} [CommRing S] (f : R →+* S) (y : UnipotentCoordinates.PositiveRoot m → R) :
    f.mapMatrix (UnitriangularOfCoords y) = UnitriangularOfCoords (fun r => f (y r)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, UnitriangularOfCoords, of_apply]
  split_ifs <;> simp

theorem umat_eq_unitriangularOfCoords (ϖ : R) (s : ℕ) (y : UnipotentCoordinates.PositiveRoot m → R) :
    ScaledUnipotentMatrix ϖ s y = UnitriangularOfCoords (fun r => ϖ ^ (s * r.ht) * y r) := by
  ext i j
  simp only [ScaledUnipotentMatrix, upperPowerConj, UnitriangularOfCoords, of_apply]
  split_ifs with h h'
  · rw [scaledReverseExponent_sub s (le_of_lt h), mul_comm]; rfl
  · subst h'; simp
  · simp

def genericUnitriangular₂ (ι : Type) (R : Type) [CommRing R] (m : ℕ) (e : ι) : Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R) :=
  UnitriangularOfCoords (fun r => X (e, r))

theorem genericUnitriangular_isUnitriangular (ι : Type) (e : ι) : ChangeOfWeight.IwahoriLUDecomposition.IsUni (genericUnitriangular₂ ι R m e) := isUni_unitriangularOfCoords _

theorem map_genericUnitriangular {ι S : Type} [CommRing S] (f : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R →+* S) (e : ι) :
    f.mapMatrix (genericUnitriangular₂ ι R m e) = UnitriangularOfCoords (fun r => f (X (e, r))) := map_unitriangularOfCoords f _

end gen

section poly
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {B : Type} [CommRing B] [Algebra O B]

theorem cosetPolynomial_cosetFunction (g : Cos L s → B) : IsPolynomialOnCosets L s S (fun p => g p.1) :=
  fun c => ⟨C (g c), fun p hp => by simp [hp]⟩

theorem cosetPolynomial_algebraMap_coord (e : S) (r : UnipotentCoordinates.PositiveRoot L.m) : IsPolynomialOnCosets L s S (fun p => algebraMap O B (p.2 e r)) :=
  fun _ => ⟨X (e, r), fun p _ => by simp⟩

variable {L s S}

theorem cosetPolynomial_add {f g : Pt L s S → B} (hf : IsPolynomialOnCosets L s S f) (hg : IsPolynomialOnCosets L s S g) :
    IsPolynomialOnCosets L s S (fun p => f p + g p) := fun c => by
  obtain ⟨q, hq⟩ := hf c; obtain ⟨q', hq'⟩ := hg c
  exact ⟨q + q', fun p hp => by simp only; rw [map_add, hq p hp, hq' p hp]⟩

theorem cosetPolynomial_mul {f g : Pt L s S → B} (hf : IsPolynomialOnCosets L s S f) (hg : IsPolynomialOnCosets L s S g) :
    IsPolynomialOnCosets L s S (fun p => f p * g p) := fun c => by
  obtain ⟨q, hq⟩ := hf c; obtain ⟨q', hq'⟩ := hg c
  exact ⟨q * q', fun p hp => by simp only; rw [map_mul, hq p hp, hq' p hp]⟩

theorem cosetPolynomial_const (b : B) : IsPolynomialOnCosets L s S (fun _ => b) := cosetPolynomial_cosetFunction L s S (fun _ => b)

theorem cosetPolynomial_sum {ι : Type} (T : Finset ι) {f : ι → Pt L s S → B} (hf : ∀ i, IsPolynomialOnCosets L s S (f i)) :
    IsPolynomialOnCosets L s S (fun p => ∑ i ∈ T, f i p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using cosetPolynomial_const (L := L) (s := s) (S := S) (0 : B)
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact cosetPolynomial_add (hf a) ih

theorem cosetPolynomial_prod {ι : Type} (T : Finset ι) {f : ι → Pt L s S → B} (hf : ∀ i, IsPolynomialOnCosets L s S (f i)) :
    IsPolynomialOnCosets L s S (fun p => ∏ i ∈ T, f i p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using cosetPolynomial_const (L := L) (s := s) (S := S) (1 : B)
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact cosetPolynomial_mul (hf a) ih

theorem cosetPolynomial_det {k : ℕ} {M : Pt L s S → Matrix (Fin k) (Fin k) B}
    (hM : ∀ i j, IsPolynomialOnCosets L s S (fun p => M p i j)) : IsPolynomialOnCosets L s S (fun p => (M p).det) := by
  simp only [det_apply]
  refine cosetPolynomial_sum _ fun σ => ?_
  have h := cosetPolynomial_prod (L := L) (s := s) (S := S) Finset.univ (fun i => hM (σ i) i)
  have h2 := cosetPolynomial_mul (cosetPolynomial_const (L := L) (s := s) (S := S) ((Equiv.Perm.sign σ : ℤ) : B)) h
  refine fun c => (h2 c).imp fun q hq p hp => ?_
  have e := hq p hp
  simp only at e ⊢
  rw [← e, Units.smul_def, zsmul_eq_mul]

end poly

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular Matrix MvPolynomial

section scal
variable {R : Type} [CommRing R] {ι : Type} {m : ℕ}

def scaledUnitriangular (π : ι → R) (s : ℕ) (x : ι × UnipotentCoordinates.PositiveRoot m → R) (e : ι) : Matrix (Fin m) (Fin m) R :=
  UnitriangularOfCoords (fun r => π e ^ (s * r.ht) * x (e, r))

theorem map_scaledUnitriangular {R' : Type} [CommRing R'] (f : R →+* R') (π : ι → R) (s : ℕ) (x : ι × UnipotentCoordinates.PositiveRoot m → R)
    (e : ι) : f.mapMatrix (scaledUnitriangular π s x e) = scaledUnitriangular (fun e => f (π e)) s (fun v => f (x v)) e := by
  rw [scaledUnitriangular, map_unitriangularOfCoords]; simp [scaledUnitriangular]

theorem scaledUnitriangular_isUnitriangular (π : ι → R) (s : ℕ) (x : ι × UnipotentCoordinates.PositiveRoot m → R) (e : ι) : ChangeOfWeight.IwahoriLUDecomposition.IsUni (scaledUnitriangular π s x e) :=
  isUni_unitriangularOfCoords _

theorem genericUnitriangular_apply (ι : Type) (e : ι) (r : UnipotentCoordinates.PositiveRoot m) : genericUnitriangular₂ ι R m e r.1.1 r.1.2 = X (e, r) := by
  simp only [genericUnitriangular₂, UnitriangularOfCoords, of_apply, dif_pos r.2]; rfl

end scal

section dens
variable {F : Type} [Field F] {O : Subring F} {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

def constM (ι : Type) (m : ℕ) : Matrix (Fin m) (Fin m) F →+* Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) F) :=
  (C : F →+* MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) F).mapMatrix

theorem eval_bind {σ τ : Type} (x : τ → F) (g : σ → MvPolynomial τ F) (Q : MvPolynomial σ F) :
    eval x (bind₁ g Q) = eval (fun i => eval x (g i)) Q :=
  eval₂Hom_bind₁ (RingHom.id F) x g Q

def unitriangularChangeOfVariables (A : ι → Matrix (Fin m) (Fin m) F) (π : ι → F) (s : ℕ) (v : ι × UnipotentCoordinates.PositiveRoot m) :
    MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) F :=
  (constM ι m (A v.1) * scaledUnitriangular (fun e => C (π e)) s X v.1 :
    Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) F)) v.2.1.1 v.2.1.2

def unitriangularChangeOfVariablesInv (A : ι → Matrix (Fin m) (Fin m) F) (π : ι → F) (s : ℕ) (v : ι × UnipotentCoordinates.PositiveRoot m) :
    MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) F :=
  C ((π v.1 ^ (s * v.2.ht))⁻¹) *
    (constM ι m (A v.1)⁻¹ * genericUnitriangular₂ ι F m v.1 : Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) F)) v.2.1.1 v.2.1.2

theorem eval_unitriangularChangeOfVariables (A : ι → Matrix (Fin m) (Fin m) F) (π : ι → F) (s : ℕ) (x : ι × UnipotentCoordinates.PositiveRoot m → F)
    (v : ι × UnipotentCoordinates.PositiveRoot m) : eval x (unitriangularChangeOfVariables A π s v) = (A v.1 * scaledUnitriangular π s x v.1) v.2.1.1 v.2.1.2 := by
  have h1 : (eval x).mapMatrix (constM ι m (A v.1) *
      scaledUnitriangular (fun e => C (π e)) s X v.1) = A v.1 * scaledUnitriangular π s x v.1 := by
    rw [map_mul, map_scaledUnitriangular]
    congr 1
    · ext i j; simp [constM]
    · simp
  rw [unitriangularChangeOfVariables, ← h1]; rfl

theorem bind_changeOfVariablesInv_changeOfVariables (A : ι → Matrix (Fin m) (Fin m) F) (hA : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (A e)) (π : ι → F)
    (hπ : ∀ e, π e ≠ 0) (s : ℕ) (v : ι × UnipotentCoordinates.PositiveRoot m) : bind₁ (unitriangularChangeOfVariablesInv A π s) (unitriangularChangeOfVariables A π s v) = X v := by
  set Cm := constM ι m (F := F)
  have hu : ChangeOfWeight.IwahoriLUDecomposition.IsUni (Cm (A v.1)⁻¹ * genericUnitriangular₂ ι F m v.1) :=
    ChangeOfWeight.LowerUpperIntegrality.uni_mul (uni_map' _ (ChangeOfWeight.LowerUpperIntegrality.uni_inv (hA v.1))) (genericUnitriangular_isUnitriangular ι v.1)
  have hs : scaledUnitriangular (fun e => (bind₁ (unitriangularChangeOfVariablesInv A π s)) (C (π e))) s (fun w => (bind₁ (unitriangularChangeOfVariablesInv A π s)) (X w)) v.1 =
      Cm (A v.1)⁻¹ * genericUnitriangular₂ ι F m v.1 := by
    rw [← unitriangularOfCoords_upperEntries hu, scaledUnitriangular]
    congr 1
    funext r
    rw [bind₁_C_right, bind₁_X_right, unitriangularChangeOfVariablesInv, upEnt, ← mul_assoc, ← map_pow, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero _ (hπ v.1)), map_one, one_mul]
  have h1 : (bind₁ (unitriangularChangeOfVariablesInv A π s)).toRingHom.mapMatrix (Cm (A v.1) * scaledUnitriangular (fun e => C (π e)) s X v.1) =
      genericUnitriangular₂ ι F m v.1 := by
    rw [map_mul, map_scaledUnitriangular]
    have hc : (bind₁ (unitriangularChangeOfVariablesInv A π s)).toRingHom.mapMatrix (Cm (A v.1)) = Cm (A v.1) := by
      exact Matrix.ext fun i j => by simp [Cm, constM]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc ⊢
    rw [hc, hs, ← mul_assoc, ← map_mul, ChangeOfWeight.LowerUpperIntegrality.uni_mul_inv (hA v.1), map_one, one_mul]
  have h2 := congrFun (congrFun h1 v.2.1.1) v.2.1.2
  rw [genericUnitriangular_apply] at h2
  rw [← h2, unitriangularChangeOfVariables]; rfl

theorem positiveRoot_finite (m : ℕ) : Finite (UnipotentCoordinates.PositiveRoot m) := by
  show Finite {p : Fin m × Fin m // p.1 < p.2}; infer_instance

theorem dens (hinf : Nonempty ι → Infinite O) (A : ι → Matrix (Fin m) (Fin m) F) (hA : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (A e))
    (π : ι → F) (hπ : ∀ e, π e ≠ 0) (s : ℕ) (Q : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) F)
    (h : ∀ x : ι × UnipotentCoordinates.PositiveRoot m → O,
      eval (fun v => (A v.1 * scaledUnitriangular π s (fun w => (x w : F)) v.1) v.2.1.1 v.2.1.2) Q = 0) : Q = 0 := by
  classical
  haveI := positiveRoot_finite m
  set P := bind₁ (unitriangularChangeOfVariables A π s) Q with hP
  have hT : ∀ v, ∃ T : Finset O, T.card = P.degreeOf v + 1 :=
    fun v => by haveI := hinf ⟨v.1⟩; exact Infinite.exists_subset_card_eq O _
  choose T hT using hT
  have h0 : P = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset P
      (fun v => (T v).map ⟨Subtype.val, Subtype.val_injective⟩) (fun v => ?_) (fun x hx => ?_)
    · rw [Finset.card_map, hT]; exact Nat.lt_succ_self _
    · have hO : ∀ v, x v ∈ O := fun v => by
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 (hx v)
        rw [← ha]; exact a.2
      have hx' : x = fun v => ((⟨x v, hO v⟩ : O) : F) := rfl
      rw [hP, eval_bind]
      simp only [eval_unitriangularChangeOfVariables]
      rw [hx']
      exact h _
  have h1 : bind₁ (unitriangularChangeOfVariablesInv A π s) P = Q := by
    rw [hP, bind₁_bind₁, show (fun i => bind₁ (unitriangularChangeOfVariablesInv A π s) (unitriangularChangeOfVariables A π s i)) = X from
      funext (bind_changeOfVariablesInv_changeOfVariables A hA π hπ s), bind₁_X_left]
    rfl
  rw [← h1, h0, map_zero]

end dens

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {D : Finset L.Emb}

abbrev EmbeddingMonomialIndex (L : LocalDataAtP O) (D : Finset L.Emb) (lam : L.Emb → Fin L.m → ℤ) : Type :=
  ∀ e : D, Mono (wMult (lam e))

def classicalMonomialPoly (R : Type) [CommRing R] (lam : L.Emb → Fin L.m → ℤ) (c : EmbeddingMonomialIndex L D lam) :
    MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) R :=
  ∏ e : D, minorMonomial (wMult (lam e)) (c e) (genericUnitriangular₂ D R L.m e)

theorem ringHom_classicalMonomialPoly {R T : Type} [CommRing R] [CommRing T] (f : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) R →+* T)
    (lam : L.Emb → Fin L.m → ℤ) (c : EmbeddingMonomialIndex L D lam) :
    f (classicalMonomialPoly R lam c) = ∏ e : D, minorMonomial (wMult (lam e)) (c e) (UnitriangularOfCoords fun r => f (X (e, r))) := by
  rw [classicalMonomialPoly, map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← ChangeOfWeight.LoCm.minorMonomial_mapMatrix₂, map_genericUnitriangular]

variable (s) in
def resPt (Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O) : ChangeOfWeight.LoFn.PointFunctionSpace L s D O :=
  fun p => eval (fun v => ChangeOfWeight.LoCm.pointMatrixIntegral p v.1 v.2.1.1 v.2.1.2) Q

theorem restrict_classicalMonomialPoly (lam : L.Emb → Fin L.m → ℤ) (c : EmbeddingMonomialIndex L D lam) :
    resPt s (classicalMonomialPoly O lam c) = ChangeOfWeight.LoCm.clFn lam s D c := by
  funext p
  rw [resPt, ringHom_classicalMonomialPoly]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [eval_X]
  exact congrArg _ (unitriangularOfCoords_upperEntries (ChangeOfWeight.LoCm.pointMatrixIntegral_uni p e))

variable (L s D) in
def restrictToPointsLinear : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O →ₗ[O] ChangeOfWeight.LoFn.PointFunctionSpace L s D O where
  toFun := resPt s
  map_add' Q Q' := funext fun p => by simp [resPt]
  map_smul' a Q := funext fun p => by simp [resPt, MvPolynomial.smul_eq_C_mul]

theorem eval_map_sub {σ : Type} (y : σ → O) (Q : MvPolynomial σ O) :
    eval (fun v => (y v : F)) (map O.subtype Q) = (eval y Q : F) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

theorem infinite_of (ϖ : O) (h0 : ϖ ≠ 0) (hu : ¬ IsUnit ϖ) : Infinite O := by
  refine Infinite.of_injective (fun n : ℕ => ϖ ^ n) fun a b hab => ?_
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hab' : ϖ ^ a * 1 = ϖ ^ a * ϖ ^ (b - a) := by
    simp only [mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hab
  have h1 := (mul_left_cancel₀ (pow_ne_zero _ h0) hab').symm
  obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
  rw [hk, pow_succ] at h1
  rw [mul_comm] at h1
  exact hu (IsUnit.of_mul_eq_one _ h1)

theorem omap_pointMatrixIntegral (p : Pt L s D) (e : D) :
    omap O L.m (ChangeOfWeight.LoCm.pointMatrixIntegral p e) = omap O L.m ((L.τ e).mapMatrix p.1.rep) *
      scaledUnitriangular (fun e : D => ((L.τ e L.ϖp : O) : F)) s (fun w => ((p.2 w.1 w.2 : O) : F)) e := by
  rw [ChangeOfWeight.LoCm.pointMatrixIntegral, map_mul, umat_eq_unitriangularOfCoords, omap, map_unitriangularOfCoords, scaledUnitriangular]
  congr 1

theorem res_inj (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    {Q : MvPolynomial (D × UnipotentCoordinates.PositiveRoot L.m) O} (hQ : resPt s Q = 0) : Q = 0 := by
  let c₀ : Cos L s := Quotient.mk (cosSetoid L s) ⟨1, blockTriangular_one, fun i => one_apply_eq i⟩
  have hF : map O.subtype Q = 0 := by
    refine dens (ι := D) (fun ⟨e⟩ => infinite_of _ (hτ e) (hτu e))
      (fun e => omap O L.m ((L.τ e).mapMatrix c₀.rep))
      (fun e => uni_map' _ (uni_map' _ c₀.rep_uni)) (fun e : D => ((L.τ e L.ϖp : O) : F))
      (fun e h0 => hτ e (Subtype.ext h0)) s _ fun x => ?_
    let p : Pt L s D := (c₀, fun e r => x (e, r))
    have hp : ∀ e : D, omap O L.m ((L.τ e).mapMatrix c₀.rep) *
        scaledUnitriangular (fun e : D => ((L.τ e L.ϖp : O) : F)) s (fun w => ((x w : O) : F)) e =
        omap O L.m (ChangeOfWeight.LoCm.pointMatrixIntegral p e) := fun e => (omap_pointMatrixIntegral p e).symm
    simp only [hp]
    have := eval_map_sub (fun v : D × UnipotentCoordinates.PositiveRoot L.m => ChangeOfWeight.LoCm.pointMatrixIntegral p v.1 v.2.1.1 v.2.1.2) Q
    simp only [omap, RingHom.mapMatrix_apply, map_apply, Subring.coe_subtype] at this ⊢
    rw [this]
    have h2 := congrFun hQ p
    simp only [resPt] at h2
    rw [h2]; rfl
  exact MvPolynomial.map_injective O.subtype Subtype.val_injective (by rw [hF, map_zero])

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.UnipotentLeftTranslation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix MvPolynomial

section trans
variable {R : Type} [CommRing R] {ι : Type} {m : ℕ}

def constR (ι : Type) (m : ℕ) : Matrix (Fin m) (Fin m) R →+* Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R) :=
  (C : R →+* MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R).mapMatrix

def unipotentTupleLeftTranslation (n : ι → Matrix (Fin m) (Fin m) R) : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R →ₐ[R] MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R :=
  bind₁ fun v => (constR ι m (n v.1) * genericUnitriangular₂ ι R m v.1 : Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R))
    v.2.1.1 v.2.1.2

theorem cmin_mapMatrix₂ {k : ℕ} {T : Type} [CommRing T] (f : R →+* T) (t u : CardSubset m k) (M : Matrix (Fin m) (Fin m) R) :
    sortedMinor₂ t u (f.mapMatrix M) = f (sortedMinor₂ t u M) := by
  rw [sortedMinor₂, sortedMinor₂, RingHom.map_det]; rfl

theorem unitriangularOfCoords_map_leftTranslation {T : Type} [CommRing T] (f : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R →+* T)
    (n : ι → Matrix (Fin m) (Fin m) R) (hn : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (n e)) (e : ι) :
    UnitriangularOfCoords (fun r => f (unipotentTupleLeftTranslation n (X (e, r)))) = f.mapMatrix (constR ι m (n e) * genericUnitriangular₂ ι R m e) := by
  have hu : ChangeOfWeight.IwahoriLUDecomposition.IsUni (f.mapMatrix (constR ι m (n e) * genericUnitriangular₂ ι R m e)) :=
    uni_map' _ (ChangeOfWeight.LowerUpperIntegrality.uni_mul (uni_map' _ (hn e)) (genericUnitriangular_isUnitriangular ι e))
  rw [← unitriangularOfCoords_upperEntries hu]
  congr 1
  funext r
  rw [unipotentTupleLeftTranslation, bind₁_X_right]; rfl

theorem eval_unipotentLeftTranslation (n : ι → Matrix (Fin m) (Fin m) R) (y : ι × UnipotentCoordinates.PositiveRoot m → R) (Q : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R) :
    eval y (unipotentTupleLeftTranslation n Q) = eval (fun v => (n v.1 * UnitriangularOfCoords (fun r => y (v.1, r))) v.2.1.1 v.2.1.2) Q := by
  rw [unipotentTupleLeftTranslation, show eval y (bind₁ _ Q) = _ from eval₂Hom_bind₁ (RingHom.id R) y _ Q]
  show eval (fun i => eval y ((constR ι m (n i.1) * genericUnitriangular₂ ι R m i.1 :
    Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R)) i.2.1.1 i.2.1.2)) Q = _
  congr 2
  funext v
  have h : (eval y).mapMatrix (constR ι m (n v.1) * genericUnitriangular₂ ι R m v.1) = n v.1 * UnitriangularOfCoords (fun r => y (v.1, r)) := by
    rw [map_mul, map_genericUnitriangular]
    congr 1
    · exact Matrix.ext fun i j => by simp [constR]
    · simp
  rw [← h]; rfl

theorem unipotentLeftTranslation_comp (n n' : ι → Matrix (Fin m) (Fin m) R) (hn : ∀ e, ChangeOfWeight.IwahoriLUDecomposition.IsUni (n e))
    (Q : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R) : unipotentTupleLeftTranslation n (unipotentTupleLeftTranslation n' Q) = unipotentTupleLeftTranslation (fun e => n' e * n e) Q := by
  have e1 : unipotentTupleLeftTranslation n (unipotentTupleLeftTranslation n' Q) = bind₁ (fun i => unipotentTupleLeftTranslation n ((constR ι m (n' i.1) * genericUnitriangular₂ ι R m i.1 :
      Matrix (Fin m) (Fin m) (MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R)) i.2.1.1 i.2.1.2)) Q := bind₁_bind₁ _ _ Q
  rw [e1]
  show bind₁ _ Q = bind₁ _ Q
  congr 2
  funext v
  have h := unitriangularOfCoords_map_leftTranslation (RingHom.id _) n hn v.1
  simp only [RingHom.id_apply, RingHom.mapMatrix_id] at h
  have h2 : (unipotentTupleLeftTranslation n).toRingHom.mapMatrix (constR ι m (n' v.1) * genericUnitriangular₂ ι R m v.1) =
      constR ι m (n' v.1 * n v.1) * genericUnitriangular₂ ι R m v.1 := by
    rw [map_mul, map_genericUnitriangular]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h, map_mul, ← mul_assoc]
    congr 2
    exact Matrix.ext fun i j => by simp [constR, unipotentTupleLeftTranslation]
  exact congrFun (congrFun h2 v.2.1.1) v.2.1.2

theorem unipotentLeftTranslation_one (Q : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R) : unipotentTupleLeftTranslation (fun _ => (1 : Matrix (Fin m) (Fin m) R)) Q = Q := by
  have : (unipotentTupleLeftTranslation (fun _ => (1 : Matrix (Fin m) (Fin m) R)) : MvPolynomial (ι × UnipotentCoordinates.PositiveRoot m) R →ₐ[R] _) =
      AlgHom.id R _ := by
    rw [unipotentTupleLeftTranslation, ← bind₁_X_left]
    congr 1
    funext v
    rw [map_one, one_mul, genericUnitriangular_apply]
  rw [this]; rfl

end trans

end PhiModuleTheory.O.UnipotentLeftTranslation
end
end
