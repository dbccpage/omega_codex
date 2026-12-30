import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.RyserInterchange
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
section

open scoped Matrix Classical
open PadicHodge PadicHodge.TriangularMinors

namespace PhiModuleTheory.P
noncomputable section
section
variable {n : ℕ}
def Low (a : Fin n → ℤ) (I : Finset (Fin n)) : Prop := ∀ i ∈ I, ∀ j ∉ I, a i < a j
def Brk {G : Type} (a : G → Fin n → ℤ) (k : ℕ) : Prop := ∃ I : Finset (Fin n), I.card = k ∧ ∀ γ, Low (a γ) I
def gSum (Λ : Fin n → ℤ) (k : ℕ) : ℤ := ∑ l : Fin n with n ≤ l.val + k, Λ l
def InP (Λ r : Fin n → ℤ) : Prop := ∑ l, r l = ∑ l, Λ l ∧ ∀ I : Finset (Fin n), gSum Λ I.card ≤ ∑ l ∈ I, r l
def Tight (Λ r : Fin n → ℤ) (I : Finset (Fin n)) : Prop := ∑ l ∈ I, r l = gSum Λ I.card
def root (x y : Fin n) : Fin n → ℤ := Pi.single x 1 - Pi.single y 1
def Step {J : Type} (p : ℕ) (prev : J → J) (Λ r r' : J → Fin n → ℤ) : Prop :=
  (∀ ψ, InP (Λ ψ) (r ψ)) ∧ (∀ ψ, InP (Λ ψ) (r' ψ)) ∧ ∃ ψ ψ' x y, prev ψ' = ψ ∧ x ≠ y ∧
    r' = r + Pi.single ψ (root x y) - Pi.single ψ' ((p : ℤ) • root x y)
end
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def Chr (H : Subgroup (Γ p)) (χ : Fin n → Γ p → (Qp p)ˣ) (a : Γ p → Fin n → ℤ) : Prop :=
  ∀ l, Crys H (dgL fun _ : Fin 1 => χ l) ∧ ∀ γ, HasHT H (dgL fun _ : Fin 1 => χ l) γ {a γ l}

variable (p)
def PDp : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (χ χ' : Fin n → Γ p → (Qp p)ˣ) (a a' : Γ p → Fin n → ℤ),
  Chr H χ a → Chr H χ' a' → (∀ γ, Function.Injective (a γ)) → (∀ γ, Set.range (a γ) = Set.range (a' γ)) →
  (∀ k, Brk a k ↔ Brk a' k) → Rel (dgL χ) (dgL χ')
def Same : Prop := ∀ (n : ℕ) (H H' : Subgroup (Γ p)) (η χ : Fin n → Γ p → (Qp p)ˣ) (a : Γ p → Fin n → ℤ),
  Chr H η a → Chr H' χ a → Rel (dgL η) (dgL χ)
def EndpointWithWeights : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (X : XiGeneratorFamily E) (n N : ℕ)
  (st : Fin N → Sg E × ℕ) (w : Sg E → Equiv.Perm (Fin n)) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) v ρ,
  X.Pt st h → (X.sf n st).Sol (tupleReduction X st h) → (∀ i, (h i).val = dgT (fun i => w (st i).1) v i) →
  IsAttachedToMatrix (lamOf n st) (X.mat st h) ρ → ∃ (η : Fin n → Γ p → (Qp p)ˣ) (H : Subgroup (Γ p)),
    Rel ρ (dgL η) ∧ ∀ l, Crys H (dgL fun _ : Fin 1 => η l) ∧ ∀ (γ : Γ p) (σ : Sg E), (∀ a : E, γ (σ a) = a) →
      HasHT H (dgL fun _ : Fin 1 => η l) γ {(lamOf n st σ ((w σ)⁻¹ l) : ℤ)}
def Cyc : Prop := (∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → Function.Injective (frobeniusInvComponent : SpecialFibreComponents E → SpecialFibreComponents E) ∧
    ∀ ψ ψ' : SpecialFibreComponents E, ∃ k, frobeniusInvComponent^[k] ψ = ψ') ∧
  ∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) → ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧
    (∀ (σ : Sg E) (g : Γ p), (∀ a : E, g (σ a) = σ a) → g ∈ H) ∧ ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ
variable {p}

def Pol : Prop := ∀ (p n : ℕ) (J : Type) [Finite J] (prev : J → J) (Λ r r' : J → Fin n → ℤ), 2 ≤ p →
  Function.Injective prev → (∀ ψ ψ', ∃ k, prev^[k] ψ = ψ') → (∀ ψ, prev ψ ≠ ψ) → (∀ ψ, StrictAnti (Λ ψ)) →
  (∀ ψ, InP (Λ ψ) (r ψ)) → (∀ ψ, InP (Λ ψ) (r' ψ)) →
  (∀ I, (∀ ψ, Tight (Λ ψ) (r ψ) I) ↔ ∀ ψ, Tight (Λ ψ) (r' ψ) I) →
  ∃ m : ℕ, 0 < m ∧ Relation.ReflTransGen (Step p prev ((m : ℤ) • Λ)) ((m : ℤ) • r) ((m : ℤ) • r')
def LettersLemma : Prop := ∀ (n N k : ℕ) (act : Fin N → Prop) (a : Fin N → ℕ) (w : Fin N → Equiv.Perm (Fin n))
  (x y : Fin n), x ≠ y →
  InP (fun l => (cT act a (fun _ => 1) l : ℤ)) ((fun l => (cT act a w l : ℤ)) + (k : ℤ) • root x y) →
  (∃ w' q, q ≤ N ∧ cT act a w' = cT act a w ∧ cI act a w' 0 q x + k = cI act a w' 0 q y) ∧
  (∃ w' q, q ≤ N ∧ cT act a w' = cT act a w ∧ cI act a w' q N x + k = cI act a w' q N y)
def Vert : Prop := ∀ (n : ℕ) (Λ : Fin n → ℤ) (w : Equiv.Perm (Fin n)), StrictAnti Λ →
  InP Λ (fun l => Λ (w⁻¹ l)) ∧ ∀ I, Tight Λ (fun l => Λ (w⁻¹ l)) I ↔ Low (fun l => Λ (w⁻¹ l)) I
def Mvp : Prop := ∀ (V : Type) [CommRing V] [IsDomain V] (n N p : ℕ) (S : SpecialFibreDatum V n N) (u : V) act,
  S.Act u act → Function.Injective S.prev → Associated (S.φ u) (u ^ p) →
  ∀ (w : S.J → Fin N → Equiv.Perm (Fin n)) (ψ ψ' : S.J) (x y : Fin n) (q q' : ℕ), S.prev ψ' = ψ → ψ' ≠ ψ →
  x ≠ y → q ≤ N → q' ≤ N →
  p * cI (act ψ) S.a (w ψ) 0 q x + cI (act ψ') S.a (w ψ') q' N x =
    p * cI (act ψ) S.a (w ψ) 0 q y + cI (act ψ') S.a (w ψ') q' N y →
  DiagonalTypeRel S w (Function.update (Function.update w ψ (sw (w ψ) 0 q x y)) ψ' (sw (w ψ') q' N x y))
end
end PhiModuleTheory.P
end
section

open scoped Matrix Classical
open PadicHodge PadicHodge.TriangularMinors

namespace PhiModuleTheory.P.A1
variable {n N : ℕ}
theorem cT_sw_add_cI (act : Fin N → Prop) (a : Fin N → ℕ) (x : Fin N → Equiv.Perm (Fin n)) (k r i i' l) :
    cT act a (sw x k r i i') l + cI act a x k r l = cT act a x l + cI act a x k r (Equiv.swap i i' l) := by
  rw [cT, cT, spl fun t : Fin N => k ≤ t.val ∧ t.val < r, spl (fun t : Fin N => k ≤ t.val ∧ t.val < r)
    fun t => act t ∧ ((x t)⁻¹ l).val < a t]
  have h1 := intervalCount_swap act a x k r i i' l
  have h2 : cn (fun t : Fin N => ¬ (k ≤ t.val ∧ t.val < r) ∧ act t ∧ ((sw x k r i i' t)⁻¹ l).val < a t) =
      cn (fun t : Fin N => ¬ (k ≤ t.val ∧ t.val < r) ∧ act t ∧ ((x t)⁻¹ l).val < a t) :=
    cn_congr_of_iff fun t => and_congr_right fun h => by simp [sw, h]
  simp only [cI] at h1 ⊢
  omega
theorem cT_sw_eq_add_mul_root (act : Fin N → Prop) (a : Fin N → ℕ) (w : Fin N → Equiv.Perm (Fin n)) {k r c : ℕ} {x y : Fin n}
    (ne : x ≠ y) (h : cI act a w k r x + c = cI act a w k r y) (l) :
    (cT act a (sw w k r x y) l : ℤ) = cT act a w l + c * root x y l := by
  have := cT_sw_add_cI act a w k r x y l
  by_cases h1 : l = x
  · subst h1; simp [root, ne] at this ⊢; omega
  by_cases h2 : l = y
  · subst h2; simp [root, h1] at this ⊢; omega
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at this
  simp [root, h1, h2]; omega
theorem intervalSwap_comm (w : Fin N → Equiv.Perm (Fin n)) (k r x y) : sw w k r x y = sw w k r y x := by
  funext t; simp only [sw, Equiv.swap_comm x]

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] (S : SpecialFibreDatum V n N) [Finite S.J] {u : V} {act}
theorem related_of_columnCount_eq (hA : S.Act u act) {w w' : S.J → Fin N → Equiv.Perm (Fin n)}
    (h : ∀ ψ, cT (act ψ) S.a (w ψ) = cT (act ψ) S.a (w' ψ)) : DiagonalTypeRel S w w' := fun z h1 h2 =>
  sf2 V n N S u act hA w w' z h1 h2 fun ψ l => by simpa only [card_filter_eq_predCard, cT] using congrFun (h ψ) l
noncomputable def cs (act : S.J → Fin N → Prop) (w : S.J → Fin N → Equiv.Perm (Fin n)) : S.J → Fin n → ℤ :=
  fun ψ l => cT (act ψ) S.a (w ψ) l
theorem exists_related_of_step (hL : LettersLemma) (hM : Mvp) {p : ℕ} (hA : S.Act u act) (inj : Function.Injective S.prev)
    (hφ : Associated (S.φ u) (u ^ p)) (hne : ∀ ψ, S.prev ψ ≠ ψ) (w) {r'}
    (h : Step p S.prev (cs S act fun _ _ => 1) (cs S act w) r') : ∃ w', r' = cs S act w' ∧ DiagonalTypeRel S w w' := by
  obtain ⟨-, h2, ψ, ψ', x, y, e, ne, rfl⟩ := h
  have n1 : ψ' ≠ ψ := fun c => hne ψ' (e.trans c.symm)
  obtain ⟨⟨w1, q, a1, a2, a3⟩, -⟩ := hL n N 1 (act ψ) S.a (w ψ) x y ne (by
    refine (congrArg (InP _) (funext fun l => ?_)).mp (h2 ψ)
    simp [cs, n1.symm])
  obtain ⟨-, ⟨w2, q', b1, b2, b3⟩⟩ := hL n N p (act ψ') S.a (w ψ') y x ne.symm (by
    refine (congrArg (InP _) (funext fun l => ?_)).mp (h2 ψ')
    simp [cs, n1, root]; ring)
  let w0 := Function.update (Function.update w ψ w1) ψ' w2
  have e1 : w0 ψ = w1 := by simp [w0, n1.symm]
  have e2 : w0 ψ' = w2 := by simp [w0]
  refine ⟨_, ?_, (related_of_columnCount_eq S hA (w' := w0) fun τ => ?_).trans S
    (hM V n N p S u act hA inj hφ w0 ψ ψ' x y q q' e n1 ne a1 b1 ?_)⟩
  · funext τ l
    by_cases c : τ = ψ'
    · subst c
      simp only [cs, Function.update_self, e2]
      rw [intervalSwap_comm, cT_sw_eq_add_mul_root _ _ _ ne.symm b3, b2]
      simp [n1, root, cs]; ring
    by_cases c' : τ = ψ
    · subst c'
      simp only [cs, Function.update_of_ne c, Function.update_self, e1]
      rw [cT_sw_eq_add_mul_root _ _ _ ne a3, a2]
      simp [c, cs]
    · simp [cs, c, c', w0]
  · by_cases c : τ = ψ'
    · rw [c, e2, b2]
    by_cases c' : τ = ψ
    · rw [c', e1, a2]
    · simp [w0, c, c']
  · rw [e1, e2, ← a3, ← b3]; ring
theorem related_of_reflTransGen_step (hL : LettersLemma) (hM : Mvp) {p : ℕ} (hA : S.Act u act) (inj : Function.Injective S.prev)
    (hφ : Associated (S.φ u) (u ^ p)) (hne : ∀ ψ, S.prev ψ ≠ ψ) (w w')
    (h : Relation.ReflTransGen (Step p S.prev (cs S act fun _ _ => 1)) (cs S act w) (cs S act w')) :
    DiagonalTypeRel S w w' := by
  have : ∀ r', Relation.ReflTransGen (Step p S.prev (cs S act fun _ _ => 1)) (cs S act w) r' →
      ∃ w', r' = cs S act w' ∧ DiagonalTypeRel S w w' := fun r' h => by
    induction h with
    | refl => exact ⟨w, rfl, related_of_columnCount_eq S hA fun _ => rfl⟩
    | tail _ s ih =>
      obtain ⟨w1, rfl, b⟩ := ih
      obtain ⟨w2, c, d⟩ := exists_related_of_step S hL hM hA inj hφ hne w1 s
      exact ⟨w2, c, b.trans S d⟩
  obtain ⟨w1, a, b⟩ := this _ h
  refine b.trans S (related_of_columnCount_eq S hA fun ψ => funext fun l => ?_)
  have := congrFun (congrFun a ψ) l
  simp only [cs] at this
  exact_mod_cast this.symm
end PhiModuleTheory.P.A1
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge PadicHodge.TriangularMinors

namespace PhiModuleTheory.P.SubdivisionCharacterProduct
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}
theorem exists_subdivision_character_product (hD : T.DRs p) (hN : T.Nat p) (hT : T.CoeffAinfFacts p) (hM : T.Mov p) (X : XiGeneratorFamily E)
    (st : Fin N → Sg E × ℕ) (t₁ : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (ρ : LRep p n) (q1 : X.Pt st t₁)
    (q3 : IsAttachedToMatrix (lamOf n st) (X.mat st t₁) ρ) (m : ℕ) :
    ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (hE' : E ≤ E') (X' : XiGeneratorFamily E')
      (b : Sg E × Fin (m + 1) ≃ Sg E') (u : Sg E → (IntegersTensorAinf E')ˣ),
      (∀ σ i, (X'.j (b (σ, i))).comp (inc hE') = X.j σ) ∧
      (Function.Bijective fun ψ : SpecialFibreComponents E' => ψ.comp (inc hE')) ∧
      (∀ σ i, (b (σ, i)).comp (IntermediateField.inclusion hE') = σ) ∧
      (lamOf n (stS b st) = fun σ' : Sg E' => lamOf n st (σ'.comp (IntermediateField.inclusion hE'))) ∧
      (∀ σ, (∏ i, X'.ξ (b (σ, i))) * u σ = tensorAinfInclusion hE' (X.ξ σ)) ∧
      X'.Pt (stS b st) (tS m hE' u st t₁) ∧
      IsAttachedToMatrix (lamOf n (stS b st)) (X'.mat (stS b st) (tS m hE' u st t₁)) ρ ∧
      ∀ g : SpecialFibreComponents E → GL (Fin n) (Cfl p), (∀ ψ, (g (frobeniusInvComponent ψ)).val.map (X.sf n st).φF =
          (g ψ).val * ((X.sf n st).mat (tupleReduction X st t₁) ψ).map (algebraMap _ _)) →
        ∀ ψ : SpecialFibreComponents E', (g ((frobeniusInvComponent ψ).comp (inc hE'))).val.map (X'.sf n (stS b st)).φF =
          (g (ψ.comp (inc hE'))).val *
            ((X'.sf n (stS b st)).mat (tupleReduction X' _ (tS m hE' u st t₁)) ψ).map (algebraMap _ _) := by
  obtain ⟨E', _, hE', X', b, b1, b2, b3⟩ := hT.ram E X (m + 1) m.succ_pos
  choose u hu using fun σ => (b3 σ).symm
  obtain ⟨S, S1, -, -, -⟩ := hT.nice E' inferInstance
  have un : ∀ σ, Nice (u σ).val := fun σ => by
    have : ∀ s : Finset (Fin (m + 1)), ∀ r, Nice ((∏ i ∈ s, X'.ξ (b (σ, i))) * r) → Nice r := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => exact fun r hr => ih r (hT.div E' X' _ _ (by
          rwa [Finset.prod_insert ha, mul_assoc] at hr))
    exact this _ _ (hu σ ▸ nice_tensorAinfInclusion hE' (X.nice σ))
  let st' := stS b st
  let t' := unitAbsorbedTuple hE' u st t₁
  let t₂ := tS m hE' u st t₁
  have mat2 : X'.mat st' t₂ = (X.mat st t₁).map (tensorAinfInclusion hE').toRingHom := by
    have := tup_subdivision_eq_tup_Dm_prod m (fun i => (t' i).val) (fun i c => X'.ξ (b ((st i).1, c))) fun i => (st i).2
    rw [XiGeneratorFamily.mat, XiGeneratorFamily.mat, tupleProduct_map]
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1; funext k
      induction k using Fin.cases <;> simp [t₂, tS, t', apply_ite Units.val]
    · simp only [tup, t', unitAbsorbedTuple, Fin.cons_zero, Fin.cons_succ, one_mul, Units.val_mul, partialDiagonalUnit_val, ← Matrix.mul_assoc,
        ← partialDiagonal_mul, hu, partialDiagonal_map]
      rfl
  have lam2 : lamOf n st' = fun σ' : Sg E' => lamOf n st (σ'.comp (IntermediateField.inclusion hE')) := by
    funext σ' l
    obtain ⟨⟨σ, c⟩, rfl⟩ := b.surjective σ'
    rw [(b1 σ c).1, lamOf, lamOf, card_filter_univ_eq_natCard, card_filter_univ_eq_natCard]
    refine Eq.trans (card_div' (m + 1) fun i c' => b ((st i).1, c') = b (σ, c) ∧ l.val < (st i).2) ?_
    rw [Finset.sum_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_true]
  have q4 : IsAttachedToMatrix (lamOf n st') (X'.mat st' t₂) ρ := by rw [lam2, mat2]; exact hM.ext E E' hE' n _ _ ρ q3
  have nt' : ∀ i a c, Nice ((t' i).val a c) := fun i a c => by
    rw [← S1, show t' i = _ * _ from rfl, Units.val_mul, Matrix.mul_apply]
    refine sum_mem fun k _ => mul_mem ?_ ((S1 _).2 (nice_tensorAinfInclusion hE' (q1.1 i k c)))
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, Units.val_one, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    | succ i =>
      rw [Fin.cons_succ, partialDiagonalUnit_val, Dm, Matrix.diagonal_apply]
      split_ifs; exacts [(S1 _).2 (un _), one_mem _, zero_mem _]
  have pt2 : X'.Pt st' t₂ := ⟨fun k a c => by
    induction k using Fin.cases with
    | zero => exact nt' _ _ _
    | succ k =>
      simp only [t₂, tS, Fin.cons_succ]
      split_ifs
      · exact nt' _ _ _
      · rw [← S1, Units.val_one, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _],
    q4.exact (hD _ (hN.fin E' inferInstance).1)⟩
  refine ⟨E', inferInstance, hE', X', b, u, fun σ i => (b1 σ i).2, b2, fun σ i => (b1 σ i).1, lam2, hu, pt2, q4, fun g hg ψ => ?_⟩
  have := hg (AlgHom.comp ψ (inc hE'))
  erw [mat_red] at this
  erw [mat_red, mat2]
  refine this.trans (congrArg _ ?_)
  ext i j; exact congrArg (algebraMap (Fl p) _) (reduction_tensorAinfInclusion hE' ψ _).symm

theorem exists_isDiagonal_subdivision {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (hE' : E ≤ E') (X : XiGeneratorFamily E) (X' : XiGeneratorFamily E') {m : ℕ}
    (b : Sg E × Fin (m + 1) ≃ Sg E') (u : Sg E → (IntegersTensorAinf E')ˣ) (st : Fin N → Sg E × ℕ)
    (t₁ : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n))
    (z : (X.sf n st).IsDiagonalChain w (tupleReduction X st t₁)) : ∃ z₂, (X'.sf n (stS b st)).IsDiagonalChain
      (fun ψ k => w (AlgHom.comp ψ (inc hE')) k.divNat) z₂ ∧
      (X'.sf n (stS b st)).SameLatticeChain (tupleReduction X' _ (tS m hE' u st t₁)) z₂ := by
  obtain ⟨v, z1⟩ := z
  let st' := stS b st
  let t' := unitAbsorbedTuple hE' u st t₁
  let t₂ := tS m hE' u st t₁
  let w' : SpecialFibreComponents E' → Fin (N * (m + 1)) → Equiv.Perm (Fin n) := fun ψ k => w (ψ.comp (inc hE')) k.divNat
  have mt' : ∀ (ψ : SpecialFibreComponents E') i, ∃ v' : Fin n → (Fl p)ˣ,
      Matrix.GeneralLinearGroup.map (red ψ).toRingHom (t' i) = dgU v' * pmU _
        (((Fin.cons 1 (w (ψ.comp (inc hE'))) : Fin (N + 1) → _) i)⁻¹ *
          (Fin.snoc (w (ψ.comp (inc hE'))) 1 : Fin (N + 1) → _) i) := fun ψ i => by
    obtain ⟨v', hv⟩ := exists_eq_diagonalUnit_mul_permUnit _ _ _ _ (z1 (ψ.comp (inc hE')) i)
    have e : Matrix.GeneralLinearGroup.map (red ψ).toRingHom
        (Matrix.GeneralLinearGroup.map (tensorAinfInclusion hE').toRingHom (t₁ i)) = tupleReduction X st t₁ (ψ.comp (inc hE')) i := by
      ext a c; exact reduction_tensorAinfInclusion hE' ψ _
    rw [show t' i = _ * _ from rfl, map_mul, e, hv, ← mul_assoc]
    induction i using Fin.cases with
    | zero => exact ⟨v', by simp⟩
    | succ i =>
      refine ⟨(fun l => Units.map (red ψ).toRingHom.toMonoidHom (if l.val < (st i).2 then u (st i).1 else 1)) * v', ?_⟩
      rw [diagonalUnit_mul, Fin.cons_succ]
      congr 2
      ext a c
      by_cases e : a = c <;> simp [dgU, dU, e]
  exact (X'.sf n st').mono_eq w' (tupleReduction X' st' t₂) fun ψ k => by
    induction k using Fin.cases with
    | zero =>
      rw [snoc_div m _ _ _ 0 (by simp)]
      exact mt' ψ 0
    | succ k =>
      simp only [tupleReduction, t₂, tS, Fin.cons_succ]
      split_ifs with e
      · have e' : k.val % (m + 1) = m := congrArg Fin.val e
        rw [snoc_div m _ _ _ k.divNat.succ (by
          rw [Fin.val_succ, Fin.val_succ, succ_div', if_pos e']; rfl)]
        exact mt' ψ k.divNat.succ
      · have e' : k.val % (m + 1) ≠ m := fun h => e (Fin.ext h)
        rw [snoc_div m _ _ _ k.divNat.castSucc (by
          rw [Fin.val_succ, succ_div', if_neg e']; rfl), Fin.snoc_castSucc]
        exact ⟨1, by simp [w', diagonalUnit_one, pmU, pm_one, Units.ext_iff]⟩

theorem ex_st (lam : Sg E → Fin n → ℕ) (anti : ∀ σ, Antitone (lam σ)) :
    ∃ (N : ℕ) (st : Fin N → Sg E × ℕ), lamOf n st = lam := by
  let h := ∑ σ, ∑ l, lam σ l
  have hh : ∀ σ l, lam σ l ≤ h := fun σ l =>
    (Finset.single_le_sum (f := lam σ) (by simp) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun σ => ∑ l, lam σ l) (by simp) (Finset.mem_univ σ))
  let e := (Fintype.equivFin (Sg E × Fin h)).symm
  refine ⟨_, fun i => ((e i).1, (Finset.univ.filter fun l => (e i).2.val < lam (e i).1 l).card), ?_⟩
  funext σ l
  have k : ∀ c : ℕ, l.val < (Finset.univ.filter fun l => c < lam σ l).card ↔ c < lam σ l := fun c =>
    Fin.lt_card_filter_univ_iff_apply_of_imp _ fun i j hij hi => hi.trans_le (anti σ hij)
  rw [lamOf, ← Finset.card_range (lam σ l)]
  refine Finset.card_bij (fun i _ => (e i).2.val) (fun i hi => ?_) (fun i hi j hj hij => ?_) fun c hc => ?_
  · obtain ⟨rfl, h2⟩ := (Finset.mem_filter.1 hi).2
    exact Finset.mem_range.2 ((k _).1 h2)
  · exact e.injective (Prod.ext ((Finset.mem_filter.1 hi).2.1.trans (Finset.mem_filter.1 hj).2.1.symm)
      (Fin.ext hij))
  · have hc := Finset.mem_range.1 hc
    exact ⟨e.symm (σ, ⟨c, hc.trans_le (hh σ l)⟩), by simpa using (k c).2 hc, by simp⟩

theorem ex_sol (hF : T.TiltProperties p) {J : Type} [Finite J] (τ : J → J) (inj : Function.Injective τ) (mm : J → Fl p)
    (h0 : ∀ ψ, mm ψ ≠ 0) : ∃ y : J → Fl p, ∀ ψ, y ψ ≠ 0 ∧ y (τ ψ) ^ p = y ψ * mm ψ := by
  let e := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 inj)
  have hT : ∀ ψ, τ^[orderOf e] ψ = ψ := fun ψ => by
    rw [show τ = ⇑e from rfl, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]; rfl
  have T0 : 0 < orderOf e := orderOf_pos e
  generalize orderOf e = T at hT T0
  have p1 : 1 < p ^ T := Nat.one_lt_pow T0.ne' (Fact.out : p.Prime).one_lt
  choose μ hμ using fun ψ => hF.root (Polynomial.X ^ (p ^ T - 1) - Polynomial.C (mm ψ))
    (Polynomial.monic_X_pow_sub_C _ (by omega)) (by rw [Polynomial.natDegree_X_pow_sub_C]; omega)
  have hμ' : ∀ ψ, μ ψ ^ (p ^ T - 1) = mm ψ := fun ψ => by simpa [sub_eq_zero] using hμ ψ
  have μ0 : ∀ ψ, μ ψ ≠ 0 := fun ψ h => h0 ψ (by rw [← hμ', h, zero_pow (by omega)])
  refine ⟨fun ψ => ∏ k ∈ Finset.range T, μ (τ^[k] ψ) ^ p ^ k,
    fun ψ => ⟨Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (μ0 _), ?_⟩⟩
  have := (Finset.prod_range_succ' (fun k => μ (τ^[k] ψ) ^ p ^ k) T).symm.trans
    (Finset.prod_range_succ (fun k => μ (τ^[k] ψ) ^ p ^ k) T)
  simp only [hT, Function.iterate_zero, id, pow_zero, pow_one, Function.iterate_succ_apply, pow_succ p,
    pow_mul, Finset.prod_pow] at this
  refine mul_right_cancel₀ (μ0 ψ) (this.trans ?_)
  rw [mul_assoc, ← hμ', ← pow_succ, Nat.sub_add_cancel p1.le]

theorem ex_pt (hF : T.TiltProperties p) [Finite (SpecialFibreComponents E)] (inj : Function.Injective (frobeniusInvComponent : SpecialFibreComponents E → SpecialFibreComponents E)) (X : XiGeneratorFamily E)
    (st : Fin N → Sg E × ℕ) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n)) :
    ∃ z, (X.sf n st).IsDiagonalChain w z ∧ (X.sf n st).Sol z := by
  let z : (X.sf n st).Tp (Fl p) := fun ψ i => pmU _ (((Fin.cons 1 (w ψ) : Fin (N + 1) → _) i)⁻¹ *
    (Fin.snoc (w ψ) 1 : Fin (N + 1) → _) i)
  have hz : ∀ ψ i, (z ψ i).val = dgT (w ψ) (fun _ => 1) i := fun ψ i => by
    simp [z, dgT, pmU, permMatrix_map_mul₂]
  have d0 : ∀ ψ i, (X.sf n st).d ψ i ≠ 0 := fun ψ i h => by
    obtain ⟨a, -, c⟩ := X.act' (n := n) hF st
    by_cases e : ψ = X.j (st i).1
    · exact a (((c ψ i).1 e).eq_zero_iff.1 h)
    · exact ((c ψ i).2 e).ne_zero h
  let mm : Fin n → SpecialFibreComponents E → Fl p := fun l ψ =>
    ∏ i, if ((w ψ i)⁻¹ l).val < (X.sf n st).a i then (X.sf n st).d ψ i else 1
  choose y hy using fun l => ex_sol hF frobeniusInvComponent inj (mm l) fun ψ => Finset.prod_ne_zero_iff.2 fun i _ => by
    split_ifs; exacts [d0 ψ i, one_ne_zero]
  refine ⟨z, ⟨_, hz⟩, fun ψ => dgU fun l => Units.mk0 (algebraMap _ _ (y l ψ))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (hy l ψ).1), fun ψ => ?_⟩
  simp only [SpecialFibreDatum.mat, hz, dgT]
  rw [tup_Dm_eq_pm_mul_diagonal, inv_one, pm_one, Matrix.one_mul]
  simp only [dgU, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, Units.val_mk0, φF_eq, mul_one]
  congr 1; funext l
  rw [← map_pow, ← map_mul]
  exact congrArg _ (hy l ψ).2

theorem cT_eq_sum_lamOf (X : XiGeneratorFamily E) (st : Fin N → Sg E × ℕ) (W : Sg E → Equiv.Perm (Fin n)) (ψ : SpecialFibreComponents E) (l) :
    cT (fun i => ψ = X.j (st i).1) (fun i => (st i).2) (fun i => W (st i).1) l =
      ∑ σ with ψ = X.j σ, lamOf n st σ ((W σ)⁻¹ l) := by
  rw [cT, cn, card_filter_univ_eq_natCard, card_fib' (fun i => (st i).1) X.j, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => if_congr Iff.rfl ?_ rfl
  rw [lamOf, card_filter_univ_eq_natCard]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun i => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun i => (st i).1 = σ) fun i => ((W σ)⁻¹ l).val < (st i).2))
  rw [i.2]
theorem cT_divNat_eq_mul (m : ℕ) (act : Fin N → Prop) (a : Fin N → ℕ) (w : Fin N → Equiv.Perm (Fin n)) (l) :
    cT (fun k : Fin (N * m) => act k.divNat) (fun k => a k.divNat) (fun k => w k.divNat) l = m * cT act a w l := by
  rw [cT, cn, card_filter_univ_eq_natCard, card_div' m fun i _ => act i ∧ ((w i)⁻¹ l).val < a i, cT, cn, card_filter_univ_eq_natCard]; simp
theorem j_surj (hF : T.TiltProperties p) (X : XiGeneratorFamily E) (ψ : SpecialFibreComponents E) : ∃ σ, ψ = X.j σ := by
  by_contra c
  push Not at c
  have h := (X.prod.map (red ψ)).isUnit (by
    rw [map_prod]; exact IsUnit.prod_univ_iff.2 fun σ => X.inact σ ψ (c σ))
  have e : red ψ ((1 : OE E) ⊗ₜ xi p) = -pb p := by rw [← cc_xi]; simp [red]
  rw [e, IsUnit.neg_iff] at h
  have := (hF.dvd _ 1).1 h.dvd
  simp only [nF, hF.pb, map_one] at this
  exact absurd (by simpa using this) (norm_p_lt (p := p)).not_ge
end
end PhiModuleTheory.P.SubdivisionCharacterProduct
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge

namespace PhiModuleTheory.P
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n N : ℕ}
namespace DiagonalRelation
theorem rel_diag' (B : Bas p) (hF : T.FundamentalExactSequenceAllCoeffs p) (w : Sg E → Equiv.Perm (Fin n)) (lam : Sg E → Fin n → ℕ)
    (δ : ∀ l, Dat (fun σ (_ : Fin 1) => lam σ ((w σ)⁻¹ l)) (AlgHom.id ℤ_[p] (OE E))) (hD) {ρ}
    (ha : IsAttachedToDatum (Dat.diag B.C hD w lam δ) ρ) : ∃ (η : Fin n → Γ p → (Qp p)ˣ) (H : Subgroup (Γ p)),
    Rel ρ (dgL η) ∧ ∀ l, Crys H (dgL fun _ : Fin 1 => η l) ∧ ∀ (γ : Γ p) (σ : Sg E), (∀ a : E, γ (σ a) = a) →
      HasHT H (dgL fun _ : Fin 1 => η l) γ {(lam σ ((w σ)⁻¹ l) : ℤ)} := by
  have hA := (B.N.fin E inferInstance).1
  obtain ⟨κ, m, hi⟩ := interp B (h := le_refl E) inferInstance (Dat.diag B.C hD w lam δ)
  let S := ab (B.M _ hA) hD (hF _ hA)
  obtain ⟨b, hb⟩ := Ab.exists_hasEntriesInLattice (S := S) κ (PiU B.C w).val
  choose δ' H r a1 n1 g1 using fun l => approx B hA (δ l) κ (m - b).toNat
  obtain ⟨U, u1', u2⟩ := exists_open_and (exists_open_fin (fun l g => g ∈ H l)
    fun l => ⟨H l, (g1 l).op, fun _ h => h⟩) (exists_open_subgroup_fix_embeddings E)
  let r' : Γ p → GL (Fin n) (OE E) := fun g => dgU fun l => u1 (r l g)
  have dv : ∀ (s : OE E) g, (∀ l, s ∣ ((r l g).val - 1) 0 0) → ∀ i j, s ∣ ((r' g).val - 1) i j :=
    fun s g h i j => by
      by_cases e : i = j
      · simpa [e, r', dgU, u1_val] using h j
      · simp [e, r', dgU]
  have gd : GalOn (Dat.diag B.C hD w lam δ') U r' := by
    refine ⟨u1', fun a ha b hb => ?_, fun g hg => dv _ g fun l => (g1 l).one g ((u2 g hg).1 l) 0 0,
      fun k => ?_, fun g hg => ?_, fun g hg => ?_, fun g hg => (u2 g hg).2⟩
    · rw [← diagonalUnit_mul]
      refine congrArg dgU (funext fun l => ?_)
      rw [(g1 l).hom a ((u2 a ha).1 l) b ((u2 b hb).1 l), u1, map_mul]; rfl
    · choose V v1 v2 using fun l => (g1 l).cont k
      obtain ⟨V', w1, w2⟩ := exists_open_fin (fun l g => g ∈ V l) fun l => ⟨V l, v1 l, fun _ h => h⟩
      exact ⟨V', w1, fun g a b => dv _ g fun l => v2 l g (w2 g a l) ((u2 g b).1 l) 0 0⟩
    · simp only [Dat.diag, r', dgU, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
      congr 1; funext l
      rw [u1_val]
      exact (mul_apply_fin_one₂ _ _).symm.trans (congrFun (congrFun ((g1 l).inv g ((u2 g hg).1 l)) 0) 0)
    · simp only [Dat.diag, Units.val_mul, Matrix.map_mul, map_gD_PiU_eq_self B.C w g (u2 g hg).2, dgU,
        Matrix.diagonal_map (map_zero _), u1_val]
      congr 2; funext l
      exact congrFun (congrFun ((g1 l).fixγ g ((u2 g hg).1 l)) 0) 0
  obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, r2⟩ := ha κ m
  have e : toL r' = dgL fun l g => Units.map (OE E).val.toRingHom.toMonoidHom (u1 (r l g)) := by
    funext g; ext i j
    by_cases e : i = j <;> simp [e, toL, r', dgU, dgL]
  have e1 : ∀ l, toL (r l) = dgL fun (_ : Fin 1) g => Units.map (OE E).val.toRingHom.toMonoidHom (u1 (r l g)) :=
    fun l => by
    funext g; ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [toL, dgL, u1_val]
  refine ⟨_, U, e ▸ r2.trans
    (hi _ _ _ _ _ _ a2 (by simp only [Dat.diag, a1]) n2 (fun i j => ?_) g2 gd), fun l => ?_⟩
  · obtain ⟨c1, c2, c3⟩ := B.R 1 E E le_rfl _ _ (H l) (r l) inferInstance (g1 l)
    have R := B.law.res 1 (H l) U (toL (r l)) (toL (r l)) 1 1 u1' (by simpa using fun g hg => (u2 g hg).1 l)
      (by simp)
    rw [← e1]
    refine ⟨R.1 c1, fun γ σ hγ => ((R.2.2.2.1 (B.law.hodgeTateOfDeRham _ _ _ c2)).2 γ _).1 ?_⟩
    simpa using c3 γ σ hγ
  simp only [Dat.diag, Units.val_mul, ← Matrix.sub_mul, ← mem_GD_natCast_iff_SmD hD]
  refine (Ab.HasEntriesInLattice.mul (S := S) (a := (m - b).toNat) (fun i j => ?_) hb).mono le_rfl (by omega) i j
  by_cases e : i = j
  · simpa [e, dgU, u1_val, S, ab] using (mem_GD_natCast_iff_SmD hD _ _ _).2 (n1 j 0 0)
  · simpa [e, dgU] using zero_mem _
end DiagonalRelation

set_option maxHeartbeats 1000000 in
theorem endpointWithWeights₂ (B : Bas p) (hFl : T.TiltProperties p) (hAi : T.Ai p) (hF : T.FundamentalExactSequenceAllCoeffs p) (hT : T.CoeffAinfFacts p) (hZ : T.FrobeniusMatrixLifting p)
    (hMv : T.Mov p) : EndpointWithWeights p := by
  rintro E _ X n N st w h v ρ p1 ⟨g, hg⟩ e ⟨δ₀, d1, d2⟩
  have hA := (B.N.fin E inferInstance).1
  have hD := B.D _ hA
  have bk := hMv.ex E X n N st h p1 ⟨g, hg⟩
  let a : Fin n → IntegersTensorAinf E := fun l => (∏ i, if ((w (st i).1)⁻¹ l).val < (st i).2 then X.ξ (st i).1 else 1) * v l
  have em : X.mat st h = Matrix.diagonal a := by
    simp only [XiGeneratorFamily.mat, e, dgT]
    rw [tup_Dm_eq_pm_mul_diagonal, inv_one, pm_one, Matrix.one_mul]
  obtain ⟨v', hv⟩ : ∃ v' : Fin n → (IntegersTensorAinf E)ˣ, ∀ l, (v' l).val = v l := by
    have h1 := e (Fin.last N)
    rw [dgT, if_pos rfl, ← permMatrix_map_mul₂] at h1
    generalize ((Fin.cons 1 fun i => w (st i).1 : Fin (N + 1) → _) (Fin.last N))⁻¹ *
      (Fin.snoc (fun i => w (st i).1) 1 : Fin (N + 1) → _) (Fin.last N) = s at h1
    have := ((pmU _ s)⁻¹ * h (Fin.last N)).isUnit
    rw [Units.val_mul, h1, show pm _ s = (pmU _ s).val from rfl, Units.inv_mul_cancel_left] at this
    choose v' hv using Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 this)
    exact ⟨v', hv⟩
  have rk : ∀ l, ∃ δ : Dat (fun σ (_ : Fin 1) => lamOf n st σ ((w σ)⁻¹ l)) (AlgHom.id ℤ_[p] (OE E)),
      IsDatOf (Matrix.of fun _ _ => algebraMap _ _ (a l)) δ := fun l => by
    obtain ⟨b, hb⟩ : a l ∣ (1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ N) := by
      rw [← one_pow N, ← Algebra.TensorProduct.tmul_pow]
      simp only [a, ← hv, Units.mul_right_dvd]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun _ => (1 : OE E) ⊗ₜ[ℤ_[p]] xi p) fun i _ => ?_).trans (by simp)
      split_ifs
      exacts [(Finset.dvd_prod_of_mem _ (Finset.mem_univ _)).trans X.prod.dvd, one_dvd _]
    have col : ∀ ψ k, (g (frobeniusInvComponent ψ)).val k l ^ p = (g ψ).val k l * algebraMap _ _ (red ψ (a l)) :=
      fun ψ k => by
        have := congrFun (congrFun (hg ψ) k) l
        erw [mat_red, em] at this
        rw [Matrix.map_apply, φF_eq, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
          Matrix.mul_diagonal] at this
        exact this
    have a0 : ∀ ψ, algebraMap _ (Cfl p) (red ψ (a l)) ≠ 0 := fun ψ h0 => by
      have := congrArg (red ψ) hb
      rw [map_mul, (map_eq_zero_iff _ (IsFractionRing.injective (Fl p) (Cfl p))).1 h0, zero_mul] at this
      rw [← one_pow N, ← Algebra.TensorProduct.tmul_pow, map_pow] at this
      refine pb_ne_zero_of_Fl1 hFl (neg_eq_zero.1 ?_)
      rw [← cc_xi]
      simpa [red] using eq_zero_of_pow_eq_zero this
    have : Nonempty (Fin n) := ⟨l⟩
    let k : SpecialFibreComponents E → Fin n := fun ψ => Classical.epsilon fun k => (g ψ).val k l ≠ 0
    have k0 : ∀ ψ, (g ψ).val (k ψ) l ≠ 0 := fun ψ => Classical.epsilon_spec (p := fun k => (g ψ).val k l ≠ 0) (by
      by_contra hc
      push Not at hc
      have := congrFun (congrFun (g ψ).inv_mul l) l
      simp [Matrix.mul_apply, hc] at this)
    have k1 : ∀ ψ, k (frobeniusInvComponent ψ) = k ψ := fun ψ => congrArg Classical.epsilon (funext fun j => by
      rw [eq_iff_iff, ← pow_ne_zero_iff (Fact.out : p.Prime).ne_zero, col, mul_ne_zero_iff,
        and_iff_left (a0 ψ)])
    have eb : (Matrix.of fun _ _ => a l : Matrix (Fin 1) (Fin 1) _) * (Matrix.of fun _ _ => b) =
        ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ N)) • (1 : Matrix _ _ _) := by
      ext1 i j; simp [Matrix.mul_apply, hb, Subsingleton.elim i j]
    obtain ⟨Z, Y, z1, z2⟩ := exists_frobenius_trivialization_matrix hFl B.N hT hZ _ _ eb
      (fun ψ => dgU fun _ => Units.mk0 _ (k0 ψ)) fun ψ i j => by
        simp [dgU, Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, k1, col]
    refine mkDat hFl hAi B.M B.D _ E 1 _ _ _ hA ⟨fun _ _ => by simpa [em] using bk.1 l l, Z, Y,
      Matrix.of fun _ _ => algebraMap _ _ b, N, z1, z2, ?_⟩ ?_
    · ext1 i j
      simp [Matrix.mul_apply, ← map_mul, ← hb, Subsingleton.elim i j, iR, ← map_pow]
    · obtain ⟨u, hu⟩ := (step_prod' B.C X st w l).symm
      refine ⟨1, dgU fun _ => u * Units.map ((coeffAinfToBdRPlus p _).comp (algebraMap _ _)).toMonoidHom (v' l), ?_⟩
      ext1 i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Units.val_one, Matrix.one_mul, mul_apply_fin_one₂, Del_cmp B.C]
      simp only [Matrix.map_apply, Matrix.of_apply, a, map_mul, ← hv, dgU, Matrix.diagonal_apply_eq,
        Units.val_mul, ← mul_assoc]
      exact congrArg (· * _) hu.symm
  choose δ hδ using rk
  refine DiagonalRelation.rel_diag' B hF w _ δ hD (att_of_isDatOf_of_isDatOf B (dwork hFl hAi B.M) (h := le_refl E) inferInstance bk d1 ?_ d2)
  choose X' H' x1 x2 x3 using hδ
  choose y y1 y2 using fun l => (x1 l).1
  obtain ⟨z, z1, z2⟩ := exists_common_divisor_nF_lt_one hFl y y1
  rw [em, Matrix.diagonal_map (map_zero _)]
  refine ⟨dgU fun l => u1 (X' l), dgU (fun l => u1 (H' l)) * PiU B.C w, ⟨⟨z, z1, fun i j => ?_⟩, ?_⟩, ?_, ?_⟩
  · by_cases e : i = j
    · simpa [e, dgU, u1_val] using (map_dvd _ (map_dvd _ (map_dvd (WittVector.teichmuller p) (z2 j)))).trans
        (y2 j 0 0)
    · simp [e, dgU]
  · simp only [dgU, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, u1_val]
    congr 1; funext l
    exact (mul_apply_fin_one₂ _ _).symm.trans ((congrFun (congrFun (x1 l).2 0) 0).trans (mul_apply_fin_one₂ _ _))
  · simp only [Dat.diag, dgU, Matrix.diagonal_map (map_zero _), u1_val, x2]; rfl
  · simp only [Dat.diag, Units.val_mul]
    rw [Matrix.mul_assoc _ (PiU B.C w).val]
    refine Eq.trans ?_ (congrArg ((dgU fun l => u1 (H' l)).val * ·) (diagonal_mul_perm_eq_perm_mul_xiDiagonal B.C w (lamOf n st)))
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ιH_eq hD]
    simp only [dgU, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, u1_val]
    congr 2; funext l
    have := congrFun (congrFun (x3 l) 0) 0
    rw [mul_apply_fin_one₂, mul_apply_fin_one₂, mul_apply_fin_one₂] at this
    rw [ιH_eq]; exact this
end
end PhiModuleTheory.P
end
section

open scoped Classical

namespace PhiModuleTheory.P.RationalPolytopeTightness
noncomputable section
variable {n : ℕ} {J : Type}

def InRationalPolytope (Λ : Fin n → ℤ) (r : Fin n → ℚ) : Prop :=
  ∑ l, r l = (gSum Λ n : ℚ) ∧ ∀ I : Finset (Fin n), (gSum Λ I.card : ℚ) ≤ ∑ l ∈ I, r l
def IsRationalTightSet (Λ : Fin n → ℤ) (r : Fin n → ℚ) (I : Finset (Fin n)) : Prop :=
  ∑ l ∈ I, r l = (gSum Λ I.card : ℚ)
def rationalRoot (x y : Fin n) : Fin n → ℚ := Pi.single x 1 - Pi.single y 1
def RationalColumnMove (p : ℕ) (prev : J → J) (ψ' : J) (v : Fin n → ℚ) : J → Fin n → ℚ :=
  Pi.single (prev ψ') v - Pi.single ψ' ((p : ℚ) • v)
def Good (Λ : J → Fin n → ℤ) (R : J → Fin n → ℚ) : Prop := ∀ ψ, InRationalPolytope (Λ ψ) (R ψ)
def IsRationalSegment (p : ℕ) (prev : J → J) (Λ : J → Fin n → ℤ) (R R' : J → Fin n → ℚ) : Prop :=
  Good Λ R ∧ Good Λ R' ∧ ∃ ψ' x y, ∃ t : ℚ, x ≠ y ∧ 0 ≤ t ∧ R' = R + RationalColumnMove p prev ψ' (t • rationalRoot x y)
def ratCastPoint₂ (z : J → Fin n → ℤ) : J → Fin n → ℚ := fun ψ a => (z ψ a : ℚ)
def ratIndicator (I : Finset (Fin n)) (x : Fin n) : ℚ := if x ∈ I then 1 else 0

lemma gSum_zero (Λ : Fin n → ℤ) : gSum Λ 0 = 0 := by
  unfold gSum
  apply Finset.sum_eq_zero
  intro l hl
  have := l.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hl
  omega

lemma gSum_n (Λ : Fin n → ℤ) : gSum Λ n = ∑ l, Λ l := by
  unfold gSum
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext l
  simp

lemma gSum_succ (Λ : Fin n → ℤ) (k : ℕ) (hk : k < n) :
    gSum Λ (k + 1) = gSum Λ k + Λ ⟨n - 1 - k, by omega⟩ := by
  unfold gSum
  have h : (Finset.univ.filter fun l : Fin n => n ≤ l.val + (k + 1)) =
      insert (⟨n - 1 - k, by omega⟩ : Fin n) (Finset.univ.filter fun l : Fin n => n ≤ l.val + k) := by
    ext l
    have := l.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert, add_comm]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  omega

lemma conv {Λ : Fin n → ℤ} (hΛ : StrictAnti Λ) (a c s : ℕ) (hac : a < c) (hs : c + s ≤ n) :
    gSum Λ (a + s) - gSum Λ a ≤ gSum Λ (c + s) - gSum Λ c ∧
      (1 ≤ s → gSum Λ (a + s) - gSum Λ a < gSum Λ (c + s) - gSum Λ c) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ih' := (ih (by omega)).1
    have h1 := gSum_succ Λ (a + s) (by omega)
    have h2 := gSum_succ Λ (c + s) (by omega)
    have h3 : Λ ⟨n - 1 - (a + s), by omega⟩ < Λ ⟨n - 1 - (c + s), by omega⟩ := by
      apply hΛ
      simp only [Fin.mk_lt_mk]
      omega
    rw [← add_assoc a, ← add_assoc c, h1, h2]
    constructor
    · linarith
    · intro _
      linarith

lemma comparable {Λ : Fin n → ℤ} {r : Fin n → ℚ} (hΛ : StrictAnti Λ) (hr : InRationalPolytope Λ r)
    {I I' : Finset (Fin n)} (h : IsRationalTightSet Λ r I) (h' : IsRationalTightSet Λ r I') : I ⊆ I' ∨ I' ⊆ I := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  have c1 : (I ∩ I').card < I.card := Finset.card_lt_card (by
    refine ⟨Finset.inter_subset_left, fun hh => h1 ?_⟩
    intro x hx
    exact (Finset.mem_inter.1 (hh hx)).2)
  have c2 : (I ∩ I').card < I'.card := Finset.card_lt_card (by
    refine ⟨Finset.inter_subset_right, fun hh => h2 ?_⟩
    intro x hx
    exact (Finset.mem_inter.1 (hh hx)).1)
  have c3 := Finset.card_union_add_card_inter I I'
  have c4 : (I ∪ I').card ≤ n := by simpa using Finset.card_le_univ (I ∪ I')
  obtain ⟨s, hs⟩ : ∃ s, I.card = (I ∩ I').card + s := ⟨I.card - (I ∩ I').card, by omega⟩
  have c5 : (I ∪ I').card = I'.card + s := by omega
  have key := (conv hΛ (I ∩ I').card I'.card s c2 (by omega)).2 (by omega)
  rw [← hs, ← c5] at key
  have e1 := Finset.sum_union_inter (s₁ := I) (s₂ := I') (f := r)
  have e2 := hr.2 (I ∪ I')
  have e3 := hr.2 (I ∩ I')
  have key' : ((gSum Λ I.card : ℤ) : ℚ) - gSum Λ (I ∩ I').card < (gSum Λ (I ∪ I').card : ℚ) - gSum Λ I'.card := by
    exact_mod_cast key
  unfold IsRationalTightSet at h h'
  linarith

lemma isRationalTightSet_empty (Λ : Fin n → ℤ) (r : Fin n → ℚ) : IsRationalTightSet Λ r ∅ := by
  simp [IsRationalTightSet, gSum_zero]

lemma isRationalTightSet_univ {Λ : Fin n → ℤ} {r : Fin n → ℚ} (h : InRationalPolytope Λ r) : IsRationalTightSet Λ r Finset.univ := by
  simpa [IsRationalTightSet] using h.1

lemma sum_ind_root (I : Finset (Fin n)) (x y : Fin n) :
    ∑ l ∈ I, rationalRoot x y l = ratIndicator I x - ratIndicator I y := by
  simp [rationalRoot, ratIndicator, Finset.sum_sub_distrib, Finset.sum_pi_single']

lemma sum_univ_root (x y : Fin n) : ∑ l, rationalRoot x y l = 0 := by
  rw [sum_ind_root]
  simp [ratIndicator]

lemma rationalColumnMove_apply (p : ℕ) (prev : J → J) (ψ' ψ : J) (v : Fin n → ℚ) :
    RationalColumnMove p prev ψ' v ψ = (if ψ = prev ψ' then v else 0) - (if ψ = ψ' then (p : ℚ) • v else 0) := by
  simp only [RationalColumnMove, Pi.sub_apply, Pi.single_apply]

lemma rationalColumnMove_add (p : ℕ) (prev : J → J) (ψ' : J) (v w : Fin n → ℚ) :
    RationalColumnMove p prev ψ' (v + w) = RationalColumnMove p prev ψ' v + RationalColumnMove p prev ψ' w := by
  funext ψ
  simp only [Pi.add_apply, rationalColumnMove_apply]
  split_ifs <;> simp [smul_add] <;> abel

lemma rationalColumnMove_smul (p : ℕ) (prev : J → J) (ψ' : J) (s : ℚ) (v : Fin n → ℚ) :
    RationalColumnMove p prev ψ' (s • v) = s • RationalColumnMove p prev ψ' v := by
  funext ψ
  simp only [Pi.smul_apply, rationalColumnMove_apply]
  split_ifs <;> simp [smul_sub, smul_comm s]

lemma sum_Ev (p : ℕ) (prev : J → J) (ψ' ψ : J) (v : Fin n → ℚ) (I : Finset (Fin n)) :
    ∑ l ∈ I, RationalColumnMove p prev ψ' v ψ l =
      (if ψ = prev ψ' then ∑ l ∈ I, v l else 0) - (if ψ = ψ' then (p : ℚ) * ∑ l ∈ I, v l else 0) := by
  rw [rationalColumnMove_apply]
  split_ifs <;> simp [Finset.sum_sub_distrib, Finset.mul_sum]

lemma inRationalPolytope_cast {Λ r : Fin n → ℤ} (h : InP Λ r) : InRationalPolytope Λ (fun a => (r a : ℚ)) := by
  refine ⟨?_, fun I => ?_⟩
  · rw [gSum_n]
    show ∑ l, (r l : ℚ) = _
    exact_mod_cast h.1
  · show _ ≤ ∑ l ∈ I, (r l : ℚ)
    exact_mod_cast h.2 I

lemma tight_iff {Λ r : Fin n → ℤ} (I : Finset (Fin n)) :
    IsRationalTightSet Λ (fun a => (r a : ℚ)) I ↔ Tight Λ r I := by
  unfold IsRationalTightSet Tight
  show ∑ l ∈ I, (r l : ℚ) = _ ↔ _
  norm_cast

end
end PhiModuleTheory.P.RationalPolytopeTightness
end
section

open scoped Classical

namespace PhiModuleTheory.P.TightSetDecrease
open PhiModuleTheory.P.RationalPolytopeTightness
noncomputable section
variable {n : ℕ} {J : Type}

abbrev TgtAt (Λ : J → Fin n → ℤ) (R : J → Fin n → ℚ) (ψ : J) (I : Finset (Fin n)) : Prop :=
  IsRationalTightSet (Λ ψ) (R ψ) I

lemma exists_eta {α : Type} [Finite α] (P : α → Prop) (f : α → ℚ) (h : ∀ a, P a → 0 < f a) :
    ∃ η : ℚ, 0 < η ∧ ∀ a, P a → η ≤ f a := by
  by_cases he : Nonempty {a // P a}
  · obtain ⟨m, hm⟩ := Finite.exists_min (fun a : {a // P a} => f a.1)
    exact ⟨f m.1, h _ m.2, fun a ha => hm ⟨a, ha⟩⟩
  · exact ⟨1, one_pos, fun a ha => (he ⟨⟨a, ha⟩⟩).elim⟩

lemma exists_slack [Finite J] {Λ : J → Fin n → ℤ} {R : J → Fin n → ℚ} (hR : Good Λ R) :
    ∃ η : ℚ, 0 < η ∧ ∀ ψ I, ¬ TgtAt Λ R ψ I → (gSum (Λ ψ) I.card : ℚ) + η ≤ ∑ l ∈ I, R ψ l := by
  obtain ⟨η, h0, h⟩ := exists_eta (α := J × Finset (Fin n)) (fun a => ¬ TgtAt Λ R a.1 a.2)
    (fun a => ∑ l ∈ a.2, R a.1 l - (gSum (Λ a.1) a.2.card : ℚ)) (fun a ha => by
      have h1 := (hR a.1).2 a.2
      have h2 : (gSum (Λ a.1) a.2.card : ℚ) ≠ ∑ l ∈ a.2, R a.1 l := fun e => ha e.symm
      have := lt_of_le_of_ne h1 h2
      linarith)
  exact ⟨η, h0, fun ψ I hI => by have := h (ψ, I) hI; simp only at this; linarith⟩

lemma sum_move (p : ℕ) (prev : J → J) (R : J → Fin n → ℚ) (ψ' ψ : J) (x y : Fin n) (t : ℚ)
    (I : Finset (Fin n)) :
    ∑ l ∈ I, (R + RationalColumnMove p prev ψ' (t • rationalRoot x y)) ψ l = ∑ l ∈ I, R ψ l +
      ((if ψ = prev ψ' then t * (ratIndicator I x - ratIndicator I y) else 0) -
        (if ψ = ψ' then (p : ℚ) * (t * (ratIndicator I x - ratIndicator I y)) else 0)) := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_Ev, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, sum_ind_root]

lemma ratIndicator_sub_trichotomy (S : Finset (Fin n)) (x y : Fin n) :
    (x ∈ S ∧ y ∉ S ∧ ratIndicator S x - ratIndicator S y = 1) ∨ (x ∉ S ∧ y ∈ S ∧ ratIndicator S x - ratIndicator S y = -1) ∨
      ((x ∈ S ↔ y ∈ S) ∧ ratIndicator S x - ratIndicator S y = 0) := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [ratIndicator, hx, hy]

lemma stepMove [Finite J] {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {R : J → Fin n → ℚ} (hp : 2 ≤ p)
    (ψ' : J) (hne : prev ψ' ≠ ψ') {x y : Fin n} (hxy : x ≠ y) (hR : Good Λ R)
    (h1 : ∀ S, TgtAt Λ R (prev ψ') S → y ∈ S → x ∈ S) (h2 : ∀ S, TgtAt Λ R ψ' S → x ∈ S → y ∈ S) :
    ∃ R', IsRationalSegment p prev Λ R R' ∧ (∀ ψ S, TgtAt Λ R' ψ S → TgtAt Λ R ψ S) ∧
      (∀ ψ S, TgtAt Λ R ψ S → (ψ = prev ψ' → ¬ (x ∈ S ∧ y ∉ S)) → (ψ = ψ' → ¬ (y ∈ S ∧ x ∉ S)) → TgtAt Λ R' ψ S) ∧
      (∀ S, x ∈ S → y ∉ S → ¬ TgtAt Λ R' (prev ψ') S) ∧ (∀ S, y ∈ S → x ∉ S → ¬ TgtAt Λ R' ψ' S) := by
  obtain ⟨η, hη, hsl⟩ := exists_slack hR
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  set t : ℚ := η / (p + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t * (p + 1) = η := by rw [ht]; field_simp
  have hpt : 0 < (p : ℚ) * t := by positivity
  have hη2 : η = p * t + t := by rw [← ht1]; ring
  set R' := R + RationalColumnMove p prev ψ' (t • rationalRoot x y) with hR'
  have main : ∀ ψ S, ∃ c : ℚ, ∑ l ∈ S, R' ψ l = ∑ l ∈ S, R ψ l + c ∧ -η < c ∧
      (TgtAt Λ R ψ S → 0 ≤ c) ∧
      (TgtAt Λ R ψ S → (ψ = prev ψ' → ¬ (x ∈ S ∧ y ∉ S)) → (ψ = ψ' → ¬ (y ∈ S ∧ x ∉ S)) → c = 0) ∧
      (ψ = prev ψ' → x ∈ S → y ∉ S → 0 < c) ∧ (ψ = ψ' → y ∈ S → x ∉ S → 0 < c) := by
    intro ψ S
    refine ⟨_, sum_move p prev R ψ' ψ x y t S, ?_⟩
    by_cases e1 : ψ = prev ψ'
    · have e2 : ψ ≠ ψ' := fun e => hne (e1.symm.trans e)
      subst e1
      simp only [if_true, if_neg e2, sub_zero]
      rcases ratIndicator_sub_trichotomy S x y with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, e⟩ <;> rw [e]
      · exact ⟨by linarith, fun _ => by linarith, fun _ h _ => (h trivial ⟨a, b⟩).elim,
          fun _ _ _ => by linarith, fun e => (e2 e).elim⟩
      · exact ⟨by linarith, fun h => (a (h1 S h b)).elim, fun h => (a (h1 S h b)).elim,
          fun _ h => (a h).elim, fun e => (e2 e).elim⟩
      · refine ⟨by simpa using hη, by simp, by simp, fun _ h h' => (h' (a.1 h)).elim, fun e => (e2 e).elim⟩
    · by_cases e2 : ψ = ψ'
      · subst e2
        simp only [if_true, if_neg e1, zero_sub]
        rcases ratIndicator_sub_trichotomy S x y with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, e⟩ <;> rw [e]
        · exact ⟨by linarith, fun h => (b (h2 S h a)).elim, fun h => (b (h2 S h a)).elim,
            fun e => (e1 e).elim, fun _ h => (b h).elim⟩
        · refine ⟨by linarith, fun _ => by linarith, fun _ _ h => (h trivial ⟨b, a⟩).elim,
            fun e => (e1 e).elim, fun _ _ _ => by linarith⟩
        · refine ⟨by simpa using hη, by simp, by simp, fun e => (e1 e).elim, fun _ h h' => (h' (a.2 ?_)).elim⟩
          exact h
      · simp only [if_neg e1, if_neg e2, sub_zero]
        exact ⟨by linarith, by simp, by simp, by simp [e1], by simp [e2]⟩
  have good' : Good Λ R' := by
    intro ψ
    refine ⟨?_, fun S => ?_⟩
    · rw [hR', sum_move, (hR ψ).1]
      simp [ratIndicator]
    · obtain ⟨c, e, hc, hc0, -, -, -⟩ := main ψ S
      rw [e]
      by_cases hT : TgtAt Λ R ψ S
      · have := hc0 hT
        have := (hR ψ).2 S
        linarith
      · have := hsl ψ S hT
        linarith
  refine ⟨R', ⟨hR, good', ψ', x, y, t, hxy, ht0.le, rfl⟩, fun ψ S hT => ?_, fun ψ S hT c1 c2 => ?_,
    fun S hx hy hT => ?_, fun S hy hx hT => ?_⟩
  · by_contra hn
    obtain ⟨c, e, hc, -⟩ := main ψ S
    have := hsl ψ S hn
    have h3 : ∑ l ∈ S, R' ψ l = (gSum (Λ ψ) S.card : ℚ) := hT
    linarith
  · obtain ⟨c, e, -, -, hc, -⟩ := main ψ S
    have h3 : ∑ l ∈ S, R' ψ l = ∑ l ∈ S, R ψ l := by rw [e, hc hT c1 c2, add_zero]
    show ∑ l ∈ S, R' ψ l = _
    rw [h3]
    exact hT
  · obtain ⟨c, e, -, -, -, hc, -⟩ := main (prev ψ') S
    have h3 := hc rfl hx hy
    have h4 := (hR (prev ψ')).2 S
    have h5 : ∑ l ∈ S, R' (prev ψ') l = (gSum (Λ (prev ψ')) S.card : ℚ) := hT
    linarith
  · obtain ⟨c, e, -, -, -, -, hc⟩ := main ψ' S
    have h3 := hc rfl hy hx
    have h4 := (hR ψ').2 S
    have h5 : ∑ l ∈ S, R' ψ' l = (gSum (Λ ψ') S.card : ℚ) := hT
    linarith

lemma sep_mem (F : Finset (Fin n) → Prop) (h0 : F ∅) (h1 : F Finset.univ)
    (hu : ∀ A B, F A → F B → F (A ∪ B)) (hi : ∀ A B, F A → F B → F (A ∩ B)) (I : Finset (Fin n))
    (hs : ∀ b ∈ I, ∀ a, a ∉ I → ∃ S, F S ∧ b ∈ S ∧ a ∉ S) : F I := by
  have h : ∀ b a, ∃ S, F S ∧ (b ∈ I → a ∉ I → b ∈ S ∧ a ∉ S) := by
    intro b a
    by_cases hb : b ∈ I
    · by_cases ha : a ∈ I
      · exact ⟨_, h1, fun _ h => (h ha).elim⟩
      · obtain ⟨S, hS, h2, h3⟩ := hs b hb a ha
        exact ⟨S, hS, fun _ _ => ⟨h2, h3⟩⟩
    · exact ⟨_, h1, fun h => (hb h).elim⟩
  choose S hF hS using h
  have e : I = I.sup fun b => (Iᶜ).inf (S b) := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_inf, Finset.mem_compl]
    constructor
    · intro hx
      exact ⟨x, hx, fun a ha => (hS x a hx ha).1⟩
    · rintro ⟨b, hb, h⟩
      by_contra hx
      exact (hS b x hb hx).2 (h x hx)
  rw [e]
  apply Finset.sup_induction h0 (fun A hA B hB => hu A B hA hB)
  intro b _
  apply Finset.inf_induction h1 (fun A hA B hB => hi A B hA hB)
  intro a _
  exact hF b a

lemma sep_exists {Λ : Fin n → ℤ} {r : Fin n → ℚ} (hΛ : StrictAnti Λ) (hr : InRationalPolytope Λ r)
    {I : Finset (Fin n)} (hI : ¬ IsRationalTightSet Λ r I) :
    ∃ b ∈ I, ∃ a, a ∉ I ∧ ∀ S, IsRationalTightSet Λ r S → b ∈ S → a ∈ S := by
  by_contra hc
  apply hI
  apply sep_mem (IsRationalTightSet Λ r) (isRationalTightSet_empty _ _) (isRationalTightSet_univ hr)
  · intro A B hA hB
    rcases comparable hΛ hr hA hB with h | h
    · rwa [Finset.union_eq_right.2 h]
    · rwa [Finset.union_eq_left.2 h]
  · intro A B hA hB
    rcases comparable hΛ hr hA hB with h | h
    · rwa [Finset.inter_eq_left.2 h]
    · rwa [Finset.inter_eq_right.2 h]
  · intro b hb a ha
    by_contra h
    exact hc ⟨b, hb, a, ha, fun S hS hbS => by_contra fun haS => h ⟨S, hS, hbS, haS⟩⟩

def tightCount [Fintype J] (Λ : J → Fin n → ℤ) (R : J → Fin n → ℚ) : ℕ :=
  ∑ ψ, (Finset.univ.filter (TgtAt Λ R ψ)).card

lemma decr [Fintype J] {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {R : J → Fin n → ℚ} (hp : 2 ≤ p)
    (ψ' : J) (hne : prev ψ' ≠ ψ') {x y : Fin n} (hxy : x ≠ y) (hR : Good Λ R)
    (h1 : ∀ S, TgtAt Λ R (prev ψ') S → y ∈ S → x ∈ S) (h2 : ∀ S, TgtAt Λ R ψ' S → x ∈ S → y ∈ S)
    (hrem : (∃ S, TgtAt Λ R (prev ψ') S ∧ x ∈ S ∧ y ∉ S) ∨ (∃ S, TgtAt Λ R ψ' S ∧ y ∈ S ∧ x ∉ S)) :
    ∃ R', IsRationalSegment p prev Λ R R' ∧ tightCount Λ R' < tightCount Λ R ∧ ∀ I, (∀ ψ, TgtAt Λ R ψ I) ↔ ∀ ψ, TgtAt Λ R' ψ I := by
  obtain ⟨R', hs, hb, hc, hd1, hd2⟩ := stepMove hp ψ' hne hxy hR h1 h2
  have hlt : ∃ ψ0 S, TgtAt Λ R ψ0 S ∧ ¬ TgtAt Λ R' ψ0 S := by
    rcases hrem with ⟨S, hS, a, b⟩ | ⟨S, hS, a, b⟩
    · exact ⟨_, S, hS, hd1 S a b⟩
    · exact ⟨_, S, hS, hd2 S a b⟩
  obtain ⟨ψ0, S, hS, hS'⟩ := hlt
  refine ⟨R', hs, ?_, fun I => ⟨fun h ψ => hc ψ I (h ψ) ?_ ?_, fun h ψ => hb ψ I (h ψ)⟩⟩
  · apply Finset.sum_lt_sum
    · intro ψ _
      apply Finset.card_le_card
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
      exact hb ψ I hI
    · refine ⟨ψ0, Finset.mem_univ _, Finset.card_lt_card ⟨?_, fun hh => ?_⟩⟩
      · intro I hI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
        exact hb ψ0 I hI
      · have := hh (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
        exact hS' (Finset.mem_filter.1 this).2
  · rintro - ⟨a, b⟩
    exact b (h2 I (h ψ') a)
  · rintro - ⟨a, b⟩
    exact b (h1 I (h _) a)

theorem leave [Finite J] {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} (hp : 2 ≤ p)
    (hcyc : ∀ ψ ψ', ∃ k, prev^[k] ψ = ψ') (hne : ∀ ψ, prev ψ ≠ ψ) (hΛ : ∀ ψ, StrictAnti (Λ ψ))
    (R : J → Fin n → ℚ) (hR : Good Λ R) :
    ∃ R', Relation.ReflTransGen (IsRationalSegment p prev Λ) R R' ∧ Good Λ R' ∧
      (∀ I, (∀ ψ, TgtAt Λ R ψ I) ↔ ∀ ψ, TgtAt Λ R' ψ I) ∧ ∀ ψ ψ2 I, TgtAt Λ R' ψ I → TgtAt Λ R' ψ2 I := by
  cases nonempty_fintype J
  induction' h : tightCount Λ R using Nat.strong_induction_on with N ih generalizing R
  by_cases hall : ∀ ψ' I, TgtAt Λ R (prev ψ') I ↔ TgtAt Λ R ψ' I
  · refine ⟨R, .refl, hR, fun _ => Iff.rfl, ?_⟩
    intro ψ ψ2 I hI
    obtain ⟨k, rfl⟩ := hcyc ψ ψ2
    induction k with
    | zero => simpa using hI
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact (hall _ I).2 ihk
  · simp only [not_forall] at hall
    obtain ⟨ψ', I, hI⟩ := hall
    have hb : (TgtAt Λ R (prev ψ') I ∧ ¬ TgtAt Λ R ψ' I) ∨ (TgtAt Λ R ψ' I ∧ ¬ TgtAt Λ R (prev ψ') I) := by tauto
    have key : ∃ R', IsRationalSegment p prev Λ R R' ∧ tightCount Λ R' < tightCount Λ R ∧
        ∀ I, (∀ ψ, TgtAt Λ R ψ I) ↔ ∀ ψ, TgtAt Λ R' ψ I := by
      rcases hb with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · obtain ⟨b, hb, a, ha, hs⟩ := sep_exists (hΛ _) (hR _) hB
        refine decr hp ψ' (hne ψ') (x := b) (y := a) (fun e => ha (e ▸ hb)) hR ?_ hs
          (Or.inl ⟨I, hA, hb, ha⟩)
        intro S hS haS
        rcases comparable (hΛ _) (hR _) hS hA with h | h
        · exact (ha (h haS)).elim
        · exact h hb
      · obtain ⟨b, hb, a, ha, hs⟩ := sep_exists (hΛ _) (hR _) hB
        refine decr hp ψ' (hne ψ') (x := a) (y := b) (fun e => ha (e ▸ hb)) hR hs ?_
          (Or.inr ⟨I, hA, hb, ha⟩)
        intro S hS haS
        rcases comparable (hΛ _) (hR _) hS hA with h | h
        · exact (ha (h haS)).elim
        · exact h hb
    obtain ⟨R1, hs, hlt, hiff⟩ := key
    obtain ⟨R2, h2, hg, hi2, ha2⟩ := ih (tightCount Λ R1) (by omega) R1 hs.2.1 rfl
    exact ⟨R2, .head hs h2, hg, fun I => (hiff I).trans (hi2 I), ha2⟩

end
end PhiModuleTheory.P.TightSetDecrease
end
section

open scoped Classical

namespace PhiModuleTheory.P.SlackRootDecomposition
open PhiModuleTheory.P.RationalPolytopeTightness PhiModuleTheory.P.TightSetDecrease
noncomputable section
variable {n : ℕ} {J : Type}

def InSameBlock (T : Finset (Fin n) → Prop) (x y : Fin n) : Prop := ∀ I, T I → (x ∈ I ↔ y ∈ I)

def HasRationalSlack (Λ : J → Fin n → ℤ) (T : Finset (Fin n) → Prop) (Q : J → Fin n → ℚ) (η : ℚ) : Prop :=
  (∀ ψ, ∑ l, Q ψ l = (gSum (Λ ψ) n : ℚ)) ∧ (∀ ψ I, T I → TgtAt Λ Q ψ I) ∧
    ∀ ψ I, ¬ T I → (gSum (Λ ψ) I.card : ℚ) + η ≤ ∑ l ∈ I, Q ψ l

lemma sl_good {Λ : J → Fin n → ℤ} {T : Finset (Fin n) → Prop} {Q : J → Fin n → ℚ} {η : ℚ}
    (h : HasRationalSlack Λ T Q η) (hη : 0 ≤ η) : Good Λ Q := by
  intro ψ
  refine ⟨h.1 ψ, fun I => ?_⟩
  by_cases hI : T I
  · exact (h.2.1 ψ I hI).ge
  · have := h.2.2 ψ I hI
    linarith

lemma sl_conv {Λ : J → Fin n → ℤ} {T : Finset (Fin n) → Prop} {A B : J → Fin n → ℚ} {η u : ℚ}
    (hA : HasRationalSlack Λ T A η) (hB : HasRationalSlack Λ T B η) (hu : 0 ≤ u) (hv : 0 ≤ 1 - u) :
    HasRationalSlack Λ T (u • A + (1 - u) • B) η := by
  have e : ∀ ψ (I : Finset (Fin n)), ∑ l ∈ I, (u • A + (1 - u) • B) ψ l =
      u * ∑ l ∈ I, A ψ l + (1 - u) * ∑ l ∈ I, B ψ l := by
    intro ψ I
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine ⟨fun ψ => ?_, fun ψ I hI => ?_, fun ψ I hI => ?_⟩
  · rw [e, hA.1, hB.1]
    ring
  · show ∑ l ∈ I, (u • A + (1 - u) • B) ψ l = _
    rw [e, hA.2.1 ψ I hI, hB.2.1 ψ I hI]
    ring
  · rw [e]
    have h1 := mul_le_mul_of_nonneg_left (hA.2.2 ψ I hI) hu
    have h2 := mul_le_mul_of_nonneg_left (hB.2.2 ψ I hI) hv
    linarith

lemma sl_move {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {T : Finset (Fin n) → Prop}
    {Q : J → Fin n → ℚ} {η t : ℚ} (hp : 2 ≤ p) (ψ' : J) (hne : prev ψ' ≠ ψ') {x y : Fin n}
    (hs : InSameBlock T x y) (ht : 0 ≤ t) (h : HasRationalSlack Λ T Q η) :
    HasRationalSlack Λ T (Q + RationalColumnMove p prev ψ' (t • rationalRoot x y)) (η - p * t) := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  refine ⟨fun ψ => ?_, fun ψ I hI => ?_, fun ψ I hI => ?_⟩
  · rw [sum_move, h.1]
    simp [ratIndicator]
  · have e : ratIndicator I x - ratIndicator I y = 0 := by
      unfold ratIndicator
      simp [hs I hI]
    show ∑ l ∈ I, (Q + RationalColumnMove p prev ψ' (t • rationalRoot x y)) ψ l = _
    rw [sum_move, e]
    have h2 : ∑ l ∈ I, Q ψ l = _ := h.2.1 ψ I hI
    simpa using h2
  · rw [sum_move]
    have h1 := h.2.2 ψ I hI
    have hpt : t ≤ p * t := by nlinarith
    have hc : -((p : ℚ) * t) ≤ (if ψ = prev ψ' then t * (ratIndicator I x - ratIndicator I y) else 0) -
        (if ψ = ψ' then (p : ℚ) * (t * (ratIndicator I x - ratIndicator I y)) else 0) := by
      by_cases e1 : ψ = prev ψ'
      · have e2 : ψ ≠ ψ' := fun e => hne (e1.symm.trans e)
        rw [if_pos e1, if_neg e2]
        rcases ratIndicator_sub_trichotomy I x y with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> linarith
      · by_cases e2 : ψ = ψ'
        · rw [if_neg e1, if_pos e2]
          rcases ratIndicator_sub_trichotomy I x y with ⟨-, -, e⟩ | ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e] <;> linarith
        · rw [if_neg e1, if_neg e2]
          linarith
    linarith

def IsSumOfBlockMoves (p : ℕ) (prev : J → J) (Λ : J → Fin n → ℤ) (T : Finset (Fin n) → Prop)
    (d : J → Fin n → ℚ) (w : ℚ) : Prop :=
  0 ≤ w ∧ ∀ s : ℚ, 0 ≤ s → ∀ (Q : J → Fin n → ℚ) (η : ℚ), HasRationalSlack Λ T Q η → (p : ℚ) * (s * w) ≤ η →
    Relation.ReflTransGen (IsRationalSegment p prev Λ) Q (Q + s • d) ∧ HasRationalSlack Λ T (Q + s • d) (η - p * (s * w))

lemma isSumOfBlockMoves_zero (p : ℕ) (prev : J → J) (Λ : J → Fin n → ℤ) (T : Finset (Fin n) → Prop) :
    IsSumOfBlockMoves p prev Λ T 0 0 := by
  refine ⟨le_rfl, fun s _ Q η h _ => ?_⟩
  simpa using And.intro (Relation.ReflTransGen.refl (r := IsRationalSegment p prev Λ) (a := Q)) h

lemma isSumOfBlockMoves_add {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {T : Finset (Fin n) → Prop}
    {d d' : J → Fin n → ℚ} {w w' : ℚ} (h : IsSumOfBlockMoves p prev Λ T d w) (h' : IsSumOfBlockMoves p prev Λ T d' w') :
    IsSumOfBlockMoves p prev Λ T (d + d') (w + w') := by
  refine ⟨add_nonneg h.1 h'.1, fun s hs Q η hq hle => ?_⟩
  have hn : 0 ≤ (p : ℚ) * (s * w') := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs h'.1)
  have e0 : (p : ℚ) * (s * (w + w')) = p * (s * w) + p * (s * w') := by ring
  obtain ⟨a1, a2⟩ := h.2 s hs Q η hq (by linarith)
  obtain ⟨b1, b2⟩ := h'.2 s hs _ _ a2 (by linarith)
  have e1 : Q + s • (d + d') = Q + s • d + s • d' := by rw [smul_add, add_assoc]
  have e2 : η - p * (s * (w + w')) = η - p * (s * w) - p * (s * w') := by rw [e0]; ring
  rw [e1, e2]
  exact ⟨a1.trans b1, b2⟩

lemma isSumOfBlockMoves_rationalRoot {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {T : Finset (Fin n) → Prop} {t : ℚ}
    (hp : 2 ≤ p) (ψ' : J) (hne : prev ψ' ≠ ψ') {x y : Fin n} (hxy : x ≠ y) (hs : InSameBlock T x y)
    (ht : 0 ≤ t) : IsSumOfBlockMoves p prev Λ T (RationalColumnMove p prev ψ' (t • rationalRoot x y)) t := by
  refine ⟨ht, fun s h0 Q η hq hle => ?_⟩
  have e : s • RationalColumnMove p prev ψ' (t • rationalRoot x y) = RationalColumnMove p prev ψ' ((s * t) • rationalRoot x y) := by
    rw [← rationalColumnMove_smul, smul_smul]
  rw [e]
  have hst : 0 ≤ s * t := mul_nonneg h0 ht
  have h2 := sl_move (t := s * t) hp ψ' hne hs hst hq
  have hn : 0 ≤ (p : ℚ) * (s * t) := mul_nonneg (Nat.cast_nonneg _) hst
  refine ⟨.single ⟨sl_good hq (by linarith), sl_good h2 (by linarith), ψ', x, y, s * t, hxy, hst, rfl⟩, h2⟩

lemma exists_pair {T : Finset (Fin n) → Prop} (h1 : T Finset.univ) (h0 : T ∅)
    (hc : ∀ A B, T A → T B → A ⊆ B ∨ B ⊆ A) {v : Fin n → ℚ} (hv : ∀ I, T I → ∑ l ∈ I, v l = 0)
    (hne : v ≠ 0) : ∃ a b, 0 < v a ∧ v b < 0 ∧ InSameBlock T a b := by
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)), v i ≠ 0 := by
    by_contra hh
    apply hne
    funext i
    by_contra h2
    exact hh ⟨i, Finset.mem_univ i, h2⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero v (hv _ h1) hex
  have hu : ∀ A B, T A → T B → T (A ∪ B) := fun A B hA hB => by
    rcases hc A B hA hB with h | h
    · rwa [Finset.union_eq_right.2 h]
    · rwa [Finset.union_eq_left.2 h]
  have hi : ∀ A B, T A → T B → T (A ∩ B) := fun A B hA hB => by
    rcases hc A B hA hB with h | h
    · rwa [Finset.inter_eq_left.2 h]
    · rwa [Finset.inter_eq_right.2 h]
  set U : Finset (Fin n) := (Finset.univ.filter fun I => T I ∧ a ∈ I).inf id with hU
  set W : Finset (Fin n) := (Finset.univ.filter fun I => T I ∧ a ∉ I).sup id with hW
  have tU : T U := Finset.inf_induction h1 (fun A hA B hB => hi A B hA hB)
    (fun b hb => (Finset.mem_filter.1 hb).2.1)
  have tW : T W := Finset.sup_induction h0 (fun A hA B hB => hu A B hA hB)
    (fun b hb => (Finset.mem_filter.1 hb).2.1)
  have aU : a ∈ U := by
    simp only [hU, Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and, id]
    exact fun I hI => hI.2
  have aW : a ∉ W := by
    simp only [hW, Finset.mem_sup, Finset.mem_filter, Finset.mem_univ, true_and, id, not_exists]
    exact fun I hI => hI.1.2 hI.2
  have hWU : W ⊆ U := by
    rcases hc W U tW tU with h | h
    · exact h
    · exact (aW (h aU)).elim
  have hsum : ∑ l ∈ U \ W, v l = 0 := by
    have := Finset.sum_sdiff (f := v) hWU
    rw [hv U tU, hv W tW] at this
    linarith
  have haB : a ∈ U \ W := Finset.mem_sdiff.2 ⟨aU, aW⟩
  have hb : ∃ b ∈ U \ W, v b < 0 := by
    by_contra hh
    have hnn : ∀ b ∈ U \ W, 0 ≤ v b := fun b hb => by
      by_contra h2
      exact hh ⟨b, hb, not_le.1 h2⟩
    have := Finset.single_le_sum hnn haB
    linarith
  obtain ⟨b, hbB, hb⟩ := hb
  refine ⟨a, b, ha, hb, fun I hI => ?_⟩
  obtain ⟨bU, bW⟩ := Finset.mem_sdiff.1 hbB
  constructor
  · intro haI
    have : U ⊆ I := by
      intro z hz
      simp only [hU, Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and, id] at hz
      exact hz I ⟨hI, haI⟩
    exact this bU
  · intro hbI
    by_contra haI
    apply bW
    simp only [hW, Finset.mem_sup, Finset.mem_filter, Finset.mem_univ, true_and, id]
    exact ⟨I, ⟨hI, haI⟩, hbI⟩

lemma root_apply (a b x : Fin n) : rationalRoot a b x = (if x = a then 1 else 0) - (if x = b then 1 else 0) := by
  simp [rationalRoot, Pi.single_apply]

lemma dec_vec {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} {T : Finset (Fin n) → Prop} (hp : 2 ≤ p)
    (h1 : T Finset.univ) (h0 : T ∅) (hc : ∀ A B, T A → T B → A ⊆ B ∨ B ⊆ A)
    (ψ' : J) (hne : prev ψ' ≠ ψ') (v : Fin n → ℚ) (hv : ∀ I, T I → ∑ l ∈ I, v l = 0) :
    ∃ w, IsSumOfBlockMoves p prev Λ T (RationalColumnMove p prev ψ' v) w := by
  induction' h : (Finset.univ.filter fun l => v l ≠ 0).card using Nat.strong_induction_on with N ih generalizing v
  by_cases hz : v = 0
  · refine ⟨0, ?_⟩
    have : RationalColumnMove p prev ψ' v = 0 := by
      have := rationalColumnMove_smul p prev ψ' 0 v
      rw [zero_smul, zero_smul] at this
      rw [hz]
      exact this
    rw [this]
    exact isSumOfBlockMoves_zero _ _ _ _
  obtain ⟨a, b, ha, hb, hs⟩ := exists_pair h1 h0 hc hv hz
  have hab : a ≠ b := fun e => by rw [e] at ha; linarith
  set t : ℚ := min (v a) (-v b) with ht
  have ht0 : 0 < t := lt_min ha (by linarith)
  set v' : Fin n → ℚ := v - t • rationalRoot a b with hv'
  have e : v = v' + t • rationalRoot a b := by rw [hv']; abel
  have hsum : ∀ I, T I → ∑ l ∈ I, v' l = 0 := by
    intro I hI
    have e1 : ratIndicator I a - ratIndicator I b = 0 := by
      unfold ratIndicator
      simp [hs I hI]
    simp only [hv', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_ind_root, e1, hv I hI]
    simp
  have va : v' a = v a - t := by simp [hv', root_apply, hab]
  have vb : v' b = v b + t := by simp [hv', root_apply, hab.symm]
  have vo : ∀ x, x ≠ a → x ≠ b → v' x = v x := fun x h1 h2 => by simp [hv', root_apply, h1, h2]
  have hlt : (Finset.univ.filter fun l => v' l ≠ 0).card < N := by
    rw [← h]
    apply Finset.card_lt_card
    have hsub : (Finset.univ.filter fun l => v' l ≠ 0) ⊆ Finset.univ.filter fun l => v l ≠ 0 := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_cases xa : x = a
      · rw [xa]; exact ha.ne'
      · by_cases xb : x = b
        · rw [xb]; exact hb.ne
        · rwa [vo x xa xb] at hx
    refine ⟨hsub, fun hh => ?_⟩
    rcases min_choice (v a) (-v b) with hm | hm
    · have : a ∈ Finset.univ.filter fun l => v' l ≠ 0 := hh (by simp [ha.ne'])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      apply this
      rw [va, ht, hm]
      ring
    · have : b ∈ Finset.univ.filter fun l => v' l ≠ 0 := hh (by simp [hb.ne])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      apply this
      rw [vb, ht, hm]
      ring
  obtain ⟨w, hw⟩ := ih _ hlt v' hsum rfl
  refine ⟨w + t, ?_⟩
  rw [e, rationalColumnMove_add]
  exact isSumOfBlockMoves_add hw (isSumOfBlockMoves_rationalRoot hp ψ' hne hab hs ht0.le)

end
end PhiModuleTheory.P.SlackRootDecomposition
end
section

open scoped Classical

namespace PhiModuleTheory.P.PolytopeFaceColumns
open PhiModuleTheory.P.RationalPolytopeTightness PhiModuleTheory.P.TightSetDecrease PhiModuleTheory.P.SlackRootDecomposition
noncomputable section
variable {n : ℕ} {J : Type}

lemma scal [Finite J] {p : ℕ} {prev : J → J} (hp : 2 ≤ p) (hs : Function.Surjective prev)
    (σ : J → ℚ) (h : ∀ ψ, σ ψ = p * σ (prev ψ)) : σ = 0 := by
  funext ψ
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have : Nonempty J := ⟨ψ⟩
  obtain ⟨m, hm⟩ := Finite.exists_max (fun a => |σ a|)
  obtain ⟨m', rfl⟩ := hs m
  have h1 : |σ m'| = p * |σ (prev m')| := by
    rw [h m', abs_mul, Nat.abs_cast]
  have h2 := hm m'
  have h3 : |σ (prev m')| = 0 := by
    have := abs_nonneg (σ (prev m'))
    nlinarith
  have h4 := hm ψ
  rw [h3] at h4
  exact abs_nonpos_iff.1 h4

def ColumnSumLinearMap (p : ℕ) (e : J ≃ J) : (J → Fin n → ℚ) →ₗ[ℚ] (J → Fin n → ℚ) where
  toFun v := fun ψ => v (e.symm ψ) - (p : ℚ) • v ψ
  map_add' v w := by
    funext ψ
    simp only [Pi.add_apply, smul_add]
    abel
  map_smul' s v := by
    funext ψ
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sub, smul_comm s]

lemma columnSumLinearMap_apply_equiv (p : ℕ) (e : J ≃ J) (v : J → Fin n → ℚ) (ψ : J) :
    ColumnSumLinearMap p e v (e ψ) = v ψ - (p : ℚ) • v (e ψ) := by
  simp [ColumnSumLinearMap]

lemma sum_rationalColumnMove [Fintype J] (p : ℕ) (e : J ≃ J) (v : J → Fin n → ℚ) :
    ∑ ψ', RationalColumnMove p e ψ' (v ψ') = ColumnSumLinearMap p e v := by
  funext ψ
  rw [Finset.sum_apply]
  simp only [rationalColumnMove_apply, Finset.sum_sub_distrib]
  have h1 : ∑ ψ', (if ψ = e ψ' then v ψ' else 0) = v (e.symm ψ) := by
    rw [Finset.sum_eq_single (e.symm ψ)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (by rw [h]; simp)
    · simp
  rw [h1]
  simp [ColumnSumLinearMap]

lemma columnSumLinearMap_injective [Finite J] {p : ℕ} (hp : 2 ≤ p) (e : J ≃ J) :
    Function.Injective (ColumnSumLinearMap (n := n) p e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext ψ a
  have := scal hp e.surjective (fun ψ => v ψ a) (fun ψ => by
    have h := congrFun (congrFun hv (e ψ)) a
    rw [columnSumLinearMap_apply_equiv] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    linarith)
  exact congrFun this ψ

theorem inFace [Finite J] {p : ℕ} {prev : J → J} {Λ : J → Fin n → ℤ} (hp : 2 ≤ p)
    (hb : Function.Bijective prev) (hne : ∀ ψ, prev ψ ≠ ψ)
    {T : Finset (Fin n) → Prop} (h1 : T Finset.univ) (h0 : T ∅)
    (hc : ∀ A B, T A → T B → A ⊆ B ∨ B ⊆ A) {R R' : J → Fin n → ℚ}
    (hR : Good Λ R) (hR' : Good Λ R') (hT : ∀ ψ I, TgtAt Λ R ψ I ↔ T I) (hT' : ∀ ψ I, TgtAt Λ R' ψ I ↔ T I) :
    Relation.ReflTransGen (IsRationalSegment p prev Λ) R R' := by
  cases nonempty_fintype J
  obtain ⟨η1, p1, s1⟩ := exists_slack hR
  obtain ⟨η2, p2, s2⟩ := exists_slack hR'
  set η := min η1 η2 with hη
  have hη0 : 0 < η := lt_min p1 p2
  have slA : HasRationalSlack Λ T R η := ⟨fun ψ => (hR ψ).1, fun ψ I hI => (hT ψ I).2 hI, fun ψ I hI => by
    have := s1 ψ I (fun h => hI ((hT ψ I).1 h))
    have := min_le_left η1 η2
    linarith⟩
  have slB : HasRationalSlack Λ T R' η := ⟨fun ψ => (hR' ψ).1, fun ψ I hI => (hT' ψ I).2 hI, fun ψ I hI => by
    have := s2 ψ I (fun h => hI ((hT' ψ I).1 h))
    have := min_le_right η1 η2
    linarith⟩
  set e : J ≃ J := Equiv.ofBijective prev hb with he
  have hep : ∀ ψ, e ψ = prev ψ := fun _ => rfl
  obtain ⟨v, hv⟩ := ((LinearMap.injective_iff_surjective (f := ColumnSumLinearMap (n := n) p e)).1 (columnSumLinearMap_injective hp e)) (R' - R)
  have hblock : ∀ I, T I → ∀ ψ, ∑ l ∈ I, v ψ l = 0 := by
    intro I hI ψ
    have := scal hp hb.surjective (fun ψ => ∑ l ∈ I, v ψ l) (fun ψ => by
      have h := congrFun (columnSumLinearMap_apply_equiv p e v ψ) 
      rw [hv] at h
      have h2 : ∑ l ∈ I, (R' - R) (e ψ) l = 0 := by
        have a1 : ∑ l ∈ I, R (e ψ) l = _ := (hT _ I).2 hI
        have a2 : ∑ l ∈ I, R' (e ψ) l = _ := (hT' _ I).2 hI
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, a1, a2, sub_self]
      rw [Finset.sum_congr rfl (fun l _ => h l)] at h2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
      rw [← hep]
      linarith)
    exact congrFun this ψ
  have hsum : ∀ S : Finset J, ∃ w, IsSumOfBlockMoves p prev Λ T (∑ ψ' ∈ S, RationalColumnMove p prev ψ' (v ψ')) w := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simpa using isSumOfBlockMoves_zero p prev Λ T⟩
    | insert a S ha ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨w', hw'⟩ := dec_vec (Λ := Λ) hp h1 h0 hc a (hne a) (v a) (fun I hI => hblock I hI a)
      rw [Finset.sum_insert ha]
      exact ⟨_, isSumOfBlockMoves_add hw' hw⟩
  obtain ⟨w, hw⟩ := hsum Finset.univ
  have hd : ∑ ψ', RationalColumnMove p prev ψ' (v ψ') = R' - R := by
    rw [← hv, ← sum_rationalColumnMove]
    rfl
  rw [hd] at hw
  obtain ⟨M, hM⟩ := exists_nat_gt ((p : ℚ) * w / η)
  have hM0 : (0 : ℚ) < (M : ℚ) + 1 := by positivity
  have hM1 : (p : ℚ) * (1 / ((M : ℚ) + 1) * w) ≤ η := by
    rw [div_lt_iff₀ hη0] at hM
    have hpw : (p : ℚ) * w ≤ ((M : ℚ) + 1) * η := by nlinarith
    have : (p : ℚ) * (1 / ((M : ℚ) + 1) * w) = (p * w) / ((M : ℚ) + 1) := by
      field_simp
    rw [this, div_le_iff₀ hM0]
    linarith
  have round : ∀ i : ℕ, i ≤ M + 1 →
      Relation.ReflTransGen (IsRationalSegment p prev Λ) R (R + ((i : ℚ) / ((M : ℚ) + 1)) • (R' - R)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using Relation.ReflTransGen.refl (r := IsRationalSegment p prev Λ) (a := R)
    | succ i ih =>
      intro hi
      have hi' : (i : ℚ) + 1 ≤ (M : ℚ) + 1 := by exact_mod_cast hi
      set u : ℚ := (i : ℚ) / ((M : ℚ) + 1) with hu
      have hu0 : 0 ≤ u := by positivity
      have hu1 : u ≤ 1 := by
        rw [hu, div_le_one hM0]
        linarith
      have hq : HasRationalSlack Λ T ((1 - u) • R + (1 - (1 - u)) • R') η :=
        sl_conv slA slB (by linarith) (by linarith)
      have eQ : (1 - u) • R + (1 - (1 - u)) • R' = R + u • (R' - R) := by
        funext ψ a
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      rw [eQ] at hq
      have hstep := (hw.2 (1 / ((M : ℚ) + 1)) (by positivity) _ _ hq hM1).1
      have eN : R + u • (R' - R) + (1 / ((M : ℚ) + 1)) • (R' - R) =
          R + (((i + 1 : ℕ) : ℚ) / ((M : ℚ) + 1)) • (R' - R) := by
        rw [add_assoc, ← add_smul]
        congr 2
        rw [hu]
        push_cast
        ring
      rw [eN] at hstep
      exact (ih (by omega)).trans hstep
  have hfin := round (M + 1) le_rfl
  have e1 : (((M + 1 : ℕ) : ℚ) / ((M : ℚ) + 1)) = 1 := by
    push_cast
    exact div_self hM0.ne'
  rw [e1, one_smul] at hfin
  simpa using hfin

end
end PhiModuleTheory.P.PolytopeFaceColumns
end
