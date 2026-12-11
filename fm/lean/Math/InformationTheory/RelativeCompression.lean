import Aleph.«0.2.2.0.0.ObserverResolution»
import Aleph.«0.2.4.0.6.Observation»
import Aleph.«1.2.0.0.43.RetentionAndRefusal»

/-! Relative compression on a supplied list of natural numbers. The ledger pins the archived proofs and identifies the maintained signature and decoder owners. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.RelativeCompression

open Reasoning.ObserverResolution (classCount dedupL dedupL_cons memB memB_iff sigEq_iff_sigList sigList)
open OmegaCodexEschaton.Observation

abbrev SigEq := Reasoning.ObserverResolution.SigEq

def Adequate (D : List Nat) (Q : List (Nat → Nat))
    (p : Nat → Nat) : Prop :=
  ∀ x, x ∈ D → ∀ x', x' ∈ D → p x = p x' → SigEq Q x x'

def FiberConstant (D : List Nat) (p q : Nat → Nat) : Prop :=
  ∀ x, x ∈ D → ∀ x', x' ∈ D → p x = p x' → q x = q x'

def FactorsOn (D : List Nat) (p q : Nat → Nat) : Prop :=
  ∃ g : Nat → Nat, ∀ x, x ∈ D → g (p x) = q x

theorem factors_iff_fiberConstant (D : List Nat) (p q : Nat → Nat) :
    FactorsOn D p q ↔ FiberConstant D p q :=
  OmegaCodex.RetentionAndRefusal.oq06_history_report_criterion_fin D p q 0

abbrev pQ := Reasoning.ObserverResolution.pQ

theorem pQ_exact (D : List Nat) (Q : List (Nat → Nat)) :
    ∀ x, x ∈ D → ∀ x', x' ∈ D →
      (pQ D Q x = pQ D Q x' ↔ SigEq Q x x') :=
  Reasoning.ObserverResolution.pQ_exact D Q

theorem pQ_adequate (D : List Nat) (Q : List (Nat → Nat)) :
    Adequate D Q (pQ D Q) :=
  fun x hx x' hx' hp => (pQ_exact D Q x hx x' hx').mp hp

theorem pQ_coarsest (D : List Nat) (Q : List (Nat → Nat))
    (p : Nat → Nat) (hp : Adequate D Q p) :
    FactorsOn D p (pQ D Q) := by
  apply (factors_iff_fiberConstant D p (pQ D Q)).mpr
  intro x hx x' hx' hpx
  exact (pQ_exact D Q x hx x' hx').mpr (hp x hx x' hx' hpx)

theorem sigEq_decompose (q : Nat → Nat) (T : List (Nat → Nat))
    (x x' : Nat) (h : ¬ SigEq (q :: T) x x') :
    q x ≠ q x' ∨ ¬ SigEq T x x' := by
  cases hd : decide (q x = q x') with
  | false => exact Or.inl (of_decide_eq_false hd)
  | true =>
    refine Or.inr (fun ht => h ?_)
    intro q' hq'
    cases hq' with
    | head => exact of_decide_eq_true hd
    | tail _ hm => exact ht q' hm

theorem exists_separator_of_not_sigEq (Q : List (Nat → Nat))
    (x x' : Nat) (h : ¬ SigEq Q x x') :
    ∃ q, q ∈ Q ∧ q x ≠ q x' := by
  induction Q with
  | nil => exact absurd (fun q hq => by cases hq) h
  | cons q T ih =>
    cases sigEq_decompose q T x x' h with
    | inl hq => exact ⟨q, List.mem_cons_self, hq⟩
    | inr ht =>
      obtain ⟨q', hm, hne⟩ := ih ht
      exact ⟨q', List.mem_cons_of_mem _ hm, hne⟩

theorem descent_witness (D : List Nat) (Q : List (Nat → Nat))
    (p : Nat → Nat) (x x' : Nat) (hx : x ∈ D) (hx' : x' ∈ D)
    (hp : p x = p x') (hne : ¬ SigEq Q x x') :
    ∃ q, q ∈ Q ∧ q x ≠ q x' ∧ ¬ FiberConstant D p q := by
  obtain ⟨q, hm, hqne⟩ := exists_separator_of_not_sigEq Q x x' hne
  exact ⟨q, hm, hqne, fun hfc => hqne (hfc x hx x' hx' hp)⟩

theorem enlarge_refines (Q Q' : List (Nat → Nat))
    (hsub : ∀ q, q ∈ Q → q ∈ Q') (x x' : Nat) :
    SigEq Q' x x' → SigEq Q x x' :=
  fun h q hq => h q (hsub q hq)

def SplitsAt (D : List Nat) (Q Q' : List (Nat → Nat))
    (x : Nat) : Prop :=
  ∃ x', x' ∈ D ∧ SigEq Q x x' ∧ ¬ SigEq Q' x x'

theorem absolute_adequacy_iff_injective (D : List Nat)
    (p : Nat → Nat) :
    (∀ Q : List (Nat → Nat), Adequate D Q p) ↔
      (∀ x, x ∈ D → ∀ x', x' ∈ D → p x = p x' → x = x') := by
  constructor
  · intro h x hx x' hx' hp
    have hsig := h [fun z => if z = x then 1 else 0] x hx x' hx' hp
    have h1 : (if x = x then (1 : Nat) else 0) =
        (if x' = x then (1 : Nat) else 0) :=
      hsig (fun z => if z = x then (1 : Nat) else 0)
        List.mem_cons_self
    rw [if_pos rfl] at h1
    cases hd : decide (x' = x) with
    | true => exact (of_decide_eq_true hd).symm
    | false =>
      rw [if_neg (of_decide_eq_false hd)] at h1
      exact absurd h1 (by decide)
  · intro h Q x hx x' hx' hp q _
    rw [h x hx x' hx' hp]

theorem dup_no_refine (Q : List (Nat → Nat)) (x x' : Nat) :
    SigEq (Q ++ Q) x x' ↔ SigEq Q x x' := by
  constructor
  · intro h q hq
    exact h q (List.mem_append.mpr (Or.inl hq))
  · intro h q hq
    cases List.mem_append.mp hq with
    | inl h1 => exact h q h1
    | inr h2 => exact h q h2

theorem postcompose_no_refine (Q : List (Nat → Nat))
    (f : List Nat → Nat) (x x' : Nat) :
    SigEq (Q ++ [fun z => f (sigList Q z)]) x x' ↔
      SigEq Q x x' := by
  constructor
  · intro h q hq
    exact h q (List.mem_append.mpr (Or.inl hq))
  · intro h q hq
    cases List.mem_append.mp hq with
    | inl h1 => exact h q h1
    | inr h2 =>
      cases h2 with
      | head =>
        show f (sigList Q x) = f (sigList Q x')
        rw [(sigEq_iff_sigList Q x x').mp h]
      | tail _ h3 => cases h3

def ind (a : Nat) : Nat → Nat :=
  fun z => if z = a then 1 else 0

theorem refinement_not_unique :
    ∃ (D : List Nat) (Q Q1 Q2 : List (Nat → Nat)) (x : Nat),
      x ∈ D ∧ (∀ q, q ∈ Q → q ∈ Q1) ∧ (∀ q, q ∈ Q → q ∈ Q2) ∧
      SplitsAt D Q Q1 x ∧ SplitsAt D Q Q2 x ∧
      ∃ y, y ∈ D ∧ ∃ y', y' ∈ D ∧
        SigEq Q1 y y' ∧ ¬ SigEq Q2 y y' := by
  refine ⟨[0, 1, 2], [], [ind 0], [ind 1], 0,
    List.mem_cons_self, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; cases hq
  · intro q hq; cases hq
  · refine ⟨1, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
    · intro q hq; cases hq
    · intro hs
      exact absurd (hs (ind 0) List.mem_cons_self) (by decide)
  · refine ⟨1, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
    · intro q hq; cases hq
    · intro hs
      exact absurd (hs (ind 1) List.mem_cons_self) (by decide)
  · refine ⟨1, List.mem_cons_of_mem _ List.mem_cons_self,
      2, List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self), ?_, ?_⟩
    · intro q hq
      cases hq with
      | head => decide
      | tail _ hm => cases hm
    · intro hs
      exact absurd (hs (ind 1) List.mem_cons_self) (by decide)

theorem refinement_tie :
    ∃ (D : List Nat) (Q Q1 Q2 : List (Nat → Nat)) (x : Nat),
      Q1.length = Q2.length ∧ x ∈ D ∧
      SplitsAt D Q Q1 x ∧ SplitsAt D Q Q2 x ∧
      ¬ (∀ y, y ∈ D → ∀ y', y' ∈ D →
          (SigEq Q1 y y' ↔ SigEq Q2 y y')) := by
  refine ⟨[0, 1, 2], [], [ind 0], [ind 1], 0, rfl,
    List.mem_cons_self, ?_, ?_, ?_⟩
  · refine ⟨1, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
    · intro q hq; cases hq
    · intro hs
      exact absurd (hs (ind 0) List.mem_cons_self) (by decide)
  · refine ⟨1, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
    · intro q hq; cases hq
    · intro hs
      exact absurd (hs (ind 1) List.mem_cons_self) (by decide)
  · intro hall
    have h12 : SigEq [ind 0] 1 2 := by
      intro q hq
      cases hq with
      | head => decide
      | tail _ hm => cases hm
    have h21 :=
      (hall 1 (List.mem_cons_of_mem _ List.mem_cons_self)
        2 (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))).mp h12
    exact absurd (h21 (ind 1) List.mem_cons_self) (by decide)

theorem length_dedupL_le (l : List (List Nat)) :
    (dedupL l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons s t ih =>
    rw [dedupL_cons]
    cases hm : memB s t with
    | true => exact Nat.le_succ_of_le ih
    | false => exact Nat.succ_le_succ ih

theorem dedupL_ne_nil (l : List (List Nat)) :
    l ≠ [] → dedupL l ≠ [] := by
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons s t ih =>
    intro _
    rw [dedupL_cons]
    cases hm : memB s t with
    | true =>
      refine ih ?_
      intro he
      subst he
      exact Bool.noConfusion hm
    | false => exact List.cons_ne_nil _ _

theorem memG_of_memF {F G : Nat → List Nat} {d : Nat} {t : List Nat}
    (h : ∀ a, a ∈ d :: t → ∀ b, b ∈ d :: t → F a = F b → G a = G b)
    (hm : memB (F d) (t.map F) = true) :
    memB (G d) (t.map G) = true := by
  obtain ⟨e, he, hFe⟩ := List.mem_map.mp ((memB_iff _ _).mp hm)
  have hGe : G e = G d :=
    h e (List.mem_cons_of_mem _ he) d List.mem_cons_self hFe
  exact (memB_iff _ _).mpr (List.mem_map.mpr ⟨e, he, hGe⟩)

theorem count_le_of_determines (F G : Nat → List Nat) :
    ∀ D : List Nat,
      (∀ a, a ∈ D → ∀ b, b ∈ D → F a = F b → G a = G b) →
      (dedupL (D.map G)).length ≤ (dedupL (D.map F)).length := by
  intro D
  induction D with
  | nil => intro _; exact Nat.le_refl 0
  | cons d t ih =>
    intro h
    have ht : ∀ a, a ∈ t → ∀ b, b ∈ t → F a = F b → G a = G b :=
      fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have iht := ih ht
    show (dedupL (G d :: t.map G)).length ≤
      (dedupL (F d :: t.map F)).length
    rw [dedupL_cons, dedupL_cons]
    cases hcF : memB (F d) (t.map F) with
    | true =>
      rw [memG_of_memF h hcF]
      exact iht
    | false =>
      cases hcG : memB (G d) (t.map G) with
      | true => exact Nat.le_succ_of_le iht
      | false => exact Nat.succ_le_succ iht

theorem count_lt_of_split (F G : Nat → List Nat) :
    ∀ D : List Nat,
      (∀ a, a ∈ D → ∀ b, b ∈ D → F a = F b → G a = G b) →
      ∀ x y, x ∈ D → y ∈ D → G x = G y → F x ≠ F y →
        (dedupL (D.map G)).length < (dedupL (D.map F)).length := by
  intro D
  induction D with
  | nil => intro _ x y hx; cases hx
  | cons d t ih =>
    intro h x y hx hy hGxy hFxy
    have ht : ∀ a, a ∈ t → ∀ b, b ∈ t → F a = F b → G a = G b :=
      fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    show (dedupL (G d :: t.map G)).length <
      (dedupL (F d :: t.map F)).length
    rw [dedupL_cons, dedupL_cons]
    cases hcF : memB (F d) (t.map F) with
    | true =>
      rw [memG_of_memF h hcF]
      obtain ⟨e, he, hFe⟩ :=
        List.mem_map.mp ((memB_iff _ _).mp hcF)
      have hGe : G e = G d :=
        h e (List.mem_cons_of_mem _ he) d List.mem_cons_self hFe
      cases hx with
      | head =>
        cases hy with
        | head => exact absurd rfl hFxy
        | tail _ hy' =>
          exact ih ht e y he hy' (hGe.trans hGxy)
            (fun hc => hFxy (hFe.symm.trans hc))
      | tail _ hx' =>
        cases hy with
        | head =>
          exact ih ht x e hx' he (hGxy.trans hGe.symm)
            (fun hc => hFxy (hc.trans hFe))
        | tail _ hy' => exact ih ht x y hx' hy' hGxy hFxy
    | false =>
      cases hcG : memB (G d) (t.map G) with
      | true => exact Nat.lt_succ_of_le (count_le_of_determines F G t ht)
      | false =>
        cases hx with
        | head =>
          cases hy with
          | head => exact absurd rfl hFxy
          | tail _ hy' =>
            have hmem : memB (G d) (t.map G) = true :=
              (memB_iff _ _).mpr
                (List.mem_map.mpr ⟨y, hy', hGxy.symm⟩)
            rw [hmem] at hcG
            exact Bool.noConfusion hcG
        | tail _ hx' =>
          cases hy with
          | head =>
            have hmem : memB (G d) (t.map G) = true :=
              (memB_iff _ _).mpr
                (List.mem_map.mpr ⟨x, hx', hGxy⟩)
            rw [hmem] at hcG
            exact Bool.noConfusion hcG
          | tail _ hy' =>
            exact Nat.succ_lt_succ (ih ht x y hx' hy' hGxy hFxy)

theorem refine_bounded (D : List Nat) (Q : List (Nat → Nat)) :
    classCount D Q ≤ D.length := by
  have h1 := length_dedupL_le (D.map (sigList Q))
  have h2 : (D.map (sigList Q)).length = D.length := by simp
  show (dedupL (D.map (sigList Q))).length ≤ D.length
  omega

theorem classCount_pos (D : List Nat) (Q : List (Nat → Nat))
    (hD : D ≠ []) : 1 ≤ classCount D Q := by
  have hmap : D.map (sigList Q) ≠ [] := by
    cases D with
    | nil => exact absurd rfl hD
    | cons d t => exact List.cons_ne_nil _ _
  have hne := dedupL_ne_nil _ hmap
  show 1 ≤ (dedupL (D.map (sigList Q))).length
  cases hd : dedupL (D.map (sigList Q)) with
  | nil => exact absurd hd hne
  | cons a u => exact Nat.succ_le_succ (Nat.zero_le _)

theorem strict_split_increases (D : List Nat)
    (Q Q' : List (Nat → Nat)) (hsub : ∀ q, q ∈ Q → q ∈ Q')
    (x : Nat) (hx : x ∈ D) (hs : SplitsAt D Q Q' x) :
    classCount D Q < classCount D Q' := by
  obtain ⟨x', hx', hsig, hnot⟩ := hs
  have hdet : ∀ a, a ∈ D → ∀ b, b ∈ D →
      sigList Q' a = sigList Q' b → sigList Q a = sigList Q b :=
    fun a _ b _ hab =>
      (sigEq_iff_sigList Q a b).mp
        (enlarge_refines Q Q' hsub a b
          ((sigEq_iff_sigList Q' a b).mpr hab))
  exact count_lt_of_split (sigList Q') (sigList Q) D hdet x x' hx hx'
    ((sigEq_iff_sigList Q x x').mp hsig)
    (fun he => hnot ((sigEq_iff_sigList Q' x x').mpr he))

def StrictRefine (D : List Nat) (Q Q' : List (Nat → Nat)) : Prop :=
  (∀ q, q ∈ Q → q ∈ Q') ∧ ∃ x, x ∈ D ∧ SplitsAt D Q Q' x

def StrictChain (D : List Nat) : List (List (Nat → Nat)) → Prop
  | [] => True
  | [_] => True
  | Q :: Q' :: t => StrictRefine D Q Q' ∧ StrictChain D (Q' :: t)

theorem chain_count (D : List Nat) :
    ∀ (t : List (List (Nat → Nat))) (Q : List (Nat → Nat)),
      StrictChain D (Q :: t) →
      classCount D Q + t.length ≤ D.length := by
  intro t
  induction t with
  | nil => intro Q _; exact refine_bounded D Q
  | cons Q' t' ih =>
    intro Q hc
    obtain ⟨hr, hrest⟩ := hc
    obtain ⟨hsub, x, hx, hs⟩ := hr
    have h1 := strict_split_increases D Q Q' hsub x hx hs
    have h2 := ih Q' hrest
    simp only [List.length_cons]
    omega

theorem chain_bounded (D : List Nat) (hD : D ≠ [])
    (L : List (List (Nat → Nat))) (hc : StrictChain D L) :
    L.length ≤ D.length := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons Q t =>
    have h1 := chain_count D t Q hc
    have h2 := classCount_pos D Q hD
    simp only [List.length_cons]
    omega

theorem classConstant_iff_fiberConstant_all (p q : Nat → Nat) :
    ClassConstant (kernelObs p) q ↔
      ∀ D : List Nat, FiberConstant D p q := by
  constructor
  · intro h D x _ x' _ hp
    exact h x x' hp
  · intro h x y hp
    exact h [x, y] x List.mem_cons_self y
      (List.mem_cons_of_mem x List.mem_cons_self) hp

theorem descend_iff_factorsOn_all (p q : Nat → Nat) :
    (∃ F : ObsQuotient (kernelObs p) → Nat,
        ∀ x, F (project (kernelObs p) x) = q x) ↔
      ∀ D : List Nat, FactorsOn D p q :=
  (descends_iff (kernelObs p) q).trans
    ((classConstant_iff_fiberConstant_all p q).trans
      ⟨fun h D => (factors_iff_fiberConstant D p q).mpr
          (h D),
       fun h D => (factors_iff_fiberConstant D p q).mp
          (h D)⟩)

theorem fiberConstant_fixed_D_not_classConstant :
    FiberConstant [] (fun _ => 0) (fun x => x) ∧
      ¬ ClassConstant (kernelObs fun _ : Nat => 0) (fun x => x) :=
  ⟨fun _ hx => (nomatch hx),
   fun h => absurd (h 0 1 rfl) (by decide)⟩

#print axioms SigEq
#print axioms Adequate
#print axioms FiberConstant
#print axioms FactorsOn
#print axioms factors_iff_fiberConstant
#print axioms pQ
#print axioms pQ_exact
#print axioms pQ_adequate
#print axioms pQ_coarsest
#print axioms sigEq_decompose
#print axioms exists_separator_of_not_sigEq
#print axioms descent_witness
#print axioms enlarge_refines
#print axioms SplitsAt
#print axioms absolute_adequacy_iff_injective
#print axioms dup_no_refine
#print axioms postcompose_no_refine
#print axioms ind
#print axioms refinement_not_unique
#print axioms refinement_tie
#print axioms length_dedupL_le
#print axioms dedupL_ne_nil
#print axioms memG_of_memF
#print axioms count_le_of_determines
#print axioms count_lt_of_split
#print axioms refine_bounded
#print axioms classCount_pos
#print axioms strict_split_increases
#print axioms StrictRefine
#print axioms StrictChain
#print axioms chain_count
#print axioms chain_bounded
#print axioms classConstant_iff_fiberConstant_all
#print axioms descend_iff_factorsOn_all
#print axioms fiberConstant_fixed_D_not_classConstant

end OmegaCodexEschaton.RelativeCompression
