import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeRhamCase.InductionLemmas
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.MultisetSumsetAlgebra
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

theorem sumset_comm (s t : Multiset ℤ) : multisetSumset s t = multisetSumset t s := by
  simp only [multisetSumset]
  rw [Multiset.bind_map_comm]
  exact Multiset.bind_congr fun b _ => Multiset.map_congr rfl fun a _ => add_comm _ _

theorem sumset_assoc₂ (a b c : Multiset ℤ) : multisetSumset (multisetSumset a b) c = multisetSumset a (multisetSumset b c) := by
  simp only [multisetSumset, Multiset.bind_assoc, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def,
    add_assoc]

theorem sumset_left_comm₂ (a b c : Multiset ℤ) : multisetSumset a (multisetSumset b c) = multisetSumset b (multisetSumset a c) := by
  rw [← sumset_assoc₂, sumset_comm a b, sumset_assoc₂]

theorem singleton_zero_sumset₂ (c : Multiset ℤ) : multisetSumset {0} c = c := by simp [multisetSumset]

theorem sumset_add_left₂ (a b c : Multiset ℤ) : multisetSumset (a + b) c = multisetSumset a c + multisetSumset b c := by simp [multisetSumset, Multiset.add_bind]

theorem zero_sumset (c : Multiset ℤ) : multisetSumset 0 c = 0 := by simp [multisetSumset]

theorem sumset_sum_left₂ {ι : Type} (S : Finset ι) (f : ι → Multiset ℤ) (c : Multiset ℤ) :
    multisetSumset (∑ i ∈ S, f i) c = ∑ i ∈ S, multisetSumset (f i) c := by
  induction S using Finset.induction_on with
  | empty => simp [zero_sumset]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sumset_add_left₂, ih]

theorem characterListProd_cons (a : Multiset ℤ) (l : List (Multiset ℤ)) : characterListProd (a :: l) = multisetSumset a (characterListProd l) := rfl

theorem foldr_sumset_eq_characterListProd (l : List (Multiset ℤ)) (z : Multiset ℤ) : l.foldr multisetSumset z = multisetSumset (characterListProd l) z := by
  induction l with
  | nil => simp [characterListProd, singleton_zero_sumset₂]
  | cons a l ih => rw [List.foldr_cons, ih, characterListProd_cons, sumset_assoc₂]

theorem characterListProd_append (l₁ l₂ : List (Multiset ℤ)) : characterListProd (l₁ ++ l₂) = multisetSumset (characterListProd l₁) (characterListProd l₂) := by
  unfold characterListProd; rw [List.foldr_append]; exact foldr_sumset_eq_characterListProd l₁ _

theorem characterListProd_flatten (L : List (List (Multiset ℤ))) : characterListProd L.flatten = characterListProd (L.map characterListProd) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatten_cons, characterListProd_append, ih]; rfl

theorem characterListProd_perm {l₁ l₂ : List (Multiset ℤ)} (h : l₁.Perm l₂) : characterListProd l₁ = characterListProd l₂ := by
  unfold characterListProd
  exact @List.Perm.foldr_eq _ _ multisetSumset _ _ ⟨sumset_left_comm₂⟩ h {0}

theorem characterListProd_ofFn_eq_replicate {q : ℕ} (h : Fin (q + 1) → Multiset ℤ) (j₀ : Fin (q + 1)) (A : Multiset ℤ)
    (hA : ∀ j, j ≠ j₀ → h j = A) : characterListProd (List.ofFn h) = multisetSumset (h j₀) (characterListProd (List.replicate q A)) := by
  rw [← characterListProd_cons]
  apply characterListProd_perm
  rw [← Multiset.coe_eq_coe, ← Fin.univ_val_map, ← Finset.insert_erase (Finset.mem_univ j₀),
    Finset.insert_val_of_notMem (Finset.notMem_erase j₀ _), Multiset.map_cons, ← Multiset.cons_coe,
    Multiset.coe_replicate]
  congr 1
  refine Multiset.eq_replicate.2 ⟨?_, ?_⟩
  · simp
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hb
    exact hA j (Finset.ne_of_mem_erase (Finset.mem_def.2 hj))

end DeRhamReciprocity.DeRhamPotentialAutomorphy.MultisetSumsetAlgebra
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.CharacterListProduct
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.DeRhamPotentialAutomorphy.MultisetSumsetAlgebra

def jx {q s : ℕ} (b : Fin ((q + 1) * s)) : Fin (q + 1) :=
  ⟨b / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq b.2 (Nat.mul_comm _ _))⟩
def tx {q s : ℕ} (b : Fin ((q + 1) * s)) : Fin s :=
  ⟨b % s, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact absurd b.2 (by simp))⟩

theorem characterListProd_ofFn_prod {q s : ℕ} (g : Fin (q + 1) → Fin s → Multiset ℤ) :
    characterListProd (List.ofFn fun b : Fin ((q + 1) * s) => g (jx b) (tx b)) =
      characterListProd (List.ofFn fun j => characterListProd (List.ofFn fun t => g j t)) := by
  rw [List.ofFn_mul, characterListProd_flatten, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply]
  congr 2
  funext t
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) t.2
  have e1 : jx (q := q) (s := s) ⟨j * s + t, by
      calc (j : ℕ) * s + t < (j + 1) * s := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left t.2 _
        _ ≤ (q + 1) * s := Nat.mul_le_mul_right _ j.2⟩ = j := by
    apply Fin.ext; simp only [jx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt t.2, Nat.zero_add]
  have e2 : tx (q := q) (s := s) ⟨j * s + t, by
      calc (j : ℕ) * s + t < (j + 1) * s := by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left t.2 _
        _ ≤ (q + 1) * s := Nat.mul_le_mul_right _ j.2⟩ = t := by
    apply Fin.ext; simp only [tx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.2]
  rw [e1, e2]

end DeRhamReciprocity.DeRhamPotentialAutomorphy.CharacterListProduct
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.BlockPlaceColumns
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.DeRhamPotentialAutomorphy.MultisetSumsetAlgebra DeRhamReciprocity.DeRhamPotentialAutomorphy.CharacterListProduct

section
variable (p : ℕ) (M : Fld) {q s : ℕ} (pl : Fin q → Ideal Zb)

def col (j : Fin (q + 1)) (Q : Ideal Zb) : Prop :=
  Fin.cases (motive := fun _ => Prop) ((p : Zb) ∉ Q) (fun c => Same (kp M) (pl c) Q) j

def jq (Q : Ideal Zb) : Fin (q + 1) :=
  if h : ∃ c, Same (kp M) (pl c) Q then (Classical.choose h).succ else 0

def blockPlaces (tl : Ideal Zb → Option (Fin s)) (b : Fin ((q + 1) * s)) : Set (Ideal Zb) :=
  {Q | Q.IsMaximal ∧ col p M pl (jx b) Q ∧ tl Q = some (tx b)}
end

def kk {q s : ℕ} (b : Fin ((q + 1) * s)) : ℕ := (tx b).val + 1

variable {p : ℕ} {M : Fld} {q s : ℕ} {pl : Fin q → Ideal Zb}

theorem same_p (h1 : ∀ c, (pl c).IsMaximal ∧ (p : Zb) ∈ pl c) {c : Fin q} {Q : Ideal Zb}
    (h : Same (kp M) (pl c) Q) : (p : Zb) ∈ Q := by
  obtain ⟨g, -, rfl⟩ := h
  rw [OrbitPlaceLabels.nat_smul]; exact (h1 c).2

theorem col_iff (h1 : ∀ c, (pl c).IsMaximal ∧ (p : Zb) ∈ pl c)
    (h2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃! c, Same (kp M) (pl c) P) {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (j : Fin (q + 1)) : col p M pl j Q ↔ j = jq M pl Q := by
  induction j using Fin.cases with
  | zero =>
    simp only [col, Fin.cases_zero]
    unfold jq
    by_cases h : ∃ c, Same (kp M) (pl c) Q
    · rw [dif_pos h]; obtain ⟨c, hc⟩ := h
      exact iff_of_false (fun hn => hn (same_p h1 hc)) (Fin.succ_ne_zero _).symm
    · rw [dif_neg h]; refine iff_of_true (fun hp => h ?_) rfl
      obtain ⟨c, hc, -⟩ := h2 Q hQ hp; exact ⟨c, hc⟩
  | succ c =>
    simp only [col, Fin.cases_succ]
    unfold jq
    constructor
    · intro hc
      have h : ∃ c, Same (kp M) (pl c) Q := ⟨c, hc⟩
      rw [dif_pos h]
      obtain ⟨c0, -, hu⟩ := h2 Q hQ (same_p h1 hc)
      rw [hu c hc, hu _ (Classical.choose_spec h)]
    · intro e
      by_cases h : ∃ c, Same (kp M) (pl c) Q
      · rw [dif_pos h] at e
        rw [Fin.succ_injective _ e]; exact Classical.choose_spec h
      · rw [dif_neg h] at e; exact absurd e (Fin.succ_ne_zero _)

theorem wz_blockPlaces_eq_sumM (h1 : ∀ c, (pl c).IsMaximal ∧ (p : Zb) ∈ pl c)
    (h2 : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃! c, Same (kp M) (pl c) P) {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (tl : Ideal Zb → Option (Fin s)) :
    wz (blockPlaces p M pl tl) (@kk q s) Q = multisetSumset (lab s (tl Q)) (characterListProd (List.replicate q (lab s none))) := by
  have key : ∀ b : Fin ((q + 1) * s), symPowerCharacterAtPlace (blockPlaces p M pl tl b) (kk b) Q =
      (fun j t => if j = jq M pl Q ∧ tl Q = some t then blockWeights₃ {(t : ℕ) + 2}
        else Multiset.replicate ((t : ℕ) + 2) 0) (jx b) (tx b) := by
    intro b
    have hm : Q ∈ blockPlaces p M pl tl b ↔ (jx b = jq M pl Q ∧ tl Q = some (tx b)) := by
      simp only [blockPlaces, Set.mem_ofPred_eq, col_iff h1 h2 hQ]
      exact ⟨fun h => h.2, fun h => ⟨hQ, h⟩⟩
    unfold symPowerCharacterAtPlace kk
    dsimp only
    by_cases h : jx b = jq M pl Q ∧ tl Q = some (tx b)
    · rw [if_pos (hm.2 h), if_pos h]
    · rw [if_neg (fun x => h (hm.1 x)), if_neg h]
  unfold wz
  rw [congrArg List.ofFn (funext key)]
  refine (characterListProd_ofFn_prod (q := q) (s := s) (fun j t => if j = jq M pl Q ∧ tl Q = some t then blockWeights₃ {(t : ℕ) + 2}
    else Multiset.replicate ((t : ℕ) + 2) 0)).trans ?_
  rw [characterListProd_ofFn_eq_replicate _ (jq M pl Q) (lab s none)]
  · simp only [lab, true_and]
  · intro j hj
    simp [lab, hj]

end DeRhamReciprocity.DeRhamPotentialAutomorphy.BlockPlaceColumns
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.SplitPlacesSeparation
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.DeRhamPotentialAutomorphy.MultisetSumsetAlgebra DeRhamReciprocity.DeRhamPotentialAutomorphy.CharacterListProduct DeRhamReciprocity.DeRhamPotentialAutomorphy.BlockPlaceColumns DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice

section
variable {p c : ℕ} [Fact p.Prime] {L M : Fld} {σ : Fin c → G} {B₀ : Finset ℕ}

theorem spl_M (fl : SplitFieldPair p L M σ B₀) {P : Ideal Zb} (hP : P.IsMaximal) (h : ¬ Off B₀ P ∨ (p : Zb) ∈ P) :
    Spl M P := by
  obtain ⟨hs, hl⟩ := fl.spl P hP h
  intro x hx
  have hxL : x ∈ Gal L := hs ⟨hx.1, OrbitPlaceLabels.mem_gal_realSubfield_mono fl hx.2⟩
  exact hl ⟨hx.1, hxL⟩

theorem nsame (fl : SplitFieldPair p L M σ B₀) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) {i i' : Fin c}
    (h : Same (kp M) P (((σ i')⁻¹ * σ i) • P)) : i = i' := by
  obtain ⟨g, hg, e⟩ := h
  have hxD : g⁻¹ * ((σ i')⁻¹ * σ i) ∈ Dec P := by
    show g⁻¹ * ((σ i')⁻¹ * σ i) ∈ MulAction.stabilizer G P
    rw [MulAction.mem_stabilizer_iff, mul_smul, e, ← mul_smul, inv_mul_cancel, one_smul]
  have hxk : g⁻¹ * ((σ i')⁻¹ * σ i) ∈ Gal (kp L) := mul_mem (inv_mem (OrbitPlaceLabels.mem_gal_realSubfield_mono fl hg))
    (mul_mem (inv_mem (OrbitPlaceLabels.mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 i'))) (OrbitPlaceLabels.mem_gal_realSubfield_of_mem_gal_base (fl.cosetRepresentatives.1 i)))
  obtain ⟨hs, hl⟩ := fl.spl P hP (Or.inr hp)
  have hxL : g⁻¹ * ((σ i')⁻¹ * σ i) ∈ Gal L := hs ⟨hxD, hxk⟩
  have hxM : g⁻¹ * ((σ i')⁻¹ * σ i) ∈ Gal M := hl ⟨hxD, hxL⟩
  have hy : (σ i')⁻¹ * σ i ∈ Gal (kp M) := by
    have e2 : g * (g⁻¹ * ((σ i')⁻¹ * σ i)) = (σ i')⁻¹ * σ i := mul_inv_cancel_left _ _
    rw [← e2]; exact mul_mem hg (OrbitPlaceLabels.mem_gal_realSubfield_of_mem_gal_top hxM)
  have hyM : (σ i')⁻¹ * σ i ∈ Gal M :=
    OrbitPlaceLabels.mem_gal_of_mem_realSubfield_of_mem fl hy (mul_mem (inv_mem (fl.cosetRepresentatives.1 i')) (fl.cosetRepresentatives.1 i))
  obtain ⟨j, -, hj⟩ := fl.cosetRepresentatives.2 (σ i) (fl.cosetRepresentatives.1 i)
  rw [hj i (by simp), hj i' hyM]

variable {q s : ℕ} {pl : Fin q → Ideal Zb}

theorem spec_blockPlaces (fl : SplitFieldPair p L M σ B₀) (h1 : ∀ c, (pl c).IsMaximal ∧ (p : Zb) ∈ pl c)
    {tl : Ideal Zb → Option (Fin s)} (hinv : ∀ Q : Ideal Zb, ∀ g ∈ Gal (kp M), tl (g • Q) = tl Q)
    (hoff : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → Off B₀ Q → tl Q = none) (b : Fin ((q + 1) * s)) :
    Spec p M M B₀ (blockPlaces p M pl tl b) := by
  rcases Fin.eq_zero_or_eq_succ (jx b) with h | ⟨c, h⟩
  · have hU : ∀ Q, Q ∈ blockPlaces p M pl tl b ↔ Q.IsMaximal ∧ (p : Zb) ∉ Q ∧ tl Q = some (tx b) := by
      intro Q; simp only [blockPlaces, Set.mem_ofPred_eq, h, col, Fin.cases_zero]
    have noff : ∀ Q ∈ blockPlaces p M pl tl b, ¬ Off B₀ Q := fun Q hQ ho => by
      obtain ⟨a, b', e⟩ := (hU Q).1 hQ
      rw [hoff Q a b' ho] at e; cases e
    refine Or.inl ⟨⟨fun Q hQ => ((hU Q).1 hQ).1, fun Q hQ => spl_M fl ((hU Q).1 hQ).1 (Or.inl (noff Q hQ)),
      fun Q hQ => ((hU Q).1 hQ).2.1, ⟨B₀, noff⟩, fun Q hQ g hg => ?_⟩, noff⟩
    obtain ⟨a, b', e⟩ := (hU Q).1 hQ
    exact (hU _).2 ⟨EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ a, by rw [OrbitPlaceLabels.nat_smul]; exact b', by rw [hinv Q g hg]; exact e⟩
  · have hU : ∀ Q, Q ∈ blockPlaces p M pl tl b ↔ Q.IsMaximal ∧ Same (kp M) (pl c) Q ∧ tl Q = some (tx b) := by
      intro Q; simp only [blockPlaces, Set.mem_ofPred_eq, h, col, Fin.cases_succ]
    have hS : ∀ Q, Same (kp M) (pl c) Q → tl Q = tl (pl c) := by
      rintro Q ⟨g, hg, rfl⟩; exact hinv _ g hg
    by_cases ht : tl (pl c) = some (tx b)
    · refine Or.inr ⟨pl c, (h1 c).1, (h1 c).2, Set.ext fun Q => ?_⟩
      rw [hU]; simp only [Set.mem_ofPred_eq]
      exact ⟨fun x => ⟨x.1, x.2.1⟩, fun x => ⟨x.1, x.2, by rw [hS Q x.2]; exact ht⟩⟩
    · have hE : ∀ Q, Q ∉ blockPlaces p M pl tl b := fun Q hQ => by
        obtain ⟨-, a, e⟩ := (hU Q).1 hQ; rw [hS Q a] at e; exact ht e
      exact Or.inl ⟨⟨fun Q hQ => (hE Q hQ).elim, fun Q hQ => (hE Q hQ).elim, fun Q hQ => (hE Q hQ).elim,
        ⟨∅, fun Q hQ => (hE Q hQ).elim⟩, fun Q hQ => (hE Q hQ).elim⟩, fun Q hQ => (hE Q hQ).elim⟩

theorem blockPlaces_separate_conjugates (fl : SplitFieldPair p L M σ B₀) {tl : Ideal Zb → Option (Fin s)} (b : Fin ((q + 1) * s)) :
    ∀ P ∈ blockPlaces p M pl tl b, (p : Zb) ∈ P → ∀ i i', i ≠ i' →
      ∃ Q : Ideal Zb, Q.IsMaximal ∧ (σ i)⁻¹ • Q ∈ blockPlaces p M pl tl b ∧ (σ i')⁻¹ • Q ∉ blockPlaces p M pl tl b := by
  intro P hP hp i i' hii
  obtain ⟨hPm, hc, ht⟩ := hP
  refine ⟨σ i • P, EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hPm, ?_, ?_⟩
  · rw [smul_smul, inv_mul_cancel, one_smul]; exact ⟨hPm, hc, ht⟩
  · rintro ⟨-, hc', -⟩
    rcases Fin.eq_zero_or_eq_succ (jx b) with h | ⟨c, h⟩
    · simp only [h, col, Fin.cases_zero] at hc; exact hc hp
    · simp only [h, col, Fin.cases_succ] at hc hc'
      obtain ⟨g1, hg1, e1⟩ := hc
      obtain ⟨g2, hg2, e2⟩ := hc'
      refine hii (nsame fl hPm hp ⟨g2 * g1⁻¹, mul_mem hg2 (inv_mem hg1), ?_⟩)
      rw [mul_smul, e2, mul_smul, e1, inv_smul_smul]
end

theorem wz_cons_eq_sumM_symPowerPlaceCharacter {s' n : ℕ} (U0 : Set (Ideal Zb)) (U : Fin s' → Set (Ideal Zb)) (k : Fin s' → ℕ) (Q : Ideal Zb)
    (hn : 1 ≤ n) (e : Bool) (he : Q ∈ U0 ↔ e = true) :
    wz (Fin.cons U0 U : Fin (s' + 1) → Set (Ideal Zb)) (curveFirstExponents n k) Q = multisetSumset (symPowerPlaceCharacter n e) (wz U k Q) := by
  have e0 : wz (Fin.cons U0 U : Fin (s' + 1) → Set (Ideal Zb)) (curveFirstExponents n k) Q = multisetSumset (symPowerCharacterAtPlace U0 (n - 1) Q) (wz U k Q) := by
    simp only [wz, List.ofFn_succ, characterListProd, List.foldr_cons, curveFirstExponents, Fin.cons_zero, Fin.cons_succ]
  rw [e0]; congr 1
  unfold symPowerCharacterAtPlace symPowerPlaceCharacter
  cases e
  · rw [if_neg (fun h => Bool.false_ne_true (he.1 h))]; simp [Nat.sub_add_cancel hn]
  · rw [if_pos (he.2 rfl)]; simp [Nat.sub_add_cancel hn]

end DeRhamReciprocity.DeRhamPotentialAutomorphy.SplitPlacesSeparation
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.BlockExistenceOverP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.DeRhamPotentialAutomorphy.MultisetSumsetAlgebra DeRhamReciprocity.DeRhamPotentialAutomorphy.CharacterListProduct DeRhamReciprocity.DeRhamPotentialAutomorphy.BlockPlaceColumns DeRhamReciprocity.DeRhamPotentialAutomorphy.SplitPlacesSeparation DeRhamReciprocity.DeRhamPotentialAutomorphy.DeRhamFieldChoice

theorem psBlk_main : PsBlk := by
  intro p n c s q _ L M r σ B₀ ε tb tw pl hn hs fl bf h1 h2 lb
  refine ⟨(q + 1) * s, @kk q s,
    (Fin.cons {Q : Ideal Zb | Q.IsMaximal ∧ ε Q = true} (blockPlaces p M pl tb) : Fin ((q + 1) * s + 1) → Set (Ideal Zb)),
    blockPlaces p M pl tw, ?_⟩
  have hib : ∀ Q : Ideal Zb, ∀ g ∈ Gal (kp M), tb (g • Q) = tb Q := fun Q g hg => (lb.inv Q g hg).1
  have hiw : ∀ Q : Ideal Zb, ∀ g ∈ Gal (kp M), tw (g • Q) = tw Q := fun Q g hg => (lb.inv Q g hg).2
  have hob : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → Off B₀ Q → tb Q = none :=
    fun Q a b e => (lb.off Q a b e).2.1
  have how : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∉ Q → Off B₀ Q → tw Q = none :=
    fun Q a b e => (lb.off Q a b e).2.2
  refine ⟨bf, fun z hz => GaloisChainAscent.le_of_tower₇ fl.twr (fl.mu z hz), le_rfl,
    ⟨⟨0, Nat.mul_pos (Nat.succ_pos q) hs⟩, by simp [kk, tx]⟩, ?_, fun t => spec_blockPlaces fl h1 hib hob t,
    spec_blockPlaces fl h1 hiw how, ?_, fun t => blockPlaces_separate_conjugates fl t, blockPlaces_separate_conjugates fl, ?_⟩
  · show SemistableCompatibility.I.IsStableFinitePlaceSet M {Q : Ideal Zb | Q.IsMaximal ∧ ε Q = true}
    refine ⟨fun Q hQ => hQ.1, ⟨insert p B₀, fun Q hQ ho => ?_⟩,
      fun Q hQ g hg => ⟨EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hQ.1, by rw [lb.invE Q g hg]; exact hQ.2⟩⟩
    by_cases hp : (p : Zb) ∈ Q
    · exact ho p (Finset.mem_insert_self _ _) Fact.out hp
    · have e := (lb.off Q hQ.1 hp (fun l hl => ho l (Finset.mem_insert_of_mem hl))).1
      rw [hQ.2] at e; cases e
  · intro i i' hii
    obtain ⟨P, hP, hp, e1, e2⟩ := lb.sepE i i' hii
    refine ⟨P, hP, hp, ?_, ?_⟩
    · show _ ∈ {Q : Ideal Zb | Q.IsMaximal ∧ ε Q = true}
      exact ⟨EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP, e1⟩
    · show _ ∉ {Q : Ideal Zb | Q.IsMaximal ∧ ε Q = true}
      rintro ⟨-, e⟩; rw [e2] at e; cases e
  · intro P hP x hx
    have hm : ∀ i, ((σ i)⁻¹ • P).IsMaximal := fun i => EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP
    have ew : ∀ i, wz (blockPlaces p M pl tw) (@kk q s) ((σ i)⁻¹ • P) =
        multisetSumset (lab s (tw ((σ i)⁻¹ • P))) (characterListProd (List.replicate q (lab s none))) := fun i => wz_blockPlaces_eq_sumM h1 h2 (hm i) tw
    have eb : ∀ i, wz (Fin.cons {Q : Ideal Zb | Q.IsMaximal ∧ ε Q = true} (blockPlaces p M pl tb) :
        Fin ((q + 1) * s + 1) → Set (Ideal Zb)) (curveFirstExponents n (@kk q s)) ((σ i)⁻¹ • P) =
        multisetSumset (symPowerPlaceCharacter n (ε ((σ i)⁻¹ • P))) (multisetSumset (lab s (tb ((σ i)⁻¹ • P))) (characterListProd (List.replicate q (lab s none)))) :=
      fun i => (wz_cons_eq_sumM_symPowerPlaceCharacter {Q : Ideal Zb | Q.IsMaximal ∧ ε Q = true} (blockPlaces p M pl tb) (@kk q s) _ hn (ε ((σ i)⁻¹ • P))
        ⟨fun h => h.2, fun h => ⟨hm i, h⟩⟩).trans (by rw [wz_blockPlaces_eq_sumM h1 h2 (hm i) tb])
    have key := congrArg (fun z => multisetSumset z (characterListProd (List.replicate q (lab s none)))) (lb.tc P hP x hx)
    simp only [sumset_sum_left₂, sumset_assoc₂] at key
    simp only [ew, eb]
    exact key

end DeRhamReciprocity.DeRhamPotentialAutomorphy.BlockExistenceOverP
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace DeRhamReciprocity.DeRhamPotentialAutomorphy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N

theorem DeRhamFieldChoice.psBlk_holds : DeRhamFieldChoice.PsBlk := BlockExistenceOverP.psBlk_main

theorem pre_of (h1 : DeRhamFieldChoice.PsFld) (h2 : DeRhamFieldChoice.RealSubfieldPlacesOverPFinite) (h3 : DeRhamFieldChoice.ExistsPlaceLabelsWithP) (hC : Comb) (hCy : CyclicTotallyRealExtension₂)
    (hJa : JTa) (hJp : JTp) (hK : AvoidFieldsAndWitnesses) (hF : PolarisedDeformation.K.Fl) (hx : FrattiniAvoidFieldKeepsJointImage) (hB : AutomorphyLifting.T.BfF) : DeRhamFieldsAndLabels :=
  DeRhamFieldChoice.pre_of_parts h1 h2 h3 DeRhamFieldChoice.psBlk_holds hC hCy hJa hJp hK hF hx hB

end DeRhamReciprocity.DeRhamPotentialAutomorphy

end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.PlaceTypeOrbits
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.N.OrbitPlaceLabels
open SemistableCompatibility (DrW)
open SemistableCompatibility.I (HasWp HasMonodromyCharacter)

variable {p n : ℕ} [Fact p.Prime]

def partitionTypeOverP (K : Fld) (r : Rep n (Ol p)) (P : Ideal Zb) : Multiset ℕ :=
  if h : ∃ β : Multiset ℕ, 0 ∉ β ∧ β.sum = n ∧ HasWp K P r (blockWeights₃ β) then Classical.choose h else 0

def tyA (K L : Fld) (r : Rep n (Ol p)) (P : Ideal Zb) : Multiset ℕ :=
  if (p : Zb) ∈ P then partitionTypeOverP K r P else ty L r P

theorem partitionTypeOverP_spec (hJp : JTp) {K : Fld} (fK : FiniteDimensional ℚ K) {r : Rep n (Ol p)} {μ : HodgeTateWeightFamily p}
    (hr : IsRep (Gal K) r) (hd : DrW K μ r) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    0 ∉ partitionTypeOverP K r P ∧ (partitionTypeOverP K r P).sum = n ∧ HasWp K P r (blockWeights₃ (partitionTypeOverP K r P)) := by
  have h := ((hJp p K P fK hP hp).1 n r hr).1 μ hd
  unfold partitionTypeOverP; rw [dif_pos h]; exact Classical.choose_spec h

theorem wp_orb (hJp : JTp) {K L : Fld} (fK : FiniteDimensional ℚ K) (KL : K ≤ L) (fL : FiniteDimensional ℚ L)
    {r : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hr : IsRep (Gal K) r) (hd : DrW K μ r) {P : Ideal Zb} (hP : P.IsMaximal)
    (hp : (p : Zb) ∈ P) {g : G} (hg : g ∈ Gal L) {x : Multiset ℤ} (h : HasWp L (g • P) r x) :
    x = blockWeights₃ (partitionTypeOverP K r P) := by
  have J0 := (hJp p K P fK hP hp).1 n r hr
  have J1 := (hJp p K (g • P) fK (EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hP) (by rw [nat_smul]; exact hp)).1 n r hr
  have h1 : HasWp K (g • P) r x := (J1.2.2.1 L KL fL x).2 h
  have h2 : HasWp K P r x := (J0.2.2.2.1 g (Gal_anti KL hg) x).1 h1
  exact J0.2.1 x _ h2 (partitionTypeOverP_spec hJp fK hr hd hP hp).2.2

theorem orbitType_pos_and_sum_eq (hJ : JTa) (hJp : JTp) {K L : Fld} (fK : FiniteDimensional ℚ K) (KL : K ≤ L)
    (fL : FiniteDimensional ℚ L) {r : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hr : IsRep (Gal K) r) (hd : DrW K μ r)
    {P : Ideal Zb} (hP : P.IsMaximal) : 0 ∉ tyA K L r P ∧ (tyA K L r P).sum = n := by
  unfold tyA
  by_cases hp : (p : Zb) ∈ P
  · rw [if_pos hp]; have e := partitionTypeOverP_spec hJp fK hr hd hP hp
    exact ⟨e.1, e.2.1⟩
  · rw [if_neg hp]
    exact jordanType_pos_and_sum_eq (hasJordanType_chosenType ((hJ p).1 n L P r fL hP hp (hr.mono (loc_le.trans (Gal_anti KL)))))

theorem monodromyCharacter_smul_eq_weights (hJ : JTa) (hJp : JTp) {K L : Fld} (fK : FiniteDimensional ℚ K) (KL : K ≤ L) (fLd : Fd L)
    {r : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hr : IsRep (Gal K) r) (hd : DrW K μ r) {P : Ideal Zb} (hP : P.IsMaximal)
    {g : G} (hg : g ∈ Gal L) {x : Multiset ℤ} (h : HasMonodromyCharacter L (g • P) r x) : x = blockWeights₃ (tyA K L r P) := by
  unfold HasMonodromyCharacter at h
  unfold tyA
  by_cases hp : (p : Zb) ∈ P
  · rw [if_pos (by rw [nat_smul]; exact hp)] at h
    rw [if_pos hp]
    exact wp_orb hJp fK KL fLd.1.fd hr hd hP hp hg h
  · rw [if_neg (by rw [nat_smul]; exact hp)] at h
    rw [if_neg hp]
    obtain ⟨β, hβ, rfl⟩ := h
    have h0 := hasJordanType_chosenType ((hJ p).1 n L P r fLd.1.fd hP hp (hr.mono (loc_le.trans (Gal_anti KL))))
    rw [jordanType_smul_eq hJ fLd KL hr hP hp hg hβ h0]

end DeRhamReciprocity.DeRhamPotentialAutomorphy.PlaceTypeOrbits
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.DeRhamPotentialAutomorphy.OrbitLabelInvariance
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity DeRhamReciprocity.F DeRhamReciprocity.N DeRhamReciprocity.DeRhamPotentialAutomorphy DeRhamReciprocity.N.OrbitPlaceLabels

theorem not_off_or_mem_smul_iff (p : ℕ) (B₀ : Finset ℕ) (g : G) (Q : Ideal Zb) :
    (¬ Off B₀ (g • Q) ∨ (p : Zb) ∈ g • Q) ↔ (¬ Off B₀ Q ∨ (p : Zb) ∈ Q) := by
  rw [off_smul, nat_smul]

def isOrbitLabelled (p : ℕ) {c s : ℕ} (L M : Fld) (σ : Fin c → G) (B₀ : Finset ℕ) (dd : Ideal Zb → Dat c s)
    (f : Dat c s → Fin c → Bool → Prop) (Q : Ideal Zb) : Prop :=
  Q.IsMaximal ∧ (¬ Off B₀ Q ∨ (p : Zb) ∈ Q) ∧ ∃ g ∈ Gal (kp L), Q = g • rep (Gal (kp L)) Q ∧
    ∃ i, σ i * g ∈ Gal (kp M) ∧ f (dd (rep (Gal (kp L)) Q)) i (decide (g ∈ Gal L))

def optOf {s : ℕ} (F : Fin s → Prop) : Option (Fin s) := if h : ∃ t, F t then some (Classical.choose h) else none

theorem opt_eq {s : ℕ} (F : Fin s → Prop) (o : Option (Fin s)) (h : ∀ t, F t ↔ o = some t) : optOf F = o := by
  unfold optOf
  by_cases e : ∃ t, F t
  · rw [dif_pos e]; exact ((h _).1 (Classical.choose_spec e)).symm
  · rw [dif_neg e]
    cases o with
    | none => rfl
    | some t => exact absurd ⟨t, (h t).2 rfl⟩ e

section wd
variable {p c s : ℕ} [Fact p.Prime] {L M : Fld} {σ : Fin c → G} {B₀ : Finset ℕ}

theorem wd2 (fl : SplitFieldPair p L M σ B₀) {Q : Ideal Zb} (hQ : Q.IsMaximal) (ho : ¬ Off B₀ Q ∨ (p : Zb) ∈ Q)
    {g g' : G} {i i' : Fin c} (hg : g ∈ Gal (kp L)) (hg' : g' ∈ Gal (kp L))
    (e : Q = g • rep (Gal (kp L)) Q) (e' : Q = g' • rep (Gal (kp L)) Q)
    (hi : σ i * g ∈ Gal (kp M)) (hi' : σ i' * g' ∈ Gal (kp M)) : i' = i ∧ (g' ∈ Gal L ↔ g ∈ Gal L) := by
  set P0 := rep (Gal (kp L)) Q
  have eP : P0 = g⁻¹ • Q := by rw [e, inv_smul_smul]
  have hP0 : P0.IsMaximal := by rw [eP]; exact EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hQ
  have hoP : ¬ Off B₀ P0 ∨ (p : Zb) ∈ P0 := by rw [eP, not_off_or_mem_smul_iff]; exact ho
  obtain ⟨hs, hl⟩ := fl.spl P0 hP0 hoP
  have hd : g⁻¹ * g' ∈ loc (kp L) P0 := by
    refine Subgroup.mem_inf.2 ⟨MulAction.mem_stabilizer_iff.2 ?_, mul_mem (inv_mem hg) hg'⟩
    rw [mul_smul, ← e', eP]
  have hdL : g⁻¹ * g' ∈ Gal L := hs hd
  have hdM : g⁻¹ * g' ∈ Gal M := hl (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hd).1, hdL⟩)
  have eg : g' = g * (g⁻¹ * g') := by group
  refine ⟨?_, ?_⟩
  · rw [eg] at hi'
    exact idx_uniq fl ((idx_right hdM).1 hi') hi
  · constructor
    · intro h; simpa using mul_mem h (inv_mem hdL)
    · intro h; simpa using mul_mem h hdL

theorem isOrbitLabelled_iff (fl : SplitFieldPair p L M σ B₀) {dd : Ideal Zb → Dat c s} {f : Dat c s → Fin c → Bool → Prop}
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (ho : ¬ Off B₀ Q ∨ (p : Zb) ∈ Q) {g : G} {i : Fin c}
    (hg : g ∈ Gal (kp L)) (e : Q = g • rep (Gal (kp L)) Q) (hi : σ i * g ∈ Gal (kp M)) :
    isOrbitLabelled p L M σ B₀ dd f Q ↔ f (dd (rep (Gal (kp L)) Q)) i (decide (g ∈ Gal L)) := by
  constructor
  · rintro ⟨-, -, g', hg', e', i', hi', hf⟩
    obtain ⟨rfl, h2⟩ := wd2 fl hQ ho hg hg' e e' hi hi'
    rwa [decide_eq_decide.2 h2] at hf
  · intro hf; exact ⟨hQ, ho, g, hg, e, i, hi, hf⟩

theorem isOrbitLabelled_core (fl : SplitFieldPair p L M σ B₀) (gk : GalOver (kp L) (kp M)) {dd : Ideal Zb → Dat c s}
    {f : Dat c s → Fin c → Bool → Prop} {Q : Ideal Zb} {h : G} (hh : h ∈ Gal (kp M))
    (hb : (∀ g, (h * g ∈ Gal L ↔ g ∈ Gal L)) ∨ ∀ d i b b', f d i b → f d i b')
    (hq : isOrbitLabelled p L M σ B₀ dd f Q) : isOrbitLabelled p L M σ B₀ dd f (h • Q) := by
  obtain ⟨hQ, ho, g, hg, e, i, hi, hf⟩ := hq
  have hhL : h ∈ Gal (kp L) := mem_gal_realSubfield_mono fl hh
  refine ⟨EllipticTateModule.NonDihedralAuxiliaryChoice.max_smul _ hQ, by rw [not_off_or_mem_smul_iff]; exact ho, h * g, mul_mem hhL hg, ?_, i,
    idx_left fl gk hh hi, ?_⟩
  · rw [rep_smul hhL, mul_smul, ← e]
  · rw [rep_smul hhL]
    rcases hb with hb | hb
    · rwa [decide_eq_decide.2 (hb g)]
    · exact hb _ _ _ _ hf

theorem isOrbitLabelled_inv (fl : SplitFieldPair p L M σ B₀) (gk : GalOver (kp L) (kp M)) {dd : Ideal Zb → Dat c s}
    {f : Dat c s → Fin c → Bool → Prop} (Q : Ideal Zb) {h : G} (hh : h ∈ Gal (kp M))
    (hb : ∀ h', h' ∈ Gal (kp M) → h' = h ∨ h' = h⁻¹ → (∀ g, (h' * g ∈ Gal L ↔ g ∈ Gal L)) ∨
      ∀ d i b b', f d i b → f d i b') :
    isOrbitLabelled p L M σ B₀ dd f (h • Q) ↔ isOrbitLabelled p L M σ B₀ dd f Q := by
  constructor
  · intro hq
    have := isOrbitLabelled_core fl gk (inv_mem hh) (hb _ (inv_mem hh) (Or.inr rfl)) hq
    rwa [inv_smul_smul] at this
  · exact isOrbitLabelled_core fl gk hh (hb _ hh (Or.inl rfl))

end wd

theorem dec_eq {P : Prop} {b : Bool} (h : P ↔ b = true) : decide P = b := by
  by_cases hP : P <;> cases b <;> simp_all
end DeRhamReciprocity.DeRhamPotentialAutomorphy.OrbitLabelInvariance
end
end
