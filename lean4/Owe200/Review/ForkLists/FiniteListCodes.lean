import ForkQuotientClasses

namespace Owe200.ForkSets.Lists

open ConLeche ConLeche.SetTheory
universe u
variable {V : Type u} [SetTheory V]
noncomputable section

def emptyCode : V := kpair empty empty
def prepend (x xs : V) : V := kpair (vnat 1) (kpair x xs)

def encode : List V → V
  | [] => emptyCode
  | x::xs => prepend x (encode xs)

theorem nil_ne_cons (x t : V) : emptyCode ≠ prepend x t :=
  fun h => vsucc_ne_empty empty (kpair_inj h).1.symm

theorem encode_injective {xs ys : List V} (same : encode xs = encode ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => exact False.elim (nil_ne_cons _ _ same)
  | cons a xs ih => cases ys with
    | nil => exact False.elim (nil_ne_cons _ _ same.symm)
    | cons b ys =>
      have both := kpair_inj (kpair_inj same).2
      rw [both.1,ih both.2]

def AllIn (A : V) (xs : List V) := ∀ x ∈ xs, x ∈ˢ A

theorem all_cons {A x : V} {xs : List V} : AllIn A (x::xs) ↔ x ∈ˢ A ∧ AllIn A xs := by
  simp [AllIn]

/-- A stage contains exactly the codes of words of that length. -/
def stage (A : V) : Nat → V
  | 0 => sing emptyCode
  | k+1 => image (kpair (vnat 1)) (sigmaPairs A (fun _ => stage A k))

theorem mem_stage {A z : V} {n : Nat} :
    z ∈ˢ stage A n ↔ ∃ xs, xs.length = n ∧ AllIn A xs ∧ z = encode xs := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro h
      exact ⟨[],rfl,by simp [AllIn],mem_sing.mp h⟩
    · rintro ⟨xs,len,_,eq⟩
      obtain rfl := List.length_eq_zero_iff.mp len
      exact mem_sing.mpr eq
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨pair,hpair,rfl⟩ := mem_image.mp h
      obtain ⟨a,ha,t,ht,rfl⟩ := mem_sigmaPairs.mp hpair
      obtain ⟨xs,len,all,rfl⟩ := ih.mp ht
      exact ⟨a::xs,congrArg Nat.succ len,all_cons.mpr ⟨ha,all⟩,rfl⟩
    · rintro ⟨xs,len,all,rfl⟩
      cases xs with
      | nil => cases len
      | cons a xs =>
        have members := all_cons.mp all
        have tail := ih.mpr ⟨xs,Nat.succ.inj len,members.2,rfl⟩
        exact mem_image.mpr ⟨_,mem_sigmaPairs.mpr ⟨a,members.1,_,tail,rfl⟩,rfl⟩

private def lengthIndex (z : V) : Nat := open Classical in
  if h : ∃ n, z = vnat n then choose h else 0

private theorem lengthIndex_nat (n : Nat) : lengthIndex (vnat n : V) = n := by
  have h : ∃ k, (vnat n : V) = vnat k := ⟨n,rfl⟩
  rw [lengthIndex,dif_pos h]
  exact (vnat_inj (Classical.choose_spec h)).symm

def words (A : V) : V := sUnion (image (fun z => stage A (lengthIndex z)) omega)

theorem mem_words {A z : V} : z ∈ˢ words A ↔ ∃ xs, AllIn A xs ∧ z = encode xs := by
  constructor
  · intro h
    obtain ⟨s,hs,hz⟩ := mem_sUnion.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    obtain ⟨xs,_,all,e⟩ := mem_stage.mp hz
    exact ⟨xs,all,e⟩
  · rintro ⟨xs,all,rfl⟩
    refine mem_sUnion.mpr ⟨stage A xs.length,?_,mem_stage.mpr ⟨xs,rfl,all,rfl⟩⟩
    exact mem_image.mpr ⟨vnat xs.length,vnat_mem_omega _,congrArg (stage A) (lengthIndex_nat xs.length).symm⟩

private theorem stage_small {n : Nat} {A : V} (small : A ∈ˢ tg (n+1)) (k : Nat) :
    stage A k ∈ˢ tg (n+1) := by
  have c := tg_isTGUniverse (V := V) (Nat.succ_ne_zero n)
  have he := c.empty_mem small
  induction k with
  | zero => exact c.sing_mem small (c.kpair_mem small he he)
  | succ _ ih =>
    have pairs := c.sigmaPairs_mem small fun _ _ => ih
    have tag := c.transitive (omega_mem_tg_succ (V := V) n) (vnat_mem_omega 1)
    exact c.image_mem pairs fun p hp => c.kpair_mem small tag (c.transitive pairs hp)

theorem words_small {n : Nat} {A : V} (small : A ∈ˢ tg (n+1)) : words A ∈ˢ univ (n+1) := by
  have c := tg_isTGUniverse (V := V) (Nat.succ_ne_zero n)
  refine mem_univ_of_tg_strict (c.famUnion_mem (omega_mem_tg_succ n) (fun _ _ => stage_small small _)) (strict_of_kpairs ?_)
  intro z hz
  obtain ⟨xs,_,rfl⟩ := mem_words.mp hz
  cases xs <;> exact ⟨_,_,rfl⟩

/-- The code has a unique list whenever it represents one. -/
def readWord (z : V) : List V := open Classical in
  if h : ∃ xs, encode xs = z then choose h else []

theorem read_encode (xs : List V) : readWord (encode xs) = xs := by
  have h : ∃ ys, encode ys = encode xs := ⟨xs,rfl⟩
  rw [readWord,dif_pos h]
  exact encode_injective (Classical.choose_spec h)

#print axioms encode_injective
#print axioms mem_stage
#print axioms mem_words
#print axioms words_small
#print axioms read_encode

end
end Owe200.ForkSets.Lists
