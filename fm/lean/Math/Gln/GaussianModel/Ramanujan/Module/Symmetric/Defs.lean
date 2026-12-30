import Gln.GaussianModel.Ramanujan.Module.Symmetric.DerivedRightAdjoint
import Gln.GaussianModel.Ramanujan.Module.Symmetric.Monad

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Large RamanujanBound.Symmetric
open scoped ENNReal

variable (r : ℕ) [NeZero r] (R : Type) [Ring R] [BigLength R]

def up : (space r).Large R ⥤ (lines r).Large R := derive (space r) (lines r) ((lines r).toSpace.coind R)

instance : (up r R).CommShift ℤ := inferInstanceAs ((derive ..).CommShift ℤ)
instance : (up r R).IsTriangulated := inferInstanceAs (derive ..).IsTriangulated

def upAdj : (lines r).toSpace.push R ⊣ up r R :=
  (deriveAdj (lines r) (space r) ((lines r).toSpace.coindAdj R)).ofNatIsoLeft ((lines r).toSpace.pushIso R).symm

instance : (up r R).IsRightAdjoint := (upAdj r R).isRightAdjoint

instance (ι : Type) : PreservesColimitsOfShape (Discrete ι) (up r R) := preservesSums R ι

def upTwist (n : ℤ) : (space r).twist R n ⋙ up r R ≅ up r R ⋙ (lines r).twist R fun _ => n :=
  ((upAdj r R).comp (twistAdj (space r) R n)).rightAdjointUniq <| ((twistAdj (lines r) R fun _ => n).comp (upAdj r R)).ofNatIsoLeft <|
    (lines r).toSpace.pushTwist R _ _ (funext fun _ => mul_one (-n))

def upDegs {r : ℕ} (e : Fin r → ℤ) : Multiset ℤ := Finset.univ.1.map fun b : Descent e => b.deg

variable {r R} {e : Fin r → ℤ} {E F : (space r).Large R}

omit [NeZero r] in
theorem upDegs_bound (_he : e ∈ Lines.box r 0) {n : ℤ} (h : n ∈ upDegs e) : 0 ≤ n ∧ n ≤ r := by
  obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 h; exact b.mem

theorem hrank_up_eq_sum (f : E ⟶ F) (he : e ∈ Lines.box r 0) (c j : ℤ) {a} (h : ∀ i, c + e i = a i) :
    hrank ((up r R).map f) a j = ∑ b : Descent e, hrank f (c + b.deg) j := by
  obtain rfl : (lines r).toSpace.deg c + e = a := funext fun i => (congrArg (· + e i) (mul_one c)).trans (h i)
  have := hrank_congr ((componentsIso R he).app E) ((componentsIso R he).app F) ((componentsIso R he).hom.naturality f) c j
  rw [← hrank_twist, ← Hom.hrank_push]
  exact this.trans ((hrank_biproduct ..).trans (Finset.sum_congr rfl fun b _ => hrank_twist ..))

theorem hrank_up (f : E ⟶ F) (he : e ∈ Lines.box r 0) (c j : ℤ) :
    hrank ((up r R).map f) (fun i => e i + c) j = ((upDegs e).map fun n => hrank f (c + n) j).sum := by
  rw [hrank_up_eq_sum f he c j fun _ => add_comm .., upDegs, Multiset.map_map]; rfl

theorem cohomologyLength_up (E : (space r).Large R) (he : e ∈ Lines.box r 0) (c j : ℤ) :
    ((up r R).obj E).hl (fun i => e i + c) j = ((upDegs e).map fun n => E.hl (c + n) j).sum := by
  simpa only [CategoryTheory.Functor.map_id, hl] using hrank_up (𝟙 E) he c j

variable (r) in
theorem exists_hrank_up_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] {E F : (space r).Large R} (f : E ⟶ F) (c j : ℤ),
    ∀ a ∈ Lines.box r c, hrank ((up r R).map f) a j ≤ C * ∑ n ∈ .range (r + 1), hrank f (c + n) j := by
  refine ⟨(Lines.box r 0).sup fun e => Fintype.card (Descent e), fun R _ _ E F f c j a h => ?_⟩
  have he : (a · - c) ∈ Lines.box r 0 := Lines.mem_box.2 fun i => by have := Lines.mem_box.1 h i; omega
  rw [hrank_up_eq_sum f he c j fun _ => add_sub_cancel .., ← nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_).trans
    (nsmul_le_nsmul_left zero_le (Finset.le_sup (f := fun e => Fintype.card (Descent e)) he))
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le b.mem.1
  rw [e]; exact Finset.single_le_sum_of_canonicallyOrdered (f := fun n : ℕ => hrank f (c + n) j) (by have := b.mem.2; grind)

variable (r) in
theorem exists_cohomologyLength_up_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : (space r).Large R) (c j : ℤ),
    ∀ a ∈ Lines.box r c, ((up r R).obj E).hl a j ≤ C * ∑ n ∈ .range (r + 1), E.hl (c + n) j :=
  (exists_hrank_up_le r).imp fun _ h R _ _ E => by simpa only [CategoryTheory.Functor.map_id, hl] using h R (𝟙 E)

theorem hrank_up_const (f : E ⟶ F) (c j : ℤ) :
    hrank ((up r R).map f) (fun _ => c) j = ∑ b : Descent (0 : Fin r → ℤ), hrank f (c + b.deg) j :=
  hrank_up_eq_sum f (Lines.mem_box.2 fun _ => .inl rfl) c j fun _ => add_zero c

theorem hrank_le_hrank_up (f : E ⟶ F) (c j : ℤ) : hrank f c j ≤ hrank ((up r R).map f) (fun _ => c) j := by
  rw [hrank_up_const]
  exact .trans (by simp [Descent.one]) (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ Descent.one))

theorem cohomologyLength_le_up (E : (space r).Large R) (c j : ℤ) : E.hl c j ≤ ((up r R).obj E).hl (fun _ => c) j := by
  simpa only [CategoryTheory.Functor.map_id, hl] using hrank_le_hrank_up (𝟙 E) c j

theorem esize_le_esize_up (E : (space r).Large R) : esize E ≤ esize ((up r R).obj E) := by
  obtain t | f := eq_top_or_lt_top (esize ((up r R).obj E))
  · simp [t]
  have l (n : ℕ) (j) : E.hl (n • (space r).h) j ≤ ((up r R).obj E).hl (n • (lines r).h) j := cohomologyLength_le_up E (n • 1) j
  choose N h using fun n : ℕ => exists_degrees f (n • (lines r).h)
  have z (j : ℤ) (k : ((Finset.Iic r).sup N : ℕ) < |j|) (n) (m : n ≤ r) := h n j ((Nat.cast_le.2 (Finset.le_sup (Finset.mem_Iic.2 m))).trans_lt k)
  rw [esize_eq _ z, esize_eq _ fun j k n m => le_zero_iff.1 ((l n j).trans (z j k n m).le)]
  gcongr; exact l ..

variable (r R)

theorem exists_esize_up_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : (space r).Large R),
    esize ((up r R).obj E) ≤ C * esize E := by
  choose C l using (space r).exists_tsum_cohomologyLength_le
  refine ⟨∑ n ∈ .range (r + 1), ∑ b : Descent (0 : Fin r → ℤ), C (n • 1 + b.deg) + 1, fun R _ _ E => ?_⟩
  obtain t | f := eq_top_or_lt_top (esize E)
  · simp [t]
  have e (n : ℕ) (j) : ((up r R).obj E).hl (n • (lines r).h) j = ∑ b : Descent (0 : Fin r → ℤ), E.hl (n • 1 + b.deg) j := by
    rw [hl, ← (up r R).map_id]; exact hrank_up_const (𝟙 E) (n • 1) j
  choose N h using exists_degrees f
  obtain ⟨M, m⟩ := Finite.exists_le fun p : Fin (r + 1) × Descent (0 : Fin r → ℤ) => N (p.1.1 • 1 + p.2.deg)
  rw [esize_eq M fun j k n p => (e n j).trans (Finset.sum_eq_zero fun b _ => h _ j ((Nat.cast_le.2 (m (⟨n, by omega⟩, b))).trans_lt k))]
  push_cast
  simp only [e, add_mul, Finset.sum_mul, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact le_add_right (Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun b _ => l _ R E)

instance : KeepsFin (up r R) := ⟨fun f => (exists_esize_up_le r).elim fun _ h => (h R _).trans_lt (ENNReal.mul_lt_top (by simp) f)⟩

theorem exists_built_up_push : ∃ M : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (B : (lines r).Large R),
    Built (fun X => ∃ (s : Equiv.Perm (Fin r)) (a : Fin r → ℤ), (∀ i, |a i| ≤ M) ∧ X = ((lines r).twist R a).obj (((Lines.perm s).push R).obj B))
      ((up r R).obj (((lines r).toSpace.push R).obj B)) := (exists_near r).imp fun _ h R _ _ => h R

attribute [irreducible] up upAdj upTwist upDegs

end RamanujanBound.Axes
