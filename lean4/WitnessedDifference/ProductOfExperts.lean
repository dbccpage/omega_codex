import WitnessedDifference.ConstructiveOrderedField
import WitnessedDifference.ConstructiveRationalHost

/-! F4 finite common-support normalization and the declared Gibbs product law.
No real exponential is constructed. Nonnegative expert scores need not be <=1.
Lists retain occurrence multiplicity; a declared finite candidate set is any
nonrepeating instance. The mathematical empty product is one; the source API
separately rejects empty expert vectors. -/
namespace WitnessedDifference.ProductOfExperts
open Lean.Grind Std ConstructiveOrderedField
universe u v
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
attribute [local instance] Semiring.natCast Ring.intCast
set_option linter.unusedSectionVars false

def product : List R → R | [] => 1 | x::xs => x*product xs
def total : List R → R | [] => 0 | x::xs => x+total xs
def Nonnegative (xs : List R) : Prop := ∀ x, x∈xs → 0≤x
def masses (rows : List (List R)) : List R := rows.map product
def denominator (rows : List (List R)) : R := total (masses rows)
def CommonSupport (rows : List (List R)) : Prop := ∃ r, r∈rows ∧ ∀ x, x∈r → 0<x
def normalize (rows : List (List R)) : Option (List R) :=
  if 0<denominator rows then some ((masses rows).map (fun x => x/denominator rows)) else none

theorem product_nonnegative (xs : List R) (h : Nonnegative xs) : 0≤product xs := by
  induction xs with
  | nil => exact Preorder.le_of_lt OrderedRing.zero_lt_one
  | cons x xs ih =>
    exact mul_nonneg (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem product_zero_iff (xs : List R) : product xs=0 ↔ ∃ x, x∈xs ∧ x=0 := by
  induction xs with
  | nil =>
    constructor
    · intro h; exact False.elim ((Field.zero_ne_one (α:=R)) h.symm)
    · rintro ⟨x,hx,_⟩; cases hx
  | cons x xs ih =>
    constructor
    · intro hz
      by_cases hx : x=0
      · exact ⟨x,by simp,hx⟩
      · have he := congrArg (fun y => x⁻¹*y) hz
        change x⁻¹*(x*product xs)=x⁻¹*0 at he
        rw [← Semiring.mul_assoc,Field.inv_mul_cancel hx,Semiring.one_mul,Semiring.mul_zero] at he
        obtain ⟨y,hy,hy0⟩ := ih.mp he
        exact ⟨y,List.mem_cons_of_mem x hy,hy0⟩
    · rintro ⟨y,hy,hy0⟩
      rcases List.mem_cons.mp hy with he|hm
      · have hx0 : x=0 := he.symm.trans hy0
        rw [product,hx0,Semiring.zero_mul]
      · rw [product,ih.mpr ⟨y,hm,hy0⟩,Semiring.mul_zero]

theorem product_positive_iff (xs : List R) (h : Nonnegative xs) :
    0<product xs ↔ ∀ x, x∈xs → 0<x := by
  constructor
  · intro hp x hx
    apply ConstructiveOrderedField.lt_of_le_of_ne (h x hx)
    intro hz
    have he := (product_zero_iff xs).mpr ⟨x,hx,hz.symm⟩
    rw [he] at hp
    exact (Preorder.lt_irrefl 0) hp
  · intro hp
    induction xs with
    | nil => exact OrderedRing.zero_lt_one
    | cons x xs ih =>
      exact OrderedRing.mul_pos (hp x (by simp))
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)) (fun y hy => hp y (List.mem_cons_of_mem x hy)))

theorem total_nonnegative (xs : List R) (h : Nonnegative xs) : 0≤total xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    have hs := OrderedAdd.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
    simpa only [total,AddCommMonoid.zero_add] using hs

theorem member_le_total (xs : List R) (h : Nonnegative xs) (x : R) (hx : x∈xs) : x≤total xs := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    have ht := total_nonnegative xs (fun y hy => h y (List.mem_cons_of_mem a hy))
    rcases List.mem_cons.mp hx with he|hm
    · subst x
      simpa only [total,Semiring.add_zero] using OrderedAdd.add_le_right a ht
    · have hh := ih (fun y hy => h y (List.mem_cons_of_mem a hy)) hm
      have he := OrderedAdd.add_le_left (h a (by simp)) (total xs)
      exact le_trans hh (by simpa only [total,AddCommMonoid.zero_add] using he)

theorem total_positive_iff (xs : List R) (h : Nonnegative xs) :
    0<total xs ↔ ∃ x, x∈xs ∧ 0<x := by
  constructor
  · intro hp
    induction xs with
    | nil => exact False.elim ((Preorder.lt_irrefl 0) hp)
    | cons x xs ih =>
      by_cases hx : 0<x
      · exact ⟨x,by simp,hx⟩
      · have he : x=0 := le_antisymm (le_of_not_lt hx) (h x (by simp))
        simp only [total,he,AddCommMonoid.zero_add] at hp
        obtain ⟨y,hy,hyp⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy)) hp
        exact ⟨y,List.mem_cons_of_mem x hy,hyp⟩
  · rintro ⟨x,hx,hp⟩
    exact Preorder.lt_of_lt_of_le hp (member_le_total xs h x hx)

theorem masses_nonnegative (rows : List (List R)) (h : ∀ r, r∈rows → Nonnegative r) :
    Nonnegative (masses rows) := by
  intro x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  exact product_nonnegative r (h r hr)

theorem denominator_positive_iff (rows : List (List R)) (h : ∀ r, r∈rows → Nonnegative r) :
    0<denominator rows ↔ CommonSupport rows := by
  rw [denominator,total_positive_iff _ (masses_nonnegative rows h)]
  constructor
  · rintro ⟨x,hx,hp⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact ⟨r,hr,(product_positive_iff r (h r hr)).mp hp⟩
  · rintro ⟨r,hr,hp⟩
    exact ⟨product r,List.mem_map.mpr ⟨r,hr,rfl⟩,(product_positive_iff r (h r hr)).mpr hp⟩

theorem denominator_zero_iff (rows : List (List R)) (h : ∀ r, r∈rows → Nonnegative r) :
    denominator rows=0 ↔ ¬CommonSupport rows := by
  constructor
  · intro hz hp
    have hh := (denominator_positive_iff rows h).mpr hp
    rw [hz] at hh
    exact (Preorder.lt_irrefl 0) hh
  · intro hn
    have hp : ¬0<denominator rows := fun hp => hn ((denominator_positive_iff rows h).mp hp)
    exact le_antisymm (le_of_not_lt hp) (total_nonnegative _ (masses_nonnegative rows h))

theorem total_div (xs : List R) (z : R) : total (xs.map (fun x => x/z))=total xs/z := by
  induction xs with
  | nil => simp only [List.map,total,Field.div_eq_mul_inv,Semiring.zero_mul]
  | cons x xs ih => simp only [List.map,total]; rw [ih,quotient_add]

theorem normalized_total (rows : List (List R)) (hz : 0<denominator rows) :
    total ((masses rows).map (fun x => x/denominator rows))=1 := by
  rw [total_div]
  rw [Field.div_eq_mul_inv]
  change denominator rows*(denominator rows)⁻¹=1
  exact Field.mul_inv_cancel (Preorder.ne_of_gt hz)

theorem normalized_nonnegative (rows : List (List R)) (h : ∀ r, r∈rows → Nonnegative r)
    (hz : 0<denominator rows) (r : List R) (hr : r∈rows) : 0≤product r/denominator rows := by
  rw [Field.div_eq_mul_inv]
  exact mul_nonneg (product_nonnegative r (h r hr)) (Preorder.le_of_lt (inv_pos hz))

theorem normalized_le_one (rows : List (List R)) (h : ∀ r, r∈rows → Nonnegative r)
    (hz : 0<denominator rows) (r : List R) (hr : r∈rows) : product r/denominator rows≤1 := by
  have hm := member_le_total (masses rows) (masses_nonnegative rows h) (product r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have ht := mul_le_right hm (Preorder.le_of_lt (inv_pos hz))
  change product r*(denominator rows)⁻¹ ≤ denominator rows*(denominator rows)⁻¹ at ht
  rw [Field.mul_inv_cancel (Preorder.ne_of_gt hz)] at ht
  simpa only [Field.div_eq_mul_inv] using ht

theorem normalized_hard_veto (rows : List (List R)) (_hz : 0<denominator rows)
    (r : List R) (_hr : r∈rows) (x : R) (hx : x∈r) (hx0 : x=0) :
    product r/denominator rows=0 := by
  rw [(product_zero_iff r).mpr ⟨x,hx,hx0⟩,Field.div_eq_mul_inv,Semiring.zero_mul]

theorem normalize_none_iff (rows : List (List R)) (h : ∀ r, r∈rows → Nonnegative r) :
    normalize rows=none ↔ ¬CommonSupport rows := by
  unfold normalize
  by_cases hp : 0<denominator rows
  · rw [if_pos hp]
    constructor
    · intro hn; cases hn
    · intro hn; exact False.elim (hn ((denominator_positive_iff rows h).mp hp))
  · rw [if_neg hp]
    constructor
    · intro _ hs; exact hp ((denominator_positive_iff rows h).mpr hs)
    · intro _; rfl

/-- Supplied Gibbs law for w(J)=exp(-J), with no exponential construction hidden. -/
structure GibbsWeight (E : Type v) (R : Type u) [Zero E] [Add E] [Zero R] [One R] [Mul R] [LT R] where
  weight : E → R
  weight_zero : weight 0=1
  weight_add : ∀ a b, weight (a+b)=weight a*weight b
  positive : ∀ a, 0<weight a

def energySum {E : Type v} [Zero E] [Add E] : List E → E
  | [] => 0 | x::xs => x+energySum xs

theorem gibbs_product {E : Type v} [Zero E] [Add E] (g : GibbsWeight E R) (es : List (R×E)) :
    product (es.map (fun e => e.1*g.weight e.2)) =
      product (es.map Prod.fst)*g.weight (energySum (es.map Prod.snd)) := by
  induction es with
  | nil => simp only [List.map,product,energySum,g.weight_zero,Semiring.mul_one]
  | cons e es ih =>
    simp only [List.map,product,energySum,g.weight_add]
    rw [ih]
    ac_rfl

theorem gibbs_positive {E : Type v} [Zero E] [Add E] (g : GibbsWeight E R)
    (es : List (R×E)) (h : ∀ e, e∈es → 0<e.1) :
    0<product (es.map (fun e => e.1*g.weight e.2)) := by
  have hp : ∀ x, x∈es.map (fun e => e.1*g.weight e.2) → 0<x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact OrderedRing.mul_pos (h e he) (g.positive e.2)
  exact (product_positive_iff _ (fun x hx => Preorder.le_of_lt (hp x hx))).mpr hp


theorem total_scaled (xs : List R) (a : R) : total (xs.map (fun x => a*x))=a*total xs := by
  induction xs with
  | nil => simp only [List.map,total,Semiring.mul_zero]
  | cons x xs ih => simp only [List.map,total]; rw [ih,Semiring.left_distrib]

theorem cancel_right_nonzero {x y a : R} (ha : a≠0) (h : x*a=y*a) : x=y := by
  have he := congrArg (fun z => z*a⁻¹) h
  simpa only [Semiring.mul_assoc,Field.mul_inv_cancel ha,Semiring.mul_one] using he

theorem scaled_ratio (a x z : R) (ha : 0<a) (hz : 0<z) : (a*x)/(a*z)=x/z := by
  apply cancel_right_nonzero (Preorder.ne_of_gt (OrderedRing.mul_pos ha hz))
  rw [Field.div_mul_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos ha hz))]
  rw [Field.div_eq_mul_inv]
  calc
    a*x = a*(x*(z⁻¹*z)) := by rw [Field.inv_mul_cancel (Preorder.ne_of_gt hz),Semiring.mul_one]
    _ = (x*z⁻¹)*(a*z) := by ac_rfl

theorem normalize_success (rows : List (List R)) (hz : 0<denominator rows) :
    normalize rows=some ((masses rows).map (fun x => x/denominator rows)) := by
  unfold normalize
  rw [if_pos hz]

/-- The coefficients are the same for every candidate, as required by proportionality. -/
theorem gibbs_common_scale {E : Type v} [Zero E] [Add E] {I X : Type}
    (g : GibbsWeight E R) (experts : List I) (coeff : I→R) (energy : X→I→E) (x : X) :
    product (experts.map (fun e => coeff e*g.weight (energy x e))) =
      product (experts.map coeff)*g.weight (energySum (experts.map (energy x))) := by
  have hh := gibbs_product g (experts.map (fun e => (coeff e,energy x e)))
  simpa only [List.map_map,Function.comp_def] using hh

theorem gibbs_normalized_energy {E : Type v} [Zero E] [Add E] {I X : Type}
    (g : GibbsWeight E R) (experts : List I) (coeff : I→R) (energy : X→I→E)
    (candidates : List X) (hc : ∃ x, x∈candidates) (hk : ∀ e, e∈experts → 0<coeff e) (x : X) :
    let w := fun y => g.weight (energySum (experts.map (energy y)))
    product (experts.map (fun e => coeff e*g.weight (energy x e))) /
      total (candidates.map (fun y => product (experts.map (fun e => coeff e*g.weight (energy y e))))) =
      w x / total (candidates.map w) := by
  dsimp only
  let K := product (experts.map coeff)
  let w := fun y => g.weight (energySum (experts.map (energy y)))
  have hkp : 0<K := by
    have hp : ∀ a, a∈experts.map coeff → 0<a := by
      intro a ha; obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha; exact hk e he
    exact (product_positive_iff _ (fun a ha => Preorder.le_of_lt (hp a ha))).mpr hp
  have hz : 0<total (candidates.map w) := by
    apply (total_positive_iff _ ?_).mpr
    · obtain ⟨y,hy⟩ := hc
      exact ⟨w y,List.mem_map.mpr ⟨y,hy,rfl⟩,g.positive _⟩
    · intro a ha; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
      exact Preorder.le_of_lt (g.positive _)
  have he : candidates.map (fun y => product (experts.map (fun e => coeff e*g.weight (energy y e)))) =
      (candidates.map w).map (fun a => K*a) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro y _
    exact gibbs_common_scale g experts coeff energy y
  rw [he,total_scaled,gibbs_common_scale]
  exact scaled_ratio K (w x) (total (candidates.map w)) hkp hz

open FiniteHermitianization ConstructiveRationalHost

def sourceFixture : List (List Q) := [[4/5,1/2],[1/5,1/2]]
def sourceVeto : List (List Q) := [[3/5,2/5],[9/10,0],[3/10,4/5]]
def disjoint : List (List Q) := [[1,0],[0,1]]

theorem source_fixture_normalized : normalize sourceFixture=some [4/5,1/5] := by decide
theorem source_veto_normalized : normalize sourceVeto=some [1/2,0,1/2] := by decide
theorem disjoint_support_refused : normalize disjoint=none := by decide
theorem empty_candidates_refused : normalize ([] : List (List Q))=none := by decide
theorem mathematical_empty_expert_convention : normalize ([[],[]] : List (List Q))=some [1/2,1/2] := by decide
theorem negative_scores_need_admission :
    denominator ([[-1,-1]] : List (List Q))>0 ∧ ¬CommonSupport ([[-1,-1]] : List (List Q)) := by
  constructor
  · decide
  · rintro ⟨r,hr,hp⟩
    have he : r=[(-1:Q),-1] := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hr
    subst r
    have hh := hp (-1) (by simp)
    exact (by decide : ¬(0:Q)<(-1)) hh


theorem dyadic_add (m n : Nat) : npow ((1:Q)/2) (m+n)=npow ((1:Q)/2) m*npow ((1:Q)/2) n := by
  induction n with
  | zero => simp only [Nat.add_zero,npow,Q.mul_one]
  | succ n ih =>
    change npow ((1:Q)/2) (m+n)*((1:Q)/2) = npow ((1:Q)/2) m*(npow ((1:Q)/2) n*((1:Q)/2))
    rw [ih,Q.mul_assoc]
theorem dyadic_positive (n : Nat) : (0:Q)<npow ((1:Q)/2) n := by
  induction n with
  | zero => decide
  | succ n ih => exact OrderedRing.mul_pos ih (by decide)
def dyadic : GibbsWeight Nat Q where
  weight := npow ((1:Q)/2)
  weight_zero := rfl
  weight_add := dyadic_add
  positive := dyadic_positive

theorem dyadic_energy_fixture :
    product ([((3:Q),2),((5:Q),3)].map (fun e => e.1*dyadic.weight e.2)) = (15:Q)/32 := by decide

end WitnessedDifference.ProductOfExperts
