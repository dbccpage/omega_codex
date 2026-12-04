/-! Every map from three points is a triple of values. The section supplies one representative of each of two reports. -/
namespace Reasoning.QuotientCensus

inductive Point | a | b | c deriving DecidableEq, Repr
open Point

structure Triple (α : Type) where
  first : α
  second : α
  third : α
  deriving DecidableEq, Repr

def Triple.atPoint (t : Triple α) : Point → α
  | a => t.first | b => t.second | c => t.third

def points := [a,b,c]
def bits := [false,true]

def triples (values : List α) : List (Triple α) :=
  values.flatMap fun x => values.flatMap fun y => values.map fun z => ⟨x,y,z⟩

theorem triples_complete (values : List α) (covers : ∀ x, x ∈ values) (t : Triple α) :
    t ∈ triples values := by
  cases t with
  | mk x y z => exact List.mem_flatMap.mpr ⟨x, covers x, List.mem_flatMap.mpr ⟨y, covers y,
      List.mem_map.mpr ⟨z,covers z,rfl⟩⟩⟩

theorem tables_represent_all_maps (f : Point → α) :
    (Triple.mk (f a) (f b) (f c)).atPoint = f := by funext i; cases i <;> rfl

abbrev Report := Triple Bool
abbrev Update := Triple Point

structure SectionChoice where
  report : Report
  atFalse : Point
  atTrue : Point
  deriving DecidableEq

def SectionChoice.pick (s : SectionChoice) (b : Bool) := if b then s.atTrue else s.atFalse

def sections : List SectionChoice :=
  (triples bits).flatMap fun p => points.flatMap fun x =>
    (points.filter fun y => !p.atPoint x && p.atPoint y).map fun y => ⟨p,x,y⟩

def factors (p : Report) (f : Update) (atFalse atTrue : Bool) : Bool :=
  points.all fun x => p.atPoint (f.atPoint x) == (if p.atPoint x then atTrue else atFalse)

def decoderCount (p : Report) (f : Update) : Nat :=
  ((bits.flatMap fun x => bits.map fun y => factors p f x y).filter id).length

def closed (p : Report) (f : Update) : Bool :=
  points.all fun x => points.all fun y =>
    p.atPoint x != p.atPoint y || p.atPoint (f.atPoint x) == p.atPoint (f.atPoint y)

def sectionCriterion (s : SectionChoice) (f : Update) : Bool :=
  let p := s.report.atPoint
  points.all fun x => p (f.atPoint x) == p (f.atPoint (s.pick (p x)))

def commutes (s : SectionChoice) (f : Update) : Bool :=
  let reconstruct := fun x => s.pick (s.report.atPoint x)
  points.all fun x => reconstruct (f.atPoint x) == f.atPoint (reconstruct x)

def cases3to2 := sections.flatMap fun s => (triples points).map fun f => (s,f)

private theorem points_complete (x : Point) : x ∈ points := by cases x <;> decide
private theorem bits_complete (x : Bool) : x ∈ bits := by cases x <;> decide

theorem cases_complete (p : Report) (x y : Point) (f : Update)
    (hx : p.atPoint x = false) (hy : p.atPoint y = true) :
    (⟨p,x,y⟩,f) ∈ cases3to2 := by
  have hs : (⟨p,x,y⟩ : SectionChoice) ∈ sections := by
    apply List.mem_flatMap.mpr
    refine ⟨p, triples_complete bits bits_complete p, List.mem_flatMap.mpr ⟨x, points_complete x, ?_⟩⟩
    exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨points_complete y, by simp [hx,hy]⟩, rfl⟩
  exact List.mem_flatMap.mpr ⟨_,hs,List.mem_map.mpr ⟨f,triples_complete points points_complete f,rfl⟩⟩

set_option maxRecDepth 4096 in
theorem cases_without_duplicates : cases3to2.Nodup := by decide +kernel

theorem exhaustive_counts :
    sections.length = 12 ∧ (triples points).length = 27 ∧ cases3to2.length = 324 ∧
    (sections.all fun s => ((triples points).filter (closed s.report)).length == 15) = true ∧
    (cases3to2.filter fun (s,f) => closed s.report f).length = 180 ∧
    (cases3to2.filter fun (s,f) => !closed s.report f).length = 144 := by decide +kernel

theorem all_closure_criteria :
    (cases3to2.all fun (s,f) =>
      let count := decoderCount s.report f
      count ≤ 1 && ((count == 1) == closed s.report f) && (closed s.report f == sectionCriterion s f)) = true := by
  decide +kernel

theorem reconstruction_commutation_counts :
    (cases3to2.filter fun (s,f) => commutes s f).length = 72 ∧
    (cases3to2.filter fun (s,f) => closed s.report f && !commutes s f).length = 108 ∧
    (cases3to2.all fun (s,f) => !commutes s f || closed s.report f) = true := by decide +kernel

theorem permutation_can_fail_closure :
    let p : Report := ⟨false,false,true⟩
    let f : Update := ⟨a,c,b⟩
    (∀ x, f.atPoint (f.atPoint x) = x) ∧ closed p f = false := by
  refine ⟨?_,by decide +kernel⟩
  intro x; cases x <;> rfl

theorem idempotence_without_section :
    let p := @id Bool
    let f := @id Bool
    let s := fun _ : Bool => false
    let r := fun x => s (p x)
    (∀ x, r (r x) = r x) ∧ (∀ x, p (f x) = f (p x)) ∧
      s true ≠ true ∧ p (f true) ≠ p (f (r true)) := by decide +kernel

end Reasoning.QuotientCensus
