namespace Reasoning.FiniteGluingExamples

/-- A triangle starts with odd parity on each edge. The two bits of an
    edge-end pair swap labels at that edge's source and target. -/
def edge (a b : Bool) : Bool := (true ^^ a) ^^ b

abbrev Bits := Bool × Bool × Bool

def holonomy (src dst : Bits) : Bool :=
  edge src.1 dst.1 ^^ edge src.2.1 dst.2.1 ^^ edge src.2.2 dst.2.2

def triples : List Bits :=
  [false, true].flatMap fun a => [false, true].flatMap fun b =>
    [false, true].map fun c => (a, b, c)

def rotate (v : Bits) : Bits := (v.2.1, v.2.2, v.1)

theorem relabeling_census :
    (∀ v : Bits, holonomy v (rotate v) = true) ∧
    triples.Nodup ∧ (∀ v : Bits, v ∈ triples) ∧ triples.length = 8 ∧
    (triples.flatMap fun src => triples.map fun dst => holonomy src dst).length = 64 ∧
    (triples.flatMap fun src => triples.map fun dst => holonomy src dst).count false = 32 := by
  simp only [Prod.forall]
  decide

/-- Two sites share their first pole. The other two poles are separate classes. -/
def twoSites (site pole : Bool) : Fin 3 :=
  if !pole then 0 else if site then 2 else 1

theorem two_sites_three_classes :
    (∀ i, twoSites i false ≠ twoSites i true) ∧
    (∀ i p j q, twoSites i p = twoSites j q ↔ (i = j ∧ p = q) ∨ (p = false ∧ q = false)) ∧
    (∀ c : Fin 3, ∃ i p, twoSites i p = c) ∧
    ¬ (∃ a b : Fin 3, ∀ c, c = a ∨ c = b) := by decide

/-- The links A1~B0, B1~C0, C1~A0 form three disjoint pairs. -/
def partner : Fin 3 × Bool → Fin 3 × Bool
  | (i, true)  => (i + 1, false)
  | (i, false) => (i + 2, true)

def triangleClass (p : Fin 3 × Bool) : Fin 3 :=
  if p.2 then p.1 + 1 else p.1

theorem triangle_link_classes :
    (∀ p q, triangleClass p = triangleClass q ↔ p = q ∨ partner p = q) ∧
    (∀ i, triangleClass (i, false) ≠ triangleClass (i, true)) := by
  simp only [Prod.forall]
  decide

theorem no_complementary_readout :
    ¬ ∃ color : Fin 3 → Bool, ∀ i, color (triangleClass (i, false)) ≠
      color (triangleClass (i, true)) := by
  rintro ⟨color, h⟩
  have hab : color 0 ≠ color 1 := h 0
  have hbc : color 1 ≠ color 2 := h 1
  have hca : color 2 ≠ color 0 := h 2
  have noOdd : ∀ a b c : Bool, a ≠ b → b ≠ c → c ≠ a → False := by decide
  exact noOdd _ _ _ hab hbc hca

end Reasoning.FiniteGluingExamples
