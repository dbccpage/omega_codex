import Gln.Reciprocity.FontaineMazur.GrowingRank.OrdinarySubspaces
import Gln.Reciprocity.FontaineMazur.LinearSystem.Constants.IndexSummands
import Gln.Reciprocity.FontaineMazur.Model.Points.Defs

noncomputable section

open Filter Topology NumberField IsDedekindDomain MetricLattice Module Finset
open Fintype (card)

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F]

namespace Format

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable (ι) in
structure Placement where
  [group : AddCommGroup ι]
  slot : System.Constants.Slot ι

omit [Fintype ι] in
theorem Placement.nonempty (p : Placement ι) : Nonempty ι := let _ := p.group; ⟨0⟩

instance [Nonempty ι] : Inhabited (Placement ι) := Classical.inhabited_of_nonempty <| by
  obtain ⟨K, -, ⟨e⟩⟩ := Discrete.exists_disjoint_pattern_equiv ι ∅
  let := e.symm.addCommGroup
  exact ⟨⟨(System.Constants.Slot.std K).part ⟨e.symm.addEquiv, e.symm.addEquiv.symm, e.right_inv⟩⟩⟩

def Placement.prod (p : Placement ι) (q : Placement κ) : Placement (ι × κ) :=
  letI := p.group; letI := q.group; ⟨(p.slot.exists_prod q.slot).choose⟩

def points (U : Submodule F (ι → F)) : Submodule (𝓞 F) (ι → 𝓞 F) :=
  (U.restrictScalars (𝓞 F)).comap ((Algebra.linearMap (𝓞 F) F).compLeft ι)

def reduce (𝔭 : HeightOneSpectrum (𝓞 F)) (n : ℕ) (U : Submodule F (ι → F)) : Submodule (𝓞 F) (ι → 𝓞 F) :=
  points U ⊔ 𝔭.asIdeal ^ n • ⊤

def colength {R : Type} [CommRing R] (L : Submodule R (ι → R)) : ℕ := (Module.length R ((ι → R) ⧸ L)).toNat

end

variable {α : ℝ → Type} [∀ h, Fintype (α h)]

def HeightLE (U : ∀ h, Submodule F (α h → F)) (c : ℝ) : Prop := ∀ c' > c, ∀ᶠ h in atTop,
  ∀ X : AdelicModel F, DegAtLeast X (ordinary X.M (U h)) (-(c' * h * card (α h)))

def Moderate (U : ∀ h, Submodule F (α h → F)) : Prop := ∃ c, HeightLE U c

structure IsLimit (E : Bundle Λ) (V : FieldDepths P F) (l : Filter ℝ) (sub : (∀ h, Submodule F (α h → F)) → E.Sub) : Prop where
  nonempty : ∀ h, Nonempty (α h)
  degGE : ∀ {U c}, HeightLE U c → (sub U).DegGE (-c)
  sup : ∀ {U U'}, Moderate U → Moderate U' → sub (U ⊔ U') = sub U ⊔ sub U'
  inf : ∀ {U U'}, Moderate U → Moderate U' → sub (U ⊓ U') = sub U ⊓ sub U'
  tendsto_val : ∀ {U}, Moderate U → Tendsto (fun h => (finrank F (U h) / card (α h) : ℝ)) l (𝓝 (val (sub U)))
  tendsto_colength : ∀ (𝔭) {J : Type} [Fintype J] [Nonempty J] {U : J → _} {d : J → ℝ}, (∀ j, Moderate (U j)) → 0 ≤ d →
    Tendsto (fun h => 𝔭.normalizedLogNorm * colength (⨅ j, reduce 𝔭 ⌊d j * h⌋₊ (U j h)) / (card (α h) * h)) l
      (𝓝 (-val (univ.inf' univ_nonempty fun j => (sub (U j)).red (d j • V 𝔭))))

end Format

open Format in
structure Formats (G : Ground Λ) (V : FieldDepths P F) where
  filter : Ultrafilter ℝ
  le_atTop : ↑filter ≤ (atTop : Filter ℝ)
  sub : ∀ {α : ℝ → Type} [∀ h, Fintype (α h)], (∀ h, Placement (α h)) → (∀ h, Submodule F (α h → F)) → G.Sub
  isLimit : ∀ {α : ℝ → Type} [∀ h, Fintype (α h)] (p : ∀ h, Placement (α h)), IsLimit G.toBundle V filter (sub p)
  sub_left : ∀ {α β : ℝ → Type} [∀ h, Fintype (α h)] [∀ h, Fintype (β h)] (p : ∀ h, Placement (α h))
    (q : ∀ h, Placement (β h)) {U}, Moderate U →
    sub (fun h => (p h).prod (q h)) (fun h => copies (.prodComm ..) (U h)) = G.tensor.left (sub p U)
  sub_right : ∀ {α β : ℝ → Type} [∀ h, Fintype (α h)] [∀ h, Fintype (β h)] (p : ∀ h, Placement (α h))
    (q : ∀ h, Placement (β h)) {U}, Moderate U →
    sub (fun h => (p h).prod (q h)) (fun h => copies (.refl _) (U h)) = G.tensor.right (sub q U)

open Format ValuedModule in
structure Formats.Beside {G : Ground Λ} {V : FieldDepths P F} {X : AdelicModel F} (Φ : Formats G V)
    (R : Model.ReceivesFamilies G.toBundle V X) {α : ℝ → Type} [∀ h, Fintype (α h)] (p : ∀ h, Placement (α h)) where
  Lim : (∀ k : ℕ, X.M.Sub (α (2 ^ k))) → G.Sub → Prop
  left : ∀ {U}, Moderate U → Lim (fun k => ordinary X.M (U (2 ^ k))) (G.tensor.left (Φ.sub p U))
  right : ∀ {S S'}, R.Lim S S' → Lim (fun k => (S k).pow _) (G.tensor.right S')
  sup : ∀ {S S' T T'}, Lim S S' → Lim T T' → Lim (fun k => S k ⊔ T k) (S' ⊔ T')
  inf : ∀ {S S' T T'}, Lim S S' → Lim T T' → Lim (fun k => S k ⊓ T k) (S' ⊓ T')
  tendsto_val : ∀ {S S'}, Lim S S' → Tendsto (fun k => val (S k) / card (α (2 ^ k))) (hyperfilter ℕ) (𝓝 (val S'))
  tendsto_lengthMod : ∀ (𝔭) {S S' T T'} {d : ℝ}, Lim S S' → Lim T T' → 0 ≤ d →
    Tendsto (fun k => 𝔭.normalizedLogNorm * relVal ((X.lattices 𝔭).lattice (S k) ⌊d * 2 ^ k⌋₊)
      ((X.lattices 𝔭).lattice (T k) ⌊d * 2 ^ k⌋₊) / (card (α (2 ^ k)) * 2 ^ k)) (hyperfilter ℕ)
      (𝓝 (lengthMod (d • V 𝔭) S' T'))

end FontaineMazurTheory
