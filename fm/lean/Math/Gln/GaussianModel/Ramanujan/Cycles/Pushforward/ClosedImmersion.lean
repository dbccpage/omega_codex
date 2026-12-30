import Gln.GaussianModel.Ramanujan.Variety.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Points.Support

noncomputable section
namespace RamanujanBound.Variety
open Function
variable {k : Type} [CommRing k] {X Y W : Variety k}

class Map.Onto (f : Map Y X) : Prop extends f.Linear where
  deg_bijective : Bijective f.deg
  surjective : Surjective f.ring
  le_irr : X.irr.map f.ring ≤ Y.irr.radical

instance : (Map.id X).Onto := ⟨bijective_id, surjective_id, by simpa using Ideal.le_radical⟩
instance (I : Ideal X.A) [X.Homog I] : (X.cutMap I).Onto := ⟨bijective_id, Ideal.Quotient.mk_surjective, Ideal.le_radical⟩

instance (f : Map Y X) (g : Map W Y) [a : f.Onto] [b : g.Onto] : (f.comp g).Onto where
  deg_bijective := b.deg_bijective.comp a.deg_bijective
  surjective := b.surjective.comp a.surjective
  le_irr := by
    rw [Map.comp_ring, ← Ideal.map_map]
    exact (Ideal.map_mono a.le_irr).trans ((Ideal.map_radical_le _).trans (Ideal.radical_le_radical_iff.2 b.le_irr))

namespace Map.Onto
variable (f : Map Y X) [h : f.Onto] {x : X.Point} {y z : Y.Point} {g : X.G}

theorem proj_ring (g : X.G) (a : X.A) : Y.O.proj (f.deg g) (f.ring a) = f.ring (X.O.proj g a) :=
  X.O.proj_comm Y.O f.ring h.deg_bijective.1 (fun _ _ => f.map_mem) g a

instance homog_comap (J : Ideal Y.A) [Y.Homog J] : X.Homog (J.comap f.ring) :=
  .of_mod <| X.O.homog_of_proj fun g a ha => by
    rw [Ideal.mem_comap, ← proj_ring]
    exact Y.O.proj_mem_of_mem (S := J) ha _

instance homog_ker : X.Homog (RingHom.ker f.ring) := homog_comap f ⊥

theorem exists_mem {b : Y.A} (hb : b ∈ Y.deg (f.deg g)) : ∃ a ∈ X.deg g, f.ring a = b := by
  obtain ⟨a, rfl⟩ := h.surjective b
  exact ⟨_, X.O.proj_mem g a, by rw [← proj_ring, Y.O.proj_of_mem hb]⟩

theorem form_surjective : Surjective f.form := by
  rintro ⟨g, b, hb⟩
  obtain ⟨g, rfl⟩ := h.deg_bijective.2 g
  obtain ⟨a, ha, rfl⟩ := exists_mem f hb
  exact ⟨⟨g, a, ha⟩, rfl⟩

theorem ideal_pt (y : Y.Point) : (f.pt y).ideal = y.ideal.comap f.ring := core_eq

theorem mem_pt {a : X.A} : a ∈ (f.pt y).ideal ↔ f.ring a ∈ y.ideal := by rw [ideal_pt]; rfl

theorem map_pt (y : Y.Point) : (f.pt y).ideal.map f.ring = y.ideal := by rw [ideal_pt, Ideal.map_comap_of_surjective _ h.surjective]

@[simp] theorem pt_le_pt : f.pt y ≤ f.pt z ↔ y ≤ z := by
  simp only [Point.le_def, ideal_pt, Ideal.comap_le_comap_iff_of_surjective _ h.surjective]

theorem pt_injective : Injective f.pt := fun _ _ e => le_antisymm ((pt_le_pt f).1 e.le) ((pt_le_pt f).1 e.ge)

theorem ker_le (y : Y.Point) : RingHom.ker f.ring ≤ (f.pt y).ideal := ideal_pt f y ▸ Ideal.ker_le_comap _

theorem exists_pt (l : RingHom.ker f.ring ≤ x.ideal) : ∃ y, f.pt y = x := by
  have p := Ideal.map_isPrime_of_surjective h.surjective l
  have e : (x.ideal.map f.ring).comap f.ring = x.ideal := by rw [Ideal.comap_map_of_surjective' _ h.surjective, sup_eq_left.2 l]
  exact ⟨⟨x.ideal.map f.ring, fun i => x.relevant (e ▸ Ideal.le_comap_of_map_le (h.le_irr.trans (p.radical_le_iff.2 i)))⟩,
    Point.ext ((ideal_pt f _).trans e)⟩

theorem range_pt : Set.range f.pt = X.zeros (RingHom.ker f.ring) := (Set.range_subset_iff.2 (ker_le f)).antisymm fun _ => exists_pt f

theorem exists_of_le (l : f.pt y ≤ x) : ∃ z, y ≤ z ∧ f.pt z = x := by
  obtain ⟨z, rfl⟩ := exists_pt f ((ker_le f y).trans l)
  exact ⟨z, (pt_le_pt f).1 l, rfl⟩

@[simp] theorem pt_lt_pt : f.pt y < f.pt z ↔ y < z := by simp only [lt_iff_le_not_ge, pt_le_pt]

@[simp] theorem dim_pt (y : Y.Point) : (f.pt y).dim = y.dim := by
  refine congrArg ENat.toNat (Order.coheight_eq_of_strictMono f.pt (fun _ _ => (pt_lt_pt f).2) (fun y x l => ?_) y).symm
  obtain ⟨z, -, rfl⟩ := exists_of_le f l.le
  exact ⟨z, (pt_lt_pt f).1 l, rfl⟩

@[simp] theorem isMax_pt : IsMax (f.pt y) ↔ IsMax y := by
  refine ⟨fun m z l => (pt_le_pt f).1 (m (f.pt_mono l)), fun m x l => ?_⟩
  obtain ⟨z, l', rfl⟩ := exists_of_le f l
  exact f.pt_mono (m l')

end Map.Onto
end RamanujanBound.Variety
