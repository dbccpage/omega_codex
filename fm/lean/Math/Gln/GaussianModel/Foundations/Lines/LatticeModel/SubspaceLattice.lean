import Gln.GaussianModel.Foundations.Lines.LatticeModel.Free.Main
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Subquotients.Main

noncomputable section
namespace GaussianFoundations.Lines
open Galois Function Space
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {F G : Space Ω}

instance [Nontrivial F.Sub] : Nonempty F.I := not_isEmpty_iff.1 fun _ =>
  Sub.nontrivial_iff.1 ‹_› (F.le.antisymm fun z _ => Subsingleton.elim 0 z ▸ zero_mem _)
instance (i) : Nontrivial (![] i : Space Ω).Sub := i.elim0
instance {n} {E : Fin n → Space Ω} [a : Nontrivial F.Sub] [b : ∀ i, Nontrivial (E i).Sub] (i) : Nontrivial (Matrix.vecCons F E i).Sub :=
  i.cases a b

variable {Λ : Type} [Finite Λ] [Nonempty Λ] (E : Λ → Space Ω) [∀ i, Nontrivial (E i).Sub] {S T : Set Λ} {i j : Λ}

def Model.layers : Layers Λ (Ind Ω (∀ i, (E i).I)) where
  bot i := (Place.single (i := i) rfl).put (E i).bot
  top i := (Place.single (i := i) rfl).put (E i).top
  lt i := by simpa only [lt_iff_le_not_ge, Place.placement_le_placement_iff] using (E i).le.lt_of_ne (Sub.nontrivial_iff.1 inferInstance)
  lies_bot _ := Place.lies _ _
  lies_top _ := Place.lies _ _

abbrev Model : Type := (Model.layers E).Sub

namespace Model

structure Chart (S : Set Λ) (F : Space Ω) extends Place (fun i => (E i).I) S F.I where
  bot : toPlace.put F.bot = (layers E).lower S
  top : toPlace.put F.top = (layers E).upper S

variable {E}

namespace Chart
variable (c : Chart E S F) (d : Chart E T G)

theorem within (X : F.Sub) : (layers E).Within S (c.put X.1) :=
  ⟨c.toPlace.lies _, c.bot.ge.trans (c.placement_le_placement_iff.2 X.2.1), (c.placement_le_placement_iff.2 X.2.2).trans c.top.le⟩

def hom : CompleteLatticeHom F.Sub (Model E) where
  toFun X := (layers E).induce (c.put X.1)
  map_sInf' s := by
    rw [sInf_image', sInf_eq_iInf', Sub.val_iInf, map_inf, map_iInf, c.top]; exact (layers E).induce_iInf fun _ => c.within _
  map_sSup' s := by
    have l (X : s) := (c.within X).lies; have u (X : s) := (c.within X).upper
    rw [sSup_image', sSup_eq_iSup', Sub.val_iSup, map_sup, map_iSup, c.bot, (layers E).induce_lower_sup (lies_iSup l) (iSup_le u)]
    exact (layers E).induce_iSup l u

instance : CoeFun (Chart E S F) fun _ => F.Sub → Model E := ⟨fun c => c.hom⟩

theorem apply_eq (X : F.Sub) : c X = (layers E).induce (c.put X.1) := rfl
theorem lies (X : F.Sub) : Lies S (c X) := (layers E).lies_iff.2 ⟨_, c.within X, rfl⟩

theorem exists_eq {Y : Model E} (h : Lies S Y) : ∃ X, c X = Y := by
  obtain ⟨Y, w, rfl⟩ := (layers E).lies_iff.1 h
  obtain ⟨X, rfl⟩ := c.exists_placement_eq w.lies
  exact ⟨⟨X, c.placement_le_placement_iff.1 (c.bot.le.trans w.lower), c.placement_le_placement_iff.1 (w.upper.trans c.top.ge)⟩, rfl⟩

@[simp] theorem excess_eq (X Y : F.Sub) : excess S (c X) (c Y) = X.excess Y :=
  ((layers E).excess_induce (c.within X) (c.within Y)).trans (c.excess_placement ..)
@[simp] theorem rank_eq (X : F.Sub) : rank S (c X) = X.rank := by rw [Sub.rank_eq, ← c.excess_eq, map_bot]
@[simp] theorem corank_eq (X : F.Sub) : excess S ⊤ (c X) = X.corank := by rw [Sub.corank_eq, ← c.excess_eq, map_top]
@[simp] theorem le_iff {X Y : F.Sub} : c X ≤ c Y ↔ X ≤ Y := by
  rw [← Legs.excess_eq_zero (c.lies X) (c.lies Y), excess_eq, Sub.isExcess.eq_zero]
@[simp] theorem inj {X Y : F.Sub} : c X = c Y ↔ X = Y := by simp only [le_antisymm_iff, le_iff]

def tens (h : Disjoint S T) : Chart E (S ∪ T) (F.tens G) where
  toPlace := c.prod d.toPlace h
  bot := by rw [(layers E).lower_union h, ← c.bot, ← c.top, ← d.bot, ← d.top, ← Place.placement_prod_tens _ _ h, ← Place.placement_prod_tens _ _ h, ← map_sup]; rfl
  top := by rw [Layers.upper_union, ← c.top, ← d.top]; exact Place.placement_prod_tens ..

@[simp] theorem tens_tens (h : Disjoint S T) (X : F.Sub) (Y : G.Sub) : c.tens d h (X.tens Y) = c X ⊓ d Y := by
  simp only [apply_eq]
  rw [← (layers E).induce_prod h (c.within X) (d.within Y), ← (c.tens d h).bot, ← Place.placement_prod_tens _ _ h, Sub.val_tens, map_sup]; rfl

def pair (c : Chart E {i} F) (d : Chart E {j} G) (h : i ≠ j) : Chart E {i, j} (F.tens G) := c.tens d (Set.disjoint_singleton.2 h)
@[simp] theorem pair_tens (c : Chart E {i} F) (d : Chart E {j} G) (h : i ≠ j) (X : F.Sub) (Y : G.Sub) :
    c.pair d h (X.tens Y) = c X ⊓ d Y := c.tens_tens d _ X Y
end Chart

variable (E i) in
def leg (h : E i = F) : Chart E {i} F :=
  ⟨.single (congrArg Space.I h), by subst h; exact ((layers E).lower_singleton i).symm, by subst h; exact ((layers E).upper_singleton i).symm⟩

section
variable (π : Equiv.Perm Λ) (h : ∀ i, E (π i) = E i) {i' j' : Λ}

theorem moves_leg (e : π i = i') (a : E i = F) (a' : E i' = F) :
    (leg E i a).Moves π (fun i => congrArg Space.I (h i)) (leg E i' a').toPlace := by
  subst e; exact ⟨Set.image_singleton, fun p => (cast_cast ..).symm, fun s => by simp [leg, Place.single]⟩

theorem Chart.moves_tens {S' T'} {c : Chart E S F} {d : Chart E T G} {c' : Chart E S' F} {d' : Chart E T' G} {h}
    (a : c.Moves π h c'.toPlace) (b : d.Moves π h d'.toPlace) (n n') : (c.tens d n).Moves π h (c'.tens d' n').toPlace := by
  refine ⟨by rw [Set.image_union, a.legs, b.legs], fun p => Prod.ext (a.get p) (b.get p), fun s => ?_⟩
  obtain ⟨s | s, rfl⟩ := halves.surjective s <;> simp [tens, Place.prod, a.sites, b.sites]

variable (E) in
theorem exists_relabel : ∃ e : Relabel Λ (Model E), e.leg = π ∧
    ∀ {S T F} {c : Chart E S F} {d : Chart E T F}, c.Moves π (fun i => congrArg Space.I (h i)) d.toPlace → ∀ X, e.map (c X) = d X := by
  obtain ⟨e, rfl, m⟩ := exists_freeRelabel Ω (I := fun i => (E i).I) π fun i => congrArg Space.I (h i)
  have l i := m (moves_leg e.leg h rfl rfl (h i))
  obtain ⟨e', p, q⟩ := (layers E).exists_relabel e (fun i => (l i _).trans ((leg E _ (h i)).bot.trans (Layers.lower_singleton ..)))
    fun i => (l i _).trans ((leg E _ (h i)).top.trans (Layers.upper_singleton ..))
  exact ⟨e', p, fun k X => (q _).trans (congrArg _ (m k _))⟩

variable (E) in
def relabel : Relabel Λ (Model E) := (exists_relabel E π h).choose
@[simp] theorem leg_relabel : (relabel E π h).leg = π := (exists_relabel E π h).choose_spec.1

theorem relabel_leg (e : π i = i') (a : E i = F) (a' : E i' = F) (X) : (relabel E π h).map (leg E i a X) = leg E i' a' X :=
  (exists_relabel E π h).choose_spec.2 (moves_leg π h e a a') X

theorem relabel_pair (e : π i = i') (e' : π j = j') (a : E i = F) (b : E j = G) (a' : E i' = F) (b' : E j' = G) (n n' X) :
    (relabel E π h).map ((leg E i a).pair (leg E j b) n X) = (leg E i' a').pair (leg E j' b') n' X :=
  (exists_relabel E π h).choose_spec.2 (Chart.moves_tens π (moves_leg π h e a a') (moves_leg π h e' b b') _ _) X
end

section
variable {E' : Λ → Space Ω'} [∀ i, Nontrivial (E' i).Sub] (φ : SitedFieldEmbedding Ω Ω') (h : ∀ i, (E i).map φ = E' i)
variable (E E') in
include h in
theorem exists_extend : ∃ f : Legs.Ext (Model E) (Model E'), (∀ {i F} (a : E i = F) a' X, f (leg E i a X) = leg E' i a' (X.map φ)) ∧
    ∀ {i j F G} (a : E i = F) (b : E j = G) a' b' n X,
      f ((leg E i a).pair (leg E j b) n X) = (leg E' i a').pair (leg E' j b') n (Sub.map₂ φ X) := by
  obtain rfl : (fun i => (E i).map φ) = E' := funext h
  obtain ⟨f, e⟩ := exists_freeExt (fun i => (E i).I) φ
  have p {S J} (c : Place _ S J) (X) := (e (c.put X)).trans (c.map_put φ X)
  obtain ⟨g, q⟩ := (layers E).exists_ext (layers fun i => (E i).map φ) f (fun _ => p ..) fun _ => p ..
  refine ⟨g, fun _ _ X => (q _).trans (congrArg _ ?_), fun _ _ _ _ _ X => (q _).trans (congrArg _ ?_)⟩
  · rw [Sub.val_map]; exact p ..
  · rw [Sub.val_map₂]; exact p ..

variable (E E') in
def extend : Legs.Ext (Model E) (Model E') := (exists_extend E E' φ h).choose

theorem extend_leg (a : E i = F) (X) : extend E E' φ h (leg E i a X) = leg E' i (a ▸ (h i).symm) (X.map φ) :=
  (exists_extend E E' φ h).choose_spec.1 ..
theorem extend_pair (a : E i = F) (b : E j = G) (n X) : extend E E' φ h ((leg E i a).pair (leg E j b) n X) =
    (leg E' i (a ▸ (h i).symm)).pair (leg E' j (b ▸ (h j).symm)) n (Sub.map₂ φ X) := (exists_extend E E' φ h).choose_spec.2 ..

theorem Chart.mem_range {G : Space Ω'} (f : Legs.Ext (Model E) (Model E')) (c : Chart E S F) (d : Chart E' S G) {g : F.Sub → G.Sub}
    (e : ∀ X, f (c X) = d (g X)) {Y} : d Y ∈ Set.range f ↔ ∃ X, g X = Y := by
  refine ⟨fun ⟨Z, z⟩ => ?_, fun ⟨X, x⟩ => ⟨_, x ▸ e X⟩⟩
  obtain ⟨X, rfl⟩ := c.exists_eq (Y := Z) (f.lies_iff.1 (z ▸ d.lies Y))
  exact ⟨X, d.inj.1 ((e X).symm.trans z)⟩

theorem leg_mem_range (a : E i = F) (a' : E' i = F.map φ) {Y} : leg E' i a' Y ∈ Set.range (extend E E' φ h) ↔ ∃ X : F.Sub, X.map φ = Y :=
  Chart.mem_range _ _ _ (extend_leg φ h a)
theorem pair_mem_range (a : E i = F) (b : E j = G) (a' : E' i = F.map φ) (b' : E' j = G.map φ) (n) {Y} :
    (leg E' i a').pair (leg E' j b') n Y ∈ Set.range (extend E E' φ h) ↔ ∃ X, Sub.map₂ φ X = Y := Chart.mem_range _ _ _ (extend_pair φ h a b n)
end

end Model
end GaussianFoundations.Lines
