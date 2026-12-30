import Gln.GaussianModel.Foundations.Lines.LatticeModel.Free.Legs

noncomputable section
namespace GaussianFoundations.Lines.Model
open Galois Function
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {Λ J K : Type} {I : Λ → Type} {S T : Set Λ} {i : Λ}

section
variable (π : Equiv.Perm Λ) (h : ∀ i, I (π i) = I i)

def permute : Equiv.Perm (∀ i, I i) := (Equiv.piCongrLeft I π).symm.trans (.piCongrRight fun i => .cast (h i))

theorem permute_apply (p : ∀ i, I i) : permute π h p = fun i => cast (h i) (p (π i)) := by ext; simp [permute]

def Coords.move (c : Coords I S J) : Coords I (π '' S) J :=
  ⟨c.get ∘ permute π h, c.surjective.comp (permute π h).surjective, by
    simp only [comp, c.eq_iff, permute_apply, cast_inj, Set.forall_mem_image, implies_true]⟩

theorem Coords.pull_permute (c : Coords I S J) (d : Coords I T J) (e : π '' S = T) (g : ∀ p, d.get p = c.get (permute π h p)) (X : Ind Ω J) :
    (c.lift X).pull (permute π h) = d.lift X := by
  subst e
  simp only [lift, Ind.pull_pull, comp_def, g]
  refine pull_cross_congr X _ fun p q => ?_
  simp only [funext_iff, Subtype.forall, permute_apply, cast_inj]
  exact π.forall_congr fun i => by simp
end

variable [Finite Λ] [Nonempty Λ]

structure Place (I : Λ → Type) (S : Set Λ) (J : Type) extends Coords I S J where
  sites : Site ↪ Site
  range : Set.range sites = sitesOf S

def Place.put (c : Place I S J) : CompleteLatticeHom (Ind Ω J) (Ind Ω (∀ i, I i)) where
  toFun X := c.lift (X.shift c.sites)
  map_sInf' s := by rw [sInf_image, sInf_eq_iInf]; simp only [Ind.map_iInf, Coords.lift_iInf]
  map_sSup' s := by rw [sSup_image, sSup_eq_iSup]; simp only [Ind.map_iSup, Coords.lift_iSup]

theorem Place.placement_apply (c : Place I S J) (X : Ind Ω J) : c.put X = c.lift (X.shift c.sites) := rfl

theorem Place.map_put (c : Place I S J) (j : SitedFieldEmbedding Ω Ω') (X : Ind Ω J) : (c.put X).map j.toEmb = c.put (X.map j.toEmb) := by
  rw [placement_apply, Coords.map_lift, Ind.map_shift, placement_apply]

def Place.prod (c : Place I S J) (d : Place I T K) (h : Disjoint S T) : Place I (S ∪ T) (J × K) where
  get p := (c.get p, d.get p)
  surjective := (c.toCoords.prod d.toCoords h).surjective
  eq_iff := (c.toCoords.prod d.toCoords h).eq_iff
  sites := ⟨fun s => (halves.symm s).elim c.sites d.sites, (c.sites.injective.sumElim d.sites.injective fun a b =>
    (disjoint_sitesOf h).ne_of_mem (c.range ▸ ⟨a, rfl⟩) (d.range ▸ ⟨b, rfl⟩)).comp halves.symm.injective⟩
  range := (halves.symm.surjective.range_comp (Sum.elim c.sites d.sites)).trans (by rw [Set.Sum.elim_range, c.range, d.range]; rfl)

theorem Place.placement_prod_tens (c : Place I S J) (d : Place I T K) (h : Disjoint S T) (X : Ind Ω J) (Y : Ind Ω K) :
    (c.prod d h).put (X.tens Y) = c.put X ⊓ d.put Y := by
  have a : leftHalf.trans (c.prod d h).sites = c.sites := by ext; simp [prod, leftHalf]
  have b : rightHalf.trans (c.prod d h).sites = d.sites := by ext; simp [prod, rightHalf]
  rw [placement_apply c, placement_apply d, ← c.lift_cross _ _ h, ← a, ← b, ← Ind.shift_shift, ← Ind.shift_shift, ← Ind.map_cross]; rfl

variable [∀ i, Nonempty (I i)]

def Place.single (h : I i = J) : Place I {i} J where
  get p := cast h (p i)
  surjective := (cast_bijective h).2.comp (surjective_eval i)
  eq_iff := by simp
  sites := ⟨fun s => blocks Λ (i, s), (blocks Λ).injective.comp (Prod.mk_right_injective i)⟩
  range := Set.ext ((blocks Λ).surjective.forall.2 fun ⟨k, s⟩ => by simp [sitesOf, eq_comm])

namespace Place
variable (c : Place I S J)

theorem lies (X : Ind Ω J) : Lies S (c.put X) := c.lies_lift.2 (c.range ▸ X.on_shift _)

theorem exists_placement_eq {Y : Ind Ω (∀ i, I i)} (h : Lies S Y) : ∃ X, c.put X = Y := by
  obtain ⟨Y, o, rfl⟩ := c.exists_lift h
  exact (Ind.SupportedOnSites₂.exists_shift (c.range ▸ o)).imp fun _ => congrArg c.lift

theorem excess_placement (X Y : Ind Ω J) : excess S (c.put X) (c.put Y) = X.excess Y := (c.excess_lift ..).trans (Ind.excess_map ..)
theorem placement_le_placement_iff {X Y : Ind Ω J} : c.put X ≤ c.put Y ↔ X ≤ Y := c.lift_le_lift.trans (Ind.map_le_map _)

structure Moves (π : Equiv.Perm Λ) (h : ∀ i, I (π i) = I i) (d : Place I T J) : Prop where
  legs : π '' S = T
  get (p) : d.get p = c.get fun i => cast (h i) (p (π i))
  sites (s) : (blocks Λ).symm (d.sites s) = ((blocks Λ).symm (c.sites s)).map π id

end Place

variable (Ω) in
theorem exists_freeRelabel (π : Equiv.Perm Λ) (h : ∀ i, I (π i) = I i) : ∃ e : Relabel Λ (Ind Ω (∀ i, I i)), e.leg = π ∧
    ∀ {S T J} {c : Place I S J} {d : Place I T J}, c.Moves π h d → ∀ X, e.map (c.put X) = d.put X := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm Site, ∀ s, (blocks Λ).symm (τ s) = ((blocks Λ).symm s).map π id :=
    ⟨(blocks Λ).permCongr (π.prodCongr (.refl _)), by simp⟩
  have inv {J} (τ : Equiv.Perm Site) (X : Ind Ω J) : (X.shift τ.toEmbedding).shift τ.symm.toEmbedding = X := by simp [Ind.shift_shift]
  let e : Ind Ω (∀ i, I i) ≃o Ind Ω (∀ i, I i) :=
    .trans ⟨⟨Ind.shift τ.toEmbedding, Ind.shift τ.symm.toEmbedding, inv τ, inv τ.symm⟩, Ind.map_le_map _⟩ (Ind.reindex (permute π h))
  have key {S T J} (c : Coords I S J) (d : Coords I T J) (l : π '' S = T) (g : ∀ p, d.get p = c.get (permute π h p)) (X : Ind Ω J) :
      e (c.lift X) = d.lift (X.shift τ.toEmbedding) := by rw [← c.pull_permute π h d l g, ← Coords.map_lift]; rfl
  have std (S) := key (.std I S) (.move π h (.std I S)) rfl fun _ => rfl
  have sites (S s) : τ s ∈ sitesOf (π '' S) ↔ s ∈ sitesOf S := by simp [sitesOf, hτ]
  have lies {S X} : Lies (π '' S) (e X) ↔ Lies S X := by
    constructor <;> intro l
    · obtain ⟨Y, o, q⟩ := (Coords.move π h (.std I S)).exists_lift l
      rw [← inv τ.symm Y, Equiv.symm_symm, ← std, e.injective.eq_iff] at q
      exact q ▸ (Coords.lies_lift _).2 ((o.shift _).mono (Set.image_subset_iff.2 fun s m => (sites S _).1 (by simpa using m)))
    · obtain ⟨Y, o, rfl⟩ := (Coords.std I S).exists_lift l
      exact std S Y ▸ (Coords.lies_lift _).2 ((o.shift _).mono (Set.image_subset_iff.2 fun s => (sites S s).2))
  refine ⟨⟨π, e, fun {i X} => ?_, fun {S X Y} a b => ?_, fun {X} a => ?_⟩, rfl, fun {S T J c d} m X => ?_⟩
  · refine Coords.free_iff_lies.trans (.trans ?_ Coords.free_iff_lies.symm)
    rw [← Set.image_singleton, ← π.image_compl]; exact lies
  · obtain ⟨⟨X, -, rfl⟩, Y, -, rfl⟩ := And.intro ((Coords.std I S).exists_lift a) ((Coords.std I S).exists_lift b)
    rw [std, std]
    exact (Coords.excess_lift ..).trans ((Ind.excess_map ..).trans (Coords.excess_lift ..).symm)
  · obtain ⟨X, o, rfl⟩ := (Coords.std I _).exists_lift a
    rw [key _ (.std I {i | π i = i}) (Set.EqOn.image_eq_self fun _ m => m), o.shift_congr (t := .refl _), Ind.shift_refl]
    · exact fun s m => (blocks Λ).symm.injective ((hτ s).trans (Prod.ext m rfl))
    · intro p; ext i
      rw [permute_apply]; exact (cast_eq_iff_heq.2 (congr_arg_heq p i.2)).symm
  · refine (key c.toCoords d.toCoords m.legs (fun p => by rw [permute_apply, m.get]) _).trans ?_
    rw [Ind.shift_shift, Place.placement_apply]; congr 2; ext s
    exact (blocks Λ).symm.injective ((hτ _).trans (m.sites s).symm)

end GaussianFoundations.Lines.Model
