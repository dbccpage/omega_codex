import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.Subquotient
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Equiv Lin.Sub Filter Topology GaussianFoundations.Flag

variable {L : Lin} [Sited L] {ι κ : Type} [Finite ι] [Finite κ] {R S : Set Site} {y : RankOneConstantFlag L} {X : L.Sub ι}

variable (ι) in
def powMap : Flag.Map (L.Sub Unit) (L.Sub ι) := .ofScale (Lin.Sub.pow ι) (fun _ _ _ => by gcongr) (by simp) _ rk_pow

@[simp] theorem powMap_apply (Q : L.Sub Unit) : powMap ι Q = Q.pow ι := rfl

def weight (y : RankOneConstantFlag L) (X : L.Sub ι) : ℝ := (y.map (powMap ι)).meanOn X

theorem integrates_weight (y : RankOneConstantFlag L) (X : L.Sub ι) : Integrates (fun s => rk ((y s).pow ι ⊓ X) - if s ≤ 0 then rk X else 0) (weight y X) :=
  integrates_meanOn (y.map (powMap ι)) X

@[simp] theorem weight_unit (X : L.Sub Unit) : weight y X = y.meanOn X := (integrates_weight y X).unique (integrates_meanOn y X) (by simp)
@[simp] theorem weight_bot : weight y (⊥ : L.Sub ι) = 0 := meanOn_bot _

theorem weight_top : weight y (⊤ : L.Sub ι) = Nat.card ι * y.mean :=
  (integrates_weight y ⊤).unique (y.integrates_mean.mul _) (by simp [mul_sub])

theorem weight_le_exact (y : RankOneConstantFlag L) (f : Mat ι κ) (X : L.Sub ι) : weight y X ≤ weight y (X ⊓ ker f) + weight y (X.map f) :=
  (integrates_weight ..).le ((integrates_weight ..).add (integrates_weight ..)) fun s => by
    have m : rk (((y s).pow ι ⊓ X).map f) ≤ rk ((y s).pow κ ⊓ X.map f) :=
      rk_mono (le_inf (map_le_iff.2 (inf_le_left.trans (pow_le_comap _ f))) (Lin.Sub.map_mono _ inf_le_right))
    have := rk_exact f ((y s).pow ι ⊓ X); rw [inf_assoc] at this
    split_ifs <;> linarith [rk_exact f X]

theorem weight_comap (y : RankOneConstantFlag L) (f : Mat κ ι) (X : L.Sub ι) :
    weight y (⊤ : L.Sub κ) + weight y X ≤ weight y (X.comap f) + weight y (Lin.Sub.map f ⊤ ⊔ X) :=
  ((integrates_weight ..).add (integrates_weight ..)).le ((integrates_weight ..).add (integrates_weight ..)) fun s => by
    have l : (y s).pow κ ≤ ((y s).pow ι ⊓ (Lin.Sub.map f ⊤ ⊔ X)).comap f :=
      map_le_iff.1 (le_inf (map_le_iff.2 (pow_le_comap _ f)) (le_sup_of_le_left (Lin.Sub.map_mono _ le_top)))
    have k := (excess_mono₃ l le_rfl).trans (excess_comap_le₄ f _ ((y s).pow ι ⊓ X))
    rw [excess_eq_rank_sub_rank_inf₂, Lin.Sub.comap_inf, ← inf_assoc, inf_eq_left.2 (pow_le_comap _ f), excess_of_ge₂ (inf_le_inf_left _ le_sup_right)] at k
    have := rk_comap f X; rw [exc] at this
    rw [inf_top_eq, rk_top]; split_ifs <;> linarith

def Thin (S : Set Site) (y : RankOneConstantFlag L) : Prop := ∀ X, On Sᶜ X → y.meanOn X ≤ rk X

namespace Thin
variable (h : Thin S y)
include h

theorem le (o : On Sᶜ X) : weight y X ≤ rk X := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, (∀ x ∈ X, ∀ i ∉ s, x i = 0) → weight y X ≤ rk X from this .univ (by simp)
  intro s
  induction s using Finset.induction generalizing X with
  | empty => exact fun z => by simp [show X = ⊥ from bot_unique fun x m => funext fun i => z x m i (by simp)]
  | insert a s _ ih =>
    intro z
    let f : Mat ι Unit := .pull fun _ => a
    have k := ih (X := X ⊓ ker f) (by in_class) fun x m i n => by
      have := z x m.1 i; have : x a = 0 := by simpa [f, funext_iff] using mem_comap.1 m.2
      grind
    linarith [weight_le_exact y f X, rk_exact f X, h (X.map f) (by in_class), weight_unit (y := y) (X.map f)]

def tight (m : y.mean = 1) : Class L where
  Mem X := On Sᶜ X ∧ rk X ≤ weight y X
  top := by simp [weight_top, m]
  inf {ι _ X Y} := fun ⟨o, l⟩ ⟨o', l'⟩ => ⟨by in_class, by
    have : weight y X + weight y Y ≤ weight y _ + weight y _ := Shadow.meanOn_add_le _ X Y
    linarith [h.le ((On _).sup o o'), rk_sup_add_inf X Y]⟩
  map {_ _ _ _ f X} := fun ⟨o, l⟩ => ⟨by in_class, by linarith [weight_le_exact y f X, rk_exact f X, h.le (X := X ⊓ ker f) (by in_class)]⟩
  comap {_ _ _ _ f X} := fun ⟨o, l⟩ => ⟨by in_class, by
    have := weight_comap y f X; rw [weight_top, m] at this
    rw [rk_comap, exc]; linarith [h.le (X := Lin.Sub.map f ⊤ ⊔ X) (by in_class)]⟩

def submodules (m : y.mean = 1) : Class L where
  Mem X := ∃ T : Set Site, T.Countable ∧ ∀ g : Perm Site, (∀ s ∈ T, g s ∉ S) → h.tight m (perm g X)
  top := ⟨∅, by simp, fun _ _ => by simp⟩
  inf := fun ⟨T, t, x⟩ ⟨U, u, y⟩ => ⟨_, t.union u, fun g f => by
    simpa using Class.inf _ (x g fun s m => f s (.inl m)) (y g fun s m => f s (.inr m))⟩
  map := fun ⟨T, t, x⟩ => ⟨T, t, fun g f => by simpa using Class.map _ (x g f)⟩
  comap := fun ⟨T, t, x⟩ => ⟨T, t, fun g f => by simpa using Class.comap _ (x g f)⟩

end Thin

theorem Piece.meanOn_le {K : Lin} [Tensor K] {j : SitedFieldEmbedding K L} {Q : Subquot L ι} (p : Piece j R Q) (s : S.Countable) (d : Disjoint R S)
    (o : ∀ t, On (R ∪ S) (y t)) {c : ℝ} (h : ∀ Z, On Sᶜ Z → Q.bot ≤ Z → Z ≤ Q.top → weight y Z - weight y Q.bot ≤ c * (rk Z - rk Q.bot))
    {Y} (off : On Sᶜ Y) : (y.map p.χ).meanOn Y ≤ c * rk Y := by
  obtain ⟨Z, z, l, l', e⟩ := p.lift s d off
  have r : Q.size * rk Y = rk Z - rk Q.bot := by simpa using e ⊤ (Class.top _)
  have := ((integrates_meanOn (y.map p.χ) Y).mul Q.size).unique ((integrates_weight y Z).sub (integrates_weight y Q.bot)) fun t => by
    rw [Flag.map_apply]; split_ifs <;> linarith [e _ (o t)]
  exact le_of_mul_le_mul_left (by linear_combination this + h Z z l l' - c * r) Q.size_pos

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
