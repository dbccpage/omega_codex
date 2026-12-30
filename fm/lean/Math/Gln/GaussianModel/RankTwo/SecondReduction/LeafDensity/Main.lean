import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.MeanExponents
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.BezoutForPolynomials
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.Main
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Main

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Finset ValuedField

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Λ : Planes.Levels W} {A : F.Pt → F.K.Sub Unit} {σ : ℝ}
  {α : Type} [Fintype α] {p : α → Equiv.Perm Site}

theorem Mixed.move (h : Mixed Λ A σ) (g) : Mixed (Λ.move g) (fun z => perm g (A z)) σ := by
  have e (l n Θ v) (B : Slope F → _) (S) : total (Λ.move g) l n Θ v (fun c => perm g (B c)) S = total Λ l n Θ v B S := by
    rw [total, total, ← len_move g (lat (Grid.polys F Λ l v))]; simp [van]
  simpa only [Mixed, e] using h

theorem exists_isPlain [F.Principal] {Y : Rules W} (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (m) (Λ : Planes.Levels W) :
    ∃ Λ' : Planes.Levels W, Disjoint Λ'.sites Λ.sites ∧ IsPlain Λ'.sites (plain F Y p m) (1 / 2 ^ Fintype.card α) := by
  obtain ⟨Λ', h⟩ := Levels.exists_fresh (W := W) ((countable_levels Λ).union (Set.countable_iUnion fun a => Y.countable.image (p a)))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at h
  exact ⟨Λ', h.1.symm, isPlain_plain d (fun a => (h.2 a).symm) m⟩

variable (F Λ) in
def AllMixed (Y : Rules W) : Prop := ∀ (g) [F.Principal] {α : Type} [Fintype α] {p : α → Equiv.Perm Site}, (Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) →
  (∀ a, Disjoint (Λ.move g).sites (p a '' Y.sites)) → ∀ m, Mixed (Λ.move g) (plain F Y p m) (1 / 2 ^ Fintype.card α)

variable (Λ) in
theorem typical_allMixed [ValuedLimits] [HasCopies L] (Y : Coordinate W) {Θ : RankTwoForms.Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Pointwise] [Q.Taylor] [Q.HasMembers Y]
    [Points.Levels.Reciprocal Θ Y.toRules] (same : ∀ p, Θ.primes.div p = W.primes.div p) : ∀ᶠ F in typicalFar W, AllMixed F Λ Y.toRules := by
  filter_upwards [typical_longColumns Λ Y Q same] with F h g _ α _ p d o m
  have d' : Pairwise fun a b => Disjoint ((g⁻¹ * p a) '' Y.sites) ((g⁻¹ * p b) '' Y.sites) := by
    simpa only [Equiv.Perm.coe_mul, Set.image_comp, Set.disjoint_image_iff g⁻¹.injective]
  have o' (a) : Disjoint Λ.sites ((g⁻¹ * p a) '' Y.sites) := (Set.disjoint_image_iff g.injective).1 (by simpa [Set.image_image] using! o a)
  obtain ⟨Λ', j, k⟩ := exists_isPlain (F := F) d' m Λ
  convert (mixed (isPlain_plain d' o' m).off k.off j k.rk_eq k.longRows k.randomRows (h d' o' m)).move g
  simp [plain, ← perm_mul]

variable [F.Principal] {Y : Rules W} (h : AllMixed F Λ Y) (d : Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) (m : α → Member)
include h d

theorem AllMixed.exists {T : Set Site} (c : T.Countable) :
    ∃ Λ : Planes.Levels W, Disjoint T Λ.sites ∧ (∀ a, Disjoint Λ.sites (p a '' Y.sites)) ∧ Mixed Λ (plain F Y p m) (1 / 2 ^ Fintype.card α) := by
  obtain ⟨g, k⟩ := Site.exists_disjoint (countable_levels Λ) (c.union (Set.countable_iUnion fun a => Y.countable.image (p a)))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at k
  exact ⟨Λ.move g, k.1, fun a => (k.2 a).symm, h g d (fun a => (k.2 a).symm) m⟩

theorem AllMixed.sameExponents (law : ∀ {φ : Lattices.Lat → ℝ}, Measurable φ → Bdd φ → (F.w fun z => φ (F.plane z)) = ∫ l, φ l) : SameExponents (plain F Y p m) := by
  obtain ⟨Λ, -, o, mixed⟩ := h.exists d m Set.countable_empty
  obtain ⟨Λ', -, k⟩ := exists_isPlain (F := F) d m Λ
  obtain ⟨T, c, -, t⟩ := k.exists_on
  exact Dense.sameExponents law k.1 (isPlain_plain d o m).off k.off c t k.rk_eq k.longRows mixed

end RankTwoForms.Integers.Dense
