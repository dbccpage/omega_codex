import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.SurfaceBands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.FiniteDimension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close Filter NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z}

def Total.Persists {X : Total.Surface L n} (T : Total 𝓖 𝓗 X) : Prop := ∀ ⦃S⦄ (f : X.Hom S) (C : Total.Core 𝓖 𝓗 S) ⦃A⦄ ⦃P : Type⦄ [Meets (2 * frank n - 1) P] ⦃x : P → _⦄,
  Over.Realises x C.variety.numbers A → ∀ᶠ p in almost P, ((x p).1.det, (x p).2 ∘ f.index) ∈ T.base

structure LieCover (Λ : LanglandsGroupTheory.Labels W (Fld n)) where
  Y : GaussianFoundations.Flow
  cover : Integers.Cover (thetaCode L) Y
  lie : Y.Lie
  labels : LanglandsGroupTheory.Labels cover (Fld n)
  q : flow Λ →ₜ* flow labels
  restricts : Fast.IsRestriction q
  L' : Lin
  [world : World L']
  [sheaves : GaussianFoundations.Sheaves L']
  [places : GaussianFoundations.Places L']
  R : Realisation cover L'
  rich : (Powers.Bands.consts R.curve).Rich

namespace LieCover
attribute [instance] world sheaves places
variable {Λ : LanglandsGroupTheory.Labels W (Fld n)} (C : LieCover Λ) (Fr : Ideles.DegOne (Fld n) → flow Λ) (S : Finset (Ideles.Place (Fld n))) {X : Total.Surface L n}

def IsUnder (T : Total 𝓖 𝓗 X) : Prop := Summit.Cover.IsGood C.R S (C.q ∘ Fr) T.base

variable {C Fr S}

def IsUnder.bands {T : Total 𝓖 𝓗 X} (h : C.IsUnder Fr S T) : Summit.Cover.Bands (n := base n) C.R C.labels S (C.q ∘ Fr) fun p => (T.place p).1.det :=
  (h _ T.mem_base T.places.dets fun χ => (T.places.mem_units _).2 ⟨(0, χ), by simp [Period.Over.val]⟩).some

theorem _root_.FormsAsCovers.Summit.Cover.IsGood.comap {X' : Total.Surface L n} {G G' : Set _} {Fr} (h : Summit.Cover.IsGood (Γ := C.labels) C.R S Fr G) (f : X.Hom X')
    (l : ∀ r : _ × (ℕ → ℝ), r ∈ G' → (r.1, r.2 ∘ f.index) ∈ G) : Summit.Cover.IsGood C.R S Fr G' := fun _ _ y m chains unit =>
  h (fun p => ((y p).1, (y p).2 ∘ f.index)) (fun p => l _ (m p)) chains fun _ => by simpa only [f.extra_comp] using unit _

variable (Λ) in
theorem exists_above (abs : LanglandsGroupTheory.IsAbsolute W) {Y} (M : Integers.Cover (thetaCode L) Y) (lie : Y.Lie) : ∃ C : LieCover Λ, M.field ≤ C.cover.field := by
  obtain ⟨Y', M', Γ, q, res, lie, le⟩ := FormsAsCovers.Cover.exists_restriction abs Λ M lie
  obtain ⟨L', _, _, _, R, rich⟩ := Powers.Bands.exists_realisation_rich M'
  exact ⟨⟨Y', M', lie, Γ, q, res, L', R, rich⟩, le⟩

variable (Λ) in
theorem exists_nhds : ∃ V ∈ nhds (1 : Z), ∀ {Y} (f : Z.Hom Y), Y.Lie → (∀ z, f z = 1 → z ∈ V) → ∃ C : LieCover Λ, ∀ w, C.q w = 1 ↔ f (Fast.incl Λ w) = 1 := by
  refine (FormsAsCovers.Cover.exists_nhds_labels Λ).imp fun V => .imp_right fun h Y f lie ker => ?_
  obtain ⟨M, mem, act⟩ := W.exists_quotient f
  have r : Maass.Legs.Restricts W M f.1 := ⟨fun _ _ _ m => (mem.1 m).1, f.surjective, f.pos_map, act⟩
  obtain ⟨⟨Γ, q, e⟩, L', _, _, _, R, rich⟩ := And.intro (h r lie ker) (Powers.Bands.exists_realisation_rich M)
  exact ⟨⟨Y, M, lie, Γ, q, ⟨_, r, e⟩, L', R, rich⟩, fun w => Subtype.ext_iff.trans (e w).congr_left⟩

theorem exists_finiteDim (C : ℕ → LieCover Λ) (finite : ∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) :
    ∃ (Y : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Y), FiniteDim Y ∧ ∀ j, (C j).cover.field ≤ N.field := by
  choose f r e using fun j => (C j).restricts
  refine FormsAsCovers.Cover.exists_finiteDim r (C 0).lie fun j =>
    (((finite j).image (·.1)).subset (Set.image_subset_iff.2 fun z (k : f 0 z = 1) => ?_)).countable.isTotallyDisconnected
  have le : Λ.group ≤ (C 0).labels.group.comap (f 0).toMonoidHom := fun w m => Set.mem_of_eq_of_mem (s := ((C 0).labels.group : Set _)) (e 0 ⟨w, m⟩).symm ((C 0).q ⟨w, m⟩).2
  have index := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_comap_of_surjective _ (r 0).surjective, Λ.index, (C 0).labels.index, mul_eq_right₀ Module.finrank_pos.ne', Subgroup.relIndex_eq_one] at index
  have m : z ∈ Λ.group := index (Subgroup.ker_le_comap _ _ k)
  exact ⟨_, ⟨⟨z, m⟩, Subtype.ext ((e 0 ⟨z, m⟩).trans k), rfl⟩, e j ⟨z, m⟩⟩

variable (𝓗) (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n)
include abs true frob rank

variable (C S) in
theorem exists_surface : ∃ X : Total.Surface L n, X.F = .of C.cover ∧ ∀ ⦃P : Type⦄ ⦃l : Filter P⦄ [CountableInterFilter l] ⦃x⦄, FormsAsCovers.Cover.Hartogs.Follows 𝓗 X l x →
    ∃ G, Summit.Cover.IsGood C.R S (C.q ∘ Fr) G ∧ (∀ᶠ p in l, ((x p).1.det, (x p).2) ∈ G) ∧ FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G} :=
  have true := FormsAsCovers.Cover.isTrue_base true
  let ⟨leg, group⟩ := FormsAsCovers.Cover.group_eq_fixing (n := base n) abs true C.restricts
  Summit.Cover.exists_good_of_follows (n := n) C.R S leg group (Summit.Cover.isEven (n := base n) C.R (Fast.isOrdinary (n := base n) abs true) frob C.restricts C.lie)
    C.rich C.lie rank 𝓗

theorem exists_total (B : Total.Bases n) {m} (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (G : Total.Ground L n) (C : ℕ → LieCover Λ) (S : ℕ → Finset (Ideles.Place (Fld n)))
    {Y} (N : Integers.Cover (thetaCode L) Y) (dim : FiniteDim Y) (le : ∀ j, (C j).cover.field ≤ N.field) :
    ∃ (X : _) (T : Total 𝓖 𝓗 X), X.F = .of N ∧ T.ground = G ∧ T.bases = B ∧ T.Persists ∧ ∀ j, (C j).IsUnder Fr (S j) T := by
  choose X field h using fun j => (C j).exists_surface 𝓗 (S j) abs true frob rank
  obtain ⟨X', f, e, onto⟩ := Total.Surface.exists_join X (CoverField.moderate_of_finiteDim N dim).some fun j => field j ▸ le j
  obtain ⟨T, rfl⟩ := Total.exists_core rank uses 𝓗 X' G
  choose l count follows lim using fun j => FormsAsCovers.Cover.Hartogs.exists_universal 𝓗 (X j)
  choose G good full bounded using fun j => h j (follows j)
  obtain ⟨T, rfl, b, base⟩ := T.exists_total B (Q := (· = {r | ∀ j, (r.1, r.2 ∘ (f j).index) ∈ G j})) fun A P _ x r =>
    ⟨_, rfl, eventually_countable_forall.2 fun j => (lim j (FormsAsCovers.Cover.Hartogs.follows_smaller T r (f j))).eventually (full j), fun i => by
      obtain ⟨j, k, rfl⟩ := onto i
      obtain ⟨φ, l⟩ := bounded j k
      exact ⟨(f j).wide φ, fun q m fin => (l ((f j).place q) (m j) fin).trans_eq congr($((f j).val_place q) φ)⟩⟩
  exact ⟨X', T, e, rfl, b, fun _ g C _ _ _ _ r => base ▸ eventually_countable_forall.2 fun j =>
    (lim j (FormsAsCovers.Cover.Hartogs.follows_smaller C r ((f j).trans g))).eventually (full j), fun j => (good j).comap (f j) fun _ m => base.le m j⟩

theorem exists_tower (B : Total.Bases n) {m} (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (left : 𝓖.SeesLegs) (right : 𝓗.SeesLegs) {G : Total.Ground L n} (full : G.IsFull)
    (C : ℕ → LieCover Λ) (S : ℕ → Finset (Ideles.Place (Fld n))) (finite : ∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) :
    ∃ (X : _) (T : Total 𝓖 𝓗 X), (∃ (Y : _) (N : Integers.Cover (thetaCode L) Y), FiniteDim Y ∧ X.F = .of N) ∧ T.ground = G ∧ T.bases = B ∧ T.HasSquare ∧ T.Persists ∧
      ∀ j, (C j).IsUnder Fr (S j) T := by
  obtain ⟨Y, N, dim, le⟩ := exists_finiteDim C finite
  obtain ⟨X, T, field, rfl, e, h⟩ := exists_total 𝓗 abs true frob rank B uses G C S N dim le
  exact ⟨X, T, ⟨Y, N, dim, field⟩, rfl, e, Total.hasSquare ⟨full, left, right⟩, h⟩

end LieCover
end FormsAsCovers.Summit
