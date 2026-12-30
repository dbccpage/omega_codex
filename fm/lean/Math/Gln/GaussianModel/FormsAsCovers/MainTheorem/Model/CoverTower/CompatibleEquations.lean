import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.BandEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.ThetaEquations

noncomputable section
namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Graph.Base FormsAsCovers.Powers FormsAsCovers.Powers.Bands Filter
open Maass.Legs (Restricts)

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z Y : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {M : Integers.Cover (thetaCode L) Y} {S : Realisation M L'}

theorem AreEquations.exists_equation {D u θ χ} (h : AreEquations R D u) (rich : (consts R.curve).Rich) (lie : Z.Lie) (a : θ ∈ balanced R.curve.square)
    (eq : D χ = (θ, 0, 0)) : ∃ e : ℕ → Eqn R.curve, (∀ i, IsEquation (e i) θ (1 / (i + 1))) ∧
      ∀ᶠ p in R.ext.copies, ∀ H ∈ (CoverField.of N).sqSizes, H.matrixSizes.Agree (hyperfilter ℕ) (u p χ) fun i => (e i).matrix p := by
  obtain ⟨_, _, m, x⟩ := a
  choose e k _ using fun i : ℕ => Graph.Base.exists_equation lie rich m (Nat.one_div_pos_of_nat (n := i))
  rw [x] at k
  exact ⟨e, k, (h.agree rich χ (e := fun i => (e i).formula) (X := fun p i => (e i).matrix p) (mul_zero (5 : ℝ) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 5)
    (.of_forall fun i => ⟨eq ▸ ((k i).isFor.mono (by linarith [(k i).pos])).has,
      ((e i).formula_copy.and ((k i).isFor.1.nearIso 1 1).2).mono fun p c => c.1 ▸ ((e i).completes p).near c.2⟩)).mono
        fun _ k H m => (k H m).comp (f := id) Nat.hyperfilter_le_atTop⟩

theorem AreEquations.agree_cover {D u D₀ u₀ θ χ χ₀ f} (h : AreEquations R D u) (h₀ : AreEquations S D₀ u₀) (r : Restricts N M f) (ext : S.ext = R.ext)
    (const : S.curve.C = R.curve.C) (rich : (consts R.curve).Rich) (isRich_base₂ : (consts S.curve).Rich) (lie : Z.Lie) (lie₀ : Y.Lie) (a : θ ∘ f ∈ balanced R.curve.square)
    (a₀ : θ ∈ balanced S.curve.square) (eq : D χ = (θ ∘ f, 0, 0)) (eq₀ : D₀ χ₀ = (θ, 0, 0)) : ∀ᶠ p in R.ext.copies, ∀ H ∈ (CoverField.of N).sqSizes,
      H.matrixSizes.Agree (hyperfilter ℕ) (fun i => InvertibleMatrixClass.emb (ClassField.sqMap (F := .of M) (F' := .of N) r.le) (u₀ p χ₀ i)) (u p χ) := by
  obtain ⟨⟨e, k, x⟩, e₀, k₀, y⟩ := And.intro (h.exists_equation rich lie a eq) (h₀.exists_equation isRich_base₂ lie₀ a₀ eq₀)
  obtain ⟨_, _, m, rfl⟩ := a₀
  filter_upwards [x, ext ▸ y, Link.agree_covers r ext const lie lie₀ k k₀ (m.1.continuous.sub m.2.1.continuous) (m.1.integrable.sub m.2.1.integrable)
    fun A => ⟨Summit.Total.sight_sqMap (F := .of M) (F' := .of N) r.le A, Summit.Total.sqMap_swap _ A⟩] with p x y z H m
  exact (Summit.Total.agree_sqMap _ y m).trans (z H m _ (x H m).symm)

open GraphMeasures Real FormsAsCovers.Period.Fast Summit.Cover in
theorem exists_shared {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} (half : Link.IsHalf Γ.group) (R : Realisation N L') (S : Realisation M L') (ρ : Y →ₜ* Z)
    (pos : ∀ y, Z.pos (ρ y) = Y.pos y) (real : ∀ t, ρ (Y.real t) = Z.real t) :
    ∃ s ⊆ {θ | profileDivisor Γ θ ∈ balanced R.curve.square ∧ profileDivisor Γ θ ∘ ρ ∈ balanced S.curve.square}, s.Countable ∧
      ∀ ν, Summit.Cover.Moderate ν → (∀ θ ∈ s, ν θ = 0) → ∀ θ ∈ mild _, Continuous θ → ν θ = 0 := exists_detects fun ψ a ε p => by
  have := Zeros.riemann GaussianFoundations.Main.riemann
  have w := Period.Fast.within_band_of_profile a
  have d : (1 : ℝ) ≤ fdeg n := mod_cast Module.finrank_pos
  obtain ⟨f, x, y, out, bound, near⟩ := exists_balanced_both (A := profileDivisor Γ ψ) (Bands.exists_spectrum R).choose_spec (Bands.exists_spectrum S).choose_spec half ρ pos real
    (Rules.continuous_adj w.1) (w.2.comp_homeomorph (.inv _)).mul_left (fun _ => profileDivisor_out) p
  obtain ⟨θ, rfl⟩ : ∃ θ, profileDivisor Γ θ = f := ⟨fun y => exp ((Close.flow Γ).pos y) / fdeg n * f (incl Γ y), funext <| forall_incl Γ
    (fun y => by rw [profileDivisor_incl, exp_neg]; field_simp) fun u m => (profileDivisor_out m).trans (out u m).symm⟩
  have le (θ) (y) : |θ y| ≤ exp ((Close.flow Γ).pos y) * |profileDivisor Γ θ (incl Γ y)| := by
    rw [profileDivisor_incl, abs_mul, abs_of_pos (by positivity : 0 < fdeg n * exp _), exp_neg]; field_simp; exact le_mul_of_one_le_right (abs_nonneg _) d
  obtain ⟨⟨A, u⟩, B, v⟩ := And.intro (bound 1 (by norm_num)) (bound (-1) (by norm_num))
  refine ⟨θ, ⟨x, y⟩, ⟨max A B, fun y => ?_⟩, fun y => (le (θ - ψ) y).trans ?_⟩
  · obtain e | e := abs_choice ((Close.flow Γ).pos y)
    · grw [le θ, v _, e, ← le_max_right, mul_left_comm, ← exp_add, pos_incl]; ring_nf; rfl
    · grw [le θ, u _, e, ← le_max_left, mul_left_comm, ← exp_add, pos_incl]; ring_nf; rfl
  grw [map_sub, Pi.sub_apply, near, mul_left_comm, mul_add, ← exp_add, ← exp_add, pos_incl]; ring_nf; rfl

end FormsAsCovers.Cover

namespace FormsAsCovers.Summit.LieCover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close Filter NumberField
open FormsAsCovers.Powers.Bands (balanced)
open FormsAsCovers.Cover.GraphMeasures (profileDivisor profileDivisor_incl profileDivisor_out forall_incl)
open FormsAsCovers.Period.Fast (incl)
open Maass.Legs (Restricts)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {C D : LieCover Λ}

instance instLE : LE (LieCover Λ) := ⟨fun C D => ∀ w, D.q w = 1 → C.q w = 1⟩

variable (C) in
def IsStraight : Prop := ∀ t, C.q ((flow Λ).real t) = GaussianFoundations.Flow.real _ t

variable (C) in
theorem exists_restricts : ∃ f, Restricts W C.cover f ∧ (∀ w, incl C.labels (C.q w) = f (incl Λ w)) ∧ ∀ z, f z ∈ C.labels.group ↔ z ∈ Λ.group := by
  obtain ⟨f, r, e⟩ := C.restricts
  have le : Λ.group ≤ C.labels.group.comap f.toMonoidHom := fun w m => Set.mem_of_eq_of_mem (s := (C.labels.group : Set _)) (e ⟨w, m⟩).symm (C.q ⟨w, m⟩).2
  have index := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_comap_of_surjective _ r.surjective, Λ.index, C.labels.index, mul_eq_right₀ Module.finrank_pos.ne', Subgroup.relIndex_eq_one] at index
  exact ⟨f, r, e, fun z => ⟨@index z, @le z⟩⟩

variable (C) in
theorem surjective : Function.Surjective C.q := let ⟨p, e⟩ := FormsAsCovers.Cover.Eqns.exists_onto C.restricts; e ▸ p.surjective

structure Descends (C D : LieCover Λ) (ρ : D.Y →ₜ* C.Y) : Prop extends Restricts D.cover C.cover ρ where
  q (w) : ρ (incl D.labels (D.q w)) = incl C.labels (C.q w)
  mem_iff {z} : ρ z ∈ C.labels.group ↔ z ∈ D.labels.group

theorem exists_descends (l : C ≤ D) : ∃ ρ, Descends C D ρ := by
  obtain ⟨⟨f, r, e, m⟩, g, s, k, o⟩ := And.intro C.exists_restricts D.exists_restricts
  have ker (z) (h : g z = 1) : f z = 1 := have i := (o z).1 (h ▸ one_mem _)
    (e ⟨z, i⟩).symm.trans (congrArg Subtype.val (l ⟨z, i⟩ (Subtype.ext ((k ⟨z, i⟩).trans h))))
  obtain ⟨ρ, (eq : ∀ z, ρ.hom (g z) = f z)⟩ := Motives.Onto.exists_comp ⟨g, s.surjective, s.pos_eq⟩ ⟨f, r.surjective, r.pos_eq⟩ ker
  have le : C.cover.field ≤ D.cover.field := fun _ _ X x => W.facts.intermediate D.cover.le s.le (r.le x) fun z h => (r.act_eq z x).symm.trans <| by
    rw [ker z (D.cover.faithful _ ((s.pos_eq z).trans z.2) fun _ _ Y y => (s.act_eq z y).trans (h _ Y y)), C.cover.act.one_apply x]
  exact ⟨ρ.hom, ⟨le, ρ.surjective, ρ.pos_hom, s.surjective.forall.2 fun z _ x => by rw [eq, r.act_eq z x, s.act_eq z (le x)]⟩, fun w => by rw [k, eq, e],
    fun {z} => by obtain ⟨z, rfl⟩ := s.surjective z; rw [eq, m, o]⟩

namespace Descends
variable {ρ : D.Y →ₜ* C.Y} (h : Descends C D ρ)

def map (y : flow D.labels) : flow C.labels := ⟨ρ y.1, h.mem_iff.2 y.2⟩

theorem map_q (w) : h.map (D.q w) = C.q w := Subtype.ext (h.q w)

theorem continuous_map : Continuous h.map := (ρ.2.comp continuous_subtype_val).subtype_mk _

theorem pos_map (y) : (flow C.labels).pos (h.map y) = (flow D.labels).pos y := h.pos_eq y.1

theorem profileDivisor_comp (θ) : profileDivisor (n := base n) D.labels (θ ∘ h.map) = profileDivisor (n := base n) C.labels θ ∘ ρ := funext <| forall_incl (n := base n) D.labels
  (fun y => (profileDivisor_incl y).trans (.trans (congrArg (fun t => _ * Real.exp (-t) * _) (h.pos_map y).symm) (profileDivisor_incl (n := base n) (Γ := C.labels) (h.map y)).symm))
  fun _ m => (profileDivisor_out m).trans (profileDivisor_out (n := base n) (h.mem_iff.not.2 m)).symm

end Descends

variable (L n) in
abbrev BandEquationCondition := ∀ ⦃Y : GaussianFoundations.Flow⦄ ⦃M : Integers.Cover (thetaCode L) Y⦄ (Γ : LanglandsGroupTheory.Labels M (Fld n)), Set ((flow Γ → ℝ) × (ℕ → InvertibleMatrixClass (CoverField.of M).Sq)) → Prop

def BandEquationCondition.IsUsual (Q : BandEquationCondition L n) : Prop := ∀ ⦃Y : GaussianFoundations.Flow⦄ ⦃M : Integers.Cover (thetaCode L) Y⦄ (Γ : LanglandsGroupTheory.Labels M (Fld n)) ⦃L' : Lin⦄ [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L']
  ⦃R : Realisation M L'⦄ ⦃D u⦄, (CoverField.of M).Two → (Powers.Bands.consts R.curve).Rich → FormsAsCovers.Cover.AreEquations R D u →
    ∀ᶠ p in R.ext.copies, Q Γ (Prod.map id (u p) '' Summit.Cover.larger R Γ D)

variable (𝓗 : Grand.Setting L (Graph.base n)) (Fr : Ideles.DegOne (Fld n) → flow Λ) {ι : Type}

structure Equations (C : ι → LieCover Λ) (S : ι → Finset (Ideles.Place (Fld n))) where
  L' : Lin
  [world : World L']
  [sheaves : GaussianFoundations.Sheaves L']
  [places : GaussianFoundations.Places L']
  R (k : ι) : Realisation (C k).cover L'
  rich (k : ι) : (Powers.Bands.consts (R k).curve).Rich
  surface : ι → Total.Surface L n
  field (k : ι) : (surface k).F = .of (C k).cover
  names (k : ι) : Set ((flow (C k).labels → ℝ) × (ℕ →₀ ℝ))
  larger (k : ι) : Set ((flow (C k).labels → ℝ) × (ℕ →₀ ℝ))
  allowed : ι → Set (Chain (Graph.base n) × (ℕ → ℝ))
  good (k : ι) : Summit.Cover.IsGoodFor (R k) (S k) ((C k).q ∘ Fr) (names k) (larger k) (allowed k)
  full {k : ι} {P : Type} {l : Filter P} [CountableInterFilter l] {x} : FormsAsCovers.Cover.Hartogs.Follows 𝓗 (surface k) l x → ∀ᶠ p in l, ((x p).1.det, (x p).2) ∈ allowed k
  bounded (k : ι) : FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ allowed k}
  regular (k : ι) : Summit.Total.Regular (allowed k)
  agree {i j : ι} : C i ≤ C j → ∃ (ρ : _) (h : Descends (C i) (C j) ρ) (le : (surface i).F.field ≤ (surface j).F.field), ∀ ν, Summit.Cover.Moderate ν →
    (∀ θ χ χ', (θ, χ) ∈ names i → (θ ∘ h.map, χ') ∈ names j → (∀ H ∈ (surface j).F.sqSizes,
      H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (FormsAsCovers.Cover.ClassField.sqMap le) <| (surface i).unit χ ·) ((surface j).unit χ')) → ν θ = 0) →
        ∀ θ ∈ Summit.Cover.mild _, Continuous θ → ν θ = 0

attribute [instance] Equations.world Equations.sheaves Equations.places

variable {Fr} (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n))
include abs true

theorem exists_equations (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n) [Countable ι] {C : ι → LieCover Λ} (real : ∀ k, (C k).IsStraight) (S) {Q : BandEquationCondition L n} (usual : Q.IsUsual) :
    ∃ E : Equations 𝓗 Fr C S, ∀ k {X} (f : (E.surface k).Hom X), ∃ (le : (CoverField.of (C k).cover).field ≤ X.F.field) (u : _ → _), Q (C k).labels (Prod.map id u '' E.larger k) ∧
      ∀ χ, ∀ H ∈ X.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (FormsAsCovers.Cover.ClassField.sqMap le) <| u χ ·) (X.unit (χ.mapDomain f.index)) := by
  obtain ⟨L', _, _, _, R₀, isRich_base₂⟩ := Powers.Bands.exists_realisation_rich W
  choose R ext const using fun k => FormsAsCovers.Cover.Link.exists_smaller R₀ (C k).restricts.choose_spec.1
  have rich (k) : (Powers.Bands.consts (R k).curve).Rich := by
    rwa [show Powers.Bands.consts (R k).curve = Powers.Bands.consts R₀.curve by simp only [Powers.Bands.consts, const]]
  replace true := FormsAsCovers.Cover.isTrue_base true
  choose leg group using fun k => FormsAsCovers.Cover.group_eq_fixing (n := Graph.base n) abs true (C k).restricts
  choose ρ down using fun i j => exists_descends (C := C i) (D := C j)
  choose s both few detects using fun i j l => FormsAsCovers.Cover.exists_shared (n := Graph.base n) (Γ := (C i).labels) (group i ▸ FormsAsCovers.Cover.Link.isHalf (leg i)) (R i) (R j)
    (ρ i j l) (down i j l).pos_eq fun t => congr(ρ i j l $(real j t).1).symm.trans (((down i j l).q _).trans congr($(real i t).1))
  choose 𝓜 𝓣 two E u eqs given most using fun k => Summit.Cover.exists_isGoodFor_of_follows (n := n) (R k) (S k) (leg k) (group k)
    (Summit.Cover.isEven (n := Graph.base n) (R k) (Fast.isOrdinary (n := Graph.base n) abs true) frob (C k).restricts (C k).lie) (rich k) (C k).lie rank 𝓗 <|
      (Set.countable_iUnion fun j => Set.countable_iUnion fun l => (few k j l).image (profileDivisor (n := Graph.base n) (C k).labels ·)).union <|
        Set.countable_iUnion fun i => Set.countable_iUnion fun l => (few i k l).image (profileDivisor (n := Graph.base n) (C i).labels · ∘ ρ i k l)
  choose χ x using fun i j l θ m => given i _ (.inl (Set.mem_iUnion₂.2 ⟨j, l, θ, m, rfl⟩)) (both i j l m).1
  choose χ' y using fun i j l θ m => given j _ (.inr (Set.mem_iUnion₂.2 ⟨i, l, θ, m, rfl⟩)) (both i j l m).2
  obtain ⟨p, most, same⟩ := ((eventually_countable_forall.2 fun k => ((most k).and (usual (C k).labels (𝓣 k) (rich k) (eqs k))).filter_mono (congrArg (·.copies) (ext k)).ge).and <|
    eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j => eventually_countable_forall.2 fun l => (eventually_countable_ball (few i j l)).2 fun θ m =>
      ((eqs j).agree_cover (eqs i) (down i j l).1 ((ext i).trans (ext j).symm) ((const i).trans (const j).symm) (rich j) (rich i) (C j).lie (C i).lie (both i j l m).2
        (both i j l m).1 (y i j l θ m) (x i j l θ m)).filter_mono (congrArg (·.copies) (ext j)).ge).exists
  obtain ⟨most, asked⟩ := forall_and.1 most
  choose U cauchy steady most using most
  let X (k) : Total.Surface L n := ⟨_, 𝓜 k, 𝓣 k, two k, u k p, U k, cauchy k, steady k⟩
  choose l count follows lim using fun k => FormsAsCovers.Cover.Hartogs.exists_universal 𝓗 (X k)
  choose G good full bounded using fun k => most k (follows k)
  exact ⟨⟨L', R, rich, X, fun _ => rfl, _, _, G, good, fun r => (lim _ r).eventually (full _), fun k => (bounded k).1, fun k => (bounded k).2,
    fun {i j} l => ⟨_, down i j l, (down i j l).le, fun ν mod zero =>
    detects i j l ν mod fun θ m => zero θ (χ i j l θ m) (χ' i j l θ m) ⟨(both i j l m).1, x i j l θ m⟩
      (by simpa only [Set.mem_ofPred_eq, (down i j l).profileDivisor_comp θ] using And.intro (both i j l m).2 (y i j l θ m)) (same i j l θ m)⟩⟩,
    fun k _ f => ⟨f.le, u k p, asked k, f.agrees⟩⟩

end FormsAsCovers.Summit.LieCover
