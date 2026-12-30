import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.BandOrders
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.Exhaustion

noncomputable section
namespace FormsAsCovers.Summit.LieCover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close Filter NumberField
open FormsAsCovers.Period.Over (extra)
open FormsAsCovers.Cover.Hartogs (Follows follows_self follows_smaller)
open FormsAsCovers.Cover.GraphMeasures (profileDivisor)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {X : Total.Surface L n}

variable (L n) in
abbrev SubcoverPredicate := CoverField L → ∀ ⦃Y : ℕ → GaussianFoundations.Flow⦄ ⦃M : ∀ j, Integers.Cover (thetaCode L) (Y j)⦄ (Γ : ∀ j, LanglandsGroupTheory.Labels (M j) (Fld n)),
  (∀ j, Set ((flow (Γ j) → ℝ) × (ℕ → InvertibleMatrixClass (CoverField.of (M j)).Sq))) → Prop

variable (Λ) in
def SubcoverPredicate.IsUsual (Q : SubcoverPredicate L n) : Prop := ∀ ⦃Y : GaussianFoundations.Flow⦄ (M : Integers.Cover (thetaCode L) Y) (C : ℕ → LieCover Λ), (∀ j, (C j).cover.field ≤ M.field) →
  ∀ ⦃L' : Lin⦄ [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] (R₀ : Realisation W L') (R : ∀ j, Realisation (C j).cover L'), (Powers.Bands.consts R₀.curve).Rich →
    (∀ j, (R j).ext = R₀.ext ∧ (R j).curve.C = R₀.curve.C) → ∀ ⦃D : ∀ j, (ℕ →₀ ℝ) →ₗ[ℝ] FormsAsCovers.Cover.Triple L' (C j).Y⦄
      ⦃u : ∀ j, Copy L' L → (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass (CoverField.of (C j).cover).Sq⦄, (∀ j, FormsAsCovers.Cover.AreEquations (R j) (D j) (u j)) →
        ∀ᶠ p in R₀.ext.copies, Q (.of M) (C · |>.labels) fun j => Prod.map id (u j p) '' Summit.Cover.larger (R j) (C j).labels (D j)

variable (Fr : Ideles.DegOne (Fld n) → flow Λ) in
def Rises (C : ℕ → LieCover Λ) (T : Total 𝓖 𝓗 X) (Q : SubcoverPredicate L n) : Prop := ∃ (h : Exhausts C X.F) (s : _), Q X.F (C · |>.labels) s ∧
  ∀ j ⦃P : Type⦄ [Limit.Divisors P] (π : P → T.P), letI c (p) := (T.place (π p)).1.det; letI u (χ p) := extra (T.place (π p)).2 χ
    IsChains c → (∀ χ, u χ ∈ Limit.units P) → ∃ (L' : Lin) (_ : World L') (_ : GaussianFoundations.Sheaves L') (_ : GaussianFoundations.Places L') (R : Realisation (C j).cover L')
      (B : Summit.Cover.Bands (n := Graph.base n) R (C j).labels ∅ ((C j).q ∘ Fr) c),
        ∀ ψ, Profile ψ → ∀ ε > 0, ∃ x χ a b, (ψ, x) ∈ s j ∧ X.HasUnitMatrices (h.le j) x χ ∧ Summit.Cover.IsTight c B.order ψ ε (u χ) a b

def HoldsOnExistingBands (C : ℕ → LieCover Λ) (X : Total.Surface L n) (Q : SubcoverPredicate L n) (low : ∀ j, ((flow (C j).labels → ℝ) → (ℕ →₀ ℝ) → Prop) → Prop) : Prop :=
  ∃ (h : Exhausts C X.F) (s : _), Q X.F (C · |>.labels) s ∧ ∀ j, low j fun ψ χ => ∃ x, (ψ, x) ∈ s j ∧ X.HasUnitMatrices (h.le j) x χ

variable {Fr : Ideles.DegOne (Fld n) → flow Λ} {ι : Type}

namespace Equations
variable {C : ι → LieCover Λ} {S : ι → Finset (Ideles.Place (Fld n))} (E : Equations 𝓗 Fr C S)

def Answers (Q : SubcoverPredicate L n) (F : CoverField L) (sub : ℕ → ι) : Prop := ∃ u : ∀ k, (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass (CoverField.of (C k).cover).Sq,
  Q F (fun j => (C (sub j)).labels) (fun j => Prod.map id (u (sub j)) '' E.larger (sub j)) ∧ ∀ k (X : Total.Surface L n) (f : (E.surface k).Hom X),
    ∃ le : (CoverField.of (C k).cover).field ≤ X.F.field, ∀ χ, X.HasUnitMatrices le (u k χ) (χ.mapDomain f.index)

theorem rises {Q sub} {T : Total 𝓖 𝓗 X} (h : E.Answers Q X.F sub) (joins : Exhausts (C <| sub ·) X.F) (f : ∀ j, (E.surface (sub j)).Hom X)
    (base : ∀ j, ∀ r ∈ T.base, (r.1, r.2 ∘ (f j).index) ∈ E.allowed (sub j)) (none : ∀ j, S (sub j) = ∅ := by intro; rfl) : Rises Fr (C <| sub ·) T Q := by
  obtain ⟨u, asked, names⟩ := h
  refine ⟨joins, _, asked, fun j P _ π chains unit => ?_⟩
  have good := E.good (sub j); rw [none] at good
  obtain ⟨B, -, tight, -⟩ := good (fun p => ((T.place (π p)).1.det, (T.place (π p)).2 ∘ (f j).index)) (fun p => base j _ (T.mem_base _)) chains
    fun χ => by simpa only [(f j).extra_comp] using unit _
  exact ⟨E.L', _, _, _, E.R _, B, fun ψ p ε e => let ⟨χ, a, b, m, tight⟩ := tight ψ p ε e
    ⟨u _ χ, _, a, b, ⟨_, m, rfl⟩, (names _ X (f j)).2 χ, by simpa only [(f j).extra_comp] using tight⟩⟩

theorem holdsOnExistingBands_of_exhausts {Q sub} {T : Total 𝓖 𝓗 X} (h : E.Answers Q X.F sub) (joins : Exhausts (C <| sub ·) X.F) (f : ∀ j, (E.surface (sub j)).Hom X) {A : ∀ j, (C (sub j)).TotalSpaceBandData Fr (S (sub j)) T}
    (low : ∀ j, T.AreLow (C := C (sub j)) (A j).bands fun ψ χ => ∃ x, (ψ, x) ∈ E.larger (sub j) ∧ x.mapDomain (f j).index = χ) :
    HoldsOnExistingBands (C <| sub ·) X Q fun j => T.AreLow (C := C (sub j)) (A j).bands := by
  obtain ⟨u, asked, names⟩ := h
  refine ⟨joins, _, asked, fun j => ⟨(low j).1, (low j).2, fun _ _ π chains unit ψ p ε e => ?_⟩⟩
  obtain ⟨_, a, b, ⟨x, m, rfl⟩, tight⟩ := (low j).3 π chains unit ψ p ε e
  exact ⟨_, a, b, ⟨u _ x, ⟨_, m, rfl⟩, (names _ X (f j)).2 x⟩, tight⟩

end Equations

variable (𝓗) in
theorem exists_equations_all (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n))
    (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n) [Countable ι] {C : ι → LieCover Λ} (real : ∀ k, (C k).IsStraight) (S) {Q : BandEquationCondition L n} (usual : Q.IsUsual)
    {κ : Type} [Countable κ] {Y : κ → GaussianFoundations.Flow} (M : ∀ i, Integers.Cover (thetaCode L) (Y i)) (sub : κ → ℕ → ι) (inside : ∀ i j, (C (sub i j)).cover.field ≤ (M i).field)
    {Q' : SubcoverPredicate L n} (usual' : Q'.IsUsual Λ) : ∃ E : Equations 𝓗 Fr C S, (∀ i, E.Answers Q' (.of (M i)) (sub i)) ∧
    ∀ k {X} (f : (E.surface k).Hom X), ∃ (le : (CoverField.of (C k).cover).field ≤ X.F.field) (u : _ → _), Q (C k).labels (Prod.map id u '' E.larger k) ∧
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
  have all := eventually_countable_forall.2 fun i => usual' (M i) (C <| sub i ·) (inside i) R₀ (R <| sub i ·) isRich_base₂ (fun _ => ⟨ext _, const _⟩) (eqs <| sub i ·)
  obtain ⟨p, all, most, same⟩ := (all.and <| (eventually_countable_forall.2 fun k => ((most k).and (usual (C k).labels (𝓣 k) (rich k) (eqs k))).filter_mono (congrArg (·.copies) (ext k)).ge).and <|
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
    fun i => ⟨(u · p), all i, fun _ _ f => ⟨f.le, f.agrees⟩⟩, fun k _ f => ⟨f.le, u k p, asked k, f.agrees⟩⟩

set_option maxHeartbeats 1600000 in
theorem exists_rising (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n) (B : Total.Bases n) {m}
    (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (left : 𝓖.SeesLegs) (right : 𝓗.SeesLegs) {G : Total.Ground L n} (full : G.IsFull) {C D : ℕ → LieCover Λ}
    (S' : ℕ → Finset (Ideles.Place (Fld n))) (finite : ∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) (real : ∀ j, (C j).IsStraight)
    (real' : ∀ k, (D k).IsStraight) (nested : ∀ i, ∀ᶠ j in atTop, C i ≤ C j) (large : ∀ k, (exists_exhausting Λ).choose ≤ D k) {Q : BandEquationCondition L n} (usual : Q.IsUsual) {Q' : SubcoverPredicate L n}
    (usual' : Q'.IsUsual Λ) : ∃ (X₀ : _) (T₀ : Total 𝓖 𝓗 X₀) (A : ∀ j, (C j).TotalSpaceBandData Fr ∅ T₀), T₀.ground = G ∧ T₀.bases = B ∧ (T₀.IsTarget ∧ Total.Regular T₀.base ∧ Rises Fr C T₀ Q' ∧
      HoldsOnExistingBands C X₀ Q' fun j => T₀.AreLow (C := C j) (A j).bands) ∧
      (∀ j, (C j).Obeys T₀ (A j).bands.order Q ∧ (C j).Serves Fr ∅ T₀ Q) ∧
      (∀ j, ∃ X : Total.Surface L n, X.F = .of (C j).cover ∧ X.F.field ≤ X₀.F.field) ∧
      (∀ i j, C i ≤ C j → ∀ p, Agree (C i) (C j) ((A i).bands.order p) ((A j).bands.order p)) ∧
      ∀ k, ∃ (X : _) (T : Total 𝓖 𝓗 X) (f : T₀.Hom T) (A' : (D k).TotalSpaceBandData Fr (S' k) T),
        ((D k).Obeys T A'.bands.order Q ∧ (D k).Serves Fr (S' k) T Q ∧ ∃ E, Rises Fr E T Q') ∧ T.bases = B ∧ T.IsTarget ∧
        ∀ i, C i ≤ D k → ∀ p : T.Seen, Agree (C i) (D k) ((A i).bands.order (f.below p)) (A'.bands.order p.1) := by
  obtain ⟨Y, N, dim, joins⟩ := exists_join C finite nested
  have le (j) : (C j).cover.field ≤ N.field := joins.le j
  choose Y' M dims lower upper using fun k => FormsAsCovers.Cover.exists_finiteDim_sup abs N dim (D k).cover (D k).lie
  choose F straight fills using fun k => (exists_exhausting Λ).choose_spec (M k) ((le_iff_field.1 (large k)).trans (upper k)) (abs.le _)
  obtain ⟨E, answers, asked⟩ := exists_equations_all 𝓗 abs true frob rank (C := Sum.elim C (Sum.elim D (Function.uncurry F)))
    (Sum.forall.2 ⟨real, Sum.forall.2 ⟨real', fun _ => straight _ _⟩⟩) (Sum.elim (fun _ => ∅) (Sum.elim S' fun _ => ∅)) usual (κ := Option ℕ) (Y := Option.rec Y Y')
    (Option.rec N M) (Option.rec .inl fun k j => .inr (.inr (k, j))) (Option.rec le (fills · |>.le)) usual'
  obtain ⟨X₀, f, field, onto⟩ := Total.Surface.exists_join (E.surface <| .inl ·) (CoverField.moderate_of_finiteDim N dim).some
    fun j => (congrArg _ (E.field (.inl j))).trans_le (le j)
  have bound {S X : Total.Surface L n} (f : S.Hom X) {G : Set _} (h : FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G}) (k) :
      ∃ φ, ∀ q : Pair n × (ℕ → ℝ), (q.1.det, q.2 ∘ f.index) ∈ G → IsFinite q.1.det → |q.2 (f.index k)| ≤ Period.Over.val q φ :=
    let ⟨φ, l⟩ := h k; ⟨f.wide φ, fun q m fin => (l (f.place q) m fin).trans_eq congr($(f.val_place q) φ)⟩
  obtain ⟨T₀, ground, bases, target, base⟩ : ∃ T : Total 𝓖 𝓗 X₀, T.ground = G ∧ T.bases = B ∧ T.IsTarget ∧
      T.base = {r | X₀.RespectsUnitAgreement r.2 ∧ ∀ j, (r.1, r.2 ∘ (f j).index) ∈ E.allowed (.inl j)} := by
    obtain ⟨K, rfl⟩ := Total.exists_core rank uses 𝓗 X₀ G
    obtain ⟨T₁, rfl, b, e⟩ := K.exists_total B (Q := (· = {r | X₀.RespectsUnitAgreement r.2 ∧ ∀ j, (r.1, r.2 ∘ (f j).index) ∈ E.allowed (.inl j)})) fun A P _ x r =>
      ⟨_, rfl, (follows_self K r).eventually_admissible_of_follows.and (eventually_countable_forall.2 fun j => E.full (follows_smaller K r (f j))), fun i => by
        obtain ⟨j, k, rfl⟩ := onto i
        exact (bound (f j) (E.bounded _) k).imp fun _ l q m => l q (m.2 j)⟩
    obtain ⟨T, core, bases, base, reweighted⟩ := T₁.exists_reweighted
    refine ⟨T, congrArg _ core, bases.trans b, ⟨reweighted, fun _ g K _ _ _ _ r => ?_, Total.hasSquare (core ▸ ⟨full, left, right⟩), Y, N, dim, field⟩, base.trans e⟩
    rw [base, e]
    exact (follows_smaller K r g).eventually_admissible_of_follows.and (eventually_countable_forall.2 fun j => E.full (follows_smaller K r ((f j).trans g)))
  choose A low fits obeys using fun j => E.exists_low (T := T₀) (f j) fun _ m => (base.le m).2 j
  have lies {C : LieCover Λ} {S X} {T : Total 𝓖 𝓗 X} (A : C.TotalSpaceBandData Fr S T) := A.bands.lies fun p => (T.place p).1.det_fixed
  have regular : Total.Regular T₀.base := fun i => by obtain ⟨j, k, rfl⟩ := onto i; exact (E.regular (.inl j) k).imp fun _ l q m => l _ ((base.le m).2 j)
  refine ⟨X₀, T₀, A, ground, bases, ⟨target, regular,
    E.rises (sub := .inl) (field ▸ answers none) (field ▸ joins) f fun j _ m => (base.le m).2 j,
    E.holdsOnExistingBands_of_exhausts (sub := .inl) (A := A) (field ▸ answers none) (field ▸ joins) f low⟩, fun j => obeys j (asked _ (f j)), fun j => ⟨_, E.field (.inl j), (f j).le⟩, fun i j l p =>
    E.same (i := .inl i) (j := .inl j) l (f i) (f j) (base.le (T₀.mem_base p)).1 (lies (A i)) (lies (A j)) rfl (fits i p) (fits j p), fun k => ?_⟩
  let at' : ℕ → ℕ ⊕ ℕ ⊕ ℕ × ℕ := Nat.rec (.inr (.inl k)) fun j _ => .inr (.inr (k, j))
  obtain ⟨X, g, e, onto⟩ := Total.Surface.exists_join (Nat.rec X₀ fun j _ => E.surface (at' j)) (CoverField.moderate_of_finiteDim (M k) (dims k)).some <| by
    rintro (_ | _ | j)
    exacts [(congrArg _ field).trans_le (lower k), (congrArg _ (E.field (at' 0))).trans_le (upper k), (congrArg _ (E.field (at' (j + 1)))).trans_le ((fills k).le j)]
  obtain ⟨K, same⟩ := Total.exists_core rank uses 𝓗 X T₀.ground
  obtain ⟨T, h, -, -, bases', base', reweighted⟩ := Total.exists_hom (G := {r | X.RespectsUnitAgreement r.2 ∧ ∀ j, (r.1, r.2 ∘ (g (j + 1)).index) ∈ E.allowed (at' j)}) target.reweighted
    target.persists (g 0) K same.symm
    (fun _ _ _ _ r => (follows_self K r).eventually_admissible_of_follows.and (eventually_countable_forall.2 fun j => E.full (k := at' j) (follows_smaller K r (g (j + 1))))) fun i => by
      obtain ⟨_ | j, i, rfl⟩ := onto i
      exacts [(bound (g 0) T₀.bounded i).imp fun _ l q m => l q m.2, (bound (g (j + 1)) (E.bounded (at' j)) i).imp fun _ l q m => l q (m.1.2 j)]
  obtain ⟨A', fits', obeys⟩ := E.exists_on (i := .inr (.inl k)) (T := T) (g 1) fun _ m => (base'.le m).1.2 0
  refine ⟨X, T, h, A', (obeys (asked (.inr (.inl k)) (g 1))).imp_right (⟨·, F k, E.rises (sub := fun j => .inr (.inr (k, j))) (e ▸ answers (some k)) (e ▸ fills k)
    (fun j => g (j + 2)) fun j _ m => (base'.le m).1.2 (j + 1)⟩),
    bases'.trans bases, ⟨reweighted, fun _ s K _ _ _ _ r => ?_, h.hasSquare target.square, _, M k, dims k, e⟩, fun i l p =>
    E.same (i := .inl i) (j := .inr (.inl k)) l ((f i).trans h.surface) (g 1) (base'.le (T.mem_base p.1)).1.1 (lies (A i)) (lies A') (congrArg (·.1.det) (h.place_below p))
      (fun fin => by simpa only [h.place_below] using! fits i _ fin) (fits' p.1)⟩
  rw [base']
  exact ((follows_smaller K r s).eventually_admissible_of_follows.and (eventually_countable_forall.2 fun j => E.full (k := at' j) (follows_smaller K r ((g (j + 1)).trans s)))).and
    (target.persists ((g 0).trans s) K r)

end FormsAsCovers.Summit.LieCover
