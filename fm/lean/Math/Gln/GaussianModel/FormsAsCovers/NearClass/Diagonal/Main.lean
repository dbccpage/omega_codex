import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Cover
import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Operators
import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Product

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety Grand.Volume Powers
open OpHom (ofFEmb)

section Copies
variable {K R : Type} [OpField K] [OpField R] [Consts K R] {ε c : ℝ} {y : R} {g : 𝔖}

theorem exists_keep {S : Set Site} (c : S.Countable) (a : Lies Sᶜ y) (b : Lies Sᶜ (g • y)) : ∃ h : 𝔖, (∀ s ∈ S, h s = s) ∧ h • y = g • y := by
  classical
  obtain ⟨U, l, u, o⟩ := (a.inter (by simpa using b.image g⁻¹ : Lies (⇑g⁻¹ '' Sᶜ) y)).exists_countable
  have off {s} (m : s ∈ U) : g s ∉ S := by obtain ⟨t, n, rfl⟩ := (l m).2; simpa using n
  obtain ⟨h, e⟩ := Site.exists_extend (c.union u) (f := fun s => if s ∈ S then s else g s) fun s p t q e => by
    dsimp only at e; split_ifs at e with x y y
    exacts [e, (off (q.resolve_left y) (e ▸ x)).elim, (off (p.resolve_left x) (e ▸ y)).elim, g.injective e]
  exact ⟨h, fun s m => by simp [e s (.inl m), m], o.congr fun s m => (e s (.inr m)).trans (ite_eq_right (l m).1)⟩

theorem Lowers.smul {C : Cells K R ℝ} (h : Lowers C ε c y) (a : Lies C.Sᶜ y) (b : Lies C.Sᶜ (g • y)) : Lowers C ε c (g • y) := by
  obtain ⟨k, f, e⟩ := exists_keep C.countable a b
  obtain ⟨N, mul, low, big, layer⟩ := h
  have V (v) := (C.lies_V v).fixed f
  have iff {v} {a : K} : C.V v * k • a = k • a ↔ C.V v * a = a := by nth_rw 1 [← V, ← smul_mul', smul_left_cancel_iff]
  refine e ▸ ⟨Relation.Map N (k • ·) (k • ·), ?_, ?_, fun v l => ?_, ?_⟩
  · rintro _ _ x ⟨a, b, n, rfl, rfl⟩; exact ⟨_, _, mul (k⁻¹ • x) n, by simp⟩
  · rintro _ _ ⟨a, b, n, rfl, rfl⟩
    exact ((low n).smul k).of (by simp only [smul_sub, smul_mul', smul_fn, smul_cs, (lies_e (C := C) subset_rfl).fixed f])
  · obtain ⟨a, b, n, x, y, r⟩ := big v l
    exact ⟨_, _, ⟨a, b, n, rfl, rfl⟩, iff.2 x, iff.2 y, by rwa [rank_smul]⟩
  · rintro v l _ _ ⟨a, b, n, rfl, rfl⟩ x y
    simpa only [smul_mul', smul_sub, smul_one, V] using (rank_smul k _).trans_le (layer v l n (iff.1 x) (iff.1 y))

end Copies

variable {L : Lin} [World L] [Arith L] {Z : GaussianFoundations.Flow} {F : CoverField L} {σ : SiteDoubling} {Y : Set (Op F.lin)}

def power (𝓣 : F.Two) (d : ℚ) (i : ℕ) : (Op F.lin)ˣ := .map ofMap.toMonoidHom (InvertibleMatrixClass.emb (F.flow (d * scale L).log) (𝓣.x i)).rep

theorem eventually_vanishing (𝓣 : F.Two) {d : ℚ} {δ : ℝ} (p : 0 < d) (l : (d : ℝ) ≤ 1) (q : δ ∈ Set.Ioc 0 1) :
    ∀ᶠ i in atTop, Vanishing (pole L) δ d (F.incl (power 𝓣 d i).1.graph) :=
  (eventually_zeros 𝓣 (d := d) (mod_cast p) (pow_pos q.1 2)).mono fun _ h => by
    simpa [power, Grand.Auto.graph_hom] using Vanishing.of_zeros h ddeg_pole_eq_one q ⟨by positivity, l⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k]

structure IsLeg (a : SitedFieldEmbedding F.lin Ω) (Y : Set (Op F.lin)) (C : Cells (Op k.lin) (Op Ω) ℝ) : Prop extends Leg C where
  lowers ⦃y⦄ (g : 𝔖) {δ d : ℚ} : y ∈ Y → Lies C.Sᶜ (g • y) → Vanishing (pole L) δ d (F.incl y.graph) → Lowers C (10 * δ) d (ofFEmb a (g • y))

def Holds (σ : SiteDoubling) (X Y : Set (Op F.lin)) : Prop := ∀ y ∈ Y, ∃ g : 𝔖, g • y ∈ X ∧ Lies σ.Sᶜ (g • y)

theorem exists_holds (σ : SiteDoubling) (c : Y.Countable) : ∃ X, X.Countable ∧ Holds σ X Y := by
  choose g _ o using fun y : Op F.lin => exists_move Set.countable_empty σ.countable (by simp) (OpField.lies y)
  exact ⟨_, c.image fun y => g y • y, fun y m => ⟨g y, ⟨y, m, rfl⟩, o y⟩⟩

theorem ofFEmb_const {τ : SitedFieldEmbedding Ω Ω} (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → τ X = X) (a) : ofFEmb τ (emb (Op k.lin) (Op Ω) a) = emb (Op k.lin) (Op Ω) a :=
  Op.graph_inj.1 ((graph_ofFEmb ..).trans (h ((const_iff k).2 ⟨a, rfl⟩)))

namespace Polys
variable {X : Set (Op F.lin)} (P : Polys F σ X) {a : SitedFieldEmbedding F.lin Ω}

variable (a) in
abbrev on := P.J.map (a.toPartialFieldEmb ⊤)

theorem valid_on : (P.on a).Valid σ (5 * ·.1.2.1) (·.1.2.2) := P.valid.map (by constructor <;> intros <;> trivial) _

variable (O : Ops k (P.on a) σ)

theorem shareGeRelativeRankOn_and_even {τ : ℕ → SitedFieldEmbedding Ω Ω} (e : ∀ (j : ℕ) (X : F.lin.Sub Unit), a (F.flow j X) = τ j (a X)) (h : ∀ j ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, k X → τ j X = X) :
    (∀ {A : Set (Op Ω)}, (∀ z ∈ A, ∀ j, ofFEmb (τ j) z = z) → ShareGeRelativeRankOn O.cells A) ∧ Even O.cells :=
  have f {A : Set (Op Ω)} (m : ∀ z ∈ A, ∀ j, ofFEmb (τ j) z = z) :=
    O.shareGeRelativeRankOn_of_translates P.valid_on (fun i j => (congrArg (a ·) (P.flow i j)).trans (e j _)) m fun j => ofFEmb_const (h j)
  ⟨f, O.even P.valid_on (f (Set.forall_mem_range.2 fun _ j => ofFEmb_const (h j) _))⟩

theorem isLeg (𝓣 : F.Two) (const : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.lin.Sub ι⦄, F.consts X → k (a X)) (even : Even O.cells) (h : Holds σ X Y)
    (m : ∀ d i, (power 𝓣 d i).1 ∈ Y) : IsLeg a Y O.cells := by
  have low ⦃y⦄ (g : 𝔖) {δ d : ℚ} (m : y ∈ Y) (o : Lies σ.Sᶜ (g • y)) (v : Vanishing (pole L) δ d (F.incl y.graph)) : Lowers O.cells (10 * δ) d (ofFEmb a (g • y)) := by
    obtain ⟨f, m, o'⟩ := h y m
    have := O.lowers P.valid_on (y := ofFEmb a (f • y)) (r := ⟨(f • y, δ, d), m, o', by
      rw [Op.graph_smul, F.incl.map_perm]; exact v.perm f⟩) (const <| P.const.V ·) (const (P.const.N _))
      ((congrArg (a ·) (P.graph _)).trans (graph_ofFEmb ..).symm) ((ofFEmb a).lies_iff.2 o') even
    have e : (g * f⁻¹) • ofFEmb a (f • y) = ofFEmb a (g • y) := by simp [mul_smul]
    rw [← e, show (10 * δ : ℝ) = 2 * (5 * δ) by ring]
    exact this.smul ((ofFEmb a).lies_iff.2 o') (e ▸ (ofFEmb a).lies_iff.2 o)
  refine ⟨O.leg P.valid_on even (const <| P.const.D ·) fun {c ε} p l q => ?_, low⟩
  obtain ⟨δ, z, small⟩ := exists_rat_btwn (lt_min one_pos (show 0 < ε / 10 by positivity))
  rw [lt_min_iff] at small
  obtain ⟨i, v⟩ := (eventually_vanishing 𝓣 p l ⟨z, small.1.le⟩).exists
  obtain ⟨g, -, o⟩ := h _ (m c i)
  obtain ⟨y, e⟩ : IsUnit (ofFEmb a (g • (power 𝓣 c i).1)) := isUnit_iff_rank.2 (by simpa using isUnit_iff_rank.1 (power 𝓣 c i).isUnit)
  exact ⟨y, e ▸ ⟨(ofFEmb a).lies_iff.2 o, (low g (m c i) o v).mono (by linarith [small.2])⟩⟩

end Polys

variable (N : Integers.Cover (thetaCode L) Z) (𝓣 : (CoverField.of N).Two) {T : Set Site}

abbrev withPowers (𝓣 : F.Two) (Y : Set (Op F.lin)) := Y ∪ .range fun x : ℚ × ℕ => (power 𝓣 x.1 x.2).1

theorem exists_cells {Y} (c : Y.Countable) (t : T.Countable) : ∃ C : Cells (Op (CoverField.of N).consts.lin) (Op (CoverField.of N).lin) ℝ,
    Disjoint T (both C) ∧ C.Symmetric ∧ C.ShareGeRelativeRank ∧ IsLeg (.id _) (withPowers 𝓣 Y) C := by
  obtain ⟨σ, d⟩ := exists_siteDoubling_disjoint t
  obtain ⟨X, x, h⟩ := exists_holds (Y := withPowers 𝓣 Y) σ (c.union (Set.countable_range _))
  obtain ⟨P⟩ := nonempty_polys N 𝓣 σ x
  obtain ⟨O⟩ := (P.valid_on (a := .id _)).nonempty (k := (CoverField.of N).consts) P.const.V
  have := P.isLeg O 𝓣 (fun _ _ _ => id) (P.shareGeRelativeRankOn_and_even O (τ := fun j => (CoverField.of N).flow j) (fun _ _ => rfl) (by rintro j _ _ _ ⟨C, -, rfl⟩; exact CoverField.flow_const ..)).2
    h fun d i => .inr ⟨(d, i), rfl⟩
  exact ⟨O.cells, d, this.seed.symmetric, this.seed.rich, this⟩

structure Base (𝓣 : F.Two) (Y : Set (Op F.lin)) where
  {σ₁ σ₂ : SiteDoubling}
  {X₁ X₂ : Set (Op F.lin)}
  {P₁ : Polys F σ₁ X₁}
  {P₂ : Polys F σ₂ X₂}
  O₁ : Ops F.sqConsts (P₁.on F.leg₁) σ₁
  O₂ : Ops F.sqConsts (P₂.on F.leg₂) σ₂
  disjoint : Disjoint (both O₁.cells) (both O₂.cells)
  holds₁ : Holds σ₁ X₁ (withPowers 𝓣 Y)
  holds₂ : Holds σ₂ X₂ (withPowers 𝓣 Y)

theorem const_leg₁ ⦃ι : Type⦄ [Finite ι] ⦃X : F.lin.Sub ι⦄ : F.consts X → F.sqConsts (F.leg₁ X) := by rintro ⟨C, -, rfl⟩; exact SitedFieldEmbedding.range_self F.sqConst C

theorem const_leg₂ ⦃ι : Type⦄ [Finite ι] ⦃X : F.lin.Sub ι⦄ : F.consts X → F.sqConsts (F.leg₂ X) := by rintro ⟨C, -, rfl⟩; exact ⟨C, trivial, (F.leg₂_const C).symm⟩

theorem flows_const (s t) ⦃ι : Type⦄ [Finite ι] ⦃X : F.Sq.Sub ι⦄ : F.sqConsts X → F.flows s t X = X := by rintro ⟨C, -, rfl⟩; exact F.flows_const s t C

namespace Base
variable {𝓣 : F.Two} (B : Base 𝓣 Y)

abbrev cells : Cells (Op F.sqConsts.lin) (Op F.Sq) (ℝ × ℝ) := prod B.disjoint

theorem first : IsLeg F.leg₁ (withPowers 𝓣 Y) B.O₁.cells :=
  B.P₁.isLeg _ 𝓣 const_leg₁ (B.P₁.shareGeRelativeRankOn_and_even B.O₁ (by simp) (flows_const · 0)).2 B.holds₁ fun d i => .inr ⟨(d, i), rfl⟩

theorem second : IsLeg F.leg₂ (withPowers 𝓣 Y) B.O₂.cells :=
  B.P₂.isLeg _ 𝓣 const_leg₂ (B.P₂.shareGeRelativeRankOn_and_even B.O₂ (by simp) (flows_const 0 ·)).2 B.holds₂ fun d i => .inr ⟨(d, i), rfl⟩

theorem flows_first (t i) : ofFEmb (F.flows 0 t) (B.O₁.e i) = B.O₁.e i := B.O₁.fixed _ (by simp) (by simp)

theorem flows_second (t i) : ofFEmb (F.flows t 0) (B.O₂.e i) = B.O₂.e i := B.O₂.fixed _ (by simp) (by simp)

theorem seed : Seed B.cells := B.first.seed.prod _ B.second.seed <| (B.P₁.shareGeRelativeRankOn_and_even B.O₁ (by simp) (flows_const · 0)).1 <| by
  rintro _ ⟨i, c, rfl⟩ j
  rw [map_mul, ofFEmb_const (flows_const _ _), B.flows_second]

end Base

theorem exists_base {Y} (c : Y.Countable) (t : T.Countable) : ∃ B : Base 𝓣 Y, Disjoint T (both B.cells) ∧ B.cells.Symmetric ∧ B.cells.ShareGeRelativeRank := by
  obtain ⟨σ, d⟩ := exists_siteDoubling_disjoint t
  obtain ⟨X, x, h⟩ := exists_holds (Y := withPowers 𝓣 Y) σ (c.union (Set.countable_range _))
  obtain ⟨P⟩ := nonempty_polys N 𝓣 σ x
  obtain ⟨O⟩ := (P.valid_on (a := CoverField.leg₁ _)).nonempty (const_leg₁ <| P.const.V ·)
  obtain ⟨σ', d'⟩ := exists_siteDoubling_disjoint (t.union (countable_both O.cells))
  obtain ⟨X', x, h'⟩ := exists_holds (Y := withPowers 𝓣 Y) σ' (c.union (Set.countable_range _))
  obtain ⟨P'⟩ := nonempty_polys N 𝓣 σ' x
  obtain ⟨O'⟩ := (P'.valid_on (a := CoverField.leg₂ _)).nonempty (const_leg₂ <| P'.const.V ·)
  rw [Set.disjoint_union_left] at d'
  refine ⟨⟨O, O', d'.2, h, h'⟩, ?_, (Base.seed _).symmetric, (Base.seed _).rich⟩
  rw [both, image_prod (A := O.cells) (B := O'.cells) d'.2, Set.union_union_union_comm]; exact d.union_right d'.1

end FormsAsCovers.Near.Diagonal
