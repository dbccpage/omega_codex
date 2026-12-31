import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.FibresAtPrime
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.BasisTerms
import Gln.GaussianModel.SteinbergForms.Model.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.CycleTerms
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.AnnulusFibres

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter SteinbergForms.Filling SteinbergForms.Base Fibres Set

def _root_.SteinbergForms.Functions.Framed.Extends.over {G : DimGroup} {Φ Φ' : Type} [Group Φ] [TopologicalSpace Φ] [Group Φ'] [TopologicalSpace Φ'] {E E' Fn Fn' : Lin} [Tensor E]
    [Complete E] [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] [Tensor Fn'] [Complete Fn'] [IsRich Fn'] {𝓕 : Functions G Φ E Fn} {𝓕' : Functions G Φ' E' Fn'}
    {𝓜 : 𝓕.Framed} {𝓜' : 𝓕'.Framed} {L} (e : 𝓜.Extends 𝓜' L) {j : PartialFieldEmb 𝓜.v.const E'} (h : ∀ {ι : Type} [Finite ι] (B : E.Sub ι), j (𝓕.const B) = L.incl B) :
    𝓜.v.toGround.Over j where
  N := Fn'
  Q := 𝓜'.P
  X := 𝓜'.S
  ground := 𝓜'.v.toGround
  emb := 𝓕'.const
  hom := (e.toHom 𝓜.v.toGround).codRestrict 𝓜'.v.toGround ((PartialFieldEmb.range_le _).2 fun _ _ _ c => by
    obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le c; exact 𝓜'.const_eq.ge ⟨_, trivial, (e.emb_const X).symm⟩) (by rw [𝓜'.frames_eq, e.frames_eq, 𝓜.frames_eq]; rfl)
  like := e.like
  const_eq := 𝓜'.const_eq
  comm c := by obtain ⟨B, rfl⟩ := 𝓕.const.range_apply.1 (𝓜.const_eq.le c); rw [h]; exact e.emb_const B

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E']
  [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰}
  {𝓜 : 𝓕.Framed} {T : SteinbergForms.Legs.Tower C.N} (X : Canonical.Base 𝓜₀ 𝓜 T) {q : Quot C} {U : Set Site}

theorem _root_.SteinbergForms.Canonical.Base.late [𝓜₀.S.Smooth] {𝒰 : Ultrafilter ℕ} {y : Cyc (FieldUltrapower 𝒰 E') 𝓜₀.v.toGround} {w} {t : ℕ → E'.Sub Unit}
    (b : y.IsBundle ((udiag 𝒰 E').compPartialFieldEmb (inside 𝓜₀ X.L.incl)) w) (e : ulim 𝒰 t = y.rel) :
    Sections.Late 𝓜.v.toGround (Cyc.size 𝔾c Unit w) 𝒰 (X.ext.frame y.frame) y.cell (𝓕.const <| t ·) :=
  .of_cyc (X.ext.over (j := inside 𝓜₀ X.L.incl) fun B => inside_const _ B) b e

theorem _root_.SteinbergForms.Model.IsLimitOfLamination.generating_dense {S : O.Stretch} {𝒱} {𝔊 : GroundField S 𝒱} {V} (τ : Model.IsLimitOfLamination 𝓜₀ 𝔊 V) (h : V.Generates) :
    𝓜₀.S.Generating ∧ ∃ᶠ x in 𝓜₀.S.generic, ∃ g : 𝔾c, g • 𝓜₀.v.pt = x :=
  have := h.generating; ⟨τ.like.generating, τ.comes.dense τ.rules.dense⟩

variable (q) in
def Track.Linked (t : Track 𝓜 n U) : Prop := letI := t.datum; ∃ R : Set Site, Disjoint U R ∧ ∀ j, ∃ b,
  Link q R (t.𝒜 j) b (fun k y c => t.map (ends j k) y (X.ext.emb (𝔰.coord c))) ∧ ∀ k y, (t.map (ends j k) y).comp 𝓕.const = (b k).comp X.u

theorem exists_mixes {ι : Type} [Countable ι] {t : ι → Track 𝓜 n U} (h : ∀ i, (t i).Linked X q) (c : U.Countable) (s : Finset (Fn.Sub Unit)) (on : ∀ A ∈ s, On U A) {ε}
    (p : 0 < ε) : ∃ (α : Type) (_ : Fintype α) (r : α → ℝ) (x : α → inert 𝔰), (0 ≤ r ∧ ∑ k, r k = 1) ∧ (∀ k, q.f (x k) = 1) ∧ ∀ {lift : α → Φ} {φ},
      (∀ k, X.L.proj (lift k) = ofInert (x k)) → (X.L.proj φ).1.1.1 = 1 → ∀ i, ∀ A ∈ s, (t i).Mixes r (fun k => 𝓕.act φ (𝓕.act (lift k) A)) ε := by
  choose R d b link const using h
  have r := countable_iUnion fun i => letI := (t i).datum; (link i 0).countable
  have u := countable_iUnion fun i => letI := (t i).datum; c.union (countable_iUnion fun a => ((t i).Y a).countable)
  obtain ⟨α, _, Q, τ, off, k, mix⟩ := X.exists_mixes q (A := fun A : s => A.1) u r (fun A => On.mono (on A A.2) (disjoint_iUnion_right.2 d).subset_compl_right) p
  refine ⟨α, ‹_›, (rk <| Q ·), fun i => ⟨_, (k i).2⟩, ⟨fun _ => rk_nonneg _, Q.sum_rk⟩, (k · |>.1), fun e one i A m j => ?_⟩
  let _ := (t i).datum
  exact ⟨_, fun _ a => ⟨((b i j _).comp _).rk_eq (Q a), SitedFieldEmbedding.on ((b i j _).comp _) (On.mono (off a) (compl_subset_compl.2 (subset_iUnion_of_subset i le_rfl)))⟩,
    mix (congrArg Subtype.val <| e ·) one ((link i j).mono (subset_iUnion R i) r) (const i j) ⟨A, m⟩⟩

variable [SteinbergRankThree.Datum] {S : O.Stretch} {𝒲 𝒱 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒲} {G : AtPrime T q 𝔊} {γ : C.Z} {z : (Full D)ˣ} {j : ℕ} {H : Harbour 𝔰 G U}
  {mid : Fibres.Stop γ 0 H} (r : SmallFibreConnection 𝒱 mid j) (mem : (γ⁻¹, z) ∈ CM.conjugations C) {A : Set (Cover.Points.Pos G.c.𝔭)} (o : IsOpen A)
  (inv : ∀ {J}, j ∈ J → Cover.Points.OfLabels (Cover.Points.leafLattice G.c.𝔭) J (· ∈ A)) (null : Cover.Points.haar G.c.𝔭 (frontier A) = 0)

theorem Fibres.SmallFibreConnection.linked : (r.track X mem o inv null).Linked X q := ⟨_, H.off, fun i =>
  ⟨_, (r.exists_annulus X mem i).choose_spec.2.2.1.link (CM.conjugations.mem_sym 𝔰 mem), fun k => ((r.stop (ends i k)).station X mem).map_const⟩⟩

theorem Fibres.SmallFibreConnection.side (a) {J} (t : Cover.Points.Tubular ((r.stop a).station X mem).Y J) (m : j ∈ J) : letI Y := ((r.stop a).station X mem).Y
    ∀ᶠ y : Y.Pt in Y.gauss.mean.ae, (r.track X mem o inv null).Z a y ↔ Cover.Points.label Y J (y : Y.Pt) ∈ A := by
  have kind : (r.stop a).rim.HasKind j := a.rec r.kind (r.small · |>.kind)
  obtain ⟨_, _, ⟨p⟩, -, -, k⟩ := Stokes.exists_passage (B := fun _ => (r.stop a).built) (c := fun _ => (r.stop a).rim) Nat.hyperfilter_le_atTop (fun _ => Plot.isGeneric _) fun _ => kind
  exact (p.cuts_labels k H.big o inv null).2 0 J t m

theorem Fibres.SmallFibreConnection.hasScheme (a) : ((r.track X mem o inv null).Y a).HasScheme ((r.track X mem o inv null).Z a) (SteinbergRankThree.Datum.ℓ ^ j) := by
  have kind : (r.stop a).rim.HasKind j := a.rec r.kind (r.small · |>.kind)
  obtain ⟨_, _, ⟨p⟩, -, -, k⟩ := Stokes.exists_passage (B := fun _ => (r.stop a).built) (c := fun _ => (r.stop a).rim) Nat.hyperfilter_le_atTop (fun _ => Plot.isGeneric _) fun _ => kind
  have own := inv (Finset.mem_singleton_self j)
  exact p.hasScheme H.big k (Cover.Points.colouring (L := H.Λ.setting) (j := j) (A := A) H.big own o (own.null_slice null)) 0

end SteinbergForms.Crossing
