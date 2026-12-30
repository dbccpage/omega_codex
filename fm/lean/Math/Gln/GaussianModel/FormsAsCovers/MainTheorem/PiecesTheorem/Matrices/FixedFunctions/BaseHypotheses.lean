import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.UnitMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.Density
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ScalarJets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BaseModels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.SitePlacement

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over
open Grand.Limit (Divisors)
open OpHom (ofFEmb)

local notation "I" => ℕ × ℕ × ℕ

theorem Host.kills_and_misses {F P : Type} [OpField F] [Divisors P] {d n m : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F]
    {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} (h : Host A S.toTwin) (p : Placing B T) {E : Y.Sheaf H} (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M))
    (big : X.IsBig H) (L : Flat fun _ => E.M) (pencils : T.HasPencils) {Z a : Deg H} {ζ : X.E n} (band : IsPoles Z ζ) {x} (mats : T.AreMatrices ζ x)
    (deep : ∀ ε > 0, ∀ᶠ l in late, ∃ t ∈ B.ring, letI g := placed h.ψ p.J (QuaternionForms.move T.free (x l)) * t; g ∈ B.ring ∧ 1 - ε ≤ B.depth m g ∧ B.depth m t ≤ ε)
    (c : B.Cell tripleUltrafilter) (k : Grand.Limit.IsConvex a.1) :
    letI R := Sites.inner ((h.sites p).rows tidy big L pencils)
    R.on c m a (a + Z) 1 = 0 ∧ ∀ ⦃f : Deg H⦄ ⦃φ : X.E n⦄, IsPoles f φ → (∀ v, X.val n v φ ≤ 0 ∨ X.val n v ζ ≤ 0) → (∀ t : ℚ, ∃ x, T.AreMatrices (t • φ) x) →
      ∃ w : Matrix (Fin (R.n a)) (Fin (R.n (a + f))) (Op (c.Λ m).L), w * R.on c m a (a + f) 1 = R.on c m a a 1 ∧ R.on c m a (a + f) 1 * w = R.on c m (a + f) (a + f) 1 := by
  have := E.plain.space
  have kills (a : Deg H) (k : Grand.Limit.IsConvex a.1) := Sites.HasPoles.on_eq_zero (a := a) (b := a + Z)
    (mats.hasPoles (N := h.sites p) (ψ := fun x => placed h.ψ p.J (QuaternionForms.move T.free x)) (fun _ => (limHom_move ..).trans (limHom_mk ..)) deep
      (by rw [add_sub_cancel_left, band]; exact fun _ => le_max_left ..) c) _ ((h.sites p).isThick_rows tidy big L pencils) big (by simpa using band.isConvex) (band.joins Y k).1
  exact ⟨kills a k, fun f φ poles miss roots => Sites.exists_inverse_of_miss c m _ E.regular (T.isConvex zero_le_one) big ((h.sites p).isThick_rows tidy big L pencils) band kills poles miss
    (fun t => let ⟨_, h⟩ := roots t; let ⟨_, _, h⟩ := h (.of_forall fun _ => trivial); ⟨_, h⟩) k⟩

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)} {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {W : Counted P}
  (H : Marked F W) (B : Diagonal.Base 𝓣 G) {ψ : W.E} {u : ℕ → Op F.Sq}

structure HasMatrices (A : W.Atlas) (ψ : W.E) (u : ℕ → Op F.Sq) : Prop where
  isUnit (i : ℕ) : IsUnit (u i)
  fixes (i : ℕ) : Fixes B (u i)
  tendsto (n : ℕ) : ψ ∈ (A.piece n).V → ∀ Y : A.model.Over, Tendsto (fun i => Y.embed (Y.change.hom (H.hom (u i)))) late (Y.nearby (W.val · ψ))

theorem exists_matrices (onto : ∀ A : W.Ω.Sub (Unit ⊕ Unit), ∃ X, H.emb X = A) (ψ) : ∃ u : ℕ → Op F.Sq, (∀ i, IsUnit (u i)) ∧ W.monos.Mono ψ (ofFEmb H.emb <| u ·) := by
  obtain ⟨a, m⟩ := W.monos.exists_mono ψ
  have inj {X Y : F.Sq.Sub Unit} (e : H.emb X = H.emb Y) : X = Y := le_antisymm (by simpa using e.le) (by simpa using e.ge)
  choose u e using fun i => show ∃ u, ofFEmb H.emb u = a i by
    obtain ⟨⟨X, e⟩, p, q⟩ := And.intro (onto (a i).graph) (Op.exists_graph.1 ⟨a i, rfl⟩)
    obtain ⟨u, rfl⟩ := (Op.exists_graph (Γ := X)).2 ⟨inj (by simpa [← e] using p), inj (by simpa [← e] using q)⟩
    exact ⟨u, Op.graph_inj.1 (by simpa)⟩
  exact ⟨u, fun i => isUnit_iff_rank.2 (by rw [← (ofFEmb H.emb).rank_map, e]; exact isUnit_iff_rank.1 (Pi.isUnit_iff.1 (isUnit_iff_exists.2 ((W.monos.inv m).imp fun _ => And.right)) i)), by simpa only [e]⟩

theorem eventually_hasMatrices [Closed.IsCover F] (unit : ∀ i, IsUnit (u i)) (m : W.monos.Mono ψ (ofFEmb H.emb <| u ·)) : ∀ᶠ B in large 𝓣, ∀ᶠ A in W.models, HasMatrices H B.2 A ψ u := by
  filter_upwards [eventually_countable_forall.2 fun i => eventually_fixes 𝓣 (u i)] with B h
  exact (eventually_matrices m).mono fun _ k => ⟨unit, h, k⟩

namespace IsBase
variable {H B} {A : W.Atlas} {X : Model P' d'} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {Y : X.Over} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y))
  (Λ : (thin U.change B).Layout) {K₀ : (convex P).Convex} (low : ∀ v, poles H v ∈ Deg K₀) {M : (f.under Y).Mod K₀} {flat : Flat fun _ => M} {K : (convex P').Convex} {n : ℕ}

theorem lowMatrices (R : (h.baseComparison U Λ low).Trivial flat) (even : (h.baseComparison U Λ low).IsEven flat) (k : HasMatrices H B A ψ u) (m : ψ ∈ (A.piece n).V) :
    (h.baseComparison U Λ low).AreMatrices (n₀ := n) ⟨ψ, m⟩ (U.hom <| u ·) := fun _ p => by
  have c := Divisors.unit_mem (A.model.unit n ⟨ψ, m⟩)
  obtain ⟨i, p, mirrored, t⟩ := R.exists_diagonal (x := (U.hom <| u ·)) even h.big c (fun i => k.fixes i U.change Λ Set.subset_union_left)
    ((k.tendsto n m (f.under Y)).congr fun _ => (U.same _).symm) p
  exact ⟨i, p, (Pi.isUnit_iff.2 fun _ => (k.isUnit _).map U.hom).map mk₃, mirrored, (mem_wideSec c).2 ⟨_, (up_mk ..).symm, t⟩⟩

theorem areMatrices (dom : ∀ v, pull (poles H v) ∈ Deg K) {φ : A.model.E n} {x} (k : (h.baseComparison U Λ low).AreMatrices φ x) : (h.baseComparison₂ U Λ dom).AreMatrices (f.exp n φ) x := fun _ p =>
  (k p).imp fun _ => .imp_right fun ⟨a, b, m⟩ => let ⟨y, e, t⟩ := (mem_wideSec (Divisors.unit_mem (A.model.unit n φ))).1 m
    ⟨a, b, (mem_wideSec (Divisors.unit_mem (X.unit n _))).2 ⟨y, e, f.val n φ ▸ t.mono_right (nearby_under f Y (Divisors.unit_mem (A.model.unit n φ)))⟩⟩

end FormsAsCovers.Summit.Prime.Yoneda.IsBase
