import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Statement
import Gln.GaussianModel.SteinbergRankThree.Line.Diagonals.Main
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.Ultraproduct

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Half Filter Topology Lin.Sub

theorem rk_le_of_test {L : Lin} [Sited L] {α β : Type} [Finite α] [Finite β] (f : Mat α β) (X : L.Sub α) : ∃ t : RankTest L,
    ∀ {K : Lin} [Sited K] (x : Galois.Point L K) {s}, KeepsRanks (fun X => x X) s → t ∈ s → rk (X.map f) ≤ rk ((x X).map f) := by
  obtain ⟨g, e⟩ : ∃ g : Mat _ _, ∀ {M : Lin} (Y : M.Sub α), (Y.reindex (Finite.equivFin α)).map g = (Y.map f).reindex (Finite.equivFin β) :=
    ⟨((Mat.pull (Finite.equivFin β).symm).comp f).comp (.pull (Finite.equivFin α)), fun Y => by simp only [reindex_eq_map]; ext; simp⟩
  exact ⟨⟨_, _, g, X.reindex (Finite.equivFin α)⟩, fun x _ k m => by simpa [e] using k _ m⟩

variable [Datum] {F : Type} [Field F] [NumberField F] {τ : Scale} {L : Lin} [World L]

structure DeepLine (v : Ideles.Place F) (j : F →+* Qbar) (W : AllFields τ L) (𝒱 : Ultrafilter ℕ) where
  {K : Lin}
  [tensor : Tensor K]
  [complete : Complete K]
  [rich : IsRich K]
  [action : AdicAction (τ.outer 𝒱) K]
  deep : Deep W 𝒱 K
  {𝕜 : Coef}
  {Q : Embedding v 𝕜.field}
  {C : Curve K (Shift v) (Away v)}
  num_eq (a) : deep.num (j a) = Q.pos a
  line : IsLine Q (adic K 𝕜) (·.1) C

namespace DeepLine
attribute [instance] tensor complete rich action
variable {v : Ideles.Place F} {j : F →+* Qbar} {W : AllFields τ L} {𝒱 : Ultrafilter ℕ} (D : DeepLine v j W 𝒱)

def point : Galois.Point L D.K := D.deep.hat.comp (udiag 𝒱 L).toPoint

def Keeps (s : Set (RankTest L)) : Prop := KeepsRanks (fun X => D.point X) s

def IsFaithful : Prop := ∃ emb : SitedFieldEmbedding L D.K, ∀ {α : Type} [Finite α] (X : L.Sub α), D.point X = emb X

variable {α : Type} {A B : α → (FieldUltrapower 𝒱 L).Sub Unit} {X Y : (FieldUltrapower 𝒱 L).Sub Unit} {ε : ℝ}

theorem compact (h : ∀ D : DeepLine v j W 𝒱, D.IsFaithful → ∃ a, D.deep.hat (A a) = D.deep.hat X ∧ D.deep.hat (B a) = D.deep.hat Y) (e : 0 < ε) :
    ∃ p : Finset (RankTest L) × Finset α, ∀ D : DeepLine v j W 𝒱, D.Keeps p.1 →
      ∃ a ∈ p.2, dist (D.deep.hat (A a)) (D.deep.hat X) ≤ ε ∧ dist (D.deep.hat (B a)) (D.deep.hat Y) ≤ ε := by
  classical
  by_contra! bad
  choose D keeps bad using bad
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (RankTest L) × Finset α))
  obtain ⟨𝔉, hat, num, -⟩ := Deep.exists_faithful 𝒰 (D · |>.deep) fun f X => (rk_le_of_test f X).elim fun t h =>
    le ((eventually_ge_atTop ({t}, ∅)).mono fun p l => h (D p).point (keeps p) (l.1 (Finset.mem_singleton_self t)))
  obtain ⟨p, eq⟩ := (Place.eventually_comp num j).exists
  obtain ⟨C, line, -⟩ := Lines.exists_line (D p).Q (adic (FieldUltraproduct 𝒰 (D · |>.K)) (D p).𝕜) (D p).line.level
  obtain ⟨a, x, y⟩ := h ⟨𝔉.toDeep, fun a => congr($eq a).symm.trans ((D p).num_eq a), line⟩ ⟨𝔉.emb, 𝔉.hat_const⟩
  have near {X Y : (FieldUltrapower 𝒱 L).Sub Unit} (h : 𝔉.hat X = 𝔉.hat Y) : ∀ᶠ p in 𝒰, dist ((D p).deep.hat X) ((D p).deep.hat Y) ≤ ε := by
    rw [hat, Point.ultralimit_apply, Point.ultralimit_apply, ultralimit_eq_iff] at h
    exact h.eventually_le_const e
  obtain ⟨p, x, y, l⟩ := ((near x).and ((near y).and (le (eventually_ge_atTop (∅, {a}))))).exists
  exact (bad p a (l.2 (Finset.mem_singleton_self a)) x).not_ge y

end DeepLine
end SteinbergRankThree.Line
