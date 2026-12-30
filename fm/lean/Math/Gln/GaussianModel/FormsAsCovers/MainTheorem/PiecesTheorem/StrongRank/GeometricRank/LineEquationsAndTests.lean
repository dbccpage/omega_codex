import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.LineExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.RankTestApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.NormBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Line
open CategoryTheory Filter Topology Transport RamanujanBound Robustness
open Grand.Limit (Divisors IsConvex majorant)
open Products.Rough (shift)

variable {P : Type} [Divisors P] {d N k : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W : Deg H} {t : Generic.Test (X.self.all.axes H)} {Ω : Set P} {𝓦 : Set (P → ℝ)}
  {n : ℕ → ℕ} {h e g : ℕ → Deg H} {K ε a l₀ l₁ x : ℝ} (Λ : Line N k z W t Ω 𝓦 n h K ε a l₀ l₁) {R : Type} [Ring R] [BigLength R]

abbrev test (g : ℕ → Deg H) (i : ℕ) : Test Λ.H' := Λ.τ i ∘ₗ shift (Λ.w.up (g i))

theorem rig₀ (dom : ∀ i, Dom (X.self.all.rich H) (K • h i) (g i)) :
    Rig N k z t Λ.w n Λ.points h g Λ.p (Λ.test g) l₀ l₁ ∧ Deep X.line atTop (H := fun _ => Λ.H') (Λ.test g) (fun i => {(n i • Λ.w.K).1}) Λ.p a := by
  simpa only [Pi.zero_apply, map_zero, add_zero] using (Λ.rig (e := 0) (g := g) fun i => ⟨⟨.zero, le_rfl⟩, (add_zero (h i)).symm ▸ dom i⟩).imp_right And.left

omit [NeZero d] in
theorem _root_.FormsAsCovers.Summit.Prime.Strong.deep_one [NeZero d] {t : ℕ → Test H} {D D'} (deep : Deep X atTop (H := fun _ => H) t D h a) (nef : ∀ i, IsConvex (h i).1) (a0 : 0 ≤ a)
    (le : |x| * a ≤ 1) {l} (late : l ≤ atTop) (sub : ∀ i, D i ⊆ D' i) : Deep X l (H := fun _ => H) (x • t) D' h 1 :=
  Fine.deep_comp (s := id) (deep_times deep nef a0 le) late sub

abbrev equations (i : ℕ) : Set (P → ℝ) := StrongRankDescent.zeroSlices (Subtype.val '' Λ.w.high (n i))

variable {i : ℕ} {u : Deg H} (s : StrongRankDescent.Suits N u (Λ.w.low (n i)) {z})
include s

omit s in
theorem mem_low {v} (m : v ∈ Λ.equations i) : ∃ y ∈ ({Λ.w.B, Λ.w.K₀, W} : Set _), n i • y ∈ Λ.w.low (n i) ∧ (n i • y).1 = v ∧ Λ.w.B.1 ≤ y.1 := by
  obtain rfl | rfl := (Λ.w.zeroSlices_high (n i)).subset m
  exacts [⟨_, .inl rfl, .inl rfl, rfl, le_rfl⟩, ⟨_, .inr (.inl rfl), .inr (.inl rfl), rfl, Λ.w.eq.trans_le inf_le_right⟩]

theorem areSmall : AreSmall Y (Λ.equations i) ((N : ℝ)⁻¹ • u) := fun _ o => by
  obtain ⟨y, -, m, rfl, -⟩ := Λ.mem_low o
  exact (s.kill _ m).imp_right fun k => ⟨_, rfl, k.1, k.2⟩

theorem has [Algebra ℚ R] {E : (Y.all.axes H).Mod R} (sees : Generic.SeesOnly Y z Ω) (k : (Generic.kind Y z (n i • W)).Has u E) : (Generic.kind Y z (n i • Λ.w.B)).Has u E :=
  has_part sees s.ample k ⟨(s.kill _ (.inl rfl)).1, nsmul_le_nsmul_right (Λ.w.eq.trans_le inf_le_left) _⟩ fun p m => nsmul_le_nsmul_right (Λ.covers p m) _

theorem kills {V : GrMod (Y.all.deg H) (ModuleCat.{0} R)} {κ y} (weak : Generic.IsWeak (Y.all.rich H) κ u V) (fading : Generic.HasNarrowDenominators X z.1 Ω)
    (kind : κ = { Generic.kind Y z (n i • W) with unit := {y, (Y.all.cox H).form z} }) (large : ∃ δ > (0 : ℝ), δ • majorant ≤ u.1)
    (dom : ∀ v ∈ ({Λ.w.B, Λ.w.K₀, W} : Set _), (convex P).Dominates y.g.1 v.1) {g b : Deg H} (mem : g.1 ∈ Λ.equations i) (nef : IsConvex b.1 ∧ IsConvex (b + g).1) :
    V.act b (b + g) (Y.all.of g 1) = 0 := by
  obtain ⟨v, o, m, eq, le⟩ := Λ.mem_low mem
  obtain rfl := Subtype.ext eq
  have cy := convex_of_dominates (dom _ o); have supportCondition := dom _ (.inr (.inr rfl))
  exact weak_kills weak fading kind (s.pole _ rfl).1 ⟨(ample_of (X := X) s).nef, large⟩ ⟨(s.kill _ (.inr (.inr rfl))).1, (s.kill _ m).1⟩
    (fun p k => nsmul_le_nsmul_right ((Λ.covers p k).trans (le p)) _) nef cy (j := 2 * n i) ⟨((IsConvex.add (dom _ o).1 supportCondition.2).const_mul (n i).cast_nonneg).congr fun _ => by simp; ring,
      ((cy.add supportCondition.1).const_mul (n i).cast_nonneg).congr fun _ => by simp; ring⟩

theorem convex_row {g : Deg H} (mem : g.1 ∈ Λ.equations i) {j : ℕ} (one : 1 ≤ j) : IsConvex (j • u).1 ∧ IsConvex (j • u + g).1 :=
  have nef := (ample_of (X := X) s).nef
  ⟨nsmul_mem nef j, Nat.cast_smul_eq_nsmul ℝ j u ▸ (((Λ.areSmall (Y := X.self) s).dom mem).of_le nef ((Nat.cast_inv_le_one N).trans (Nat.one_le_cast.2 one))).1⟩

omit s in
theorem smul_mem_equations : (n i • Λ.w.K₀).1 ∈ Λ.equations i := (Λ.w.zeroSlices_high _).superset (.inr rfl)

end FormsAsCovers.Summit.Prime.Strong.Line
