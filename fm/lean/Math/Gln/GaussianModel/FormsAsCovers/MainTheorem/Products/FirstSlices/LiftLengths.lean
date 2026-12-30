import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.FormulaChains
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.LiftRanks

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E₀ E E₁ E' : Stage F} (K : Rounding F.first)
  {s g : Point} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {θ : ℚ≥0} {c : Fin m → ℝ}

theorem Lift.breadth_hom (L : Lift s m C ν E E') (c : Lat.Copy E₀ E) (σ n) (a : Deg H) (p : IsConvex a.1) :
    breadth (fun n => L.hom σ (corner c n)) n a = lifted (ν σ n) (E₀.sheaf n).cx a / E₀.unit n := by
  have := E.pos n; have := E₀.pos n
  refine (congrArg (· / _) ((L.raise σ n).length_range_lift_hom (w := E.unit n / E₀.unit n) (E.isSheaf n) (F.convex_deg s n) (corner c n) (E₀.sheaf n) (fun b q =>
    ⟨LinearMap.ext ((isLike_corner c).1 n b q), ((div_eq_iff (E.pos n).ne').1 ((isLike_corner c).2 n q)).trans (div_mul_comm ..)⟩) p)).trans ?_
  rw [L.unit]; field_simp

variable {K} in
theorem Early.exists_shows {c : Lat.Copy E E'} {N : (K.on E).Sub} (h : Early g N) (prep : c.IsPrepared) : ∃ R, ∀ t, Shows c (g + t) N R := by
  induction h with
  | sup _ _ x y => exact let ⟨_, x⟩ := x; let ⟨_, y⟩ := y; ⟨_, fun t => (x t).sup (y t)⟩
  | @gen g₀ δ t N e _ pos mem gen =>
    choose R eq using fun n => (prep n).exists_true (κ := Fin (K.q n)) (Z := N n) (b := F.deg g n) (Rough.convex_smul (F.convex_deg g₀ n) mem.1.le)
      ((congrArg _ (by rw [← e, F.deg_add]; module)).mp ((F.ample_of_rest (pos _) (E.Y n) n).add (show (1 - t) • F.deg g₀ n ∈ _ from Rough.convex_smul (F.convex_deg g₀ n) (sub_nonneg.2 mem.2.le))))
    refine ⟨R, fun u => tendsto_const_nhds.congr fun n => ?_⟩
    rw [eq n _ (F.convex_le le_self_add n), gen n, Rough.subspaceDist, Rough.ex, Rk.real_eq_zero le_rfl, add_zero, zero_div]

variable {K} in
theorem IsInner.exists_isCopy {c : Lat.Copy E E'} {π I N} (h : IsInner (K.family E) g I N) (l : I ≤ crown K π) (_ : IsProj π) (prep : c.IsPrepared) : ∃ R, IsCopy K c π g N R :=
  let ⟨_, k⟩ := h.early.exists_shows prep; ⟨_, h.isCopy l k⟩

variable (ν θ c C) in
def Measures (K' : Rounding F.second) (Λ : ℚ≥0) (e : ℕ) (a : ℚ≥0) (w : Finset Point) (T : Finset ℚ≥0) (b r : ℚ≥0) (B : Finset ℚ≥0) (A : ℝ) : Prop :=
  ∀ ⦃E₀ E E₁ E' : Stage F⦄ (c₀ : Lat.Copy E₀ E) ⦃c₁ : Lat.Copy E E₁⦄ (L : Lift (θ • ray) m C ν E₁ E') ⦃D : ι → Deg H⦄ (x : Fin (e + 1) → (K.on E).Scalar ((1 : ℚ≥0) • ray)) ⦃N R ξ⦄,
    (∀ n, 0 ≤ (D n).1 ∧ Model.Over.Kills (E₀.M n) (D n) ∧ Transport.Dom (X.self.all.rich H) (F.deg ray n) (D n)) →
    c₁.IsPrepared → 0 < ξ → IsCopy K (c₁.trans L.copy) (corner c₀) (apex a 1 + (1 : ℚ≥0) • ray) N R →
    IsTrue (K.family E) (apex a 2⁻¹ + (1 : ℚ≥0) • ray) N →
    (∀ s ∈ ({0, 1} : Finset ℚ≥0), ∀ t ≤ r, ∀ b ∈ B, fault x (apex (a + s) (2⁻¹ + t) + b • ray) (N ⊓ part K (corner c₀)) (part K (corner c₀)) ≤ ξ) →
      Measured K L c₁ (corner c₀) D c w (apex a 1 + b • ray) T K' Λ N R (A * ξ)

end FormsAsCovers.Summit.Products.First
