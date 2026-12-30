import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.Main
import Gln.GaussianModel.SteinbergForms.Minors.Nets.RootOperators
import Gln.GaussianModel.SteinbergForms.Minors.Nets.CoxRing
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.WidthTransfer
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.TorsionFree
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.DimensionProportionality

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Picard SteinbergForms.Lam Filter Topology Finset
open SteinbergRankThree (AdicField Bop)
open scoped NNReal

def _root_.SteinbergForms.Frames.NoTorsion {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] (S : Frames Ω G P) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (F : Forest G V E) T, F.Wide S T → ∀ v, ∀ β ≠ 0,
    letI N := univ.sup fun e => F.diag T e (F.cell e); Frame.joint T ⊓ ⨅ x, N ⊔ (T v).K x β ≤ N

variable [SteinbergForms.Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem eventually_slides : ∀ᶠ U in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (Lam.frames K) b U).Slides := Lam.Graphs.eventually_slides K

theorem eventually_noTorsion : ∀ᶠ U in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (Lam.frames K) b U).NoTorsion := Lam.Graphs.eventually_noTorsion K

@[irreducible] def reach : ℝ≥0 := Lam.graphSpread

@[irreducible] def cost : ℕ := Lam.unitThicknessEdgeWidthCost ⊔ Lam.Graphs.liftCostConstant

structure Wide (e : E → Lam.Edge V) (α : E → Cell 𝔾) (w : V → Width) : Prop where
  forest : Lam.IsForest e
  start (k) : ∃ a, (e k).start = .inl a
  sparse (k) : Lam.Sparse reach (α k).supp
  lt (v j) : cost * ∑ k, (e k).deg v * (α k).peak j < w v j

omit [Fintype V] in
theorem Wide.roomy {e : E → Lam.Edge V} {α w} (h : Wide e α w) : Lam.Graphs.Roomy w e α := ⟨h.forest, h.start, by simpa only [reach] using h.sparse, fun v j =>
  (mul_le_mul_of_nonneg_right (by simp [cost]) (sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) ((α k).peak_nonneg j))).trans_lt (h.lt v j)⟩

variable {K} (R : Minors.Roots K V) (e : E → Lam.Edge V) (α : E → Cell 𝔾) (w : V → Width)

def sec : R.pi.Sub := R.pi.sections (.pi fun a => Lam.canonical (w a))

abbrev null : R.pi.Sub := Lam.jointKer R.pi.toCuts e fun k => SetLike.coe (α k)

theorem koszul (h : Wide e α w) {n u l} {q : Fin l → σ → _} (p : 0 < u) (net : IsNet (Minors.canonicalPowerProduct₂ V n).1 u q) (f : Finset (Fin l) → R.pi.Fun)
    (m : ∀ s, f s ∈ sec R (w + #s • fun a j => n a j * u)) (z : ∀ s, kos (fun c => R.pi.times (q c)) f s ∈ null R e α) :
    ∀ᶠ d in denominators K, ∃ x : Finset (Fin l) → R.pi.Fun, ∀ s, x s ∈ sec R (w + #s • fun a j => n a j * u) ∧
      MulOpposite.op d • f s - kos (fun c => R.pi.times (q c)) x s ∈ null R e α := h.roomy.koszul R.pi net p f m z

theorem exists_framings (p : ∀ a, (w a).Pos) : ∃ T : Lam.DisjointFramings K V, (∀ a, (T a).w = w a) ∧
    ∀ {E : Type} [Fintype E] (e : E → Lam.Edge V) (α : E → Cell 𝔾), Lam.IsForest e →
      dim ((sec R w).map (null R e α).mkQ) = .ofReal ((∏ a, Lam.cellUnit (R.label a).toCuts / Lam.cellUnit (T a).label.toCuts) *
        exc T.source.space (T.source.sub (Lam.jointKer T.label.toCuts e fun k => SetLike.coe (α k)))) :=
  (Lam.Graphs.exists_framings R.label R.apart p).imp fun _ h => ⟨h.1, fun e _ => h.2 e _⟩

theorem exists_move {k a b} (ends : e k = ⟨.inl a, b⟩ ∨ e k = ⟨.inl b, a⟩) {v ε : Width} (_ : 0 ≤ v) (l : ε.Pos) :
    ∃ M : Submodule (Bop K)ᵐᵒᵖ (R.pi.Fun × R.pi.Fun), (∀ f, IsTimes f → ∀ x ∈ M, (R.pi.times f x.1, R.pi.times f x.2) ∈ M) ∧
      ∀ w w', Wide e α w → Wide e α w' → w' + Pi.single a v = w + Pi.single b (v + ε) → ∀ s ∈ sec R w,
        (∀ᶠ d in denominators K, ∃ t ∈ sec R w', (MulOpposite.op d • s, t) ∈ M) ∧ ∀ t ∈ sec R w', (s, t) ∈ M → (s ∈ null R e α ↔ t ∈ null R e α) :=
  (Lam.Graphs.exists_move R.pi α ends l).imp fun _ h => ⟨h.1, fun w w' a b c s m => (h.2 w w' a.roomy.nonneg b.roomy c s m).imp_right fun h t _ => h t⟩

structure IsScalar (v : V → Width) (f : σ → (V → LeafGroup) → (V → Hs₂) → Cl) : Prop extends IsTimes f where
  nonneg : 0 ≤ v
  smul (γ g) : IsNull fun i z => f i g z - Cocycle.pi (fun a => Lam.canonical (v a)) γ i z * f i (γ⁻¹ • g) (γ⁻¹ • z)
  off (i g g' z z') : (∀ a, v a ≠ 0 → g a = g' a ∧ z a = z' a) → f i g z = f i g' z'

theorem exists_lift {k a b} (h : Wide e α w) (ends : e k = ⟨.inl a, b⟩) (leaf : ∀ k, (e k).start ≠ .inl b) {κ : ℝ} (p : 0 < κ) :
    ∃ (n : V → Fin 2 → ℕ) (u : ℝ) (l : ℕ) (q : Fin l → σ → _), 0 < u ∧ IsNet (Minors.canonicalPowerProduct₂ V n).1 u q ∧
      (∀ v j, n v j * u ≤ if v = a ∨ v = b then cost * w b j else κ) ∧ ∀ c, ∀ δ > 0, ∃ Φ : ∀ w', sec R w' →ₗ[(Bop K)ᵐᵒᵖ] R.pi.Fun,
        ∀ w' ≥ w, w' b = w b → ∀ s : sec R w', Φ w' s ∈ sec R (w' + fun a j => n a j * u) ∧
          Φ w' s - R.pi.times (q c) s ∈ (e k).ker R.pi.toCuts (SetLike.coe ((α k).lower δ)) ∧
          (s.1 ∈ null R e α → Φ w' s ∈ null R (fun x : {x // x ≠ k} => e x) fun x => α x) ∧
          ∀ v f (t : sec R (w' + v)), IsScalar v f → v b = 0 → t.1 = R.pi.times f s → Φ (w' + v) t = R.pi.times f (Φ w' s) := by
  obtain ⟨n, u, l, q, o, net, le, lift⟩ := h.roomy.exists_lift R.pi ends leaf p
  refine ⟨n, u, l, q, o, net, fun v j => (le v j).trans ?_, fun c δ o => (lift c δ o).imp fun Φ k w' l eq s => ?_⟩
  · split_ifs; exacts [mul_le_mul_of_nonneg_right (by simp [cost]) (h.roomy.nonneg b j), le_rfl]
  obtain ⟨x, y, z, k⟩ := k w' l eq s
  exact ⟨x, y, z, fun v f t h zero => k v h.nonneg f t h.1 h.smul (fun i g z y => h.off i g g _ _ fun a n =>
    ⟨rfl, Function.update_of_ne (fun e : a = b => n (e ▸ zero)) ..⟩) zero⟩

end SteinbergForms.Scalar
