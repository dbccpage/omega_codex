import Gln.GaussianModel.SteinbergRankThree.Generation.Transfer.Translation
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Splitting

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration
open GaussianFoundations Lin.Sub Maass RankTwoForms Half Lam Filter Function Finset
open scoped NNReal

def atIndex {ι : Type} [DecidableEq ι] (u : ι) : Mat Unit ι := .of fun x v => if v = u then x () else 0

theorem pow_le_iff {K : Lin} {ι : Type} [Fintype ι] [DecidableEq ι] {X : K.Sub Unit} {Y} : X.pow ι ≤ Y ↔ ∀ u, X ≤ Y.comap (atIndex u) := by
  refine ⟨fun h u x m => h (mem_pow.2 fun v => ?_), fun h x m => ?_⟩
  · simp only [atIndex, Mat.of_app]; split_ifs; exacts [m, zero_mem _]
  · convert sum_mem (t := univ) fun u _ => Lin.Sub.mem_comap.1 (h u (mem_pow.1 m u))
    ext; simp [atIndex]

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem ideal_eq_twist {ι : Type} [Fintype ι] [DecidableEq ι] (T : DisjointFramings K ι) {w : ι → ℝ} {s} (p : 0 ≤ s) (q : ∀ a, 0 ≤ w a)
    (e : ∀ a, (T a).w = w a + s) (ρ) : T.ideal ρ = T.label.T (.pi (fun a => canonical (w a)) * (Polarisation.pi fun _ => polarisation).cocycle (s / 2))
      ((fun i g z => piWeight (fun a => metric (w a)) i g z * ρ i g z) * (Polarisation.pi fun _ : ι => polarisation).weight (s / 2)) := by
  have half : 2 * (s / 2) = s := by ring
  refine Label.T_eq_of_same _ (fun γ => ?_) ?_
  · filter_upwards [eventually_all.2 fun a => canonical_add (q a) p (γ a), eventually_all.2 fun a => cocycle_polarisation (s / 2) (γ a)] with i a b
    ext z; simp [DisjointFramings.cocycle, Polarisation.cocycle_pi, e, a, b, half, prod_mul_distrib, -Polarisation.cocycle_toFun]
  · filter_upwards [eventually_all.2 fun a => metric_add (q a) p, weight_polarisation (s / 2)] with i a b g z
    simp only [DisjointFramings.metric, Polarisation.weight_pi, Pi.mul_apply, piWeight, e, a, b, half, prod_mul_distrib]; ring

variable {m : ℕ} {U : Fin m → Type} [∀ k, Inhabited (U k)] [∀ k, Fintype (U k)] {x : Point} {w : Factor m → ℝ} {A B : Gt → ℝ}
  {φ ψ : ∀ k, U k → Gt → ℝ} {s v : ℝ} {X : K.Sub Unit} {N : ∀ k, U k → K.Sub Unit}

theorem LeafKills.pow_le (h : LeafKills σ x w A B φ ψ) (T : DisjointFramings K (Factor m)) (p : 0 < s) (q : ∀ a, 0 < w a) (e : ∀ a, (T a).w = w a + s)
    (v₀ : 0 ≤ v) (v₁ : v < w none) (nef : IsNef (metric v * cellWeight (σ := σ) x B)) (a : IsSimple A) (b : ∀ k u, IsSimple (φ k u))
    (c : ∀ k u, IsSimple (ψ k u)) (l₀ : T.source.sub (T.ideal (cellOn none x A)) ≤ X)
    (l₁ : ∀ k u, T.source.sub (T.ideal (cellOn (some (.inl k)) x (φ k u))) ≤ N k u)
    (l₂ : ∀ k u, T.source.sub (T.ideal (graphWeight none (some (.inr k)) (ψ k u))) ≤ N k u) :
    (T.source.sub (T.ideal (cellOn none x B))).pow (∀ k, U k) ≤ (univ.sup fun k => (X.pow (∀ k, U k)).map (.pull fun u => update u k default)) ⊔
      inter fun u : ∀ k, U k => (univ.sup fun k => N k (u k)).comap (.pull fun _ => u) := by
  classical
  have n := Needs.eval (none : Factor m) v₀ (fun _ _ _ _ => cellWeight_smul ..) nef
  have k (d) : IsWeight (unknown (σ := σ) x A φ ψ d) ∧ (1 : Cocycle σ _ (Factor m → Γ)).Keeps (unknown x A φ ψ d) := match d with
    | (0, _) => ⟨isWeight_cellOn a .., keeps_cellOn _ _ _⟩
    | (1, _) => ⟨isWeight_cellOn (b ..) .., keeps_cellOn _ _ _⟩
    | (2, _) => ⟨(c ..).isWeight_graphWeight .., keeps_graphWeight _ _ _⟩
  have t := ideal_eq_twist T p.le (fun a => (q a).le) e
  refine pow_le_iff.2 fun u₀ => iSup₂_le ?_
  rintro _ ⟨f, ⟨-, m⟩, rfl⟩ y o
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 o
  obtain ⟨r, m, e⟩ := T.label.split _ (n.isWide (w := w) fun a => by cases a <;> simp [*]) (n.keeps_mul w)
    (fun d => (IsWeight.pi fun _ => (isMetric_metric _).1).mul (k d).1) (fun d => (Cocycle.Keeps.pi fun _ => keeps_metric _).mul_right (k d).2)
    ((h u₀).imp fun _ h => h.mono fun _ h R T => (h R T).imp fun _ h g _ => h g trivial) (half_pos p) f (t _ ▸ m)
  simp only [← t] at m
  let z (d) := (T.source.code (r d)).val y
  have m (d) : z d ∈ T.source.sub (T.ideal (unknown x A φ ψ d)) :=
    T.source.sub_mono ((Submodule.span_singleton_le_iff_mem ..).2 (m d)) ((T.source.sub_span (m d).1).ge (Lin.Map.mem_image.2 ⟨y, trivial, rfl⟩))
  refine Lin.Sub.mem_sup.2 ⟨∑ k, fun u => z (0, k, update u k default) (), sum_mem fun k o => SetLike.le_def.1 (le_sup o) ?_,
    fun u => ∑ k, (z (1, k, u) () + z (2, k, u) ()), Lin.Sub.mem_inter.2 fun u => ?_, funext fun u => ?_⟩
  · exact ⟨fun u => z (0, k, u) (), mem_pow.2 fun u => l₀ (m (0, k, u)), by simp⟩
  · rw [Lin.Sub.mem_comap]
    convert sum_mem fun k o => le_sup (f := fun k => N k (u k)) (s := univ) o (add_mem (l₁ _ _ (m (1, k, u))) (l₂ _ _ (m (2, k, u))))
    ext; simp
  · have := congr((T.source.code $(e u)).val y ())
    simp only [ite_smul, one_smul, zero_smul, Fintype.sum_prod_type, sum_ite_eq, mem_univ, ite_true, Fin.sum_univ_three] at this
    simp only [atIndex, Mat.of_app]
    split_ifs at this ⊢ <;> simpa [entry, z, sum_add_distrib, add_assoc] using this.symm

end SteinbergRankThree.CoordinateGeneration
