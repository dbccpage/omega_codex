import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Regrading
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Main

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.NefGradedModule
open CategoryTheory Numbers RegularModule
universe u
variable {M M' : Weights} {R : Type u} [Ring R] {P T : NefGradedModule M R}

theorem IsTower.map {n w} {s : Fin n → M'.S} (h : IsTower w s) (f : M'.Hom M) : IsTower (f.up ∘ w) (f.ring ∘ s) := by
  obtain ⟨a, μ, k, rfl⟩ := h
  exact ⟨f.up a, f.up μ, f.net k, by simp [Function.comp_def]⟩

theorem Supported.comap {f : M'.Hom M} {δ} (h : P.Supported (f.ψ δ)) : (P.comap f).Supported δ :=
  h.imp fun n h a b e => by simpa using h (f.up a) (f.up b) (by simpa [f.wt] using congrArg f.φ e)

variable [Length R]

theorem Regular.comap (h : P.Regular) (f : M'.Hom M) : (P.comap f).Regular := .of_tower fun t => h.tower (t.map f)

theorem Grows.comap {c d n} (h : P.Grows d n) {f : M'.Hom M} (l : ∀ μ ∈ c, f.φ μ ∈ d) : (P.comap f).Grows c n := fun a μ m => by
  have := h (f.up a) (f.up μ) (l _ m)
  simp only [← map_nsmul, ← map_add] at this; exact this

theorem Good.comap (h : P.Good) (f : M'.Hom M) : (P.comap f).Good :=
  ⟨h.regular.comap f, fun _ => h.finite _, .comap (f.unit ▸ h.torsion), fun m => let ⟨_, k, l⟩ := f.cones m; (h.grows k).comap l⟩

theorem Flat.comap (h : T.Flat) (f : M'.Hom M) : (T.comap f).Flat := by
  have x {n w} {s : Fin n → M.S} : IsTower w s → LinearMap.ker (kos T w s) ≤ LinearMap.range (kos T w s) := by
    rintro ⟨a, μ, k, rfl⟩; exact h.exact a μ s k
  have g {a b : M'.nef} {δ} (p : 0 ≤ δ) (e : b - a = M'.wt δ) : ∃ Q : NefGradedModule M' R, Q.Good ∧ ((T.comap f).quot a b).length = Q.length := by
    obtain ⟨i⟩ := shift_zero T ▸ quot_comap T f (one_mem_sub p e) 0
    exact ⟨_, (h.good (f.nonneg p) (f.up_sub e 0)).comap f, funext fun c => len_top_congr (isoApp i c)⟩
  refine ⟨fun a μ _ _ k => x (IsTower.map ⟨a, μ, k, rfl⟩ f), fun {a b _} p e => ?_, fun p e => ?_, fun p e m => ?_⟩
  · simpa using h.injective (a := f.up a) (b := f.up b) (f.nonneg p) (by simpa using f.up_sub e 0)
  · obtain ⟨Q, q, e⟩ := g p e; exact e ▸ q.finite 0
  · obtain ⟨Q, q, e⟩ := g p e; rw [Grows, e]; exact q.grows m

end SteinbergRankThree.Bundles.Curves.NefGradedModule
