import Gln.GaussianModel.SteinbergForms.Lamination.Forests.EdgeWeights
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellKernels
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι κ κ' : Type}

def unitThicknessEdgeWidthCost : ℕ := 10 * graphTwist

def Edge.Holds (e : Edge V) (ψ : Cell 𝔾) (δ : D'ˣ) (g : V → LeafGroup) (t : Width) : Prop := ∃ ε, e.dist ε = e.dist δ ∧ (e.addr ε g, t) ∈ ψ

def Edge.deg [DecidableEq V] (e : Edge V) (v : V) : ℕ := e.start.elim (fun u => if u = v then 1 else 0) 0 + if e.tip = v then 1 else 0

variable [Fintype V]

structure Needs (w : V → Width) (ρ : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0) : Prop where
  nonneg : 0 ≤ w
  keeps : (1 : Cocycle σ (V → Hs₂) (V → Γ)).Keeps ρ
  isNef : IsNef fun i g z => piWeight (fun a => metric (w a)) i g z * ρ i g z

theorem Needs.one : Needs (σ := σ) (V := V) 0 1 := ⟨le_rfl, .const 1, by simpa [piWeight] using IsNef.one⟩

theorem Needs.isWeight {w : V → Width} {ρ : σ → _} (h : Needs w ρ) : IsWeight ρ := by
  convert h.isNef.1.div (IsMetric.pi fun a => isMetric_metric (w a)) using 4
  exact (mul_div_cancel_left₀ _ (prod_pos fun _ _ => metric_pos ..).ne').symm

def localSum (L : Cuts K (V → Hs₂) (V → LeafGroup)) (e : ι → Edge V) (c : κ → ι → Cell 𝔾) : L.Sub where
  carrier := {s | ∀ (S : Finset ι) (δ : ι → D'ˣ) (t : ι → Width), ∀ᶠ Z in L.fine, (∀ x, ∃ k ∈ S, (e k).Holds (c x k) (δ k) Z.pt (t k)) →
    L.only Z.set s ∈ ⨆ k ∈ S, L.boxIdeal ((e k).dist (δ k)) (t k)}
  zero_mem' := by simp
  add_mem' a b S δ t := by filter_upwards [a S δ t, b S δ t] with Z a b h; rw [map_add]; exact add_mem (a h) (b h)
  smul_mem' c _ a S δ t := by filter_upwards [a S δ t] with Z a h; rw [map_smul]; exact Submodule.smul_mem _ c (a h)

variable {L : Cuts K (V → Hs₂) (V → LeafGroup)} {e : ι → Edge V} {c : κ → ι → Cell 𝔾} {c' : κ' → ι → Cell 𝔾}

omit [Fintype V] in
theorem IsForest.ne (h : IsForest e) (k) : (e k).start ≠ .inl (e k).tip := fun n => (h.depth.choose_spec k _ n).false

theorem localSum_inf : localSum L e c ⊓ localSum L e c' ≤ localSum L e fun x : κ × κ' => c x.1 ⊔ c' x.2 := fun s h S δ t => by
  filter_upwards [h.1 S δ t, h.2 S δ t] with Z a b l
  by_contra n
  have a := mt a n; have b := mt b n; push Not at a b
  obtain ⟨⟨x, a⟩, y, b⟩ := And.intro a b
  obtain ⟨k, o, ε, d, h | h⟩ := l (x, y)
  exacts [a k o ⟨ε, d, h⟩, b k o ⟨ε, d, h⟩]

theorem localSum_mono (h : ∀ x, ∃ y, c' y ≤ c x) : localSum L e c ≤ localSum L e c' := fun _ k S δ t => (k S δ t).mono fun _ k l => k fun x =>
  let ⟨y, h⟩ := h x; (l y).imp fun k => .imp_right (Exists.imp fun _ => .imp_right (h k ·))

variable [DecidableEq V]

variable (L) in
theorem Edge.fine_holds (e : Edge V) (h : e.start ≠ .inl e.tip) (ψ δ t) :
    ∀ᶠ Z in L.fine, e.Holds ψ δ Z.pt t → ∃ ε, e.dist ε = e.dist δ ∧ ∀ g ∈ Z.set, (e.addr ε g, t) ∈ ψ := by
  obtain ⟨y⟩ : Nonempty (V → Hs₂) := inferInstance
  obtain ⟨R, r⟩ := exists_region (update y e.tip (e.base δ y))
  obtain ⟨E, k⟩ := e.finite_near ψ.isCompact_supp L.bounded R
  filter_upwards [E.eventually_all.2 fun ε _ => fine_mem (ψ.isOpen.preimage ((e.continuous_addr ε).prodMk (continuous_const (y := t)))).measurableSet]
    with Z s ⟨ε, a, b⟩
  exact ⟨ε, a, fun g o => (s ε (k _ (subset_closure (Z.subset Z.mem)) _ r ε (Cell.mem_supp b) fun j => by rw [a]; simp [dist, e.base_update h]) g o).2 b⟩

theorem IsForest.le_localSum (h : IsForest e) (c : κ → ι → Cell 𝔾) (x) : ⨅ k, (e k).ker L (c x k) ≤ localSum L e c := fun s o S δ t => by
  filter_upwards [S.eventually_all.2 fun k _ => (e k).fine_holds L (h.ne k) (c x k) (δ k) (t k)] with Z f l
  obtain ⟨k, a, b⟩ := l x
  obtain ⟨ε, d, b⟩ := f k a b
  exact mem_biSup k a (d ▸ Edge.mem_ker.1 ((Submodule.mem_iInf _).1 o k) ε _ _ Z.measurable b)

theorem IsForest.jointKer_le [DecidableEq ι] (h : IsForest e) (ψ : ι → Cell 𝔾) : jointKer L e (ψ ·) ≤ localSum L e fun k => Pi.single k (ψ k) := fun s o S δ t => by
  filter_upwards [S.eventually_all.2 fun k _ => (e k).fine_holds L (h.ne k) (ψ k) (δ k) (t k)] with Z f l
  replace l (k) : k ∈ S ∧ (e k).Holds (ψ k) (δ k) Z.pt (t k) := by
    obtain ⟨x, a⟩ := l k
    obtain rfl | n := eq_or_ne x k; exacts [by simpa using a, a.2.elim fun _ h => ((Pi.single_eq_of_ne (M := fun _ => Cell 𝔾) n _).le h.2).elim]
  choose ε a b using fun k => f k (l k).1 (l k).2
  simp only [jointKer, Submodule.mem_iInf, Submodule.mem_comap] at o
  simpa [a, (l _).1] using o ε t _ Z.measurable fun g o k => b k g o

namespace DisjointFramings
variable (T : DisjointFramings K V)

def ofEdge (e : Edge V) (ψ : Cell 𝔾) : K.Sub Unit := T.source.sub (e.ker T.label.toCuts ψ)

def sectionsIn (ρ : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0) : T.label.Sub := T.label.T T.cocycle fun i g z => T.metric i g z * ρ i g z

theorem isMetric : IsMetric T.metric := .pi fun _ => isMetric_metric _
theorem keeps : T.cocycle.Keeps T.metric := .pi fun _ => keeps_metric _
@[simp] theorem sectionsIn_one : T.sectionsIn 1 = T.label.sections T.cocycle := by simpa [sectionsIn] using Label.T_eq_sections T.isMetric T.keeps

structure Fits [Fintype ι] (e : ι → Edge V) (α : ι → Cell 𝔾) (w : V → Width := 0) : Prop where
  forest : IsForest e
  out : ∃ c : ι → ℕ, (∀ k, (e k).Bears (α k).supp (c k)) ∧ ∀ v j, w v j + unitThicknessEdgeWidthCost * ∑ k, (e k).deg v * (c k * (α k).peak j) < (T v).w j

theorem fits_of_sparse [Fintype ι] {α : ι → Cell 𝔾} (h : IsForest e) (s : ∀ k, Sparse graphSpread (α k).supp)
    (l : ∀ v j, unitThicknessEdgeWidthCost * ∑ k, (e k).deg v * (α k).peak j < (T v).w j) : T.Fits e α :=
  ⟨h, 1, fun k => (e k).bears_of_sparse (α k).isCompact_supp (s k), fun v j => by simpa using l v j⟩

end DisjointFramings
end SteinbergForms.Lam
