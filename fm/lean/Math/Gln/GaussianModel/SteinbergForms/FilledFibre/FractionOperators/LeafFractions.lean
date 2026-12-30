import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionBounds
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetInvariance

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf Cells
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G}

variable (L) in
structure Back where
  (home room : Set G)
  isOpen : IsOpen home
  room_mem : room ∈ 𝓝 1
  window : home * room ⊆ L.window
  moves : Set SL(n, ℚ_[ℓ])
  isCompact : IsCompact moves
  elem : G → Γ
  mem_baseRegion (g) : L.toG (elem g) * g ∈ home
  mem_moves (g) : L.toSL (elem g) ∈ moves
  eq_one : ∀ g ∈ home, elem g = 1

instance : Nonempty (Back L) := by
  classical
  have := L.topGroup
  obtain ⟨g, m⟩ := L.nonempty_window
  obtain ⟨O, N, o, a, p, b, l⟩ := mem_nhds_prod_iff'.1 (continuous_mul.tendsto' (g, (1 : G)) g (mul_one g) (L.isOpen_window.mem_nhds m))
  obtain ⟨C, c, h⟩ := L.cocompact o ⟨g, a⟩
  choose γ h k using (h · 1)
  exact ⟨O, N, o, p.mem_nhds b, mul_subset_iff.2 fun x u y v => l (mk_mem_prod u v), _, c.insert 1, fun g => if g ∈ O then 1 else γ g,
    fun g => by split <;> simp [*], fun g => by split; simp; simpa using .inr (mul_one (L.toSL (γ g)) ▸ k g), by simp +contextual⟩

namespace Back
variable (b : Back L)

def rep (x : G × Pt n) : G × Pt n := (L.toG (b.elem x.1) * x.1, L.toSL (b.elem x.1) • x.2)

theorem rep_eq {x : G × Pt n} (h : x.1 ∈ b.home) : b.rep x = x := by simp [rep, b.eq_one _ h]
theorem nonempty : b.home.Nonempty := ⟨_, b.mem_baseRegion 1⟩
theorem one_mem : 1 ∈ b.moves := by simpa only [b.eq_one _ (b.mem_baseRegion 1), map_one] using b.mem_moves (L.toG (b.elem 1) * 1)
theorem subset : b.home ⊆ L.window := (subset_mul_left _ (mem_of_mem_nhds b.room_mem)).trans b.window

end Back

variable [NeZero n] {b : Back L} {P : CellParameters G} {S : Shape} {D : Discs S} {T Z R : Set Site} {g : Equiv.Perm Site} {e : Bop K} {Y : Set (Pt n)} {ρ δ ε η t θ : ℝ}
  {φ : L.Fun} {u v c : Bop K} {x y : G × Pt n}

variable (b P D T Z g e Y ρ δ ε) in
structure SectionFractionData where
  moves : Set SL(n, ℚ_[ℓ])
  fits : Fits P S (b.moves • Y) moves
  supp : P.leaves.supp ⊆ b.room
  rank : ℝ
  rank_pos : 0 < rank
  sites : Set Site
  subset : L.sites ⊆ sites ∧ sites ⊆ T
  cut : IsProj e ∧ e.On (T \ sites)
  cell (x : G × Y) : Cell L P D sites rank (b.rep (x.1, x.2))
  close {x y : G × Pt n} {γ} : x.2 ∈ Y → y.2 ∈ Y → (L.toG γ * x.1)⁻¹ * y.1 ∈ P.leaves.step → apart y.2 (L.toSL γ • x.2) ≤ ρ →
    L.toSL (b.elem y.1 * γ * (b.elem x.1)⁻¹) ∈ moves ∧ apart (b.rep y).2 (L.toSL (b.elem y.1 * γ) • x.2) ≤ S.wide ∧ ‖y.2.base - x.2.base‖ ≤ D.inner
  err_le : 2 * n * P.err ≤ ε
  narrow : L.Fun
  on_narrow : narrow.On T
  cut_narrow : L.left e narrow = narrow
  fractionConstruction : FractionConstructionData T Z g (fun x => e * (cell x).jets) (cell · |>.read narrow) (e.rank * rank) δ ε

variable (b P D Y) in
structure Tame (t : ℝ) (φ : L.Fun) : Prop where
  tamed : ∀ z ∈ b.moves • Y, Tamed P D z t φ
  invariant : φ.Invariant (⋃ z ∈ b.moves • Y, P.ball z D.inner) fun _ => pw (t + P.depth)

theorem Back.rep_mem (b : Back L) (h : x.2 ∈ Y) : (b.rep x).2 ∈ b.moves • Y := smul_mem_smul (b.mem_moves _) h

namespace SectionFractionData
variable (M : SectionFractionData b P D T Z g e Y ρ δ ε)

theorem on_read (o : φ.On R) (l : T ⊆ R) (x) : ((M.cell x).read φ).On R := (M.cell x).on_read (M.subset.2.trans l) o
theorem cut_read (h : L.left e φ = φ) (x) : e * (M.cell x).read φ = (M.cell x).read φ := by rw [← (M.cell x).read_left φ (M.cut.2.mono fun _ => And.right), h]
theorem jets_read (h : L.left e φ = φ) (x) : e * (M.cell x).jets * (M.cell x).read φ = (M.cell x).read φ := by rw [mul_assoc, Cell.jets_read, M.cut_read h]

theorem rank_cut (o : u.On M.sites) (l : u.rank ≤ η * M.rank) : (e * u).rank ≤ η * (e.rank * M.rank) := by
  have := e.rank_nonneg
  grw [M.cut.2.rank_mul o disjoint_sdiff_left, l, mul_left_comm]

theorem rank_margin (x) : (e * (M.cell x).jets - (M.cell x).core * (e * (M.cell x).jets)).rank ≤ ε * (e.rank * M.rank) := by
  rw [((M.cell x).on_core.commute M.cut.2 disjoint_sdiff_right).left_comm, Cell.core_jets, ← mul_sub]
  exact M.rank_cut ((M.cell x).on_jets.sub (M.cell x).on_core) ((M.cell x).rank_margin.trans (mul_le_mul_of_nonneg_right M.err_le M.rank_pos.le))

open Classical in
def frac (v : Bop K) (x : G × Pt n) : L.Fun →+ Bop K :=
  if h : x.2 ∈ Y then (M.fractionConstruction.frac v (x.1, ⟨x.2, h⟩)).comp (M.cell (x.1, ⟨x.2, h⟩)).read.toAddMonoidHom else 0

theorem frac_eq (h : x.2 ∈ Y) (v φ) : M.frac v x φ = M.fractionConstruction.frac v (x.1, ⟨x.2, h⟩) ((M.cell (x.1, ⟨x.2, h⟩)).read φ) := by simp [frac, h]
theorem frac_of_not (h : x.2 ∉ Y) (v φ) : M.frac v x φ = 0 := by simp [frac, h]

theorem frac_smul (v x u φ) : M.frac v x (op u • φ) = M.frac (g • u * v) x φ := by
  by_cases h : x.2 ∈ Y <;> simp [frac, h, M.fractionConstruction.frac_mul]

theorem off_read (o : φ.On Zᶜ) (x) : ((M.cell x).read φ).On Zᶜ := M.on_read o M.fractionConstruction.disjoint.subset_compl_right x

theorem on_frac (o : φ.On (T ∪ R \ Z)) (p : v.On R) (l : Z ⊆ R) (x) : (M.frac v x φ).On R := by
  by_cases h : x.2 ∈ Y; swap; · exact M.frac_of_not h v φ ▸ .zero
  refine M.frac_eq h v φ ▸ M.fractionConstruction.on_frac _ (((M.on_read o subset_union_left _).perm g).mono (forall_mem_image.2 fun s m => ?_)) p l
  by_cases k : s ∈ T; · exact l (M.fractionConstruction.maps s k)
  obtain ⟨a, b⟩ := m.resolve_left k
  rwa [M.fractionConstruction.fix s k fun m => b (M.fractionConstruction.invol s ▸ M.fractionConstruction.maps _ m)]

theorem mul_frac (o : c.On (T ∪ Z)ᶜ) (v x φ) : c * M.frac v x φ = M.frac v x (L.left c φ) := by
  by_cases h : x.2 ∈ Y <;> simp [frac, h, M.fractionConstruction.mul_frac _ _ _ o, fun x => (M.cell x).read_left φ
    (o.mono (compl_subset_compl.2 (M.subset.2.trans subset_union_left)))]

theorem deep_read (x : G × Y) (h : Low φ ((b.rep (x.1, x.2)).1 • P.leaves.supp) (P.ball (b.rep (x.1, x.2)).2 D.outer) t) : Deep t ((M.cell x).read φ) :=
  (M.cell x).deep_of_ball M.fits (b.rep_mem x.2.2) h

theorem deep_frac (i : Deep 0 v) (h : x.2 ∈ Y → Low φ ((b.rep x).1 • P.leaves.supp) (P.ball (b.rep x).2 D.outer) t) : Deep (t - δ) (M.frac v x φ) := by
  by_cases m : x.2 ∈ Y
  exacts [M.frac_eq m v φ ▸ M.fractionConstruction.deep_frac _ i (M.deep_read _ (h m)), M.frac_of_not m v φ ▸ .zero]

theorem small_frac (i : Deep 0 v) (o : c.On (T ∪ Z)ᶜ) (r : (1 - c).rank ≤ η)
    (h : Low (L.left c φ) ((b.rep x).1 • P.leaves.supp) (P.ball (b.rep x).2 D.outer) t) : Small (t - δ) η (M.frac v x φ) :=
  ⟨(1 - c) * M.frac v x φ, (M.deep_frac i fun _ => h).of_eq (by rw [← M.mul_frac o]; noncomm_ring), (rank_mul_le_left ..).trans r⟩

theorem near {B : ℝ} {γ} (i : Deep 0 v) (o : φ.On Zᶜ) (cut : L.left e φ = φ) (p : 0 ≤ B)
    (h : Tame b P D Y (-B) φ) (k : Tame b P D Y (-B) M.narrow) (hx : x.2 ∈ Y) (hy : y.2 ∈ Y)
    (s : (L.toG γ * x.1)⁻¹ * y.1 ∈ P.leaves.step) (a : apart y.2 (L.toSL γ • x.2) ≤ ρ) :
    Small (P.err * P.depth - 5 * P.loss - 2 * (δ + B)) (4 * ε) (M.frac v y φ - M.frac v x φ) := by
  obtain ⟨f, w, c⟩ := M.close hx hy s a
  have mx := b.rep_mem hx; have my := b.rep_mem hy
  obtain ⟨u, ou, -, H⟩ := (M.cell (x.1, ⟨x.2, hx⟩)).exists_move M.fits (M.cell (y.1, ⟨y.2, hy⟩)) mx my f (by simpa [Back.rep, mul_assoc] using s)
    ((smul_set_subset_mul (b.mem_baseRegion _)).trans ((mul_subset_mul_left M.supp).trans b.window)) (by simpa [Back.rep, mul_smul] using w)
    (by simpa [Back.rep, Shtuka.sl_smul, Shtuka.base_smul] using c)
  replace H {φ} (h : Tame b P D Y (-B) φ) (c : L.left e φ = φ) : Small (-B + P.err * P.depth - 5 * P.loss) (ε * (e.rank * M.rank))
      ((M.cell (y.1, ⟨y.2, hy⟩)).read φ - u * (M.cell (x.1, ⟨x.2, hx⟩)).read φ) :=
    ⟨_, (H φ _ (h.tamed _ mx) (h.tamed _ my) ((h.invariant _).mono inter_subset_left (inter_subset_inter (subset_iUnion₂_of_subset _ my .rfl)
      (smul_set_mono (subset_iUnion₂_of_subset _ mx .rfl))) fun _ _ => le_rfl)).1.of_eq (by rw [sub_mul, mul_assoc (M.cell _).core, M.jets_read c]; abel),
      (rank_mul_le_left _ ((M.cell (y.1, ⟨y.2, hy⟩)).read φ)).trans (M.rank_margin (y.1, ⟨y.2, hy⟩))⟩
  rw [M.frac_eq hx, M.frac_eq hy]
  exact (M.fractionConstruction.near i (M.off_read o _) (M.off_read o _) (M.fractionConstruction.off (ou.mono M.subset.2)) (H k M.cut_narrow) (H h cut) (M.jets_read cut _)
    (M.deep_read _ (Low.of_le (h.tamed _ mx).outer (subset_univ _) .rfl le_rfl)) p).mono

end SectionFractionData
end SteinbergForms.Filling.Stage
