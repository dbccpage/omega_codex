import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Boxes
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.JetDecomposition

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Finset Stars

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι]

theorem exists_sources (L : Label K Hs Γ G) (j : ι → Cocycle σ Hs Γ) : ∃ L' : Label K Hs Γ G, L'.window = L.window ∧ Nonempty (∀ a, L'.Source (j a)) := by
  choose C p h using fun a => L.exists_dim_shrink_le (j a)
  obtain ⟨B, b⟩ := Finite.exists_le C
  obtain ⟨e, r, -⟩ := L.exists_part (c := (B ⊔ 1)⁻¹) (by positivity) (inv_le_one_of_one_le₀ le_sup_right) Set.countable_empty
  exact ⟨L.shrink e, rfl, ⟨fun a => ((L.shrink e).exists_source (j a) ((h a e).trans <| ENNReal.ofReal_le_one.2 <|
    r ▸ mul_inv_le_one_of_le₀ (le_sup_of_le_left (b a)) (by positivity)) Set.countable_empty).choose⟩⟩

variable [DecidableEq ι]

structure IsProduct {L : Label K (ι → Hs) (ι → Γ) (ι → G)} (w : ι → ℝ) (s : L.Source (.pi fun a => canonical (w a))) (T : ι → Frame K 𝔾 Point) : Prop where
  mem (a) : T a ∈ frames K
  width (a) : (T a).width = rate * w a
  disjoint : Pairwise fun a b => Disjoint (T a).sites (T b).sites
  unit : ∏ a, (T a).unit = L.unit * ∏ _ : ι, haarRatio / 2
  space : s.space = spaces T
  kernel (x) (A : ι → Profile 𝔾) : s.sub (L.boxKer univ.toList x (A ·)) = spaces T ⊓ univ.sup fun a => (T a).K (x a) (A a)

theorem isProduct (T : DisjointFramings K ι) : IsProduct (fun a => (T a).w) T.source fun a => (T a).frame := by
  have e : T.source.space = spaces fun a => (T a).frame := T.space_eq.trans (inf_univ_eq_iInf _).symm
  refine ⟨fun _ => Framing.frame_mem _, fun _ => rfl, T.disjoint, ?_, e, fun x A => (T.sub_boxKer (nodup_toList _) x _).trans ?_⟩
  · simp only [Framing.frame_unit, Cuts.cellUnit, mul_div_assoc, prod_mul_distrib, DisjointFramings.label, Apart.unit_pi]
  · simp [e, sup_univ_eq_iSup]

theorem exists_products (L : Label K Hs Γ G) (o : 1 ∈ L.window) {w w' : ι → ℝ} (p : ∀ a, 0 < w a) (q : ∀ a, 0 < w' a) :
    ∃ (L : Label K (ι → Hs) (ι → Γ) (ι → G)) (s s' T U : _), 1 ∈ L.window ∧ IsProduct (L := L) w s T ∧ IsProduct (L := L) w' s' U := by
  obtain ⟨M, e, ⟨s⟩⟩ := exists_sources L fun a => canonical (Sum.elim w w' a)
  obtain ⟨g, k, -⟩ := exists_copies ι Set.countable_empty (Set.countable_iUnion fun a => (s a).countable) Set.countable_empty (by simp)
  have l (i a) := Set.image_mono (f := g i) (Set.subset_iUnion (fun a => (s a).sites) a)
  let T : DisjointFramings K ι := ⟨fun a => ⟨M.copy (g a), w a, p a, (s (.inl a)).copy (g a)⟩, fun a b n => (k.pairwise n).mono (l ..) (l ..)⟩
  let U : DisjointFramings K ι := ⟨fun a => ⟨M.copy (g a), w' a, q a, (s (.inr a)).copy (g a)⟩, fun a b n => (k.pairwise n).mono (l ..) (l ..)⟩
  exact ⟨T.label, T.source, U.source, _, _, T.apart.window_pi.ge fun _ _ => e.ge o, isProduct T, isProduct U⟩

end SteinbergRankThree.Lam.Wronskian
