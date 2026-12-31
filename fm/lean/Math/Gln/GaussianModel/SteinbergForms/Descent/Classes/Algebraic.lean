import Gln.GaussianModel.SteinbergForms.Descent.Classes.Mean
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Limit
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Basic
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.SmallCellSpan

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Descent.Points
open Nullstellensatz (FlatExt SeparablyClosed)

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
  [Tensor K] [Complete K] [IsRich K] {j : PartialFieldEmb F.const K} {e : G → ℝ} {r : ℕ} {W : Set G}

theorem Bundles.exists_small (flat : FlatExt F.const.incl) (n : Integrable e) {y : Fin r → Cyc K F} (b : Bundles j y) (det : (gram j e y y).det ≠ 0) (w : W ∈ 𝓝 1) :
    ∃ z : Fin r → Cyc K F, Bundles j z ∧ (∀ a, (z a).cell.supp ⊆ W) ∧ (gram j e y z).det ≠ 0 := by
  obtain ⟨N, _, _, _, X, x, i, fr, a⟩ := exists_ext flat j
  let R := overOf (x.toHom F) (x.target_like fr.le) a
  have := R.like.smooth
  obtain ⟨v, b⟩ := b.eventually.exists
  have eq {z u} (c : IsBundle j z u) (a) := ((b a).mono (le_max_left v u)).pair_eq (e := e) (c.mono (le_max_right ..)) R
  let s := (fun z a => pair j e (y a) z) '' {z | (∃ u, z.IsBundle j u) ∧ z.cell.supp ⊆ W}
  have top : Submodule.span ℝ s = ⊤ := by
    by_contra no
    obtain ⟨φ, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 no)
    obtain ⟨c, h⟩ : ∃ c : Fin r → ℝ, ∀ x, φ x = ∑ a, c a * x a := ⟨_, fun x => (φ.pi_apply_eq_sum_univ x).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)⟩
    suffices c = 0 from ne (LinearMap.ext fun x => by simp [h, this])
    refine Matrix.eq_zero_of_vecMul_eq_zero det (funext fun k => ?_)
    simp only [Matrix.vecMul, dotProduct, gram, Matrix.of_apply, eq (b k)]
    refine Cycle.Joint.sum_pair_eq_zero (fun a => (b a).sheaf R) n w (fun Z u z small => ?_) ((b k).sheaf R)
    obtain ⟨T, m, t⟩ := z.within.mem (); obtain ⟨A, -, l⟩ := z.const
    obtain ⟨Z, rfl⟩ : ∃ Y, R.sheaf Y = Z := ⟨⟨T, Z.cell (), A, m⟩, Sheaf.ext (funext fun _ => t) rfl l⟩
    simpa only [LinearMap.mem_ker, h, eq ⟨R, z⟩] using le (Submodule.subset_span ⟨Z, ⟨⟨u, R, z⟩, small⟩, rfl⟩)
  have := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  rw [top, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨f, m, -, ind⟩ := this
  choose z m h using m
  obtain rfl := funext h
  exact ⟨z, (m · |>.1), (m · |>.2), ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 ind)).ne_zero⟩

namespace FlatRankLe
variable (h : FlatRankLe j e r) (s : ∀ g, e g⁻¹ = e g) (n : Integrable e) (cl : SeparablyClosed K)
include h s n cl

theorem exists_imitation {N : Lin} [Tensor N] [Complete N] [IsRich N] {i : SitedFieldEmbedding K N} (f : FlatExt i) {y : Fin r → Cyc N F} (by' : Bundles (i.compPartialFieldEmb j) y)
    (det : (gram (i.compPartialFieldEmb j) e y y).det ≠ 0) : ∃ (I : Type) (𝒰 : Ultrafilter I) (z : Fin r → Cyc (FieldUltrapower 𝒰 K) F),
      Bundles ((udiag 𝒰 K).compPartialFieldEmb j) z ∧ (gram ((udiag 𝒰 K).compPartialFieldEmb j) e z z).det ≠ 0 := by
  obtain ⟨v, b⟩ := by'.eventually.exists
  choose U u valid using fun a => (b a).exists_valid
  obtain ⟨k, keeps⟩ := exists_marks (eventually_all.2 fun a => (b a).eventually)
  choose T t o using fun n => exists_on (k n).sub
  obtain ⟨R, c, inf, off⟩ := Absolute.exists_hidden ((Set.countable_iUnion u).union (Set.countable_iUnion fun n => (t n).union (k n).countable))
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left, Set.disjoint_union_right, Set.disjoint_iUnion_right, disjoint_comm (b := R)] at off
  obtain ⟨I, 𝒰, _, m, A, bury⟩ := exists_mod f c inf
  obtain ⟨X⟩ : Nonempty (F.Over ((udiag 𝒰 K).compPartialFieldEmb j)) := inferInstance
  replace o (n) := On.mono (o n) (off.2 n).1.subset_compl_left
  have bz (a) : ((y a).at' (m (y a).rel)).IsBundle _ _ := ⟨X, keeps ⟨X, m.toPartialRankEmbedding⟩ (fun n => ⟨o n,
    On.mono (m.on (o n) (k n).on) (Set.union_subset (off.2 n).2.subset_compl_right le_rfl), fun A _ e => e ▸ m.const (i.on_iff.1 (e ▸ o n :))⟩) a⟩
  have bz' : Bundles _ _ := fun a => ⟨_, bz a⟩
  refine ⟨I, 𝒰, _, bz', ?_⟩
  obtain ⟨_, t⟩ := A.support_nonempty (.id _)
  obtain ⟨p, -, fp, -⟩ := A.exists_flat t
  have flat := (SteinbergRankThree.Descent.flatExt_udiag K 𝒰).trans fp
  have left : Agrees _ p.left ((p.right.comp (udiag 𝒰 K)).compPartialFieldEmb j) := agrees_of_eq j p.comm
  have right := agrees_of_eq j (σ := p.right) (i := udiag 𝒰 K) rfl
  rw [← bz'.gram_map bz' right]; rw [← by'.gram_map by' left] at det
  refine (h flat).det_self s (bz'.map right) (by'.map left) (ne_of_eq_of_ne (congrArg _ (Matrix.ext fun a a' => ?_)) det)
  replace b (a) := (b a).mono (le_size (G := G) (ι := Unit))
  obtain ⟨π, V, cv, d, q⟩ := ((b a').map left).exists_apart (c.union (u a))
  have bq := ((b a').map left).move π
  refine (pair_move π).symm.trans (.trans (pair_imitation A m bury (d.mono_left Set.subset_union_right) ((off.1 a).union_right (d.mono_left Set.subset_union_left))
    n (valid a) q ((c.union (u a)).union cv) (b a) (bz a) bq fun x fx => ?_) (pair_move π))
  have y := agrees_of_eq j (σ := x.right) (i := p.right.comp (udiag 𝒰 K)) rfl
  rw [← ((b a).map left).pair_map bq y, pair_comm s, pair_comm s (z := .map (.map _ p.left) _)]
  exact h.pair_conj s n cl (flat.trans fx) x.comm (ρ' := x.right.comp p.left) (congrArg x.right.comp p.comm) (bq.map y) (b a)

theorem exists_algebraic (flat : FlatExt F.const.incl) {𝒰 : Ultrafilter ℕ} (le : (𝒰 : Filter ℕ) ≤ atTop) (w : W ∈ 𝓝 1) : ∃ (k : ℕ) (y : Fin k → Cyc (FieldUltrapower 𝒰 K) F),
    FlatRankLe j e k ∧ Bundles ((udiag 𝒰 K).compPartialFieldEmb j) y ∧ (gram ((udiag 𝒰 K).compPartialFieldEmb j) e y y).det ≠ 0 ∧ ∀ a, (y a).cell.supp ⊆ W := by
  obtain ⟨k, h, N, _, _, _, i, y, f, b, det⟩ := h.exists_basis s
  obtain ⟨I, 𝒱, y, b, det⟩ := h.exists_imitation s n cl f b det
  obtain ⟨y, -, b, eq⟩ := b.exists_sequence n le
  obtain ⟨z, c, small, det⟩ := b.exists_small flat n (eq ▸ det) w
  have r := h (SteinbergRankThree.Descent.flatExt_udiag K 𝒰)
  exact ⟨k, z, h, c, r.det_self s c b (by rwa [gram_comm s, Matrix.det_transpose]), small⟩

end FlatRankLe
end SteinbergForms.Cyc
