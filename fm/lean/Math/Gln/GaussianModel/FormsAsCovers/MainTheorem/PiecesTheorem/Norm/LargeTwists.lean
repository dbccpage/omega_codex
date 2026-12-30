import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GenericLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.LinearGrowth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.ComplexAlongPencils

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Filter Topology Transport Submodule
open Products.Rough (HasLengths ex dm pre hom_act pt length_range_pt_eq_rank length_top_rowModule dim_range_eq_sub_dim_ker ex_map ex_map_le ex_mono ex_of_le ex_eq ex_triangle)
open Products.Rough.Remote (Agrees missed)
open Products (GradedSubmodules)
open Transport.Frame (rowsOf rowModuleFunctor irreg gauge_eq)
open Language.Thick (coh)
open FormsAsCovers.Tests.Mods (row res ext_res)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {Q : 𝔸.Mod Kᵐᵒᵖ} {p : M ⟶ rowsOf Q} {Z : GradedSubmodules M} {a b u v : G} {δ ε : ℝ} {f g : G → ℝ}

variable (f a u v) in
def IsAsymptoticToArea : Prop := ∃ r, Tendsto (fun t : ℕ × ℕ => f (a + t.1 • u + t.2 • v) / (t.1 * t.2)) atTop (𝓝 r)

theorem IsAsymptoticToArea.sub : IsAsymptoticToArea a u v f → IsAsymptoticToArea a u v g → IsAsymptoticToArea a u v fun c => f c - g c | ⟨_, x⟩, ⟨_, y⟩ => ⟨_, (x.sub y).congr fun _ => (sub_div ..).symm⟩

theorem IsAsymptoticToArea.eventually (h : IsAsymptoticToArea a u v f) (lt : δ < ε) (le : ∃ᶠ t : ℕ × ℕ in atTop, f (a + t.1 • u + t.2 • v) ≤ δ * (t.1 * t.2)) :
    ∀ᶠ t : ℕ × ℕ in atTop, f (a + t.1 • u + t.2 • v) ≤ ε * (t.1 * t.2) := by
  obtain ⟨r, h⟩ := h
  have pos : ∀ᶠ t : ℕ × ℕ in atTop, (0 : ℝ) < t.1 * t.2 := (eventually_ge_atTop 1).mono fun _ l => mod_cast Nat.mul_pos l.1 l.2
  filter_upwards [pos, h.eventually_le_const ((le_of_tendsto_of_frequently h ((le.and_eventually pos).mono fun _ k => (div_le_iff₀ k.2).2 k.1)).trans_lt lt)] with t p using (div_le_iff₀ p).1

open Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods in
theorem IsPencil.subadditive (h : IsPencil 𝔸 u) (Q : 𝔸.Mod Kᵐᵒᵖ) (a) (i j : ℕ) : Tests.Mods.row Q (a + (i + j) • u) ≤ Tests.Mods.row Q (a + i • u) + Tests.Mods.row Q (a + j • u) + Tests.Mods.row Q a := by
  obtain ⟨x, y, rfl, deg, no⟩ := h
  have avoids : Tests.Mods.Avoids y (res (x ^ i) Q).obj := Tests.Mods.avoids_of_nil (z := x) (Set.pair_comm .. ▸ no) <|
    let ⟨n, k⟩ := Grand.GradedComplexes.nil_iff.1 (nil_cone (x ^ i) Q.obj); Grand.GradedComplexes.nil_iff.2 ⟨i * n, by rwa [pow_mul]⟩
  have same : Function.Periodic (Tests.Mods.row (res (x ^ i) Q)) x.g := fun c => deg ▸ (((isSize_row c).iso avoids.iso).trans Tests.Mods.row_tw).symm
  have A := (isSize_row (a + j • x.g)).le_add (ext_res (x ^ i) Q); have B := (isSize_row a).le₃ (ext_res (x ^ i) Q)
  simp only [Tests.Mods.row_tw, same.nsmul _ _, show (x ^ i).g = i • x.g from rfl] at A B
  rw [add_comm i, add_smul, ← add_assoc]; linarith

theorem isAsymptoticToArea_row (x : IsPencil 𝔸 u) (y : IsPencil 𝔸 v) : IsAsymptoticToArea a u v (row Q) := by
  have pos (a) : 0 ≤ row Q a := Tests.Mods.row_nonneg
  obtain ⟨r, lim, -⟩ := Prime.Yoneda.exists_rate (c := fun i j => row Q (a + i • u + j • v) + (row Q (a + i • u) + row Q (a + j • v) + row Q a))
    (fun _ _ => by grw [← pos, ← pos, ← pos, ← pos]; simp) (fun n _ i _ j _ => by
      simp only [add_right_comm a _ (n • v)]; linarith [x.subadditive Q a i j, x.subadditive Q (a + n • v) i j])
    fun n _ i _ j _ => by linarith [y.subadditive Q a i j, y.subadditive Q (a + n • u) i j]
  suffices Tendsto (fun t : ℕ × ℕ => (row Q (a + t.1 • u) + row Q (a + t.2 • v) + row Q a) / (t.1 * t.2)) atTop (𝓝 0) from ⟨_, (lim.sub this).congr fun _ => by ring⟩
  refine squeeze_zero' (g := fun t => 2 * (row Q a + row Q (a + u)) / t.2 + (3 * row Q a + 2 * row Q (a + v)) / t.1)
    (.of_forall fun _ => div_nonneg (add_nonneg (add_nonneg (pos _) (pos _)) (pos _)) (by positivity)) ((eventually_ge_atTop 1).mono fun t l => ?_) ?_
  · have i : (1 : ℝ) ≤ t.1 := mod_cast l.1; have j : (1 : ℝ) ≤ t.2 := mod_cast l.2
    have := pos a; have := pos (a + u); have := pos (a + v)
    grw [x.row Q a, y.row Q a, show (t.1 + 1 : ℝ) ≤ 2 * t.1 by linarith, show (t.2 + 1 : ℝ) ≤ 2 * t.2 by linarith]
    field_simp; nlinarith
  rw [← prod_atTop_atTop_eq, ← add_zero (0 : ℝ)]
  exact ((tendsto_const_div_atTop_nhds_zero_nat _).comp tendsto_snd).add ((tendsto_const_div_atTop_nhds_zero_nat _).comp tendsto_fst)

theorem missed_eq (a) : missed p a = row Q a - ex ⊤ (p.app a).hom.ker := by
  rw [missed, irreg, Products.Rough.cokerLen, ex_of_le le_top, ex_of_le le_top, dim_range_eq_sub_dim_ker, length_top_rowModule]; ring

theorem eventually_agrees (x : IsPencil 𝔸 u) (y : IsPencil 𝔸 v) (rated : ∀ Z : GradedSubmodules M, IsAsymptoticToArea a u v (ex ⊤ <| Z.1 ·)) (lt : δ < ε)
    (h : ∃ᶠ t : ℕ × ℕ in atTop, Agrees p (a + t.1 • u + t.2 • v) (Z.1 _) (δ * (t.1 * t.2))) : ∀ᶠ t : ℕ × ℕ in atTop, Agrees p (a + t.1 • u + t.2 • v) (Z.1 _) (ε * (t.1 * t.2)) := by
  have two (U V : GradedSubmodules M) : IsAsymptoticToArea a u v fun c => ex (U.1 c) (V.1 c) := by
    convert (rated V).sub (rated (U ⊔ V)) using 2
    rw [ex_of_le le_top, ex_of_le le_top, Products.Rough.ex_eq']; simp
  have one : IsAsymptoticToArea a u v (missed p) := funext (missed_eq (p := p)) ▸ (isAsymptoticToArea_row x y).sub (rated (pre p ⊥))
  filter_upwards [one.eventually lt (h.mono fun _ k => k.1), (two Z (pre p ⊥)).eventually lt (h.mono fun _ k => k.2), (two (pre p ⊥) Z).eventually lt (h.mono fun _ k => k.3)] with t using .mk

theorem agrees_near {s} (h : Agrees p a (Z.1 a) δ) (loss : lossAt a b s Q ≤ ε) (onto : ex ⊤ (M.act a b s).hom.range ≤ ε) (keeps : ex (Z.1 b) ((Z.1 a).map (M.act a b s).hom) ≤ ε) :
    Agrees p b (Z.1 b) (δ + 2 * ε) := by
  have rows : row Q b ≤ row Q a + lossAt a b s Q := hasSum_le (fun j => by linarith [isoError_eq ((coh j Q).act a b s), rank_le_src ((coh j Q).act a b s)])
    (hasSum_row Q b) ((hasSum_row Q a).add (hasSum_lossAt a b s Q))
  have comm : (p.app b).hom ∘ₗ (M.act a b s).hom = pt ((coh 0 Q).act a b s) ∘ₗ (p.app a).hom := LinearMap.ext (hom_act p s)
  have ker : ex ((p.app b).hom.ker.comap (M.act a b s).hom) (p.app a).hom.ker ≤ ε := by
    rw [← LinearMap.ker_comp, comm, LinearMap.ker_comp]
    refine (Products.Rough.ex_comap_le ..).trans (show dm _ ≤ _ from ?_)
    linarith [dim_range_eq_sub_dim_ker (pt ((coh 0 Q).act a b s)), length_range_pt_eq_rank ((coh 0 Q).act a b s), show dm (⊤ : Submodule _ ((Frame.points Kᵐᵒᵖ).obj ((coh 0 Q).obj a).obj)) = _ from length_top_rowModule (coh 0 Q) a,
      isoError_eq ((coh 0 Q).act a b s), rank_le_tgt ((coh 0 Q).act a b s), le_hasSum (hasSum_lossAt a b s Q) 0 fun _ _ => isoError_nonneg _]
  have into (U : GradedSubmodules M) : (U.1 a).map (M.act a b s).hom ≤ U.1 b := map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem U m b s
  have pos : 0 ≤ ε := (Products.Rough.ex_nonneg ..).trans ker
  refine ⟨?_, ?_, ?_⟩
  · linarith [h.1, missed_eq (p := p) a, missed_eq (p := p) b, ex_triangle ⊤ ((p.app b).hom.ker.comap (M.act a b s).hom) (p.app a).hom.ker,
      show ex ⊤ _ ≤ _ from Products.Rough.ex_comap_le (M.act a b s).hom ⊤ (p.app b).hom.ker]
  · grw [ex_triangle _ ((Z.1 a).map (M.act a b s).hom), keeps, show ex _ (p.app b).hom.ker ≤ _ from ex_mono le_rfl (into (pre p ⊥)), ex_map_le, show ex _ ((pre p ⊥).1 a) ≤ δ from h.2]; linarith
  have first : ex (p.app b).hom.ker ((M.act a b s).hom.range ⊓ (p.app b).hom.ker) ≤ ε := by
    rw [ex_of_le inf_le_right, inf_comm, ← ex_eq]; exact (ex_mono le_top le_rfl).trans onto
  rw [← map_comap_eq] at first
  grw [ex_triangle, first, ex_mono le_rfl (into Z), ex_map_le, ex_triangle _ (p.app a).hom.ker, ker, h.3]; linarith

end FormsAsCovers.Summit.Strong
