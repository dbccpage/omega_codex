import Gln.GaussianModel.Ramanujan.Tube.Carrier
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Main
import Gln.GaussianModel.Ramanujan.Lattice.Main
import Gln.GaussianModel.Ramanujan.FormalSchemes.CartierTrace.Main
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Main
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Topology
import Gln.GaussianModel.Ramanujan.FormalSchemes.Coverings.Main

noncomputable section
namespace RamanujanBound.Tube.Setup
open Formal Topology TopologicalSpace TrivSqZeroExt
open scoped MatrixGroups DualNumber

namespace Base
variable {𝔖 : Setup} {𝔅 : 𝔖.Base} (M : 𝔅.space.Model)

theorem ev_eq_zero_iff {U : Opens 𝔅.Z} {n : ℤ} {f : 𝔅.O U} (m : f ∈ 𝔅.deg U n) {x : 𝔖.Display 𝔖.k} (h : 𝔅.pt x.pair ∈ U) :
    𝔅.rings.ev h f = 0 ↔ val x (over_iff.2 h) f = 0 := by
  obtain ⟨γ, i, g, e⟩ := 𝔅.exists_eq_of_pt (𝔅.pt_pick (𝔅.pt x.pair)).symm
  have := val_smul (over_iff.2 h) m g
  rw [← val_sl _ i] at this
  simp only [← e] at this
  exact (congrArg (· = 0) this).to_iff.trans (Units.mul_right_eq_zero _)

def uniform : Uniformisation 𝔅.Γ M.X M.I where
  pt z := M.pt (𝔅.pt z)
  pt_eq := M.isEmbedding.injective.eq_iff.trans 𝔅.pt_eq
  range {x} := .trans ⟨fun ⟨_, e⟩ => ⟨_, e⟩, fun ⟨z, e⟩ => let ⟨y, k⟩ := 𝔅.exists_display z; ⟨y.pair, k ▸ e⟩⟩ (Set.ext_iff.1 M.range_pt x)
  closed l := by
    obtain ⟨T, c, e⟩ := 𝔅.L.unif.closed l
    obtain ⟨T', c, k⟩ := M.isEmbedding.isInducing.isClosed_iff.1 (c.preimage continuous_subtype_val)
    exact ⟨T', c, fun z => (Set.ext_iff.1 k (𝔅.pt z)).trans (e z)⟩

theorem separates (x : 𝔖.Display 𝔖.k) (v : 𝔖.Dir → 𝔖.k)
    (h : ∀ s : M.X.Form, val x over_top (M.ring s.val) = 0 → val (x.along v) over_top (M.ring s.val) = 0) : v = 0 := by
  obtain ⟨s, pos, chart, m, -⟩ := M.exists_form (x := 𝔅.pt x.pair) M.isEmbedding Filter.univ_mem
  have o : 𝔅.Over (M.opens s) x := over_iff.2 m
  let φ := val (x.along v) ((o.map _).shift _ _)
  have taylor (f) : (φ f).fst = val x o f ∧ (φ f).snd = ∑ i, grad x o f i * v i := by
    rw [show φ f = _ from val_shift o _ (fun _ _ => inr_mul_inr ..) _ f]; simp [fst_sum, snd_sum, algebraMap_eq_inl]
  have le : 𝔅.space.ideal (M.opens s) ≤ RingHom.ker (val x o) := Ideal.span_le.2 <| Set.range_subset_iff.2 fun j =>
    (ev_eq_zero_iff (𝔅.space.t_mem j chart) m).1 (𝔅.space.ev_eq_zero chart m (Ideal.subset_span ⟨j, rfl⟩))
  have sq : 𝔅.space.ideal (M.opens s) ^ 2 ≤ RingHom.ker φ := (pow_two _).trans_le <| Ideal.mul_le.2 fun a i b j =>
    (map_mul φ a b).trans (by ext <;> simp [(taylor _).1, show val x o a = 0 from le i, show val x o b = 0 from le j])
  have zero (f : 𝔅.deg (M.opens s) 0) : (φ f).snd = 0 := by
    obtain ⟨n, a, d, e⟩ := M.fraction (g := 0) (f := f) 2 chart pos (M.isBasic s) (by rw [map_zero]; exact f.2)
    have k (f) : φ (res le_top f) = val (x.along v) over_top f := val_res ..
    have e : val (x.along v) over_top (M.ring s.val) ^ n * φ f = val (x.along v) over_top (M.ring a) := by
      rw [← k, ← k, ← map_pow, ← map_mul, ← RingHom.sub_mem_ker_iff]; exact sq e
    have ne : val x over_top (M.ring s.val) ≠ 0 := mt (ev_eq_zero_iff (M.ring_mem s.mem) trivial).2 ((M.isBasic s _).1 m).2
    have u : IsUnit (val (x.along v) over_top (M.ring s.val)) := isUnit_iff_isUnit_fst.2 (by rw [← k, (taylor _).1, val_res]; exact ne.isUnit)
    have := h ⟨n • s.deg, val x over_top (M.ring s.val) ^ n • a - val x over_top (M.ring a) • s.val ^ n,
      sub_mem (Submodule.smul_mem _ _ (by simpa using d)) (Submodule.smul_mem _ _ (M.X.pow_mem s.mem n))⟩
      (by simp only [map_sub, map_smul, map_pow, smul_eq_mul]; ring)
    simp only [map_sub, map_smul, map_pow, ← e] at this
    have key {a b : 𝔖.k} {c z : 𝔖.k[ε]} (n : a ≠ 0) (n' : c.fst ≠ 0) (e : a • (c * z) - b • c = 0) : z.snd = 0 := by
      simp only [TrivSqZeroExt.ext_iff, fst_sub, snd_sub, fst_smul, snd_smul, fst_mul, DualNumber.snd_mul, fst_zero, snd_zero, smul_eq_mul] at e
      exact (mul_eq_zero.1 (by linear_combination c.fst * e.2 - c.snd * e.1)).resolve_left (mul_ne_zero n (mul_ne_zero n' n'))
    exact key (pow_ne_zero n ne) (isUnit_iff_isUnit_fst.1 (u.pow n)).ne_zero this
  obtain ⟨y, ne⟩ := 𝔅.jacobian.exists_ne m chart
  have := Matrix.eq_zero_of_mulVec_eq_zero (v := v ∘ finSumFinEquiv.symm) ((val_jac o y).symm.trans_ne (mt (ev_eq_zero_iff (jac_mem y) m).2 ne))
    (funext fun j => (finSumFinEquiv.symm.sum_comp fun i => grad x o (y j) i * v i).trans ((taylor _).2.symm.trans (zero (y j))))
  exact finSumFinEquiv.symm.surjective.injective_comp_right this

end Base

variable (𝔖 : Setup) (Γ : Subgroup SL(𝔖.m + 1, 𝔖.F.K))

theorem nonempty_carrier [IsSmallLattice Γ] [IsLocallyFinite 𝔖.k 𝔖.F.p] (h : 2 ≤ 𝔖.m) : Nonempty (𝔖.Carrier Γ) := by
  obtain ⟨𝔅, rfl⟩ : ∃ 𝔅 : 𝔖.Base, 𝔅.Γ = Γ := by
    have p := 𝔖.F.p_prime.one_lt
    have q : 𝔖.F.p < 𝔖.F.q := 𝔖.F.q_eq ▸ lt_self_pow₀ p 𝔖.two_le
    exact (Locus.nonempty 𝔖.k Γ (a := 𝔖.m + 1) (b := (𝔖.m + 1) * 𝔖.F.p) (by nlinarith) (by nlinarith)).elim fun L => ⟨⟨Γ, h, L⟩, rfl⟩
  obtain ⟨M⟩ := 𝔅.jacobian.full.nonempty_goodModel
  exact ⟨{
    X := M.X
    I := M.I
    unif := Base.uniform M.toModel
    isCarrier := 𝔅.jacobian.full.isCarrier M _ rfl inferInstance
    dim_eq := M.dim_eq.trans (two_mul _).symm
    weight := M.weight
    weight_injective := M.weight_injective
    polarises := M.polarises
    exists_pos := M.exists_pos
    ev x := (Base.val x Base.over_top).comp M.ring
    ev_map a _ _ := Base.val_map _ a _
    ev_smul h _ s := Base.val_smul _ (M.ring_mem s.mem) h
    mem_pt x s := (M.mem_pt s _).trans (Base.ev_eq_zero_iff (M.ring_mem s.mem) _)
    separates := Base.separates M.toModel }⟩

end RamanujanBound.Tube.Setup
