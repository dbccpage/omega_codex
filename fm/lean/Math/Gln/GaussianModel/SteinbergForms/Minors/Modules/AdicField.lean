import Gln.GaussianModel.SteinbergRankThree.Picard.AdicFieldExtensions
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology SteinbergRankThree SteinbergRankThree.Picard
open GaussianFoundations.Reduction (Reduces Keeps)

variable {K : Lin} [Tensor K] [ValuedField K] {θ t : ℝ} {f : K.Map Unit Unit} {g : (K.Red θ).Map Unit Unit}

theorem exists_reduces (θ) (h : Divisible 0 f) : ∃ g : (K.Red θ).Map Unit Unit, Reduces (redMod θ).toSpec f g := by
  have k : Keeps (redMod θ).toSpec .fst f.graph := by
    have e : (lat f.graph).map .fst = ball 0 := le_antisymm (map_le_ball _ (by simp)) fun x m =>
      ⟨Sum.elim x (ValuedField.sub.onMap f x), ⟨by simpa [Lin.Sub.Rel] using! (Lin.Map.rel_graph (f := ValuedField.sub.onMap f) (x := x)).2 rfl,
        mem_ball_iff.2 (Sum.rec (fun _ => m) fun _ => h ((mem_act _).2 ⟨x, m, rfl⟩))⟩, by simp⟩
    have := fibMod_map (θ := θ) .fst (lat_le_ball f.graph)
    rw [e, ← lat_top, fibMod_lat, fibMod_lat] at this
    simp [Keeps, ← this]
  obtain ⟨u, r⟩ := k.reduces fun _ _ => Lin.Map.rel_graph
  exact ⟨⟨u, _, r.choose_spec.2⟩, r⟩

theorem graph_reduces (r : Reduces (redMod θ).toSpec f g) : g.graph = redMod θ f.graph := by
  ext x
  rw [← Sum.elim_comp_inl_inr x]
  exact Lin.Map.rel_graph.trans (r.rel_iff (fun _ _ => Lin.Map.rel_graph) ..).symm

theorem eq_zero_of_reduces (r : Reduces (redMod θ).toSpec f g) (h : Divisible θ f) (p : 0 < θ) : g = 0 := by
  have : g.graph.map .snd = ⊥ := by
    rw [graph_reduces r, ← fibMod_lat, ← fibMod_map _ (lat_le_ball _), fibMod_eq_bot]
    rintro _ ⟨⟨z, ⟨m, b⟩, rfl⟩, -⟩
    refine h ((mem_act _).2 ⟨Mat.fst.app z, map_le_ball .fst le_rfl ⟨z, b, rfl⟩, ?_⟩)
    simpa using Lin.Map.mem_graph.1 (ValuedField.sub.map_graph (f := f) ▸ m)
  refine DFunLike.ext _ _ fun x => ?_
  simpa using this.le ⟨Sum.elim x (g x), Lin.Map.mem_graph.2 rfl, rfl⟩

variable [SteinbergRankThree.Datum]

variable (K) in
theorem exists_reduction (S : Set Site) (n : ℕ) : ∃ φ : integers K S →+* (K.Red (n + 1)).Map Unit Unit, IsNilpotent (φ (uniformiser K S)) ∧
    ∀ a, Reduces (redMod (n + 1)).toSpec (Bop.val a.1) (φ a) := by
  choose φ r using fun a : integers K S => exists_reduces (n + 1) (Bop.norm_le_iff.1 (by simpa using a.2.1))
  have e {a} {g : (K.Red _).Map _ _} (h : Reduces _ _ g) : φ a = g := DFunLike.coe_injective ((r a).unique h)
  let ψ : integers K S →+* _ := ⟨⟨⟨φ, e .id⟩, fun a b => e ((r a).comp (r b))⟩, e .zero, fun a b => e ((r a).add (r b))⟩
  refine ⟨ψ, ⟨n + 1, (map_pow ψ ..).symm.trans (eq_zero_of_reduces (r _) (Bop.norm_le_iff.1 ?_) (by positivity))⟩, r⟩
  refine (norm_pow_le' (Bop.power K 1).1 n.succ_pos).trans_eq ?_
  rw [Bop.norm_power, ← Real.rpow_mul_natCast (by positivity)]; simp

variable (K) in
theorem adic_self : Picard.Adic (.id K) := fun S U _ _ ι α β _ _ _ X b Y o => by
  choose φ nil r using exists_reduction K S
  refine mem_closure_of_tendsto (b := atTop) (f := fun n : ℕ => ranks (data (redMod (n + 1) X) (fun a => (φ n (b a)).graph) (redMod (n + 1) Y)))
    (tendsto_pi_nhds.2 fun t => ((tendsto_test_atTop ..).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr fun n => ?_)
    (.of_forall fun n => ⟨⟨_, φ n, nil n⟩, _, _, fun a m => ?_, rfl⟩)
  · rw [Function.comp_apply, test_eq_rk]; simp [Picard.ranks, Picard.data, graph_reduces (r _ _)]
  classical
  have := Fintype.ofFinite β
  have k := Reduces.blocks (ι := β) (κ := β) (φ := (redMod (n + 1)).toSpec) (u := fun k i x => if k = i then Bop.val a.1 (fun _ => x) () else 0)
    (u' := fun k i x => if k = i then φ n a (fun _ => x) () else 0) fun k i => by split_ifs; exacts [r n a, .zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] at k
  exact k.mapsTo fun _ => Separation.each_mem_of_indep (On.indep_compl m o)

end SteinbergForms.Minors.Modules
