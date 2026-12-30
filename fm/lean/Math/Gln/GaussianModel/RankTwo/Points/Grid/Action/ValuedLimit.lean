import Gln.GaussianModel.RankTwo.MainComponent.Grid.ExplicitRing
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps
import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation

namespace RankTwoForms.Points.Grid.Action
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.Reduction (Reduces)

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : K.Mod Unit} {w : ℝ}

theorem eq_ball_of_len (l : Y ≤ ball 0) (z : 0 ≤ w) (h : ∀ θ > 0, w ≤ θ → len Y (ball θ) = θ - w) : Y = ball w := by
  have l : Y ≤ ball w := z.eq_or_lt.elim (· ▸ l) fun p => le_of_len (by within) (by simp [h w p])
  have := len_eq_of_le_left l (ball (w + 1))
  rw [h _ (by positivity) (by simp), len_ball_ball (by simp)] at this
  have k : ball w ≤ Y ⊔ ball (w + 1) := le_of_len (by within) (by simpa using this.ge)
  have a : twist (-w) Y ≤ ball 0 := by simpa [twist_le_iff]
  have b : fib (lat ⊤) ≤ fib (twist (-w) Y ⊔ ball 1) := fib.mono (by simpa using (twist (-w)).mono k)
  rw [fib_sup a, fib_ball one_pos] at b
  exact l.antisymm (by simpa [le_twist_iff] using lat_le_of_fib (Y := twist (-w) Y) (A := ⊤) (by simp) (by simpa using b))

theorem eq_ball_of_between (l : Y ≤ ball 0) (z : 0 ≤ w) (lo : ∀ t > w, ball t ≤ Y) (hi : ∀ t ≥ 0, t < w → Y ≤ ball t) : Y = ball w := by
  have := lo _ (lt_add_one w)
  refine le_antisymm (z.eq_or_lt.elim (· ▸ l) fun p => le_of_len (by within) ?_) (le_of_len (by within) ?_) <;>
    refine le_of_forall_gt_imp_ge_of_dense fun ε e => ?_
  · grw [len_mono_left (hi (max (w - ε) 0) (by simp) (by simp [*])) _, len_ball_ball (by grind)]; simp; grind
  · grw [len_mono_right _ (lo (w + ε) (by simpa)), len_ball_ball (by linarith)]; simp

theorem exists_op {Γ : K.Sub (Unit ⊕ Unit)} (r : rk Γ = 1) (t : test 1 .fst Γ = 1) : ∃ f : Op K, f.graph = Γ ∧ opImage f (ball 0) = (lat Γ).map .snd := by
  have a : Γ.map .fst = ⊤ := eq_of_le_of_rk_le le_top (by simpa [t] using test_le_rk_map (θ := 1) .fst Γ)
  obtain ⟨f, rfl⟩ := Op.exists_graph.2 ⟨a, by simpa [a, r] using rk_map_fst_add Γ⟩
  have e := lat_map (red_map_of_test (θ := 1) (f := .fst) (X := f.graph) (by simp [t]))
  rw [a, lat_top] at e
  refine ⟨f, rfl, SetLike.ext fun y => ?_⟩
  rw [opImage, mem_relImage, mem_map_snd, e]
  refine exists_congr fun x => ⟨fun ⟨m, k⟩ => ?_, fun m => ⟨mem_map_fst.2 ⟨y, m⟩, m.1⟩⟩
  obtain ⟨z, m⟩ := mem_map_fst.1 m
  have n : (sub f.graph).Rel x z := m.1
  rw [← Op.graph_map, Op.rel_graph] at k n
  rwa [Laurent.unit_fun_eq.2 (k.symm.trans n)]

theorem test_scalarGraph {θ : ℝ} (h : 1 ≤ θ) : test θ .snd (scalarGraph (K := K) 1) = (θ - 1) / θ := by
  have : (lat (scalarGraph (K := K) 1)).map .snd = twist 1 (ball 0) := by
    ext y
    rw [mem_map_snd, lat, ← ball_prod]
    change (∃ x, _ ∈ sub _ ∧ _ ∈ Lin.Sub.prod ..) ↔ _
    simp only [mem_scalarGraph, mem_prod, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨x, e, m, _⟩ => by convert mem_twist.2 m, fun m => ⟨fun i => (scalar 1).symm (y i), by simp, mem_twist_iff.1 m, twist_le _ zero_le_one m⟩⟩
  simp [test, this, len_ball_ball h]

end

variable {I : Type} {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t : ∀ i, Tests (F i)} {V : ValuedLimit 𝒰 F t}
  {u v : ∀ i, (F i).Map Unit Unit} {f g : Op V.K}

variable (V u f) in
structure Converges : Prop where
  [hasLim : HasLim fun i => (u i).graph]
  eq : f.graph = V.lim fun i => (u i).graph

namespace Converges

theorem iff_reduces [HasLim fun i => (u i).graph] : Converges V u f ↔ Reduces V.point.toSpec (ultralimitMap 𝒰 u) fun x _ => f (x ()) := by
  have e : V.lim (fun i => (u i).graph) = V.point (ultralimitMap 𝒰 u).graph := congrArg _ (ultralimit_graph ..)
  have k (x y) : f.graph.Rel x y ↔ (fun _ => f (x ())) = y := by simp [Laurent.unit_fun_eq]
  exact ⟨fun h => ⟨_, fun _ _ => Lin.Map.rel_graph, by rwa [← e, ← h.eq]⟩, fun h => ⟨rel_ext fun x y => by rw [e, h.rel_iff fun _ _ => Lin.Map.rel_graph, k]⟩⟩

theorem one : Converges V (fun _ => 1) 1 := by
  convert show Converges V (fun _ => .ofMat 1) 1 from ⟨by simp only [Lin.Map.graph_ofMat]; simp [Op.graph_one]⟩
  ext; simp

variable (h : Converges V u f)
include h

theorem unique (k : Converges V v g) (e : ∀ᶠ i in 𝒰, u i = v i) : f = g := by
  have := h.1; have := k.1
  rw [← Op.graph_inj, h.eq, k.eq]; exact V.lim_congr (e.mono fun _ => congrArg _)

theorem mul (k : Converges V v g) : Converges V (fun i => u i * v i) (f * g) := by
  have := h.1; have := k.1
  refine (iff_reduces (u := fun i => (u i).comp (v i))).2 ?_
  rw [ultralimitMap_comp]; exact (iff_reduces.1 h).comp (iff_reduces.1 k)

theorem add (k : Converges V v g) : Converges V (fun i => u i + v i) (f + g) := by
  have := h.1; have := k.1
  have e {L : Lin} (u v : L.Map Unit Unit) :
      (u + v).graph = (relOfMat (.fst + .snd)).relComp ((u.graph.relProd v.graph).relComp (relOfMat (.pair 1 1))) := by
    simp only [← Lin.Map.graph_ofMat, ← Lin.Map.graph_prod, ← Lin.Map.graph_comp]; congr 1; ext; simp
  have : HasLim fun i => (u i + v i).graph := by simp only [e]; infer_instance
  have : ultralimitMap 𝒰 (fun i => u i + v i) = ultralimitMap 𝒰 u + ultralimitMap 𝒰 v := Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp only [e]; simp)
  rw [iff_reduces, this]; exact (iff_reduces.1 h).add (iff_reduces.1 k)

theorem range_eq (e : ∀ i, u i * u i = u i) : f.range = V.lim fun i => (u i).range := by
  have := h.1
  have k (i) : (u i).range = (u i).graph.map .snd := relImage_top ..
  simp only [k]
  refine le_antisymm (by rw [Op.range, h.eq]; exact V.map_lim_le ..) ((V.lim_le_comap (Z := fun i => (u i).graph) (f := .pair 1 1) (.of_forall fun i y m => ?_)).trans ?_)
  · obtain ⟨x, m⟩ := mem_map_snd.1 m
    simpa [Lin.Map.mem_graph, ← Lin.Map.rel_graph.1 m] using DFunLike.congr_fun (e i) x
  · rw [← h.eq]; exact fun y m => mem_map_snd.2 ⟨y, by simpa [Lin.Sub.Rel] using m⟩

theorem ker_eq (e : ∀ i, u i * u i = u i) : f.ker = V.lim fun i => (u i).ker := by
  have := h.1
  have k (i) : (u i).ker = (u i).graph.comap .inl := relPreimage_bot ..
  have : HasLim fun i => (u i).range := inferInstanceAs (HasLim fun i => (u i).image ⊤)
  simp only [k]
  refine (eq_of_le_of_rk_le (by rw [Op.ker, h.eq]; exact V.lim_comap_le ..) (V.rk_lim_eq ?_).ge).symm
  rw [Op.rk_ker, ← Op.rk_range, h.range_eq e]
  exact ((V.tendsto_rk _).const_sub 1).congr fun i => by simp [← k, sub_eq_iff_eq_add, Lin.Map.rk_ker_add_range]

end Converges
end RankTwoForms.Points.Grid.Action
