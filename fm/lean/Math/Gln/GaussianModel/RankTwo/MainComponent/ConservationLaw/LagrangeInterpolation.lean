import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RowComparison
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {w w' : ℝ}

theorem red_ofOps {a : κ → ι → Laurent.Op K} {b : κ → ι → K.Res.Map Unit Unit} (h : ∀ k i, red (a k i).graph = (b k i).graph) [Fintype ι] [Fintype κ] {f : K.Res.Map ι κ}
    (e : red (ofOps a).graph = f.graph) (x) : f x = fun k => ∑ i, b k i (fun _ => x i) () := by
  have r := Reduction.Reduces.blocks (φ := (red (K := K)).toSpec) (u := fun k i => a k i) (u' := fun k i x => b k i (fun _ => x) ())
    fun k i => ⟨_, fun _ _ => Lin.Map.rel_graph (f := toMap (a k i)), fun _ _ => by rw [graph_toMap, h]; exact Lin.Map.rel_graph⟩
  exact Lin.Map.rel_graph.1 (e ▸ (r.rel_iff (by simp) x _).2 rfl)

theorem excess_finsetInf_le_sum₄ {L : Lin} [Ranked L] (X : L.Sub κ) (s : Finset ρ) (Z : ρ → L.Sub κ) : exc X (s.inf Z) ≤ ∑ r ∈ s, exc X (Z r) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons r s m ih => rw [inf_cons, sum_cons]; exact (excess_inf_le₂ ..).trans (add_le_add le_rfl ih)

namespace Plane
variable (E) {x : μ → K.Res.M}

theorem res_compLeft_mem (a : ∀ j, End (LocalRingAtPrime (B.p j)) (E.var.Block j)) {W : K.Res.Sub μ} (o : On E.sitesᶜ W) (m : x ∈ W) : E.res (fun j => (a j).compLeft _) x ∈ W := by
  classical
  have := Fintype.ofFinite μ
  obtain ⟨b, h : ValuedField.red _ = _⟩ := exists_hasValue (a := toMap (E.fst.hom a)) (by rw [act_eq_relImage, graph_toMap]; exact E.fst.integral a)
  have e := E.red_op (κ := μ) fun j => (a j).compLeft _; rw [op_compLeft] at e; rw [graph_toMap] at h
  rw [red_ofOps (b := fun k i => if k = i then b else 0) (fun k i => ?_) e]
  · simpa [DFunLike.ite_apply, ite_apply] using mem_of_rk_tens (Tensor.rk_tens (h ▸ Point.on _ (E.fst.on a)) o) m
  split_ifs; exact h; rw [← graph_toMap]; exact Reduction.ValuationRanks.Valuations.HasValue.zero

theorem fib_low : fib (E.mod (E.low μ w) (ball 0)) = (red (E.fst.polys w)).pow μ := by 
  unfold low; rw [E.mod_coeffs (κ := μ) (ball 0)]; simp [← Rep.lat_polys]

theorem res_mem_of_low {a : E.Maps μ μ} {V : E.PolynomialSubmodules μ} (m : x ∈ (red (E.fst.polys w)).pow μ) (h : ∀ j, ∀ F ∈ E.low μ w j, a j F ∈ V j) : E.res a x ∈ fib (E.mod V (ball 0)) :=
  fib.mono (E.act_mod_le _ (.of_forall h)) (by rw [fib_act (E.red_op _) (by simpa using E.mod_le (κ := μ) (ball 0)), E.fib_low]; exact Lin.Map.mem_image.2 ⟨x, m, rfl⟩)

theorem res_eq_of_low {a b : E.Maps μ μ} (m : x ∈ (red (E.fst.polys w)).pow μ) (h : ∀ᶠ j in τ.𝒰, ∀ F ∈ E.low μ w j, a j F = b j F) : E.res a x = E.res b x := by
  rw [← fib_low, mod, fib_act (E.red_op _) (by simp)] at m; obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
  simp only [res_comp]; refine DFunLike.congr_fun (Lin.Map.graph_injective ?_) y
  rw [← red_op, ← red_op]; congr 2; exact E.op_congr (h.mono fun j h F => h _ ((range_onto _).le ⟨F, rfl⟩))

end Plane

namespace Mesh
variable (G : Mesh E ρ γ n ε) {s t : Finset ρ} {W : ρ → K.Res.Sub μ}

theorem excess_preimage_le_div (r) {W W' : K.Res.Sub μ} (o : On E.sitesᶜ W) (o' : On E.sitesᶜ W') :
    exc ((E.res (G.ev μ r)).preimage W) ((E.res (G.ev μ r)).preimage W') ≤ exc W W' / n := by
  have := fib.mono (G.act_ev_le (X := (ball 0 : K.Mod μ)) r)
  rw [fib_act (E.red_op _) le_rfl, act_rem, fib_ball_of_nonpos le_rfl, Lax.map_pow, fib_sub] at this
  rw [← excess_image₂, Lin.Map.image_preimage, inf_comm]; refine (excess_mono₃ (inf_le_inf_left W this) le_rfl).trans_eq ?_
  rw [excess_inf_pow_left o o' (by simpa using Point.on red (G.on_rem r)), Spec.rk_eq, rk_rem]; rfl

def relations (W : ρ → K.Res.Sub μ) (w : ℝ) (t : Finset ρ) : K.Res.Sub μ := (red (E.fst.polys w)).pow μ ⊓ t.inf fun r => (E.res (G.ev μ r)).preimage (W r)

theorem res_mem_relations (o : ∀ r, On E.sitesᶜ (W r)) {a : E.Maps μ μ} {u : ρ → ∀ j, End (LocalRingAtPrime (B.p j)) (E.var.Block j)} {x} (m : x ∈ G.relations W w t)
    (h : ∀ j, ∀ F ∈ E.low μ w j, a j F ∈ E.low μ w' j ∧ ∀ r, G.ev μ r j (a j F) = (u r j).compLeft _ (G.ev μ r j F)) : E.res a x ∈ G.relations W w' t := by
  simp only [relations, Lin.Map.mem_preimage, Lin.Sub.mem_inf, Lin.Sub.mem_finsetInf] at m ⊢
  refine ⟨E.fib_low.le (E.res_mem_of_low m.1 fun j F m => (h j F m).1), fun r k => ?_⟩
  convert E.res_compLeft_mem (u r) (o r) (m.2 r k) using 1
  simp only [E.res_comp]; exact E.res_eq_of_low m.1 (.of_forall fun j F m => (h j F m).2 r)

theorem sum_excess_preimage_le [G.Good] (o : ∀ r, On E.sitesᶜ (W r)) (z : 0 ≤ w) (l : #s * (n : ℝ)⁻¹ + w ≤ w') (l' : w' ≤ 1) {s' t'} (hs : s ⊆ s') (ht : t' ⊆ s') :
    ∑ r ∈ s, exc (G.relations W w t) ((E.res (G.ev μ r)).preimage (W r)) ≤
      ∑ r ∈ t', exc (G.relations W (w + (n : ℝ)⁻¹) t) ((E.res (G.ev μ r)).preimage (W r)) + G.rank μ W w' s' - G.rank μ W w' t' := by
  have split (X Y Z : K.Res.Sub μ) : exc X (Y ⊓ Z) = exc X Y + exc (X ⊓ Y) Z := by simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc]; ring
  let Z (r) := (E.res (G.ev μ r)).preimage (W r)
  let X := (red (E.fst.polys w')).pow μ ⊓ t'.inf fun r => G.relations W (w + (n : ℝ)⁻¹) t ⊔ Z r
  trans exc X (s.inf Z); swap
  · refine (excess_mono₃ le_rfl (inf_le_right (a := t'.inf Z))).trans ?_
    rw [split, add_sub_assoc]; refine add_le_add ((excess_finsetInf_le_sum₄ ..).trans (sum_le_sum fun r m => ?_)) ((excess_mono₃ (inf_le_inf_right _ inf_le_left) le_rfl).trans ?_)
    · exact (excess_mono₃ (inf_le_of_right_le (inf_le m)) le_rfl).trans (by simp [exc, Z])
    · rw [le_sub_iff_add_le', rank, ← split]; exact excess_mono₃ le_rfl (le_inf (inf_mono ht) (inf_mono hs))
  clear hs; induction s using Finset.cons_induction with
  | empty => simp
  | cons r s m ih =>
    rw [sum_cons, inf_cons, inf_comm, split, add_comm]
    refine add_le_add (ih (le_trans (by gcongr; exact subset_cons m) l)) ?_
    obtain ⟨a, u, v, h, k⟩ := G.exists_equation μ (s := s) z (le_trans (by gcongr; exact subset_cons m) l) l'
    trans exc ((E.res fun j => (a j).compLeft _).image (G.relations W w t)) (Z r)
    · rw [excess_image₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; refine sub_le_sub_left (rk_mono (le_inf inf_le_left fun x e => ?_)) _
      have := E.res_compLeft_mem (v r) (o r) (Lin.Map.mem_preimage.1 (Lin.Map.mem_preimage.1 e.2))
      simp only [E.res_comp] at this; rw [Lin.Map.mem_preimage]; convert this using 1; exact E.res_eq_of_low e.1.1 (k r m)
    refine excess_mono₃ (Lin.Map.image_le_iff.2 fun x e => ?_) le_rfl
    simp only [X, Lin.Map.mem_preimage, Lin.Sub.mem_inf, Lin.Sub.mem_finsetInf]
    refine ⟨⟨E.fib_low.le (E.res_mem_of_low e.1 fun j F m => (h j F m).1), fun r _ => ?_⟩, fun r m => ?_⟩; swap
    · have := E.res_mem_of_low (a := fun j => G.ev μ r j ∘ₗ (a j).compLeft _) (V := fun _ => ⊥) e.1 fun j F e => (h j F e).2.1 r m
      simp only [E.mod_bot, Lax.map_bot, Lin.Sub.mem_bot] at this; simp [Z, E.res_comp, this]
    classical
    choose f eq using fun j => jet_surjective le_rfl (u r j)
    choose b q using G.exists_times μ (e := fun j => ofFn _ (f j)) (k := 1) (w' := w + (n : ℝ)⁻¹)
      (fun j => natDegree_le_of_degree_le ((ofFn_degree_lt _).le.trans (by simp))) z (by simp [add_comm])
      (by rw [card_cons, Nat.cast_succ] at l; linarith [show 0 ≤ #s * (n : ℝ)⁻¹ by positivity])
    refine Lin.Sub.mem_sup.2 ⟨_, G.res_mem_relations o e fun j _ => q j, _, Lin.Map.mem_preimage.2 ?_, add_sub_cancel ..⟩
    rw [map_sub, E.res_comp, E.res_comp, E.res_eq_of_low e.1 (.of_forall fun j F m => ?_), sub_self]; exact zero_mem _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, (h j F m).2.2, (q j m).2, aeval_ofFn, ← eq]

end Mesh
end RankTwoForms.Component.JetRanks
