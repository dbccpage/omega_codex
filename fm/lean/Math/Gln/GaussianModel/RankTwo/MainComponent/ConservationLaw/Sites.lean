import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.LagrangeInterpolation

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {i w : ℝ} {Y : K.Res.Sub Unit}

namespace Plane
variable (E)

theorem on_res (a : E.Maps ι κ) : (On E.all).HasMap (E.res a) := by rw [Class.HasMap, ← red_op]; exact Point.on _ (E.on_op a)

theorem on_red_polys (w) : On E.sites (red (E.fst.polys w)) := Point.on _ (E.fst.on_polys w)

theorem res_mem_pow (a : E.Maps ι κ) (o : On E.allᶜ Y) {x} (m : x ∈ Y.pow ι) : E.res a x ∈ Y.pow κ := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  choose b h using fun (k : κ) (i : ι) => exists_hasValue (a := toMap (E.both.hom fun j => E.proj k j ∘ₗ a j ∘ₗ E.inj i j))
    (by rw [act_eq_relImage, graph_toMap]; exact E.both.integral _)
  replace h (k i) := (congrArg (red ·) (graph_toMap _)).symm.trans (h k i)
  have e := E.red_op a; rw [op] at e; rw [red_ofOps h e]; rw [Lin.Sub.mem_pow] at m ⊢; intro k
  convert sum_mem (t := univ) fun i _ => mem_of_rk_tens (f := b k i) (Tensor.rk_tens (h k i ▸ Point.on _ (E.both.on _)) o) (m i)
  rw [Finset.sum_apply]

end Plane

theorem Disc.rankModulo_top_rel_eq_sum_corank [Fintype γ] [PolyClosed R] [Q.Linear] (G : Disc E γ ε) [g : G.Good] (fit : Fintype.card γ * ε ≤ Nat.card κ) :
    exc ⊤ (G.rel κ) = ε * ∑ c, (1 - rk (G.A c)) := by
  rw [rel]; induction (univ : Finset γ) using Finset.cons_induction with
  | empty => simp
  | cons c s m ih =>
    have p := g.pos
    have l : (#s + 1) * ε ≤ Nat.card κ := le_trans (by gcongr; exact mod_cast card_lt_univ_of_notMem m) fit
    have : (G.val κ c).image (s.inf (G.cond κ)) = 𝒜.polys κ ε := le_antisymm (by rw [← G.cut_val, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top)
      (by simpa [Acts.polys] using span.toLax.mono ((G.le_act (ball 0) m l le_rfl).trans (act_mono _ inf_le_right)))
    have e := excess_image₂ (G.val κ c) (s.inf (G.cond κ)) ((G.A c).pow κ)
    have k := excess_inf_sup_pow (𝒜.on_polys (κ := κ) (v := ε)) (Class.bot _) (Class.top _) (On.mono (g.off c) (by simp [Plane.all]))
    rw [pow_top, inf_top_eq, bot_sup_eq, excess_eq_rank_sub_rank_inf₂ _ ⊥, 𝒜.rk_polys p.le (by nlinarith [(#s).cast_nonneg (α := ℝ)])] at k
    rw [this, k, ← show G.cond κ c = (G.val κ c).preimage ((G.A c).pow κ) by simpa using congrArg (span ·) (G.cond_eq (κ := κ) c)] at e
    rw [inf_cons, sum_cons, inf_comm]; simp [excess_eq_rank_sub_rank_inf₂] at e ih ⊢; linarith

namespace Mesh
variable (G : Mesh E ρ γ n ε) (r : ρ)

theorem le_image (o : On E.allᶜ Y) : Y.pow μ ⊓ (ValuedField.red (toMap (G.rem r)).range).pow μ ≤ (E.res (G.ev μ r)).image (Y.pow μ) := by
  let a : E.Maps μ μ := fun j => (mulJet _ (1 : Jet _ (G.y r j) (E.var.Q j / n))).compLeft _
  choose c e using fun j => exists_factor (a := a j) (b := G.ev μ r j) <| by
    rintro _ ⟨F, rfl⟩; exact LinearMap.map_le_range (exists_ev (k := 0) (Nat.div_le_self ..) (by simp))
  have idem (j F) : (a j ∘ₗ a j) F = a j F := by ext l : 1; simp [a, mulJet, jet_remainder (Nat.div_le_self ..)]
  have : (sub (toMap (G.rem r)).range).pow μ ⊓ ball 0 ≤ (E.op a).act (ball 0) := by
    rw [← act_rem, rem, ← E.op_compLeft]; rintro _ ⟨k, m⟩; obtain ⟨x, -, rfl⟩ := (mem_act _).1 k
    exact (mem_act _).2 ⟨_, m, by rw [← Lin.Map.comp_apply, ← Hom.onMap_comp, E.op_comp, E.op_congr (.of_forall idem)]⟩
  have := fib.mono this; rw [fib_inf_ball, fib_act (E.red_op _) le_rfl, Lax.map_pow, fib_sub] at this
  refine fun x m => Lin.Map.mem_image.2 ⟨_, E.res_mem_pow c o m.1, ?_⟩
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (this m.2)
  simp only [E.res_comp]; exact congrArg (E.res · x) (funext fun j => LinearMap.ext fun F => (e j _).trans (idem j F))

theorem rankModulo_inf_rem_eq_div {W W' : K.Res.Sub μ} (o : On E.sitesᶜ W) (o' : On E.sitesᶜ W') : exc (W ⊓ (ValuedField.red (toMap (G.rem r)).range).pow μ) W' = exc W W' / n := by
  rw [excess_inf_pow_left o o' (by simpa using Point.on ValuedField.red (G.on_rem r)), Spec.rk_eq, rk_rem]; rfl

theorem rankModulo_pow_preimage_eq_div {W : K.Res.Sub μ} (o : On E.allᶜ Y) (o' : On E.sitesᶜ W) : exc (Y.pow μ) ((E.res (G.ev μ r)).preimage W) = exc (Y.pow μ) W / n := by
  have y : On E.sitesᶜ (Y.pow μ) := by unfold Plane.all at o; sites
  refine le_antisymm ((excess_mono₃ (fun _ m => Lin.Map.mem_preimage.2 (E.res_mem_pow _ o m)) le_rfl).trans (G.excess_preimage_le_div r y o')) ?_
  rw [← excess_image₂, ← G.rankModulo_inf_rem_eq_div r y o']; exact excess_mono₃ (G.le_image r o) le_rfl

variable [Fintype γ] [PolyClosed R] [Q.Linear]

theorem window_mono {A : ρ → γ → K.Sub Unit} (h : ∀ c, G.A r c ≤ A r c) : G.window κ μ i r ≤ window κ μ ({ G with A } : Mesh E ρ γ n ε) i r :=
  𝒜.res.window_mono (Lax.mono _ (Finset.inf_mono_fun fun c _ => Lin.Map.preimage_mono _ (Lin.Sub.pow_mono (h c))))

theorem on_window {S} (h : ∀ c, On S (G.A r c)) : On (𝒜.sites ∪ S) (G.window κ μ i r) :=
  Class.HasMap.preimage (On.mono (𝒜.on_res_oper (.mul (.X_pow (Q.short_len i)))) Set.subset_union_left) <| Class.sup _
    (Point.on _ (Class.finsetInf _ fun c _ => Class.HasMap.preimage (On.mono (E.on_oper _) Set.subset_union_left) (Class.pow _ (On.mono (h c) Set.subset_union_right))))
    (Class.HasMap.preimage (On.mono (𝒜.on_res_oper (.jet .zero _)) Set.subset_union_left) (Class.bot _))

theorem window_le [g : G.Good] (fit : Fintype.card γ * ε < Nat.card κ) (z : 0 ≤ i) {i'} (l : i ≤ i') : G.window κ μ i r ≤ G.window κ μ i' r := by
  let H : Mesh E ρ γ 1 ε := { G with }
  have : H.Good := { g with }
  have o (i : ℝ) : On E.sitesᶜ (H.window κ μ i r) := On.mono (G.on_window r (g.off r)) (Set.union_subset E.disjoint.subset_compl_right (by simp [Plane.all]))
  have e := H.rankModulo_inf_rem_eq_div r (o i) (o i'); rw [Nat.cast_one, div_one] at e
  refine excess_eq_zero₂.1 (e.symm.trans (excess_eq_zero₂.2 fun x m => ?_))
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 (H.le_image r (Class.top _) (Lin.Sub.mem_inf.2 ⟨by simp, m.2⟩))
  exact Lin.Map.mem_preimage.1 (H.preimage_window_le fit z r l (Lin.Map.mem_preimage.2 m.1))

end Mesh
end RankTwoForms.Component.JetRanks
