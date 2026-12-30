import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Defs
import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section

namespace SteinbergRankThree.Limit
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub Maass.Reduction.ValuationRanks.Valuations

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {θ : I → ℝ} (V : ValuedProd 𝒰 K θ)

def HasOperatorLimit₂ (a : ∀ i, (K i).Map Unit Unit) (b : V.K.Map Unit Unit) : Prop :=
  ∃ (c : ∀ i, (K i).Map Unit Unit) (_ : HasLim fun i => (c i).graph), (∀ᶠ i in 𝒰, c i = a i) ∧ V.lim (fun i => (c i).graph) = b.graph

def limMap (a : ∀ i, (K i).Map Unit Unit) : V.K.Map Unit Unit := Classical.epsilon (HasOperatorLimit₂ V a)

variable {V} {a a' : ∀ i, (K i).Map Unit Unit} {b b' : V.K.Map Unit Unit} {S : Set Site} {r : ℝ}

private theorem add_eq {L : Lin} (f g : L.Map Unit Unit) : f + g = (Lin.Map.ofMat (.fst + .snd)).comp ((f.prod g).comp (.ofMat (.pair 1 1))) := by
  ext; simp

theorem hasValue_iff [HasLim fun i => (a i).graph] : HasValue V.point.toSpec (ultralimitMap 𝒰 a) b ↔ V.lim (fun i => (a i).graph) = b.graph := by
  rw [HasValue, ← ultralimit_graph]; rfl

instance instHasLimSumUnitGraphHAddMap [HasLim fun i => (a i).graph] [HasLim fun i => (a' i).graph] : HasLim fun i => (a i + a' i).graph := by
  simp only [add_eq, Lin.Map.graph_comp, Lin.Map.graph_prod]; infer_instance

theorem ultralimitMap_add [HasLim fun i => (a i).graph] [HasLim fun i => (a' i).graph] :
    ultralimitMap 𝒰 (fun i => a i + a' i) = ultralimitMap 𝒰 a + ultralimitMap 𝒰 a' := Lin.Map.graph_injective <| by
  rw [← ultralimit_graph]; simp [add_eq, Lin.Map.graph_comp, Lin.Map.graph_prod]

namespace HasOperatorLimit₂

theorem to_limMap (h : HasOperatorLimit₂ V a b) : HasOperatorLimit₂ V a (limMap V a) := Classical.epsilon_spec ⟨b, h⟩

theorem congr (h : HasOperatorLimit₂ V a b) (e : ∀ᶠ i in 𝒰, a i = a' i) : HasOperatorLimit₂ V a' b :=
  let ⟨c, l, k, h⟩ := h; ⟨c, l, by filter_upwards [k, e] with _ using .trans, h⟩

theorem lim_eq (h : HasOperatorLimit₂ V a b) {X : ∀ i, (K i).Sub (Unit ⊕ Unit)} [HasLim X] (e : ∀ᶠ i in 𝒰, X i = (a i).graph) : V.lim X = b.graph :=
  let ⟨c, _, k, h⟩ := h; h ▸ V.lim_congr (by filter_upwards [k, e] with i k e; rw [k, e])

theorem unique (h : HasOperatorLimit₂ V a b) : HasOperatorLimit₂ V a' b' → (∀ᶠ i in 𝒰, a i = a' i) → b = b'
  | ⟨c, _, k, l⟩, e => Lin.Map.graph_injective (l ▸ h.lim_eq (by filter_upwards [k, e] with i k e; rw [k, e])).symm

theorem ofMat (m : Mat Unit Unit) : HasOperatorLimit₂ V (fun _ => .ofMat m) (.ofMat m) :=
  ⟨fun _ => .ofMat m, inferInstance, .of_forall fun _ => rfl, by simp only [Lin.Map.graph_ofMat, V.lim_relOfMat]⟩

theorem one : HasOperatorLimit₂ V (fun _ => 1) 1 := by simpa using ofMat (V := V) 1

theorem zero : HasOperatorLimit₂ V (fun _ => 0) 0 := by simpa using ofMat (V := V) 0

theorem mul : HasOperatorLimit₂ V a b → HasOperatorLimit₂ V a' b' → HasOperatorLimit₂ V (fun i => a i * a' i) (b * b')
  | ⟨c, _, e, h⟩, ⟨c', _, e', h'⟩ => ⟨fun i => (c i).comp (c' i), inferInstance, by filter_upwards [e, e'] with i e e'; rw [e, e']; rfl,
    hasValue_iff.1 (by rw [ultralimitMap_comp]; exact (hasValue_iff.2 h).comp (hasValue_iff.2 h'))⟩

theorem add : HasOperatorLimit₂ V a b → HasOperatorLimit₂ V a' b' → HasOperatorLimit₂ V (fun i => a i + a' i) (b + b')
  | ⟨c, _, e, h⟩, ⟨c', _, e', h'⟩ => ⟨fun i => c i + c' i, inferInstance, by filter_upwards [e, e'] with i e e'; rw [e, e'],
    hasValue_iff.1 (by rw [ultralimitMap_add]; exact (hasValue_iff.2 h).add (hasValue_iff.2 h'))⟩

theorem sub (h : HasOperatorLimit₂ V a b) (k : HasOperatorLimit₂ V a' b') : HasOperatorLimit₂ V (fun i => a i - a' i) (b - b') := by
  convert h.add ((ofMat (-1)).mul k) using 1 <;> ext <;> simp [sub_eq_add_neg]

theorem sum {α : Type*} (s : Finset α) {a : α → ∀ i, (K i).Map Unit Unit} {b : α → _} (h : ∀ j, HasOperatorLimit₂ V (a j) (b j)) :
    HasOperatorLimit₂ V (fun i => ∑ j ∈ s, a j i) (∑ j ∈ s, b j) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons j s m k => simpa only [Finset.sum_cons] using (h j).add k

theorem perm (g) : HasOperatorLimit₂ V a b → HasOperatorLimit₂ V (fun i => (perm g).onMap (a i)) ((perm g).onMap b)
  | ⟨c, _, e, h⟩ => ⟨fun i => (GaussianFoundations.perm g).onMap (c i), by simp only [← Hom.map_graph]; exact HasLim.perm g, e.mono fun _ => congrArg _,
    by simp only [← Hom.map_graph, ← h]; exact V.lim_perm ..⟩

protected theorem «on» : HasOperatorLimit₂ V a b → (∀ᶠ i in 𝒰, On S (a i).graph) → On S b.graph
  | ⟨c, _, e, h⟩, o => h ▸ V.on_lim (by filter_upwards [e, o] with i e o; rwa [e])

theorem rk_le : HasOperatorLimit₂ V a b → (∀ᶠ i in 𝒰, rk (a i).range ≤ r) → rk b.range ≤ r
  | ⟨c, _, e, h⟩, l => by
    have k {L : Lin} (f : L.Map Unit Unit) : f.range = f.graph.map .snd := by simp [Lin.Map.range, Lin.Map.image, relImage]
    rw [k, ← h]; exact V.rk_map_lim_le (by filter_upwards [e, l] with i e l; rwa [e, ← k])

theorem eq_of_near (h : HasOperatorLimit₂ V a b) (k : HasOperatorLimit₂ V a' b') (l : ∀ ε > 0, ∀ᶠ i in 𝒰, rk (a i - a' i).range ≤ ε) : b = b' := by
  have z : (b - b').range = ⊥ := rk_eq_zero.1 ((rk_nonneg _).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => (h.sub k).rk_le (l ε p)))
  ext x : 1
  exact sub_eq_zero.1 (mem_bot.1 (z.le (Lin.Map.mem_image.2 ⟨x, by simp⟩)))

end HasOperatorLimit₂

variable (V)

theorem exists_to_zero (p : ∀ᶠ i in 𝒰, 0 < θ i) (s : S.Countable) (o : ∀ᶠ i in 𝒰, On S (a i).graph)
    (h : ∀ ε > 0, ∀ᶠ i in 𝒰, NearDivisible ε 0 (a i)) : ∃ b, HasOperatorLimit₂ V a b ∧ Divisible 0 b := by
  classical
  let c i := if On S (a i).graph then a i else 0
  have e : ∀ᶠ i in 𝒰, c i = a i := o.mono fun _ => (ite_eq_left ·)
  have l : HasLim fun i => (c i).graph := .of_on s fun i => by unfold c; split; exacts [‹_›, ((On S).subring Unit).zero_mem]
  obtain ⟨z, k⟩ := V.exists_point_res p
  have n : rk ((red (V.lim fun i => (c i).graph)).comap .inr) ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun ε q => by
    grw [← z.rk_eq, z.comap_le, k, ← ultralimit_comap]
    refine rk_ultralimit_le ?_
    filter_upwards [e, h ε q] with i e ⟨b, d, n⟩
    have := pol_add red.toSpec (a i - b) b
    rw [sub_add_cancel] at this
    rw [e]; exact this.trans (by linarith [pol_le_iff.2 d, pol_le_rk red.toSpec (a i - b)])
  obtain ⟨b, v⟩ := exists_value (x := V.point.toSpec) (a := ultralimitMap 𝒰 c) (by
    grw [← n, ← red.comap_le, red.rk_eq, pol, ← ultralimit_graph]; rfl)
  rw [hasValue_iff] at v
  exact ⟨b, ⟨c, l, e, v⟩, pol_le_iff.1 (by rwa [v] at n)⟩

structure Scaled : Prop where
  pos (i) : 0 < θ i
  scalar (s) : scalarGraph s = V.lim fun i => scalarGraph (s * θ i)

variable {V}

theorem Scaled.to_scalarMap (v : Scaled V) (s) : HasOperatorLimit₂ V (fun i => scalarMap (s * θ i)) (scalarMap s) :=
  ⟨_, .of_on Set.countable_empty fun i => Bop.on_power (K := K i) ∅ (s * θ i), .of_forall fun _ => rfl, by simp [Prevaluation.scalarRel_unit, v.scalar]⟩

theorem Scaled.exists_to (v : Scaled V) (s : S.Countable) (o : ∀ᶠ i in 𝒰, On S (a i).graph)
    (h : ∀ ε > 0, ∀ᶠ i in 𝒰, NearDivisible ε (r * θ i) (a i)) : ∃ b, HasOperatorLimit₂ V a b ∧ Divisible r b := by
  let u i := Bop.power (K i) (r * θ i)
  have e i (x) : scalarMap (r * θ i) * ((u i)⁻¹.1.val * x) = x := by rw [← mul_assoc, ← Bop.val_power, ← map_mul, (u i).mul_inv]; simp
  obtain ⟨b, t, d⟩ := exists_to_zero V (a := fun i => (u i)⁻¹.1.val * a i) (.of_forall v.pos) s
    (o.mono fun i => ((On S).subring Unit).mul_mem ((Bop.on_power S _).of_mul_eq_one (u i).mul_inv)) fun ε p => (h ε p).mono fun i ⟨b, d, n⟩ =>
      ⟨(u i)⁻¹.1.val * b, by rw [Divisible, ← act_le_act_iff (scalarMap_bijective (r * θ i)).1, ← act_mul, e]; simpa, by
        grw [← mul_sub, ← n]; exact (congrArg rk (Lin.Map.image_comp ..)).trans_le (Lin.Map.rk_image_le ..)⟩
  exact ⟨_, ((v.to_scalarMap r).mul t).congr (.of_forall fun i => e i _), by simpa using Divisible.mul (s := r) (by simp [Divisible]) d⟩

theorem HasOperatorLimit₂.divisible (t : HasOperatorLimit₂ V a b) (v : Scaled V) (h : ∀ ε > 0, ∀ᶠ i in 𝒰, NearDivisible ε (r * θ i) (a i)) : Divisible r b := by
  obtain ⟨c, _, e, -⟩ := id t
  obtain ⟨S, s, o⟩ := HasLim.exists_on fun i => (c i).graph
  obtain ⟨b', k, d⟩ := v.exists_to s (e.mono fun i e => e ▸ o i) h
  rwa [t.unique k (.of_forall fun _ => rfl)]

theorem _root_.SteinbergRankThree.Divisible.near {K : Lin} [Tensor K] [ValuedField K] {a : K.Map Unit Unit} {ε : ℝ} (h : Divisible r a) (p : 0 < ε) :
    NearDivisible ε r a := ⟨a, h, by simpa using p.le⟩

end SteinbergRankThree.Limit
