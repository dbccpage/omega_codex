import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets
import Gln.GaussianModel.RankTwo.Planes.Matrices.Frame
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology ValuedField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {ι κ κ' : Type} [Finite ι] [Finite κ] [Finite κ']

variable (Q R K) in
structure Ordinary extends Acts Q R K where
  res : Acts Q R K.Res
  sites : Set Site
  countable : sites.Countable
  on_act {a} : Entries R a → (On sites).HasMap (act a)
  red_act {a} : Entries R a → ValuedField.red (act a).graph = (res.act a).graph

namespace Ordinary
variable (𝒜 : Ordinary Q R K) {T : τ → Qbar[X] → Qbar[X]} {m : τ → Qbar[X]} {t v : ℝ}

theorem on_res_act {a} (h : Entries R a) : (On 𝒜.sites).HasMap (𝒜.res.act a) := by
  rw [Class.HasMap, ← 𝒜.red_act h]; exact Point.on _ (𝒜.on_act h)

theorem stable {Y : K.Sub ι} (h : On 𝒜.sitesᶜ Y) : 𝒜.Stable Y := fun _ e _ => mem_of_rk_tens (Tensor.rk_tens (𝒜.on_act e) h)

theorem stable_res {Y : K.Res.Sub ι} (h : On 𝒜.sitesᶜ Y) : 𝒜.res.Stable Y := fun _ e _ => mem_of_rk_tens (Tensor.rk_tens (𝒜.on_res_act e) h)

section
variable [RingClosed R] {α β : τ → Type} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] (A : Space Q α κ) (B : Space Q β κ') {a : ∀ i, Matrix (β i) (α i) Qbar}

theorem on_op (h : Entries R a) : (On 𝒜.sites).HasMap (𝒜.op A B a) := 𝒜.hasMap_op A B fun _ _ => 𝒜.on_act (h.part ..)

theorem on_res_op (h : Entries R a) : (On 𝒜.sites).HasMap (𝒜.res.op A B a) := 𝒜.res.hasMap_op A B fun _ _ => 𝒜.on_res_act (h.part ..)

theorem red_op (h : Entries R a) : ValuedField.red (𝒜.op A B a).graph = (𝒜.res.op A B a).graph := by
  have := Fintype.ofFinite κ; have := Fintype.ofFinite κ'
  have r : Reduction.Reduces (ValuedField.red (K := K)).toSpec (𝒜.op A B a) (𝒜.res.op A B a) := by
    rw [funext₂ (𝒜.op_apply A B), funext₂ (𝒜.res.op_apply A B)]
    exact .blocks (u := fun l k x => 𝒜.act (A.part B a l k) (fun _ => x) ()) (u' := fun l k x => 𝒜.res.act (A.part B a l k) (fun _ => x) ())
      fun l k => ⟨_, fun _ _ => Lin.Map.rel_graph (f := 𝒜.act (A.part B a l k)), fun _ _ => 𝒜.red_act (h.part A B l k) ▸ Lin.Map.rel_graph⟩
  exact Lin.Sub.rel_ext fun x y => (r.rel_iff (fun _ _ => Lin.Map.rel_graph) x y).trans Lin.Map.rel_graph.symm

end

variable [PolyClosed R] [Q.Linear]

theorem on_oper (h : IsOper R T) : (On 𝒜.sites).HasMap (𝒜.oper κ κ' T) := 𝒜.on_op _ _ h.block

theorem on_res_oper (h : IsOper R T) : (On 𝒜.sites).HasMap (𝒜.res.oper κ κ' T) := 𝒜.on_res_op _ _ h.block

theorem red_oper (h : IsOper R T) : ValuedField.red (𝒜.oper κ κ' T).graph = (𝒜.res.oper κ κ' T).graph := 𝒜.red_op _ _ h.block

end Ordinary

variable {f : K.Map ι κ} {g : K.Res.Map ι κ}

theorem red_le_preimage (h : ValuedField.red f.graph = g.graph) {Y : K.Sub ι} {Z : K.Sub κ} (l : Y ≤ f.preimage Z) :
    ValuedField.red Y ≤ g.preimage (ValuedField.red Z) := by
  rw [← Lin.Map.image_le_iff] at l ⊢
  have k : Reduction.Keeps (ValuedField.red (K := K)).toSpec .fst f.graph := by simp [Reduction.Keeps, h]
  rw [Lin.Map.image, ← h]
  exact (k.relImage_le (by simp)).trans (Lax.mono _ l)

namespace Ordinary
variable (𝒜 : Ordinary Q R K) {T : τ → Qbar[X] → Qbar[X]} {m : τ → Qbar[X]} {t v : ℝ} [PolyClosed R] [Q.Linear]

theorem oper_mem_red (h : IsOper R T) {Y : K.Sub κ} {Z : K.Sub κ'} (l : ∀ x ∈ Y, 𝒜.oper κ κ' T x ∈ Z) {x} (m : x ∈ ValuedField.red Y) :
    𝒜.res.oper κ κ' T x ∈ ValuedField.red Z :=
  Lin.Map.mem_preimage.1 (red_le_preimage (𝒜.red_oper h) (fun x m => Lin.Map.mem_preimage.2 (l x m)) m)

theorem range_le_red (h : IsOper R T) : (𝒜.res.oper κ κ' T).range ≤ ValuedField.red (𝒜.oper κ κ' T).range :=
  Lin.Map.image_le_iff.2 (by simpa using red_le_preimage (𝒜.red_oper (κ := κ) (κ' := κ') h) (Y := ⊤) (Lin.Map.image_le_iff.1 le_rfl))

theorem red_polys (z : 0 ≤ v) : ValuedField.red (𝒜.polys κ v) = 𝒜.res.polys κ v :=
  (eq_of_le_of_rk_le (a := 𝒜.res.polys κ v) (b := ValuedField.red (𝒜.polys κ v)) (𝒜.range_le_red (.jet .zero _))
    (by rw [Spec.rk_eq, Acts.rk_polys_eq_min _ z, Acts.rk_polys_eq_min _ z])).symm

theorem on_polys : On 𝒜.sites (𝒜.polys κ v) := (𝒜.on_oper (.jet .zero _)).image (Class.top _)

theorem on_res_polys : On 𝒜.sites (𝒜.res.polys κ v) := (𝒜.on_res_oper (.jet .zero _)).image (Class.top _)

end Ordinary
end RankTwoForms.Integers.Orbits
