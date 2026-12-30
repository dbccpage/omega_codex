import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Smoothing.AuxiliarySubspace
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
noncomputable section
namespace Maass.Congruence.Smoothing
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Function
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {P : Class Ω} {θ τ : (Op Ω)ˣ} {X Y Z Z' : Ω.Sub ι} {δ δ' : ℝ}

def act (θ : (Op Ω)ˣ) : Emb Ω Ω := Op.turnEmb θ.isUnit

theorem act_eq : act θ X = turn θ.1.graph X := rfl

theorem mem_act {w} : w ∈ act θ X ↔ ∃ v ∈ X, (fun i => θ.1 (v i)) = w := Op.mem_turn_graph

theorem act_mul : act (θ * τ) X = act θ (act τ X) := by ext; simp [mem_act]

@[simp] theorem act_one : act 1 X = X := by ext; simp [mem_act]

@[simp] theorem act_act_inv : act θ (act θ⁻¹ X) = X := by simp [← act_mul]

theorem act_off (i : Indep X θ.1.graph) : act θ X = X := (turnEmb_apply _).symm.trans (turnEmb_of_indep (Op.isPacking_graph.2 θ.isUnit) i)

theorem mul_mem (h : P θ.1.graph) (h' : P τ.1.graph) : P (θ * τ).1.graph := by rw [Units.val_mul, Op.graph_mul]; exact P.relComp h h'

theorem inv_mem (h : P θ.1.graph) : P θ⁻¹.1.graph := by
  have : θ⁻¹.1.graph = θ.1.graph.relSymm := rel_ext fun x y => by
    simp only [Op.rel_graph, rel_relSymm]; constructor <;> intro e <;> simp [← e, ← Op.mul_apply]
  exact this ▸ P.relSymm h

theorem exists_op (f : Ω.Map Unit Unit) : ∃ θ : Op Ω, θ.graph = f.graph ∧ ∀ y, f (fun _ => y) = fun _ => θ y :=
  (Op.exists_graph.2 ⟨f.graph_total, f.graph_functional⟩).imp fun θ e => ⟨e, fun y => by rw [← Lin.Map.rel_graph, ← e, Op.rel_graph]⟩

theorem exists_unit (f : Ω.Map Unit Unit) (i : Injective f) : ∃ θ : (Op Ω)ˣ, θ.1.graph = f.graph ∧ ∀ y, f (fun _ => y) = fun _ => θ.1 y := by
  obtain ⟨θ, e, h⟩ := exists_op f
  refine ⟨(Op.isUnit_iff_bijective (x := θ).2 ⟨fun a b k => congrFun (@i (fun _ => a) (fun _ => b) (by rw [h, h, k])) (), fun b => ?_⟩).unit, e, h⟩
  obtain ⟨x, k⟩ := (f.injective_iff_surjective rfl).1 i fun _ => b
  exact ⟨x (), congrFun ((h (x ())).symm.trans k) ()⟩

variable (κ) in
theorem exists_diag (h : P θ.1.graph) : ∃ f : Ω.Map κ κ, P.HasMap f ∧ ∀ x, f x = fun a => θ.1 (x a) := by
  let g : Ω.Map Unit Unit := .ofGraph θ.1.graph Op.graph_fst Op.graph_inr
  have e (y) : g y = fun _ => θ.1 (y ()) := by rw [← Lin.Map.rel_graph, Lin.Map.graph_ofGraph, Op.rel_graph]
  have m : P.HasMap g := by rwa [Class.HasMap, Lin.Map.graph_ofGraph]
  exact ⟨(Lin.Map.ofMat (.pull (·, ()))).comp ((g.right κ).comp (.ofMat (.pull Prod.fst))), .comp (.ofMat _) (.comp m.right (.ofMat _)),
    fun x => by ext; simp [e]⟩

theorem exists_image (h : P θ.1.graph) : ∃ f : Ω.Map ι ι, P.HasMap f ∧ ∀ X, act θ X = f.image X :=
  (exists_diag ι h).imp fun f h => ⟨h.1, fun X => by ext; simp [mem_act, h.2]⟩

theorem act_mem (h : P θ.1.graph) (x : P X) : P (act θ X) := (exists_image h).elim fun _ h => h.2 X ▸ h.1.image x

def Into (P : Class Ω) (δ : ℝ) (X Y : Ω.Sub ι) : Prop := ∃ θ : (Op Ω)ˣ, P θ.1.graph ∧ exc (act θ X) Y ≤ δ

namespace Into

theorem of_excess_le₃ (h : exc X Y ≤ δ) : Into P δ X Y := ⟨1, by simp [Op.graph_one], by simpa⟩

theorem mono {P' : Class Ω} (h : Into P δ X Y) (l : δ ≤ δ') (p : P ≤ P' := by rfl) : Into P' δ' X Y := h.imp fun _ h => ⟨p h.1, h.2.trans l⟩

theorem trans : Into P δ X Y → Into P δ' Y Z → Into P (δ + δ') X Z := fun ⟨θ, m, h⟩ ⟨τ, n, k⟩ =>
  ⟨τ * θ, mul_mem n m, (excess_triangle₄ _ (act τ Y) _).trans (add_le_add (by simpa [act_mul]) k)⟩

theorem symm : Into P δ X Y → Into P (δ + rk Y - rk X) Y X := fun ⟨θ, m, h⟩ => ⟨θ⁻¹, inv_mem m, by
  rw [← (act θ).excess_hom_eq, act_act_inv, excess_swap₂, (act θ).rk_eq]; linarith⟩

end Into

theorem apply_mem {f : Ω.Map κ μ} {R} (m : (On Rᶜ).HasMap f) (o : On R Z) {x : ι → κ → Ω.M} (h : ∀ a, (x · a) ∈ Z) (b) : (fun i => f (x i) b) ∈ Z := by
  classical
  have := Fintype.ofFinite κ
  have k (a) : (fun i => f (Pi.single a (x i a)) b) ∈ Z := by
    obtain ⟨θ, e, k⟩ := exists_op ((Lin.Map.ofMat (.pull fun _ => b)).comp (f.comp (.ofMat (.of (fun y => Pi.single a (y ())) fun g x k => by by_cases h : k = a <;> simp [h]))))
    convert Op.apply_mem (x := θ) (e ▸ On.indep_compl o (Class.HasMap.comp (.ofMat _) (m.comp (.ofMat _)))) (h a) with i
    simpa using congrFun (k (x i a)) ()
  convert sum_mem (S := Z) (t := Finset.univ) fun a _ => k a
  rw [Finset.sum_apply, ← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]

variable [Complete Ω] {F : SubField Ω} {R R₀ S S' : Set Site} {U U' Q Q' : Ω.Sub Unit} (r : F.Rich)
include r

theorem exists_map_off (c : R.Countable) {Y : Ω.Sub κ} (x : F X) (y : F Y) (o : On Rᶜ X) (o' : On Rᶜ Y) (e : rk X = rk Y) :
    ∃ f : Ω.Map ι κ, F.HasMap f ∧ (On Rᶜ).HasMap f ∧ f.image X = Y := by
  obtain ⟨f, m, l, h⟩ := r.exists_general_map (Y := fun _ : Unit => X) (fun _ => le_baseConstantPart x) y
  obtain ⟨g, fix, off⟩ := exists_perm_off c (Class.prod _ o o') f.graph
  have k : f.image X = Y := eq_of_le_of_rk_le ((f.image_mono le_top).trans l) (by simp [h (), e])
  refine ⟨(perm g : Emb Ω Ω).toHom.onMap f, by simpa only [Class.HasMap, ← Hom.map_graph] using F.perm_mem g m, by simpa [Class.HasMap] using off, ?_⟩
  have h₁ : perm g X = X := by simpa using congr(($fix).map .fst)
  have h₂ : perm g Y = Y := by simpa using congr(($fix).map .snd)
  simpa [h₁, h₂] using congr(perm g $k)

theorem exists_change (c : R.Countable) {ψ : Ω.Map Unit κ} {ψ' : Ω.Map Unit μ} (m : P.HasMap ψ) (m' : P.HasMap ψ') (le : F.toClass ⊓ On Rᶜ ≤ P)
    (i : Injective ψ) (i' : Injective ψ') (e : ψ.range = (U ⊓ Q).pow κ) (e' : ψ'.range = (U ⊓ Q').pow μ) (u : On R U) (q : F Q) (q' : F Q')
    (o : On Rᶜ Q) (o' : On Rᶜ Q') (z : On R Z) (x : ∀ y ∈ X, ∀ a, (fun i => ψ (fun _ => y i) a) ∈ Z)
    (y : ∀ y : ι → _, (∀ a, (fun i => ψ' (fun _ => y i) a) ∈ Z) → y ∈ Y) : Into P 0 X Y := by
  have one {κ} [Finite κ] {ψ : Ω.Map Unit κ} {Q} (i : Injective ψ) (e : ψ.range = (U ⊓ Q).pow κ) (o : On Rᶜ Q) : rk U * rk (Q.pow κ) = 1 := by
    have : rk ψ.range = 1 := by simpa using ψ.rk_image_eq ⊤ i
    rw [e, rk_pow, (On.indep_compl u o).rk_inf] at this; rw [rk_pow]; linarith
  have eq := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (one i e o)) ((one i e o).trans (one i' e' o').symm)
  obtain ⟨f, k, off, im⟩ := exists_map_off r c (Class.pow _ q) (Class.pow _ q') (Class.pow _ o) (Class.pow _ o') eq
  have mem (y) : ψ y ∈ U.pow κ ⊓ Q.pow κ := by rw [← pow_inf, ← e]; simp
  have tot (y) : ∃ w, ψ' w = f (ψ y) := by
    suffices f (ψ y) ∈ ψ'.range by simpa
    rw [e', pow_inf]
    exact ⟨mem_pow.2 (apply_mem (x := fun _ : Unit => ψ y) off u (mem_pow.1 (mem y).1)), im.le (Lin.Map.mem_image.2 ⟨_, (mem y).2, rfl⟩)⟩
  let g : Ω.Map Unit Unit := .ofGraph (ψ'.graph.relSymm.relComp (f.comp ψ).graph)
    (top_unique fun y _ => mem_map_fst.2 ((tot y).imp fun w e => by simpa))
    (bot_unique fun w h => by simpa [map_eq_zero_iff ψ' i'] using mem_comap_inr.1 h)
  have h (y) : ψ' (g y) = f (ψ y) := by simpa [g, Lin.Map.graph_ofGraph] using (Lin.Map.rel_graph (f := g) (x := y)).2 rfl
  have ker : Q.pow κ ⊓ f.ker = ⊥ := by simpa [im, eq, -rk_pow] using f.rk_exact (Q.pow κ)
  obtain ⟨θ, gr, ap⟩ := exists_unit g ((injective_iff_map_eq_zero g).2 fun y e => (map_eq_zero_iff ψ i).1 <|
    ker.le (show ψ y ∈ _ from ⟨(mem y).2, by simp [← h, e]⟩))
  refine ⟨θ, by rw [gr, Lin.Map.graph_ofGraph]; exact P.relComp (P.relSymm m') (Class.HasMap.comp (le ⟨k, off⟩) m), (excess_eq_zero₂.2 fun _ a => ?_).le⟩
  obtain ⟨v, w, rfl⟩ := mem_act.1 a
  exact y _ (by simpa only [← ap, h] using apply_mem off z (x v w))

theorem exists_nudge (c : R.Countable) (u : F U) (u' : F U') (o : On Rᶜ U) (o' : On Rᶜ U') (e : rk U = rk U') :
    ∃ τ : (Op Ω)ˣ, (F.toClass ⊓ On Rᶜ) τ.1.graph ∧ act τ U = U' ∧ ∀ X ≤ (U ⊓ U').pow ι, X ≤ act τ X := by
  obtain ⟨f, m, b, im, k, -⟩ := r.exists_auto u u' e
  obtain ⟨g, fix, off⟩ := exists_perm_off c (Class.prod _ o o') f.graph
  have h₁ : perm g U = U := by simpa using congr(($fix).map .fst)
  have h₂ : perm g U' = U' := by simpa using congr(($fix).map .snd)
  let f' := (perm g : Emb Ω Ω).toHom.onMap f
  have im : f'.image U = U' := by simpa [h₁, h₂] using congr(perm g $im)
  have k : U ⊓ U' ≤ (f' - 1).ker := inf_eq_left.1 (by simpa [h₁, h₂, -inf_eq_left] using congr(perm g $(inf_eq_left.2 k)))
  obtain ⟨τ, gr, ap⟩ := exists_unit f' (f'.injective_iff.2 (by simpa using congr(perm g $(f.injective_iff.1 b.1))))
  have ap (y : Unit → _) : (fun i => τ.1 (y i)) = f' y := (ap (y ())).symm
  refine ⟨τ, by rw [gr]; exact ⟨by simpa only [f', ← Hom.map_graph] using F.perm_mem g m, by simpa [f'] using off⟩, by rw [← im]; ext; simp [mem_act, ap],
    fun X l x h => mem_act.2 ⟨x, h, funext fun i => ?_⟩⟩
  simpa [← ap, funext_iff, sub_eq_zero] using k (mem_pow.1 (l h) i)

theorem into_down (c : Cancel S ⊥ U) (c' : Cancel S' ⊥ U') (cR : R.Countable) (s : S ∪ S' ∪ R₀ ⊆ R) (u : F U) (q : F Q) (q' : F Q') (o : On Rᶜ Q)
    (o' : On Rᶜ Q') (n : Q ≠ ⊥) (m : c.In F.toClass) (m' : c'.In F.toClass) (d : Disjoint (S ∪ c.new) R₀) (d' : Disjoint (S' ∪ c'.new) R₀)
    (t : (F.toClass ⊓ On R₀ᶜ) θ.1.graph) (e : act θ (U ⊓ Q) = U' ⊓ Q') (z : On (S ∪ R₀) Z) (z' : On (S' ∪ R₀) Z') :
    Into (F.toClass ⊓ On R₀ᶜ) (exc (act θ (Z ⊓ Q.pow ι)) Z' / rk (U ⊓ Q)) (c.down Z) (c'.down Z') := by
  have ran {S} {U : Ω.Sub Unit} (c : Cancel S ⊥ U) : c.ψ.range = (U ⊓ c.Q).pow _ := by simpa using c.range
  have inj {S} {U : Ω.Sub Unit} (c : Cancel S ⊥ U) : Injective c.ψ := c.ψ.injective_iff.2 (by simpa using c.injective)
  have mem {S} {U : Ω.Sub Unit} (c : Cancel S ⊥ U) {Z : Ω.Sub ι} {y} : y ∈ c.down Z ↔ ∀ a, (fun i => c.ψ (fun _ => y i) a) ∈ Z := by simp [c.mem_down]
  obtain ⟨A, sA, cA, a⟩ := On.exists_countable o
  obtain ⟨B, cB, b⟩ := exists_on θ.1.graph
  have oU := c.on_top; have oU' := c'.on_top
  have i : Indep U Q := by sites
  obtain ⟨x, k, new⟩ := r.exists_cancel (S := S ∪ A) (E' := ⊥) (E := U ⊓ Q) (Class.bot _) (F.inf u q)
    (bot_lt_iff_ne_bot.2 (mt rk_eq_zero.2 (i.rk_inf ▸ mul_ne_zero (by simpa using c.pos.ne') (mt rk_eq_zero.1 n))))
    ((cR.mono (by sites)).union cA) (Class.bot _) (by sites) (cR.union cB)
  have p : (F.toClass ⊓ On R₀ᶜ).HasMap x.ψ := ⟨k.1, by sites [x.on_ψ]⟩
  have le {S : Set Site} : F.toClass ⊓ On (S ∪ R₀)ᶜ ≤ F.toClass ⊓ On R₀ᶜ := fun _ _ _ h => ⟨h.1, On.mono h.2 (by simp)⟩
  have h₁ := exists_change (P := F.toClass ⊓ On R₀ᶜ) (R := S ∪ R₀) (Q' := Q ⊓ x.Q) (ψ := c.ψ) r (cR.mono (by sites)) ⟨m.1, by sites [c.on_ψ]⟩ p le (inj c) (inj x)
    (ran c) (by rw [ran]; exact congrArg _ (inf_assoc ..)) (On.inl oU) m.2 (F.inf q k.2) (by sites [c.on_Q, c.disjoint]) (by sites [x.on_Q]) z
    (fun _ => (mem c).1) fun _ => (mem x).2
  obtain ⟨f, w, ap⟩ := exists_diag (Fin x.n) t
  have im (X) : f.image X = act θ X := by ext; simp [mem_act, ap]
  have h₂ := exists_change (P := F.toClass ⊓ On R₀ᶜ) (R := S' ∪ R₀) (Q := Q' ⊓ x.Q) (ψ' := c'.ψ) (X := x.down (act θ⁻¹ Z')) r (cR.mono (by sites)) (w.comp p)
    ⟨m'.1, by sites [c'.on_ψ]⟩ le (fun y z h => inj x (by simpa [ap, funext_iff, (Op.isUnit_iff_bijective.1 θ.isUnit).1.eq_iff] using h)) (inj c')
    (by rw [Lin.Map.range, Lin.Map.image_comp, ← Lin.Map.range, ran, im, Lax.map_pow, Hom.map_inf, e, act_off (by sites [x.on_Q]), inf_assoc U'])
    (ran c') (On.inl oU') (F.inf q' k.2) m'.2 (by sites [x.on_Q]) (by sites [c'.on_Q, c'.disjoint]) z'
    (fun y h a => by simpa [ap] using (mem_act (θ := θ)).2 ⟨_, (mem x).1 h a, rfl⟩) fun _ => (mem c').2
  refine ((h₁.trans (.of_excess_le₃ le_rfl)).trans h₂).mono ?_
  rw [zero_add, add_zero, x.excess_down (by sites) (act_mem (inv_mem (by sites)) (by sites)), ← (act θ).excess_hom_eq]
  simp only [pow_bot, sup_bot_eq, act_act_inv, rk_bot, sub_zero]
  exact div_le_div_of_nonneg_right (excess_mono₃ ((act θ).mono (inf_le_inf_left _ (pow_mono inf_le_right))) le_rfl) (rk_nonneg _)

end Maass.Congruence.Smoothing
