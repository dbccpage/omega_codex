import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Independence
import Gln.GaussianModel.Foundations.Galois.NormalBasis.FactorExchange

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function
open Galois (SubField SitedFieldEmbedding turn mem_turn)
variable {L L' : Lin} {ι : Type} [Finite ι] {S : Set Site}

theorem exists_unit_fun {M : Type} {p : (Unit → M) → Prop} : (∃ v, p v) ↔ ∃ a, p fun _ => a := ⟨fun ⟨v, h⟩ => ⟨v (), h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩
theorem unit_fun_eq {M : Type} {v w : Unit → M} : v = w ↔ v () = w () := funext_iff.trans Unique.forall_iff

namespace Op
variable {x y e f θ : Op L} {a b : L.M} {v : Unit → L.M} {X Y : L.Sub Unit}

instance : AddMonoidHomClass (Op L) L.M L.M := { map_add := fun x => map_add x.1, map_zero := fun x => map_zero x.1 }

@[ext] theorem ext (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h
@[simp] theorem zero_apply : (0 : Op L) a = 0 := rfl
@[simp] theorem one_apply : (1 : Op L) a = a := rfl
@[simp] theorem add_apply : (x + y) a = x a + y a := rfl
@[simp] theorem neg_apply : (-x) a = -x a := rfl
@[simp] theorem sub_apply : (x - y) a = x a - y a := rfl
@[simp] theorem mul_apply : (x * y) a = x (y a) := rfl
@[simp] theorem intCast_apply (n : ℤ) : (n : Op L) a = n • a := rfl
@[simp] theorem sum_apply {α : Type*} (s : Finset α) (x : α → Op L) : (∑ i ∈ s, x i) a = ∑ i ∈ s, x i a :=
  map_sum (AddMonoidHom.mk' (fun x : Op L => x a) fun _ _ => rfl) ..

theorem eq_of_graph_le (h : x.graph ≤ y.graph) : x = y := ext fun a => (rel_graph.1 (rel_le_iff.1 h (fun _ => a) (fun _ => x a) (by simp))).symm
@[simp] theorem graph_inj : x.graph = y.graph ↔ x = y := ⟨fun h => eq_of_graph_le h.le, congrArg _⟩
@[simp] theorem graph_fst : x.graph.map .fst = ⊤ := (exists_graph.1 ⟨x, rfl⟩).1
@[simp] theorem graph_inr : x.graph.comap .inr = ⊥ := (exists_graph.1 ⟨x, rfl⟩).2
theorem graph_one : (1 : Op L).graph = relOfMat 1 := rel_ext (by simp [unit_fun_eq])
theorem graph_mul : (x * y).graph = x.graph.relComp y.graph := rel_ext (by simp [exists_unit_fun])

theorem graph_add : (x + y).graph = (relOfMat (.fst + .snd)).relComp ((x.graph.relProd y.graph).relComp (relOfMat (.pair 1 1))) :=
  rel_ext fun v w => by
    simp only [rel_relComp, rel_relOfMat, exists_eq_left']; simp [unit_fun_eq]
    exact ⟨fun h => ⟨Sum.elim (x ∘ v) (y ∘ v), by simpa⟩, by grind⟩

def ker (x : Op L) : L.Sub Unit := x.graph.comap .inl

@[simp] theorem mem_range : v ∈ x.range ↔ ∃ a, x a = v () := mem_map_snd.trans (by simp [exists_unit_fun])
@[simp] theorem mem_ker : v ∈ x.ker ↔ x (v ()) = 0 := by simp [ker, ← relPreimage_bot]
@[simp] theorem range_map (φ : Hom L L') : (x.map φ).range = φ x.range := by simp [range]
@[simp] theorem ker_map (φ : Hom L L') : (x.map φ).ker = φ x.ker := by simp [ker]
@[simp] theorem range_one : (1 : Op L).range = ⊤ := by ext; simp
@[simp] theorem range_zero : (0 : Op L).range = ⊥ := by ext; simp [unit_fun_eq, eq_comm]
theorem range_mul_le : (x * y).range ≤ x.range := fun _ h => let ⟨_, e⟩ := mem_range.1 h; mem_range.2 ⟨_, e⟩

theorem range_add_le : (x + y).range ≤ x.range ⊔ y.range := fun _ h =>
  let ⟨a, e⟩ := mem_range.1 h; mem_sup.2 ⟨fun _ => x a, by simp, fun _ => y a, by simp, unit_fun_eq.2 e⟩

theorem range_eq_top : x.range = ⊤ ↔ Surjective x :=
  ⟨fun h b => mem_range (v := fun _ => b).1 (by simp [h]), fun h => top_unique fun _ _ => mem_range.2 (h _)⟩

theorem ker_eq_bot : x.ker = ⊥ ↔ Injective x := by
  simp only [injective_iff_map_eq_zero', SetLike.ext_iff, mem_ker, mem_bot, unit_fun_eq]; exact ⟨fun h a => h fun _ => a, fun h _ => h _⟩

def mapHom (φ : Hom L L') : Op L →+* Op L' :=
  .mk' ⟨⟨map φ, graph_inj.1 (by simp [graph_one])⟩, fun _ _ => graph_inj.1 (by simp [graph_mul])⟩ fun _ _ => graph_inj.1 (by simp [graph_add])

@[simp] theorem mapHom_apply (φ : Hom L L') : mapHom φ x = x.map φ := rfl

theorem idem_apply (i : e * e = e) : e (e a) = e a := DFunLike.congr_fun i a
theorem mem_range_idem (i : e * e = e) : v ∈ e.range ↔ e (v ()) = v () := mem_range.trans ⟨fun ⟨_, h⟩ => h ▸ idem_apply i, fun h => ⟨_, h⟩⟩
theorem range_one_sub (i : e * e = e) : (1 - e).range = e.ker := by ext; rw [mem_range_idem (IsIdempotentElem.one_sub i)]; simp

theorem idem_ext (i : e * e = e) (j : f * f = f) (r : e.range ≤ f.range) (k : e.ker ≤ f.ker) : e = f := ext fun a => by
  have p := (mem_range_idem j).1 (@r (fun _ => e a) (by simp))
  simpa [p, sub_eq_zero] using @k (fun _ => e a - a) (by simp [idem_apply i])

theorem exists_proj (h : IsCompl X Y) : ∃ e : Op L, e * e = e ∧ e.range = X ∧ e.ker = Y := by
  obtain ⟨e, g⟩ := (exists_graph (Γ := X.comap .snd ⊓ Y.comap (.fst - .snd))).2
    ⟨top_unique fun v _ => mem_map_fst.2 (by simpa [Lin.Sub.Rel, Pi.sub_def] using mem_sup_iff_sub.1 (h.sup_eq_top.ge (mem_top (x := v)))),
      by rw [← h.inf_eq_bot]; ext; simp [Pi.sub_def]⟩
  have k (v w : Unit → L.M) : e (v ()) = w () ↔ w ∈ X ∧ v - w ∈ Y := by rw [← rel_graph, g]; simp [Lin.Sub.Rel]
  have i : e * e = e := ext fun a => (k (fun _ => e a) fun _ => e a).2 ⟨((k (fun _ => a) _).1 rfl).1, by simp⟩
  exact ⟨e, i, by ext v; rw [mem_range_idem i]; simp [k], by ext v; simpa using k v 0⟩

theorem range_add (i : e * e = e) (j : f * f = f) (p : e * f = 0) (q : f * e = 0) : (e + f).range = e.range ⊔ f.range :=
  range_add_le.antisymm (sup_le (by simpa [add_mul, *] using range_mul_le (x := e + f) (y := e)) (by simpa [add_mul, *] using range_mul_le (x := e + f) (y := f)))

theorem isUnit_iff_bijective : IsUnit x ↔ Bijective x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, p, q⟩ := isUnit_iff_exists.1 h
    exact bijective_iff_has_inverse.2 ⟨y, DFunLike.congr_fun q, DFunLike.congr_fun p⟩
  obtain ⟨y, g⟩ := (exists_graph (Γ := x.graph.relSymm)).2
    ⟨by rw [← relPreimage_top, relPreimage_relSymm, relImage_top]; exact range_eq_top.2 h.2,
      by rw [← relImage_bot, relImage_relSymm, relPreimage_bot]; exact ker_eq_bot.2 h.1⟩
  have k a b : y a = b ↔ x b = a := by simpa using congrArg (·.Rel (fun _ => a) fun _ => b) g
  exact ⟨⟨x, y, ext fun a => (k ..).1 rfl, ext fun a => (k ..).2 rfl⟩, rfl⟩

theorem isPacking_iff {Θ : L.Sub (Unit ⊕ Unit)} :
    IsPacking Θ ↔ (∃ Q : L.Sub Unit, Θ.map .fst = Q.pow Unit) ∧ Θ.map .snd = ⊤ ∧ Θ.comap .inr = ⊥ ∧ Θ.comap .inl = ⊥ := by
  have a : Θ ⊓ .ker .fst = (Θ.comap .inr).map .inr := by rw [map_comap_eq, map_inr, Lin.Sub.ker, comap_fst, inf_comm]
  have b : Θ ⊓ .ker .snd = (Θ.comap .inl).map .inl := by rw [map_comap_eq, map_inl, Lin.Sub.ker, comap_snd, inf_comm]
  refine Iff.trans (b := _ ∧ _ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩ ?_
  simp only [a, b, map_inl, map_inr, ← prod_bot, Lin.Sub.prod_inj, true_and, and_true]

@[simp] theorem isPacking_graph : IsPacking x.graph ↔ IsUnit x := by
  simp [isUnit_iff_bijective, Bijective, ← ker_eq_bot, ← range_eq_top, isPacking_iff, range, ker, and_comm]

theorem exists_unit [Ranked L] {Θ : L.Sub (Unit ⊕ Unit)} (h : IsPacking Θ) : ∃ θ : Op L, IsUnit θ ∧ θ.graph = Θ := by
  obtain ⟨θ, rfl⟩ := exists_graph.2 ⟨h.packs.map_fst.trans (rk_eq_card.1 (by simp [h.rk_base])), (isPacking_iff.1 h).2.2.1⟩
  exact ⟨θ, isPacking_graph.1 h, rfl⟩

theorem mem_turn_graph {X : L.Sub ι} {w} : w ∈ turn θ.graph X ↔ ∃ v ∈ X, (fun i => θ (v i)) = w := by
  simp only [mem_turn, funext_iff]; congr! 4; exact rel_graph

theorem turn_eq_iff (u : IsUnit θ) {X Y : L.Sub ι} : turn θ.graph X = Y ↔ ∀ v, (fun i => θ (v i)) ∈ Y ↔ v ∈ X := by
  have b : Bijective fun (v : ι → L.M) i => θ (v i) := (isUnit_iff_bijective.1 u).comp_left
  rw [eq_comm, SetLike.ext_iff, b.2.forall]; simp [mem_turn_graph, b.1.eq_iff]

theorem apply_mem_turn (u : IsUnit θ) {X : L.Sub ι} {v : ι → L.M} : (fun i => θ (v i)) ∈ turn θ.graph X ↔ v ∈ X := (turn_eq_iff u).1 rfl v

theorem turn_graph (u : IsUnit θ) : turn θ.graph x.graph = y.graph ↔ θ * x = y * θ := by
  simp only [turn_eq_iff u, mem_iff_rel, rel_graph, DFunLike.ext_iff, mul_apply]
  exact ⟨fun h a => ((h (Sum.elim (fun _ => a) fun _ => x a)).2 rfl).symm, fun h v => by rw [← h, (isUnit_iff_bijective.1 u).1.eq_iff]⟩

def turnEmb [Tensor L] (u : IsUnit θ) : Emb L L :=
  have n {ι κ} (f : Mat ι κ) (v : ι → L.M) : f.app (fun i => θ (v i)) = fun k => θ (f.app v k) := funext (f.app_natural (θ : L.M →+ L.M) v)
  ⟨.mk' (turn θ.graph) (by simp [turn_eq_iff u, apply_mem_turn u]) (fun f X => by ext; simp [mem_turn_graph, n])
    (by simp [turn_eq_iff u, apply_mem_turn u, n]), Galois.rk_turn (isPacking_graph.2 u)⟩

@[simp] theorem turnEmb_apply [Tensor L] (u : IsUnit θ) (X : L.Sub ι) : turnEmb u X = turn θ.graph X := rfl

section
variable [Ranked L]

@[simp] theorem rk_range : rk x.range = ‖x‖ := rfl
@[simp] theorem rk_graph : rk x.graph = 1 := by simp [← rk_map_fst_add x.graph]
@[simp] theorem rk_ker : rk x.ker = 1 - ‖x‖ := eq_sub_of_add_eq' ((rk_map_snd_add _).trans rk_graph)

theorem dist_graph : dist x.graph y.graph = 2 * ‖x - y‖ := by
  have := rk_map_fst_add (x.graph ⊓ y.graph)
  rw [show (x.graph ⊓ y.graph).map .fst = (x - y).ker by ext; rw [mem_map_fst]; simpa [exists_unit_fun, sub_eq_zero] using eq_comm,
    comap_inf, rk_inf_eq_dist x.graph] at this
  simp at this; linarith

end

section
variable [Sited L]

@[simp] theorem graph_smul (g : Sym) : (g • x).graph = perm g x.graph := graph_map ..
@[simp] theorem range_smul (g : Sym) : (g • x).range = perm g x.range := range_map _
@[simp] theorem ker_smul (g : Sym) : (g • x).ker = perm g x.ker := ker_map _

instance : MulSemiringAction Sym (Op L) where
  one_smul _ := graph_inj.1 (by simp)
  mul_smul _ _ _ := graph_inj.1 (by simp [perm_mul])
  smul_zero _ := map_zero (mapHom _)
  smul_add _ := map_add (mapHom _)
  smul_one _ := map_one (mapHom _)
  smul_mul _ := map_mul (mapHom _)

theorem lies_iff : Lies S x ↔ On S x.graph := by simp only [Lies, ← graph_inj, graph_smul]; rfl
theorem apart_iff : x ⫫ y ↔ Indep x.graph y.graph := by simp only [Laurent.Apart, lies_iff, Indep]
instance : Nominal (Op L) := ⟨fun _ => lies_iff.2 (on_univ _)⟩

end

variable [Tensor L]

theorem apply_mem {X : L.Sub ι} (i : Indep X x.graph) {v} (h : v ∈ X) : (fun i => x (v i)) ∈ X := by
  obtain ⟨w, m, e⟩ := mem_map.1 ((tens_map i .fst).le (show (fun p => v p.1) ∈ _ by simpa))
  convert (mem_tens.1 m).1 (.inr ()) with i
  rw [← rel_graph.1 (mem_iff_rel.1 ((mem_tens.1 m).2 i)), ← congrFun e (i, ())]; simp

theorem tensor (h : x ⫫ y) : x * y = y * x ∧ ‖x * y‖ = ‖x‖ * ‖y‖ := by
  rw [apart_iff] at h
  refine ⟨ext fun a => ?_, ?_⟩
  · simpa [mem_iff_rel] using apply_mem h (v := Sum.elim (fun _ => a) fun _ => x a) (by simp [mem_iff_rel])
  rw [← rk_range, show (x * y).range = x.graph.relImage y.range by simp [range, ← relImage_top, graph_mul], rk_relImage,
    Indep.rk_inf (R := y.range) (Q := x.graph.comap .inl) (by unfold range; indep), ← ker]
  simp; ring

end Op
end GaussianFoundations.Laurent
