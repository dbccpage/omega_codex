import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Jets.ThinJets
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Kernels

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter Topology Model MulOpposite
variable {Λ : Lin} [World Λ] [Large Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} (M : Model N)
  {L : Type} [CField L] {φ : OpsIn L Λ} {α : Translations L Z} (p : φ.PresentsCover N α) {k : ℕ} {a : L}

namespace Jets

def both (k : ℕ) (s t : Poly (Const L)) (q : Fin k × (Unit ⊕ Unit)) : L := Sum.elim (fun _ => s) (fun _ => t) q.2 q.1

def defect (k : ℕ) (a : L) : (Fin k × (Unit ⊕ Unit) → L) →ₗ[Lᵐᵒᵖ] Poly L :=
  ∑ i : Fin k, Finsupp.lsingle i.1 ∘ₗ (LinearMap.proj (i, .inr ()) - a • LinearMap.proj (i, .inl ()))

theorem defect_apply (u) (n : ℕ) : defect k a u n = if h : n < k then u (⟨n, h⟩, .inr ()) - a * u (⟨n, h⟩, .inl ()) else 0 := by
  simp only [defect, LinearMap.sum_apply, Finsupp.finsetSum_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨n, h⟩ fun i e => Finsupp.single_eq_of_ne' (Fin.val_injective.ne e)]; simp
  · exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (by omega)

theorem defect_both {s t} (h : s ∈ width (Const L) k) (l : t ∈ width _ k) : defect k a (both k s t) = toField t - a • toField s := by
  ext n; rw [defect_apply]; split_ifs with c
  · simp [both]
  · simp [mem_width.1 h n (not_lt.1 c), mem_width.1 l n (not_lt.1 c)]

theorem defect_mem {u P} : defect k a u ∈ (M.kernels p).K P ↔ (fun i => u (i, .inr ()) - a * u (i, .inl ())) ∈ vecs φ (M.K k P) := by
  rw [M.mem_K p (k := k) (mem_width.2 fun n l => by simp [defect_apply, l.not_gt])]; simp [defect_apply]

theorem rk_defect {S Y V P} (s : N.field S) (y : N.field Y) (v : V ≤ (vecs φ S).map (defect k a))
    (h : ∀ x ∈ Y, (fun i => x (i, .inr ()) - φ a (x (i, .inl ()))) ∈ M.K k P) : Rk V ((M.kernels p).K P) ≤ .ofReal (exc S Y) := by
  rw [← p.onto.rk_vecs s y]
  refine (Rk.mono v (Submodule.map_le_iff_le_comap.2 fun u m => (defect_mem M p).2 fun x => ?_)).trans (Rk.map_le ..)
  simpa using h _ (m x)

theorem exists_values {ι : Type} [Finite ι] {s t : ι → Poly (Const L)} (o : a ⫫ M.frame) (h : ∀ i, (M.kernels p).Takes a (s i) (t i)) :
    ∀ᶠ k in atTop, (∀ i, s i ∈ width _ k ∧ t i ∈ width _ k) ∧ ∃ S, Neutral S ∧ M.Values S (φ a).graph ∧ ∀ i, both k (s i) (t i) ∈ vecs φ S := by
  have := Fintype.ofFinite ι
  filter_upwards [eventually_all.2 fun i => (Polys.eventually_width (s i)).and (Polys.eventually_width (t i))] with k w
  let S i := col φ (both k (s i) (t i))
  exact ⟨w, Finset.univ.sup S, Class.finsetSup _ fun i _ => p.onto_consts.mem_col _,
    Finset.sup_induction (p := (M.Values · _)) (.of_le bot_le) (fun _ h _ k => h.sup k) fun i _ =>
      (M.values_graph p o (s := Sum.elim (fun _ => s i) fun _ => t i) (by simp [w])).2 (h i),
    fun i => col_le.1 (Finset.le_sup (f := S) (Finset.mem_univ i))⟩

end Jets
open Jets

theorem Model.rules_linear {P : Profile Z} {a : L} {m : ℕ} {s t : Fin m → Poly (Const L)} {x : Fin m → L} (b : a ∈ (M.kernels p).tame)
    (o : a ⫫ M.frame) (h : ∀ i, (M.kernels p).Takes a (s i) (t i)) (z : ∑ i, op (x i) • toField (s i) ∈ (M.kernels p).K P) :
    ∑ i, op (x i) • toField (t i) ∈ (M.kernels p).K P := by
  refine (M.kernels p).saturated P (nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)) (Submodule.mem_span_singleton_self _)
  have i : (φ a).graph ⊓ ker .fst = ⊥ := rk_eq_zero.1 (by simpa [-rk_eq_zero] using rk_exact .fst (φ a).graph)
  obtain ⟨k, l, w, S, n, v, c⟩ := ((Jets.excess_inf_le₄ b (M.off_graph.2 o) i P (NNReal.coe_pos.2 e)).and (exists_values M p o h)).exists
  have := N.act.constants_le n; have := M.field_K k P
  grw [zero_add, ← ENNReal.ofReal_coe_nnreal, ← l S n v]
  refine rk_defect M p (a := 0) (by in_class) (by in_class) ((Submodule.span_singleton_le_iff_mem ..).2
    ⟨∑ i, op (x i) • both k (s i) (t i), fun y => ⟨(sum_mem fun i _ => (vecs φ S).smul_mem _ (c i)) y, ?_⟩, by simp [defect_both, w]⟩)
    fun _ h => by simpa using mem_left.1 h _
  have := (M.mem_K p (k := k) (mem_width.2 fun n l => by simp [fun i => mem_width.1 (w i).1 n l])).1 z y
  exact mem_comap.2 (by simpa [both] using this)

theorem Model.rules_thin {a : L} {ε : ℝ} (b : a ∈ (M.kernels p).tame) (o : a ⫫ M.frame) (e : 0 < ε) : ∀ᶠ β : Profile Z in Profile.thin 1,
    Rk (.span Lᵐᵒᵖ {v | ∃ s t, (M.kernels p).Takes a s t ∧ v = toField t - a • toField s}) ((M.kernels p).K β) ≤ .ofReal (ε * β.mass) := by
  filter_upwards [M.thin_values b (M.off_graph.2 o) e] with β l
  refine Rk.le_of_fg fun V le ⟨G, g⟩ => ?_
  obtain ⟨F, f, le⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.1 (g.trans_le le))
  rw [← Submodule.span_le, g] at le
  choose s t h q using fun i : F => f i.2
  obtain ⟨k, w, S, n, v, c⟩ := (exists_values M p o h).exists
  have := Tame.field b; have := M.field_K k β
  grw [← l k S n v]
  refine rk_defect M p (a := a) (N.act.constants_le n) (by in_class)
    (le.trans (Submodule.span_le.2 fun u m => ⟨_, c ⟨u, m⟩, by simp [defect_both, w, ← q]⟩)) fun x m => ?_
  obtain ⟨y, h, z, g, rfl⟩ := mem_sup.1 m
  rw [mem_left] at h
  convert sub_mem (h (.inr ())) (Op.apply_mem (On.indep_compl (M.on_K k β) (M.off_graph (φ := φ).2 o)) (h (.inl ()))) using 2 with i
  have : φ a (z (i, .inl ())) = z (i, .inr ()) :=
    Op.rel_graph (v := fun u => z (i, .inl u)) (w := fun u => z (i, .inr u)).1 (by unfold Lin.Sub.Rel; convert mem_right.1 g i with (_ | _) <;> rfl)
  simp [this]

end QuaternionForms.Global.Export
