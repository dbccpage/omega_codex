import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRoch.TameBasis
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Kernels

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Basic MulOpposite
open Set (range)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι κ L : Type} [Finite ι] [Finite κ] [CField L]
  {j k w : ℕ} {P : Profile Z} {φ : OpsIn L Λ} {α : Translations L Z}

namespace Basic
variable {B : Type} [Ring B]

theorem width_mono {v : Poly B} (h : v ∈ width B j) (l : j ≤ k) : v ∈ width B k := mem_width.2 fun n m => mem_width.1 h n (l.trans m)

theorem eventually_width (v : Poly B) : ∀ᶠ k in .atTop, v ∈ width B k :=
  (Filter.eventually_gt_atTop (v.support.sup id)).mono fun _ h => mem_width.2 fun _ l =>
    Finsupp.notMem_support_iff.1 fun m => (Finset.le_sup (f := id) m).not_gt (h.trans_le l)

variable (B k) in
def cut : Poly B →ₗ[Bᵐᵒᵖ] Fin k → B := .pi fun i => Finsupp.lapply i.1

@[simp] theorem cut_apply (v : Poly B) : cut k B v = fun i : Fin k => v i := rfl

theorem exists_poly (u : Fin k → B) : ∃ v ∈ width B k, ∀ i : Fin k, v i = u i :=
  ⟨.onFinset (.range k) (fun n => if h : n < k then u ⟨n, h⟩ else 0) (by simp +contextual), mem_width.2 fun _ l => by simp [l.not_gt], by simp⟩

end Basic

namespace Model
variable (M : Model N)

theorem off_graph {a : L} : M.Off (φ a).graph ↔ a ⫫ M.frame := by
  rw [← Op.lies_iff, apart_frame_iff]
  exact ⟨fun h => h.of fun g e => ops_ext (φ := φ) (by simp [e]), fun h => h.of fun g e => by rw [← φ.map_smul, e]⟩

theorem cut_mem_iff {v : Poly L} (h : v ∈ width L j) (l : j ≤ k) : cut k L v ∈ vecs φ (M.K k P) ↔ cut j L v ∈ vecs φ (M.K j P) :=
  forall_congr' fun m => by
    rw [← M.comap_K l, mem_comap, Mat.widen_app]
    congr! 2 with i
    split; exacts [rfl, by simp [mem_width.1 h i (by omega)]]

variable (φ) in
def kernel (P : Profile Z) : Submodule Lᵐᵒᵖ (Poly L) where
  carrier := {v | ∀ᶠ k in .atTop, cut k L v ∈ vecs φ (M.K k P)}
  zero_mem' := .of_forall fun _ => zero_mem _
  add_mem' h k := h.mp (k.mono fun _ b a => add_mem a b)
  smul_mem' a _ h := h.mono fun _ => Submodule.smul_mem _ a

theorem mem_kernel {v : Poly L} (h : v ∈ width L k) : v ∈ M.kernel φ P ↔ cut k L v ∈ vecs φ (M.K k P) :=
  (Filter.eventually_congr ((Filter.eventually_ge_atTop k).mono fun _ => M.cut_mem_iff h)).trans Filter.eventually_const

theorem rk_kernel {V : Submodule Lᵐᵒᵖ (Poly L)} (h : V ≤ width L k) : Rk V (M.kernel φ P) = Rk (V.map (cut k L)) (vecs φ (M.K k P)) := by
  rw [Rk.map_left, ← Rk.self_inf, ← Rk.self_inf V (.comap ..)]
  congr 1; ext; exact and_congr_right fun m => M.mem_kernel (h m)

variable [Large Λ] (p : φ.PresentsCover N α)

include p in
theorem rk_span_kernel {v : Poly L} (h : v ∈ width L k) : Rk (Lᵐᵒᵖ ∙ v) (M.kernel φ P) = .ofReal (exc (col φ (cut k L v)) (M.K k P)) := by
  rw [M.rk_kernel ((Submodule.span_singleton_le_iff_mem ..).2 h), Submodule.map_span, Set.image_singleton, p.onto.rk_span _ (M.field_K ..)]

def kernels : Kernels α where
  frame := M.frame
  K := M.kernel φ
  saturated P _ h v m := by
    obtain ⟨k, l⟩ := (eventually_width v).exists
    have := (Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 m)).trans h.le
    rw [M.rk_span_kernel p l] at this
    exact (M.mem_kernel l).2 (col_le.1 (excess_eq_zero₂.1 (le_antisymm (by simpa using this) (by simp))))
  smul_mem e h := Filter.Eventually.mono h fun k h => M.perm_K e k _ ▸ smul_mem_vecs.2 h
  mul_mem o h := Filter.Eventually.mono h fun k h m => by simpa using Op.apply_mem (indep_K ((M.off_graph (φ := φ)).2 o) ..) (h m)
  corank P k := by
    rw [M.rk_kernel le_rfl, show (width L k).map (cut k L) = vecs φ ⊤ from
      vecs_top (φ := φ) (ι := Fin k) ▸ top_unique fun u _ => (exists_poly u).imp fun _ h => ⟨h.1, funext h.2⟩,
      p.onto.rk_vecs N.field.top (M.field_K ..), excess_of_ge₂ le_top, rk_K, ← min_sub_sub_left, min_comm]
    simp
  sup P Q := by
    ext v
    obtain ⟨k, l⟩ := (eventually_width v).exists
    simp [M.mem_kernel l, K_sup, vecs_inf]
  shift_mem {P v} τ h := Filter.Eventually.mono h fun k h => by
    rw [← col_le] at h ⊢
    refine le_of_eq_of_le ?_ (M.act_K k P τ ▸ PHom.mono _ (p.onto.mem_col _) (M.field_K ..) h)
    have g := p.onto.graph
    rw [col, col, PHom.map_map _ _ (Class.inter _ fun _ => N.field.comap (g _)), PHom.map_inter _ fun _ => N.field.comap (g _)]
    simp only [PHom.map_comap _ _ (g _), cut_apply, Finsupp.mapRange_apply, p.act]
  tame := ⟨(opsOf M.tame).comap φ.toRingHom, fun _ h => (M.good_neutral (p.mem_consts.1 h)).tame,
    fun g a h => show M.tame (φ (g • a)).graph by simpa using Tame.copy (X := (φ a).graph) h g⟩
  inverse_tame {a} (h : M.tame (φ a).graph) := by
    by_cases u : IsUnit a
    · obtain ⟨u, rfl⟩ := u
      have e (u : Lˣ) m : φ ↑u⁻¹ (φ u m) = m := by rw [← Op.mul_apply, ← map_mul]; simp
      have : (φ (Ring.inverse u)).graph = (φ u).graph.relSymm := rel_ext fun a b => by
        simp only [rel_relSymm, Op.rel_graph, Ring.inverse_unit]; exact ⟨fun h => h ▸ e u⁻¹ _, fun h => h ▸ e u _⟩
      exact show M.tame (φ _).graph from this ▸ Class.relSymm _ h
    · simp [Ring.inverse_non_unit _ u]
  dense_tame := M.dense_tame p
  swap := M.swap
  swap_swap := M.swap_swap
  apart := M.apart

@[simp] theorem kernels_frame : (M.kernels p).frame = M.frame := rfl
@[simp] theorem kernels_swap : (M.kernels p).swap = M.swap := rfl
theorem mem_tame {a : L} : a ∈ (M.kernels p).tame ↔ M.tame (φ a).graph := .rfl
theorem mem_K {v : Poly L} (h : v ∈ width L k) : v ∈ (M.kernels p).K P ↔ (fun i : Fin k => v i) ∈ vecs φ (M.K k P) := M.mem_kernel h

theorem mem_K' {v : Poly L} (h : v ∈ width L k) : v ∈ (M.kernels p).K' P ↔ (fun i : Fin k => v i) ∈ vecs φ (perm M.swap (M.K k P)) := by
  rw [Kernels.mem_K', M.mem_K p (k := k) (mem_width.2 fun n l => by simp [mem_width.1 h n l]), ← smul_mem_vecs (g := M.swap)]
  simp [Pi.smul_def, smul_smul, M.swap_swap]

theorem rk_jets {V : Submodule Lᵐᵒᵖ (Poly L)} {X : Λ.Sub (Fin k)} (x : N.field X) (h : ∀ v, v ∈ V ↔ v ∈ width L k ∧ (fun i : Fin k => v i) ∈ vecs φ X) (P) :
    Rk V ((M.kernels p).K P) = .ofReal (exc X (M.K k P)) := by
  refine (M.rk_kernel fun v m => ((h v).1 m).1).trans (.trans ?_ (p.onto.rk_vecs x (M.field_K ..)))
  congr 1
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v m => ((h v).1 m).2) fun u m => ?_
  obtain ⟨v, l, e⟩ := exists_poly u
  exact ⟨v, (h v).2 ⟨l, by simpa [e]⟩, funext e⟩

theorem rk_span {v : Poly L} (h : v ∈ width L k) (P) : Rk (Lᵐᵒᵖ ∙ v) ((M.kernels p).K P) = .ofReal (exc (col φ fun i : Fin k => v i) (M.K k P)) :=
  M.rk_span_kernel p h

omit [Large Λ] in
theorem exc_col_sup_null_row [Fintype ι] {a : ι → L} (o : ∀ i, a i ⫫ M.frame) (s : Fin k × ι → L) (P) :
    exc (col φ s) ((M.K k P).left ι ⊔ (Op.null fun _ : Unit => fun i => φ (a i)).right _) = exc (col φ fun n => ∑ i, a i * s (n, i)) (M.K k P) := by
  replace o i := (M.off_graph (φ := φ)).2 (o i)
  let A (_ : Unit) : ι ⊕ Unit → Op Λ := Sum.elim (fun i => φ (a i)) fun _ => φ (-1)
  have rel x y : (Op.null A).Rel x y ↔ (fun _ => ∑ i, φ (a i) (x i)) = y := by simp [A, Lin.Sub.Rel, unit_fun_eq, add_neg_eq_zero]
  let r : Λ.Map ι Unit := ⟨_, _, rel⟩
  have ap x : r x = fun _ => ∑ i, φ (a i) (x i) := rfl
  have off : M.Off r.graph := by
    rw [show r.graph = Op.null A from rel_ext (by simp [rel, ap])]
    exact Op.null_mem fun _ => Sum.rec o fun _ => M.off_graph.2 (neg_apart one_apart)
  have ker : (Op.null fun _ : Unit => fun i => φ (a i)) = r.ker := by ext; simp [ap, unit_fun_eq]
  let R : Λ.Map (Fin k × ι) (Fin k) := (Lin.Map.ofMat (.pull (·, ()))).comp (r.right _)
  have ap' x : R x = fun n => ∑ i, φ (a i) (x (n, i)) := by simp [R, ap]
  have l : (M.K k P).left ι ⊔ r.ker.right _ ≤ R.preimage (M.K k P) := sup_le
    (fun x m => by simpa [ap'] using fun_sum_mem (s := .univ) fun i _ => Op.apply_mem (indep_K (o i) ..) (mem_left.1 m i))
    fun x m => by simp_all [unit_fun_eq, ap, ap']
  have m : r.range.pow (Fin k) ≤ R.range := fun y m => by
    choose x _ e using fun n => Lin.Map.mem_image.1 (mem_pow.1 m n)
    exact Lin.Map.mem_image.2 ⟨fun q => x q.1 q.2, mem_top, (ap' _).trans (funext fun n => congrFun (e n) ())⟩
  have e := eq_of_le_of_rk_le l <| by
    have := excess_mono₃ m (le_refl (M.K k P))
    rw [exc, sup_comm, rk_sup_pow (indep_K (X := r.range) (Class.relImage _ off M.Off.top) ..)] at this
    rw [R.rk_preimage, rk_left_sup_right (indep_K (X := r.ker) (Class.relPreimage _ off (Class.bot _)) ..), Nat.card_prod, Nat.cast_mul]
    linear_combination this + (rk (M.K k P) - Nat.card (Fin k)) * r.rk_ker_add_range
  rw [ker, e, excess_columnModule, excess_columnModule]
  congr 2; ext; simp [ap']

theorem values_null [Fintype ι] [Fintype κ] {a : κ → ι → L} (o : ∀ r i, a r i ⫫ M.frame) {s : ι → Poly (Const L)} (h : ∀ i, s i ∈ width _ k) :
    M.Values (col φ.consts fun q : Fin k × ι => s q.2 q.1) (Op.null fun r i => φ (a r i)) ↔ ∀ r, (M.kernels p).Vanishes (∑ i, a r i • toField (s i)) := by
  trans ∀ r, M.Values (col φ fun q : Fin k × ι => s q.2 q.1) (Op.null fun _ : Unit => fun i => φ (a r i))
  · refine ⟨fun h r => h.mono le_rfl fun _ => by simp +contextual, fun h => ?_⟩
    refine (Finset.inf_induction (s := .univ) (p := fun X => M.Off X ∧ M.Values (col φ fun q : Fin k × ι => s q.2 q.1) X) ⟨by simp, .of_le (by simp)⟩
      (fun _ a _ b => ⟨M.Off.inf a.1 b.1, a.2.inf b.2 a.1 b.1⟩) fun r _ => ⟨Op.null_mem fun _ i => M.off_graph.2 (o r i), h r⟩).2.mono le_rfl fun _ => by simp
  · refine forall_congr' fun r => forall₂_congr fun ε q => Filter.eventually_congr (.of_forall fun β => ?_)
    rw [M.exc_col_sup_null_row (o r), M.rk_span p (k := k) (mem_width.2 fun n l => by simp [mem_width.1 (h _) n l]),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg q.le β.mass_nonneg)]
    simp

theorem values_graph {a : L} (o : a ⫫ M.frame) {s : Unit ⊕ Unit → Poly (Const L)} (h : ∀ i, s i ∈ width _ k) :
    M.Values (col φ.consts fun q : Fin k × _ => s q.2 q.1) (φ a).graph ↔ (M.kernels p).Takes a (s (.inl ())) (s (.inr ())) := by
  convert M.values_null p (a := fun _ : Unit => Sum.elim (fun _ => -a) fun _ => 1) (fun _ => Sum.rec (fun _ => neg_apart o) fun _ => one_apart) h
  · ext; simp [mem_graph, neg_add_eq_zero]
  · simp [Kernels.Takes, neg_add_eq_sub]

theorem mem_sections {X : Λ.Sub (Fin w)} (x : M.tame X) (o : M.Off X) {J}
    (j : ∀ v, v ∈ J ↔ v ∈ width _ w ∧ (fun i : Fin w => v i) ∈ evecs φ X) {d : Poly₂ (Const L)} (h : ∀ n, d n ∈ width _ k) :
    d ∈ (M.kernels p).sections J ↔ (∀ n, w ≤ n → d n = 0) ∧ M.Values (col φ.consts fun q : Fin k × Fin w => d q.2 q.1) X := by
  obtain ⟨e, t, c, f⟩ := M.exists_basis p x (Set.countable_range M.frame) o
  have ap i j : e i j ⫫ M.frame := apart_frame_iff.2 (t i j).2
  let a (i j : Fin w) : L := (if i = j then 1 else 0) - e i j
  have off i j : a i j ⫫ M.frame := sub_apart (ite_apart one_apart zero_apart) (CSubring.Ty.coe_apart (ap i j))
  have null : (Op.null fun i j => φ (a i j)) = X := by
    ext u
    trans ∀ i, u i = ∑ j, φ (e i j) (u j)
    · simp [a, DFunLike.ite_apply, sub_eq_zero]
    · exact ⟨fun q => (funext q).symm ▸ fun_sum_mem fun j _ => c j _, fun m i => (f u m i).symm⟩
  rw [← null, M.values_null p off (s := fun i => d i) fun _ => h _]
  refine ⟨fun m => ?_, fun ⟨z, v⟩ => ?_⟩
  · clear h
    induction m using Submodule.span_induction with
    | mem d m =>
      obtain ⟨_, v, s, m, -, h⟩ := m
      simp only [j] at m
      refine ⟨fun n l => Kernels.Vanishes.eq_zero (T := M.kernels p) (by simpa [mem_width.1 (m _).1 n l] using h n), fun r => ?_⟩
      have z i : ∑ n, a r n * v i n = 0 := ops_ext (φ := φ) fun u => by simpa using Op.mem_null.1 (null.ge ((m i).2 u)) r
      have := sum_mem (S := (M.kernels p).vanishing) (t := .univ) fun (n : Fin w) _ => (h n).mul (off r n)
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul] at this
      rwa [Finset.sum_comm, Finset.sum_eq_zero (f := fun i => ∑ n, (a r n * v i n) • toField (s i)) (by simp [← Finset.sum_smul, z]), sub_zero] at this
    | zero => exact ⟨by simp, fun _ => (congrArg (· ∈ (M.kernels p).vanishing) (by ext; simp)).mp (zero_mem _)⟩
    | add _ _ _ _ u v =>
      exact ⟨fun n l => by simp [u.1 n l, v.1 n l], fun r => (congrArg (· ∈ (M.kernels p).vanishing)
        (by ext; simp [mul_add, Finset.sum_add_distrib])).mp ((M.kernels p).vanishing.add_mem (u.2 r) (v.2 r))⟩
    | smul b _ _ u =>
      exact ⟨fun n l => by simp [u.1 n l], fun r => (congrArg (· ∈ (M.kernels p).vanishing)
        (by ext; simp [Finset.sum_mul, mul_assoc])).mp ((M.kernels p).vanishing.smul_mem (op (b.unop : L)) (u.2 r))⟩
  · choose u l q using fun j => exists_poly (e · j)
    refine Submodule.subset_span ⟨w, u, fun i => d i, fun i => (j _).2 ⟨l i, by simpa only [q] using c i⟩, fun i n => ?_, fun n => ?_⟩ <;>
      obtain m | m := lt_or_ge n w
    · rw [q i ⟨n, m⟩]; exact ⟨(t ..).1, ap ..⟩
    · rw [mem_width.1 (l i) n m]; exact ⟨by simp, zero_apart⟩
    · simpa [a, sub_smul, q _ ⟨n, m⟩] using v ⟨n, m⟩
    · exact (congrArg (· ∈ (M.kernels p).vanishing) (by ext; simp [z n m, mem_width.1 (l _) n m])).mp (zero_mem _)

theorem mem_lat_iff {v : Poly (Entire L)} :
    v ∈ (M.kernels p).lat P w ↔ v ∈ width _ w ∧ (fun i : Fin w => v i) ∈ evecs φ (perm M.swap (M.K w P)) := by
  have : ofEnt v ∈ width L w ↔ v ∈ width _ w := by simp only [mem_width, ofEnt_apply, ← CSubring.Ty.coe_inj, CSubring.Ty.coe_zero]
  rw [← this]; exact and_comm.trans (and_congr_right (M.mem_K' p))

theorem mem_D (m : M.Mild P) {d : Poly₂ (Const L)} (h : ∀ n, d n ∈ width _ k) :
    d ∈ (M.kernels p).D P w ↔ (∀ n, w ≤ n → d n = 0) ∧ (fun q : Fin k × Fin w => d q.2 q.1) ∈ vecs φ.consts (M.D k w P) := by
  have g := (m.good w).copy M.swap
  rw [← col_le, D, g.le_Γ (M.off_K ..) (p.onto_consts.mem_col _)]
  exact M.mem_sections p g.tame (M.off_K ..) (fun _ => M.mem_lat_iff p) h

end Model
end QuaternionForms.Global.Export
