import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRoch.RiemannRochTheorem
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.RiemannRoch.ColumnModules
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.OperatorField
import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.DefinableSubmodules

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Basic
open Set (range)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι L : Type} [Finite ι] [CField L] {X : Λ.Sub ι}
  {φ : OpsIn L Λ} {α : Translations L Z}

omit [Finite ι] in
theorem Basic.exists_projection [Fintype ι] (t : Matrix ι ι L) : ∃ e c : Matrix ι ι L, (∀ i j, e i j ∈ entire L ∧ c i j ∈ consts L) ∧
    e * t = t ∧ (∃ s, e = t * (s : Matrix ι ι L)) ∧ e * c = e ∧ c * e = c := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨t, t, by simp [eq_iff_true_of_subsingleton]⟩
  obtain ⟨u, m, s, -, a⟩ := QuaternionForms.Rigid.exists_units (Const L) ι t
  replace m i j k l : (u i j * u k l : L) = if j = k then (u i l : L) else 0 := by simpa [apply_ite] using congrArg (Const.incl L) (m i j k l)
  replace s : ∑ i, (u i i : L) = 1 := by simpa using (map_sum (Const.incl L) ..).symm.trans (congrArg _ s)
  let ψ (x : L) : Matrix ι ι L := .of fun i j => ∑ l, u l i * x * u j l
  have mul x y : ψ x * ψ y = ψ (x * y) := by
    ext i j
    conv_rhs => rw [← one_mul y, ← s]
    simp [ψ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc, ← mul_assoc (u _ _ : L) (u _ _ : L), m]
    exact Finset.sum_comm
  have eq : ψ (∑ i, ∑ j, t i j * u i j) = t := by
    have c i j k l : (u i j : L) * t k l = t k l * u i j := (Const.coe_apart_iff.2 (((a.apply i).apply j).symm.entry k l).symm).comm
    ext i j
    simp only [ψ, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, c]
    simp [mul_assoc (t _ _), m, ← Finset.mul_sum, s]
  obtain ⟨e, h, k, ⟨b, d⟩, c, n, p, q⟩ := exists_entire_idem (∑ i, ∑ j, t i j * u i j)
  exact ⟨ψ e, ψ c, fun _ _ => ⟨sum_mem fun _ _ => mul_mem (mul_mem (by simp) h) (by simp), sum_mem fun _ _ => mul_mem (mul_mem (by simp) n) (by simp)⟩,
    by rw [← eq, mul, k], ⟨ψ b, by rw [d, ← mul, eq]⟩, by rw [mul, p], by rw [mul, q]⟩

def Basic.app [Fintype ι] (φ : OpsIn L Λ) (a : Matrix ι ι L) : (ι → Λ.M) →+ (ι → Λ.M) :=
  .mk' (fun x i => ∑ j, φ (a i j) (x j)) fun _ _ => by ext; simp [Finset.sum_add_distrib]

omit [Finite ι] in
theorem Basic.app_apply [Fintype ι] (a : Matrix ι ι L) (x) : app φ a x = fun i => ∑ j, φ (a i j) (x j) := rfl

omit [Finite ι] in
theorem Basic.app_app [Fintype ι] (a b : Matrix ι ι L) (x) : app φ a (app φ b x) = app φ (a * b) x := by
  ext; simp [app_apply, Matrix.mul_apply]; exact Finset.sum_comm

variable [Large Λ] (p : φ.PresentsCover N α)
include p

theorem _root_.QuaternionForms.OpsIn.PresentsCover.onto : Onto φ N.field := ⟨p.mem_range, hasProducts_large N.act.constants_le⟩

theorem _root_.QuaternionForms.OpsIn.PresentsCover.onto_consts : Onto φ.consts (constants Λ) := by
  refine ⟨⟨fun ⟨a, e⟩ => e ▸ p.mem_consts.1 a.mem, fun h => ?_⟩, hasProducts_large le_rfl⟩
  obtain ⟨a, rfl⟩ := p.mem_range.2 (N.act.constants_le h)
  exact ⟨.mk a (p.mem_consts.2 h), rfl⟩

theorem Basic.exists_along [Fintype ι] (x : N.field X) : ∃ (e : Matrix ι ι L) (C : Λ.Sub ι), (∀ i j, e i j ∈ entire L) ∧ Neutral C ∧
    ∀ u v, app φ e u = v ↔ v ∈ X ∧ u - v ∈ C := by
  obtain ⟨t, a, b⟩ := p.onto.exists_idem x
  obtain ⟨e, c, m, f, ⟨s, d⟩, h, k⟩ := exists_projection t
  refine ⟨e, Op.null fun i j => φ (c i j), fun _ _ => (m ..).1, Op.null_mem fun _ _ => p.mem_consts.1 (m ..).2, fun u v => ?_⟩
  rw [show u - v ∈ Op.null (fun i j => φ (c i j)) ↔ app φ c (u - v) = 0 by rw [Op.mem_null, funext_iff]; rfl, map_sub, sub_eq_zero]
  refine ⟨?_, fun ⟨n, q⟩ => ?_⟩
  · rintro rfl; exact ⟨by rw [d, ← app_app]; exact fun_sum_mem fun j _ => a j _, by rw [app_app, k]⟩
  · have : app φ t v = v := funext (b v n)
    rw [← h, ← app_app, q, app_app, h, ← this, app_app, f]

theorem Basic.exists_neutral (x : N.field X) : ∃ C, Neutral C ∧ IsCompl X C := by
  have := Fintype.ofFinite ι
  obtain ⟨e, C, -, n, h⟩ := exists_along p x
  exact ⟨C, n, .of_le (fun u ⟨a, b⟩ => mem_bot.2 (((h u u).2 ⟨a, by simp⟩).symm.trans ((h u 0).2 (by simpa using b))))
    fun u _ => mem_sup_iff_sub.2 ⟨_, (h u _).1 rfl⟩⟩

variable (M : Model N)

omit p in
theorem Model.exists_basis (p : φ.PresentsCover N α) [Fintype ι] (x : M.tame X) {T : Set Site} (c : T.Countable) (o : On Tᶜ X) :
    ∃ e : Matrix ι ι (Entire L),
      (∀ i j, M.tame (φ (e i j)).graph ∧ Laurent.Lies Tᶜ (e i j)) ∧ (∀ j, (e · j) ∈ evecs φ X) ∧ ∀ x ∈ X, ∀ i, ∑ j, φ (e i j) (x j) = x i := by
  classical
  obtain ⟨e, C, m, n, h⟩ := exists_along p (Tame.field x)
  have one j (u : Unit → Λ.M) : app φ e ((Mat.extend fun _ => j).app u) = fun i => φ (e i j) (u ()) := by
    simp [app_apply, Function.extend_def, apply_dite (φ _)]
  have t i j : M.tame (φ (e i j)).graph := by
    have := (M.good_neutral n).tame
    rw [show (φ (e i j)).graph = (relOfMat (.pull fun _ => i)).relComp (X.comap .snd ⊓ C.comap ((Mat.extend fun _ => j).comp .fst - .snd)) from
      rel_ext fun u v => by
        have k w : (X.comap .snd ⊓ C.comap ((Mat.extend fun _ => j).comp .fst - .snd)).Rel u w ↔ (fun i => φ (e i j) (u ())) = w := by
          rw [← one, h]; simp [Lin.Sub.Rel]
        simp only [rel_relComp, k]; simp [unit_fun_eq]]
    exact Class.relComp _ (Class.relOfMat _) (by in_class)
  have a j : (e · j) ∈ vecs φ X := fun m => ((h ..).1 (one j fun _ => m)).1
  have b : X ≤ Op.null fun i j => φ (e i j) - if i = j then 1 else 0 := fun u m => by
    simpa [app_apply, funext_iff, DFunLike.ite_apply, sub_eq_zero] using (h u u).2 ⟨m, by simp⟩
  obtain ⟨S, s, l⟩ := Laurent.exists_lies e
  obtain ⟨g, f, d⟩ := exists_move_off (Tame.isBundle_of_tame x) o c s
  refine ⟨fun i j => .mk (g • e i j) (by simp [m]), fun i j => ⟨by simpa using Tame.copy (t i j) g, CSubring.Ty.lies_coe.1 ?_⟩,
    fun j => f ▸ smul_mem_vecs.2 (a j), fun u m => ?_⟩
  · exact (Laurent.Lies.image (l.of fun _ e => congrFun₂ e i j) g).mono d
  · have : X ≤ Op.null fun i j => g • (φ (e i j) - if i = j then 1 else 0) := f ▸ ((perm g).mono b).trans_eq (by simp [Op.null, relPreimage])
    simpa [smul_sub, DFunLike.ite_apply, sub_eq_zero] using this m

theorem Model.dense_tame : Dense {a : L | M.tame (φ a).graph} := Metric.dense_iff.2 fun a ε e => by
  obtain ⟨X, x, d⟩ := Class.closure_iff.1 (M.closure_tame (p.onto.graph a)) ε e
  obtain ⟨C, n, c⟩ := exists_neutral p (X := X.comap .inr) (N.field.comap (Tame.field x))
  obtain ⟨D, n', c'⟩ := exists_neutral p (X := X.map .fst) (N.field.map (Tame.field x))
  have rel u v : (X ⊓ C.comap .snd ⊔ D.map .inl).Rel u v ↔ v ∈ C ∧ ∃ w ∈ D, X.Rel (u - w) v := by
    rw [Lin.Sub.Rel, sup_comm, mem_sup_iff_sub]
    simp [← Pi.sub_def, ← Pi.zero_def, ← Sum.elim_sub_sub, Lin.Sub.Rel]; tauto
  obtain ⟨b, g⟩ := Op.exists_graph (Γ := X ⊓ C.comap .snd ⊔ D.map .inl).2 ⟨top_unique fun u _ => by
    obtain ⟨u, h, w, m, rfl⟩ := mem_sup.1 (c'.sup_eq_top.ge (mem_top (x := u)))
    obtain ⟨v, r⟩ := mem_map_fst.1 h
    obtain ⟨s, k, v, q, rfl⟩ := mem_sup.1 (c.sup_eq_top.ge (mem_top (x := v)))
    exact mem_map_fst.2 ⟨v, (rel ..).2 ⟨q, w, m, by simpa using r.sub (show X.Rel 0 s by simpa [Lin.Sub.Rel] using k)⟩⟩, bot_unique fun v h => by
    obtain ⟨q, w, m, r⟩ := (rel 0 v).1 (by simpa [Lin.Sub.Rel] using h)
    have := mem_bot.1 (c'.inf_eq_bot.le ⟨mem_map_fst.2 ⟨v, r⟩, sub_mem (H := D) (zero_mem _) m⟩)
    exact c.inf_eq_bot.le ⟨by simpa [Lin.Sub.Rel] using this ▸ r, q⟩⟩
  have t : M.tame b.graph := by have := (M.good_neutral n).tame; have := (M.good_neutral n').tame; rw [g]; in_class
  obtain ⟨b, rfl⟩ := p.mem_range.2 (Tame.field t)
  refine ⟨b, ?_, t⟩
  have h₁ := Op.dist_graph (x := φ b) (y := φ a)
  have h₂ : exc (φ b).graph (φ a).graph ≤ exc X (φ a).graph + rk D := by grw [g, excess_sup_le₂, inf_le_left, excess_le_rk₂ (D.map _), rk_map_le]
  have h₃ := (rk_le_rk_add_excess ..).trans (add_le_add_right (excess_map_le₃ .fst (φ a).graph X) _)
  have h₄ := rk_sup_add_inf (X.map .fst) D
  rw [← map_sub, φ.rank_map, dist_eq_two_mul_excess] at h₁
  simp only [c'.sup_eq_top, c'.inf_eq_bot, rk_bot, Op.graph_fst, Op.rk_graph, dist_eq_excess_add_excess] at h₁ h₃ h₄ d
  rw [mem_ball_iff_norm]; linarith

end QuaternionForms.Global.Export
