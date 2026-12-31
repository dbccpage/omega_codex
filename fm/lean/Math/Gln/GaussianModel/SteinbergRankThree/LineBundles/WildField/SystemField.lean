import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.InnerSymmetries02
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.DeFinetti
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.AdicLimits
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.BoundedOperators

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Lin.Sub Equiv
open GaussianFoundations.Laurent (Op)

variable {M F : Lin} [Sited M] [Tensor F] {Y : System M} {φ : Lax M F}

def System.Inner (Y : System M) : Prop := ∀ (g : Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) →
  ∀ ⦃ι : Type⦄ [Finite ι] (X : M.Sub ι), ∃ θ : Y.ring, IsUnit θ.1 ∧ On Rᶜ θ.1.graph ∧ turn θ.1.graph X = perm g X

theorem turn_eq_image {N : Lin} (r : Op N) (P) : turn r.graph P = (toMap r).image P := by ext; simp [Op.mem_turn_graph]

theorem turnHom_apply {N : Lin} {θ : Op N} (u : IsUnit θ) {ι : Type} [Finite ι] (X : N.Sub ι) : turnHom u X = turn θ.graph X := rfl

theorem System.smul_mem (Y : System M) (g : Perm Site) {r} (m : r ∈ Y.ring) : g • r ∈ Y.ring :=
  Subring.closure_le (t := Y.ring.comap (MulSemiringAction.toRingHom _ (Op M) g)) |>.2
    (by rintro _ ⟨_, c, m⟩; exact Subring.subset_closure ⟨_, c.image g, Y.gen_copy g _ m⟩) m

theorem Exact.Keeps.exists_swaps (k : Y.exact.Keeps φ) (h : ∀ {ι : Type} [Finite ι] (g) (X : M.Sub ι), φ (perm g X) = perm g (φ X)) (inner : Y.Inner) :
    ∃ E : SubField F, E.Swaps E ∧ (∀ r, E (k.hom r).graph) ∧ (∀ P : M.Sub Unit, Y.exact P → E (φ P)) ∧ E.toClass ≤ (State.of φ h).values.closure := by
  let A : Y.ring ⊕ {P : M.Sub Unit // Y.exact P} → M.Sub (Unit ⊕ Unit) := Sum.elim (·.1.graph) (·.1.pow _)
  refine ⟨.gen fun a => φ (A a), swaps_gen fun g R c f t => ?_, fun r => ?_, fun P p => ?_, fun ι _ X x => ?_⟩
  · obtain ⟨θ, u, o, e⟩ := inner g R c f (.pi fun p : t => perm p.1.1 (A p.1.2))
    have b := Op.isUnit_iff_bijective.1 u
    have im {P : M.Sub Unit} (p : Y.exact P) (e : turn θ.1.graph P = perm g P) : turn (k.hom θ).graph (φ P) = perm g (φ P) := by
      rw [turn_eq_image] at e ⊢
      rw [← k.image_eq θ p (by simpa [Op.ker_eq_bot.2 b.1] using Y.exact_bot) (e ▸ Y.exact.copy g p), e, h]
    have v : IsUnit (k.hom θ) := by
      have : (k.hom θ).range = ⊤ := by
        convert im Y.exact.top ((turnHom u).map_top.trans (by simp)) using 1 <;> ext <;> simp [Op.mem_turn_graph, Laurent.exists_unit_fun, Laurent.unit_fun_eq]
      exact Op.isUnit_iff_bijective.2 ⟨Op.ker_eq_bot.1 (rk_eq_zero.1 (by rw [Op.rk_ker, ← Op.rk_range, this]; simp)), Op.range_eq_top.1 this⟩
    refine ⟨_, v, ?_, ?_, fun ⟨q, a⟩ m => ?_⟩
    · rw [hom_apply, graph_op]; exact SubField.gen_self (fun a => φ (A a)) (.inl θ)
    · obtain ⟨T, l, c, e⟩ := o; exact ⟨T, l, c, fun g f => by rw [hom_apply, graph_op, ← h, e g f]⟩
    have part (X : t → M.Sub (Unit ⊕ Unit)) : (Lin.Sub.pi X).map (.pull (⟨_, m⟩, ·)) = X ⟨_, m⟩ := by
      classical
      refine le_antisymm (map_le_iff.2 fun x h => by simpa using mem_pi.1 h _) fun x h => ⟨fun p => if p.1 = ⟨_, m⟩ then x p.2 else 0, mem_pi.2 fun p => ?_, by simp⟩
      by_cases e : p = ⟨_, m⟩ <;> simp [e, h]
    replace e : turnHom u (perm q (A a)) = perm g (perm q (A a)) := by
      rw [← part fun p => perm p.1.1 (A p.1.2), Hom.map_map, Hom.map_map]; exact congrArg _ e
    rw [← h]
    obtain r | ⟨P, p⟩ := a
    · have e := (Op.turn_graph u (x := q • r.1) (y := g • q • r.1)).1 (by simpa [A, turnHom_apply] using e)
      have := congrArg k.hom (show θ * ⟨_, Y.smul_mem q r.2⟩ = ⟨_, Y.smul_mem g (Y.smul_mem q r.2)⟩ * θ from Subtype.ext e)
      rw [map_mul, map_mul, ← Op.turn_graph v] at this; simpa [A, graph_op, h] using this
    · have := im (Y.exact.copy q p) (by ext x; simpa [A, Unique.forall_iff, ← turnHom_apply u] using congr((fun _ => x ()) ∈ $e))
      change turnHom v _ = _ at this ⊢; simp only [A, Sum.elim_inr, Lax.map_pow, this]
  · rw [hom_apply, graph_op]; exact SubField.gen_self (fun a => φ (A a)) (.inl r)
  · convert Class.comap _ (f := .pull fun _ => ()) (SubField.gen_self (fun a => φ (A a)) (.inr ⟨P, p⟩)); ext; simp [A]
  · have : SubField.gen (fun a => φ (A a)) ≤ Laurent.core _ (State.of φ h).values.closed_closure :=
      SubField.gen_le.2 fun a => Laurent.core_apply.2 fun g => Class.le_closure _ (h g (A a) ▸ formulas_value (fun _ : Unit => φ) (perm g (A a)))
    simpa using Laurent.core_apply.1 (this x) 1

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] [SaturatedField K]

theorem System.exists_field (inner : Y.Inner) (κ : Bop K →+* Y.ring) (copy : ∀ (g : Perm Site) a, (κ (g • a)).1 = g • (κ a).1)
    (torsion : (State.self M).Torsion (κ · |>.1.graph)) :
    ∃ (F : Lin) (_ : Tensor F) (_ : Complete F) (_ : IsRich F) (j : SitedFieldEmbedding K F) (Φ : M.Sub Unit → F.Sub Unit), Picard.Adic j ∧ ∀ P, Y.exact P →
      rk (Φ P) = rk P ∧ (∀ g, Φ (perm g P) = perm g (Φ P)) ∧ (∀ e, e * e = e → (κ e).1.range = P → Φ P = j (Bop.val e).range) ∧
      ∀ Q, Y.exact Q → Y.exact (P ⊓ Q) → Y.exact (P ⊔ Q) → Φ (P ⊓ Q) = Φ P ⊓ Φ Q ∧ Φ (P ⊔ Q) = Φ P ⊔ Φ Q := by
  obtain ⟨F, _, _, φ, h, k, adic⟩ := Y.exact.exists_field isClosed_closure (subset_closure (s := {s : State M | s.Torsion (κ · |>.1.graph)}) torsion)
    (State.cut_closure fun s t => State.Torsion.cut (γ := (κ · |>.1.graph)) t (by simp [copy]))
  obtain ⟨j, e⟩ := exists_fEmb (k.hom.comp κ) fun g a => Op.graph_inj.1 (by simp [-Op.graph_inj, k.graph_op, copy, h])
  obtain ⟨E, swaps, op, test, le⟩ := k.exists_swaps h inner
  have m {ι : Type} [Finite ι] (X : K.Sub ι) : E (j X) := Laurent.mem_of_graphs (P := E.toClass.preimage j.toHom) (fun x =>
    denseRange_asOp.induction_on x ((E.closed.preimage j.toEmb _).preimage Op.continuous_graph) fun a => by
      rw [graph_asOp, Class.preimage_apply, e]; exact op _) X
  have rich : E.Rich := ⟨j.rich_range.packings.mono (by rintro _ _ _ ⟨X, -, rfl⟩; exact m X), swaps⟩
  have q (a) : φ (κ a).1.graph = E.incl (j.codRestrict E @m (Bop.val a).graph) := by rw [j.incl_codRestrict, e]; simp [k.graph_op]
  refine ⟨E.lin, inferInstance, inferInstance, rich.isRich_lin, j.codRestrict E @m, fun P => E.toLin (φ P), ?_, fun P p => ?_⟩
  · exact State.adic adic E.incl (fun X => le (E.incl_mem X)) q
  simp only [← E.incl.eq_iff, ← E.incl.rk_eq, E.incl.map_perm, Hom.map_inf, Hom.map_sup, E.incl_toLin (test P p), j.incl_codRestrict]
  refine ⟨k.rk_eq p, fun g => by rw [E.incl_toLin (test _ (Y.exact.copy g p)), h], ?_, fun Q q a b => ?_⟩; swap
  · rw [E.incl_toLin (test _ a), E.incl_toLin (test _ b), E.incl_toLin (test _ q)]; exact ⟨k.inf p q a b, k.sup p q a b⟩
  rintro a i rfl
  have r : j.onMap (Bop.val a) = toMap (k.hom (κ a)) := Lin.Map.graph_injective (by rw [← j.map_graph, e]; simp)
  rw [Lin.Map.range, j.map_image, r]
  refine le_antisymm (fun x m => Lin.Map.mem_image.2 ⟨x, by simp, ?_⟩) (by simpa using k.image_le (κ a) Y.exact.top (Q := (κ a).1.range) fun _ => by aesop)
  have := k.image_le (1 - κ a) p (Q := ⊥) (Lin.Map.image_le_iff.2 fun x m => by
    simp [(Op.mem_range_idem (by simp [← Subring.coe_mul, ← map_mul, i])).1 m, funext_iff]) (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)
  rw [map_sub, k.hom.map_one] at this
  simpa [Laurent.unit_fun_eq, sub_eq_zero, eq_comm (a := x ())] using this

end SteinbergRankThree.Bundles.DeFinettiTheory
