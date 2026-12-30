import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.MovingFamily
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.Displacement

noncomputable section

open Function Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Integral

variable {A B B' Ω Ω' α α' κ : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite B'] [Nonempty B']
  [AddCommGroup Ω] [Finite Ω] [AddCommGroup Ω'] [Finite Ω'] (P : Points) (M : Model) {p : ℕ}

theorem dist_info_le {Z : A → α} {W : A → α'} (hZ : IsUniform Z) (hW : IsUniform W) (c : A → κ) {k : ℝ}
    (small : √(logRange c) ≤ k) (h : ∀ x y, c x = c y → (Z x = Z y ↔ W x = W y)) :
    dist (P.info Z) (P.info W) ≤ 2 * k := by
  grw [← small]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  linarith [P.dist_info_sq_le hZ hW c h, sq_sqrt (logRange_nonneg c)]

theorem sqrt_logRange_le [Finite κ] {c : A → κ} {K : Set κ} (h : ∀ x, c x ∈ K) :
    √(logRange c) ≤ √(log K.ncard) := sqrt_le_sqrt (logRange_le_log_ncard K.toFinite h)

theorem pair_info_le (v : M.Place p) (δ : ℝ) {X : A × B → κ} {X₁ : A → α} {X₂ : B → α'}
    (h₁ : IsUniform X₁) (h₂ : IsUniform X₂) (same : ∀ a b b', X (a, b) = X (a, b') ↔ X₂ b = X₂ b')
    (le : ∀ x y, X x = X y → X₁ x.1 = X₁ y.1) (commute : ∀ x a, X₁ x.1 = X₁ a → ∃ b, X (a, b) = X x)
    (y₁ : M.Point A) (y₂ : M.Point B) : (M.atDepth v δ).pair (M.sum y₁ y₂) (M.info X) ≤
      (M.atDepth v δ).pair y₁ (M.info X₁) + (M.atDepth v δ).pair y₂ (M.info X₂) := by
  have both (x y : A × B) : (x.1, X₂ x.2) = (y.1, X₂ y.2) ↔ (X x, x.1) = (X y, y.1) := by
    obtain ⟨a, b⟩ := x
    obtain ⟨a', b'⟩ := y
    by_cases h : a = a' <;> simp [h, same]
  have eq := (M.info_coneAdd_info (Z := X) isUniform_fst h₁.comp_fst ((isUniform_id.prodMap h₂).congr both)
    (fun _ _ => le _ _) (fun _ _ h => congrArg X₁ h)
    fun x y h => let ⟨b, hb⟩ := commute x y.1 h; ⟨(y.1, b), hb, rfl⟩).1
  have := M.le_pair_coneAdd v δ (M.height_info X) (M.height_info Prod.fst) (M.sum y₁ y₂)
  rw [eq, ← M.info_congr both, M.info_prodMap isUniform_id h₂, M.info_comp_fst X₁, M.sum_coneAdd_sum,
    M.info_fst, M.info_id, coneAdd_comm (M.whole A)] at this
  simp at this
  linarith

def graph (f : B → Ω) : P.Point (Ω × B) := P.noise fun x => x.1 - f x.2

omit [Finite B] [Nonempty B] [Finite Ω] in
theorem isFrame_graph (f : B → Ω) : IsFrame (fun x : Ω × B => x.1 - f x.2) Prod.snd :=
  isFrame_of_equiv (shearBy f).symm

theorem norm_graph (f : B → Ω) : ‖graph P f‖ = √(log (Nat.card B)) := by
  rw [← sqrt_sq (EuclideanCone.norm_nonneg (graph P f)), graph, P.norm_noise_sq (isFrame_graph f).left,
    ← (isFrame_graph f).logRange_add, logRange_of_surjective Prod.snd_surjective, add_sub_cancel_left]

theorem height_graph (f : B → Ω) : M.HeightLE (graph M.toPoints f) 0 := M.noise_heightLE_infoSubWhole _

theorem inner_graph_comm (H : P.Point Ω) (H' : P.Point Ω') (y : P.Point B) (f : B → Ω) (f' : B → Ω') :
    ⟪P.sum (P.sum H H') y, graph P fun e => (f e, f' e)⟫ =
      ⟪P.sum (P.sum H' H) y, graph P fun e => (f' e, f e)⟫ := by
  rw [← P.inner_relabel ((Equiv.prodComm _ _).prodCongr (.refl B)), P.relabel_prodCongr, P.relabel_prodComm,
    P.relabel_refl]
  congr 1
  exact P.noise_relabel_infoSubWhole_eq _ fun x y => by simp [Prod.ext_iff, and_comm]

theorem inner_graph_prod (H : P.Point Ω) (H' : P.Point Ω') (y : P.Point B) (f : B → Ω) (f' : B → Ω') :
    ⟪P.sum (P.sum H H') y, graph P fun e => (f e, f' e)⟫ =
      ⟪P.sum (P.sum H y) H', P.noise fun x : (Ω × B) × Ω' => (x.1.1 - f x.1.2, x.2 - f' x.1.2)⟫ := by
  rw [← P.inner_relabel (Boxes.rightComm _ _ _), Boxes.relabel_rightComm, graph, P.noise_relabel_infoSubWhole]
  rfl

theorem inner_graph_zero (H : P.Point Ω) (H' : P.Point Ω') (y : P.Point B) (f : B → Ω) :
    ⟪P.sum (P.sum H H') y, graph P fun e => (f e, 0)⟫ = ⟪P.sum H y, graph P f⟫ := by
  simp only [inner_graph_prod, sub_zero]
  rw [P.noise_infoSubWhole_prodMap (isFrame_graph f).left isUniform_id, P.noise_infoSubWhole_of_injective (Z := fun x : Ω' => x) injective_id]
  simp [graph]

theorem inner_graph_le (H : M.Point Ω) (H' : M.Point Ω') (y : M.Point B) (f : B → Ω) (f' : B → Ω') :
    ⟪M.sum (M.sum H H') y, graph M.toPoints fun e => (f e, f' e)⟫ ≤ ⟪M.sum H y, graph M.toPoints f⟫ := by
  have := pair_info_le M (Classical.arbitrary (M.Place 0)) 0
    (X := fun x : (Ω × B) × Ω' => (x.1.1 - f x.1.2, x.2 - f' x.1.2)) (isFrame_graph f).left isUniform_id
    (by simp) (fun _ _ h => congrArg Prod.fst h) (fun x a h => ⟨x.2 - f' x.1.2 + f' a.2, by simp [h]⟩)
    (M.sum H y) H'
  rw [M.atDepth_of_not _ (by simp)] at this
  rw [inner_graph_prod, graph, M.noise_inner_infoSubWhole_right, M.noise_inner_infoSubWhole_right]
  simp at this ⊢
  linarith

theorem inner_zero_graph_le {T m : ℕ} [NeZero T] [NeZero m] (le : T ≤ m) (y : P.Point (ZMod T)) :
    ⟪P.sum 0 y, graph P fun e : ZMod T => (e.val : ZMod m)⟫ ≤ 2 * ‖y‖ := by
  rw [← inner_graph_zero P 0 (0 : P.Point (ZMod T)), P.sum_zero]
  set f : ZMod T → ZMod m × ZMod T := fun e => (e.val, 0)
  let Z (x : ZMod m × ZMod T) : ZMod T := x.2 + x.1.val
  have hZ : IsUniform Z :=
    isUniform_fst.comp_equiv ((Equiv.prodComm _ _).trans (shearBy fun z : ZMod m => (z.val : ZMod T)))
  have frame : IsFrame (fun x : _ × ZMod T => x.2 + Z (x.1 - f x.2)) fun x => x.1 - f x.2 :=
    isFrame_of_equiv (((shearBy f).symm.trans (.prodComm _ _)).trans (shearBy Z))
  have near := dist_info_le P hZ.comp_fst frame.left (k := 1) (fun x => Z x.1 - (x.2 + Z (x.1 - f x.2)))
    ((sqrt_logRange_le (K := {0, -(m : ZMod T)}) fun ⟨⟨z, z'⟩, e⟩ => by
      obtain ⟨u, rfl⟩ : ∃ u, z = u + (e.val : ZMod m) := ⟨_, (sub_add_cancel ..).symm⟩
      have he : (e.val : ZMod m).val = e.val := ZMod.val_cast_of_lt (e.val_lt.trans_le le)
      simp only [Z, f, Prod.mk_sub_mk, add_sub_cancel_right, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine (lt_or_ge (u.val + (e.val : ZMod m).val) m).imp (fun h => ?_) fun h => ?_
      · rw [ZMod.val_add_of_lt h, he, Nat.cast_add, ZMod.natCast_zmod_val]; ring
      · rw [ZMod.val_add_of_le h, Nat.cast_sub h, he, Nat.cast_add, ZMod.natCast_zmod_val]; ring).trans
      (sqrt_le_one.2 <| (log_le_sub_one_of_pos (mod_cast (Set.ncard_pos).2 (by simp))).trans <| by
        have : (({0, -(m : ZMod T)} : Set (ZMod T)).ncard : ℝ) ≤ 2 :=
          mod_cast (Set.ncard_insert_le ..).trans (by simp)
        linarith))
    fun _ _ => Points.eq_iff_eq_of_sub_eq
  have opposite := (P.isOpposite_info_infoSubWhole_for_noise frame).inner_add_inner_nonpos (P.sum 0 y)
  have := (Boxes.pair_sub_right P.innerPairing (P.sum 0 y) _ _).trans
    (mul_le_mul_of_nonneg_left near (EuclideanCone.norm_nonneg _))
  rw [P.info_comp_fst Z] at this
  simp at this
  rw [graph]
  linarith

theorem move_comp_fst (f : B → Ω) (x : P.Point Ω) (y : P.Point B) (w : P.Point B') :
    P.move (shearBy fun b : B × B' => f b.1) (P.sum x (P.sum y w)) = P.move (shearBy f) (P.sum x y) := by
  rw [← P.relabel_prodAssoc, Boxes.move_relabel (e := (shearBy f).prodCongr (.refl _)) _ (by intro; rfl),
    Boxes.move_sum_left]

theorem move_prodMap (f : B → Ω) (g : B' → Ω') (x : P.Point Ω) (y : P.Point B) :
    P.move (shearBy (Prod.map f g)) (P.sum (P.sum x 0) (P.sum y 0)) = P.move (shearBy f) (P.sum x y) := by
  rw [← P.relabel_prodProdProdComm, Boxes.move_relabel (e := (shearBy f).prodCongr (shearBy g)) _ (by intro; rfl)]
  simp [Points.move, P.relabel_prodCongr]

theorem move_relabel_symm (F : Equiv.Perm Ω) (x y : P.Point Ω) :
    P.move (shearBy F) (P.sum x (P.relabel F.symm y)) = P.move (shear id) (P.sum x y) := by
  rw [← Boxes.move_relabel (e := shear id) (e' := shearBy F) ((Equiv.refl _).prodCongr F.symm) fun _ => by simp,
    P.relabel_prodCongr, P.relabel_refl]

end FontaineMazurTheory.DeRham.Integral
