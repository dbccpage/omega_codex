import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Main

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Equiv Set Filter Topology Twigs
open GaussianFoundations.Nullstellensatz (FlatExt)
open GaussianFoundations.Laurent (Op)

variable {K F N : Lin} [Tensor K] [Tensor F] [Tensor N] {J J' α : Type} [Preorder J] [Fintype J] [DecidableEq J] [Fintype J'] {L : Layout K J} {Z V : Set Site}
  {e : SitedFieldEmbedding K F} {j : SitedFieldEmbedding K N}

theorem Rep.lim_liesOn {W : ℕ → Rep F J} {U} (h : ∀ n, (W n).LiesOn U) : (Rep.lim W).LiesOn U := fun _ _ => on_limOp (.of_forall fun n => h n ..)

@[local simp] theorem op_map_zero {K N : Lin} (φ : Hom K N) : (0 : Op K).map φ = 0 := (Op.mapHom φ).map_zero

@[local simp] theorem op_map_one {K N : Lin} (φ : Hom K N) : (1 : Op K).map φ = 1 := (Op.mapHom φ).map_one

theorem map_mem_adm (j : SitedFieldEmbedding K N) {U : J →o Set Site} {C : Matrix J J (Op K)} (h : C ∈ adm U) : C.map (·.map j.toHom) ∈ adm U := fun w' w =>
  ⟨fun n => (congrArg _ ((h w' w).1 n)).trans (Op.mapHom j.toHom).map_zero, by simpa using (h w' w).2⟩

theorem Layout.disjoint_U (v) : Disjoint (L.U v) (L.spare ∪ ⋃ k ∉ L.used v, L.sites k) :=
  (L.disjoint.union_right (disjoint_iUnion₂_right.2 fun k _ => (L.fresh k).mono_left subset_union_left)).union_left (disjoint_iUnion₂_left.2 fun k m =>
    ((L.fresh k).mono_left subset_union_right).symm.union_right (disjoint_iUnion₂_right.2 fun _ n => L.pairwise (ne_of_mem_of_not_mem m n)))

theorem exists_pair (z : Z.Countable) (l : ∀ v, Z ∪ L.U v ⊆ V) (c : V.Countable) {g : Perm Site} (d : Disjoint V (g '' V)) (i : J' → J × J) {C : Matrix J' J' (Op K)}
    (o : ∀ w' w, On (Z ∪ L.U (i w).1 ∪ g '' (Z ∪ L.U (i w).2))ᶜ (C w' w).graph) : ∃ φ : Pair L Z, ∀ {N : Lin} [Tensor N] (j : SitedFieldEmbedding K N) {f f' : Rep N J},
      f.LiesOn (Z ∪ L.U ·) → f'.LiesOn (Z ∪ L.U ·) → φ.eval j f.f f'.f = value (fun w' w => both f.f (g • f'.f · ·) (i w') (i w)) (C.map (·.map j.toHom)) := by
  have t := z.union L.countable_all
  obtain ⟨a, b, fa, fb, ap⟩ := Site.exists_move_apart c (c.image g) t (t.image g) d
  rw [← image_comp] at ap
  replace fb x (m : x ∈ V) : (b * g) x = g x := fb _ ⟨x, m, rfl⟩
  obtain ⟨S, s, on⟩ := Site.exists_large (eventually_all.2 fun p : J' × J' => eventually_on (C p.1 p.2).graph)
  have u := s.union (countable_iUnion fun o => t.image ⇑(bif o then b * g else a))
  obtain ⟨G, far⟩ := exists_disjoint_copies ℕ u
  refine ⟨⟨(bif · then b * g else a), ∑ w', ∑ w, .single (i w') (i w) (C w' w), _, G, u, fun o _ m => .inr (mem_iUnion_of_mem o m),
    by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, ap, ap.symm, (n rfl).elim], far, fun v' v => ?_⟩, fun {N} _ j f f' p q => ?_⟩
  · simp only [Matrix.sum_apply, Matrix.single_apply]; refine op_sum fun w' => op_sum fun w => ?_
    split; swap; exact op_zero
    obtain ⟨-, rfl⟩ := ‹_ ∧ _›
    rw [Bool.cond_false, Bool.cond_true, image_congr fun x m => fa x (l _ m), image_congr fun x m => fb x (l _ m), image_id']
    exact On.inter (On.inl (on (w', w))) (o w' w)
  have sum (f : J × J → J × J → Op N) (C : J' → Matrix _ _ (Op K)) : value f ((∑ w, C w).map (Op.mapHom j.toHom)) = ∑ w, value f ((C w).map (Op.mapHom j.toHom)) := by
    simp only [value, Matrix.map_apply, Matrix.sum_apply, map_sum, Finset.mul_sum]; exact Finset.sum_comm_cycle
  change value _ (Matrix.map _ (Op.mapHom j.toHom)) = _
  simp only [sum, Matrix.map_single, value_single, Bool.cond_false, Bool.cond_true, smul_fixed (p _ _) fun x m => fa x (l _ m), smul_congr (q _ _) fun x m => fb x (l _ m)]; rfl

variable [Complete K] [IsRich K]

theorem Layout.Narrow.exists_special [Fintype α] {𝒢} (h : L.Narrow e 𝒢) {W : α → ℕ → Rep F J} (s : ∀ a, L.Slices (W a) 𝒢) (z : Z.Countable)
    (inf : Z.Infinite) (d : Disjoint L.shared Z) : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (j : SitedFieldEmbedding K N) (f : α → Rep N J), FlatExt j ∧
      (∀ a, (f a).LiesOn (Z ∪ L.U ·)) ∧ (∀ a, ∑ t, L.c t * ‖value (f a).f ((L.C t).map (·.map j.toHom))‖ ≤ 0) ∧ (∀ a v, ‖(f a).f v v‖ = ‖(Rep.lim (W a)).f v v‖ / 2) ∧
      (∀ (a) {J' : Type} [Fintype J'] (i : J' → J) (C : Matrix J' J' (Op K)), (∀ w' w, On (Z ∪ L.U (i w))ᶜ (C w' w).graph) →
        ‖value (fun w' w => (f a).f (i w') (i w)) (C.map (·.map j.toHom))‖ ≤
          ‖value (fun w' w => (Rep.lim (W a)).f (i w') (i w)) (C.map (·.map ((udiag _ F).comp e).toHom))‖ / 2) ∧
      ∀ {a b V} {g : Perm Site} {J' : Type} [Fintype J'] (i : J' → J × J) (C : Matrix J' J' (Op K)), a ≠ b → (∀ v, Z ∪ L.U v ⊆ V) → V.Countable → Disjoint V (g '' V) →
        (∀ w' w, On (Z ∪ L.U (i w).1 ∪ g '' (Z ∪ L.U (i w).2))ᶜ (C w' w).graph) →
          ‖value (fun w' w => both (f a).f (g • (f b).f · ·) (i w') (i w)) (C.map (·.map j.toHom))‖ ≤
            ‖value (fun w' w => both (Rep.lim (W a)).f (g • (Rep.lim (W b)).f · ·) (i w') (i w)) (C.map (·.map ((udiag _ F).comp e).toHom))‖ / 4 := by
  obtain ⟨N, _, _, _, j, f, flat, p, le⟩ := h.exists_flat (α := α × Bool) (fun a => s a.1) z inf d
  choose lies tot good using p
  have on a : (Rep.lim (W a)).LiesOn (Z ∪ L.U ·) := Rep.lim_liesOn fun n _ _ => On.inr ((s a).liesOn n _ _)
  choose o min using fun a => Finite.exists_min fun o => (f (a, o)).total
  have one (a) {J' : Type} [Fintype J'] (i : J' → J) (C : Matrix J' J' (Op K)) (off : ∀ w' w, On (Z ∪ L.U (i w))ᶜ (C w' w).graph) :
      ‖value (fun w' w => (f (a, o a)).f (i w') (i w)) (C.map (·.map j.toHom))‖ ≤
        ‖value (fun w' w => (Rep.lim (W a)).f (i w') (i w)) (C.map (·.map ((udiag _ F).comp e).toHom))‖ / 2 := by
    obtain ⟨S, c, k⟩ := Site.exists_large (eventually_all.2 fun p : J' × J' => eventually_on (C p.1 p.2).graph)
    replace c := c.union (z.union L.countable_all)
    have l v : Z ∪ L.U v ⊆ S ∪ (Z ∪ (L.rest ∪ L.shared)) := subset_union_of_subset_right (union_subset_union_right _ (L.U_subset v)) _
    obtain ⟨g, d⟩ := Site.exists_disjoint c c
    obtain ⟨φ, eq⟩ := exists_pair z l c d (Prod.map i id) (C := .of fun w' w => if w'.2 = w.2 then C w'.1 w.1 else 0) fun w' w => by
      rw [Matrix.of_apply, compl_union]; split; exacts [On.inter (off ..) (On.compl (On.inl (k (_, _))) (d.symm.mono_left (image_mono (l _)))), op_zero]
    have val {N : Lin} [Tensor N] (j : SitedFieldEmbedding K N) {f f' : Rep N J} (p : f.LiesOn (Z ∪ L.U ·)) (q : f'.LiesOn (Z ∪ L.U ·)) :
        ‖φ.eval j f.f f'.f‖ = ‖value (fun w' w => f.f (i w') (i w)) (C.map (·.map j.toHom))‖ * f'.total := by
      have x w' w : On (S ∪ (Z ∪ (L.rest ∪ L.shared))) ((C w' w).map j.toHom).graph := On.inl (by simpa using k (w', w))
      have y v := On.compl (on_smul (On.mono (q v v) (l v)) g) d
      rw [eq j p q, Rep.total, ← norm_sum_idem f'.idempotents, ← op_norm_smul g (∑ _, _), Finset.smul_sum,
        ← (Op.tensor (Op.apart_iff.2 ⟨_, value_mem (C := C.map (·.map j.toHom)) (fun w' w => On.mono (p (i w') (i w)) (l _)) x, op_sum y⟩)).2]
      simp [value, both, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, apply_ite (Op.map j.toHom)]
      rw [Finset.sum_comm]; congr! 4; exact (commute (x ..) (y _)).symm.right_comm _
    have := le φ (a, o a) (a, !o a) (by simp)
    rw [val _ (lies _) (lies _), val _ (on a) (on a)] at this
    have t := tot (a, !o a)
    have p := op_nonneg (value (fun w' w => (Rep.lim (W a)).f (i w') (i w)) (C.map (·.map ((udiag _ F).comp e).toHom)))
    obtain pos | zero := lt_or_ge 0 (f (a, !o a)).total; exact le_of_mul_le_mul_right (by nlinarith) pos
    refine le_trans ?_ (((min a _).trans zero).trans (by positivity))
    rw [Rep.total, ← norm_sum_idem (Rep.idempotents _)]
    refine le_trans (le_of_eq (congrArg _ ?_)) (Op.rank_le_left _ (value (fun w' w => (f (a, o a)).f (i w') (i w)) (C.map (·.map j.toHom))))
    simp only [value, Finset.mul_sum, ← mul_assoc]; congr! 3
    rw [Finset.sum_mul, Fintype.sum_eq_single _ fun _ => Rep.orth _ _ _, Rep.id_mul]
  refine ⟨N, _, ‹_›, ‹_›, j, fun a => f (a, o a), flat, fun _ => lies _, fun _ => good _, fun a v => ?_, one, fun {a b V g J'} _ i C n l c d off => ?_⟩
  · have l v (_ : v ∈ Finset.univ) : ‖(f (a, o a)).f v v‖ ≤ ‖(Rep.lim (W a)).f v v‖ / 2 := by
      simpa [value] using one a (fun _ : Unit => v) 1 (by simp)
    exact (Finset.sum_eq_sum_iff_of_le l).1 ((Finset.sum_le_sum l).antisymm ((Finset.sum_div ..).ge.trans (tot (a, o a)))) v (by simp)
  obtain ⟨φ, eq⟩ := exists_pair z l c d i off
  rw [← eq _ (lies _) (lies _), ← eq _ (on a) (on b)]; exact le φ (a, _) (b, _) (by simp [n])

omit [Complete K] [IsRich K] in
theorem Diagram.tendsto_rank (D : Diagram F J) (C : ℕ → Matrix J J (Op F)) :
    Tendsto (fun n => D.dg.rank (C n)) (hyperfilter ℕ) (𝓝 ((D.map (udiag (hyperfilter ℕ) F).toHom).dg.rank (limMat _ C))) := by
  have e {F : Lin} (D : Diagram F J) (C) : D.dg.hom C = mat (C.submatrix Prod.fst Prod.fst) := by ext; rw [Dg.hom_apply]; simp [Fintype.sum_prod_type]
  simp only [Dg.rank, e]; convert tendsto_exc_ultralimit (hyperfilter ℕ) _ _ using 3 <;> try infer_instance
  · rw [ultralimit_image, ← mat_limMat, ulim_const_eq_ultrapowerDiagonal, Lax.map_pi]; rfl
  · rw [ulim_const_eq_ultrapowerDiagonal, Lax.map_pi]; rfl

end SteinbergForms.Descent
