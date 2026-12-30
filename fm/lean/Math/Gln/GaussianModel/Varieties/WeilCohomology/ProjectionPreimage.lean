import Gln.GaussianModel.Varieties.WeilCohomology.SegreCycles
import Gln.GaussianModel.Varieties.WeilCohomology.FibreIdealPowers
import Gln.GaussianModel.Varieties.WeilCohomology.GraphScaling

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound MvPolynomial CategoryTheory MonoidalCategory CartesianMonoidalCategory Function Super GaussianVarieties.Statement

variable {F R α β : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Fintype α] [Fintype β] {X Y T T' : Factor}

variable (X Y) in
theorem isPair : IsPair (snd (obj X) (obj Y)) (fst ..) :=
  ⟨⟨.refl, fun _ _ => (fst_mul_snd ..).symm⟩, fun a b => Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ b) (Ideal.mem_map_of_mem _ a),
    fun g h => Submodule.map₂_le.2 fun a p b q => Set.mem_of_eq_of_mem (fst_mul_snd a b).symm <|
      Submodule.mul_mem_mul ⟨a, add_zero h ▸ show a ∈ (obj X).var.deg (h + 0) from p, rfl⟩ ⟨b, zero_add g ▸ show b ∈ (obj Y).var.deg (0 + g) from q, rfl⟩,
    fun v w => (exists_pair_pt w v).imp fun _ => And.symm⟩

theorem map_mark {S T : Blocks} {U V : RamanujanBound.Variety Qbar} (e : Embedded U S) (e' : Embedded V T) (m : (S.prod T).Mark) (u) :
    (m.ideal u).map (Embedded.reduce (X := U.prod V)) = ((Blocks.Mark.ideal (S := S) (m <| .inl ·) (u ∘ .inl)).map e.reduce).map (U.fst V).alg ⊔
      ((Blocks.Mark.ideal (S := T) (m <| .inr ·) (u ∘ .inr)).map e'.reduce).map (U.snd V).alg := by
  simp only [Blocks.Mark.ideal, Ideal.map_iSup, Ideal.map_mapₐ]
  have l (i : S.ι) : (e.prodReduce e').comp (rename fun j : (S.factor i).Var => ⟨.inl i, j⟩) = (U.fst V).alg.comp (e.reduce.comp (rename (⟨i, ·⟩))) :=
    algHom_ext (by simp [Embedded.prodReduce]; intro; rfl)
  have r (i : T.ι) : (e.prodReduce e').comp (rename fun j : (T.factor i).Var => ⟨.inr i, j⟩) = (U.snd V).alg.comp (e'.reduce.comp (rename (⟨i, ·⟩))) :=
    algHom_ext (by simp [Embedded.prodReduce])
  exact iSup_sum.trans (congrArg₂ _ (iSup_congr fun i => congrArg (Ideal.map · _) (l i)) (iSup_congr fun i => congrArg (Ideal.map · _) (r i)))

def atPoint (m : Option (T.points Qbar × ℝ)) : T.blocks.Mark := m.elim .zero fun p => vanishing {p.1} p.2

theorem injective_atPoint : Injective (atPoint (T := T)) := by
  refine Option.injective_iff.2 ⟨fun (x, c) (y, d) h => ?_, fun ⟨_, h⟩ => ?_⟩ <;> obtain ⟨h, k⟩ := Prod.ext_iff.1 (List.head_eq_of_cons_eq (congrFun h ()))
  swap; · exact (Set.ext_iff.1 h 0).1 ⟨⟨0, isHomogeneous_zero ..⟩, by simp⟩
  obtain ⟨i, n⟩ := exists_rep x
  refine Prod.ext (LiesOnLine₂.unique ⟨y.1.rep i / x.1.rep i, fun j => ?_⟩ (on_rep y) (exists_rep y)) k
  have := ((Set.ext_iff.1 h (C (x.1.rep i) * .X j - C (x.1.rep j) * .X i)).1 ⟨⟨1, (isHomogeneous_C_mul_X ..).sub (isHomogeneous_C_mul_X ..)⟩, by simp [mul_comm]⟩).2 y rfl
  simp at this; field_simp; linear_combination this

variable (γ) in
def Pulls {P} (f : Morphism P T) (W : Problem T.blocks F α) : Prop :=
  γ.IsCycle (preimage f W) ∧ toH γ (γ.cl (obj P).var (preimage f W)) = pull γ f (toH γ (γ.cl (obj T).var W))

set_option backward.isDefEq.respectTransparency false in
variable (X Y) in
theorem exists_axis (n : ℕ) (j) : ∃ k, (seg X Y).map.ring (((obj (segre X Y)).e.axes ((obj (segre X Y)).S.units n)).val k) =
    ((obj X ⊗ obj Y).e.axes ((obj X ⊗ obj Y).S.units n)).val j := by
  have d := degree_seg X Y (𝟙 _); have e := value_seg X Y (𝟙 _)
  simp only [Category.id_comp] at d e
  have f (i j) : form (seg X Y) (cell (i, j)) = form (fst ..) i * form (snd ..) j :=
    eq_of_coords (form_mem ..) (d ▸ SetLike.mul_mem_graded (form_mem _ i) (form_mem _ j)) (by simp [e])
  have val (W : Obj) [W.Moving] (j) : (W.e.axes (W.S.units n)).val j = (∏ i, (W.e.system i).val (W.S.axis j i)) ^ n := by
    simp [Embedded.axes, Blocks.axes, Embedded.system, Finset.prod_pow]
  have two (x : ∀ i, ((X.blocks.prod Y.blocks).factor i).Var) : ∏ i, ((obj X ⊗ obj Y).e.system i).val (x i) =
      form (fst (obj X) (obj Y)) (x (.inl ())) * form (snd (obj X) (obj Y)) (x (.inr ())) := by
    have {M : Type} [CommMonoid M] (f : Unit ⊕ Unit → M) : ∏ i, f i = f (.inl ()) * f (.inr ()) := by simp
    rw [form, form, (isBlock_fst (obj X) (obj Y)).val () (x (.inl ())) (x (.inl ())) rfl, (isBlock_snd (obj X) (obj Y)).val () (x (.inr ())) (x (.inr ())) rfl]
    exact this fun i => ((obj X ⊗ obj Y).e.system i).val (x i)
  have one (P : Factor) {W} (g : W ⟶ obj P) (i) : ∃ k, g.map.ring (((obj P).e.axes ((obj P).S.units n)).val k) = form g i ^ n :=
    ((obj P).S.axis_surjective fun _ => i).imp fun k h => by rw [val, map_pow, h, Fintype.prod_unique]; rfl
  rw [val (obj X ⊗ obj Y), two ((obj X ⊗ obj Y).S.axis j), ← f]; exact one ..

theorem IsPair.pulls {p : obj X ⊗ obj Y ⟶ obj T} {q : _ ⟶ obj T'} (h : IsPair p q) (deg : degree (seg X Y) = degree q + degree p) {π : Morphism _ T}
    (im : ∀ u, π (image (seg X Y) u) = image p u) {lift : T.blocks.Mark → (obj X ⊗ obj Y).S.Mark} (inj : Injective lift)
    (mark : ∀ m, ∀ n > 0, ((lift m).ideal fun _ => n).map (obj X ⊗ obj Y).e.reduce = ((m.ideal fun _ => n).map (obj T).e.reduce).map p.map.ring) (θ : β ≃ α)
    {W : Problem T.blocks F α} (pts : AtPoints W) {U} (eq : Prod.map lift (· ∘ θ) '' W = U) (cyc : γ.IsCycle U) (cl : γ.cl _ U = Λ.pull p.map (γ.cl _ W)) : Pulls γ π W := by
  have d (g) : (seg X Y).map.deg ((obj (segre X Y)).e.degree g) = (obj X ⊗ obj Y).e.degree (g ∘ fun _ => ()) := by
    rw [show (obj (segre X Y)).e.degree g = g () • degree (𝟙 _) from funext fun _ => (mul_one (g ())).symm, map_zsmul, map_degree, Category.comp_id,
      ← Category.id_comp (seg X Y), degree_seg]
    exact Prod.ext (funext fun _ => mul_one (g ())) (funext fun _ => mul_one (g ()))
  have ring := (same_seg X Y).injective <| (obj (segre X Y)).e.degree.surjective.forall₂.2 fun a b k =>
    congrArg _ (funext fun _ => congrFun ((obj X ⊗ obj Y).e.degree.injective ((d a).symm.trans (k.trans (d b)))) (.inl ()))
  have dim : (obj X ⊗ obj Y).dim = (obj (segre X Y)).dim := by simp [Obj.dim_tensor]
  let m : Fold α β _ (seg X Y).map := ⟨fun _ => (), θ, lift ∘ atPoint, fun m => m.elim .zero fun p => vanishing (π ⁻¹' {p.1}) p.2, fun _ => ⟨.inl (), rfl⟩,
    inj.comp injective_atPoint, d, units_moving, fun n => ((obj (segre X Y)).vol n).trans (dim ▸ (obj X ⊗ obj Y).vol n).symm, ring, (same_seg X Y).forms, exists_axis X Y, fun m n g a pos o => by
      rw [units_moving, show (segre X Y).blocks.units n = fun _ => n from rfl, Function.comp_apply, mark _ n pos]
      obtain _ | m := m
      swap; · exact h.mem_vanishing (same_seg X Y) ring deg im _ _ n o
      have z (T : Factor) : (Blocks.Mark.zero.ideal fun _ => n).map (obj T).e.reduce = ⊥ := Blocks.Mark.map_zero fun _ => pos
      rw [atPoint, Option.elim_none, Option.elim_none, z, z, Ideal.map_bot]; exact map_eq_zero_iff _ ring⟩
  let K := Prod.map atPoint id ⁻¹' W
  obtain rfl : m.up K = U := by
    rw [← eq, ← Set.image_preimage_eq_of_subset (f := Prod.map atPoint id) (s := W) fun w k =>
      (pts w k).elim (fun e => ⟨(none, w.2), Prod.ext e.symm rfl⟩) fun ⟨x, c, e⟩ => ⟨(some (x, c), w.2), Prod.ext e.symm rfl⟩, Set.image_image]; rfl
  have : preimage π W = m.down K := by
    refine subset_antisymm ?_ ?_
    · rintro _ (⟨v, k, rfl⟩ | ⟨x, c, v, k, rfl⟩); exacts [⟨(none, v), k, rfl⟩, ⟨(some (x, c), v), k, rfl⟩]
    · rintro _ ⟨⟨_ | ⟨x, c⟩, v⟩, k, rfl⟩; exacts [.inl ⟨v, k, rfl⟩, .inr ⟨x, c, v, k, rfl⟩]
  rw [Pulls, this]
  exact ⟨m.isCycle cyc, seg_injective γ (by rw [pull_pull γ π _ p im, pull_toH, pull_toH, m.cl_eq cyc, ((same_seg X Y).leftInverse γ dim).2, cl])⟩

theorem pulls_left {W : Problem X.blocks F α} (c : γ.IsCycle W) (h : AtPoints W) : Pulls γ (left X Y) W := by
  have a : W.LiesOn .univ := fun _ _ _ => (exists_lies _).choose_spec.2.mono (Set.subset_univ _); have b : Problem.LiesOn (∅ : Problem Y.blocks F Unit) ∅ := nofun
  refine (isPair X Y).symm.pulls (by simpa [add_comm] using degree_seg X Y (𝟙 _)) (by simp [image_seg]) (lift := Blocks.Mark.inl Y.blocks) (fun _ _ h => funext (congrFun h <| .inl ·))
    (fun m n p => (map_mark (obj X).e (obj Y).e _ _).trans (sup_eq_left.2 (Ideal.map_le_iff_le_comap.2 ((Blocks.Mark.map_zero (S := Y.blocks) fun _ => p).trans_le bot_le))))
    (.prodPUnit α) h (by ext; simp [Problem.outer, comp_def]) (c.outer (cl_empty γ (obj Y)).1 (Set.disjoint_empty _) a b) ?_
  exact (c.cl_outer (obj X).var (obj Y).var (cl_empty γ (obj Y)).1 (Set.disjoint_empty _) a b).trans (by rw [(cl_empty γ (obj Y)).2, Λ.box_def, map_one, mul_one]; rfl)

theorem pulls_right {W : Problem Y.blocks F α} (c : γ.IsCycle W) (h : AtPoints W) : Pulls γ (right X Y) W := by
  have a : W.LiesOn .univ := fun _ _ _ => (exists_lies _).choose_spec.2.mono (Set.subset_univ _); have b : Problem.LiesOn (∅ : Problem X.blocks F Unit) ∅ := nofun
  refine (isPair X Y).pulls (by simpa using degree_seg X Y (𝟙 _)) (by simp [image_seg]) (lift := Blocks.Mark.inr X.blocks) (fun _ _ h => funext (congrFun h <| .inr ·))
    (fun m n p => (map_mark (obj X).e (obj Y).e _ _).trans (sup_eq_right.2 (Ideal.map_le_iff_le_comap.2 ((Blocks.Mark.map_zero (S := X.blocks) fun _ => p).trans_le bot_le))))
    (.punitProd α) h (by ext; simp [Problem.outer, comp_def]) ((cl_empty γ (obj X)).1.outer c (Set.empty_disjoint _) b a) ?_
  exact ((cl_empty γ (obj X)).1.cl_outer (obj X).var (obj Y).var c (Set.empty_disjoint _) b a).trans (by rw [(cl_empty γ (obj X)).2, Λ.box_def, map_one, one_mul]; rfl)

theorem conj_pull (f : Morphism X Y) (y) : (pull γ f y).par.conj = pull γ f y.par.conj := by
  have k {V W : Obj} (f : V ⟶ W) (y : (super γ).H W) : (H.pull f y).par.conj = H.pull f y.par.conj := by ext <;> simp
  rw [pull_apply, pull_apply, k]
  exact congrArg _ (seg_injective γ (by rw [← k, seg_pullRight, seg_pullRight, k]))

end GaussianVarieties.Weil
