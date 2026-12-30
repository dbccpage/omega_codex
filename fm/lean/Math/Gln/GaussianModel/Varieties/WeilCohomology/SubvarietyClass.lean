import Gln.GaussianModel.Varieties.WeilCohomology.IdealPowerCycles
import Gln.GaussianModel.Varieties.WeilCohomology.IsomorphismInvariance
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.ClosedImmersion

noncomputable section
namespace GaussianVarieties.Weil
open GaussianCohomology Filter Topology GaussianFoundations.Laurent RamanujanBound MvPolynomial CategoryTheory GaussianVarieties.Statement

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) {X Y : Factor} {W : Obj}

theorem cl_vanishing (g : W ⟶ obj X) (c : ℝ) : letI I : Problem X.blocks F Unit := {(vanishing (.range (image g)) c, 1)}
    γ.IsCycle I ∧ γ.cl (obj X).var I = power g.map.imageIdeal γ c := by
  let r := aeval (R := Qbar) (form (𝟙 (obj X)))
  have key {f n} (h : IsHomogeneous f n) : r f ∈ g.map.imageIdeal ↔ ∀ v, eval (image g v).1.rep f = 0 := by
    have m := aeval_mem (form_mem (𝟙 (obj X))) h
    have e (v : W.Pt) : v.eval (g.map.ring (r f)) = 0 ↔ eval (image g v).1.rep f = 0 := by
      obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (on_image g v) ((on_image g v).rep (exists_value g v))
      rw [show v.eval (g.map.ring (r f)) = aeval (value g v) f from comp_aeval_apply _ (v.map g.map).eval f, ← aeval_eq_eval]
      exact ⟨fun z => by rw [funext q, aeval_smul h, z, mul_zero], fun z => by rw [funext p, aeval_smul h, z, mul_zero]⟩
    simp only [← e, g.map.mem_imageIdeal (a := r f) m]
    exact ⟨by simp +contextual, fun z => eq_of_coords (g.map.map_mem m) (zero_mem _) (by simpa only [map_zero])⟩
  have I : (Ideal.span {f ∈ {f | (∃ n, IsHomogeneous f n) ∧ ∀ x ∈ Set.range (image g), eval x.1.rep f = 0} | ∃ n, IsHomogeneous f n}).map r = g.map.imageIdeal := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 fun f ⟨z, _, h⟩ => (key h).2 fun v => z.2 _ ⟨v, rfl⟩)) (Variety.le_of_forms fun s m => ?_)
    obtain ⟨f, h, -, e⟩ := exists_poly (n := s.deg ()) (c := s.val) (by convert s.mem using 2; exact funext fun _ => mul_one (s.deg ()))
    exact e ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨⟨_, h⟩, Set.forall_mem_range.2 ((key h).1 (e.symm ▸ m))⟩, _, h⟩)
  have J (n : ℕ) : ((vanishing (.range (image g)) c ()).product n ⊔ .span (map (Int.castRingHom Qbar) '' X.eqs)).map r = g.map.imageIdeal ^ ⌈c * n⌉₊ := by
    rw [Ideal.map_sup, ← I, ← Ideal.map_pow, (Ideal.map_eq_bot_iff_le_ker (I := .span (MvPolynomial.map (Int.castRingHom Qbar) '' X.eqs)) r).2
      (Ideal.span_le.2 (Set.image_subset_iff.2 fun f m => (aeval_map_algebraMap ..).trans ((obj X).e.aeval_system () f m))), sup_bot_eq]
    exact congrArg _ (mul_one _)
  have K (m : X.blocks.Mark) (n : ℕ) : (m.ideal fun _ => n).map (obj X).e.reduce = ((m ()).ideal n).map r := by
    rw [Blocks.Mark.ideal, iSup_unique, Ideal.map_mapₐ]; congr 1; ext; simp [r]; rfl
  have := isCycle_power g.map.imageIdeal (c := c) γ {vanishing (.range (image g)) c} ?_
    (.of_forall fun a U m => ⟨c, le_rfl, mem_of_mem_nhds m, _, subset_rfl, Set.finite_singleton _, .of_forall fun n f _ m x i => ?_⟩)
  · rwa [Set.image_singleton] at this
  · rintro _ rfl
    exact .of_forall fun n => by rw [← J, K]; exact Ideal.map_mono fun f m _ => ⟨0, by simpa using m⟩
  have s : Function.Surjective r := (obj X).e.surjective.forall.2 fun f => ⟨_, aeval_rename_snd (obj X).e f⟩
  obtain ⟨f, o, rfl⟩ := (Ideal.mem_map_iff_of_surjective r s).1 ((K ..).le (m _ rfl))
  exact ((obj X).e.system ()).irr_le.trans (Ideal.radical_le_radical_iff (J := Submodule.comap (LinearMap.mulRight _ (r f)) _) |>.2 <| Ideal.span_le.2 <|
    Set.range_subset_iff.2 fun j => (o j).imp fun k h => by simpa [r] using! (J n).le (Ideal.mem_map_of_mem r h)) i

theorem exists_inclusion (i : Morphism Y X) (e : Y.Var ≃ X.Var) (h : ∀ y, ∃ c, ∀ j, (i y).1.rep (e j) = c * y.1.rep j) :
    ∃ g : obj Y ⟶ obj X, g.map.IsClosedImmersion ∧ degree g = degree (𝟙 _) ∧ ∀ v, i (image (𝟙 _) v) = image g v := by
  have o (v : (obj Y).Pt) : LiesOnLine₂ (value (𝟙 _) v ∘ e.symm) (i (image (𝟙 _) v)) :=
    have ⟨a, p⟩ := on_image (𝟙 _) v; have ⟨b, q⟩ := LiesOnLine₂.rep (h (image (𝟙 _) v)) (e.surjective.exists.1 (exists_rep _))
    ⟨a * b, by simp [p, q, mul_assoc]⟩
  obtain ⟨g, d, v⟩ := exists_hom (form (𝟙 (obj Y)) ∘ e.symm) (fun _ => form_mem ..) (fun v => e.symm.surjective.exists.1 (exists_value (𝟙 _) v)) fun v _ => (o v).eqs
  have f (j) : form g j = form (𝟙 _) (e.symm j) := eq_of_coords (form_mem ..) (d ▸ form_mem ..) (v · j)
  have : g.map.Affine := ⟨by
    rw [(obj X).e.irr_eq, Fintype.prod_unique, Ideal.map_le_iff_le_comap, Ideal.span_le, Set.range_subset_iff]
    exact fun j => Ideal.le_radical (Set.mem_of_eq_of_mem (f j) (coord_mem_irr _ _))⟩
  have : g.map.Onto := ⟨by
      convert! Function.bijective_id
      exact congrArg DFunLike.coe (AddMonoidHom.functions_ext' _ g.map.deg (.id _) fun _ => AddMonoidHom.ext_int d),
    (obj Y).e.surjective.forall.2 fun p => ⟨aeval (form (𝟙 _) <| e ·.2) p, (comp_aeval_apply _ g.map.alg p).trans <|
      AlgHom.congr_fun (algHom_ext fun j => (aeval_X ..).trans ((f _).trans (congrArg (form _) (e.symm_apply_apply _)))) p⟩, this.out⟩
  exact ⟨g, .of_forms _ fun x a b m => ⟨1, x.ideal.one_notMem, by simpa using Variety.Map.Onto.exists_mem g.map m⟩, d, fun w => (image_eq (funext (v w) ▸ o w)).symm⟩

end GaussianVarieties.Weil
