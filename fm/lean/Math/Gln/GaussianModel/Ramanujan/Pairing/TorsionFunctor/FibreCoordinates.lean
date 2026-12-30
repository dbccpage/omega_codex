import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Defs
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Gln.GaussianModel.Ramanujan.Module.Free.Defs
import Gln.GaussianModel.Ramanujan.Variety.Koszul.RegularQuotient
import Gln.GaussianModel.Ramanujan.Sheaf.Regular

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Function Variety Filter

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {B : P.Params} {z : P.Point}

instance : Nonempty (Coords P) :=
  let ⟨n, S, h, _⟩ := exists_system_large (X := P) (.of_forall fun _ => trivial) 0
  ⟨n + 1, ⟨S.deg, Fin.cons 0 (Fin.cons 0 S.val), by simp [Fin.forall_fin_succ, S.mem], by simpa [Fin.range_cons] using S.irr_le⟩, h⟩

omit [P.Projective] in
theorem ideal_eq_ofList (B : P.Params) : B.ideal = .ofList (B.forms.map Form.val) := by simp [Ideal.ofList, Params.ideal, Params.forms, Set.range]

omit [P.Projective] in
theorem equations_cut {l : List P.Form} {y : (P.cut B.ideal).Point} {J : Ideal P.A} (h : ((P.cutMap _).pt y).Equations J (B.forms ++ l)) :
    y.Equations (J.map (P.cutMap _).ring) (l.map (P.cutMap _).form) := by
  let f := P.cutMap B.ideal
  have su : Surjective f.ring := Ideal.Quotient.mk_surjective
  have key (l : List P.Form) (a) : f.ring a ∈ Ideal.ofList ((l.map f.form).map Form.val) ↔ a ∈ Ideal.ofList ((B.forms ++ l).map Form.val) := by
    rw [show (l.map f.form).map Form.val = (l.map Form.val).map f.ring by rw [List.map_map, List.map_map]; rfl, ← Ideal.map_ofList,
      List.map_append, Ideal.ofList_append, sup_comm, ← ideal_eq_ofList]
    exact Ideal.mem_quotient_iff_mem_sup
  have loc {l : List P.Form} {a} (h : ∃ b ∉ (f.pt y).ideal, b * a ∈ Ideal.ofList ((B.forms ++ l).map Form.val)) :
      ∃ b ∉ y.ideal, b * f.ring a ∈ Ideal.ofList ((l.map f.form).map Form.val) :=
    h.elim fun b e => ⟨f.ring b, fun m => e.1 ((ideal_pt_cut (y := y)).ge m), (key ..).2 e.2⟩
  refine ⟨List.forall_mem_map.2 fun s m => Ideal.mem_map_of_mem _ (h.mem s (by simp [m])), ?_, fun a m => ?_⟩
  · replace h := h.regular
    induction l using List.reverseRec with
    | nil => exact .nil ..
    | append_singleton l s ih =>
      rw [← List.append_assoc] at h
      rw [List.map_append] at h
      rw [List.map_append, List.map_append]
      replace h := Point.regular_concat.1 h
      exact (Point.regular_concat (s := f.ring s.val)).2 ⟨ih h.1, su.forall.2 fun a m => loc (h.2 a ((key ..).1 m))⟩
  · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ su).1 m
    exact loc (h.span a ha)

theorem perfect_cutSheaf (lci : ∀ y, z ≤ y → ∃ l, y.Equations z.ideal (B.forms ++ l)) : (P.cut B.ideal).Perfect (cutSheaf B.ideal z) :=
  IsLocalCompleteIntersection.perfect fun _ m => let ⟨_, h⟩ := lci _ ((P.cutMap _).le_pt.2 m); ⟨_, equations_cut h⟩

theorem eventually_H_of_resolvable {M : P.Mod} (r : M.Resolvable) {h : P.G} (hh : P.Polarises h) (g : P.G) :
    ∀ᶠ n : ℕ in atTop, ∀ i, (M.H (i + 1)).deg (g + n • h) = ⊥ := by
  obtain ⟨c, hc⟩ := P.exists_H_eq_zero
  replace r := r c
  obtain ⟨l, e, r⟩ := r
  suffices ∀ᶠ n : ℕ in atTop, ∀ i, c ≤ i + l.length → (M.H (i + 1)).deg (g + n • h) = ⊥ from this.mono fun n h i => h i (by omega)
  clear e
  induction l generalizing M with
  | nil => exact .of_forall fun n i l => (Submodule.eq_bot_iff _).2 fun x _ => hc M _ (Nat.le_succ_of_le l) x
  | cons b l ih =>
    obtain ⟨ι, f, null, r⟩ := r
    filter_upwards [ih r, hh.eventually_good P.O (g - b)] with n z good i le
    exact ShortExact.bot₃ (f := Variety.Mod.incl _ f.hom.ker) (g := f) (.ker null)
      (Variety.Mod.H_free_eq_bot.2 fun _ => (by abel : g - b + n • h = g + n • h + -b) ▸ good.higher i) (z _ (by rw [List.length_cons] at le; omega))

variable (c : Coords P) {𝒜 : P.Alg}

theorem Coords.regular (r : 𝒜.mod.Resolvable) : (c.axes 𝒜).Regular :=
  Axes.Over.regular_of_resolved (M := 𝒜.mod) ⟨.refl _, fun _ _ => .rfl, fun _ _ => (Algebra.smul_def ..).symm⟩ c.polarises r

theorem Coords.regular_cut (r : 𝒜.mod.Resolvable) (reg : P.RegularSeq 𝒜.B (B.forms.map Form.val)) : ((c.cut B.ideal).axes (cutAlg 𝒜 B.ideal)).Regular := by
  obtain ⟨e, he⟩ : ∃ e : (cutAlg 𝒜 B.ideal).B ≃+ 𝒜.mod.modIdeal B.ideal, ∀ b, e (toCut 𝒜 _ b) = Submodule.Quotient.mk b :=
    ⟨(QuotientAddGroup.liftEquiv (B.ideal • ⊤ : Submodule P.A 𝒜.B).toAddSubgroup (φ := (toCut 𝒜 _).toAddMonoidHom) (toCut_surjective 𝒜 _)
      (SetLike.ext fun _ => toCut_eq_zero.symm)).symm, fun _ => (AddEquiv.symm_apply_eq _).2 rfl⟩
  refine Axes.Over.regular ⟨e, fun n b => ⟨fun ⟨x, m, h⟩ => e.injective ((he x).trans h) ▸ toCut_mem m,
    fun h => let ⟨x, m, h⟩ := exists_toCut h; ⟨x, m, h ▸ (he x).symm⟩⟩, fun i => (toCut_surjective 𝒜 _).forall.2 fun b => ?_⟩ c.polarises ?_
  · rw [he, ← Submodule.Quotient.mk_smul, ← he, Algebra.smul_def _ b, RingHom.map_mul, toCut_algebraMap]; rfl
  filter_upwards [eventually_all.2 fun T : Finset _ => eventually_H_of_resolvable r c.polarises (-∑ j ∈ T, (B.forms.get j).deg)] with n h i
  refine RegularSeq.H_modIdeal_eq_bot (M := 𝒜.mod) (s := B.forms.get) (List.ofFn_getElem_eq_map B.forms Form.val ▸ reg) ?_
    fun T => by rw [add_right_comm, sub_eq_neg_add]; exact h ..
  rw [ideal_eq_ofList, Set.range_comp' Form.val, Set.range_list_get]; simp [Ideal.ofList, Set.image]

end RamanujanBound.Pairing
