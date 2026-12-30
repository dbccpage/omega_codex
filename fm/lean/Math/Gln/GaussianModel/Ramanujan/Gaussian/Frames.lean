import Gln.GaussianModel.Ramanujan.Gaussian.Cubes

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Galois MeasureTheory ProbabilityTheory Filter Topology Function Entropy

variable {L : Lin} [Ranked L] {E E' : Type} [Fintype E] [Fintype E']

theorem map_normal (v : E → ℝ) {j : E' → E} (h : Injective j) : (normal v).map (fun x k => x (j k)) = normal fun k => v (j k) := by
  have := (iIndepFun_pi (μ := fun e => gaussianReal 0 (v e).toNNReal) (X := fun _ => id) fun _ => aemeasurable_id).precomp h
  dsimp only [id] at this
  rw [iIndepFun_iff_map_fun_eq_pi_map fun _ => (measurable_pi_apply _).aemeasurable] at this
  exact this.trans (congrArg Measure.pi (funext fun k => (measurePreserving_eval _ (j k)).map_eq))

theorem label_ext {u v : Label L (E → ℝ)} (h : ∀ k t, u {x | t ≤ x k} = v {x | t ≤ x k}) (h' : ∀ k t, u {x | x k ≤ t} = v {x | x k ≤ t}) : u = v := by
  refine Label.ext_of_generators (C := {V | ∃ k t, V = {x : E → ℝ | t ≤ x k}}) (le_antisymm (iSup_le fun k => ?_) (MeasurableSpace.generateFrom_le ?_)) ?_
  · exact Measurable.comap_le (measurable_of_Ici fun t => .basic _ ⟨k, t, rfl⟩)
  · rintro _ ⟨k, t, rfl⟩; exact measurable_pi_apply k measurableSet_Ici
  rintro _ ⟨k, t, rfl⟩
  obtain ⟨s, -, l, lim⟩ := exists_seq_strictMono_tendsto t
  have (u : Label L (E → ℝ)) : Tendsto (fun n => u {x | x k ≤ s n}) atTop (𝓝 (u {x | t ≤ x k}ᶜ)) :=
    u.tendsto (fun _ => measurable_pi_apply k measurableSet_Iic) (measurable_pi_apply k measurableSet_Ici).compl fun x => by
      obtain e | e := le_or_gt t (x k)
      · exact .of_forall fun n => iff_of_false ((l n).trans_le e).not_ge (not_not.2 e)
      · exact (lim.eventually_const_le e).mono fun n k => iff_of_true k e.not_ge
  exact ⟨h k t, tendsto_nhds_unique (this u) ((this v).congr fun _ => (h' ..).symm)⟩

namespace Cubes
variable {Ω : Type} [Fintype Ω] (C : Cubes L Ω) {R R' : Set (Inc Ω)} {e : E → Inc Ω} {u v : Label L (E → ℝ)}

structure IsObservableFamily (R : Set (Inc Ω)) (e : E → Inc Ω) (u : Label L (E → ℝ)) : Prop where
  law : u.law = normal (e · |>.H)
  pos (A : Finset E) : HasWeight u (C.pos (e '' A)) (∑ k ∈ A, · k)
  neg (A : Finset E) : HasWeight u (C.neg (e '' (↑A)ᶜ ∪ R)) (-∑ k ∈ A, · k)

variable {C}

theorem IsObservableFamily.congr (h : C.IsObservableFamily R e u) {P} (a : Builds R P) (b : Builds R' P) : C.IsObservableFamily R' e u := ⟨h.law, h.pos, fun A => (C.congr _ a b).2 ▸ h.neg A⟩

theorem IsObservableFamily.unique (h : C.IsObservableFamily R e u) (k : C.IsObservableFamily R e v) : u = v := label_ext
  (fun i t => by simpa using ((h.pos {i}).step t).symm.trans ((k.pos {i}).step t))
  fun i t => by simpa using ((h.neg {i}).step (-t)).symm.trans ((k.neg {i}).step (-t))

theorem IsObservableFamily.restrict (h : C.IsObservableFamily R e u) (j : E' ↪ E) : C.IsObservableFamily (e '' (.range j)ᶜ ∪ R) (fun k => e (j k)) (u.map fun x k => x (j k)) := by
  refine ⟨by rw [Label.law_map, h.law, map_normal _ j.injective], fun A => .map (by fun_prop) ?_, fun A => .map (by fun_prop) ?_⟩
  · simpa [Set.image_image] using h.pos (A.map j)
  · have := h.neg (A.map j)
    rw [Finset.coe_map, j.injective.compl_image_eq, Set.image_union, Set.union_assoc, Set.image_image] at this
    simpa only [Finset.sum_map] using this

end Cubes

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Ω : ι → Type)

def coords (I : Finset ι) : Var (∀ i, Ω i) := I.sup fun i => .of (· i)

variable [∀ i, Fintype (Ω i)]

structure Frame where
  I : Finset ι
  E : Type
  [fintype : Fintype E]
  e : E → Inc (∀ i, Ω i)
  is : IsFrame e (coords Ω I)

attribute [instance] Frame.fintype

variable {Ω}

omit [DecidableEq ι] [∀ i, Fintype (Ω i)] in
@[simp] theorem coords_univ : coords Ω .univ = ⊤ := by ext; simp [coords, funext_iff]

variable [∀ i, Nonempty (Ω i)]

theorem H_coords (I : Finset ι) : (coords Ω I).H = ∑ i ∈ I, ent (@id (Ω i)) := by
  have le I : (coords Ω I).H ≤ ∑ i ∈ I, ent (@id (Ω i)) :=
    (Var.H_finsetSup_le ..).trans (Finset.sum_le_sum fun i _ => ((Var.H_of _).trans ((Lens.apply i).uniform.ent_eq id)).le)
  have := Var.H_sup_le (coords Ω I) (coords Ω Iᶜ)
  rw [show coords Ω I ⊔ coords Ω Iᶜ = coords Ω (I ∪ Iᶜ) from Finset.sup_union.symm, Finset.union_compl, coords_univ, ← Var.of_id, Var.H_of] at this
  linarith [(ent_pi fun i => @id (Ω i)).ge.trans this, le I, le Iᶜ, I.sum_add_sum_compl fun i => ent (@id (Ω i))]

theorem coe_inl {A B : Type} : ⇑(.inl : A ↪ A ⊕ B) = .inl := rfl
theorem coe_inr {A B : Type} : ⇑(.inr : B ↪ A ⊕ B) = .inr := rfl

namespace Frame
variable (C : Cubes L (∀ i, Ω i)) (f g : Frame Ω) (d : Disjoint f.I g.I)

abbrev union : Frame Ω := ⟨f.I ∪ g.I, f.E ⊕ g.E, Sum.elim f.e g.e, by
  have e : coords Ω (f.I ∪ g.I) = coords Ω f.I ⊔ coords Ω g.I := Finset.sup_union
  rw [e]; exact f.is.union g.is (by simp only [← e, H_coords, Finset.sum_union d])⟩

theorem exists_frame_observable : ∃ u, C.IsObservableFamily {(⊥, coords Ω f.Iᶜ)} f.e u := by
  have := (f.union ⟨f.Iᶜ, Unit, _, .single _⟩ disjoint_compl_right).is
  simp only [Finset.union_compl, coords_univ] at this
  obtain ⟨u, law, h⟩ := C.grading this
  have o := Cubes.IsObservableFamily.restrict (C := C) (R := ∅) ⟨law, fun A => (h A).1, fun A => by simpa only [Set.union_empty] using (h A).2⟩ .inl
  exact ⟨_, o.congr (by simpa [coe_inl, ← Set.range_comp] using .single _) (.single _)⟩

def obs : Label L (f.E → ℝ) := (f.exists_frame_observable C).choose

theorem isObs : C.IsObservableFamily {(⊥, coords Ω f.Iᶜ)} f.e (f.obs C) := (f.exists_frame_observable C).choose_spec

theorem law_obs_eq_normal : (f.obs C).law = normal (f.e · |>.H) := (f.isObs C).law

theorem map_obs_union : ((f.union g d).obs C).map (fun x k => x (.inl k)) = f.obs C ∧ ((f.union g d).obs C).map (fun x k => x (.inr k)) = g.obs C := by
  have k (f g : Frame Ω) (d : Disjoint f.I g.I) : Builds (.range g.e ∪ {(⊥, coords Ω (f.I ∪ g.I)ᶜ)}) (coords Ω f.Iᶜ) := by
    convert g.is.builds.union (.single (coords Ω (f.I ∪ g.I)ᶜ)) using 1
    refine Eq.trans (congrArg (coords Ω) ?_) Finset.sup_union
    rw [Finset.disjoint_left] at d; ext; simp; tauto
  constructor
  · refine ((((f.union g d).isObs C).restrict .inl).congr ?_ (.single _)).unique (f.isObs C)
    simpa [coe_inl, ← Set.range_comp] using k f g d
  · refine ((((f.union g d).isObs C).restrict .inr).congr ?_ (.single _)).unique (g.isObs C)
    simpa [coe_inr, ← Set.range_comp, Finset.inter_comm] using k g f d.symm

theorem hasWeight {A : Finset f.E} {P} (h : Builds (f.e '' A) P) : HasWeight (f.obs C) (C.pos {(⊥, P)}) (∑ k ∈ A, · k) := by
  have := (C.congr ∅ h (.single P)).1
  simp only [Set.empty_union] at this; exact this ▸ (f.isObs C).pos A

theorem law_union (V W) : ((f.union g d).obs C).law.real ((fun x k => x (.inl k)) ⁻¹' V ∩ (fun x k => x (.inr k)) ⁻¹' W) =
    (f.obs C).law.real V * (g.obs C).law.real W := by
  simp only [law_obs_eq_normal, ← measureReal_prod_prod]
  exact congrArg ENNReal.toReal ((measurePreserving_sumPiEquivProdPi fun k => gaussianReal 0 (Sum.elim f.e g.e k).H.toNNReal).measure_preimage_equiv (V ×ˢ W))

omit [∀ i, Nonempty (Ω i)] in
theorem le_coords {A : Set f.E} {P} (h : Builds (f.e '' A) P) : P ≤ coords Ω f.I := by
  have k {A} {P : Var (∀ i, Ω i)} (h : Builds A P) : P = ⨆ e ∈ A, e.2 := by
    induction h with
    | empty => simp
    | insert e _ _ ih => rw [iSup_insert, ← ih, sup_comm]
  rw [k h, k f.is.builds]; exact biSup_mono (Set.image_subset_range _ _)

variable {R : Type} [Fintype R] [DecidableEq R]

abbrev place (c : ι → R) : Frame fun j : R × ι => Ω j.2 where
  I := f.I.image fun i => (c i, i)
  E := f.E
  e := Inc.comap (fun x i => x (c i, i)) ∘ f.e
  is := by
    convert f.is.comap (Lens.uniform (Ω := ∀ j : R × ι, Ω j.2) ⟨fun x i => x (c i, i), fun a x j => if j.1 = c j.2 then a j.2 else x j,
      by simp, fun x => by ext ⟨r, i⟩; grind, fun _ _ _ => by ext; simp +contextual⟩) using 1
    ext; simp [coords]

theorem law_place (c : ι → R) (C : Cubes L (∀ j : R × ι, Ω j.2)) : ((f.place c).obs C).law = normal (f.e · |>.H) := by
  have u := Lens.uniform (Ω := ∀ j : R × ι, Ω j.2) ⟨fun x i => x (c i, i), fun a x j => if j.1 = c j.2 then a j.2 else x j,
    by simp, fun x => by ext ⟨r, i⟩; grind, fun _ _ _ => by ext; simp +contextual⟩
  simp only [law_obs_eq_normal, comp_apply, Inc.H, Inc.comap, ← Var.comap_sup, Var.H_comap u]

end Frame
end RamanujanBound.Gauss
