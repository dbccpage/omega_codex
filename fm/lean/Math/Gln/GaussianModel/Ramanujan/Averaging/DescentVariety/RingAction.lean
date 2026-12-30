import Gln.GaussianModel.Ramanujan.Averaging.DescentVariety.Periodicity

namespace RamanujanBound.Average.Stage

open CategoryTheory Variety Function

noncomputable section

variable {k : Type} [Field k] {X Y : Variety k} {C : Type} [SmallCategory C] [Abelian C] {S : Set Y.Point} {T : Set X.Point}

theorem saturated_of_deg {M : Y.Mod}
    (zero : ∀ (ι : Type) (s : ι → Y.Form), Y.Avoids S s → ∀ g, ∀ m ∈ M.deg g, (∀ i, (s i).val • m = 0) → m = 0)
    (glue : ∀ (ι : Type) [Fintype ι] (s : ι → Y.Form), Y.Avoids S s → ∀ g (m : ι → M), (∀ i, m i ∈ M.deg ((s i).deg + g)) →
      (∀ i j, (s i).val • m j = (s j).val • m i) → ∃ n, ∀ i, (s i).val • n = m i) : Y.SaturatedOn S M where
  eq_zero {m} e := M.mem_of_proj_mem (S := ⊥) fun g => zero {s : Y.Form // s.val • m = 0} (·.1) (fun x hx => let ⟨s, a, b⟩ := e x hx; ⟨⟨s, b⟩, a⟩)
    g _ (M.proj_mem g m) fun s => by rw [← M.proj_add_smul s.1.mem, s.2, map_zero]
  glue {ι} _ s m a e := by
    have := Fintype.ofFinite ι
    choose n hn using fun g => glue ι s a g (fun i => M.proj ((s i).deg + g) (m i)) (by simp) fun i j => by
      rw [← M.proj_add_smul (s _).mem, ← M.proj_add_smul (s _).mem, e, add_left_comm]
    refine ⟨∑ g ∈ Finset.univ.biUnion fun i => (M.degrees (m i)).image (· - (s i).deg), n g, fun i => ?_⟩
    simp only [Finset.smul_sum, hn]
    rw [← Finset.sum_image (f := fun a => M.proj a (m i)) (add_right_injective (s i).deg).injOn]
    refine (Finset.sum_subset (fun g h => ?_) (by simp +contextual)).symm.trans (M.sum_proj _)
    exact Finset.mem_image.2 ⟨_, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ h⟩, add_sub_cancel ..⟩

variable (Y) in
structure Action (δ : Y.G →+ X.G) (M : X.Sheaf C) where
  ρ : Y.A →+* Module.End X.A M.el
  mem {g x d m} : x ∈ Y.deg g → m ∈ M.el.deg d → ρ x m ∈ M.el.deg (δ g + d)
  op (x r m) : ρ x (M.op (FreydMitchellEmbedding C) r m) = M.op (FreydMitchellEmbedding C) r (ρ x m)

namespace Action

variable {δ : Y.G →+ X.G} {M N : X.Sheaf C} (α : Action Y δ M) (β : Action Y δ N) {a b : Y.G} {x : Y.A}

theorem exists_act (h : x ∈ Y.deg (b - a)) :
    ∃ f : M.obj (δ a) ⟶ M.obj (δ b), ∀ m, M.of (FreydMitchellEmbedding C) _ ((FreydMitchellEmbedding C).map f m) = α.ρ x (M.of (FreydMitchellEmbedding C) _ m) :=
  GrMod.exists_app (α.ρ x).toAddMonoidHom _ _ (fun _ m => by simpa using α.mem h m) (α.op x)

def act (h : x ∈ Y.deg (b - a)) : M.obj (δ a) ⟶ M.obj (δ b) := (α.exists_act h).choose

theorem of_act (h : x ∈ Y.deg (b - a)) (m) : M.of (FreydMitchellEmbedding C) _ ((FreydMitchellEmbedding C).map (α.act h) m) = α.ρ x (M.of (FreydMitchellEmbedding C) _ m) := (α.exists_act h).choose_spec m

abbrev sheaf : Y.Sheaf C :=
  .mk' (fun b => M.obj (δ b)) (fun _ _ _ => α.act) (fun _ _ _ _ _ _ => of_ext M fun m => by simp [of_act])
    (fun _ _ => of_ext M fun m => by simp [of_act]) fun _ _ _ _ _ _ _ _ => of_ext M fun m => by simp [of_act]

theorem sheaf_act (h : x ∈ Y.deg (b - a)) : α.sheaf.act a b x = α.act h := GrMod.mk'_act h

def hom (f : M ⟶ N) (e : ∀ x m, f.el (α.ρ x m) = β.ρ x (f.el m)) : α.sheaf ⟶ β.sheaf :=
  GrMod.homMk (fun _ => f.app _) fun a b x h => of_ext N fun m => by
    rw [α.sheaf_act h, β.sheaf_act h]
    simp only [Functor.map_comp, ModuleCat.comp_apply, of_act, ← GrMod.modMap_of, e]

def collapse : α.sheaf.el →+ M.el := α.sheaf.desc (FreydMitchellEmbedding C) fun b => M.of (FreydMitchellEmbedding C) (δ b)

theorem collapse_of (m) : α.collapse (α.sheaf.of (FreydMitchellEmbedding C) b m) = M.of (FreydMitchellEmbedding C) (δ b) m := GrMod.desc_of ..

theorem collapse_smul (x m) : α.collapse (x • m) = α.ρ x (α.collapse m) := by
  induction m using GrMod.mod_induction with
  | add _ _ a b => simp only [smul_add, map_add, a, b]
  | of a m => induction x using Y.O.induction with
    | add _ _ a b => simp only [add_smul, map_add, a, b, LinearMap.add_apply]
    | mem g x h => rw [GrMod.smul_of _ _ h rfl, collapse_of, collapse_of, α.sheaf_act (by simpa), of_act]

theorem bijOn (b) : Set.BijOn α.collapse (α.sheaf.el.deg b) (M.el.deg (δ b)) := by
  refine ⟨fun m hm => ?_, fun m hm m' hm' e => ?_, fun m hm => ?_⟩ <;> obtain ⟨m, rfl⟩ := (GrMod.mem_deg ..).1 hm
  · rw [collapse_of]; exact M.of_mem ..
  · obtain ⟨m', rfl⟩ := (GrMod.mem_deg ..).1 hm'
    rw [collapse_of, collapse_of] at e
    exact congrArg _ (M.of_injective _ _ e)
  · exact ⟨_, α.sheaf.of_mem (FreydMitchellEmbedding C) (a := b) m, α.collapse_of m⟩

theorem smul_eq_zero (h : x ∈ Y.deg a) (e : ∀ m, α.ρ x m = 0) (m : α.sheaf.el) : x • m = 0 := by
  induction m using Mod.induction with
  | mem b m hm => exact (α.bijOn _).injOn (Mod.smul_mem _ h hm) (Submodule.zero_mem _) (by rw [collapse_smul, e, map_zero])
  | add _ _ a b => rw [smul_add, a, b, add_zero]

theorem saturated [IsNoetherianRing X.A] (h : X.SaturatedOn T M.el) (full : ∀ (ι : Type) (s : ι → Y.Form), Y.Avoids S s →
    ∀ z : T, ∃ c : X.Form, c.val ∉ z.1.ideal ∧ ∃ w ∈ Ideal.span (.range fun i => (s i).val), ∀ m, α.ρ w m = c.val • m) :
    Y.SaturatedOn S α.sheaf.el := by
  have cancel {ι} {s : ι → Y.Form} (a : Y.Avoids S s) {m n} (e : ∀ i, α.ρ (s i).val m = α.ρ (s i).val n) : m = n := h.eq fun z hz => by
    obtain ⟨c, hc, w, hw, eq⟩ := full ι s a ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 hw
    exact ⟨c, hc, by simp [← eq, Finsupp.sum, e]⟩
  refine saturated_of_deg (fun ι s a g m hm e => (α.bijOn g).injOn hm (Submodule.zero_mem _) <| cancel a fun i => by
    simp only [← collapse_smul, e, smul_zero]) fun ι _ s a g m hm e => ?_
  choose c hc w hw eq using full ι s a
  have ex (z) : ∃ n, ∀ i, α.ρ (s i).val n = (c z).val • α.collapse (m i) := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hw z)
    refine ⟨α.collapse (∑ j, r j • m j), fun i => ?_⟩
    simp only [← eq, ← collapse_smul, ← hr, Finset.smul_sum, Finset.sum_smul, mul_smul, smul_comm (s i).val, e i]
  choose n hn using ex
  have av : X.Avoids T c := fun z h => ⟨_, hc ⟨z, h⟩⟩
  obtain ⟨p, hp⟩ := h.glue' c n av fun z y => cancel a fun i => by rw [map_smul, map_smul, hn, hn, smul_comm]
  obtain ⟨q, hq, pq⟩ := (α.bijOn g).surjOn (M.el.proj_mem (δ g) p)
  refine ⟨q, fun i => (α.bijOn _).injOn (Mod.smul_mem _ (s i).mem hq) (hm i) ?_⟩
  have : α.ρ (s i).val p = α.collapse (m i) := h.cancel av fun z => by rw [← map_smul, hp, hn]
  rw [collapse_smul, pq, ← M.el.proj_comm M.el (α.ρ (s i).val) (add_right_injective (δ (s i).deg)) fun _ _ => α.mem (s i).mem, this]
  exact Mod.proj_of_mem _ (by simpa using (α.bijOn _).mapsTo (hm i))

end Action

end

end RamanujanBound.Average.Stage
