import Gln.GaussianModel.Foundations.Lines.Space.Images

noncomputable section
namespace GaussianFoundations.Lines.Ind
open Filter Topology Function
variable {Ω : Lin} {I J K I' J' ι κ : Type} [Finite ι] [Finite κ] {σ : Type*} {f : ι → I} {g : κ → J} {X : Ind Ω I}

abbrev box (p : Finset I × Finset J) : p.1 × p.2 → I × J := Prod.map Subtype.val Subtype.val

instance : IsDirectedOrder (Finset I × Finset J) := by classical infer_instance

theorem box_injective (p : Finset I × Finset J) : (box p).Injective := Subtype.val_injective.prodMap Subtype.val_injective

theorem eventually_box (f : ι → I × J) : ∀ᶠ p in atTop, ∃ g, box p ∘ g = f := by
  rw [← prod_atTop_atTop_eq]
  filter_upwards [(eventually_factor (Prod.fst ∘ f)).prod_mk (eventually_factor (Prod.snd ∘ f))] with p ⟨⟨a, h⟩, b, k⟩
  exact ⟨fun i => (a i, b i), funext fun i => Prod.ext (congrFun h i) (congrFun k i)⟩

theorem le_iff_prod {X Y : Ind Ω (I × J)} : X ≤ Y ↔ ∀ (F : Finset I) (G : Finset J),
    X.part (Prod.map Subtype.val Subtype.val : F × G → _) ≤ Y.part (Prod.map Subtype.val Subtype.val) := by
  refine ⟨fun h _ _ => part_mono h _, fun h => le_iff.2 fun F => ?_⟩
  obtain ⟨p, g, e⟩ := (eventually_box (Subtype.val : F → _)).exists
  rw [Ind.on, Ind.on, ← e, part_comp, part_comp]; exact Lin.Sub.comap_mono _ (h _ _)

theorem place_prod [Fintype κ] (f : ι → I) (g : κ → J) (x : ι × κ → Ω.M) :
    place (Prod.map f g) x = ∑ k, (place f fun i => x (i, k)).mapDomain (·, g k) := by
  have := Fintype.ofFinite ι
  simp [place_apply, Finsupp.mapDomain_finsetSum, Fintype.sum_prod_type_right]

theorem place_prod' [Fintype ι] (f : ι → I) (g : κ → J) (x : ι × κ → Ω.M) :
    place (Prod.map f g) x = ∑ i, (place g fun k => x (i, k)).mapDomain (f i, ·) := by
  have := Fintype.ofFinite κ
  simp [place_apply, Finsupp.mapDomain_finsetSum, Fintype.sum_prod_type]

omit [Finite κ] in
private theorem slices_mem [Fintype κ] {e : J → I → K} (h : Injective2 e) (hg : g.Injective) (z : κ → I →₀ Ω.M) :
    (∀ j, (∑ k, (z k).mapDomain (e (g k))).comapDomain (e j) (h.right j).injOn ∈ X) ↔ ∀ k, z k ∈ X := by
  classical
  have s j : (∑ k, (z k).mapDomain (e (g k))).comapDomain (e j) (h.right j).injOn = ∑ k, if g k = j then z k else 0 := by
    ext i; simp only [Finsupp.comapDomain_apply, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with n
    · rw [n, Finsupp.mapDomain_apply_of_injective (h.right j)]
    · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, e⟩ => n (h e).1
  simp only [s]
  exact ⟨fun m k => by simpa [hg.eq_iff] using m (g k), fun m j => sum_mem fun k _ => by split_ifs <;> simp [m]⟩

private theorem place_mem (hf : f.Injective) (hg : g.Injective) {Y : Ind Ω J} {x} :
    ((∀ j, (place (Prod.map f g) x).comapDomain (·, j) (Prod.mk_left_injective j).injOn ∈ X) ∧
      ∀ i, (place (Prod.map f g) x).comapDomain (i, ·) (Prod.mk_right_injective i).injOn ∈ Y) ↔ x ∈ (X.part f).tens (Y.part g) := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  refine (and_congr ?_ ?_).trans Lin.Sub.mem_tens.symm
  · rw [place_prod]; exact slices_mem (e := fun j i => (i, j)) (by simp +contextual [Injective2]) hg _
  · rw [place_prod']; exact slices_mem (e := Prod.mk) (by simp +contextual [Injective2]) hf _

variable [Ranked Ω] [Complete Ω]

theorem monotone_box (X : Ind Ω (I × J)) : Monotone fun p => of (box p) (X.part (box p)) :=
  fun p q l => of_part_comp_le X (box q) (Prod.map (fun i : p.1 => ⟨i, l.1 i.2⟩) fun i : p.2 => ⟨i, l.2 i.2⟩)

theorem iSup_box (X : Ind Ω (I × J)) : ⨆ p, of (box p) (X.part (box p)) = X :=
  le_antisymm (iSup_le fun _ => of_part_le _ _) (le_iff_prod.2 fun F G => of_le_iff.1 (le_iSup_of_le (F, G) le_rfl))

theorem mem_cross {Y : Ind Ω J} {z} : z ∈ X.cross Y ↔
    (∀ j, z.comapDomain (·, j) (Prod.mk_left_injective j).injOn ∈ X) ∧ ∀ i, z.comapDomain (i, ·) (Prod.mk_right_injective i).injOn ∈ Y := by
  let G := (⨅ j : J, X.group.comap (Finsupp.comapDomain.addMonoidHom (Prod.mk_left_injective j))) ⊓
    ⨅ i : I, Y.group.comap (Finsupp.comapDomain.addMonoidHom (Prod.mk_right_injective i))
  have m {z} : z ∈ G ↔ _ := and_congr AddSubgroup.mem_iInf AddSubgroup.mem_iInf
  have e p x : place (box p) x ∈ G ↔ x ∈ (X.on p.1).tens (Y.on p.2) := m.trans (place_mem Subtype.val_injective Subtype.val_injective)
  let Z : Ind Ω (I × J) := ⟨G, fun f => by
    obtain ⟨p, g, rfl⟩ := (eventually_box f).exists
    convert (((X.on p.1).tens (Y.on p.2)).comap (.push g)).isSub
    ext x; rw [AddSubgroup.mem_comap, ← place_push]; exact e ..⟩
  have : Z = X.cross Y := by rw [← iSup_box Z, iSup_prod]; exact iSup_congr fun F => iSup_congr fun G => congrArg _ (Lin.Sub.ext (e _))
  rw [← this]; exact m

@[simp] theorem part_cross (hf : f.Injective) (hg : g.Injective) (X : Ind Ω I) (Y : Ind Ω J) :
    (X.cross Y).part (Prod.map f g) = (X.part f).tens (Y.part g) := Lin.Sub.ext fun _ => mem_cross.trans (place_mem hf hg)

theorem cross_inf_cross (X X' : Ind Ω I) (Y Y' : Ind Ω J) : X.cross Y ⊓ X'.cross Y' = (X ⊓ X').cross (Y ⊓ Y') :=
  SetLike.ext fun z => by simp only [mem_inf, mem_cross, forall_and]; tauto

theorem cross_eq (X : Ind Ω I) (Y : Ind Ω J) : X.cross Y = X.cross ⊤ ⊓ cross ⊤ Y := by simp [cross_inf_cross]

theorem of_cross_of (hf : f.Injective) (hg : g.Injective) (A : Ω.Sub ι) (B : Ω.Sub κ) :
    (of f A).cross (of g B) = of (Prod.map f g) (A.tens B) := by
  have := of_part (Prod.map f g) ((of f A).cross (of g B))
  rw [part_cross hf hg, part_of hf, part_of hg] at this
  rw [this, left_eq_inf]; grw [le_top (a := A), le_top (a := B)]
  intro z m
  simp only [mem_cross, mem_of_top hf, mem_of_top hg] at m
  rw [mem_of_top (hf.prodMap hg), Set.range_prodMap]
  exact fun p n => (not_and_or.1 n).elim (m.1 p.2 p.1) (m.2 p.1 p.2)

@[simp] theorem top_cross_top : (⊤ : Ind Ω I).cross (⊤ : Ind Ω J) = ⊤ := SetLike.ext (by simp [mem_cross])

@[simp] theorem bot_cross (Y : Ind Ω J) : (⊥ : Ind Ω I).cross Y = ⊥ :=
  bot_unique fun _ m => mem_bot.2 (Finsupp.ext fun p => DFunLike.congr_fun (mem_bot.1 ((mem_cross.1 m).1 p.2)) p.1)

@[simp] theorem cross_bot (X : Ind Ω I) : X.cross (⊥ : Ind Ω J) = ⊥ :=
  bot_unique fun _ m => mem_bot.2 (Finsupp.ext fun p => DFunLike.congr_fun (mem_bot.1 ((mem_cross.1 m).2 p.1)) p.2)

private def Has (X : Ind Ω I) (u : I → Ω.M) : Prop := ∀ z : I →₀ Ω.M, (∀ i, z i = u i) → z ∈ X

omit [Ranked Ω] [Complete Ω] in
private theorem mem_iff_has (X : Ind Ω I) (z) : z ∈ X ↔ X.Has fun i => z i := ⟨fun m _ e => Finsupp.ext e ▸ m, fun h => h z fun _ => rfl⟩

theorem pull_swap_cross (X : Ind Ω I) (Y : Ind Ω J) : (X.cross Y).pull Prod.swap = Y.cross X := SetLike.ext fun z => by
  rw [← Equiv.coe_prodComm]
  simp only [mem_pull, mem_cross, X.mem_iff_has, Y.mem_iff_has, Finsupp.comapDomain_apply, Finsupp.mapDomain_equiv_apply]; exact and_comm

theorem cross_assoc (X : Ind Ω I) (Y : Ind Ω J) (Z : Ind Ω K) : (X.cross Y).cross Z = (X.cross (Y.cross Z)).pull (Equiv.prodAssoc I J K) :=
  SetLike.ext fun z => by
    simp only [mem_pull, mem_cross, X.mem_iff_has, Y.mem_iff_has, Z.mem_iff_has, Finsupp.comapDomain_apply, Finsupp.mapDomain_equiv_apply,
      Equiv.prodAssoc_symm_apply, Prod.forall, forall_and, and_assoc]
    exact and_congr forall_comm (and_congr forall_comm .rfl)

theorem pull_cross {f : I' → I} {g : J' → J} (hf : f.Injective) (hg : g.Injective) (X : Ind Ω I) (Y : Ind Ω J) :
    (X.cross Y).pull (Prod.map f g) = (X.pull f).cross (Y.pull g) := by
  simp [le_antisymm_iff, le_iff_prod, Prod.map_comp_map, hf.comp Subtype.val_injective, hg.comp Subtype.val_injective]

theorem iInf_cross_top {σ : Sort*} (X : σ → Ind Ω I) : (⨅ a, X a).cross (⊤ : Ind Ω J) = ⨅ a, (X a).cross ⊤ := by
  refine le_antisymm (le_iInf fun a => cross_mono (iInf_le X a) le_rfl) (le_iff_prod.2 fun F G x m => ?_)
  rw [part_cross Subtype.val_injective Subtype.val_injective]
  refine Lin.Sub.mem_tens.2 ⟨fun k => ?_, fun _ => mem_top⟩
  refine (of_le_iff (A := ((⨅ a, (X a).cross ⊤).part (box (F, G))).map (.pull (·, k)))).1 (le_iInf fun a => ?_) ⟨x, m, by simp⟩
  rw [of_le_iff, Lin.Sub.map_le_iff]; grw [iInf_le _ a]
  rw [part_cross Subtype.val_injective Subtype.val_injective]
  exact fun y h => by simpa using (Lin.Sub.mem_tens.1 h).1 k

theorem iSup_cross_of_monotone [Preorder σ] [IsDirectedOrder σ] [Nonempty σ] {X : σ → Ind Ω I} (m : Monotone X) (Y : Ind Ω J) :
    (⨆ a, X a).cross Y = ⨆ a, (X a).cross Y := by
  refine le_antisymm (le_iff_prod.2 fun F G => ?_) (iSup_le fun a => cross_mono (le_iSup X a) le_rfl)
  have c : Continuous fun A : Ω.Sub F => A.tens (Y.on G) := by fun_prop
  rw [part_cross Subtype.val_injective Subtype.val_injective]
  exact le_of_tendsto' ((c.tendsto _).comp (tendsto_part m _)) fun a => by
    simpa using part_mono (le_iSup (fun a => (X a).cross Y) a) (box (F, G))

theorem cross_eq_iSup (X : Ind Ω I) (Y : Ind Ω J) : X.cross Y = ⨆ G : Finset J, X.cross (of Subtype.val (Y.on G)) :=
  le_antisymm (le_iff_prod.2 fun F G => by grw [← le_iSup _ G]; simp [part_of]) (iSup_le fun _ => cross_mono le_rfl (of_part_le _ _))

end GaussianFoundations.Lines.Ind
