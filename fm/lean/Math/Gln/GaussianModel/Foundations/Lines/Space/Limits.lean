import Gln.GaussianModel.Foundations.Lines.InfiniteDirectSums
import Gln.GaussianModel.Foundations.Lines.Space.Excess

noncomputable section
namespace GaussianFoundations.Lines
open Lin.Sub Filter Topology ENNReal Function
variable {Ω : Lin} {I ι κ M : Type} [Finite ι] [Finite κ] [AddCommGroup M] {σ : Type*}

namespace Ind

theorem place_of_notMem {f : ι → I} {i} (h : i ∉ Set.range f) (x : ι → M) : place f x i = 0 := by
  have := Fintype.ofFinite ι
  rw [place_apply, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne fun e => h ⟨k, e.symm⟩

theorem place_restrict {f : ι → I} (h : f.Injective) {z : I →₀ M} (s : ∀ i ∉ Set.range f, z i = 0) : place f (z ∘ f) = z := by
  ext i; by_cases m : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := m; exact place_self h ..
  · rw [s i m, place_of_notMem m]

theorem exists_place (z : I →₀ M) : ∃ (F : Finset I) (x : F → M), place Subtype.val x = z :=
  ⟨z.support, _, place_restrict Subtype.val_injective (by simp)⟩

theorem eventually_factor (f : ι → I) : ∀ᶠ F : Finset I in atTop, ∃ g : ι → F, Subtype.val ∘ g = f :=
  (eventually_all.2 fun i => Flag.eventually_mem_finset (f i)).mono fun _ h => ⟨fun i => ⟨f i, h i⟩, rfl⟩

theorem tendsto_lub {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] [Preorder σ] {Y : σ → α} (m : Monotone Y) :
    Tendsto Y atTop (𝓝 (Flag.lub Y)) := Metric.tendsto_nhds.2 fun ε p => by
  obtain ⟨s, h⟩ := (Metric.tendsto_nhds.1 (Flag.tendsto_lub Y) ε p).exists
  filter_upwards [s.eventually_all.2 fun a _ => eventually_ge_atTop a] with b l
  rw [dist_of_le (Finset.sup_le fun a _ => Flag.le_lub Y a)] at h
  rw [dist_of_le (Flag.le_lub Y b)]
  linarith [GaussianFoundations.rk_mono (Finset.sup_le fun a k => m (l a k))]

instance : AddSubgroupClass (Ind Ω I) (I →₀ Ω.M) where
  add_mem {X} := X.group.add_mem
  zero_mem X := X.group.zero_mem
  neg_mem {X} := X.group.neg_mem

variable {X Y : Ind Ω I} {f : ι → I} {A B : Ω.Sub ι}

theorem ext_on (h : ∀ F, X.on F = Y.on F) : X = Y := le_antisymm (le_iff.2 fun F => (h F).le) (le_iff.2 fun F => (h F).ge)

theorem ext_eventually (h : ∀ᶠ F in atTop, X.on F = Y.on F) : X = Y := ext_on fun F => by
  obtain ⟨G, e, g, k⟩ := (h.and (eventually_factor (Subtype.val : F → I))).exists
  rw [Ind.on, Ind.on, ← k, part_comp, part_comp]; exact congrArg _ e

variable [Ranked Ω] [Complete Ω]

theorem of_le_iff : of f A ≤ X ↔ A ≤ X.part f :=
  ⟨fun h => le_trans (by rw [of, part_sInf]; exact Flag.le_glb fun Y => Y.2) (part_mono h f), fun h => sInf_le h⟩

theorem gc_of (f : ι → I) : GaloisConnection (of (Ω := Ω) f) (part · f) := fun _ _ => of_le_iff

@[simp] theorem part_top (f : ι → I) : (⊤ : Ind Ω I).part f = ⊤ := (gc_of f).u_top
@[simp] theorem part_inf (X Y : Ind Ω I) (f : ι → I) : (X ⊓ Y).part f = X.part f ⊓ Y.part f := (gc_of f).u_inf (b₁ := X) (b₂ := Y)
@[simp] theorem of_bot (f : ι → I) : of f (⊥ : Ω.Sub ι) = ⊥ := (gc_of f).l_bot
theorem of_sup (f : ι → I) (A B : Ω.Sub ι) : of f (A ⊔ B) = of f A ⊔ of f B := (gc_of f).l_sup
theorem of_part_le (f : ι → I) (X : Ind Ω I) : of f (X.part f) ≤ X := of_le_iff.2 le_rfl
theorem le_part_of (f : ι → I) (A : Ω.Sub ι) : A ≤ (of f A).part f := of_le_iff.1 le_rfl

theorem part_iInf (X : σ → Ind Ω I) (f : ι → I) : (⨅ a, X a).part f = Flag.glb fun a => (X a).part f :=
  le_antisymm (Flag.le_glb fun a => part_mono (iInf_le X a) f) (of_le_iff.1 <| le_iInf fun a => of_le_iff.2 (Flag.glb_le _ a))

@[simp] theorem mem_top {z} : z ∈ (⊤ : Ind Ω I) := by
  obtain ⟨F, x, rfl⟩ := exists_place z; rw [← mem_part, part_top]; trivial

@[simp] theorem mem_inf {z} : z ∈ X ⊓ Y ↔ z ∈ X ∧ z ∈ Y := by
  obtain ⟨F, x, rfl⟩ := exists_place z; rw [← mem_part, part_inf]; rfl

@[simp] theorem mem_bot {z} : z ∈ (⊥ : Ind Ω I) ↔ z = 0 := by
  refine ⟨fun m => bot_le (a := (⟨⊥, fun f => ?_⟩ : Ind Ω I)) m, fun e => e ▸ zero_mem _⟩
  obtain ⟨F, g, rfl⟩ := (eventually_factor f).exists
  convert (ker (.push g) : Ω.Sub _).isSub
  ext x; simp [← place_push, map_eq_zero_iff _ (place_injective Subtype.val_injective)]

theorem part_bot (h : f.Injective) : (⊥ : Ind Ω I).part f = ⊥ := by ext; simp [map_eq_zero_iff _ (place_injective h)]

theorem mem_of_sup {z} : z ∈ of f A ⊔ Y ↔ ∃ x ∈ A, z - place f x ∈ Y := by
  have e {z} : z ∈ A.group.map (place f) ⊔ Y.group ↔ ∃ x ∈ A, z - place f x ∈ Y := by
    simp [AddSubgroup.mem_sup, ← eq_sub_iff_add_eq']; rfl
  let Z : Ind Ω I := ⟨A.group.map (place f) ⊔ Y.group, fun g => by
    convert ((A.map (.push Sum.inl) ⊔ Y.part (Sum.elim f g)).comap (.push Sum.inr)).isSub
    ext x; simp [e, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq', place_push]⟩
  refine ⟨fun m => e.1 (sup_le (c := Z) (of_le_iff.2 fun x h => e.2 ⟨x, h, by simp⟩) (fun _ => AddSubgroup.mem_sup_right) m), ?_⟩
  rintro ⟨x, a, b⟩
  simpa using add_mem (le_sup_left (b := Y) (le_part_of f A a)) (le_sup_right (a := of f A) b)

theorem mem_of {z} : z ∈ of f A ↔ ∃ x ∈ A, place f x = z := by
  simpa [sub_eq_zero, eq_comm (a := z)] using mem_of_sup (f := f) (A := A) (Y := ⊥) (z := z)

theorem mem_of_top (h : f.Injective) {z} : z ∈ of f (⊤ : Ω.Sub ι) ↔ ∀ i ∉ Set.range f, z i = 0 :=
  mem_of.trans ⟨fun ⟨_, _, e⟩ _ n => e ▸ place_of_notMem n _, fun s => ⟨_, trivial, place_restrict h s⟩⟩

theorem part_of_sup (f : ι → I) (A : Ω.Sub ι) (Y : Ind Ω I) : (of f A ⊔ Y).part f = A ⊔ Y.part f := by
  ext; simp [mem_of_sup, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']

theorem part_of (h : f.Injective) (A : Ω.Sub ι) : (of f A).part f = A := by simpa [part_bot h] using part_of_sup f A ⊥

theorem of_inf_part (f : ι → I) (A : Ω.Sub ι) (X : Ind Ω I) : of f (A ⊓ X.part f) = of f A ⊓ X :=
  SetLike.ext fun z => by simp only [mem_inf, mem_of, Lin.Sub.mem_inf, mem_part]; grind

theorem of_part (f : ι → I) (X : Ind Ω I) : of f (X.part f) = X ⊓ of f ⊤ := by rw [inf_comm, ← of_inf_part, top_inf_eq]
theorem of_inf (h : f.Injective) (A B : Ω.Sub ι) : of f (A ⊓ B) = of f A ⊓ of f B := by rw [← of_inf_part, part_of h]

theorem of_comp (f : κ → I) (g : ι → κ) (A : Ω.Sub ι) : of (f ∘ g) A = of f (A.map (.push g)) :=
  eq_of_forall_ge_iff fun X => by rw [of_le_iff, of_le_iff, part_comp, Lin.Sub.map_le_iff]

theorem of_top (h : f.Surjective) : of f (⊤ : Ω.Sub ι) = ⊤ := top_unique <| le_iff.2 fun F => by
  obtain ⟨g, e⟩ := h.comp_left (Subtype.val : F → I)
  rw [Ind.on, Ind.on, ← of_le_iff, ← e, of_comp]; exact of_mono _ le_top

theorem of_part_comp_le (X : Ind Ω I) (f : κ → I) (g : ι → κ) : of (f ∘ g) (X.part (f ∘ g)) ≤ of f (X.part f) := by
  rw [of_comp]; exact of_mono _ (Lin.Sub.map_le_iff.2 (part_comp ..).le)

theorem monotone_of (X : Ind Ω I) : Monotone fun F : Finset I => of Subtype.val (X.on F) :=
  fun F G l => of_part_comp_le X (Subtype.val : G → I) fun i : F => ⟨i, l i.2⟩

theorem iSup_of (X : Ind Ω I) : ⨆ F : Finset I, of Subtype.val (X.on F) = X :=
  le_antisymm (iSup_le fun _ => of_part_le ..) (le_iff.2 fun F => of_le_iff.1 (le_iSup_of_le F le_rfl))

theorem part_iSup [Nonempty σ] {X : σ → Ind Ω I} (d : Directed (· ≤ ·) X) (f : ι → I) :
    (⨆ a, X a).part f = Flag.lub fun a => (X a).part f := by
  let := Preorder.lift X; have : IsDirectedOrder σ := ⟨d⟩
  have t {ι : Type} [Finite ι] (f : ι → I) := tendsto_lub (Y := fun a => (X a).part f) fun _ _ l => part_mono l f
  obtain ⟨Z, e⟩ := exists_parts (fun f => Flag.lub fun a => (X a).part f) fun f g =>
    tendsto_nhds_unique (t _) (by simpa only [part_comp] using! ((Lin.Sub.continuous_comap (.push g)).tendsto _).comp (t f))
  refine le_antisymm (e f ▸ part_mono (iSup_le fun a => le_iff.2 fun F => ?_) f) (Flag.lub_le fun a => part_mono (le_iSup X a) f)
  exact (Flag.le_lub (fun a => (X a).on F) a).trans (e _).ge

theorem tendsto_part [Preorder σ] [IsDirectedOrder σ] {X : σ → Ind Ω I} (m : Monotone X) (f : ι → I) :
    Tendsto (fun a => (X a).part f) atTop (𝓝 ((⨆ a, X a).part f)) := by
  cases isEmpty_or_nonempty σ
  · exact tendsto_of_isEmpty
  · rw [part_iSup m.directed_le]; exact tendsto_lub fun _ _ l => part_mono (m l) f

theorem tendsto_part_iSup {σ : Sort*} (X : σ → Ind Ω I) (f : ι → I) :
    Tendsto (fun s : Finset (PLift σ) => (s.sup fun a => X a.down).part f) atTop (𝓝 ((⨆ a, X a).part f)) := by
  classical
  rw [← iSup_plift_down, iSup_eq_iSup_finset]; simp only [← Finset.sup_eq_iSup]
  exact tendsto_part (fun _ _ => Finset.sup_mono) f

theorem monotone_of_sup (X Y : Ind Ω I) : Monotone fun F : Finset I => of Subtype.val (X.on F ⊔ Y.on F) := by
  simp only [of_sup]; exact X.monotone_of.sup Y.monotone_of

theorem iSup_of_sup (X Y : Ind Ω I) : ⨆ F : Finset I, of Subtype.val (X.on F ⊔ Y.on F) = X ⊔ Y := by
  simp only [of_sup, iSup_sup_eq, iSup_of]

theorem tendsto_part_sup (X Y : Ind Ω I) (f : ι → I) :
    Tendsto (fun F : Finset I => (of Subtype.val (X.on F ⊔ Y.on F)).part f) atTop (𝓝 ((X ⊔ Y).part f)) :=
  iSup_of_sup X Y ▸ tendsto_part (monotone_of_sup X Y) f

theorem inf_iSup {Y : σ → Ind Ω I} (d : Directed (· ≤ ·) Y) (X : Ind Ω I) : X ⊓ ⨆ a, Y a = ⨆ a, X ⊓ Y a := by
  cases isEmpty_or_nonempty σ; · simp [iSup_of_empty]
  let := Preorder.lift Y; have : IsDirectedOrder σ := ⟨d⟩
  have m : Monotone Y := fun _ _ l => l
  refine ext_on fun F => tendsto_nhds_unique ?_ (tendsto_part (X := fun a => X ⊓ Y a) (monotone_const.inf m) _)
  simpa only [part_inf] using (tendsto_const_nhds (x := X.on F)).inf_nhds (tendsto_part m Subtype.val)

theorem sup_eq_iSup_of (X Y : Ind Ω I) : X ⊔ Y = ⨆ F : Finset I, of Subtype.val (X.on F) ⊔ Y := by rw [← iSup_sup, iSup_of]

theorem directed_sup (X Y : Ind Ω I) : Directed (· ≤ ·) fun F : Finset I => of Subtype.val (X.on F) ⊔ Y :=
  (X.monotone_of.sup monotone_const).directed_le

instance instIsModularLattice : IsModularLattice (Ind Ω I) := ⟨fun {X} Y Z h => by
  rw [sup_eq_iSup_of X Y, inf_comm, inf_iSup (directed_sup X Y)]
  refine iSup_le fun F => le_trans (fun z m => ?_) (sup_le_sup_right (of_part_le (Subtype.val : F → I) X) _)
  simp only [mem_inf, mem_of_sup] at m ⊢
  exact m.2.imp fun x k => ⟨k.1, k.2, sub_mem m.1 (h k.1)⟩⟩

omit [Complete Ω] in
theorem ofReal_excess_part_le_excess (X Y : Ind Ω I) (f : ι → I) : .ofReal (exc (X.part f) (Y.part f)) ≤ X.excess Y := by
  obtain ⟨F, g, rfl⟩ := (eventually_factor f).exists
  rw [part_comp, part_comp]; exact le_iSup_of_le F (ofReal_le_ofReal (excess_comap_le₄ ..))

omit [Complete Ω] in
theorem excess_le {c} (h : ∀ᶠ F in atTop, .ofReal (exc (X.on F) (Y.on F)) ≤ c) : X.excess Y ≤ c := iSup_le fun F => by
  obtain ⟨G, l, g, k⟩ := (h.and (eventually_factor (Subtype.val : F → I))).exists
  rw [Ind.on, Ind.on, ← k, part_comp, part_comp]; exact (ofReal_le_ofReal (excess_comap_le₄ ..)).trans l

omit [Complete Ω] in
@[gcongr] theorem excess_mono {X' Y' : Ind Ω I} (h : X ≤ X') (h' : Y' ≤ Y) : X.excess Y ≤ X'.excess Y' :=
  iSup_mono fun _ => ofReal_le_ofReal (excess_mono₃ (part_mono h _) (part_mono h' _))

omit [Complete Ω] in
theorem excess_eq_zero : X.excess Y = 0 ↔ X ≤ Y := by
  simp only [excess, ENNReal.iSup_eq_zero, ofReal_eq_zero, (exc_nonneg _ _).ge_iff_eq', excess_eq_zero₂, le_iff]

theorem excess_of (f : ι → I) (A : Ω.Sub ι) (Y : Ind Ω I) : (of f A).excess Y = .ofReal (exc A (Y.part f)) := by
  refine le_antisymm (excess_le ?_) (by grw [← ofReal_excess_part_le_excess _ _ f, ← le_part_of])
  filter_upwards [eventually_factor f]; rintro F ⟨g, rfl⟩
  rw [of_comp, Ind.on, part_of Subtype.val_injective, part_comp]
  exact ofReal_le_ofReal ((excess_mono₃ le_rfl ((Lin.Sub.gc _).l_u_le _)).trans (excess_map_le₃ ..))

theorem excess_iSup {X : σ → Ind Ω I} (d : Directed (· ≤ ·) X) (Y) : (⨆ a, X a).excess Y = ⨆ a, (X a).excess Y := by
  cases isEmpty_or_nonempty σ; · simp [iSup_of_empty, excess_eq_zero]
  let := Preorder.lift X; have : IsDirectedOrder σ := ⟨d⟩
  refine le_antisymm (iSup_le fun F => ?_) (iSup_le fun a => excess_mono (le_iSup X a) le_rfl)
  have c : Continuous fun A => ENNReal.ofReal (exc A (Y.on F)) := continuous_ofReal.comp (by fun_prop)
  exact le_of_tendsto' ((c.tendsto _).comp (tendsto_part (X := X) (fun _ _ l => l) _)) fun a => le_iSup_of_le a (ofReal_excess_part_le_excess ..)

theorem isExcess : IsExcess (excess (Ω := Ω) (I := I)) where
  eq_zero := excess_eq_zero
  inf_right X Y := by simp [excess, excess_eq_rank_sub_rank_inf₂]
  sup_left X Y := by
    refine le_antisymm ?_ (excess_mono le_sup_left le_rfl)
    rw [← iSup_of_sup, excess_iSup (monotone_of_sup X Y).directed_le]
    exact iSup_mono fun F => by simp [excess_of, exc]
  add {X Y Z} l l' := by
    have t (X Y : Ind Ω I) : Tendsto (fun F => .ofReal (exc (X.on F) (Y.on F))) atTop (𝓝 (X.excess Y)) :=
      tendsto_atTop_iSup fun F G l => by simpa only [excess_of] using excess_mono (X.monotone_of l) (le_refl Y)
    refine tendsto_nhds_unique (t X Z) (((t X Y).add (t Y Z)).congr fun F => ?_)
    rw [← ofReal_add (by simp) (by simp), excess_of_ge₂ (part_mono l _), excess_of_ge₂ (part_mono l' _), excess_of_ge₂ (part_mono (l'.trans l) _)]; simp
  sSup Y d := by rw [sSup_eq_iSup', excess_iSup d.directed_val, iSup_subtype']
  sInf {s} X d := by
    obtain rfl | n := s.eq_empty_or_nonempty; · simp [excess_eq_zero]
    refine le_antisymm (iSup_le fun F => ?_) (iSup₂_le fun Y m => excess_mono le_rfl (sInf_le m))
    have c : Continuous fun A => ENNReal.ofReal (exc (X.on F) A) := continuous_ofReal.comp (by fun_prop)
    rw [show (sInf s).on F = _ from part_sInf ..]
    refine le_of_tendsto' ((c.tendsto _).comp (Flag.tendsto_finset_inf_glb _)) fun t => ?_
    have := n.to_subtype
    obtain ⟨Y, h⟩ := d.directed_val.finset_le t
    exact le_iSup₂_of_le Y.1 Y.2 (le_iSup_of_le F (ofReal_le_ofReal (excess_mono₃ le_rfl (Finset.le_inf fun Z m => part_mono (h Z m) _))))

theorem excess_eq_ofReal_excess_part (h : X ≤ Y ⊔ of f (X.part f)) : X.excess Y = .ofReal (exc (X.part f) (Y.part f)) := by
  refine le_antisymm ((excess_mono h le_rfl).trans ?_) (ofReal_excess_part_le_excess ..)
  rw [sup_comm, isExcess.sup_left, excess_of]

end Ind
end GaussianFoundations.Lines
