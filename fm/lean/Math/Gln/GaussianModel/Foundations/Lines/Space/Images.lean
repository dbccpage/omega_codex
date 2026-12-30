import Gln.GaussianModel.Foundations.Lines.Space.Limits

noncomputable section
namespace GaussianFoundations.Lines.Ind
open Filter Topology ENNReal Function
variable {Ω Ω' Ω'' : Lin} {I J K ι : Type} [Finite ι] {σ : Type*} {X Y : Ind Ω I} {g : I → J}

theorem mapDomain_place (g : I → J) (f : ι → I) (x : ι → Ω.M) : (place f x).mapDomain g = place (g ∘ f) x := by
  have := Fintype.ofFinite ι
  simp [place_apply, Finsupp.mapDomain_finsetSum]

def pull (f : I → J) (Y : Ind Ω J) : Ind Ω I := ⟨Y.group.comap (Finsupp.mapDomain.addMonoidHom f), fun g => by
  convert Y.isSub (f ∘ g) using 1; ext; simp [mapDomain_place]⟩

theorem mem_pull {f : I → J} {Y : Ind Ω J} {z} : z ∈ Y.pull f ↔ z.mapDomain f ∈ Y := .rfl
@[simp] theorem part_pull (g : I → J) (Y : Ind Ω J) (f : ι → I) : (Y.pull g).part f = Y.part (g ∘ f) := by ext; simp [mem_pull, mapDomain_place]
@[simp] theorem pull_id (X : Ind Ω I) : X.pull id = X := ext_on (by simp)
theorem pull_pull (f : I → J) (g : J → K) (Z : Ind Ω K) : (Z.pull g).pull f = Z.pull (g ∘ f) := ext_on (by simp [comp_assoc])
@[gcongr] theorem pull_mono (f : J → I) (h : X ≤ Y) : X.pull f ≤ Y.pull f := fun _ m => h m

variable [Ranked Ω] [Complete Ω] [Ranked Ω'] [Complete Ω'] [Ranked Ω''] [Complete Ω'']

theorem push_le_iff {Y : Ind Ω J} : X.push g ≤ Y ↔ X ≤ Y.pull g := by
  simp only [push, iSup_le_iff, of_le_iff]; simp only [le_iff, part_pull]; rfl

theorem gc_push (g : I → J) : GaloisConnection (push (Ω := Ω) g) (pull g) := fun _ _ => push_le_iff

theorem push_of (g : I → J) (f : ι → I) (A : Ω.Sub ι) : (of f A).push g = of (g ∘ f) A :=
  eq_of_forall_ge_iff (by simp [push_le_iff, of_le_iff])
@[simp] theorem push_id (X : Ind Ω I) : X.push id = X := eq_of_forall_ge_iff (by simp [push_le_iff])
theorem push_push (f : I → J) (g : J → K) (X : Ind Ω I) : (X.push f).push g = X.push (g ∘ f) :=
  eq_of_forall_ge_iff (by simp [push_le_iff, pull_pull])
@[simp] theorem push_bot (g : I → J) : (⊥ : Ind Ω I).push g = ⊥ := (gc_push g).l_bot
theorem push_sup (g : I → J) (X Y : Ind Ω I) : (X ⊔ Y).push g = X.push g ⊔ Y.push g := (gc_push g).l_sup
theorem push_iSup {σ : Sort*} (g : I → J) (X : σ → Ind Ω I) : (⨆ a, X a).push g = ⨆ a, (X a).push g := (gc_push g).l_iSup
@[simp] theorem pull_top (g : I → J) : (⊤ : Ind Ω J).pull g = ⊤ := (gc_push g).u_top
theorem pull_inf (g : I → J) (X Y : Ind Ω J) : (X ⊓ Y).pull g = X.pull g ⊓ Y.pull g := (gc_push g).u_inf
theorem pull_iInf {σ : Sort*} (g : I → J) (X : σ → Ind Ω J) : (⨅ a, X a).pull g = ⨅ a, (X a).pull g := (gc_push g).u_iInf

theorem pull_iSup [Nonempty σ] {X : σ → Ind Ω J} (d : Directed (· ≤ ·) X) (g : I → J) : (⨆ a, X a).pull g = ⨆ a, (X a).pull g :=
  ext_on fun F => by simp [part_iSup d, part_iSup (X := fun a => (X a).pull g) (d.mono_comp (g := pull g) (· ≤ ·) fun _ _ => pull_mono g)]

theorem monotone_push (g : I → J) (X : Ind Ω I) : Monotone fun F : Finset I => of (fun i : F => g i) (X.on F) :=
  fun _ _ l => by simpa only [push_of] using! push_mono g (X.monotone_of l)

theorem push_inf_pull (g : I → J) (X : Ind Ω I) (Y : Ind Ω J) : (X ⊓ Y.pull g).push g = X.push g ⊓ Y := by
  rw [inf_comm _ Y, push, push, inf_iSup (monotone_push g X).directed_le]
  simp only [inf_comm Y, ← of_inf_part, part_inf, part_pull]; rfl

theorem pull_push_sup (g : I → J) (X : Ind Ω I) (Y : Ind Ω J) : (X.push g ⊔ Y).pull g = X ⊔ Y.pull g := by
  rw [push, iSup_sup, pull_iSup (by exact ((monotone_push g X).sup monotone_const).directed_le), sup_eq_iSup_of X]
  exact iSup_congr fun F => SetLike.ext fun z => by simp only [mem_pull, mem_of_sup, Finsupp.mapDomain_sub, mapDomain_place]; rfl

theorem pull_bot (h : g.Injective) : (⊥ : Ind Ω J).pull g = ⊥ :=
  ext_on fun F => by simp [part_bot, h.comp Subtype.val_injective]
theorem pull_push (h : g.Injective) (X : Ind Ω I) : (X.push g).pull g = X := by simpa [pull_bot h] using pull_push_sup g X ⊥
theorem push_inf (h : g.Injective) (X Y : Ind Ω I) : (X ⊓ Y).push g = X.push g ⊓ Y.push g := by rw [← push_inf_pull, pull_push h]

theorem push_top (h : g.Surjective) : (⊤ : Ind Ω I).push g = ⊤ :=
  top_unique <| le_trans (by rw [push_push, (rightInverse_surjInv h).comp_eq_id, push_id]) (push_mono g (le_top (a := push (surjInv h) ⊤)))

theorem push_pull (h : g.Surjective) (Y : Ind Ω J) : (Y.pull g).push g = Y := by simpa [push_top h] using push_inf_pull g ⊤ Y

theorem push_equiv (e : I ≃ J) (X : Ind Ω I) : X.push e = X.pull e.symm := by
  simpa [pull_pull] using push_pull e.surjective (X.pull e.symm)

theorem excess_push (g : I → J) (X : Ind Ω I) (Y : Ind Ω J) : (X.push g).excess Y = X.excess (Y.pull g) := by
  rw [push, excess_iSup (monotone_push g X).directed_le]; simp only [excess_of]; simp only [excess, part_pull]; rfl

theorem excess_pull (h : g.Surjective) (X Y : Ind Ω J) : (X.pull g).excess (Y.pull g) = X.excess Y := by rw [← excess_push, push_pull h]

theorem isCompl_push {g' : K → J} (h : IsCompl (Set.range g) (Set.range g')) : IsCompl ((⊤ : Ind Ω I).push g) ((⊤ : Ind Ω K).push g') := by
  refine .of_le ?_ fun z _ => ?_
  · rw [push.eq_1 g', inf_iSup (monotone_push _ _).directed_le]; refine iSup_le fun G => ?_
    rw [inf_comm, push, inf_iSup (monotone_push _ _).directed_le]; refine iSup_le fun F z m => mem_bot.2 (Finsupp.ext fun i => ?_)
    obtain ⟨⟨x, -, a⟩, y, -, b⟩ := (mem_inf.1 m).imp mem_of.1 mem_of.1
    by_cases k : i ∈ Set.range g
    · exact a ▸ place_of_notMem (fun ⟨_, e⟩ => Set.disjoint_left.1 h.disjoint k ⟨_, e⟩) _
    · exact b ▸ place_of_notMem (fun ⟨_, e⟩ => k ⟨_, e⟩) _
  · refine z.induction_linear (zero_mem _) (fun _ _ => add_mem) fun j x => ?_
    have m {I} (g : I → J) (i) : .single (g i) x ∈ (⊤ : Ind Ω I).push g := by
      simpa [mem_pull] using (gc_push (Ω := Ω) g).le_u_l ⊤ (mem_top (z := .single i x))
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := h.codisjoint.top_le (Set.mem_univ j)
    exacts [le_sup_left (α := Ind Ω J) (m g i), le_sup_right (α := Ind Ω J) (m g' i)]

@[simps! apply] def reindex (e : I ≃ J) : Ind Ω J ≃o Ind Ω I :=
  ⟨⟨pull e, pull e.symm, fun _ => by simp [pull_pull], fun _ => by simp [pull_pull]⟩,
    ⟨fun h => by simpa [pull_pull] using pull_mono e.symm h, pull_mono e⟩⟩

variable (φ : Emb Ω Ω')

section
omit [Complete Ω]

@[simp] theorem part_map (X : Ind Ω I) (f : ι → I) : (X.map φ).part f = φ (X.part f) := by
  obtain ⟨Z, e⟩ := exists_parts (fun f => φ (X.part f)) (by simp [part_comp])
  rw [← e, ← iSup_of Z]; simp only [Ind.on, e]; rfl

@[simp] theorem map_le_map : X.map φ ≤ Y.map φ ↔ X ≤ Y := by simp [le_iff]
@[simp] theorem map_inj : X.map φ = Y.map φ ↔ X = Y := by simp only [le_antisymm_iff, map_le_map]
theorem map_map (ψ : Emb Ω' Ω'') (X : Ind Ω I) : (X.map φ).map ψ = X.map (ψ.comp φ) := ext_on (by simp)
@[simp] theorem map_pull (g : J → I) (X : Ind Ω I) : (X.pull g).map φ = (X.map φ).pull g := ext_on (by simp)
@[simp] theorem excess_map (X Y : Ind Ω I) : (X.map φ).excess (Y.map φ) = X.excess Y := by simp [excess]
end

@[simp] theorem map_id (X : Ind Ω I) : X.map (.id Ω) = X := ext_on (by simp)
@[simp] theorem map_top : (⊤ : Ind Ω I).map φ = ⊤ := ext_on (by simp)
@[simp] theorem map_bot : (⊥ : Ind Ω I).map φ = ⊥ := ext_on (by simp [part_bot])
@[simp] theorem map_inf (X Y : Ind Ω I) : (X ⊓ Y).map φ = X.map φ ⊓ Y.map φ := ext_on (by simp)

@[simp] theorem map_of (f : ι → I) (A : Ω.Sub ι) : (of f A).map φ = of f (φ A) :=
  ext_eventually <| (eventually_factor f).mono <| by rintro F ⟨g, rfl⟩; simp [of_comp, part_of]

@[simp] theorem map_sup (X Y : Ind Ω I) : (X ⊔ Y).map φ = X.map φ ⊔ Y.map φ := ext_on fun F => by
  rw [Ind.on, part_map]
  refine tendsto_nhds_unique ((φ.continuous.tendsto _).comp (tendsto_part_sup ..)) ((tendsto_part_sup ..).congr fun G => ?_)
  rw [comp_apply, ← part_map, map_of]; simp

@[simp] theorem map_iSup {σ : Sort*} (X : σ → Ind Ω I) : (⨆ a, X a).map φ = ⨆ a, (X a).map φ := ext_on fun F => by
  rw [Ind.on, part_map]
  refine tendsto_nhds_unique ((φ.continuous.tendsto _).comp (tendsto_part_iSup ..)) ((tendsto_part_iSup ..).congr fun s => ?_)
  rw [comp_apply, ← part_map, s.apply_sup_eq_sup_comp (map φ) (map_sup φ) (map_bot φ)]; rfl

@[simp] theorem map_iInf {σ : Sort*} (X : σ → Ind Ω I) : (⨅ a, X a).map φ = ⨅ a, (X a).map φ := ext_on fun F => by
  rw [← iInf_plift_down X, ← iInf_plift_down fun a => (X a).map φ]; simp only [part_map, part_iInf]
  exact tendsto_nhds_unique ((φ.continuous.tendsto _).comp (Flag.tendsto_finset_inf_glb _)) ((Flag.tendsto_finset_inf_glb _).congr (by simp))

@[simp] theorem map_push (g : I → J) (X : Ind Ω I) : (X.push g).map φ = (X.map φ).push g := by simp [push]
@[simp] theorem map_cross (X : Ind Ω I) (Y : Ind Ω J) : (X.cross Y).map φ = (X.map φ).cross (Y.map φ) := by simp [cross, Lin.Sub.tens]

end GaussianFoundations.Lines.Ind
