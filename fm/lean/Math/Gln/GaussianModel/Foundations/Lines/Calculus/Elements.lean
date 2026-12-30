import Gln.GaussianModel.Foundations.Lines.Calculus.Support

noncomputable section
namespace GaussianFoundations.Lines
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {ι : Sort*} {X Y Z C K C' K' : L}
include Λ

variable (L) in
def ElementGroup : Type := (Legs.elements (L := L)).choose

instance : AddCommGroup (ElementGroup L) := (Legs.elements (L := L)).choose_spec.choose

theorem exists_injective_latticeHom_addSubgroup : ∃ e : BoundedLatticeHom L (AddSubgroup (ElementGroup L)), Function.Injective e :=
  (Legs.elements (L := L)).choose_spec.choose_spec

@[irreducible] def elts : BoundedLatticeHom L (AddSubgroup (ElementGroup L)) := exists_injective_latticeHom_addSubgroup.choose

theorem elements_injective₃ : Function.Injective (elts (L := L)) := by unfold elts; exact exists_injective_latticeHom_addSubgroup.choose_spec

instance (priority := 50) Legs.setLike : SetLike L (ElementGroup L) := ⟨fun X => elts X, SetLike.coe_injective.comp elements_injective₃⟩

instance (priority := 50) Legs.addSubgroupClass : AddSubgroupClass L (ElementGroup L) where
  add_mem {X} := (elts X).add_mem
  zero_mem X := (elts X).zero_mem
  neg_mem {X} := (elts X).neg_mem

instance (priority := 50) Legs.isConcreteLE : IsConcreteLE L (ElementGroup L) := ⟨fun {X Y} => by
  have : elts X ≤ elts Y ↔ X ≤ Y := by rw [← inf_eq_left, ← map_inf, elements_injective₃.eq_iff, inf_eq_left]
  first | exact this | exact this.symm⟩

variable {x y : ElementGroup L}

theorem le_of_mem (h : ∀ x : ElementGroup L, x ∈ X → x ∈ Y) : X ≤ Y := SetLike.le_def.2 h
theorem mem_of_le (h : X ≤ Y) (m : x ∈ X) : x ∈ Y := SetLike.le_def.1 h m
theorem mem_elements₅ : x ∈ elts X ↔ x ∈ X := .rfl
@[simp] theorem mem_top : x ∈ (⊤ : L) := by simp [← mem_elements₅]
@[simp] theorem mem_bot : x ∈ (⊥ : L) ↔ x = 0 := by simp [← mem_elements₅]
@[simp] theorem mem_inf : x ∈ X ⊓ Y ↔ x ∈ X ∧ x ∈ Y := by simp [← mem_elements₅]
theorem mem_sup : x ∈ X ⊔ Y ↔ ∃ y ∈ X, ∃ z ∈ Y, y + z = x := by simp [← mem_elements₅, AddSubgroup.mem_sup]
theorem mem_sup_left (h : x ∈ X) : x ∈ X ⊔ Y := mem_of_le le_sup_left h
theorem mem_sup_right (h : x ∈ Y) : x ∈ X ⊔ Y := mem_of_le le_sup_right h
theorem add_mem_sup (h : x ∈ X) (k : y ∈ Y) : x + y ∈ X ⊔ Y := add_mem (mem_sup_left h) (mem_sup_right k)
theorem mem_sup_iff_sub : x ∈ X ⊔ Y ↔ ∃ y ∈ X, x - y ∈ Y := by simp [mem_sup, ← eq_sub_iff_add_eq']
theorem eq_zero_of_mem (h : Disjoint X Y) (a : x ∈ X) (b : x ∈ Y) : x = 0 := mem_bot.1 (mem_of_le h.le_bot (mem_inf.2 ⟨a, b⟩))
theorem disjoint_of_mem (h : ∀ x : ElementGroup L, x ∈ X → x ∈ Y → x = 0) : Disjoint X Y :=
  disjoint_iff_inf_le.2 (le_of_mem (by simpa using h))

instance (priority := 50) Legs.isModularLattice : IsModularLattice L := ⟨fun {X} Y Z h => le_of_mem fun w m => by
  obtain ⟨m, n⟩ := mem_inf.1 m
  obtain ⟨x, a, b⟩ := mem_sup_iff_sub.1 m
  exact mem_sup_iff_sub.2 ⟨x, a, mem_inf.2 ⟨b, sub_mem n (mem_of_le h a)⟩⟩⟩

theorem exists_projection_of_isCompl (h : IsCompl C K) : ∃ f : ElementGroup L →+ ElementGroup L, ∀ x y, f x = y ↔ y ∈ C ∧ x - y ∈ K := by
  choose f a b using fun x : ElementGroup L => mem_sup_iff_sub.1 (show x ∈ C ⊔ K by simp [h.sup_eq_top])
  have k x y : f x = y ↔ y ∈ C ∧ x - y ∈ K := ⟨fun e => e ▸ ⟨a x, b x⟩, fun m =>
    sub_eq_zero.1 (eq_zero_of_mem h.disjoint (sub_mem (a x) m.1) (by simpa using sub_mem m.2 (b x)))⟩
  exact ⟨.mk' f fun x y => (k _ _).2 ⟨add_mem (a x) (a y), add_sub_add_comm x y _ _ ▸ add_mem (b x) (b y)⟩, k⟩

def pr (h : IsCompl C K) : ElementGroup L →+ ElementGroup L := (exists_projection_of_isCompl h).choose

theorem proj_eq_iff₂ (h : IsCompl C K) : pr h x = y ↔ y ∈ C ∧ x - y ∈ K := (exists_projection_of_isCompl h).choose_spec x y
@[simp] theorem proj_mem₂ (h : IsCompl C K) (x) : pr h x ∈ C := ((proj_eq_iff₂ h).1 rfl).1
@[simp] theorem sub_proj_mem₂ (h : IsCompl C K) (x) : x - pr h x ∈ K := ((proj_eq_iff₂ h).1 rfl).2
@[simp] theorem proj_eq_self₂ (h : IsCompl C K) : pr h x = x ↔ x ∈ C := by simp [proj_eq_iff₂]
@[simp] theorem proj_eq_zero₂ (h : IsCompl C K) : pr h x = 0 ↔ x ∈ K := by simp [proj_eq_iff₂]
theorem proj_symm (h : IsCompl C K) (x) : pr h.symm x = x - pr h x := by simp [proj_eq_iff₂]

theorem mem_proj' : y ∈ proj C K X ↔ y ∈ C ∧ ∃ x ∈ X, x - y ∈ K := by
  simp only [proj, mem_inf, mem_sup_iff_sub, sub_mem_comm_iff (a := y), and_comm (a := y ∈ C)]
theorem mem_proj (h : IsCompl C K) : y ∈ proj C K X ↔ ∃ x ∈ X, pr h x = y := by simp only [mem_proj', proj_eq_iff₂]; tauto
theorem projection_mem_proj (h : IsCompl C K) (m : x ∈ X) : pr h x ∈ proj C K X := (mem_proj h).2 ⟨x, m, rfl⟩
theorem proj_le_iff_mem (h : IsCompl C K) : proj C K X ≤ Z ↔ ∀ x ∈ X, pr h x ∈ Z := by simp [SetLike.le_def, mem_proj h]

omit Λ [Legs Λ L] in
theorem proj_le : proj C K X ≤ C := inf_le_right
omit Λ [Legs Λ L] in
theorem proj_le_sup : proj C K X ≤ X ⊔ K := inf_le_left
omit Λ [Legs Λ L] in
@[gcongr] theorem proj_mono (h : X ≤ Y) : proj C K X ≤ proj C K Y := by unfold proj; gcongr

theorem proj_sup_ker' (h : X ≤ C ⊔ K) : proj C K X ⊔ K = X ⊔ K := by
  rw [proj, inf_sup_assoc_of_le _ le_sup_right, inf_eq_left.2 (sup_le h le_sup_right)]
theorem proj_sup_ker (h : IsCompl C K) : proj C K X ⊔ K = X ⊔ K := proj_sup_ker' (by simp [h.sup_eq_top])
theorem le_proj_sup (h : IsCompl C K) : X ≤ proj C K X ⊔ K := le_sup_left.trans (proj_sup_ker h).ge
theorem proj_of_le (h : Disjoint C K) (l : X ≤ C) : proj C K X = X := by
  rw [proj, sup_inf_assoc_of_le _ l, h.symm.eq_bot, sup_bot_eq]

theorem proj_le_iff (h : IsCompl C K) : proj C K X ≤ Z ↔ X ≤ Z ⊓ C ⊔ K :=
  ⟨fun l => (le_proj_sup h).trans (sup_le_sup_right (le_inf l proj_le) _), fun l =>
    (inf_le_inf_right C (sup_le l le_sup_right)).trans ((proj_of_le h.disjoint inf_le_right).trans_le inf_le_left)⟩
theorem proj_gc (h : IsCompl C K) : GaloisConnection (proj C K) (· ⊓ C ⊔ K) := fun _ _ => proj_le_iff h
theorem proj_eq_bot (h : IsCompl C K) : proj C K X = ⊥ ↔ X ≤ K := by rw [← le_bot_iff, proj_le_iff h]; simp
theorem proj_sup (h : IsCompl C K) : proj C K (X ⊔ Y) = proj C K X ⊔ proj C K Y := (proj_gc h).l_sup
theorem proj_iSup (h : IsCompl C K) (X : ι → L) : proj C K (⨆ n, X n) = ⨆ n, proj C K (X n) := (proj_gc h).l_iSup
theorem le_proj_sup_proj (h : IsCompl C K) : X ≤ proj C K X ⊔ proj K C X := le_of_mem fun x m =>
  mem_sup_iff_sub.2 ⟨_, projection_mem_proj h m, proj_symm h x ▸ projection_mem_proj h.symm m⟩

theorem proj_le_self_iff (h : IsCompl C K) : proj C K X ≤ X ↔ X ≤ X ⊓ C ⊔ X ⊓ K := by
  rw [proj_le_iff h, inf_comm X K, ← sup_inf_assoc_of_le _ inf_le_left]; simp
omit Λ [Legs Λ L] in
theorem proj_eq_inf (l : proj C K X ≤ X) : proj C K X = X ⊓ C := (le_inf l proj_le).antisymm (inf_le_inf_right _ le_sup_left)

end GaussianFoundations.Lines
