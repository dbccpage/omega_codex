import Gln.GaussianModel.MaassForms.HardSubspace.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Finset
variable {K K' : Lin} {α β : Type*} {X Y Z : K.Sub Unit} {f g : Op K} {v : K.M} {C : Class K}

def el (X : K.Sub Unit) : AddSubgroup K.M := X.group.comap (Pi.constAddMonoidHom Unit K.M)

theorem mem_elements₃ : v ∈ el X ↔ (fun _ => v) ∈ X := .rfl
theorem le_iff_elements_le : X ≤ Y ↔ el X ≤ el Y := ⟨fun h _ m => h m, fun h x m => @h (x ()) m⟩
theorem elements_injective₂ (h : el X = el Y) : X = Y := (le_iff_elements_le.2 h.le).antisymm (le_iff_elements_le.2 h.ge)
@[simp] theorem elements_inf : el (X ⊓ Y) = el X ⊓ el Y := rfl
@[simp] theorem elements_top₂ : el (⊤ : K.Sub Unit) = ⊤ := rfl
@[simp] theorem elements_bot : el (⊥ : K.Sub Unit) = ⊥ := by ext; simp [mem_elements₃, funext_iff]

@[simp] theorem elements_sup : el (X ⊔ Y) = el X ⊔ el Y := by
  refine le_antisymm (fun v h => ?_) (sup_le (le_iff_elements_le.1 le_sup_left) (le_iff_elements_le.1 le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := Lin.Sub.mem_sup.1 (mem_elements₃.1 h)
  exact AddSubgroup.mem_sup.2 ⟨a (), ha, b (), hb, congrFun e ()⟩

theorem el_finsetSup_eq_sup (s : Finset α) (X : α → K.Sub Unit) : el (s.sup X) = s.sup fun a => el (X a) := by
  induction s using Finset.cons_induction <;> simp [*]

def img (f : Op K) (X : K.Sub Unit) : K.Sub Unit := turn f.graph X

@[simp] theorem mem_img : v ∈ el (img f X) ↔ ∃ w ∈ el X, f w = v := by
  simp [mem_elements₃, img, Op.mem_turn_graph, exists_unit_fun, funext_iff]

theorem img_le_iff : img f X ≤ Y ↔ ∀ v ∈ el X, f v ∈ el Y := by rw [le_iff_elements_le]; simp [SetLike.le_def]
theorem el_img_eq_map : el (img f X) = (el X).map (f : K.M →+ K.M) := by ext; simp
@[gcongr] theorem img_mono (h : X ≤ Y) : img f X ≤ img f Y := img_le_iff.2 fun v m => mem_img.2 ⟨v, h m, rfl⟩
@[simp] theorem img_one : img 1 X = X := elements_injective₂ (by ext; simp)
theorem img_mul : img (f * g) X = img f (img g X) := elements_injective₂ (by ext; simp)
theorem img_sup : img f (X ⊔ Y) = img f X ⊔ img f Y := elements_injective₂ (by simp [el_img_eq_map, AddSubgroup.map_sup])
@[simp] theorem img_bot : img f ⊥ = ⊥ := elements_injective₂ (by simp [el_img_eq_map])

theorem img_finsetSup (s : Finset α) (X : α → K.Sub Unit) : img f (s.sup X) = s.sup fun a => img f (X a) := by
  induction s using Finset.cons_induction <;> simp [img_sup, *]

theorem map_img (φ : Hom K K') : φ (img f X) = img (f.map φ) (φ X) := by simp [img]
theorem img_mem (h : C f.graph) (x : C X) : C (img f X) := C.pack (C.packAlong h) (C.left x)

def into (X Y : K.Sub Unit) : AddSubgroup (Op K) where
  carrier := {f | ∀ v ∈ el X, f v ∈ el Y}
  zero_mem' _ _ := zero_mem _
  add_mem' h k v m := add_mem (h v m) (k v m)
  neg_mem' h v m := neg_mem (h v m)

theorem mem_into : f ∈ into X Y ↔ img f X ≤ Y := img_le_iff.symm
theorem mul_mem_into (h : f ∈ into Y Z) (k : g ∈ into X Y) : f * g ∈ into X Z := fun v m => h _ (k v m)

def keeps (X : K.Sub Unit) : Subring (Op K) := { into X X with one_mem' := fun _ h => h, mul_mem' := mul_mem_into }

theorem mem_keeps : f ∈ keeps X ↔ img f X ≤ X := mem_into

def ops (C : Class K) : Subring (Op K) :=
  have mul {f g : Op K} (h : C f.graph) (k : C g.graph) : C (f * g).graph := Op.graph_mul ▸ C.relComp h k
  { carrier := {f | C f.graph}
    one_mem' := show C _ from Op.graph_one ▸ C.relOfMat
    mul_mem' := mul
    add_mem' h k := show C _ from Op.graph_add ▸ C.relComp C.relOfMat (C.relComp (C.relProd h k) C.relOfMat)
    zero_mem' := by
      have : (0 : Op K).graph = relOfMat 0 := rel_ext (by simp [unit_fun_eq])
      exact show C _ from this ▸ C.relOfMat
    neg_mem' {f} h := by
      have : (-1 : Op K).graph = relOfMat (-1) := rel_ext (by simp [unit_fun_eq])
      simpa using mul (f := -1) (this ▸ C.relOfMat) h }

theorem mem_ops : f ∈ ops C ↔ C f.graph := .rfl

variable [Tensor K] [Tensor K']

theorem keeps_of_indep (i : Indep X f.graph) : f ∈ keeps X := fun _ m => Op.apply_mem i (mem_elements₃.1 m)

def act : (Op K)ˣ →* K.Sub Unit ≃o K.Sub Unit :=
  .mk' (fun f => Equiv.toOrderIso ⟨img f, img ↑f⁻¹, fun _ => by simp [← img_mul], fun _ => by simp [← img_mul]⟩
    (fun _ _ => img_mono) fun _ _ => img_mono) fun _ _ => DFunLike.ext _ _ fun _ => img_mul

theorem act_apply (f : (Op K)ˣ) : act f X = img f X := rfl
@[simp] theorem rk_act (f : (Op K)ˣ) (X) : rk (act f X) = rk X := (Op.turnEmb f.isUnit).rk_eq X
@[simp] theorem dist_act (f : (Op K)ˣ) (X Y) : dist (act f X) (act f Y) = dist X Y := (Op.turnEmb f.isUnit).dist_eq X Y

theorem act_eq_iff {f : (Op K)ˣ} : act f X = X ↔ ↑f ∈ keeps X :=
  ⟨fun h => mem_keeps.2 h.le, fun h => eq_of_le_of_rk_le (mem_keeps.1 h) (rk_act f X).ge⟩

variable [Fintype α] (Q : Partition K α) {A B : Set α} {a : α}

open Classical in
def span (A : Set α) : K.Sub Unit := ({a | a ∈ A} : Finset α).sup Q

theorem span_le_iff : span Q A ≤ X ↔ ∀ a ∈ A, Q a ≤ X := by simp [span]
theorem le_span (h : a ∈ A) : Q a ≤ span Q A := (span_le_iff Q).1 le_rfl a h
@[gcongr] theorem span_mono (h : A ⊆ B) : span Q A ≤ span Q B := (span_le_iff Q).2 fun _ m => le_span Q (h m)
theorem span_coe (s : Finset α) : span Q s = s.sup Q := eq_of_forall_ge_iff (by simp [span_le_iff])
@[simp] theorem span_univ : span Q .univ = ⊤ := by rw [← coe_univ, span_coe, Q.sup_eq]
@[simp] theorem span_empty : span Q ∅ = ⊥ := by simp [span]
theorem span_union : span Q (A ∪ B) = span Q A ⊔ span Q B := eq_of_forall_ge_iff (by simp [span_le_iff, or_imp, forall_and])
theorem span_image (φ : Emb K K') : span (Q.image φ) A = φ (span Q A) := (φ.map_finsetSup ..).symm
theorem span_mem (h : Q.In C) : C (span Q A) := C.finsetSup fun a _ => h a

theorem map_eq_span [Fintype β] (f : α → β) (b) : Q.map f b = span Q (f ⁻¹' {b}) := by
  classical exact eq_of_forall_ge_iff (by simp [span_le_iff, Partition.map_apply])

theorem span_map [Fintype β] (f : α → β) (B) : span (Q.map f) B = span Q (f ⁻¹' B) :=
  eq_of_forall_ge_iff (by simp only [span_le_iff, map_eq_span]; aesop)

theorem isCompl_span (A) : IsCompl (span Q A) (span Q Aᶜ) :=
  ⟨Q.disjoint_sup (by simp [Finset.disjoint_left]), codisjoint_iff.2 (by simp [← span_union])⟩

theorem eq_zero_of_mem (h : v ∈ el (span Q A)) (k : v ∈ el (span Q Aᶜ)) : v = 0 := by
  simpa using le_iff_elements_le.1 (isCompl_span Q A).disjoint.le_bot ⟨h, k⟩

def proj (A : Set α) : Op K := (Op.exists_proj (isCompl_span Q A)).choose

theorem proj_eq_iff {w} : proj Q A v = w ↔ w ∈ el (span Q A) ∧ v - w ∈ el (span Q Aᶜ) := by
  obtain ⟨i, r, k⟩ : proj Q A * proj Q A = proj Q A ∧ (proj Q A).range = _ ∧ (proj Q A).ker = _ :=
    (Op.exists_proj (isCompl_span Q A)).choose_spec
  rw [← r, ← k, mem_elements₃, mem_elements₃, Op.mem_range_idem i, Op.mem_ker, map_sub, sub_eq_zero]
  exact ⟨by rintro rfl; simp [Op.idem_apply i], fun h => h.2.trans h.1⟩

theorem proj_apply_mem : proj Q A v ∈ el (span Q A) := ((proj_eq_iff Q).1 rfl).1

theorem proj_apply [Decidable (a ∈ A)] (h : v ∈ el (Q a)) : proj Q A v = if a ∈ A then v else 0 := by
  rw [proj_eq_iff]; split_ifs with m
  · simpa using le_iff_elements_le.1 (le_span Q m) h
  · simpa using le_iff_elements_le.1 (le_span Q (A := Aᶜ) m) h

theorem graph_proj : (proj Q A).graph = (span Q A).comap .snd ⊓ (span Q Aᶜ).comap (.fst - .snd) :=
  rel_ext fun v w => by rw [Op.rel_graph, proj_eq_iff]; simp [Lin.Sub.Rel]; rfl

theorem proj_mem (h : Q.In C) : proj Q A ∈ ops C := by
  rw [mem_ops, graph_proj]; exact C.inf (C.comap (span_mem Q h)) (C.comap (span_mem Q h))

theorem proj_image (φ : Emb K K') : proj (Q.image φ) A = (proj Q A).map φ.toHom :=
  Op.graph_inj.1 (by simp [graph_proj, span_image])

theorem proj_into_image (φ : Emb K K') (h : proj Q A ∈ into X Y) : proj (Q.image φ) A ∈ into (φ X) (φ Y) := by
  rw [mem_into, proj_image, ← map_img]; exact φ.mono (mem_into.1 h)

theorem op_ext (h : ∀ a, ∀ v ∈ el (Q a), f v = g v) : f = g := by
  have : el (univ.sup Q) ≤ (f : K.M →+ K.M).eqLocus g := by rw [el_finsetSup_eq_sup]; exact Finset.sup_le fun a _ => h a
  exact Op.ext fun v => this (by simp [Q.sup_eq])

theorem sum_proj [Fintype β] (f : α → β) : ∑ b, proj Q (f ⁻¹' {b}) = 1 := by
  classical exact op_ext Q fun a v h => by simp [proj_apply Q h]

theorem sum_proj_single : ∑ a, proj Q {a} = 1 := sum_proj Q id

theorem proj_single_mem : proj Q {a} v ∈ el (Q a) := le_iff_elements_le.1 ((span_le_iff Q).2 (by simp)) (proj_apply_mem Q)

def SplitsBy (f : α → β) (X : K.Sub Unit) : Prop := ∀ B, proj Q (f ⁻¹' B) ∈ keeps X

variable {Q} in
theorem SplitsBy.coarse {γ : Type*} {f : α → β} {g : α → γ} (h : SplitsBy Q f X) (e : ∀ a b, f a = f b → g a = g b) :
    SplitsBy Q g X := fun B => by
  convert h (f '' (g ⁻¹' B)) using 2
  exact (Set.subset_preimage_image ..).antisymm fun a ⟨b, m, k⟩ => show g a ∈ B from e _ _ k ▸ m

theorem le_sup_inf_span [Fintype β] {f : α → β} (h : ∀ b, proj Q (f ⁻¹' {b}) ∈ into X Y) :
    X ≤ univ.sup fun b => Y ⊓ span Q (f ⁻¹' {b}) := le_iff_elements_le.2 fun v m => by
  rw [← Op.one_apply (a := v), ← sum_proj Q f, Op.sum_apply]
  exact sum_mem fun b _ => le_iff_elements_le.1 (le_sup (f := fun b => Y ⊓ span Q (f ⁻¹' {b})) (mem_univ b)) ⟨h b v m, proj_apply_mem Q⟩

theorem reflect_apply (s : α → ℤˣ) (h : v ∈ el (Q a)) : (1 - (proj Q (s ⁻¹' {-1}) + proj Q (s ⁻¹' {-1}))) v = (s a : ℤ) • v := by
  classical rcases Int.units_eq_one_or (s a) with e | e <;> simp [proj_apply Q h, e]

def sign : (α → ℤˣ) →* (Op K)ˣ := MonoidHom.toHomUnits
  { toFun s := 1 - (proj Q (s ⁻¹' {-1}) + proj Q (s ⁻¹' {-1}))
    map_one' := op_ext Q fun a v h => by rw [reflect_apply Q _ h]; simp
    map_mul' s t := op_ext Q fun a v h => by
      rw [Op.mul_apply, reflect_apply Q _ h, reflect_apply Q _ h, reflect_apply Q _ (zsmul_mem h _)]; simp [mul_smul] }

theorem coe_sign (s) : (sign Q s).1 = 1 - (proj Q (s ⁻¹' {-1}) + proj Q (s ⁻¹' {-1})) := rfl

theorem sign_mem {R : Subring (Op K)} {s} (h : proj Q (s ⁻¹' {-1}) ∈ R) : (sign Q s).1 ∈ R := sub_mem (one_mem _) (add_mem h h)

variable (K) in
def Halves : Prop := ∀ v : K.M, v + v = 0 → v = 0

theorem Halves.mem {ι : Type} [Finite ι] (h : Halves K) {X : K.Sub ι} {x} (m : x + x ∈ X) : x ∈ X := by
  have i (y : ι → K.M) (e : y + y = 0) : y = 0 := funext fun i => h _ (congrFun e i)
  have : X.map (1 + 1) = X := eq_of_le_of_rk_le (map_le_iff.2 fun y m => by simpa using add_mem m m)
    (rk_map_eq fun y _ e => i y (by simpa using e)).ge
  obtain ⟨y, k, e⟩ := Lin.Sub.mem_map.1 (this.ge m)
  rwa [← sub_eq_zero.1 (i (y - x) (by rw [sub_add_sub_comm, ← e]; simp))]

theorem Halves.proj_mem (h : Halves K) {s} (l : X ≤ Y) (m : act (sign Q s) X ≤ Y) : proj Q (s ⁻¹' {-1}) ∈ into X Y := fun v k => by
  have := sub_mem (le_iff_elements_le.1 l k) (img_le_iff.1 m v k)
  simp only [coe_sign, Op.sub_apply, Op.one_apply, sub_sub_cancel] at this
  exact h.mem this

theorem img_mix {X : α → K.Sub Unit} (o : Q.Off f.graph) (x : ∀ a, Q.Off (X a)) : img f (Q.mix X) = Q.mix fun a => img f (X a) := by
  simp only [img, turn]; rw [Q.mix_pack (Class.packAlong _ o) fun a => Class.left _ (x a), Q.mix_left]

end Maass.HardSubspace₂.Permutations
