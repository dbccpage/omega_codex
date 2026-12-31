import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Additivity

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms MulOpposite Filter Topology
open scoped ENNReal

variable {K : Lin} [Tensor K] [ValuedField K] {M N : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup N] [Module (Bop K)ᵐᵒᵖ N]
  {α : Type*} {A B C : Submodule (Bop K)ᵐᵒᵖ M}

theorem dim_eq_zero_iff : dim A = 0 ↔ ∀ x ∈ A, ∀ᶠ a in denominators K, op a • x = 0 := by
  induction A using free_induction with
  | free n π =>
    have e (v) : (column v).range ≤ colSpan (LinearMap.ker π) ↔ ∀ᶠ a in denominators K, op a • π v = 0 := by simp [le_colSpan_iff]
    rw [dim_map_free, ENNReal.ofReal_eq_zero, (exc_nonneg ..).ge_iff_eq', excess_eq_zero₂, colSpan_top]
    exact ⟨by rintro h _ ⟨v, -, rfl⟩; exact (e v).1 (le_top.trans h), fun h => le_of_columns fun v _ => (e v).2 (h _ ⟨v, trivial, rfl⟩)⟩
  | sup α B d h => simp only [dim_iSup_of_directed d, ENNReal.iSup_eq_zero, h, Submodule.mem_iSup_of_directed B d, exists_imp]; exact forall_comm

theorem almost_iff_eventually : Almost A B ↔ ∀ x ∈ A, ∀ᶠ a in denominators K, op a • x ∈ B := by
  simp [Almost, dim_eq_zero_iff, ← Submodule.Quotient.mk_smul]

alias ⟨Almost.eventually, Almost.of_eventually⟩ := almost_iff_eventually

theorem Almost.of_rank (h : ∀ x ∈ A, ∀ r < 1, ∃ e : Bop K, r < e.rank ∧ op e • x ∈ B) : Almost A B := .of_eventually fun x m =>
  denominators.of_rank fun r l => (h x m r l).imp fun e k => ⟨k.1, fun a => by rw [op_mul, mul_smul]; exact B.smul_mem _ k.2⟩

theorem almost_iff : Almost A B ↔ ∀ x ∈ A, ∀ r < 1, ∃ e : Bop K, e * e = e ∧ Divisible 0 (Bop.val e) ∧ r < e.rank ∧ op e • x ∈ B :=
  ⟨fun h x m _ => denominators.exists_proj (h.eventually x m), fun h => .of_rank fun x m r l => (h x m r l).imp fun _ k => k.2.2⟩

def fullHull (B : Submodule (Bop K)ᵐᵒᵖ M) : Submodule (Bop K)ᵐᵒᵖ M where
  carrier := {x | ∀ᶠ a in denominators K, op a • x ∈ B}
  zero_mem' := by simp
  add_mem' a b := by simp only [Set.mem_ofPred_eq, smul_add] at *; filter_upwards [a, b] with _ using add_mem
  smul_mem' c _ h := (denominators.mul_left h c.unop).mono fun _ h => by rwa [op_mul, mul_smul] at h

theorem almost_iff_le : Almost A B ↔ A ≤ fullHull B := almost_iff_eventually

theorem Almost.of_le (h : A ≤ B) : Almost A B := .of_eventually fun _ m => .of_forall fun _ => B.smul_mem _ (h m)

theorem Almost.trans (h : Almost A B) (k : Almost B C) : Almost A C := .of_eventually fun x m =>
  denominators.join ((h.eventually x m).mono fun _ m => by simpa only [op_mul, mul_smul] using k.eventually _ m)

theorem Almost.inf (h : Almost A B) (k : Almost A C) : Almost A (B ⊓ C) := .of_eventually fun x m => (h.eventually x m).and (k.eventually x m)

theorem Almost.sup (h : Almost A C) (k : Almost B C) : Almost (A ⊔ B) C := by simp_all [almost_iff_le]

theorem Almost.iSup {ι : Sort*} {A : ι → Submodule (Bop K)ᵐᵒᵖ M} (h : ∀ a, Almost (A a) B) : Almost (⨆ a, A a) B := by simp_all [almost_iff_le]

theorem Almost.map (h : Almost A B) (f : M →ₗ[(Bop K)ᵐᵒᵖ] N) : Almost (A.map f) (B.map f) :=
  .of_eventually fun _ ⟨x, m, e⟩ => (h.eventually x m).mono fun _ m => ⟨_, m, by simp [e]⟩

theorem Almost.comap (h : Almost A B) (f : N →ₗ[(Bop K)ᵐᵒᵖ] M) : Almost (A.comap f) (B.comap f) :=
  .of_eventually fun x m => by simpa using h.eventually _ m

theorem Almost.dim_le (h : Almost A B) : dim A ≤ dim B := by rw [← dim_quot_add A B, h, zero_add]; exact dim_mono inf_le_right

theorem Almost.of_dim_le (f : dim A ≠ ⊤) (h : dim A ≤ dim (A ⊓ B)) : Almost A B :=
  le_zero_iff.1 (ENNReal.le_of_add_le_add_right (dim_ne_top_of_le f (inf_le_left (b := B))) (by rwa [dim_quot_add, zero_add]))

theorem full_fullHull (B : Submodule (Bop K)ᵐᵒᵖ M) : Full (fullHull B) := fun _ h => almost_iff_le.1 (h.trans (almost_iff_le.2 le_rfl))

theorem Full.mem (h : Full B) {x} (m : ∀ᶠ a in denominators K, op a • x ∈ B) : x ∈ B := h (almost_iff_le.2 le_rfl) m

@[simp] theorem Full.top : Full (⊤ : Submodule (Bop K)ᵐᵒᵖ M) := fun _ _ => le_top

theorem Full.inf (a : Full A) (b : Full B) : Full (A ⊓ B) := fun _ h => le_inf (a (h.trans (.of_le inf_le_left))) (b (h.trans (.of_le inf_le_right)))

theorem Full.iInf {ι : Sort*} {A : ι → Submodule (Bop K)ᵐᵒᵖ M} (h : ∀ a, Full (A a)) : Full (⨅ a, A a) :=
  fun _ k => le_iInf fun a => h a (k.trans (.of_le (iInf_le A a)))

theorem Full.comap (h : Full A) (f : N →ₗ[(Bop K)ᵐᵒᵖ] M) : Full (A.comap f) :=
  fun _ k => Submodule.map_le_iff_le_comap.1 (h ((k.map f).trans (.of_le (Submodule.map_comap_le ..))))

theorem Full.ker_op (f : M →ₗ[(Bop K)ᵐᵒᵖ] Bop K) : Full (LinearMap.ker f) := by
  refine Full.comap (A := ⊥) (fun I h b m => Bop.ext (Lin.Map.ext fun x => ?_)) f
  have := denominators.range_le (f := Bop.val b) (Y := ⊥) ((h.eventually b m).mono fun a (e : b * a = 0) => by
    rw [← Lin.Map.mul_eq_comp, ← map_mul, e]; simp [Lin.Map.range])
  simpa using this (Lin.Map.mem_image.2 ⟨x, Lin.Sub.mem_top, rfl⟩)

theorem Full.le_of_dim_le (h : Full B) (f : dim A ≠ ⊤) (l : dim A ≤ dim (A ⊓ B)) : A ≤ B := h (.of_dim_le f l)

theorem colSpan_iInf {ι : Type} [Finite ι] {α : Sort*} {A : α → Submodule (Bop K)ᵐᵒᵖ (ι → Bop K)} (h : ∀ a, Full (A a)) :
    colSpan (⨅ a, A a) = ⨅ a, colSpan (A a) := (le_iInf fun a => colSpan_mono (iInf_le A a)).antisymm <| le_of_columns fun _ l =>
  le_colSpan ((Submodule.mem_iInf _).2 fun a => (h a).mem (le_colSpan_iff.1 (le_iInf_iff.1 l a)))

theorem dim_quot_anti (A : Submodule (Bop K)ᵐᵒᵖ M) (h : B ≤ C) : dim (A.map C.mkQ) ≤ dim (A.map B.mkQ) :=
  dim_map_le_dim_map fun x _ => by simpa using @h x

theorem dim_quot_iInf [Nonempty α] (A : Submodule (Bop K)ᵐᵒᵖ M) {B : α → Submodule (Bop K)ᵐᵒᵖ M} (h : ∀ a, Full (B a)) (d : Directed (· ≥ ·) B) :
    dim (A.map (⨅ a, B a).mkQ) = ⨆ a, dim (A.map (B a).mkQ) := by
  refine le_antisymm ?_ (iSup_le fun a => dim_quot_anti A (iInf_le B a))
  induction A using free_induction with
  | free n π =>
    simp only [← Submodule.map_comp, dim_map_free, LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [Submodule.comap_iInf, colSpan_iInf fun a => (h a).comap π]
    exact iInf_of_directed (p := fun X => ENNReal.ofReal (exc _ X) ≤ _) (X := fun a => colSpan ((B a).comap π))
      (fun a b => (d a b).imp fun _ l => ⟨colSpan_mono (Submodule.comap_mono l.1), colSpan_mono (Submodule.comap_mono l.2)⟩)
      (isClosed_le (ENNReal.continuous_ofReal.comp (by fun_prop)) continuous_const) fun a => le_iSup_of_le a le_rfl
  | sup β A e k =>
    rw [Submodule.map_iSup, dim_iSup_map e]
    exact iSup_le fun b => (k b).trans (iSup_mono fun a => dim_mono (Submodule.map_mono (le_iSup A b)))

theorem dim_inf_iInf_of_directed [Nonempty α] (f : dim A ≠ ⊤) {B : α → Submodule (Bop K)ᵐᵒᵖ M} (h : ∀ a, Full (B a)) (d : Directed (· ≥ ·) B) :
    dim (A ⊓ ⨅ a, B a) = ⨅ a, dim (A ⊓ B a) := by
  have e (B) : dim (A ⊓ B) = dim A - dim (A.map B.mkQ) := ENNReal.eq_sub_of_add_eq' f ((add_comm ..).trans (dim_quot_add A B))
  simp only [e, dim_quot_iInf A h d, ENNReal.sub_iSup f]

theorem dim_inf_iInf (f : dim A ≠ ⊤) {B : α → Submodule (Bop K)ᵐᵒᵖ M} (h : ∀ a, Full (B a)) :
    dim (A ⊓ ⨅ a, B a) = ⨅ s : Finset α, dim (A ⊓ ⨅ a ∈ s, B a) := by
  rw [iInf_eq_iInf_finset B]
  exact dim_inf_iInf_of_directed f (fun _ => .iInf fun a => .iInf fun _ => h a) (Antitone.directed_ge fun _ _ l => biInf_mono l)

theorem dim_eq_iSup_map (f : α → M →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (h : ∀ x ∈ A, (∀ a, f a x = 0) → x = 0) :
    dim A = ⨆ s : Finset α, dim (A.map (LinearMap.pi fun a : s => f a)) := by
  refine .trans ?_ (iSup_congr fun s : Finset α => dim_map_ker (LinearMap.pi fun a : s => f a) A)
  rw [← dim_quot_iInf A (fun s => by rw [LinearMap.ker_pi]; exact .iInf fun _ => .ker_op _), dim_map_eq]
  · refine fun x m e => h x m fun a => ?_
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.mem_iInf] at e
    exact congrFun (e {a}) ⟨a, by simp⟩
  · exact Antitone.directed_ge fun (s t : Finset α) l x e => funext fun a => congrFun e ⟨a, Finset.mem_of_subset l a.2⟩

end SteinbergRankThree.Lam
