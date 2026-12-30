import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.DualForms
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.ExactComplexes
import Gln.GaussianModel.RationalPoints.Elliptic.Point

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Matrix Variety
variable {k : Type} [Field k] [Ground k] {X ι α V : Type} [Variety k X] [AddCommGroup V] [Module k V] [Fintype ι] [Fintype α] {a d : Idx X →₀ ℕ}
  {A : X → Matrix ι α k}

def restrict (R : PrePoint X V) : Mod X (Dual X V) where
  N d := { carrier := {φ | ∀ ⦃ι : Type⦄ [Finite ι] ⦃E : X → Submodule k (ι → k)⦄ ⦃u : ι → X → k⦄, Subbundle E → (∀ i, IsForm d (u i)) →
             (∀ p, (u · p) ∈ E p) → (fun i => φ (u i)) ∈ R E}
           zero_mem' _ _ _ _ _ _ _ := zero_mem (R _)
           add_mem' h h' _ _ E _ b f m := (R E).add_mem (h b f m) (h' b f m)
           neg_mem' h _ _ E _ b f m := (R E).neg_mem (h b f m) }
  Z := null V
  smulN {_ _ g _} hg h _ _ E u b f m := h (u := fun i => g * u i) b (fun i => (hg.mul (f i)).cast (add_comm ..)) fun p => (E p).smul_mem (g p) (m p)
  smulZ := smul_null

variable {R : PrePoint X V}

theorem mem_restrict {φ} : φ ∈ (restrict R).N d ↔ (fun l => φ (bas d l)) ∈ R (full d) := by
  refine ⟨fun h => h (subbundle_full d) isForm_bas fun p => Submodule.mem_span_singleton_self _, fun h ι _ E u b f m => ?_⟩
  choose c e using fun i => exists_coeff (f i)
  obtain rfl := funext e
  convert R.maps (.of c) (subbundle_full d) b (fun p v h => ?_) h
  · simp [act_apply]
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 h
    rw [act_smul]; exact (E p).smul_mem _ (by simpa [act_eq] using m p)

theorem table_mem {E : X → Submodule k (ι → k)} (b : Subbundle E) {φ} :
    table d φ ∈ R (fun p => tensor (full d p) (E p)) ↔ (∀ i, φ i ∈ (restrict R).N d) ∧ ∀ f, IsForm d f → (φ · f) ∈ R E := by
  rw [R.tensor_eq (subbundle_full d) b, forall_forms]; simp [mem_restrict, table]

theorem table_mem_top {φ : ι → Dual X V} : table d φ ∈ R (fun p => tensor (full d p) ⊤) ↔ ∀ i, φ i ∈ (restrict R).N d :=
  (table_mem (.const ⊤)).trans <| and_iff_left_of_imp fun h => forall_forms.2 fun l => R.mem_top.2 fun i => R.mem_base (mem_restrict.1 (h i)) l

theorem apply_mem_base {φ f} (h : φ ∈ (restrict R).N d) (hf : IsForm d f) : φ f ∈ R.base :=
  R.mem_base (h (u := fun _ : Unit => f) (.const ⊤) (fun _ => hf) (by simp)) ()

theorem mem_restrict_zero {φ : Dual X V} (h : φ 1 ∈ R.base) : φ ∈ (restrict R).N 0 := fun ι _ E u b f m => by
  choose c e using fun i => exists_const (f i)
  obtain rfl := funext e
  simpa [act_eq] using R.maps (.of fun i (_ : Unit) => c i) (.const ⊤) b (fun p v _ => by convert (E p).smul_mem (v ()) (m p); ext; simp [act_apply, mul_comm])
    (R.mem_top.2 fun _ => h)

omit [Ground k] [Fintype ι] in
theorem table_kernel {g : Matrix (Bas d × ι) (Bas (d + a) × α) k} (hg : ∀ φ : α → Dual X k, act g (table (d + a) φ) = table d (matrixAction₂ A φ))
    {E : X → Submodule k (α → k)} (e : ∀ p v, v ∈ E p ↔ A p *ᵥ v = 0) (p v) :
    v ∈ tensor (full (d + a) p) (E p) ↔ v ∈ tensor (full (d + a) p) ⊤ ∧ act g v = 0 := by
  simp only [mem_tensor_full, e]
  constructor
  · rintro ⟨w, z, rfl⟩; exact ⟨⟨w, trivial, rfl⟩, by rwa [hg, matrixAction_atPoint, table_atPoint]⟩
  · rintro ⟨⟨w, -, rfl⟩, z⟩; exact ⟨w, by rwa [hg, matrixAction_atPoint, table_atPoint] at z, rfl⟩

theorem matrixAction_mem_null_iff (h : Deg A a) {E} (b : Subbundle E) (e : ∀ p v, v ∈ E p ↔ A p *ᵥ v = 0) {φ : α → _} (m : ∀ i, φ i ∈ (restrict R).N (d + a)) :
    (∀ i, matrixAction₂ A φ i ∈ null V d) ↔ ∀ f, IsForm (d + a) f → (φ · f) ∈ R E := by
  obtain ⟨g, hg⟩ := h.exists_matrix d
  have := R.mem_ker (x := table (d + a) φ) g ((subbundle_full _).tensor (.const ⊤)) ((subbundle_full _).tensor b) (table_kernel hg e)
  simpa [table_mem b, table_mem_top, m, hg, table_eq_zero] using this.symm

def Onto {ι κ : Type} [Finite ι] [Finite κ] (R : PrePoint X V) (K E : X → Submodule k (ι → k)) (F : X → Submodule k (κ → k)) : Prop :=
  ∀ f, Subbundle E → Subbundle F → (∀ p, (E p).map (actₗ k f) = F p) → (∀ p v, v ∈ K p ↔ v ∈ E p ∧ act f v = 0) → ∀ y ∈ R F, ∃ x ∈ R E, act f x = y

theorem Onto.exists_sub_matrixAction_mem_null {K : X → Submodule k (α → k)} {E : X → Submodule k (ι → k)}
    (o : Onto R (fun p => tensor (full (d + a) p) (K p)) (fun p => tensor (full (d + a) p) ⊤) fun p => tensor (full d p) (E p))
    (h : Deg A a) (b : Subbundle E) (z : ∀ p v, v ∈ K p ↔ A p *ᵥ v = 0) (e : ∀ p v, v ∈ E p ↔ ∃ w, A p *ᵥ w = v) {φ : ι → _}
    (m : ∀ i, φ i ∈ (restrict R).N d) (l : ∀ f, IsForm d f → (φ · f) ∈ R E) :
    ∃ ψ : α → _, (∀ j, ψ j ∈ (restrict R).N (d + a)) ∧ ∀ i, φ i - matrixAction₂ A ψ i ∈ null V d := by
  obtain ⟨g, hg⟩ := h.exists_matrix d
  obtain ⟨x, hx, q⟩ := o g ((subbundle_full _).tensor (.const ⊤)) ((subbundle_full _).tensor b)
    (fun p => by ext; simp [mem_tensor_full, -mem_tensor, e, hg, matrixAction_atPoint]) (table_kernel hg z) _ ((table_mem b).2 ⟨m, l⟩)
  obtain ⟨ψ, rfl⟩ := table_surjective x
  exact ⟨ψ, table_mem_top.1 hx, fun i => mem_null_bas.2 fun l => sub_eq_zero.2 (congrFun (q.symm.trans (hg ψ)) (l, i))⟩

theorem exists_sub_matrixAction_mem_null_point (P : VPoint X V) (h : Deg A a) {E} (b : Subbundle E) (e : ∀ p v, v ∈ E p ↔ ∃ w, A p *ᵥ w = v) {φ : ι → _}
    (m : ∀ i, φ i ∈ (restrict P.toPrePoint).N d) (l : ∀ f, IsForm d f → (φ · f) ∈ P E) :
    ∃ ψ : α → _, (∀ j, ψ j ∈ (restrict P.toPrePoint).N (d + a)) ∧ ∀ i, φ i - matrixAction₂ A ψ i ∈ null V d :=
  Onto.exists_sub_matrixAction_mem_null (K := fun p => (A p).mulVecLin.ker) (fun f a b e _ _ => P.onto f a b e) h b (fun _ _ => .rfl) e m l

omit [Ground k] in
theorem mem_pencil {p : M k} {v} : v ∈ pencil p ↔ pen p 1 * v 0 - pen p 0 * v 1 = 0 := by
  have n : pen p 0 = 1 ∨ pen p 1 = 1 := by simpa using exists_pencil_eq_one p
  simp [pencil, Submodule.mem_span_singleton, funext_iff]
  exact ⟨by grind, fun h => n.elim (fun _ => ⟨v 0, by grind⟩) fun _ => ⟨v 1, by grind⟩⟩

theorem exact_of_onto
    (o : ∀ d j, Onto R (fun p => tensor (κ := Unit) (full (d + .single j 1) p) ⊥) (fun p => tensor (full _ p) ⊤) fun p => tensor (full d p) (pencil (proj p j)))
    (o' : ∀ d j, Onto R (fun p => tensor (full (d + .single j 1) p) (pencil (proj p j))) (fun p => tensor (full _ p) ⊤) fun p => tensor (κ := Unit) (full d p) ⊤) :
    (restrict R).Exact := fun j => by
  have n (p : X) : pen (proj p j) 0 = 1 ∨ pen (proj p j) 1 = 1 := by simpa using exists_pencil_eq_one (proj p j)
  have hA : Deg (fun p : X => .of fun a (_ : Unit) => pen (proj p j) a) (.single j 1) := fun a _ => .pen j a
  let B (p : X) : Matrix Unit (Fin 2) k := .of fun _ => ![pen (proj p j) 1, -pen (proj p j) 0]
  have hB : Deg B (.single j 1) := fun _ => Fin.forall_fin_two.2 ⟨.pen j 1, (IsForm.pen j 0).neg⟩
  have eB (φ : _ → Dual X V) i : matrixAction₂ B φ i = (fun p : X => pen (proj p j) 1) • φ 0 - (fun p : X => pen (proj p j) 0) • φ 1 := by
    rw [matrixAction_apply, Fin.sum_univ_two, sub_eq_add_neg, ← neg_smul]; rfl
  have zA (p : X) v : v ∈ (⊥ : Submodule k _) ↔ (.of fun a (_ : Unit) => pen (proj p j) a) *ᵥ v = 0 := by
    simp [funext_iff, mulVec, dotProduct, Unique.forall_iff]; grind
  have zB (p : X) v : v ∈ pencil (proj p j) ↔ B p *ᵥ v = 0 := by simp [mem_pencil, funext_iff, mulVec, dotProduct, B, sub_eq_add_neg]
  refine ⟨.pen j 0, .pen j 1, fun d u m s t => ?_, fun d a b ha hb z => ?_, fun d v m => ?_⟩
  · have := (matrixAction_mem_null_iff hA (.const ⊥) zA fun _ => m).1
      (by simpa [matrixAction_apply] using ⟨s, t⟩)
    exact mem_null.2 (by simpa [funext_iff] using this)
  · have m : ∀ i, ![a, b] i ∈ (restrict R).N _ := Fin.forall_fin_two.2 ⟨ha, hb⟩
    have h := (Morphism.proj (X := X) j).pull .pencil
    obtain ⟨u, hu, e⟩ := (o _ j).exists_sub_matrixAction_mem_null hA h zA (fun p v => by
        simp [pencil, Submodule.mem_span_singleton, funext_iff, mulVec, dotProduct, mul_comm, (Equiv.funUnique Unit k).exists_congr_left]) m <|
      (matrixAction_mem_null_iff hB h zB m).1 fun i => eB _ i ▸ z
    simp [matrixAction_apply] at e
    exact ⟨u (), hu (), e⟩
  · obtain ⟨u, hu, e⟩ := (o' _ j).exists_sub_matrixAction_mem_null hB (.const ⊤) zB (fun p v => by
        simp [funext_iff, mulVec, dotProduct, B]
        exact (n p).elim (fun e => ⟨![0, -v ()], by simp [e]⟩) fun e => ⟨![v (), 0], by simp [e]⟩) (fun _ => m)
      fun f h => R.mem_top.2 fun _ => apply_mem_base m h
    exact ⟨u 0, hu 0, u 1, hu 1, eB u () ▸ e ()⟩

theorem exact_restrict (P : VPoint X V) : (restrict P.toPrePoint).Exact :=
  exact_of_onto (fun _ _ f a b e _ _ => P.onto f a b e) fun _ _ f a b e _ _ => P.onto f a b e

end GaussianFoundations.Points.Pencils
