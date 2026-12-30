import Gln.GaussianModel.Varieties.CycleClasses.KoszulDefect

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology RamanujanBound RamanujanBound.Variety Function CategoryTheory Filter Topology

structure Order (I : Type*) where
  toFun : (I → ℝ) → Prop
  zero : toFun fun _ => 0
  add {f g} : toFun f → toFun g → toFun fun i => f i + g i
  mul {f} {C : ℝ} : 0 ≤ C → toFun f → toFun fun i => C * f i
  le {f g} : toFun g → (∀ i, f i ≤ g i) → toFun f

namespace Order
variable {I J : Type*}

instance : CoeFun (Order I) fun _ => (I → ℝ) → Prop := ⟨toFun⟩

variable (o : Order I) {f N : I → ℝ}

theorem sum (s : Finset J) {f : J → I → ℝ} (h : ∀ j ∈ s, o (f j)) : o fun i => ∑ j ∈ s, f j i := by
  simpa [Finset.sum_fn] using s.sum_induction f o (fun _ _ => o.add) o.zero h

theorem window (s : Finset J) {f : J → I → ℝ} (p : ∀ j i, 0 ≤ f j i) (h : ∀ j ∈ s, o (f j)) : ∃ ε, o ε ∧ ∀ i, ∀ j ∈ s, f j i ≤ ε i :=
  ⟨_, o.sum s h, fun i _ => Finset.single_le_sum (f := (f · i)) fun _ _ => p ..⟩

def times (N : I → ℝ) : Order I where
  toFun f := ∃ g, o g ∧ ∀ i, f i ≤ N i * g i
  zero := ⟨_, o.zero, by simp⟩
  add := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, o.add a c, fun i => by linarith [b i, d i]⟩
  mul p := fun ⟨_, a, b⟩ => ⟨_, o.mul p a, fun i => (mul_le_mul_of_nonneg_left (b i) p).trans_eq (mul_left_comm ..)⟩
  le := fun ⟨_, a, b⟩ l => ⟨_, a, fun i => (l i).trans (b i)⟩

theorem times_iff (p : ∀ i, 0 < N i) : o.times N f ↔ o fun i => f i / N i :=
  ⟨fun ⟨_, a, b⟩ => o.le a fun i => (div_le_iff₀' (p i)).2 (b i), fun h => ⟨_, h, fun i => (mul_div_cancel₀ _ (p i).ne').ge⟩⟩

theorem ext {o o' : Order I} (h : ∀ f, o f ↔ o' f) : o = o' := by cases o; congr; exact funext fun f => propext (h f)

theorem times_times {M : I → ℝ} (p : ∀ i, 0 ≤ N i) : (o.times M).times N = o.times (N * M) := ext fun _ =>
  ⟨fun ⟨_, ⟨g, a, b⟩, c⟩ => ⟨g, a, fun i => (c i).trans ((mul_le_mul_of_nonneg_left (b i) (p i)).trans_eq (mul_assoc ..).symm)⟩,
    fun ⟨g, a, b⟩ => ⟨_, ⟨g, a, fun _ => le_rfl⟩, fun i => (b i).trans_eq (mul_assoc ..)⟩⟩

def bounded (l : Filter I) : Order I where
  toFun f := ∃ C, ∀ᶠ i in l, f i ≤ C
  zero := ⟨0, by simp⟩
  add := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, (a.and b).mono fun _ h => add_le_add h.1 h.2⟩
  mul p := fun ⟨_, a⟩ => ⟨_, a.mono fun _ h => mul_le_mul_of_nonneg_left h p⟩
  le := fun ⟨_, a⟩ l => ⟨_, a.mono fun i => (l i).trans⟩

def null (l : Filter I) : Order I where
  toFun f := ∃ g, Tendsto g l (𝓝 0) ∧ ∀ i, f i ≤ g i
  zero := ⟨_, tendsto_const_nhds, by simp⟩
  add := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, by simpa using a.add c, fun i => add_le_add (b i) (d i)⟩
  mul {_ C} p := fun ⟨_, a, b⟩ => ⟨_, by simpa using a.const_mul C, fun i => mul_le_mul_of_nonneg_left (b i) p⟩
  le := fun ⟨_, a, b⟩ l => ⟨_, a, fun i => (l i).trans (b i)⟩

theorem null_iff {l : Filter I} (p : ∀ i, 0 ≤ f i) : null l f ↔ Tendsto f l (𝓝 0) := ⟨fun ⟨_, a, b⟩ => squeeze_zero p b a, fun h => ⟨_, h, fun _ => le_rfl⟩⟩

end Order

structure Family {k : Type} [Field k] (X : Variety k) (R : Type) [Ring R] [Algebra k R] (I : Type*) where
  obj : I → X.Rep R
  [spaced : ∀ i, Spaced (obj i)]

attribute [instance] Family.spaced

namespace Family
variable {k R σ : Type} {I : Type*} [Field k] [Ring R] [Algebra k R] {X : Variety k} (o : Order I) (x : I → X.System σ)

instance : CoeFun (Family X R I) fun _ => I → X.Rep R := ⟨obj⟩

variable (M : Family X R I)

abbrev twist (j : ℤ) : Family X R I := ⟨fun i => (M i).twist (j • (x i).deg)⟩

abbrev pow (ι : I → Jets.Idx) : Family X R I := ⟨fun i => .pi fun _ : ι i => M i⟩

variable [Norm R] [Neumann R]

def Small : Prop := ∀ᶠ j : ℤ in atTop, o fun i => dim (M i) (j • (x i).deg)

inductive Near : Family X R I → Family X R I → Prop
  | of {A B : Family X R I} (f : ∀ i, A i ⟶ B i) : Small o x ⟨fun i => Rep.ker (f i)⟩ → Small o x ⟨fun i => Rep.coker (f i)⟩ → Near A B
  | symm {A B} : Near A B → Near B A
  | trans {A B C} : Near A B → Near B C → Near A C

def EventuallyRegularSections : Prop := ∀ᶠ j : ℤ in atTop, ∀ i, (M i).Good (j • (x i).deg)

variable {o x M} {A B C : Family X R I}

theorem Small.of_le (h : B.Small o x) (l : ∀ i g, dim (A i) g ≤ dim (B i) g) : A.Small o x := h.mono fun _ h => o.le h fun _ => l ..

theorem Small.of_le_add (a : A.Small o x) (b : B.Small o x) (l : ∀ i g, dim (C i) g ≤ dim (A i) g + dim (B i) g) : C.Small o x :=
  (a.and b).mono fun _ h => o.le (o.add h.1 h.2) fun _ => l ..

theorem small_of_zero (h : ∀ i g, dim (A i) g ≤ 0) : A.Small o x := .of_forall fun _ => o.le o.zero fun _ => h ..

theorem Small.twist (h : M.Small o x) (j : ℤ) : (M.twist x j).Small o x :=
  ((tendsto_atTop_add_const_right _ j tendsto_id).eventually h).mono fun _ h => by simpa [add_smul] using h

theorem Near.of_bijective (f : ∀ i, A i ⟶ B i) (b : ∀ i, Bijective (f i).hom) : Near o x A B :=
  .of f (small_of_zero fun i g => by rw [dim_ker, linearMapRealRank_of_injective (Rep.part_injective (b i).1 g), dim, sub_self])
    (small_of_zero fun i g => by rw [dim_coker, linearMapRealRank_of_surjective (Rep.part_surjective (b i).2 g), dim, sub_self])

theorem Near.refl (A : Family X R I) : Near o x A A := .of_bijective (fun _ => 𝟙 _) fun _ => bijective_id

theorem Near.iff {P : Family X R I → Prop} (h : Near o x A B)
    (H : ∀ A B C : Family X R I, (∀ i, Seq (A i) (B i) (C i)) → (A.Small o x → (P B ↔ P C)) ∧ (C.Small o x → (P A ↔ P B))) : P A ↔ P B := by
  induction h with
  | of f a b => exact ((H ⟨_⟩ _ ⟨_⟩ fun i => seq_image (f i)).1 a).trans ((H ⟨_⟩ _ ⟨_⟩ fun i => seq_coker (f i)).2 b)
  | symm _ h => exact h.symm
  | trans _ _ a b => exact a.trans b

theorem Near.small (h : Near o x A B) : A.Small o x ↔ B.Small o x := h.iff fun A _ C s =>
  ⟨fun a => ⟨(·.of_le fun i g => by linarith [(s i).dim g, dim_nonneg (A i) g]), fun c => a.of_le_add c fun i g => ((s i).dim g).le⟩,
    fun c => ⟨fun a => a.of_le_add c fun i g => ((s i).dim g).le, (·.of_le fun i g => by linarith [(s i).dim g, dim_nonneg (C i) g])⟩⟩

theorem Near.mono {o' : Order I} (h : Near o x A B) (l : ∀ f, o f → o' f) : Near o' x A B := by
  induction h with
  | of f a b => exact .of f (a.mono fun _ => l _) (b.mono fun _ => l _)
  | symm _ h => exact h.symm
  | trans _ _ a b => exact a.trans b

variable [Fintype σ] [LinearOrder σ]

variable (o x M) in
def Regular : Prop := ∀ᶠ j : ℤ in atTop, o fun i => defect (M i) (x i).form (j • (x i).deg)

theorem Small.regular (h : M.Small o x) : M.Regular o x :=
  (eventually_all.2 fun T : Finset σ => h.twist T.card).mono fun _ h => o.le (o.sum .univ fun T _ => h T) fun _ => (defect_le ..).trans (by simp [System.form])

theorem Regular.twist (h : M.Regular o x) (j : ℤ) : (M.twist x j).Regular o x :=
  ((tendsto_atTop_add_const_right _ j tendsto_id).eventually h).mono fun _ h => by simpa [add_smul] using h

theorem Regular.left (s : ∀ i, Seq (A i) (B i) (C i)) (b : B.Regular o x) (c : C.Regular o x) : A.Regular o x :=
  (b.and c).mono fun _ h => o.le (o.add h.1 h.2) fun i => ((s i).defect ..).1

theorem Regular.middle (s : ∀ i, Seq (A i) (B i) (C i)) (a : A.Regular o x) (c : C.Regular o x) : B.Regular o x :=
  (c.and a).mono fun _ h => o.le (o.add h.1 h.2) fun i => ((s i).defect ..).2.1

theorem Regular.right (s : ∀ i, Seq (A i) (B i) (C i)) (a : A.Regular o x) (b : B.Regular o x) : C.Regular o x :=
  (a.and b).mono fun _ h => o.le (o.add h.1 h.2) fun i => ((s i).defect ..).2.2

theorem Near.regular (h : Near o x A B) : A.Regular o x ↔ B.Regular o x := h.iff (P := fun M => Regular o x M) fun _ _ _ s =>
  ⟨fun a => ⟨Regular.right s a.regular, Regular.middle s a.regular⟩, fun c => ⟨(Regular.middle s · c.regular), (Regular.left s · c.regular)⟩⟩

end Family

variable {k R σ : Type} {I : Type*} [Field k] [Ring R] [Algebra k R] [Norm R] [Neumann R] {X : Variety k} [Fintype σ] [LinearOrder σ]

theorem defect_of_good {M : X.Rep R} (x : X.System σ) {g} (h : ∀ n : ℕ, M.Good (g + n • x.deg)) : defect M x.form g = 0 := by
  refine (congrArg ENNReal.toReal (Jets.gap_eq_zero ?_)).trans rfl
  rintro c ⟨m, z : _ = _⟩
  have D (c) : Koszul.d (fun t => (x.form t).val) c = diff M x.form c := funext fun T => by simp [Jets.kos_apply, Koszul.d_apply]
  choose b e using fun p => Mod.koszulExact_of_good (M := M.toMod) (s := x.form) (p := p) (g := g) x.irr_le (fun T _ => by simpa [System.form] using h T.card)
    (fun T => if T.card = p then c T else 0) ⟨fun T => by split; exacts [m T trivial, zero_mem _], by simp +contextual⟩ (funext fun T => by
      by_cases n : T.card - 1 = p
      · exact Eq.trans (by rw [← D, Koszul.d_apply, Koszul.d_apply]; exact Finset.sum_congr rfl (by simp +contextual [n])) (congrFun z T)
      · rw [Koszul.d_apply]; exact Finset.sum_eq_zero (by simp +contextual [n]))
  refine ⟨fun T => M.proj (g + ∑ j ∈ T, (x.form j).deg) (b (T.card + 1) T), fun _ _ => M.proj_mem .., funext fun T => ?_⟩
  have := congr(M.proj (g + ∑ j ∈ T, (x.form j).deg) ($(e T.card) T))
  simp only [ite_true] at this
  rw [M.proj_of_mem (m T trivial), Koszul.d_apply, map_sum] at this
  rw [← this, Jets.kos_apply]
  refine Finset.sum_congr rfl fun j h => ?_
  rw [map_zsmul, Finset.card_erase_add_one h, ← Finset.add_sum_erase T _ h, add_left_comm, M.proj_add_smul (x.form j).mem]; rfl

theorem Family.EventuallyRegularSections.regular {x : I → X.System σ} {M : Family X R I} {o} (h : M.EventuallyRegularSections x) : M.Regular o x :=
  (eventually_forall_ge_atTop.2 h).mono fun j h => o.le o.zero fun i => (defect_of_good _ fun n => by simpa [add_smul] using h (j + n) (by omega) i).le

end GaussianVarieties.Class
