import Gln.GaussianModel.Foundations.Statement.SatoTate

noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix
variable {V W X Y A : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {F G : V → W} {f : V → ℂ} {s : Set V} {x : V}

theorem dual_mem (L : Dual ℂ V) : ⇑L ∈ polynomials V := Algebra.subset_adjoin ⟨L, rfl⟩

@[elab_as_elim] theorem polynomials.induction {motive : ∀ f, f ∈ polynomials V → Prop} (dual : ∀ L : Dual ℂ V, motive L (dual_mem L))
    (const : ∀ c, motive (fun _ => c) (Subalgebra.algebraMap_mem _ c))
    (add : ∀ f g a b, motive f a → motive g b → motive (f + g) (add_mem a b))
    (mul : ∀ f g a b, motive f a → motive g b → motive (f * g) (mul_mem a b)) {f} (h : f ∈ polynomials V) : motive f h :=
  Algebra.adjoin_induction (p := motive) (by rintro _ ⟨L, rfl⟩; exact dual L) const add mul h

@[fun_prop] def IsPoly (F : V → W) : Prop := ∀ L : Dual ℂ W, (fun x => L (F x)) ∈ polynomials V

namespace IsPoly

theorem pull (h : IsPoly F) {f} (m : f ∈ polynomials W) : (fun x => f (F x)) ∈ polynomials V := by
  induction m using polynomials.induction with
  | dual L => exact h L
  | const c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b

theorem linear (L : V →ₗ[ℂ] W) : IsPoly L := fun M => dual_mem (M ∘ₗ L)
theorem mem (h : IsPoly f) : f ∈ polynomials V := h .id
theorem of_mem (h : f ∈ polynomials V) : IsPoly f := fun L => by
  convert Subalgebra.smul_mem _ h (L 1) using 2 with x
  simpa [mul_comm] using L.map_smul (f x) 1

@[fun_prop] protected theorem id : IsPoly fun x : V => x := linear .id
@[fun_prop] theorem const (c : W) : IsPoly fun _ : V => c := fun L => Subalgebra.algebraMap_mem _ (L c)
@[fun_prop] theorem comp {G : W → X} (b : IsPoly G) (a : IsPoly F) : IsPoly fun x => G (F x) := fun L => a.pull (b L)
@[fun_prop] theorem add (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => F x + G x := fun L => by
  simp only [map_add]; exact add_mem (a L) (b L)
@[fun_prop] theorem smul (a : IsPoly f) (b : IsPoly F) : IsPoly fun x => f x • F x := fun L => by
  simp only [map_smul]; exact mul_mem a.mem (b L)
@[fun_prop] theorem sub (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => F x - G x := fun L => by
  simp only [map_sub]; exact sub_mem (a L) (b L)
@[fun_prop] theorem sum {ι : Type*} (s : Finset ι) {F : ι → V → W} (h : ∀ i, IsPoly (F i)) : IsPoly fun x => ∑ i ∈ s, F i x := fun L => by
  simpa [Finset.sum_fn] using sum_mem (t := s) fun i _ => h i L
@[fun_prop] theorem prod {ι : Type*} (s : Finset ι) {F : ι → V → ℂ} (h : ∀ i, IsPoly (F i)) : IsPoly fun x => ∏ i ∈ s, F i x :=
  of_mem <| by simpa [Finset.prod_fn] using prod_mem (t := s) fun i _ => (h i).mem
@[fun_prop] theorem fst {F : V → W × X} (a : IsPoly F) : IsPoly fun x => (F x).1 := (linear (.fst ..)).comp a
@[fun_prop] theorem snd {F : V → W × X} (a : IsPoly F) : IsPoly fun x => (F x).2 := (linear (.snd ..)).comp a
@[fun_prop] theorem prodMk {G : V → X} (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => (F x, G x) := by
  simpa using ((linear (.inl ℂ W X)).comp a).add ((linear (.inr ..)).comp b)

theorem bilinear [FiniteDimensional ℂ W] (B : W →ₗ[ℂ] X →ₗ[ℂ] Y) {G : V → X} (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => B (F x) (G x) := by
  let e := finBasis ℂ W
  convert sum .univ fun i => ((linear (e.coord i)).comp a).smul ((linear (B (e i))).comp b) using 2 with x
  conv_lhs => rw [← e.sum_repr (F x)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply]

@[fun_prop] theorem mul {F G : V → A} (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => F x * G x := bilinear (.mul ℂ A) a b
@[fun_prop] theorem pow {F : V → A} (n : ℕ) (a : IsPoly F) : IsPoly fun x => F x ^ n := by
  induction n <;> simp only [pow_zero, pow_succ] <;> fun_prop

variable {l m n : Type*} [Fintype m]

theorem entry {F : V → Matrix l n ℂ} (a : IsPoly F) (i j) : IsPoly fun x => F x i j := (linear (entryLinearMap ℂ ℂ i j)).comp a
theorem of_entries [Fintype n] {F : V → Matrix m n ℂ} (a : ∀ i j, IsPoly fun x => F x i j) : IsPoly F := by
  classical
  convert sum .univ fun i => sum .univ fun j => (a i j).smul (const (single i j (1 : ℂ))) using 2 with x
  simpa using (F x).matrix_eq_sum_single
theorem matMul [Finite l] {F : V → Matrix l m ℂ} {G : V → Matrix m n ℂ} (a : IsPoly F) (b : IsPoly G) : IsPoly fun x => F x * G x :=
  bilinear (mulLinearMap ℂ) a b
@[fun_prop] theorem trace {F : V → Matrix m m ℂ} (a : IsPoly F) : IsPoly fun x => (F x).trace := (linear (traceLinearMap m ℂ ℂ)).comp a
@[fun_prop] theorem det [DecidableEq m] {F : V → Matrix m m ℂ} (a : IsPoly F) : IsPoly fun x => (F x).det := by
  simp only [det_apply']
  exact sum _ fun _ => (const _).mul (prod _ fun _ => a.entry _ _)
@[fun_prop] theorem adjugate [DecidableEq m] {F : V → Matrix m m ℂ} (a : IsPoly F) : IsPoly fun x => (F x).adjugate := by
  refine of_entries fun i j => ?_
  simp only [adjugate_apply]
  refine det (of_entries fun p q => ?_)
  by_cases h : p = j <;> simp [updateRow_apply, h, const, a.entry]

end IsPoly

theorem subset_zariski (h : x ∈ s) : x ∈ zariski s := fun _ _ z => z x h

theorem zariski.map (h : x ∈ zariski s) {t : Set W} (F : V → W) (m : ∀ y ∈ s, F y ∈ zariski t) (a : IsPoly F := by fun_prop) : F x ∈ zariski t :=
  fun f p z => h _ (a.pull p) fun y i => m y i f p z

theorem zariski.trans (h : x ∈ zariski s) {t : Set V} (m : s ⊆ zariski t) : x ∈ zariski t := zariski.map h (fun x => x) m

theorem zariski_mono {t : Set V} (m : s ⊆ t) : zariski s ⊆ zariski t := fun _ h => zariski.trans h fun _ i => subset_zariski (m i)

theorem zariski.eq (h : x ∈ zariski s) (F G : V → W) (e : ∀ y ∈ s, F y = G y) (a : IsPoly F := by fun_prop) (b : IsPoly G := by fun_prop) :
    F x = G x :=
  sub_eq_zero.1 <| (forall_dual_apply_eq_zero_iff ℂ _).1 fun L => h _ (a.sub b L) fun y i => by simp [e y i]

theorem zariski.mem (h : x ∈ zariski s) (F : V → W) {U : Submodule ℂ W} (m : ∀ y ∈ s, F y ∈ U) (a : IsPoly F) : F x ∈ U := by
  simpa using zariski.eq h (fun y => U.mkQ (F y)) (fun _ => 0) (by simpa) ((IsPoly.linear _).comp a)

theorem polynomials.continuous [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
    (h : f ∈ polynomials V) : Continuous f :=
  polynomials.induction (motive := fun f _ => Continuous f) (·.continuous_of_finiteDimensional) (fun _ => continuous_const)
    (fun _ _ _ _ => .add) (fun _ _ _ _ => .mul) h

theorem isClosed_zariski [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V] :
    IsClosed (zariski s) := by
  simp only [zariski, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq (polynomials.continuous p) continuous_const

instance [FiniteDimensional ℂ V] : IsNoetherianRing (polynomials V) := by
  refine isNoetherianRing_of_fg (Subalgebra.fg_def.2 ?_)
  obtain ⟨t, f, e⟩ := Submodule.fg_def.1 (Submodule.fg_range (LinearMap.ltoFun ℂ V ℂ ℂ))
  exact ⟨t, f, by rw [← Algebra.adjoin_span, e]; rfl⟩

theorem exists_minimal [FiniteDimensional ℂ V] {ι : Type*} [Nonempty ι] (s : ι → Set V) : ∃ i, ∀ j, s j ⊆ s i → s i ⊆ zariski (s j) := by
  let I (i) : Ideal (polynomials V) := ⨅ y ∈ s i, RingHom.ker ((Pi.evalAlgHom ℂ _ y).comp (polynomials V).val)
  have e (i f) : f ∈ I i ↔ ∀ y ∈ s i, f.1 y = 0 := by simp [I]
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := wellFounded_gt.has_min _ (range_nonempty I)
  refine ⟨i, fun j l x m f p z => (e i ⟨f, p⟩).1 ?_ x m⟩
  rw [eq_of_le_of_not_lt (fun f z => (e j f).2 fun y m => (e i f).1 z y (l m)) (h _ ⟨j, rfl⟩)]
  exact (e ..).2 z

def envelope (M : Submonoid A) : Submonoid A where
  carrier := zariski M
  one_mem' := subset_zariski M.one_mem
  mul_mem' {_ y} a b := zariski.map a (· * y) fun x m => zariski.map b (x * ·) fun _ n => subset_zariski (M.mul_mem m n)

variable {M : Submonoid A}

theorem envelope.of_powers {g h : A} (m : g ∈ envelope M) (z : h ∈ zariski (range (g ^ · : ℕ → A))) : h ∈ envelope M :=
  zariski.trans z (range_subset_iff.2 (pow_mem m))

theorem envelope.inv_mem {g : Aˣ} (m : g.1 ∈ envelope M) : g⁻¹.1 ∈ envelope M := by
  obtain ⟨i, h⟩ := exists_minimal fun i : ℕ => range fun j : ℕ => g.1 ^ (i + j)
  have := h (i + 1) (range_subset_iff.2 fun j => ⟨1 + j, by simp [add_assoc]⟩) ⟨0, rfl⟩
  have e : g⁻¹.1 = (g ^ (i + 1))⁻¹.1 * g.1 ^ i := by rw [pow_succ, _root_.mul_inv_rev, ← Units.val_pow_eq_pow_val, ← Units.val_mul]; simp
  change _ ∈ zariski _
  rw [e]
  refine zariski.map (t := M) this ((g ^ (i + 1))⁻¹.1 * ·) (forall_mem_range.2 fun j => ?_)
  rw [pow_add g.1, ← Units.val_pow_eq_pow_val, Units.inv_mul_cancel_left]; exact pow_mem m j

end GaussianFoundations.SlidingFunctions.SatoTate
