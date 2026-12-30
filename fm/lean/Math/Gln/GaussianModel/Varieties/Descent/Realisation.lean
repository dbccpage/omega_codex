import Gln.GaussianModel.Varieties.Descent.SubspaceExtensions
import Gln.GaussianModel.Varieties.Descent.Qubits
import Gln.GaussianModel.Varieties.Defs
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Module TensorProduct Function
open GaussianFoundations (Site)
variable {R A B β β' : Type} [OpField R] {T T' : Set Site} {o o' x y : R}

theorem commute_lies (a : Lies T x) (b : Lies T' y) (d : Disjoint T T' := by first | assumption | (symm; assumption) | grind only [= Set.disjoint_left, = Set.mem_compl_iff, = Set.mem_union]) :
    Commute x y := (a.apart b d).commute

structure Copies [DecidableEq β] (T : Set Site) (o : R) (σ τ : β → R) : Prop where
  left (p) : Lies T (σ p)
  right (p) : Lies T (τ p)
  mul (p q) : σ p * τ q = if p = q then o else 0
  absorb (p) : τ p * o = τ p

theorem Copies.prod [DecidableEq β] [DecidableEq β'] {σ τ : β → R} {σ' τ' : β' → R} (h : Copies T o σ τ) (k : Copies T' o' σ' τ') (d : Disjoint T T') :
    Copies (T ∪ T') (o * o') (fun p : β × β' => σ p.1 * σ' p.2) fun p => τ p.1 * τ' p.2 :=
  have l {x y : R} (a : Lies T x) (b : Lies T' y) : Lies (T ∪ T') (x * y) := (lying R _).mul_mem (a.mono Set.subset_union_left) (b.mono Set.subset_union_right)
  ⟨fun _ => l (h.1 _) (k.1 _), fun _ => l (h.2 _) (k.2 _), fun p q => by rw [(commute_lies (k.1 _) (h.2 _)).mul_mul_mul_comm, h.3, k.3, ite_zero_mul_ite_zero]; simp only [Prod.ext_iff],
    fun p => by rw [(commute_lies (y := o) (k.2 _) (by simpa [h.3] using (lying R T).mul_mem (h.1 p.1) (h.2 p.1)) d.symm).mul_mul_mul_comm, h.4, k.4]⟩

variable [Algebra Qbar R] [AddCommGroup A] [Module Qbar A] [AddCommGroup B] [Module Qbar B]

theorem lies_smul (c : Qbar) (h : Lies T x) : Lies T (c • x) := h.of (by simp +contextual [Algebra.smul_def])

variable (R) in
structure Real (T : Set Site) (Γ : Submodule Qbar A) (N : ℕ) where
  (β ν : Type)
  [fβ : Fintype β] [dβ : DecidableEq β] [fν : Fintype ν] [dν : DecidableEq ν]
  b : β → A
  co : β → Dual Qbar A
  dual (p q) : co p (b q) = if p = q then 1 else 0
  span : Submodule.span Qbar (.range b) = Γ
  o : R
  (σ τ : β → R)
  (u v : ν → R)
  copies : Copies T o σ τ
  units : Copies T o u v
  sum : ∑ k, v k * u k = 1
  card : Fintype.card ν = N

namespace Real
attribute [instance] fβ dβ fν dν
variable {Γ I : Submodule Qbar A} {Γ' I' : Submodule Qbar B} {N N' : ℕ} (r : Real R T Γ N) (r' : Real R T' Γ' N') {φ : Dual Qbar A} {l : Dual Qbar R}

variable (R Γ) in
theorem nonempty (a : Frame) [FiniteDimensional Qbar Γ] (pos : 0 < N) (le : finrank Qbar Γ ≤ N) : Nonempty (Real R (.range a) Γ N) := by
  have := NeZero.of_pos pos
  obtain ⟨E, u, l⟩ := exists_units R (Fin N) a
  choose co e using fun p => ((finBasis Qbar Γ).coord p).exists_extend
  exact ⟨_, _, Γ.subtype ∘ finBasis Qbar Γ, co, fun p q => congr($(e p) (finBasis Qbar Γ q)).trans (by simp [Finsupp.single_apply, eq_comm]),
    by rw [Set.range_comp, Submodule.span_image]; simp, E 0 0, (E 0 <| ·.castLE le), (fun p => E (p.castLE le) 0), E 0, (E · 0),
    ⟨fun _ => l .., fun _ => l .., by simp [u.mul], by simp [u.mul]⟩, ⟨fun _ => l .., fun _ => l .., by simp [u.mul], by simp [u.mul]⟩, by simp [u.mul, u.sum], by simp⟩

theorem mem (p) : r.b p ∈ Γ := r.span.le (Submodule.subset_span ⟨p, rfl⟩)

theorem expand {a} (m : a ∈ Γ) : ∑ p, r.co p a • r.b p = a := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (r.span.ge m)
  simp [r.dual]

def top : R := ∑ p, r.τ p * r.σ p
def slice (l : Dual Qbar R) (x : R) : A := ∑ p, l (x * r.τ p) • r.b p
def test (φ : Dual Qbar A) : R := ∑ p, φ (r.b p) • r.τ p

def op (f : A →ₗ[Qbar] A) : R := ∑ q, r.test (r.co q ∘ₗ f) * r.σ q

def cond (I : Submodule Qbar A) : Submodule R R := ⨅ φ : I.dualAnnihilator, pre ⊥ (r.test φ)

instance : Module.Finite R (r.cond I) := by unfold cond; infer_instance

theorem slice_mem : r.slice l x ∈ Γ := sum_mem fun p _ => Γ.smul_mem _ (r.mem p)
theorem apply_slice : φ (r.slice l x) = l (x * r.test φ) := by simp [slice, test, Finset.mul_sum, mul_comm]
@[simp] theorem test_co (p) : r.test (r.co p) = r.τ p := by simp [test, r.dual]
@[simp] theorem top_mul (p) : r.top * r.τ p = r.τ p := by simp [top, Finset.sum_mul, mul_assoc, r.copies.mul, r.copies.absorb]
@[simp] theorem test_mul : r.test φ * r.o = r.test φ := by simp [test, Finset.sum_mul, r.copies.absorb]
theorem op_mul (f p) : r.op f * r.τ p = r.test (r.co p ∘ₗ f) := by simp [op, Finset.sum_mul, mul_assoc, r.copies.mul]
@[simp] theorem op_id : r.op .id = r.top := by simp [op, top]
@[simp] theorem op_top (f) : r.op f * r.top = r.op f := by simp only [top, Finset.mul_sum, ← mul_assoc, op_mul]; rfl
@[simp] theorem top_idem : r.top * r.top = r.top := by simpa only [op_id] using r.op_top .id
theorem slice_mul : r.slice l (y * x) = r.slice (l ∘ₗ .mulLeft Qbar y) x := by simp [slice, mul_assoc]
theorem lies_test : Lies T (r.test φ) := (lying R T).sum_mem fun p _ => lies_smul _ (r.copies.2 p)
theorem lies_op (f) : Lies T (r.op f) := (lying R T).sum_mem fun p _ => mul_mem r.lies_test (r.copies.1 p)
theorem lies_top : Lies T r.top := r.op_id ▸ r.lies_op _

theorem slice_off (h : Lies Tᶜ y) : r.slice l (x * y) = r.slice (l ∘ₗ .mulRight Qbar y) x := by
  simp [slice, fun p => (commute_lies h (r.copies.2 p)).right_comm]

theorem slice_op {f : A →ₗ[Qbar] A} (m : f (r.slice l x) ∈ Γ) : r.slice l (x * r.op f) = f (r.slice l x) := by
  rw [← r.expand m, slice]; simp only [mul_assoc, op_mul, ← apply_slice]; rfl

theorem ext (a : x * r.top = x) (b : y * r.top = y) (h : ∀ l, r.slice l x = r.slice l y) : x = y := by
  have e p : x * r.τ p = y * r.τ p := eval_apply_injective Qbar (LinearMap.ext fun l => by simpa [apply_slice] using congrArg (r.co p) (h l))
  rw [← a, ← b]; simp only [top, Finset.mul_sum, ← mul_assoc, e]

theorem mem_cond : x ∈ r.cond I ↔ ∀ l, r.slice l x ∈ I := by
  simp only [cond, Submodule.mem_iInf, mem_pre, Submodule.mem_bot, ← forall_dual_apply_eq_zero_iff Qbar (V := R), ← apply_slice,
    ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff I, Subtype.forall]
  grind only

theorem keeps_cond (h : Lies Tᶜ y) : y ∈ keeping (r.cond I) := fun _ m => r.mem_cond.2 fun _ => r.slice_off h ▸ r.mem_cond.1 m _

@[simps] def conj (θ : Rˣ) (l : Lies T θ.1 ∧ Lies T θ⁻¹.1) : Real R T Γ N := { r with
  σ p := r.σ p * θ⁻¹, τ p := θ * r.τ p
  copies := ⟨fun p => (lying R T).mul_mem (r.copies.1 p) l.2, fun p => (lying R T).mul_mem l.1 (r.copies.2 p), by simp [mul_assoc, r.copies.3], by simp [mul_assoc, r.copies.4]⟩ }

theorem slice_conj {θ k} : (r.conj θ k).slice l x = r.slice l (x * θ) := by simp only [slice, mul_assoc]; rfl

theorem cond_conj {θ k} : (r.conj θ k).cond I = pre (r.cond I) θ := by ext; simp only [mem_cond, mem_pre, slice_conj]

theorem top_conj {θ k} : R ∙ (r.conj θ k).top = pre (R ∙ r.top) θ := Submodule.ext fun x => by
  rw [mem_pre, (projects_span r.top_idem).mem_iff, (projects_span (top_idem _)).mem_iff, ← θ.mul_inv_eq_iff_eq_mul]
  exact Eq.congr_left (by simp only [top, conj, Finset.mul_sum, Finset.sum_mul, mul_assoc]; rfl)

abbrev mono (l : T ⊆ T') : Real R T' Γ N :=
  { r with copies := ⟨fun p => (r.copies.1 p).mono l, fun p => (r.copies.2 p).mono l, r.copies.3, r.copies.4⟩
           units := ⟨fun p => (r.units.1 p).mono l, fun p => (r.units.2 p).mono l, r.units.3, r.units.4⟩ }

def transport (e : A ≃ₗ[Qbar] B) (h : Γ.map e.toLinearMap = Γ') : Real R T Γ' N := { r with
  b := e.toLinearMap ∘ r.b, co p := r.co p ∘ₗ e.symm, dual := by simp [r.dual], span := by rw [Set.range_comp, Submodule.span_image, r.span, h] }

theorem slice_transport {e : A ≃ₗ[Qbar] B} {h : _ = Γ'} : (r.transport e h).slice l x = e (r.slice l x) := by simp only [slice, map_sum, map_smul]; rfl

variable (d : Disjoint T T')

def prod : Real R (T ∪ T') (.map₂ (TensorProduct.mk Qbar A B) Γ Γ') (N * N') where
  β := r.β × r'.β
  ν := r.ν × r'.ν
  b p := r.b p.1 ⊗ₜ r'.b p.2
  co p := dualDistrib _ _ _ (r.co p.1 ⊗ₜ r'.co p.2)
  dual p q := by simp only [dualDistrib_apply, dual, ite_zero_mul_ite_zero, mul_one, Prod.ext_iff]
  span := by
    conv_rhs => rw [← r.span, ← r'.span, Submodule.map₂_span_span, Set.image2_range]
    rfl
  o := _
  σ := _
  τ := _
  u := _
  v := _
  copies := r.copies.prod r'.copies d
  units := r.units.prod r'.units d
  sum := by simp [Fintype.sum_prod_type, fun p q => (commute_lies (r'.units.2 p) (r.units.1 q) d.symm).mul_mul_mul_comm, ← Finset.mul_sum, sum]
  card := by simp [card]

theorem top_prod : (r.prod r' d).top = r.top * r'.top := (Fintype.sum_prod_type _).trans <| by
  simp only [top, Finset.sum_mul_sum, fun p q => (commute_lies (r.copies.1 p) (r'.copies.2 q) d).mul_mul_mul_comm]; rfl

theorem slice_prod : (r.prod r' d).slice l x = ∑ p, ∑ q, l (x * r.τ p * r'.τ q) • r.b p ⊗ₜ r'.b q := (Fintype.sum_prod_type _).trans (by simp only [mul_assoc]; rfl)

theorem slice_prod_right : (r.prod r' d).slice l x = ∑ p, r.b p ⊗ₜ r'.slice l (x * r.τ p) := by rw [slice_prod]; simp [slice, tmul_sum]

theorem slice_prod_left : (r.prod r' d).slice l x = ∑ q, r.slice l (x * r'.τ q) ⊗ₜ r'.b q := by
  rw [slice_prod, Finset.sum_comm]; simp [slice, sum_tmul, smul_tmul', fun p q => (commute_lies (r.copies.2 p) (r'.copies.2 q) d).right_comm]

theorem slice_prod_op {f : A →ₗ[Qbar] A} {g : B →ₗ[Qbar] B} (a : ∀ v, f v ∈ Γ) (b : ∀ v, g v ∈ Γ') :
    (r.prod r' d).slice l (x * (r.op f * r'.op g)) = TensorProduct.map f g ((r.prod r' d).slice l x) := by
  trans g.lTensor A ((r.prod r' d).slice l (x * r.op f))
  · simp [slice_prod_right, ← mul_assoc, fun p => (commute_lies (r'.lies_op g) (r.copies.2 p) d.symm).right_comm, r'.slice_op (b _)]
  · simp [slice_prod_left, fun p => (commute_lies (r.lies_op f) (r'.copies.2 p) d).right_comm, r.slice_op (a _)]

theorem cond_prod : (r.prod r' d).cond (.map₂ (TensorProduct.mk ..) I ⊤ ⊔ .map₂ (TensorProduct.mk ..) ⊤ I') = r.cond I ⊔ r'.cond I' := by
  have o {T T' : Set Site} {x : R} (d : Disjoint T T') (l : Lies T' x) := l.mono d.subset_compl_left
  refine le_antisymm (fun x m => ?_) (sup_le (fun x m => (mem_cond _).2 fun l => ?_) fun x m => (mem_cond _).2 fun l => ?_)
  · obtain ⟨e, p, a⟩ := exists_projects_apart (X := r.cond I) (z := r'.τ) <| ((lies_pi.2 r.copies.2).of fun g e => by
      simp [cond, test, Finset.smul_sum, Algebra.smul_def, show ∀ p, g • r.τ p = r.τ p from congrFun e]).apart (lies_pi.2 r'.copies.2) d
    refine Submodule.mem_sup.2 ⟨x * e, Submodule.smul_mem _ x p.mem, x - x * e, (Submodule.mem_iInf _).2 fun ψ => ?_, by simp⟩
    have c : Commute e (r'.test ψ) := .sum_right _ _ _ fun q _ => (a.symm.apply q).symm.commute.smul_right _
    rw [mem_pre, sub_mul, c.right_comm, p.mul ((Submodule.mem_iInf _).2 fun φ => (forall_dual_apply_eq_zero_iff Qbar _).1 fun l => ?_), sub_self]; · rfl
    have := (sup_le (c := (dualDistrib Qbar A B (φ.1 ⊗ₜ ψ.1)).ker) (Submodule.map₂_le.2 fun a m _ _ => by simp [(Submodule.mem_dualAnnihilator _).1 φ.2 a m])
      (Submodule.map₂_le.2 fun _ _ a m => by simp [(Submodule.mem_dualAnnihilator _).1 ψ.2 a m])) ((mem_cond _).1 m l)
    rw [slice_prod_left] at this
    simpa [apply_slice, test.eq_1 r', Finset.mul_sum, Finset.sum_mul, mul_comm] using this
  · exact r.slice_prod_left r' d ▸ sum_mem fun q _ => Submodule.mem_sup_left (Submodule.apply_mem_map₂ _ (r.mem_cond.1 (r.keeps_cond (o d (r'.copies.2 q)) x m) l) trivial)
  · exact r.slice_prod_right r' d ▸ sum_mem fun q _ => Submodule.mem_sup_right (Submodule.apply_mem_map₂ _ trivial (r'.mem_cond.1 (r'.keeps_cond (o d.symm (r.copies.2 q)) x m) l))

def vector : R →ₗ[R] R ⊗[Qbar] A := .toSpanSingleton _ _ (∑ p, r.τ p ⊗ₜ r.b p)

theorem vector_apply : r.vector x = ∑ p, (x * r.τ p) ⊗ₜ r.b p := by simp [vector, Finset.smul_sum, smul_tmul']

theorem cond_eq : r.cond I = (I.baseChange R).comap r.vector := by
  ext x
  refine ⟨fun m => ?_, fun ⟨t, e⟩ => r.mem_cond.2 fun l => ?_⟩
  · let V := Submodule.span Qbar (.range (x * r.τ ·))
    have : FiniteDimensional Qbar V := .span_of_finite _ (Set.finite_range _)
    obtain ⟨s⟩ := nonempty R V default (Nat.succ_pos _) (Nat.le_succ _)
    have : r.vector x = ∑ q, s.b q ⊗ₜ r.slice (s.co q) x := by
      simp only [vector_apply, slice, tmul_sum, ← smul_tmul]
      rw [Finset.sum_comm]; simp only [← sum_tmul, fun p => s.expand (Submodule.subset_span ⟨p, rfl⟩)]
    exact Submodule.mem_comap.2 (this ▸ sum_mem fun q _ => Submodule.tmul_mem_baseChange_of_mem _ (r.mem_cond.1 m _))
  · have : TensorProduct.lid Qbar A (l.rTensor A (I.subtype.baseChange R t)) ∈ I := by
      clear e; induction t with
      | tmul c a => simpa using I.smul_mem _ a.2
      | add _ _ a b => simpa only [map_add] using add_mem a b
    simpa [e, vector_apply, slice] using this

theorem vector_eq_zero (m : x ∈ R ∙ r.top) : r.vector x = 0 ↔ x = 0 := ⟨fun z => r.ext ((projects_span r.top_idem).mul m) (zero_mul _) fun l =>
  (r.mem_cond (I := ⊥) |>.1 (by simpa [cond_eq]) l).trans (by simp [slice]), by simp +contextual⟩
end Real
end GaussianVarieties.Descent
