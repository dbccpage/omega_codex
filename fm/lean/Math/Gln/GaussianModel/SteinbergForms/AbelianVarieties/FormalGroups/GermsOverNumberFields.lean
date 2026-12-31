import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.CartierCurves

namespace SteinbergForms.Abelian
open MvPowerSeries Filter

namespace Formal
variable {I J : Type*} {f g : I → Qbar}

theorem eventually_closure (h : ∃ s : Finset Qbar, ∀ d, f d ∈ Subfield.closure (s : Set Qbar)) :
    ∀ᶠ s : Finset Qbar in atTop, ∀ d, f d ∈ Subfield.closure (s : Set Qbar) :=
  let ⟨s, h⟩ := h; (eventually_ge_atTop s).mono fun _ l d => Subfield.closure_mono (Finset.coe_subset.2 l) (h d)

variable (I) in
def numbers : Subalgebra Qbar (I → Qbar) where
  carrier := {f | ∃ s : Finset Qbar, ∀ d, f d ∈ Subfield.closure (s : Set Qbar)}
  algebraMap_mem' x := ⟨{x}, fun _ => Subfield.subset_closure (by simp)⟩
  add_mem' a b := ((eventually_closure a).and (eventually_closure b)).exists.imp fun _ h d => add_mem (h.1 d) (h.2 d)
  mul_mem' a b := ((eventually_closure a).and (eventually_closure b)).exists.imp fun _ h d => mul_mem (h.1 d) (h.2 d)

theorem numbers_const (x : Qbar) : (fun _ => x) ∈ numbers I := algebraMap_mem _ x
theorem numbers_nat (k : I → ℕ) : (fun d => (k d : Qbar)) ∈ numbers I := ⟨∅, fun _ => natCast_mem ..⟩
theorem numbers_pow (p : ℕ) (k : I → ℕ) : (fun d => (p : Qbar) ^ k d) ∈ numbers I := by simpa using numbers_nat (p ^ k ·)
theorem numbers_comp (h : f ∈ numbers I) (e : J → I) : (fun d => f (e d)) ∈ numbers J := h.imp fun _ h _ => h _
theorem numbers_mul (a : f ∈ numbers I) (b : g ∈ numbers I) : (fun d => f d * g d) ∈ numbers I := mul_mem a b
theorem numbers_div (a : f ∈ numbers I) (b : g ∈ numbers I) : (fun d => f d / g d) ∈ numbers I := numbers_mul a (b.imp fun _ h d => inv_mem (h d))

theorem numbers_ite {S : I → Prop} [DecidablePred S] (a : f ∈ numbers I) : (fun d => if S d then f d else 0) ∈ numbers I :=
  a.imp fun _ h d => ite_mem.2 ⟨fun _ => h d, fun _ => zero_mem _⟩

theorem numbers_sum {s : Finset J} {f : J → I → Qbar} (h : ∀ j, f j ∈ numbers I) : (fun d => ∑ j ∈ s, f j d) ∈ numbers I :=
  Finset.sum_fn s f ▸ sum_mem fun j _ => h j

end Formal

namespace Germ
open Formal
variable {σ ι κ : Type} [Fintype ι] {x : Germ σ ι Qbar}

def Defined (x : Germ σ κ Qbar) : Prop := ∀ i, (coeff · (x i)) ∈ numbers _

theorem Defined.eventually (h : x.Defined) : ∀ᶠ s : Finset Qbar in atTop, ∃ y : Germ σ ι _, y.map (Subfield.closure (s : Set Qbar)).subtype = x :=
  (eventually_all.2 fun i => eventually_closure (h i)).mono fun s => x.exists_lift (S := (Subfield.closure (s : Set Qbar)).toSubring)

theorem defined_map {s : Finset Qbar} (y : Germ σ κ _) : (y.map (Subfield.closure (s : Set Qbar)).subtype).Defined :=
  fun i => ⟨s, fun d => (coeff d (y i)).2⟩

theorem Defined.comp [Fintype κ] {y : Germ ι κ Qbar} (a : y.Defined) (b : x.Defined) : (y.comp x).Defined := by
  obtain ⟨s, ⟨y, rfl⟩, x, rfl⟩ := (a.eventually.and b.eventually).exists
  rw [← map_comp]; exact defined_map _

theorem Defined.inv [DecidableEq ι] {x : Germ ι ι Qbar} (a : x.Defined) (u : IsUnit (jacobian x)) : x.inv.Defined := by
  obtain ⟨s, x, rfl⟩ := a.eventually.exists
  rw [← map_inv]
  · exact defined_map _
  · rw [Matrix.isUnit_iff_isUnit_det] at u ⊢
    exact .of_map (Subfield.subtype _) _ (by rwa [RingHom.map_det])

theorem defined_ofMatrix (T : Matrix κ ι Qbar) : (ofMatrix T).Defined := fun k => by
  classical
  simpa [ofMatrix_apply, coeff_X] using numbers_sum fun i => numbers_ite (numbers_const (T k i))

end Germ
end SteinbergForms.Abelian
