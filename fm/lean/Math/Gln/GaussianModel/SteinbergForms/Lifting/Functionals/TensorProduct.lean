import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Defs
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees PiTensorProduct Function
open Submodule (span subset_span span_le)
open scoped TensorProduct

variable {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [DecidableEq κ] {n : ℕ} (A : ι → Nets κ n)

def tuples (a : ι × κ → ℕ) : Set (∀ i, (A i).B) := {s | ∀ i, s i ∈ (A i).sec fun k => a (i, k)}

def inc (i : ι) : (κ → ℕ) →+ ι × κ → ℕ := ⟨⟨fun a p => if p.1 = i then a p.2 else 0, by ext; simp⟩, fun _ _ => by ext; simp [ite_add_zero]⟩

section
omit [Fintype ι]

omit [DecidableEq κ] in
theorem inc_apply (i : ι) (a : κ → ℕ) (p) : inc i a p = if p.1 = i then a p.2 else 0 := rfl

@[simp] theorem inc_single (i : ι) (k : κ) (m) : inc i (Pi.single k m) = Pi.single (i, k) m := by ext ⟨_, _⟩; simp [inc_apply, Pi.single_apply, ite_and]

variable {A}

theorem update_mem {a b s i t} (h : s ∈ tuples A a) (m : t ∈ (A i).sec fun k => b (i, k)) (e : ∀ j ≠ i, ∀ k, b (j, k) = a (j, k)) :
    update s i t ∈ tuples A b := fun j => by obtain rfl | z := eq_or_ne j i; exacts [by simpa, by simpa [z, e j z] using h j]

theorem mulSingle_mem {a i t} (m : t ∈ (A i).sec a) : Pi.mulSingle i t ∈ tuples A (inc i a) :=
  update_mem (a := 0) (fun i => (A i).one_mem) (by simpa [inc_apply]) (by simp +contextual [inc_apply])

theorem commute_single {i} {t : (A i).B} (h : ∀ s, Commute t s) (s : ⨂[ℚ] i, (A i).B) : Commute (PiTensorProduct.tprod ℚ (Pi.mulSingle (M := fun i => (A i).B) i t)) s := by
  induction s using PiTensorProduct.induction_on with
  | smul_tprod c s => exact (Commute.tprod (Commute.pi fun j => by obtain rfl | z := eq_or_ne j i <;> simp [*])).smul_right c
  | add _ _ p q => exact p.add_right q

end

def pi : Nets (ι × κ) n where
  B := ⨂[ℚ] i, (A i).B
  sec a := span ℚ (tprod ℚ '' tuples A a)
  one_mem := subset_span ⟨1, fun i => (A i).one_mem, rfl⟩
  mul_mem p q := Submodule.span_mono (by
    rintro _ ⟨_, ⟨s, p, rfl⟩, _, ⟨t, q, rfl⟩, rfl⟩; exact ⟨s * t, fun i => (A i).mul_mem (p i) (q i), (tprod_mul_tprod ..).symm⟩)
    ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul p q))
  x k j := tprod ℚ (Pi.mulSingle k.1 ((A k.1).x k.2 j))
  x_mem k j := subset_span ⟨_, inc_single k.1 k.2 1 ▸ mulSingle_mem ((A _).x_mem k.2 j), rfl⟩
  x_comm _ _ := commute_single ((A _).x_comm _ _)
  generates {a} := fun (i, k) l => span_le (p := linearCombinations₂ _ _) |>.2 <| by
    rintro _ ⟨s, m, rfl⟩
    obtain ⟨t, p, e⟩ := (A i).generates k (fun k => l (i, k)) (s i) (by convert m i using 2; ext; simp [Pi.single_apply])
    refine ⟨fun j => tprod ℚ (update s i (t j)), fun j => subset_span ⟨_, update_mem m (p j) (by simp +contextual), rfl⟩, ?_⟩
    conv_lhs => rw [← update_eq_self i s, e, MultilinearMap.map_update_sum]
    exact sum_congr rfl fun j _ => by rw [tprod_mul_tprod, Pi.mulSingle, ← update_mul, _root_.one_mul]

namespace pi

def pure : (∀ i, (A i).B) →* (pi A).B := tprodMonoidHom ℚ

def single (i : ι) : (A i).B →ₐ[ℚ] (pi A).B := singleAlgHom (A := fun i => (A i).B) i

variable {A} {a b c : ι × κ → ℕ} {i j : ι}

section
omit [Fintype ι]

theorem single_eq (s) : single A i s = pure A (Pi.mulSingle i s) := rfl

theorem x_eq (k j) : (pi A).x k j = single A k.1 ((A k.1).x k.2 j) := rfl

theorem sec_eq (a) : (pi A).sec a = span ℚ (pure A '' tuples A a) := rfl

theorem pure_mem {s} (h : s ∈ tuples A a) : pure A s ∈ (pi A).sec a := (sec_eq a).ge (subset_span ⟨s, h, rfl⟩)

theorem single_mem {a s} (h : s ∈ (A i).sec a) : single A i s ∈ (pi A).sec (inc i a) := pure_mem (mulSingle_mem h)

theorem single_comm (h : i ≠ j) (s t) : Commute (single A i s) (single A j t) := (Pi.mulSingle_commute (f := fun i => (A i).B) h s t).map (pure A)

theorem pure_update (s t) : pure A (update s i t) = single A i t * pure A (update s i 1) := by
  rw [single_eq, ← map_mul, Pi.mulSingle, ← update_mul, _root_.one_mul, _root_.mul_one]

def parts (S : (A i).Parts) : (pi A).Parts where
  ϖ := single A i S.ϖ
  ϖ_mem := by simpa using single_mem S.ϖ_mem
  ϖ_comm := commute_single S.ϖ_comm
  ideal p a := span ℚ (pure A '' {s ∈ tuples A a | s i ∈ S.ideal p fun k => a (i, k)})
  isIdeal z := by
    refine ⟨fun _ => Submodule.span_mono (Set.image_mono fun _ => And.left), fun p q => ?_, fun p q => ?_⟩ <;>
      refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul p q)) <;> rintro _ ⟨_, ⟨s, p, rfl⟩, _, ⟨t, q, rfl⟩, rfl⟩
    · exact ⟨s * t, ⟨fun i => (A i).mul_mem (p i) (q.1 i), (S.isIdeal z).mul_left (p i) q.2⟩, map_mul ..⟩
    · exact ⟨s * t, ⟨fun i => (A i).mul_mem (p.1 i) (q i), (S.isIdeal z).mul_right p.2 (q i)⟩, map_mul ..⟩
  cover {_ a b _ _} p q := by
    refine (span_le (p := ((pi A).sec (a + b)).map (.mulLeft ℚ (single A i S.ϖ))).2 ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul p q))).imp
      fun _ => And.imp_right .symm
    rintro _ ⟨_, ⟨s, p, rfl⟩, _, ⟨t, q, rfl⟩, rfl⟩
    obtain ⟨r, m, e⟩ := S.cover p.2 q.2
    refine ⟨_, pure_mem (update_mem (a := a + b) (b := a + b) (s := s * t) (fun i => (A i).mul_mem (p.1 i) (q.1 i)) m (by simp)), ?_⟩
    simp only [LinearMap.mulLeft_apply, single_eq, ← map_mul, Pi.mulSingle, ← update_mul, _root_.one_mul, ← e]
    exact congrArg _ (update_eq_self i (s * t))

@[simp] theorem parts_ϖ (S : (A i).Parts) : (parts S).ϖ = single A i S.ϖ := rfl

theorem single_ideal {S : (A i).Parts} {p a s} (h : s ∈ S.ideal p a) : single A i s ∈ (parts S).ideal p (inc i a) :=
  subset_span ⟨_, ⟨mulSingle_mem ((S.isIdeal p).le a h), by simpa [inc_apply]⟩, rfl⟩

theorem ideal_le {S : (A i).Parts} {p} {V : Submodule ℚ (pi A).B}
    (h : ∀ b c, inc i b + c = a → ∀ s ∈ S.ideal p b, ∀ t ∈ (pi A).sec c, single A i s * t ∈ V) : (parts S).ideal p a ≤ V := span_le.2 <| by
  rintro _ ⟨s, m, rfl⟩
  rw [← update_eq_self i s, pure_update]
  exact h _ (fun k => if k.1 = i then 0 else a k) (by ext ⟨j, k⟩; by_cases z : j = i <;> simp [inc_apply, z]) _ m.2 _
    (pure_mem (update_mem m.1 (by simpa using! (A i).one_mem) (by simp +contextual)))

theorem kills {C : Type*} [Category* C] [Preadditive C] {N : (pi A).Mod C} {S : (A i).Parts} {p}
    (h : ∀ a b, ∀ s ∈ S.ideal p b, N.act a (a + inc i b) (single A i s) = 0) : N.Kills ((parts S).ideal p) := fun a d _ m =>
  (ideal_le (V := N.annihilator a (a + d)) (fun b c e s m t k => by
    have u : _ ∈ (pi A).hom (a + c) _ := Forms.mem_hom (single_mem ((S.isIdeal p).le b m))
    rw [← e, add_comm _ c, ← add_assoc]
    exact ⟨(pi A).degrees.mul_mem u (Forms.mem_hom k), by rw [N.act_mul u (Forms.mem_hom k), h _ _ s m, comp_zero]⟩) m).2

end

section
variable {R : Type} [Ring R] [Algebra ℚ R] (φ : ∀ i, (A i).B →ₐ[ℚ] R) (h : Pairwise fun i j => ∀ s t, Commute (φ i s) (φ j t))

def lift : (pi A).B →ₐ[ℚ] R :=
  let f := MonoidHom.noncommPiCoprod (fun i => (φ i).toMonoidHom) h
  have e {_ : DecidableEq ι} (s i t) : f (update s i t) = φ i t * f (update s i 1) := by
    rw [show update s i t = Pi.mulSingle i t * update s i 1 by simp [Pi.mulSingle, ← update_mul], map_mul, MonoidHom.noncommPiCoprod_mulSingle]; rfl
  liftAlgHom (A := fun i => (A i).B) ⟨f, fun s i x y => by rw [e, e s i x, e s i y, map_add, add_mul],
    fun s i c x => by rw [e, e s i x, map_smul, smul_mul_assoc]⟩ f.map_one f.map_mul

theorem lift_pure (s) : lift φ h (pure A s) = MonoidHom.noncommPiCoprod (fun i => (φ i).toMonoidHom) h s := PiTensorProduct.lift.tprod s

@[simp] theorem lift_single (s) : lift φ h (single A i s) = φ i s := (lift_pure ..).trans (MonoidHom.noncommPiCoprod_mulSingle ..)

theorem lift_comm {t} (k : ∀ i s, Commute t (φ i s)) (s) : Commute t (lift φ h s) := by
  induction s using PiTensorProduct.induction_on with
  | smul_tprod c s => exact (map_smul (lift φ h) c (pure A s)).symm ▸ .smul_right (lift_pure φ h s ▸ noncommProd_commute univ (fun i => φ i (s i)) (fun _ _ _ _ z => h z ..) _ fun i _ => k i _) c
  | add s t p q => exact (map_add (lift φ h) s t).symm ▸ p.add_right q

theorem lift_mem {G : Type} [AddCommMonoid G] (R : Forms G) (φ : ∀ i, (A i).B →ₐ[ℚ] R.B) (h) (d : ι → (κ → ℕ) → G)
    (m : ∀ i a, ∀ s ∈ (A i).sec a, φ i s ∈ R.sec (d i a)) : (pi A).sec a ≤ (R.sec (∑ i, d i fun k => a (i, k))).comap (lift φ h).toLinearMap := by
  rw [sec_eq, span_le]
  rintro _ ⟨s, k, rfl⟩
  suffices ∀ (T : Finset ι) z, T.noncommProd (fun i => φ i (s i)) z ∈ R.sec (∑ i ∈ T, d i fun k => a (i, k)) from
    Set.mem_of_eq_of_mem (s := R.sec _) (lift_pure φ h s) (this univ fun _ _ _ _ z => h z ..)
  intro T
  induction T using Finset.cons_induction with
  | empty => exact fun _ => R.one_mem
  | cons i T _ ih => intro; rw [noncommProd_cons, sum_cons]; exact R.mul_mem (m _ _ _ (k i)) (ih _)

end

def push (g : ι' → ι) : (ι' × κ → ℕ) →+ ι × κ → ℕ where
  toFun a := ∑ i, inc (g i) fun k => a (i, k)
  map_zero' := sum_eq_zero fun _ _ => map_zero _
  map_add' _ _ := (sum_congr rfl fun _ _ => map_add (inc _) _ _).trans sum_add_distrib

omit [Fintype ι] [DecidableEq κ] in
@[simp] theorem push_inc (g : ι' → ι) (i) (a : κ → ℕ) : push g (inc i a) = inc (g i) a :=
  (Fintype.sum_eq_single i fun _ h => by ext; simp [inc_apply, h]).trans (by simp [inc_apply])

variable [Fintype κ] (A)

def factor (i : ι) : (A i).Hom (pi A) (inc i) 1 := .ofStrict (single A i) single_mem fun k => ⟨(i, k), inc_single .., fun _ => rfl⟩

theorem factor_keeps (S : (A i).Parts) : (factor A i).Keeps S (parts S) := ⟨⟨1, 1, (pi A).one_mem, (pow_one _).trans (_root_.mul_one _).symm⟩, single_ideal⟩

variable {g : ι' → ι} (h : Injective g)

def pushHom : (pi fun i => A (g i)).B →ₐ[ℚ] (pi A).B := lift (fun i => single A (g i)) fun _ _ z => single_comm (h.ne z)

def hom : (pi fun i => A (g i)).Hom (pi A) (push g) 1 := .ofStrict (pushHom A h)
  (fun m => lift_mem (pi A).toForms _ _ (fun i => inc (g i)) (fun _ _ _ => single_mem) m)
  fun (i, k) => ⟨(g i, k), by rw [← inc_single, push_inc, inc_single], fun _ => lift_single (A := fun i => A (g i)) ..⟩

@[simp] theorem hom_single (i s) : (hom A h).φ (single _ i s) = single A (g i) s := lift_single (A := fun i => A (g i)) ..

theorem hom_keeps {i} (S : (A (g i)).Parts) : (hom A h).Keeps (parts (A := fun i => A (g i)) S) (parts S) :=
  ⟨⟨1, 1, (pi A).one_mem, by simp⟩, fun {p a _} m => ideal_le (V := ((parts S).ideal p (push g a)).comap (pushHom A h).toLinearMap) (fun b c e s m t k => by
    change (hom A h).φ _ ∈ (parts S).ideal p _
    rw [map_mul, hom_single, ← e, map_add, push_inc]; exact ((parts S).isIdeal p).mul_right (single_ideal m) ((hom A h).mem k)) m⟩

theorem hom_comm {ι₂ : Type} [Fintype ι₂] [DecidableEq ι₂] {f : ι₂ → ι} (k : Injective f) (z : ∀ i j, g i ≠ f j) (s t) :
    Commute ((hom A h).φ s) ((hom A k).φ t) := lift_comm _ _ (fun j _ => (lift_comm _ _ (fun i _ => single_comm (z i j).symm ..) s).symm) t

def unitDeg : (Unit × κ → ℕ) →+ κ → ℕ := ⟨⟨fun a k => a ((), k), rfl⟩, fun _ _ => rfl⟩

def unitHom (A : Nets κ n) : (pi fun _ : Unit => A).B →ₐ[ℚ] A.B := lift (A := fun _ : Unit => A) (fun _ => .id ℚ _) Subsingleton.pairwise

omit [Fintype κ] in
theorem unitHom_single (A : Nets κ n) (s) : unitHom A (single _ () s) = s := lift_single (A := fun _ : Unit => A) (fun _ => .id ℚ _) _ s

def unit (A : Nets κ n) : (pi fun _ : Unit => A).Hom A unitDeg 1 := .ofStrict (unitHom A)
  (fun m => by
    have := lift_mem (A := fun _ : Unit => A) A.toForms (fun _ => .id ℚ _) Subsingleton.pairwise (fun _ a => a) (fun _ _ _ h => h) m
    rwa [Fintype.sum_unique] at this)
  fun ((), k) => ⟨k, by ext; simp [unitDeg, Pi.single_apply], fun i => unitHom_single A (A.x k i)⟩

@[simp] theorem unit_single (A : Nets κ n) (s) : (unit A).φ (single _ () s) = s := unitHom_single A s

theorem unit_keeps {A : Nets κ n} (S : A.Parts) : (unit A).Keeps (parts (A := fun _ => A) (i := ()) S) S :=
  ⟨⟨1, 1, A.one_mem, by simp⟩, fun {p a _} m => ideal_le (V := (S.ideal p (unitDeg a)).comap (unitHom A).toLinearMap) (fun b c e s m t k => by
    change (unit A).φ _ ∈ S.ideal p _
    rw [map_mul, unit_single, ← e]; exact (S.isIdeal p).mul_right m ((unit A).mem k)) m⟩

end pi

def piForm [Fintype κ] (V : ι → ℕ) (ν : ι → ((κ → ℕ) → ℝ) →ₗ[ℝ] ℝ) : ((ι × κ → ℕ) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a ∈ Fintype.piFinset fun i => window κ (V i), (∏ i, ν i (Pi.single (a i) 1)) • .proj (uncurry a)

end SteinbergForms.Lifting.Nets
