import Gln.GaussianModel.SteinbergForms.Minors.Cocycle.FlagChoices
import Gln.GaussianModel.SteinbergForms.Minors.Cocycle.CochainAverage
import Gln.GaussianModel.SteinbergForms.Minors.Cocycle.LeadingTermCancellation

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergForms.Lam Finset
open SteinbergForms.Hs (pt over_pt stab)
open SteinbergRankThree.Bundles (lg)
open ExteriorAlgebra (ι algebraMapInv)
open scoped NNReal MatrixGroups Matrix

variable {m d d' : ℕ} {J X Y : Type}

variable (m J) in
abbrev Forms := ExteriorAlgebra ℝ (affine J (Fin (m + 1)))

abbrev contract (p : Pos J (Fin (m + 1))) : Module.End ℝ (Forms m J) := CliffordAlgebra.contractLeft (.proj p ∘ₗ Submodule.subtype _)

variable [SteinbergRankThree.Datum] {S S' : Set (J × Fin (m + 1))} {p : Pos J (Fin (m + 1))} {δ : J → SL(m + 1, ℚ_[ℓ])}

theorem tame_pt (j : J) : Tame (coords J (Fin (m + 1))) fun p => pt (p j) := by
  refine ⟨⟨_, fun _ => mem_region_iff_height.1 (over_pt _).mem_region⟩, fun a => ?_⟩
  choose q e using fun k => exists_rat_log_eq ((Hs.corner k).form a)
  exact (IsPiecewiseLinear₃.sum univ fun k _ => (IsPiecewiseLinear₃.coord j k).smul (q k)).congr fun p => by simp [(over_pt (p j)).log_form_eq_sum, e, mul_comm]

theorem size_mem_affine (j : J) {a : Row m} (n : a ≠ 0) : (fun p => lb (size (pt (p j)) a)) ∈ affine J (Fin (m + 1)) := by
  have k (a) : (fun p => lg ((pt (p j)).form a)) ∈ affine J (Fin (m + 1)) := by
    convert sum_mem (t := univ) fun k _ => (affine J _).smul_mem (lg ((Hs.corner k).form a)) (Submodule.subset_span ⟨some (j, k), rfl⟩) using 2 with p
    simp [(over_pt (p j)).log_form_eq_sum, Pos.cone, mul_comm]
  convert sub_mem (k a) (Submodule.smul_mem _ (m + 1 : ℝ)⁻¹ (sum_mem (t := univ) fun i _ => k (Pi.single i 1))) using 2 with p
  rw [lb_size _ n, (over_pt _).orth.canon_eq]; simp [lb, lg, Real.logb_prod, sub_eq_add_neg]

@[simps] def unitAt (j : J) (α : SL(m + 1, ℚ_[ℓ])) : affine J (Fin (m + 1)) :=
  ⟨fun p => lb (size (α • pt (p j)) lastRow), by simpa only [size_smul] using size_mem_affine j (vecMul_ne_zero lastRow_ne_zero α)⟩

def faceStabiliser (S : Set (J × Fin (m + 1))) : Subgroup (J → SL(m + 1, ℚ_[ℓ])) := ⨅ s ∈ S, (stab s.2).comap (Pi.evalMonoidHom _ s.1)

theorem mem_faceStabiliser : δ ∈ faceStabiliser S ↔ ∀ j k, (j, k) ∈ S → δ j ∈ stab k := by simp [faceStabiliser, Subgroup.mem_iInf]

theorem faceStabiliser_anti (h : S ⊆ S') : faceStabiliser S' ≤ faceStabiliser S := biInf_mono h

theorem spread_of_faceStabiliser (h : δ ∈ faceStabiliser p.face) (j) : spread (δ j • pt (p j)) (pt (p j)) = 1 := (over_pt _).spread_smul (mem_faceStabiliser.1 h j)

variable (m J) in
def unitLogs : Set ((J → SL(m + 1, ℚ_[ℓ])) → affine J (Fin (m + 1))) :=
  insert (fun _ => affineOne _ _) {u | ∃ j α β, (fun δ => unitAt j (α * (δ j)⁻¹) - unitAt j (β * (δ j)⁻¹)) = u}

variable (m J) in
def unitForms : Subalgebra ℝ ((J → SL(m + 1, ℚ_[ℓ])) → Forms m J) := Algebra.adjoin ℝ ((ι ℝ ∘ ·) '' unitLogs m J)

theorem ι_mem_unitForms {u} (h : u ∈ unitLogs m J) : (fun δ => ι ℝ (u δ)) ∈ unitForms m J := Algebra.subset_adjoin ⟨u, h, rfl⟩

@[elab_as_elim] theorem unitForms_induction {P : _ → Prop} {ω} (h : ω ∈ unitForms m J) (one : P 1) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : ℝ) x, P x → P (c • x)) (mul : ∀ u ∈ unitLogs m J, ∀ x ∈ unitForms m J, P x → P (ι ℝ ∘ u * x)) : P ω := by
  refine Submodule.span_induction (fun x k => ?_) (by simpa using smul 0 1 one) (fun x y _ _ => add x y) (fun c x _ => smul c x) ((Algebra.adjoin_eq_span ..).le h)
  induction k using Submonoid.closure_induction_left with
  | one => exact one
  | mul_left _ u x k i => obtain ⟨u, h, rfl⟩ := u; exact mul u h x ((Algebra.adjoin_eq_span ..).ge (Submodule.subset_span k)) i

theorem exists_scalar {ω} (h : ω ∈ unitForms m J) : ∃ c, ∀ δ, algebraMapInv (ω δ) = c :=
  unitForms_induction h ⟨1, by simp⟩ (fun _ _ ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by simp [h, k]⟩) (fun c _ ⟨a, h⟩ => ⟨c * a, by simp [h]⟩)
    fun _ _ _ _ _ => ⟨0, by simp [algebraMapInv]⟩

theorem exists_linear {ω} (h : ω ∈ unitForms m J) : ∃ u ∈ Submodule.span ℝ (unitLogs m J), ∀ δ p, algebraMapInv (contract p (ω δ)) = (u δ).1 p :=
  unitForms_induction h ⟨0, by simp⟩ (fun _ _ ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, add_mem a b, by simp [h, k]⟩)
    (fun c _ ⟨_, a, h⟩ => ⟨_, Submodule.smul_mem _ c a, by simp [h]⟩) fun u h _ k _ =>
      let ⟨c, e⟩ := exists_scalar k
      ⟨_, Submodule.smul_mem _ c (Submodule.subset_span h), by simp [CliffordAlgebra.contractLeft_ι_mul, e, mul_comm]; simp [algebraMapInv]⟩

variable (M : Mesh J (Fin (m + 1))) (φ : X → J → SL(m + 1, ℚ_[ℓ]))

def glued (S : Set (J × Fin (m + 1))) : Subalgebra ℝ (X → Forms m J) where
  carrier := {F | ∀ s : Finset X, ∃ ω ∈ unitForms m J, ∀ x ∈ s, φ x ∈ faceStabiliser S → F x = ω (φ x)}
  mul_mem' h k s := let ⟨⟨_, a, e⟩, _, b, f⟩ := And.intro (h s) (k s); ⟨_, mul_mem a b, by simp +contextual [e, f]⟩
  add_mem' h k s := let ⟨⟨_, a, e⟩, _, b, f⟩ := And.intro (h s) (k s); ⟨_, add_mem a b, by simp +contextual [e, f]⟩
  algebraMap_mem' r _ := ⟨_, algebraMap_mem _ r, fun _ _ _ => rfl⟩

structure IsClass (d : ℕ) (z : X → Pos J (Fin (m + 1)) → List (J → Fin (m + 1)) → Forms m J) : Prop where
  poly (x l) : (z x · l) ∈ M.poly _ (d + 1 - l.length)
  closed (x) (p : _) : z x p ∈ chainMaps _ (contract p)
  glued (p : _) (l) : (z · p l) ∈ glued φ (p.face ∪ hull l)

variable {M φ} {F : X → Forms m J}

theorem glued_mono (l : S ⊆ S') : glued φ S ≤ glued φ S' := fun _ h s => (h s).imp fun _ => .imp_right fun e x k t => e x k (faceStabiliser_anti l t)

theorem glued_comp (h : F ∈ glued φ S) (f : Y → X) : F ∘ f ∈ glued (φ ∘ f) S := fun s => by
  classical exact (h (s.image f)).imp fun _ => .imp_right fun e x k => e _ (mem_image_of_mem f k)

theorem contract_glued (l : p.face ⊆ S) (h : F ∈ glued φ S) : contract p ∘ F ∈ glued φ S := fun s => by
  obtain ⟨ω, h, e⟩ := h s
  suffices ∃ τ ∈ unitForms m J, ∀ δ ∈ faceStabiliser S, contract p (ω δ) = τ δ from this.imp fun _ => .imp_right fun f => by simp +contextual [e, f]
  refine unitForms_induction h ⟨0, by simp⟩ (fun _ _ ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, add_mem a b, by simp +contextual [h, k]⟩)
    (fun c _ ⟨_, a, h⟩ => ⟨_, Subalgebra.smul_mem _ a c, by simp +contextual [h]⟩) fun u h x k ⟨y, a, e⟩ => ?_
  have f (δ) (s : δ ∈ faceStabiliser S) : (u δ).1 p = (u 1).1 p := by
    obtain rfl | ⟨j, α, β, rfl⟩ := h
    · rfl
    have := size_congr (spread_of_faceStabiliser (faceStabiliser_anti l (inv_mem s)) j)
    simp_all [mul_smul, size_smul α, size_smul β]
  exact ⟨_, sub_mem (Subalgebra.smul_mem _ k ((u 1).1 p)) (mul_mem (Algebra.subset_adjoin ⟨u, h, rfl⟩) a), fun δ s => by
    simp [CliffordAlgebra.contractLeft_ι_mul, e δ s, f δ s]⟩

theorem isClass_one : IsClass M φ 0 fun _ _ l => if l.length = 1 then 1 else 0 where
  poly _ l := by split; exacts [Mesh.poly_mono (Mesh.const_mem _), zero_mem _]
  closed _ p := by simpa [Node.value_one] using Node.value_closed (n := fun _ => ⟨0, 0, 0⟩) (by simp) 1 false
  glued _ l := by split; exacts [one_mem _, zero_mem _]

theorem IsClass.cup {z w} (h : IsClass M φ d z) (k : IsClass M φ d' w) : IsClass M φ (d + d') fun x p => cup (z x p) (w x p) where
  poly x _ := cup_mem_fun fun _ _ _ e => Mesh.poly_mono (Mesh.mul_mem (h.poly x _) (k.poly x _)) (by simp [e]; omega)
  closed x p := cup_closed (h.closed x p) (k.closed x p)
  glued p _ := cup_mem_fun (V := (Minors.glued φ _).toSubmodule) fun _ _ _ e => Subalgebra.mul_mem _
    (glued_mono (Set.union_subset_union_right _ (hull_mono (by simp [e]))) (h.glued p _))
    (glued_mono (Set.union_subset_union_right _ (hull_mono (by simp [e]))) (k.glued p _))

end SteinbergForms.Minors
