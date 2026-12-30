import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Jets
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Defs
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

noncomputable section

namespace RamanujanBound.Symbols

open TensorProduct Variety Covering

variable {k Λ Γ U V W : Type} [Field k] {X : Variety k} [Group Γ] {C : X.Covering Γ} [Ring Λ] [Algebra k Λ] {g h : X.G}
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable (C) in
structure Column (ρ : Γ → Λ) (g : X.G) where
  n : ℕ
  u : Fin n → C.Germs (X.A ⊗[k] Λ)
  u_mem (i) : u i ∈ C.formal (X.const Λ) g
  u_shift (γ i) : C.shift γ (u i) = u i * constant C (ρ γ⁻¹)
  value (q : Spot C) : ∃ x ∈ X.deg g, x ∉ q.pt.ideal ∧ ∃ v w : Fin n → Λ, ∑ i, w i * v i = 1 ∧ ∀ i, u i - C.toGerms (x ⊗ₜ v i) ∈ q.near 1

theorem change_near (f : V →ₗ[k] W) {q : Spot C} {j φ} (h : φ ∈ q.near j) : change C f φ ∈ q.near j :=
  mem_near.2 fun n => Submodule.smul_top_le_comap_smul_top _ ((f.baseChange X.A).lTensor _) (mem_near.1 h n)

theorem sum_value {n x} {q : Spot C} (f : Fin n → V →ₗ[k] W) {u : Fin n → _} {v : Fin n → V} (h : ∀ i, u i - C.toGerms (x ⊗ₜ v i) ∈ q.near 1) :
    ∑ i, change C (f i) (u i) - C.toGerms (x ⊗ₜ ∑ i, f i (v i)) ∈ q.near 1 := by
  simpa only [map_sub, change_toGerms, Finset.sum_sub_distrib, tmul_sum, map_sum] using sum_mem (t := .univ) fun i _ => change_near (f i) (h i)

theorem exists_column [IsAlgClosed k] [X.Projective] {ρ : Γ → Λ} (H : ∀ x ∈ C.Z, ∃ c : X.Form, c.val ∉ x.ideal ∧ Nonempty (C.Factorisation ρ c)) :
    ∃ g, X.Generated g ∧ Nonempty (Column C ρ g) := by
  classical
  obtain ⟨n, c, F, cover⟩ := exists_forms_of_closed (isClosed_zeros C.I) H
  replace F a := (F a).some
  obtain ⟨h, amp⟩ := X.exists_ample
  obtain ⟨j, gen, gens⟩ := (amp.generated.and (Filter.eventually_all.2 fun a => amp.eventually_generated ((F a).deg - (c a).deg))).exists
  choose m z hz irr using fun a => (gens a).exists_forms
  let ι := Σ a : Σ a, Fin (m a), Fin (F a.1).n
  let u (i : ι) := z _ i.1.2 • (F _).coord i.2
  have hu (i : ι) : u i ∈ C.formal (X.const Λ) (j • h) := smul_mem_formal (hz ..) ((F _).coord_mem _)
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, gen, ⟨_, fun i => u (e i), fun _ => hu _, fun γ i => by simp only [u, map_smul, (F _).coord_shift, smul_mul_assoc, constant_apply], fun q => ?_⟩⟩
  obtain ⟨x, hx, nx⟩ := gen q.pt
  obtain ⟨a, na⟩ := cover _ q.mem
  obtain ⟨b, nb⟩ := (irr_le_radical_span fun b => ⟨_, _, hz a b⟩).1 (irr a) q.pt
  have nc := q.pt.isPrime.mul_notMem nb na
  choose v hv using fun i => exists_value (hu i) hx nx
  choose w hw using fun i => exists_value (q := q) (smul_mem_formal hx ((F a).frame_mem i) rfl) (X.mul_mem (hz a b) (c a).mem) nc
  refine ⟨x, hx, nx, fun i => v (e i), fun i => Pi.single (M := fun a : Σ a, Fin (m a) => Fin (F a.1).n → Λ) ⟨a, b⟩ w (e i).1 (e i).2, ?_, fun _ => hv _⟩
  rw [e.sum_comp fun i => Pi.single (M := fun a : Σ a, Fin (m a) => Fin (F a.1).n → Λ) ⟨a, b⟩ w i.1 i.2 * v i, Fintype.sum_sigma,
    Fintype.sum_eq_single ⟨a, b⟩ fun _ n => by simp [n], eq_comm, ← sub_eq_zero]
  simp only [Pi.single_eq_same]
  refine value_eq_zero (q.pt.isPrime.mul_notMem nx nc) ?_
  convert sum_mem (t := .univ) fun i _ => add_mem (near_mul (hw i) (u ⟨⟨a, b⟩, i⟩)) (mul_near ((z a b * (c a).val) • constant C (w i)) (hv ⟨⟨a, b⟩, i⟩)) using 1
  simp only [toGerms_tmul, sub_mul, mul_sub, sub_add_sub_cancel, u, smul_mul_smul_comm, Finset.sum_sub_distrib, ← Finset.smul_sum, (F a).frame_coord,
    map_sub, map_sum, map_mul]
  module

section
variable (σ : V →ₗ[k] C.Germs (X.A ⊗[k] W))

def subst : C.Germs (X.A ⊗[k] V) →ₗ[X.A] C.Germs (X.A ⊗[k] W) := C.bind (σ.liftBaseChange X.A)

theorem subst_toGerms (a v) : subst σ (C.toGerms (a ⊗ₜ v)) = a • σ v := by simp [subst]

theorem eq_subst {τ : X.A ⊗[k] V →ₗ[X.A] _} (h : ∀ v, τ (1 ⊗ₜ v) = σ v) (φ) : C.bind τ φ = subst σ φ :=
  congrArg (C.bind · φ) ((LinearMap.liftBaseChangeEquiv X.A).symm_apply_eq.1 (LinearMap.ext h))

theorem subst_change (f : U →ₗ[k] V) (φ) : subst σ (change C f φ) = subst (σ ∘ₗ f) φ := (bind_mapGerms ..).trans (eq_subst _ (by simp) φ)

theorem subst_subst (τ : U →ₗ[k] C.Germs (X.A ⊗[k] V)) (φ) : subst σ (subst τ φ) = subst ((subst σ).restrictScalars k ∘ₗ τ) φ :=
  (bind_bind ..).trans (eq_subst _ (by simp [subst]) φ)

theorem subst_mem {φ} (hσ : ∀ v, σ v ∈ C.formal (X.const W) h) (hφ : φ ∈ C.formal (X.const V) g) : subst σ φ ∈ C.formal (X.const W) (g + h) :=
  bind_mem (M := X.const V) (N := X.const W) (fun _ _ m => constDeg_induction m (fun _ a v => smul_mem_formal a (hσ v))
    fun _ _ a b => by rw [map_add]; exact add_mem a b) hφ

theorem shift_subst {f : V →ₗ[k] V} {f' : W →ₗ[k] W} {γ φ} (hσ : ∀ v, C.shift γ (σ (f v)) = change C f' (σ v)) (hφ : C.shift γ φ = change C f φ) :
    C.shift γ (subst σ φ) = change C f' (subst σ φ) := by
  rw [subst, shift_bind, hφ, change, change, bind_mapGerms, mapGerms_bind]
  exact (eq_subst ((change C f').restrictScalars k ∘ₗ σ) (by simpa) φ).trans (eq_subst _ (by simp [change]) φ).symm

theorem subst_eq_mul {σ : Λ →ₗ[k] C.Germs (X.A ⊗[k] Λ)} {ψ χ} (h : ∀ v, σ v = ψ * constant C v * χ) (φ) : subst σ φ = ψ * φ * χ := by
  rw [subst, mul_bind (σ := C.toGerms ∘ₗ .id) (ψ := ψ) (χ := χ) fun m => ?_, ← mapGerms_eq_bind, mapGerms_id]
  induction m with
  | tmul a v => simp [h, toGerms_tmul]
  | add _ _ a b => simp only [map_add, a, b, mul_add, add_mul]

end

variable {ρ : Γ →* Λ} {c : X.Form} (F : C.Factorisation ρ c)

def ofMatrix : (Fin F.n × Fin F.n → Λ) →ₗ[k] C.Germs (X.A ⊗[k] Λ) :=
  ∑ i, .mulRight k (F.coord i.2) ∘ₗ .mulLeft k (F.frame i.1) ∘ₗ (constant C).toLinearMap ∘ₗ LinearMap.proj (φ := fun _ : Fin F.n × Fin F.n => Λ) i

theorem ofMatrix_apply (u) : ofMatrix F u = ∑ i : Fin F.n × Fin F.n, F.frame i.1 * constant C (u i) * F.coord i.2 := LinearMap.sum_apply ..

theorem ofMatrix_mem (u) : ofMatrix F u ∈ C.formal (X.const Λ) c.deg := by
  rw [ofMatrix_apply]
  exact sum_mem fun i _ => mul_mem_formal (mul_mem_formal (F.frame_mem i.1) (constant_mem (u i)) rfl) (F.coord_mem i.2)

theorem shift_ofMatrix (γ u) : C.shift γ (ofMatrix F u) = change C (.mulRight k (ρ γ⁻¹) ∘ₗ .mulLeft k (ρ γ)) (ofMatrix F u) := by
  rw [← change_change, ← constant_mul, ← mul_constant, ofMatrix_apply]
  simp only [map_sum, shift_mul, F.frame_shift, F.coord_shift, ← constant_apply, shift_constant, Finset.mul_sum, Finset.sum_mul, mul_assoc]

def toMatrix (x : Λ) : C.Germs (X.A ⊗[k] (Fin F.n × Fin F.n → Λ)) :=
  ∑ i : Fin F.n × Fin F.n, change C (.single k (fun _ => Λ) i) (F.coord i.1 * constant C x * F.frame i.2)

theorem toMatrix_add (x y) : toMatrix F (x + y) = toMatrix F x + toMatrix F y := by
  simp only [toMatrix, map_add, mul_add, add_mul, Finset.sum_add_distrib]

theorem toMatrix_mem (x) : toMatrix F x ∈ C.formal (X.const (Fin F.n × Fin F.n → Λ)) c.deg :=
  Submodule.sum_mem _ fun i _ => change_mem _ (mul_mem_formal (mul_mem_formal (F.coord_mem i.1) (constant_mem x) rfl) (F.frame_mem i.2))

theorem shift_toMatrix {γ x y} (h : y * ρ γ = ρ γ * x) : C.shift γ (toMatrix F y) = toMatrix F x := by
  obtain rfl : x = ρ γ⁻¹ * (y * ρ γ) := by rw [h, ← mul_assoc, ← map_mul]; simp
  simp only [toMatrix, map_sum, shift_change, shift_mul, F.frame_shift, F.coord_shift, ← constant_apply, shift_constant, map_mul, mul_assoc]

theorem subst_toMatrix (x) : subst (ofMatrix F) (toMatrix F x) = C.toGerms ((c.val ^ 2) ⊗ₜ x) := by
  have (i : Fin F.n × Fin F.n) φ : subst (ofMatrix F) (change C (.single k (fun _ => Λ) i) φ) = F.frame i.1 * φ * F.coord i.2 := by
    rw [subst_change, subst_eq_mul fun v => ?_]
    rw [LinearMap.comp_apply, ofMatrix_apply, Fintype.sum_eq_single i fun _ n => by simp [n]]; simp
  trans (∑ i, F.frame i * F.coord i) * constant C x * ∑ i, F.frame i * F.coord i
  · rw [Finset.sum_mul, Finset.sum_mul_sum]; simp only [toMatrix, map_sum, this, Fintype.sum_prod_type, mul_assoc]
  · simp [F.frame_coord, toGerms_tmul, sq, mul_smul]

end RamanujanBound.Symbols
