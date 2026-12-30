import Gln.GaussianModel.Varieties.Relation.Defs

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open GaussianCohomology GaussianFoundations.Laurent RamanujanBound Jets Function TensorProduct Omega

section
variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

def ev (l : A →ₗ[k] k) : A ⊗[k] B →ₗ[k] B := (TensorProduct.lid k B).toLinearMap ∘ₗ l.rTensor B

@[simp] theorem ev_tmul (l : A →ₗ[k] k) (a) (b : B) : ev l (a ⊗ₜ b) = l a • b := rfl

theorem eq_of_ev {y z : A ⊗[k] B} (h : ∀ l, ev l y = ev l z) : y = z := by
  classical
  exact (equivFinsuppOfBasisLeft (.ofVectorSpace k A)).injective (Finsupp.ext fun i => by simp only [equivFinsuppOfBasisLeft_apply]; exact h _)

theorem mem_baseChange {R : Type} [Ring R] [Algebra k R] {V : Submodule k B} {z : R ⊗[k] B} : z ∈ V.baseChange R ↔ ∀ l, ev l z ∈ V := by
  have h (l) : ev l (V.mkQ.lTensor R z) = V.mkQ (ev l z) := z.inductionOn (by simp) fun _ _ a b => by simp only [map_add, a, b]
  refine (lTensor_exact R (LinearMap.exact_subtype_mkQ V) V.mkQ_surjective z).symm.trans ⟨fun e l => ?_, fun m => eq_of_ev (by simpa [h] using m)⟩
  simpa [e] using (h l).symm

theorem exists_coord {β : Type} {V : Submodule k B} (b : Module.Basis β k V) (p) : ∃ φ : B →ₗ[k] k, ∀ v : V, φ v = b.repr v p :=
  (LinearMap.exists_extend (b.coord p)).imp fun _ => LinearMap.congr_fun

theorem forall_sum_mem {β : Type} [Fintype β] {V : Submodule k B} (b : Module.Basis β k V) {U : Submodule k A} {v : β → A} :
    (∀ φ : B →ₗ[k] k, ∑ p, φ (b p) • v p ∈ U) ↔ ∀ p, v p ∈ U := by
  classical
  exact ⟨fun h p => have ⟨φ, e⟩ := exists_coord b p; by simpa [e, Finsupp.single_apply] using h φ, fun h φ => sum_mem fun p _ => U.smul_mem _ (h p)⟩

end

variable {R κ : Type} [OpField R] [Algebra Qbar R] {S : Blocks} (n a g : ℕ) (δ : ℕ → ℝ)

theorem ev_expand (l d) (k : κ) (s : _ → R ⊗[Qbar] S.Ring) : ev l (expand d k s) = ∑ p, ev l (s (k, p)) ⊗ₜ (S.basis d p).1 := by
  simp only [expand, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, LinearMap.proj_apply]
  exact Finset.sum_congr rfl fun p _ => (s (k, p)).inductionOn (by simp [smul_tmul']) fun _ _ a b => by simp only [map_add, a, b, add_tmul]

theorem ev_contract (l d φ) (k : κ) (s : _ → R ⊗[Qbar] S.Ring) : ev l (contract d φ s k) = ∑ p, φ (ev l (s (k, p))) • (S.basis d p).1 := by
  simp only [contract, LinearMap.pi_apply, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, LinearMap.proj_apply]
  exact Finset.sum_congr rfl fun p _ => (s (k, p)).inductionOn (by simp [smul_smul, mul_comm]) fun _ _ a b => by simp only [map_add, a, b, add_smul]

def steps : ℕ → List (ℕ × ℝ)
  | 0 => [(g, δ 0)]
  | l + 1 => (a + a, δ (l + 1)) :: steps l

theorem length_steps (a g δ l) : (steps a g δ l).length = l + 1 := by induction l <;> simp [steps, *]

theorem steps_congr {a g δ δ'} (l) (h : ∀ j ≤ l, δ j = δ' j) : steps a g δ l = steps a g δ' l := by induction l <;> grind [steps]

abbrev Thick := {δ : ℕ → ℝ // ∀ j, δ j ∈ Set.Ioc (0 : ℝ) 1}

instance : Inhabited Thick := ⟨1, by simp⟩

variable (S) in
abbrev Middle (l : ℕ) := Fin l → S.Index (S.degree n (a + a))

variable (S) in
def middle : Module.Basis (S.Index (S.degree n (a + a))) Qbar ((S.var Qbar).deg (a • (S.embedded Qbar).unit (S.units n) + a • (S.embedded Qbar).unit (S.units n))) :=
  (S.basis _).map (.ofEq _ _ (congrArg (S.var Qbar).deg (by rw [← add_nsmul]; rfl)))

variable (S) in
def Chained (l : ℕ) (v : Middle S n a l → S.Ring ⊗[Qbar] S.Ring) : Prop := IsChain (X := S.var Qbar) (fun j => S.thick n (δ j)) (middle S n a) l v

abbrev tower (l : ℕ) (V : Sub S R) : Sub S R := (steps a g δ l).foldr (fun s => Sub.Ω n s.1 s.2) V

theorem exists_tower (V : Sub S R) (l : ℕ) : ∃ i : Middle S n a l × V.ι × S.Index (S.degree n g) ≃ (tower n a g δ l V).ι, ∀ s, s ∈ (tower n a g δ l V).val ↔
    (∀ w φ, contract _ φ (fun x => s (i (w, x))) ∈ V.val) ∧ ∀ k r, Chained S n a δ l fun w => ev r (expand _ k fun x => s (i (w, x))) := by
  have mem {κ : Type} (d I) (V : Submodule R (κ → _)) (s) : s ∈ omega (S := S) d I V ↔ (∀ φ, contract d φ s ∈ V) ∧ ∀ k r, ev r (expand d k s) ∈ I := by
    simp only [Omega.omega, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, mem_baseChange, Submodule.restrictScalars_mem]
  induction l with
  | zero => exact ⟨.uniqueProd .., fun s => (mem _ _ V.val s).trans (and_congr (forall_const _).symm (forall₂_congr fun _ _ => (forall_const _).symm))⟩
  | succ l ih =>
    obtain ⟨i, h⟩ := ih
    refine ⟨⟨fun x => (i (Fin.tail x.1, x.2), x.1 0), fun y => (Fin.cons y.2 (i.symm y.1).1, (i.symm y.1).2), fun _ => by simp, fun y => Prod.ext (by simp) rfl⟩,
      fun (s : (tower n a g δ l V).ι × _ → _) => (mem _ _ (tower n a g δ l V).val s).trans ?_⟩
    simp only [h, forall_and, and_assoc, Equiv.coe_fn_mk]
    refine and_congr ?_ ?_
    · have k (φ w φ') : contract (S.degree n g) φ' (fun x => contract _ φ s (i (w, x))) = ∑ p, φ' (S.basis _ p) • contract _ φ fun x => s (i (w, x), p) :=
        funext fun k => eq_of_ev fun r => by
          simp only [ev_contract, Finset.sum_apply, map_sum, Pi.smul_apply, map_smul, Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm])
      simp only [k, ← V.val.restrictScalars_mem Qbar, forall_sum_mem]
      exact ⟨fun h w φ => h φ _ _, fun h φ w p => h (Fin.cons p w) φ⟩
    have t (x y : S.Ring) : ((S.var Qbar).fst (S.var Qbar)).ring x * ((S.var Qbar).snd (S.var Qbar)).ring y = x ⊗ₜ[Qbar] y :=
      (Algebra.TensorProduct.tmul_mul_tmul x 1 1 y).trans (by rw [mul_one, one_mul])
    have key (σ : _ → _ → S.Index (S.degree n g) → S.Ring) : Chained S n a δ (l + 1) (fun w => ∑ q, σ (w 0) (Fin.tail w) q ⊗ₜ (S.basis _ q).1) ↔
        (∀ w q, ∑ p, σ p w q ⊗ₜ (S.basis _ p).1 ∈ S.thick n (δ (l + 1))) ∧
          ∀ φ : S.Ring →ₗ[Qbar] Qbar, Chained S n a δ l fun w => ∑ q, (∑ p, φ (σ p w q) • (S.basis _ p).1) ⊗ₜ (S.basis _ q).1 := by
      refine forall_and.trans (and_congr (forall_comm.trans (forall_congr' fun w => Iff.trans (forall_congr' fun (φ : S.Ring →ₗ[Qbar] Qbar) => iff_of_eq (congrArg (· ∈ _) ?_))
        (forall_sum_mem (S.basis (S.degree n g)) (U := (S.thick n (δ (l + 1))).restrictScalars Qbar)))) (forall_congr' fun (φ : S.Ring →ₗ[Qbar] Qbar) =>
          iff_of_eq (congrArg (Chained S n a δ l) (funext fun w => ?_)))) <;> refine (Finset.sum_congr rfl fun _ _ => t ..).trans ?_
      · change ∑ p, TensorProduct.rid Qbar S.Ring (φ.lTensor S.Ring (∑ q, σ p w q ⊗ₜ (S.basis _ q).1)) ⊗ₜ[Qbar] (S.basis _ p).1 = _
        simp only [map_sum, sum_tmul, Finset.smul_sum]; exact Finset.sum_comm
      · change ∑ p, (S.basis _ p).1 ⊗ₜ[Qbar] ev φ (∑ q, σ p w q ⊗ₜ (S.basis _ q).1) = _
        simp only [map_sum, sum_tmul, tmul_sum, smul_tmul, ev_tmul]; exact Finset.sum_comm
    simp only [ev_expand, ev_contract, fun k r => key fun p w q => ev r (s (i (w, k, q), p))]
    exact ⟨fun h k r => ⟨fun _ _ => h.2 _ _, fun φ => h.1 φ k r⟩, fun h => ⟨fun φ k r => (h k r).2 φ, i.surjective.forall.2 fun x r => (h x.2.1 r).1 x.1 x.2.2⟩⟩

end GaussianVarieties.Class
