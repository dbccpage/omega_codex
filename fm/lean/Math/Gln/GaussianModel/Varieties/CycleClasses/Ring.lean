import Gln.GaussianModel.Varieties.CycleClasses.Bounds

noncomputable section

namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Germs
open scoped GaussianCohomology.ClassSpace GaussianCohomology.CorrespondenceSpace

variable {F F' R : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R]
  {X Y Z : Variety Qbar} {S T U : Blocks} [e : Embedded X S] [Embedded Y T] [Embedded Z U] {γ : Germs F R}
  {x x' : ℕ → ClassSpace X R} {y : ℕ → ClassSpace Y R} {a a' : Λ X γ} {b : Λ Y γ} (f : Map Y X) [f.Linear] [f.Moderate]

namespace Λ

variable (X γ) in
theorem exists_mul : ∃ g : Λ X γ →L[ℝ] Λ X γ →L[ℝ] Λ X γ, ∀ x a y b, γ.LimCl x a → γ.LimCl y b → γ.LimCl (fun i => x i * y i) (g a b) :=
  by simpa only [LinearMap.mul_apply'] using exists_bilinear (γ := γ) (fun _ => LinearMap.mul ℝ (ClassSpace X R)) fun _ _ a b => a.mul b

variable (X γ) in
@[irreducible] def mulL : Λ X γ →L[ℝ] Λ X γ →L[ℝ] Λ X γ := (exists_mul X γ).choose

private theorem lim_mul (h : γ.LimCl x a) (h' : γ.LimCl x' a') : γ.LimCl (fun i => x i * x' i) (mulL X γ a a') := by
  rw [mulL]; exact (exists_mul X γ).choose_spec _ _ _ _ h h'

instance instCommRing : CommRing (Λ X γ) where
  __ : AddCommGroup (Λ X γ) := inferInstance
  one := γ.limCl fun _ => 1
  mul a b := mulL X γ a b
  mul_assoc a b c := (lim_mul (lim_mul a.lim b.lim) c.lim).unique (lim_mul a.lim (lim_mul b.lim c.lim)) fun _ => mul_assoc ..
  mul_comm a b := (lim_mul a.lim b.lim).unique (lim_mul b.lim a.lim) fun _ => mul_comm ..
  one_mul a := (lim_mul BoundedCl.one.lim a.lim).unique a.lim fun _ => one_mul _
  mul_one a := (lim_mul a.lim BoundedCl.one.lim).unique a.lim fun _ => mul_one _
  left_distrib a := (mulL X γ a).map_add
  right_distrib := (mulL X γ).map_add₂
  zero_mul := (mulL X γ).map_zero₂
  mul_zero a := (mulL X γ a).map_zero

@[simp] theorem mulL_apply (a b : Λ X γ) : mulL X γ a b = a * b := rfl

instance : Algebra ℝ (Λ X γ) := .ofModule (mulL X γ).map_smul₂ fun c x => (mulL X γ x).map_smul c

instance instIsTopologicalRing : IsTopologicalRing (Λ X γ) where continuous_mul := (mulL X γ).continuous₂

variable (γ)

theorem exists_pull : ∃ g : Λ X γ →ₐ[ℝ] Λ Y γ, ∀ x a, γ.LimCl x a → γ.LimCl (fun i => ClassSpace.pull f (x i)) (g a) :=
  have ⟨g, h⟩ := exists_linear (γ := γ) (fun _ => (ClassSpace.pull f).toLinearMap) fun _ => .pull f
  ⟨.ofLinearMap g.toLinearMap ((h _ _ BoundedCl.one.lim).unique BoundedCl.one.lim fun _ => ClassSpace.pull_one f)
    fun a b => (h _ _ (lim_mul a.lim b.lim)).unique (lim_mul (h _ _ a.lim) (h _ _ b.lim)) fun _ => ClassSpace.pull_mul .., h⟩

theorem exists_push : ∃ g : Λ Y γ →L[ℝ] Λ X γ, ∀ x a, γ.LimCl x a → γ.LimCl (fun i => (S.volAt (γ.n i) / T.volAt (γ.n i)) • ClassSpace.push f (x i)) (g a) :=
  exists_linear (fun i => (S.volAt (γ.n i) / T.volAt (γ.n i)) • (ClassSpace.push f).toLinearMap) fun _ => .push f

variable (X) in
theorem exists_chi : ∃ g : Λ X γ →L[ℝ] ℝ, ∀ x a, γ.LimCl x a → Tendsto (fun i => ClassSpace.chi (x i) / S.volAt (γ.n i)) γ.filter (𝓝 (g a)) := by
  simpa [inv_mul_eq_div] using exists_form (X := X) (γ := γ) (fun i => (S.volAt (γ.n i))⁻¹ • ClassSpace.chi.toLinearMap) fun _ h => by
    simpa [inv_mul_eq_div] using h.chi

variable {γ}

@[irreducible] def pull : Λ X γ →ₐ[ℝ] Λ Y γ := (exists_pull γ f).choose

@[irreducible] def push : Λ Y γ →L[ℝ] Λ X γ := (exists_push γ f).choose

@[irreducible] def chi : Λ X γ →L[ℝ] ℝ := (exists_chi X γ).choose

open ContinuousLinearMap (compL)

abbrev pullCLM : Λ X γ →L[ℝ] Λ Y γ := (pull f).toLinearMap.toContinuousLinearMap

@[irreducible] def dot : Λ X γ →L[ℝ] Λ X γ →L[ℝ] ℝ := compL ℝ _ _ _ chi ∘L mulL X γ

@[irreducible] def box : Λ X γ →L[ℝ] Λ Y γ →L[ℝ] Λ (X.prod Y) γ := (mulL _ γ).bilinearComp (pullCLM (X.fst Y)) (pullCLM (X.snd Y))

@[irreducible] def app : Λ (X.prod Y) γ →L[ℝ] Λ X γ →L[ℝ] Λ Y γ := compL ℝ _ _ _ (push (X.snd Y)) ∘L (mulL _ γ).bilinearComp (.id ..) (pullCLM (X.fst Y))

@[irreducible] def comp : Λ (Y.prod Z) γ →L[ℝ] Λ (X.prod Y) γ →L[ℝ] Λ (X.prod Z) γ := compL ℝ _ _ _ (push ((X.prod Z).fst Y)) ∘L
  (mulL _ γ).bilinearComp (pullCLM (((X.prod Z).snd Y).pair ((X.snd Z).comp (fst ..)))) (pullCLM (((X.fst Z).comp (fst ..)).pair ((X.prod Z).snd Y)))

def transpose : Λ (X.prod Y) γ →ₐ[ℝ] Λ (Y.prod X) γ := pull ((Y.snd X).pair (Y.fst X))

@[irreducible] def trace : Λ (X.prod X) γ →L[ℝ] ℝ := chi ∘L pullCLM ((Map.id X).pair (.id X))

def mult : Λ X γ →L[ℝ] Λ (X.prod X) γ := push ((Map.id X).pair (.id X))

variable (X γ) in
def Δ : Λ (X.prod X) γ := mult 1

variable (X γ) in
def ω (j : S.ι) : Λ X γ := γ.limCl fun i => ClassSpace.logLine (e.degree (Pi.single j (S.units (γ.n i : ℤ) j)))

variable (X γ) in
def line (a : S.ι → ℝ) : Λ X γ := ∑ k ∈ .range (S.dim + 1), (k.factorial : ℝ)⁻¹ • (∑ j, a j • ω X γ j) ^ k

theorem dot_def (a b : Λ X γ) : dot a b = chi (a * b) := by rw [dot]; rfl

theorem box_def (a : Λ X γ) (b : Λ Y γ) : box a b = pull (X.fst Y) a * pull (X.snd Y) b := by rw [box]; rfl

theorem app_def (φ : Λ (X.prod Y) γ) (a : Λ X γ) : app φ a = push (X.snd Y) (φ * pull (X.fst Y) a) := by rw [app]; rfl

theorem comp_def (ψ : Λ (Y.prod Z) γ) (φ : Λ (X.prod Y) γ) : comp ψ φ =
    push ((X.prod Z).fst Y) (pull (((X.prod Z).snd Y).pair ((X.snd Z).comp (fst ..))) ψ * pull (((X.fst Z).comp (fst ..)).pair ((X.prod Z).snd Y)) φ) := by
  rw [comp]; rfl

theorem trace_def (φ : Λ (X.prod X) γ) : trace φ = chi (pull ((Map.id X).pair (.id X)) φ) := by rw [trace]; rfl

end Λ

namespace Germs.LimCl
variable {φ : ℕ → ClassSpace (X.prod Y) R} {ψ : ℕ → ClassSpace (Y.prod Z) R} {p : Λ (X.prod Y) γ} {q : Λ (Y.prod Z) γ}

theorem one : γ.LimCl (fun _ => (1 : ClassSpace X R)) 1 := BoundedCl.one.lim

theorem mul (h : γ.LimCl x a) (h' : γ.LimCl x' a') : γ.LimCl (fun i => x i * x' i) (a * a') := Λ.lim_mul h h'

theorem pow (h : γ.LimCl x a) (n : ℕ) : γ.LimCl (fun i => x i ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem pull (h : γ.LimCl x a) : γ.LimCl (fun i => ClassSpace.pull f (x i)) (Λ.pull f a) := by rw [Λ.pull]; exact (Λ.exists_pull γ f).choose_spec _ _ h

theorem push (h : γ.LimCl y b) : γ.LimCl (fun i => (S.volAt (γ.n i) / T.volAt (γ.n i)) • ClassSpace.push f (y i)) (Λ.push f b) := by
  rw [Λ.push]; exact (Λ.exists_push γ f).choose_spec _ _ h

theorem chi (h : γ.LimCl x a) : Tendsto (fun i => ClassSpace.chi (x i) / S.volAt (γ.n i)) γ.filter (𝓝 (Λ.chi a)) := by
  rw [Λ.chi]; exact (Λ.exists_chi X γ).choose_spec _ _ h

theorem dot (h : γ.LimCl x a) (h' : γ.LimCl x' a') : Tendsto (fun i => x i ⬝ x' i / S.volAt (γ.n i)) γ.filter (𝓝 (Λ.dot a a')) := by
  simpa only [ClassSpace.dot_def, Λ.dot_def] using (h.mul h').chi

theorem box (h : γ.LimCl x a) (h' : γ.LimCl y b) : γ.LimCl (fun i => x i ⊠ y i) (Λ.box a b) := by
  simpa only [ClassSpace.cross_eq_mul, Λ.box_def] using (h.pull (X.fst Y)).mul (h'.pull (X.snd Y))

theorem app (h : γ.LimCl φ p) (h' : γ.LimCl x a) : γ.LimCl (fun i => (S.volAt (γ.n i))⁻¹ • CorrespondenceSpace.app (φ i) (x i)) (Λ.app p a) := by
  rw [Λ.app_def]
  exact ((h.mul (h'.pull _)).push _).congr fun i => by rw [CorrespondenceSpace.app_def, Blocks.volAt_prod, div_mul_cancel_right₀ (by simp)]

theorem comp (h : γ.LimCl ψ q) (h' : γ.LimCl φ p) : γ.LimCl (fun i => (T.volAt (γ.n i))⁻¹ • ψ i ⊚ φ i) (Λ.comp q p) := by
  rw [Λ.comp_def]
  exact (((h.pull _).mul (h'.pull _)).push _).congr fun i => by rw [CorrespondenceSpace.comp_def, (S.prod U).volAt_prod, div_mul_cancel_left₀ (by simp)]

theorem transpose (h : γ.LimCl φ p) : γ.LimCl (fun i => (φ i)ᵀ) (Λ.transpose p) := (h.pull _).congr fun _ => (CorrespondenceSpace.transpose_def _).symm

theorem trace {φ : ℕ → ClassSpace (X.prod X) R} {p} (h : γ.LimCl φ p) : Tendsto (fun i => CorrespondenceSpace.trace (φ i) / S.volAt (γ.n i)) γ.filter (𝓝 (Λ.trace p)) := by
  simpa only [CorrespondenceSpace.trace_def, Λ.trace_def] using (h.pull ((Map.id X).pair (.id X))).chi

theorem mult (h : γ.LimCl x a) : γ.LimCl (fun i => S.volAt (γ.n i) • CorrespondenceSpace.mult (x i)) (Λ.mult a) :=
  (h.push _).congr fun i => by simp [CorrespondenceSpace.mult]

theorem Δ : γ.LimCl (fun i => S.volAt (γ.n i) • CorrespondenceSpace.Δ X) (Λ.Δ X γ) := one.mult

end Germs.LimCl

end GaussianVarieties
