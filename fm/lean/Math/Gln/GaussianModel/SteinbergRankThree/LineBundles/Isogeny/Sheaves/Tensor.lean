import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.FunctionSpaceLemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub Module
variable {K : Lin} [Scalars K] {Q ι α : Type} [Fintype ι] [Fintype α]

theorem exists_nodes (E : Submodule ℂ (Q → ℂ)) [FiniteDimensional ℂ E] : ∃ (q : Fin (finrank ℂ E) → Q) (g : Fin (finrank ℂ E) → Q → ℂ),
    (∀ j, g j ∈ E) ∧ (∀ j k, g j (q k) = if j = k then 1 else 0) ∧ ∀ f ∈ E, ∀ y, f y = ∑ j, g j y * f (q j) := by
  let ev (q : Q) : Dual ℂ E := .proj q ∘ₗ E.subtype
  have top : Submodule.span ℂ (.range ev) = ⊤ := Submodule.span_eq_top_of_ne_zero fun f n => by
    contrapose! n; ext q; exact n _ ⟨q, rfl⟩
  have := Submodule.exists_fun_fin_finrank_span_eq ℂ (.range ev)
  rw [top, finrank_top, Subspace.dual_finrank_eq] at this
  obtain ⟨l, m, s, -⟩ := this
  choose q hq using m
  have inj : Function.Injective (LinearMap.pi l) := (injective_iff_map_eq_zero _).2 fun f z =>
    (eval_apply_eq_zero_iff ℂ f).1 (LinearMap.ext_on_range s (congrFun z))
  let e := (LinearMap.pi l).linearEquivOfInjective inj (by simp)
  have he (f : E) (k) : f.1 (q k) = e f k := congr($(hq k) f)
  refine ⟨q, fun j => e.symm fun k => if j = k then 1 else 0, by simp, by simp [he], fun f h y => ?_⟩
  simpa [ev, ← he, mul_comm] using (ev y ∘ₗ e.symm.toLinearMap).pi_apply_eq_sum_univ (e ⟨f, h⟩)

variable (K) in
def tensor (E : ι → Submodule ℂ (Q → ℂ)) : FunctionSpace K Q ι := .span ℂ {φ | ∃ (g : ι → Q → ℂ) (v : K.M), (∀ i, g i ∈ E i) ∧ φ = fun y i => g i y • v}

variable {E : ι → Submodule ℂ (Q → ℂ)} {φ : Q → ι → K.M}

theorem sum_mem_tensor {β : ι → Type} [∀ i, Fintype (β i)] {g : ∀ i, β i → Q → ℂ} (h : ∀ i j, g i j ∈ E i) (v : ∀ i, β i → K.M) :
    (fun y i => ∑ j, g i j y • v i j) ∈ tensor K E := by
  classical
  have : ∑ i, ∑ j, (fun y k => (if i = k then g i j else 0) y • v i j) ∈ tensor K E := sum_mem fun i _ => sum_mem fun j _ =>
    Submodule.subset_span ⟨fun k => if i = k then g i j else 0, _, fun k => by aesop, rfl⟩
  convert this; simp [ite_apply]

omit [Fintype ι] in
theorem dual_mem_of_tensor (h : φ ∈ tensor K E) (i) (l : Dual ℂ K.M) : (fun q => l (φ q i)) ∈ E i := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨g, v, h, rfl⟩ := h; convert (E i).smul_mem (l v) (h i); simp [mul_comm]
  | zero => convert (E i).zero_mem; simp
  | add _ _ _ _ a b => convert (E i).add_mem a b; simp
  | smul c _ _ a => convert (E i).smul_mem c a; simp

theorem eq_sum_of_tensor (h : φ ∈ tensor K E) {i y} {q : α → Q} {c : α → ℂ} (e : ∀ f ∈ E i, f y = ∑ j, c j * f (q j)) :
    φ y i = ∑ j, c j • φ (q j) i :=
  eval_apply_injective ℂ (LinearMap.ext fun l => by simpa using e _ (dual_mem_of_tensor h i l))

variable [∀ i, FiniteDimensional ℂ (E i)]

theorem mem_tensor : φ ∈ tensor K E ↔ ∀ i (l : Dual ℂ K.M), (fun q => l (φ q i)) ∈ E i := by
  refine ⟨dual_mem_of_tensor, fun h => ?_⟩
  choose q g m _ e using fun i => exists_nodes (E i)
  convert sum_mem_tensor m fun i j => φ (q i j) i with y i
  exact eval_apply_injective ℂ (LinearMap.ext fun l => by simpa using e i _ (h i l) y)

theorem isSpace_tensor : IsSpace (tensor K E) := by
  classical
  choose q g m _ e using fun i => exists_nodes (E i)
  let n := Fintype.equivFin (Σ i, Fin (finrank ℂ (E i)))
  let A (y) : Matrix ι _ ℂ := .of fun i k => (fun p : Σ i, Fin (finrank ℂ (E i)) => if p.1 = i then g p.1 p.2 y else 0) (n.symm k)
  have (v : _ → K.M) (y) : matAct (A y) v = fun i => ∑ j, g i j y • v (n ⟨i, j⟩) := by
    have (i) (p) : A y i (n p) = if p.1 = i then g p.1 p.2 y else 0 := by simp only [A, Matrix.of_apply]; rw [n.symm_apply_apply]
    ext i; rw [matAct_apply, ← n.sum_comp]; simp [this, Fintype.sum_sigma]
  refine ⟨_, ⊤, A, fun φ => ?_⟩
  simp only [this]
  refine ⟨fun h => ⟨(fun p => φ (q p.1 p.2) p.1) ∘ n.symm, by simp, ?_⟩, fun ⟨v, _, h⟩ => h ▸ sum_mem_tensor m _⟩
  ext y i; rw [eq_sum_of_tensor h (e i · · y)]; congr! 2; rw [Function.comp_apply, n.symm_apply_apply]

variable [Ranked K]

theorem dim_tensor : dim (tensor K E) = ∑ i, (finrank ℂ (E i) : ℝ) := by
  choose q g m d e using fun i => exists_nodes (E i)
  let κ := Σ i, Fin (finrank ℂ (E i))
  let T : (Q → ι → K.M) →ₗ[ℂ] Unit → κ → K.M := ⟨⟨fun φ _ p => φ (q p.1 p.2) p.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have t : IsLocal T := fun _ p => ⟨.single (q p.1 p.2, p.1) 1, by simp [T]⟩
  have zero {Q ι : Type} [Fintype ι] {S : FunctionSpace K Q ι} (h : S ≤ ⊥) : dim S = 0 := by
    simpa [le_bot_iff.1 h] using (IsSpace.bot (K := K) (Q := Q) (ι := ι)).dim_map (Q' := Q) (κ := ι) (T := 0) fun _ _ => ⟨0, by simp⟩
  have s := isSpace_tensor (E := E) |>.map t
  have a := isSpace_tensor (E := E) |>.dim_map t
  have b := s.dim_through id fun _ => ⊥
  have top : values ((tensor K E).map T) id = ⊤ := top_le_iff.1 fun w _ =>
    s.mem_values.2 ⟨_, ⟨_, sum_mem_tensor m fun i j => w ((), ⟨i, j⟩), rfl⟩, by simp [T, d]⟩
  have bot : pi (fun _ : Unit => (⊥ : K.Sub κ)) = ⊥ := by ext; simp [funext_iff]
  rw [← a, ← b, zero, zero, top, bot]
  · simp [κ]
  · intro φ h; simp_all [funext_iff]
  · rintro φ ⟨h, z⟩
    have (i) (j) : φ (q i j) i = 0 := congr($z () ⟨i, j⟩)
    refine funext₂ fun y i => ?_
    rw [eq_sum_of_tensor h (e i · · y)]; simp [this]

theorem values_tensor {y : α → Q} (h : ∀ i (w : α → ℂ), ∃ g ∈ E i, ∀ a, g (y a) = w a) : values (tensor K E) y = ⊤ := by
  classical
  choose g m e using fun i (a : α) => h i fun b => if a = b then 1 else 0
  exact top_le_iff.1 fun w _ => isSpace_tensor.mem_values.2 ⟨_, sum_mem_tensor m fun i a => w (a, i), by simp [e]⟩

theorem dim_tensor_through {y : α → Q} (h : ∀ i (w : α → ℂ), ∃ g ∈ E i, ∀ a, g (y a) = w a) (X : α → K.Sub ι) :
    dim (tensor K E ⊓ ⨅ a, through (y a) (X a)) = dim (tensor K E) - ∑ a, (Fintype.card ι - rk (X a)) := by
  rw [← isSpace_tensor.dim_through y X, values_tensor h, excess_of_ge₂ le_top]; simp
