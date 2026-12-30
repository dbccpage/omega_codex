import Gln.GaussianModel.Varieties.Descent.Morita
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology
open GaussianFoundations (Site)
open scoped Finset
variable {R ι σ : Type} [OpField R] {𝒰 : Ultrafilter ℕ} {X Y : ℕ → Submodule R R} {e f : ℕ → R} {T : Set Site}

theorem exists_lift (c : T.Countable) {w : UltraPower R 𝒰} (l : Lies Tᶜ w) : ∃ x : ℕ → R, UltraPower.mk 𝒰 x = w ∧ ∀ i, Lies Tᶜ (x i) := by
  obtain ⟨x, rfl⟩ := UltraPower.mk_surjective 𝒰 w
  obtain ⟨g, e, k⟩ := l.exists_copy c (Nominal.lies x)
  exact ⟨g • x, (UltraPower.smul_mk ..).symm.trans e, k.apply⟩

variable (𝒰 X) in
def lim : Submodule (UltraPower R 𝒰) (UltraPower R 𝒰) := along (UltraPower.mk 𝒰) (Ideal.pi X)

theorem projects_pi (h : ∀ i, Projects (e i) (X i)) : Projects e (Ideal.pi X) := ⟨fun i => (h i).mem, fun m => funext fun i => (h i).mul (m i)⟩
theorem projects_lim (h : ∀ i, Projects (e i) (X i)) : Projects (.mk 𝒰 e) (lim 𝒰 X) := (projects_pi h).along _
theorem lim_mono (l : ∀ i, X i ≤ Y i) : lim 𝒰 X ≤ lim 𝒰 Y := along_mono fun _ m i => l i (m i)
theorem keeps_lim (k : ∀ i, f i ∈ keeping (X i)) : .mk 𝒰 f ∈ keeping (lim 𝒰 X) := keeps_along _ fun _ m i => k i _ (m i)
@[simp] theorem lim_top : lim 𝒰 (fun _ => (⊤ : Submodule R R)) = ⊤ := by rw [lim, show Ideal.pi (fun _ : ℕ => (⊤ : Submodule R R)) = ⊤ from eq_top_iff.2 fun _ _ _ => trivial, along_top]

@[simp] theorem lim_img : lim 𝒰 (fun i => img (X i) (f i)) = img (lim 𝒰 X) (.mk 𝒰 f) :=
  (congrArg _ (Submodule.ext fun _ => by simp [Ideal.mem_pi, Classical.skolem, funext_iff, forall_and])).trans along_img

@[simp] theorem lim_span : lim 𝒰 (R ∙ f ·) = UltraPower R 𝒰 ∙ .mk 𝒰 f := by simp only [← img_top, lim_img, lim_top]
@[simp] theorem lim_bot : lim 𝒰 (fun _ => (⊥ : Submodule R R)) = ⊥ := by simpa using lim_span (𝒰 := 𝒰) (R := R) (f := 0)

@[simp] theorem lim_sup : lim 𝒰 (fun i => X i ⊔ Y i) = lim 𝒰 X ⊔ lim 𝒰 Y :=
  (congrArg _ (Submodule.ext fun _ => by simp [Ideal.mem_pi, Submodule.mem_sup, Classical.skolem, funext_iff, forall_and])).trans along_sup

variable [∀ i, Module.Finite R (X i)] [∀ i, Module.Finite R (Y i)]

instance instFiniteForallNatSubtypeMemIdealPi : Module.Finite (ℕ → R) (Ideal.pi X) := (projects_pi fun i => (exists_projects (X i)).choose_spec).finite
instance : Module.Finite (UltraPower R 𝒰) (lim 𝒰 X) := by unfold lim; infer_instance

@[simp] theorem lim_inf : lim 𝒰 (fun i => X i ⊓ Y i) = lim 𝒰 X ⊓ lim 𝒰 Y :=
  (congrArg _ (Submodule.ext fun _ => by simp [Ideal.mem_pi, forall_and])).trans along_inf

@[simp] theorem lim_pre : lim 𝒰 (fun i => pre (X i) (f i)) = pre (lim 𝒰 X) (.mk 𝒰 f) := along_pre (X := Ideal.pi X)

theorem lim_iInf [Finite ι] {X : ι → ℕ → Submodule R R} [∀ k i, Module.Finite R (X k i)] : lim 𝒰 (⨅ k, X k ·) = ⨅ k, lim 𝒰 (X k) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e h => simpa only [← e.iInf_comp] using h
  | h_empty => simp only [iInf_of_empty, lim_top]
  | h_option h => simp only [iInf_option, lim_inf, h]

theorem copy_lim (g : Sym) : g • lim 𝒰 X = lim 𝒰 (g • X ·) := by
  choose e p using fun i => exists_projects (X i)
  rw [← (projects_lim p).span, ← (projects_lim fun i => (p i).smul g).span, copy_span, UltraPower.smul_mk]

variable (𝒰 X Y)
theorem tendsto_realDim : Tendsto (rdim R <| X ·) 𝒰 (𝓝 (rdim (UltraPower R 𝒰) (lim 𝒰 X))) := by
  choose e p using fun i => exists_projects (X i)
  simpa only [(projects_lim p).dim, (p _).dim] using UltraPower.tendsto_rank 𝒰 e

theorem tendsto_excess₂ : Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 (exc (lim 𝒰 X) (lim 𝒰 Y))) := by
  rw [exc, ← lim_sup]; exact (tendsto_realDim ..).sub (tendsto_realDim ..)

theorem Projects.eq_pre {N : Type} [Ring N] {e : N} {X} (h : Projects e X) : X = pre ⊥ (e - 1) := by ext; simp [h.mem_iff, mul_sub, sub_eq_zero]

theorem tendsto_homology [LinearOrder σ] [Fintype σ] (y : σ → ℕ → R) (X Y : ℕ → ℕ → Submodule R R) [∀ k i, Module.Finite R (X k i)] [∀ k i, Module.Finite R (Y k i)] :
    Tendsto (fun i => homology (act <| y · i) (X · i) (Y · i)) 𝒰 (𝓝 (homology (fun j => act (UltraPower.mk 𝒰 (y j))) (lim 𝒰 <| X ·) (lim 𝒰 <| Y ·))) := by
  choose p a using fun k i => exists_projects (X k i)
  choose q b using fun k i => (⟨_, (exists_projects (Y k i)).choose_spec.eq_pre⟩ : ∃ q, Y k i = pre ⊥ q)
  obtain rfl := funext₂ fun k i => (a k i).span
  obtain rfl := funext₂ b
  simp only [lim_span, lim_pre, lim_bot, homology_eq, ← map_kosMat, ← map_mul]
  refine (tendsto_finsetSum _ fun _ _ => UltraPower.tendsto_rank ..).sub (.const_mul _ ?_)
  convert tendsto_mrank 𝒰 (UltraPower.mk 𝒰) (UltraPower.tendsto_rank 𝒰) fun i => .of fun T U => (p #T * kosMat y T U * q #U) i using 3 with i
  · ext T U; exact congrArg (_ * · * _) (map_kosMat y (Pi.evalRingHom _ i) T U).symm
  · rfl

attribute [irreducible] lim
end GaussianVarieties.Descent
