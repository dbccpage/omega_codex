import Gln.GaussianModel.Varieties.Descent.DefinableLimits
import Mathlib.RingTheory.Ideal.Pointwise
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology
open GaussianFoundations (Site)
variable {N N' F F' α ι : Type} [Ring N] [Ring N'] [OpField F] [OpField F'] [MulAction Sym α]

section
variable {j : N →+* N'} {X Y : Submodule N N} {e f : N}

theorem Projects.along (h : Projects e X) (j : N →+* N') : Projects (j e) (along j X) := by
  rw [← h.span, along_span]; exact projects_span (by rw [← map_mul, h.idem])

theorem Projects.img_eq (h : Projects e Y) (k : e ∈ keeping X) : img X e = X ⊓ Y :=
  le_antisymm (img_le.2 fun u m => ⟨k u m, Y.smul_mem u h.mem⟩) fun u m => ⟨u, m.1, h.mul m.2⟩

theorem keeps_along (j : N →+* N') (k : f ∈ keeping X) : j f ∈ keeping (along j X) := mem_keeping.2 (along_img.ge.trans (along_mono (mem_keeping.1 k)))

instance instFiniteSubtypeMemSubmoduleImg [Module.Finite N X] : Module.Finite N (img X f) := Module.Finite.map ..
variable [RegularRing N] [Module.Finite N X] [Module.Finite N Y]
instance instFiniteSubtypeMemSubmodulePre : Module.Finite N (pre X f) := finite_comap ..
instance instFiniteSubtypeMemSubmoduleAlong : Module.Finite N' (along j X) := ((exists_projects X).choose_spec.along j).finite

variable (X) in
theorem definable_top : Definable ⊤ X := (exists_projects X).choose_spec.span ▸ .span trivial

theorem along_inf : along j (X ⊓ Y) = along j X ⊓ along j Y := (definable_top X).along_inf (definable_top Y)

theorem along_pre : along j (pre X f) = pre (along j X) (j f) := by
  obtain ⟨t, rfl⟩ := definable_top X
  simpa [-along_space, along_space t] using along_space (j := j) (System.top.pull t ⟨f, trivial⟩) (Subring.subtype ⊤)
end

variable {X Y : Submodule F F} {V : ι → Submodule F F} {g : Sym} {e f : F} {z : α} {T : Set Site}

@[simp] theorem rdim_along_eq (j : F →+* F') (X : Submodule F F) [Module.Finite F X] : rdim F' (along j X) = rdim F X := by
  obtain ⟨e, h⟩ := exists_projects X
  rw [(h.along j).dim, h.dim, Neumann.norm_map]

theorem exists_near_mem [Module.Finite F X] (l : X ≤ Y) (m : f ∈ Y) : ∃ y ∈ X, ‖y - f‖ ≤ rdim F Y - rdim F X := by
  obtain ⟨p, h⟩ := exists_projects X
  have a : F ∙ (f * p - f) ≤ img Y (p - 1) := (Submodule.span_singleton_le_iff_mem ..).2 (mul_sub_one f p ▸ mul_mem_img m)
  have b := relDim_mono (le_refl Y) (C := pre ⊥ (p - 1)) (C' := X) fun v m => by simp [mul_sub, h.mul m]
  rw [← relDim_img_eq_relDim_pre, relDim_bot, relDim_of_ge l] at b
  exact ⟨f * p, X.smul_mem f h.mem, (realDim_span_singleton _).ge.trans ((dim_mono a).trans b)⟩

theorem isClosed_subspace (X : Submodule F F) [Module.Finite F X] : IsClosed (X : Set F) := by
  obtain ⟨e, h⟩ := exists_projects X
  rw [show (X : Set F) = {x | x * e = x} from Set.ext fun _ => h.mem_iff]
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem finite_iInf (h : ∀ i, Module.Finite F (V i)) : Module.Finite F ↥(⨅ i, V i) ∧ Tendsto (fun s : Finset ι => rdim F ↥(s.inf V)) atTop (𝓝 (rdim F ↥(⨅ i, V i))) := by
  classical
  have fin (s : Finset ι) : Module.Finite F ↥(s.inf V) :=
    Finset.inf_induction (p := fun X : Submodule F F => Module.Finite F X) inferInstance (fun _ _ _ _ => inferInstance) fun i _ => h i
  have anti : Antitone fun s : Finset ι => rdim F ↥(s.inf V) := fun _ _ l => dim_mono (Finset.inf_mono l)
  obtain ⟨d, t⟩ : ∃ d, Tendsto (fun s : Finset ι => rdim F ↥(s.inf V)) atTop (𝓝 d) := ⟨_, tendsto_atTop_ciInf anti ⟨0, by simp [mem_lowerBounds]⟩⟩
  have lo := anti.le_of_tendsto t
  choose s hi using fun n : ℕ => (t.eventually_le_const (lt_add_of_pos_right d (by positivity : (0 : ℝ) < 2⁻¹ ^ n))).exists
  have step (x : F) (n) (m : x ∈ (s n).inf V) (s' : Finset ι) : ∃ y ∈ s'.inf V, ‖y - x‖ ≤ 2⁻¹ ^ n :=
    (exists_near_mem (Finset.inf_mono (s₂ := s n ∪ s') Finset.subset_union_left) m).imp fun _ h =>
      ⟨Finset.inf_mono (f := V) Finset.subset_union_right h.1, by linarith [h.2, hi n, lo (s n ∪ s')]⟩
  have key (n : ℕ) : ∃ y ∈ ⨅ i, V i, d - 2 * 2⁻¹ ^ n ≤ ‖y‖ := by
    obtain ⟨p, h⟩ := exists_projects ((s n).inf V)
    choose! next mem near using step
    let x k : F := Nat.rec p (fun k x => next x (n + k) (s (n + (k + 1)))) k
    have m k : x k ∈ (s (n + k)).inf V := Nat.rec h.mem (fun _ m => mem _ _ m _) k
    have geo k : dist (x k) (x (k + 1)) ≤ 2 * 2⁻¹ ^ n / 2 / 2 ^ k := by rw [dist_eq_norm']; exact (near _ _ (m k) _).trans_eq (by simp [pow_add, div_eq_mul_inv, mul_comm])
    obtain ⟨y, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two geo)
    refine ⟨y, (Submodule.mem_iInf _).2 fun i => ?_, ?_⟩
    · have z : Tendsto (fun k => next (x k) (n + k) {i} - x k) atTop (𝓝 0) := squeeze_zero_norm (fun k => near _ _ (m k) _) <| by
        simpa [pow_add] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)).const_mul ((2 : ℝ) ^ (n : ℕ))⁻¹
      simpa using (isClosed_subspace (V i)).mem_of_tendsto (z.add t) (.of_forall fun k => by simpa using mem _ _ (m k) {i})
    · have : dist p y ≤ _ := dist_le_of_le_geometric_two_of_tendsto₀ geo t
      linarith [lo (s n), h.dim, norm_sub_norm_le p y, dist_eq_norm p y]
  have le s : ⨅ i, V i ≤ Finset.inf s V := Finset.le_inf fun i _ => iInf_le _ i
  refine ⟨?_, le_antisymm (ge_of_tendsto' t fun s => dim_mono (le s)) ?_ ▸ t⟩
  · obtain ⟨C, l, _, z⟩ := exists_closure (⨅ i, V i)
    rwa [l.antisymm (le_iInf fun i x m => (isClosed_subspace (V i)).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_))]
    obtain ⟨B, b, fg, near⟩ := exists_fg_near (⨅ i, V i) pos
    have := Module.Finite.iff_fg.2 fg
    exact (exists_near_mem (b.trans l) m).imp fun _ h => ⟨iInf_le V i (b h.1), by rw [dist_eq_norm']; linarith [h.2]⟩
  refine le_of_tendsto' (x := atTop) (f := fun n : ℕ => d - 2 * 2⁻¹ ^ n) ?_ fun n => let ⟨y, m, l⟩ := key n; l.trans (norm_le_realDim (⨅ i, V i).subtype ⟨y, m⟩)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)).const_mul 2).const_sub d

instance instFiniteSubtypeMemSubmoduleIInf [h : ∀ i, Module.Finite F (V i)] : Module.Finite F ↥(⨅ i, V i) := (finite_iInf h).1

scoped instance instMulActionSymSubmodule : MulAction Sym (Submodule F F) := (Ideal.pointwiseDistribMulAction (M := Sym) (R := F)).toMulAction

theorem smul_eq_along : g • X = along (MulSemiringAction.toRingHom _ F g) X := rfl
theorem mem_copy : f ∈ g • X ↔ g⁻¹ • f ∈ X := Ideal.mem_pointwise_smul_iff_inv_smul_mem
instance instFiniteSubtypeMemSubmoduleHSMulSym [Module.Finite F X] : Module.Finite F ↥(g • X) := inferInstanceAs (Module.Finite F (along _ X))
@[simp] theorem copy_top : g • (⊤ : Submodule F F) = ⊤ := along_top
@[simp] theorem copy_bot : g • (⊥ : Submodule F F) = ⊥ := along_bot
@[simp] theorem copy_sup : g • (X ⊔ Y) = g • X ⊔ g • Y := along_sup
@[simp] theorem copy_span : g • (F ∙ f) = F ∙ (g • f) := along_span
@[simp] theorem copy_img : g • img X f = img (g • X) (g • f) := along_img
@[simp] theorem copy_inf : g • (X ⊓ Y) = g • X ⊓ g • Y := by ext; simp [mem_copy]
@[simp] theorem copy_pre : g • pre X f = pre (g • X) (g • f) := by ext; simp [mem_copy]
@[simp] theorem copy_iInf {ι : Sort*} {V : ι → Submodule F F} : g • ⨅ i, V i = ⨅ i, g • V i := by ext; simp [mem_copy]

@[simp] theorem copy_along (φ : F →ₒ F') : g • along φ.toRingHom X = along φ.toRingHom (g • X) := by
  simp only [smul_eq_along, along_along]; congr 1; ext; simp

theorem Projects.smul (h : Projects e X) (g : Sym) : Projects (g • e) (g • X) := h.along (MulSemiringAction.toRingHom _ F g)

theorem inf_apart (a : X ⫫ z) (b : Y ⫫ z) : X ⊓ Y ⫫ z := a.of₂ b (by simp +contextual)
theorem sup_apart (a : X ⫫ z) (b : Y ⫫ z) : X ⊔ Y ⫫ z := a.of₂ b (by simp +contextual)
theorem pre_apart (a : X ⫫ z) (b : f ⫫ z) : pre X f ⫫ z := a.of₂ b (by simp +contextual)
theorem span_apart (b : f ⫫ z) : (F ∙ f) ⫫ z := b.of (by simp +contextual)
theorem along_apart {φ : F →ₒ F'} (a : X ⫫ z) : along φ.toRingHom X ⫫ z := a.of (by simp +contextual)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible first | apply inf_apart | apply sup_apart | apply pre_apart | apply span_apart | apply along_apart)

theorem exists_projects_apart [Module.Finite F X] (h : X ⫫ z) : ∃ e, Projects e X ∧ e ⫫ z :=
  let ⟨e, p⟩ := exists_projects X; let ⟨g, f, d⟩ := h.exists_copy e; ⟨_, f ▸ p.smul g, d⟩

theorem keeps_apart [Module.Finite F X] (h : X ⫫ f) : f ∈ keeping X := let ⟨_, p, d⟩ := exists_projects_apart h; p.keeps d.commute

theorem rdim_inf_eq_mul_of_indep [Module.Finite F X] [Module.Finite F Y] (h : X ⫫ Y) : rdim F ↥(X ⊓ Y) = rdim F X * rdim F Y := by
  obtain ⟨e, p, d⟩ := exists_projects_apart h
  obtain ⟨f, q, d⟩ := exists_projects_apart d.symm
  rw [(p.inf q d.symm.commute).dim, p.dim, q.dim, d.symm.rank_mul]

theorem lies_of_definable (c : T.Countable) (h : Definable (lying F T) X) : Lies T X := (lies_iff c).2 fun g e => by
  obtain ⟨t, rfl⟩ := h
  rw [smul_eq_along, along_space]; exact congrArg _ (RingHom.ext fun b => Lies.fixed b.2 e)
end GaussianVarieties.Descent
