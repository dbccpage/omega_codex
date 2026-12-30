import Gln.GaussianModel.Varieties.Relation.OmegaAction

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct MulOpposite
open RamanujanBound (IsHard copyAlong)
open Fintype (card)
variable {S : Blocks} {F R J K α V : Type} [OpField F] [OpField R] [Fintype α] [AddCommGroup V] [Module R V]

namespace Omega

def markedSolutionSubmodule (top : Submodule R V) (act : F → V →ₗ[R] V) (mark : K → Submodule R V) (Q : Set (K × (α → F))) : Submodule R (α → V) :=
  .pi .univ (fun _ => top) ⊓ ⨅ q ∈ Q, (mark q.1).comap (∑ a, act (q.2 a) ∘ₗ .proj a)

def graph (A B I : Set (K × (α → F))) : Set (K × (α ⊕ α → F)) := Prod.map id (Sum.elim · 0) '' A ∪ Prod.map id (Sum.elim 0) '' B ∪ Prod.map id (fun f => Sum.elim f f) '' I

section
variable {top : Submodule R V} {act : F → V →ₗ[R] V} {mark : K → Submodule R V} {A B I : Set (K × (α → F))}

omit [OpField F] in
theorem mem_markedSolutionSubmodule {r} : r ∈ markedSolutionSubmodule top act mark A ↔ (∀ a, r a ∈ top) ∧ ∀ q ∈ A, ∑ a, act (q.2 a) (r a) ∈ mark q.1 := by simp [markedSolutionSubmodule]

instance [FinDim R top] : FinDim R (markedSolutionSubmodule top act mark A) := finDim_inf

theorem mem_graph (z : act 0 = 0) (r) : r ∈ markedSolutionSubmodule top act mark (graph A B I) ↔
    r ∘ .inl ∈ markedSolutionSubmodule top act mark A ∧ r ∘ .inr ∈ markedSolutionSubmodule top act mark B ∧ r ∘ .inl + r ∘ .inr ∈ markedSolutionSubmodule top act mark I := by
  simp only [mem_markedSolutionSubmodule, graph, Set.mem_union, or_imp, forall_and, Set.forall_mem_image]
  simp +contextual [z, iff_def, add_mem, Finset.sum_add_distrib, -Prod.forall]

theorem realDim_graph [FinDim R top] (z : act 0 = 0) : letI s := markedSolutionSubmodule (α := α) top act mark
    rdim R (markedSolutionSubmodule top act mark (graph A B I)) = rdim R (s A) + rdim R (s B) - exc (s A ⊔ s B) (s I) := by
  let s := markedSolutionSubmodule (α := α) top act mark
  let σ := LinearEquiv.sumArrowLequivProdArrow α α R V
  let e : (s A).prod (s B) ≃ₗ[R] s A × s B := { Equiv.Set.prod (s A : Set (α → V)) (s B : Set (α → V)) with map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have := FinDim.of_injective _ e.injective
  rw [← realModuleDim_prod, ← realModuleDim_congr e, show s A ⊔ s B = ((s A).prod (s B)).map (.coprod .id .id) by simp [LinearMap.coprod_map_prod], excess_map_eq_excess_comap, exc, sub_sub_cancel,
    ← realModuleDim_congr (σ.ofSubmodule' _)]
  exact congrArg (fun A : Submodule R _ => rdim R A) (Submodule.ext fun r => (mem_graph z r).trans and_assoc.symm)

end

variable [Algebra Qbar R] {g : S.ι → ℤ} (n : ℕ) (m : J → S.Mark) (E : Submodule Qbar S.Ring) (l : F → R) (Q : Set ((S.Mark × Option J) × (α → F)))

variable (g) in
abbrev square : Submodule R (BivariateModule S R α) := markedSolutionSubmodule ((Submodule.map₂ (TensorProduct.mk ..) E (S.sections g)).baseChange R) (fun c => .mulRight R (l c ⊗ₜ 1))
  (fun k => ((twoSided (S.units n) k.1 (k.2.elim .zero m)).restrictScalars Qbar).baseChange R) Q

abbrev folded (G : Option J → R) := markedSolutionSubmodule (E.baseChange R ⊓ (LinearMap.mulRight R (G none ⊗ₜ 1)).ker) (fun c => .mulRight R (l c ⊗ₜ 1))
  (fun k => ((S.marked R (S.units n)).mark k.1).comap (.mulRight R (k.2.elim 1 (G ·) ⊗ₜ 1))) Q

instance [Module.Finite Qbar E] : Module.Finite Qbar (Submodule.map₂ (TensorProduct.mk ..) E (S.sections g)) :=
  .of_fg (.map₂ _ (Module.Finite.iff_fg.1 inferInstance) (Module.Finite.iff_fg.1 inferInstance))

variable {E} in
omit [Fintype α] in
theorem mem_map₂_iff {z : BivariateModule S R α} : (∀ a, z a ∈ (Submodule.map₂ (TensorProduct.mk ..) E (S.sections g)).baseChange R) ↔ ∃ v, (∀ p, v p ∈ E.baseChange R) ∧ spread g v = z := by
  refine ⟨fun h => ?_, fun ⟨v, m, e⟩ a => e ▸ mem_baseChange.2 fun l => (slice_expand l v a).symm.subst <|
    sum_mem fun p _ => Submodule.apply_mem_map₂ (TensorProduct.mk ..) (mem_baseChange.1 (m _) l) (S.basis g p).2⟩
  let A := (Submodule.pi .univ fun _ => E.baseChange R).map (expand g ())
  have : Submodule.map₂ (TensorProduct.mk ..) E (S.sections g) ≤ (A.restrictScalars Qbar).comap (TensorProduct.mk _ R _ 1) := Submodule.map₂_le.2 fun x a y b =>
    ⟨fun p => 1 ⊗ₜ ((S.basis g).repr ⟨y, b⟩ p.2 • x), fun _ _ => Submodule.tmul_mem_baseChange_of_mem _ (E.smul_mem _ a),
      .trans (by simp [expand_apply, tmul_sum, -Module.Basis.sum_repr]) congr((1 : R) ⊗ₜ[Qbar] (x ⊗ₜ[Qbar] ($((S.basis g).sum_repr ⟨y, b⟩)).1))⟩
  choose v m e using fun a => (Submodule.baseChange_eq_span R _).trans_le (Submodule.span_le (p := A) |>.2 (Set.image_subset_iff.2 this)) (h a)
  exact ⟨fun p => v p.1 ((), p.2), fun _ => m _ _ trivial, funext fun a => (expand_apply ..).trans ((expand_apply (v a) ()).symm.trans (e a))⟩

theorem exists_square [Countable J] [Module.Finite Qbar E] (pos : 0 < n) {ρ : R →ₐ[Qbar] R} (comm : ∀ q ∈ Q, ∀ a x, Commute (ρ x) (l (q.2 a))) {s : Finset J}
    (uses : ∀ q ∈ Q, q.1.2 ∈ s.insertNone) : ∃ y : Marked R R J (α → R ⊗[Qbar] S.Ring), y.top ≤ .pi .univ (fun _ => E.baseChange R) ∧ (∀ G, y.solve s G = folded n E l Q (ρ <| G ·)) ∧
      ∀ {N : ℕ} {M : J → Matrix (S.Index g) (S.Index g) Qbar} {f P P'}, Folds (ι := Fin N) (fun j => (j.elim 0 M).map (algebraMap _ R)) f P P' →
        (∀ j r, combo R (S.basis g · |>.1) r ∈ (S.marked R (S.units n)).mark (m j) ↔ ∀ q, ∑ p, M j p q • r p = 0) → rdim R (square g n m E l Q) = N * rdim R (y.solve s f) := by
  let x := S.marked R (S.units n)
  let A (j) := ⨅ q ∈ Q, ⨅ (_ : q.1.2 = j), (x.mark q.1.1).comap (x.form (l <| q.2 ·))
  have mem (j r) : r ∈ A j ↔ ∀ q ∈ Q, q.1.2 = j → x.form (l <| q.2 ·) r ∈ x.mark q.1.1 := by simp only [A, Submodule.mem_iInf, Submodule.mem_comap]
  have move {q} (m : q ∈ Q) (c r) : x.form (l <| q.2 ·) (((x.along ρ.toRingHom).pi α).act c r) = x.form (l <| q.2 ·) r * ρ c.unop ⊗ₜ 1 := by
    simp [x, Finset.sum_mul, mul_assoc, (comm q m ..).eq]
  have stable (c j r) (h : r ∈ A j) : ((x.along ρ.toRingHom).pi α).act c r ∈ A j := (mem ..).2 fun q m e => move m .. ▸ mul_mem _ ((mem ..).1 h q m e)
  have split {p : Option J → _ → Prop} : (∀ q ∈ Q, p q.1.2 q) ↔ (∀ q ∈ Q, q.1.2 = none → p none q) ∧ ∀ j ∈ s, ∀ q ∈ Q, q.1.2 = some j → p j q :=
    ⟨by grind, fun h q m => by have := uses q m; rcases e : q.1.2 with _ | j; exacts [h.1 q m e, h.2 j (by simpa [e] using this) q m e]⟩
  let y : Marked R R J _ := ⟨((x.along ρ.toRingHom).pi α).act, .pi .univ (fun _ => E.baseChange R) ⊓ A none, (A ·),
    fun c r m => ⟨fun a t => mul_mem _ (m.1 a t), stable _ _ _ m.2⟩, fun c _ _ => stable c _ _⟩
  have : FinDim R y.top := finDim_inf
  refine ⟨y, inf_le_left, fun G => Submodule.ext fun r => ?_, fun {N M f P P'} fold eqs => ?_⟩
  · rw [mem_solve, mem_markedSolutionSubmodule, split (p := fun j q => ∑ a, LinearMap.mulRight R (l (q.2 a) ⊗ₜ 1) (r a) ∈ (x.mark q.1.1).comap (.mulRight R (j.elim 1 (ρ <| G ·) ⊗ₜ 1)))]
    simp +contextual only [Option.forall, cond_some, y, Submodule.mem_inf, mem, move]
    simp [x, funext_iff, forall_and, ← Algebra.TensorProduct.one_def, -Prod.forall, -map_sum]; tauto
  let σ : (S.Index g → α → R ⊗[Qbar] S.Ring) ≃ₗ[R] α × S.Index g → R ⊗[Qbar] S.Ring := { toFun r p := r p.2 p.1, invFun := unpack, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have key (r) (j : Option J) (k) (f : α → R) : ∑ a, spread g (σ r) a * f a ⊗ₜ 1 ∈ ((twoSided (S.units n) k (j.elim .zero m)).restrictScalars Qbar).baseChange R ↔
      ∀ q, x.form f (∑ p, j.elim 1 M p q • r p) ∈ x.mark k := by
    rw [show ∑ a, spread g (σ r) a * f a ⊗ₜ 1 = expand g () (x.form f <| r ·.2) by
      simp [spread, expand_apply, x, baseChange_mul, Finset.sum_mul, show ∀ p, σ r p = r p.2 p.1 from fun _ => rfl]; exact Finset.sum_comm, expand_mem (E := j.elim 1 M)]
    · simp only [map_sum, LinearMap.map_smul_of_tower, x]
    cases j; exacts [by simp [Blocks.Mark.map_zero (S.units_pos pos), map_eq_zero_iff _ (combo_injective (S.basis g)), funext_iff, Matrix.one_apply], eqs _]
  have mat (r) (M : Matrix (S.Index g) (S.Index g) Qbar) (q) : y.mat (M.map (algebraMap _ R)) r q = ∑ p, M p q • r p := funext fun a => by
    simp [y, x, Algebra.algebraMap_eq_smul_one, ← smul_tmul', ← Algebra.TensorProduct.one_def]
  rw [← Submodule.map_comap_eq_self (f := spread g ∘ₗ σ.toLinearMap) (q := square ..) fun z m => let ⟨v, _, e⟩ := mem_map₂_iff.1 (mem_markedSolutionSubmodule.1 m).1; ⟨unpack v, e⟩,
    realDim_map_eq₂ fun _ _ => (map_eq_zero_iff (spread g ∘ₗ σ.toLinearMap) (spread_injective.comp σ.injective)).1, fold.realDim_eq_of_folds (s := s) y fun r => ?_, Fintype.card_fin]
  simp only [Submodule.mem_comap, mem_markedSolutionSubmodule, mem_map₂_iff, LinearMap.comp_apply, LinearEquiv.coe_coe, spread_injective.eq_iff, exists_eq_right, LinearMap.mulRight_apply, key, mat]
  rw [split (p := fun j q => ∀ t, x.form (l <| q.2 ·) (∑ p, j.elim 1 M p t • r p) ∈ x.mark q.1.1)]
  exact ⟨fun h => ⟨fun p => ⟨fun a _ => h.1 (a, p), (mem ..).2 fun q m e => by simpa [Matrix.one_apply, -map_sum] using h.2.1 q m e p⟩,
    fun | none, _, _ => by simp | some j, k, p => (mem ..).2 fun q m e => h.2.2 j (by simpa using k) q m e p⟩, fun h => ⟨fun p => (h.1 p.2).1 p.1 trivial,
      fun q m e p => by simpa [Matrix.one_apply, -map_sum] using (mem ..).1 (h.1 p).2 q m e, fun j k q m e p => (mem j _).1 (h.2 j (by simpa) p) q m e⟩⟩

def translate [DecidableEq α] (G : Option J → F) : Problem S F α :=
  .ker (.diagonal fun _ => G none) ∪ (fun q => (q.1.1, (q.2 · * q.1.2.elim 1 (G ·)))) '' Q

end Omega

namespace Germs
open Omega
variable [Algebra Qbar F] [Algebra Qbar R] (γ : Germs F R)

open Classical in
def rise (i : ℕ) (c : F) : R := if c = 0 then 0 else if c = 1 then 1 else γ.lift c i

@[simp] theorem rise_zero (i) : γ.rise i 0 = 0 := by simp [rise]
@[simp] theorem rise_one (i) : γ.rise i 1 = 1 := by simp [rise]
theorem is_rise (c) : γ.HasGerm (γ.rise · c) c := by unfold rise; split_ifs with a b; exacts [a ▸ .zero, b ▸ .one, γ.is_lift c]

theorem tendsto_rise [Fintype K] {f} {b : K → S.ι → ℝ} (t : Problem.Tame f b) {W : Problem S F α} (fin : W.Finite) :
    Tendsto (fun i => f (W.map (γ.rise i)) (γ.un S i) / S.volume (γ.n i)) γ.filter (𝓝 (γ.limit f W)) := by
  have := fin.to_subtype
  have := γ.tendsto_limit t (fun w : W => w.1.1) (·.1.2) (fun w a i => γ.rise i (w.1.2 a)) fun _ _ => γ.is_rise _
  simp only [S.cast_volume, Problem.map, Set.image_eq_range]; rwa [Subtype.range_coe] at this

variable {γ} [IsHard (lin R)] [Countable J] {m : J → S.Mark} {a : S.ι → ℝ} {N : ℕ} {G : Option J → F} (model : γ.Models m a N G)
  (big : ∀ i, Module.finrank Qbar (S.sections (γ.round a i)) ≤ N * S.volume (γ.n i)) {Q : Set ((S.Mark × Option J) × (α → F))} (fin : Q.Finite)
include model big fin

theorem eventually_square {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in γ.filter, ∀ (E : Submodule Qbar S.Ring) [Module.Finite Qbar E] l (ρ : R →ₐ[Qbar] R), (∀ q ∈ Q, ∀ a x, Commute (ρ x) (l (q.2 a))) →
    |N * rdim R (folded (γ.n i) E l Q (ρ <| γ.stage G i ·)) - rdim R (square (γ.round a i) (γ.n i) m E l Q) / S.volume (γ.n i)| ≤ ε * Module.finrank Qbar E := by
  obtain ⟨s, uses⟩ := Conds.exists_uses (fin.image (Prod.map Prod.snd id))
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pos (N * card α)
  obtain ⟨δ, dp, mod⟩ := exists_wild_modulus R s p
  filter_upwards [isNear_iff.1 (model.2 s _ (mul_pos model.1 dp))] with i near E _ l ρ comm
  have : Nonempty (Fin (N * S.volume (γ.n i))) := ⟨0, mul_pos (by simpa using model.1) (by simpa using γ.volume_pos S i)⟩
  obtain ⟨_, f, _, _, fold, eqs, type⟩ := Blocks.exists_folds (R := R) (ι := Fin (N * S.volume (γ.n i))) (γ.un S i) (S.basis (γ.round a i)) m (by simpa using big i)
  obtain ⟨y, le, x, z⟩ := exists_square (g := γ.round a i) _ m E l Q (γ.pos i) comm (s := s) fun q m => (Conds.uses_iff.1 uses).2 _ ⟨q, m, rfl⟩
  have := finDim_of_le le
  have key := mod (γ.stage G i) f (fun v => by
    simpa [type, mul_right_comm _ (S.volume _ : ℝ), (γ.volume_pos S i).ne', ← mul_sub, abs_sub_comm (pair s v f), mul_le_mul_iff_right₀ model.1] using near v) y
  grw [← x, z fold eqs, Nat.cast_mul, mul_right_comm, mul_div_cancel_right₀ _ (γ.volume_pos S i).ne', ← mul_sub, abs_mul, key, realModuleDim_mono le, Marked.rdim_submodule_pi_eq_sum, ← lt.le]
  simp [rdim_baseChange_eq_finrank]; linarith

theorem tendsto_square [DecidableEq α] {e} (comm : ∀ i, ∀ q ∈ Q, ∀ a x, Commute (copyAlong e x) (γ.rise i (q.2 a))) (b) :
    Tendsto (fun i => rdim R (square (γ.round a i) (γ.n i) m (S.sections (γ.round b i)) (γ.rise i) Q) / S.volume (γ.n i) ^ 2) γ.filter
      (𝓝 (N * γ.dim (translate Q (copyAlong e <| G ·)) b)) := by
  have := fin.to_subtype
  have t := γ.tendsto_dim (Sum.elim (fun _ : α => .zero) fun q : Q => q.1.1.1)
    (Sum.elim (fun a b => Matrix.diagonal (fun _ => copyAlong e (G none)) b a) fun q a => q.1.2 a * q.1.1.2.elim 1 (copyAlong e <| G ·))
    (Sum.elim (fun a b i => Matrix.diagonal (fun _ => copyAlong e (γ.stage G i none)) b a) fun q a i => γ.rise i (q.1.2 a) * q.1.1.2.elim 1 (copyAlong e <| γ.stage G i ·))
    (Sum.rec (fun a b => by simp only [Sum.elim_inl, Matrix.diagonal_apply]; split_ifs; exacts [(γ.is_lift _).copy e, HasGerm.zero])
      fun q _ => (γ.is_rise _).mul (by cases q.1.1.2; exacts [.one, (γ.is_lift _).copy e])) b
  rw [Sum.range_eq] at t
  rw [Omega.translate, Set.image_eq_range]
  obtain ⟨C, dim⟩ := (γ.eventually_finrank_le b).exists
  refine (t.const_mul (N : ℝ)).congr_dist (Metric.tendsto_nhds.2 fun ε pos => ?_)
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pos C
  filter_upwards [eventually_square model big fin p] with i h
  specialize h (S.sections (γ.round b i)) _ ⟨copyAlong e, RamanujanBound.copyAlong_algebraMap⟩ (comm i)
  grw [dim, Nat.cast_mul, ← mul_assoc, mul_comm η, ← div_le_iff₀ (γ.volume_pos S i)] at h
  refine lt.trans_le' (le_of_eq_of_le ?_ h)
  rw [dist_zero_right, dist_eq_norm, norm_norm, scaled, ← S.cast_volume, sq, ← div_div, ← mul_div_assoc, ← sub_div, norm_div, Real.norm_natCast]
  refine congrArg (fun A : Submodule R _ => |N * rdim R A - _| / _) (Submodule.ext fun r => ?_)
  simp only [Problem.mem_sol, Set.forall_mem_range, mem_markedSolutionSubmodule, Sum.forall, Subtype.forall]
  simp [forall_and, and_assoc, Matrix.diagonal_apply, ite_tmul, Blocks.Mark.map_zero (γ.un_pos_blocks S i), mul_assoc, -Prod.forall, -Blocks.cast_units]

end Germs
end GaussianVarieties
