import Gln.GaussianModel.Varieties.MarkedSpace.Rational
import Gln.GaussianModel.Varieties.MarkedSpace.Divisor
import Gln.GaussianModel.Varieties.Transfer.Defs
import Gln.GaussianModel.Varieties.Germ.Ultrapower

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent MulOpposite Marked TensorProduct Matrix
open GaussianFoundations (Site)
open RamanujanBound (copyAlong)
variable {S : Blocks} {F F' R J α β ι : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ι]

namespace Marked
variable {Λ V : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [AddCommGroup V] [Module Λ V]

omit [Algebra Qbar R] in
theorem exists_conj_copy [Countable J] (e : Site ↪ Site) (v : J → R) : ∃ u : Rˣ, ∀ j, u * v j = copyAlong e (v j) * u := by
  obtain ⟨T, c, l⟩ := exists_lies v
  obtain ⟨g, h, _⟩ := FormsAsCovers.Hall.Angles.Values.exists_copy c (lying R T).zero_mem e
  obtain ⟨n, sur⟩ := exists_surjective_nat (Option J)
  obtain ⟨_, ⟨u, rfl⟩, _, k⟩ := OpField.swaps g ∅ (fun i => (n i).elim 0 v) (by simp) (by simp)
  exact ⟨u, fun j => let ⟨i, e⟩ := sur j; by simpa [e, RamanujanBound.copyAlong_eq (l.apply j) h] using k i⟩

omit [Algebra Qbar R] in
theorem solve_copy (x : Marked Λ R J V) [FinDim Λ x.top] (e s) (v : Option J → R) : rdim Λ (x.solve s (copyAlong e <| v ·)) = rdim Λ (x.solve s v) := by
  obtain ⟨u, h⟩ := exists_conj_copy e fun j : s.insertNone => v j
  have a := Carries.solve_le (s := s) (δ := 0) (f := (copyAlong e <| v ·)) (g := v) (u := u) (fun j m => ⟨0, u, by simp [h ⟨j, m⟩]⟩) x
  have b := Carries.solve_le (s := s) (δ := 0) (g := (copyAlong e <| v ·)) (f := v) (u := u⁻¹) (fun j m => ⟨0, ↑u⁻¹, by simp [(SemiconjBy.units_inv_symm_left (h ⟨j, m⟩)).eq]⟩) x
  linarith

variable {M : Type} [AddCommGroup M] [Module Qbar M]

variable (R) in
def combo (b : β → M) : (β → R) →ₗ[R] R ⊗[Qbar] M := Fintype.linearCombination R (1 ⊗ₜ b ·)

theorem combo_apply (b : β → M) (r : β → R) : combo R b r = ∑ p, r p ⊗ₜ b p := by simp [combo, Fintype.linearCombination_apply, smul_tmul']

theorem exists_equations (b : β → M) (A : Submodule Qbar M) : ∃ E : Matrix β β Qbar, ∀ r, combo R b r ∈ A.baseChange R ↔ ∀ q, ∑ p, E p q • r p = 0 := by
  obtain ⟨p, x, y⟩ := exists_retraction_of_fg (IsNoetherian.noetherian (A.comap (Fintype.linearCombination Qbar b)))
  classical
  refine ⟨LinearMap.toMatrixRight' (p - .id), fun r => ?_⟩
  have key (c : β → Qbar) : ∑ p, c p • b p ∈ A ↔ (LinearMap.toMatrixRight' (p - .id)).toLinearMapRight' c = 0 := by
    rw [LinearEquiv.symm_apply_apply]; exact .trans ⟨y c, fun e => (e ▸ x c :)⟩ sub_eq_zero.symm
  simp only [← Module.forall_dual_apply_eq_zero_iff Qbar (V := R)]
  rw [mem_baseChange, forall_comm]
  generalize LinearMap.toMatrixRight' (p - .id) = E at key
  simp [combo_apply, key, funext_iff, vecMul, dotProduct, mul_comm]

variable {A : Submodule Qbar M} (b : Module.Basis β Qbar A)

theorem combo_eq : combo R (fun p => (b p).1) = A.subtype.baseChange R ∘ₗ (b.baseChange R).equivFun.symm.toLinearMap :=
  LinearMap.ext fun r => by simp [combo, Fintype.linearCombination_apply]

theorem combo_injective : Function.Injective (combo R fun p => (b p).1) :=
  combo_eq (R := R) b ▸ (Module.Flat.lTensor_preserves_injective_linearMap _ A.injective_subtype).comp (LinearEquiv.injective _)

theorem range_combo : (combo R fun p => (b p).1).range = A.baseChange R := by rw [combo_eq, LinearEquiv.range_comp]; rfl

end Marked

namespace Blocks
variable {u : S.ι → ℕ} {g : S.ι → ℤ}

@[simp] theorem marked_act (c v) : (S.marked R u).act c v = v * c.unop ⊗ₜ 1 := rfl
@[simp] theorem lineSpace_act (c v) : (S.lineSpace R u g).act c v = v * c.unop ⊗ₜ 1 := rfl
@[simp] theorem lineSpace_top : (S.lineSpace R u g).top = (S.sections g).baseChange R := rfl
@[simp] theorem lineSpace_mark : (S.lineSpace R u g).mark = (S.marked R u).mark := rfl
instance : FinDim R (S.lineSpace R u g).top := inferInstanceAs (FinDim R ((S.sections g).baseChange R))

theorem mark_zero (pos : ∀ i, 0 < u i) : (S.marked R u).mark .zero = ⊥ := by simp [Mark.map_zero pos]

theorem _root_.GaussianVarieties.Problem.sol_eq (W : Problem S R α) : W.sol u g = (S.lineSpace R u g).sol W.conds := by
  ext; simp only [Problem.mem_sol, mem_sol, Problem.conds, Set.forall_mem_image, form_apply]; rfl

theorem combo_mul (b : β → S.Ring) (r : β → R) (c : R) : combo R b r * c ⊗ₜ 1 = combo R b (r · * c) := by simp [combo_apply, Finset.sum_mul]

theorem exists_folds [Countable J] [Nonempty ι] [DecidableEq ι] [DecidableEq β] (u) (b : Module.Basis β Qbar (S.sections g)) (m : J → S.Mark)
    (l : Fintype.card β ≤ Fintype.card ι) : ∃ (E : J → Matrix β β Qbar) (f : Option J → R) (P Q : _), Folds (ι := ι) (fun j => (j.elim 0 E).map (algebraMap _ R)) f P Q ∧
      (∀ j r, combo R (b · |>.1) r ∈ (S.marked R u).mark (m j) ↔ ∀ q, ∑ p, E j p q • r p = 0) ∧
      ∀ s v, rdim R (((S.lineSpace R u g).reindex m).solve s v) = Fintype.card ι * pair s v f := by
  choose E e using fun j => exists_equations (R := R) (b · |>.1) ((((m j).ideal u).map S.reduce).restrictScalars Qbar)
  obtain ⟨f, P, Q, h⟩ := Marked.exists_folds (ι := ι) (fun j => (j.elim 0 E).map (algebraMap _ R)) (by simpa)
  refine ⟨E, f, P, Q, h, e, fun s v => ?_⟩
  rw [pair_comm, pair, ← h.realDim_eq_of_folds _ (A := (((S.lineSpace R u g).reindex m).solve s (evens <| v ·)).comap (combo R (b · |>.1))) fun r => ?_,
    ← realDim_map_eq₂ (A := Submodule.comap _ _) fun _ _ => (map_eq_zero_iff _ (combo_injective b)).1, Submodule.map_comap_eq_self (by exact inf_le_left.trans (range_combo b).ge)]
  · exact (solve_copy ..).symm
  simp [mem_solve, Option.forall, combo_mul, e, (range_combo b).le ⟨r, rfl⟩, map_eq_zero_iff _ (combo_injective b), funext_iff, odds, Finset.sum_mul,
    ← Algebra.commutes, Algebra.smul_def, mul_assoc]

variable (S) in
def volume (n : ℕ) : ℕ := ∏ i, S.units n i ^ (S.factor i).d

theorem cast_volume (n : ℕ) : (S.volume n : ℝ) = S.vol (S.units n) := by simp [volume, vol]

end Blocks

namespace Germs
variable (γ : Germs F R)

theorem volume_pos (S : Blocks) (i) : (0 : ℝ) < S.volume (γ.n i) := S.cast_volume _ ▸ γ.vol_pos S i

abbrev un (S : Blocks) (i : ℕ) : S.ι → ℕ := S.units (γ.n i)

theorem un_pos_blocks (S : Blocks) (i k) : 0 < γ.un S i k := S.units_pos (γ.pos i) k

abbrev round (a : S.ι → ℝ) (i : ℕ) (k : S.ι) : ℤ := ⌈a k * γ.un S i k⌉

theorem round_int (a : ℤ) (i) : γ.round (S := S) (fun _ => a) i = fun k => a * γ.un S i k := funext fun k => by rw [round]; exact_mod_cast Int.ceil_intCast (R := ℝ) _

theorem eventually_finrank_le (a : S.ι → ℝ) : ∀ᶠ c : ℕ in atTop, ∀ i, Module.finrank Qbar (S.sections (γ.round a i)) ≤ c * S.volume (γ.n i) :=
  let ⟨C, _, h⟩ := γ.exists_finrank_le a
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop C).mono fun c l i => by exact_mod_cast (div_le_iff₀ (γ.volume_pos S i)).1 (S.cast_volume _ ▸ (h i).trans l)

class HasSections : Prop where
  out {S : Blocks} {J : Type} [Fintype J] (m : J → S.Mark) {a : S.ι → ℝ} : (∀ k, 0 < a k) →
    γ.IsRational (S.volume <| γ.n ·) fun i => (S.lineSpace R (γ.un S i) (γ.round a i)).reindex m

variable {γ} {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] {w : ℕ → ℝ} {x : ∀ i, Marked R R J (V i)} [∀ i, FinDim R (x i).top]

theorem isRational_of_finite (h : ∀ s : Finset J, γ.IsRational w fun i => (x i).reindex (Subtype.val : s → J)) : γ.IsRational w x := fun s ε pos => by
  obtain ⟨c, p, f, n⟩ := h s .univ ε pos
  obtain ⟨f, rfl⟩ := (Option.map_injective Subtype.val_injective).surjective_comp_right f
  have key {V : Type} [AddCommGroup V] [Module R V] (x : Marked R R J V) (v) : x.solve s v = (x.reindex (Subtype.val : s → J)).solve .univ (v ∘ Option.map Subtype.val) := by
    ext; simp [mem_solve, Option.forall]
  exact ⟨c, p, f, isNear_iff.2 ((isNear_iff.1 n).mono fun i h v => by rw [pair, key, key]; exact h _)⟩

theorem IsRational.along (h : γ.IsRational w x) (e) : γ.IsRational w fun i => (x i).along (copyAlong e) := fun s ε pos =>
  let ⟨c, p, f, n⟩ := h s ε pos; ⟨c, p, f, isNear_iff.2 ((isNear_iff.1 n).mono fun i h v => by have := h v; rwa [← solve_copy _ e] at this)⟩

variable (γ) in
theorem isRational_lineSpace [γ.HasSections] {a : S.ι → ℝ} (pos : ∀ k, 0 < a k) : γ.IsRational (S.volume <| γ.n ·) fun i => S.lineSpace R (γ.un S i) (γ.round a i) :=
  isRational_of_finite fun _ => HasSections.out _ pos

theorem Hom.hasSections {γ' : Germs F' R} (h : γ.Hom γ') [γ.HasSections] : γ'.HasSections := ⟨fun {S J} _ m a pos s ε p => by
  obtain ⟨c, cp, f, n⟩ := HasSections.out (γ := γ) m pos s _ (half_pos p)
  refine ⟨c, cp, (h.emb <| f ·), isNear_iff.2 (eventually_forall_of_seq fun v => ?_)⟩
  have t := Marked.tendsto_pair γ'.filter s v fun i => γ.stage f (h.index i)
  simp only [show ∀ x, UltraPower.mk _ _ = _ from h.mk_lift] at t
  filter_upwards [h.tendsto.eventually (isNear_iff.1 n), ((t.sub (γ'.tendsto_pair s v (h.emb <| f ·))).const_mul c).abs.eventually_le_const (u := ε / 2) (by simpa)] with i x y
  have := x (v i); unfold round un at this ⊢; rw [h.n_eq]; grind⟩

instance [γ.HasSections] (U) : (γ.ultra U).HasSections := (γ.toUltra U).hasSections

instance : γ.all.HasSections := ⟨fun {S J} _ m a _ s ε p => by
  obtain ⟨c, l, cp⟩ := ((γ.eventually_finrank_le a).and (eventually_gt_atTop 0)).exists
  have (i : _) : Nonempty (Fin (c * S.volume (γ.n i))) := ⟨0, mul_pos cp (by simpa using γ.volume_pos S i)⟩
  choose _ f _ _ _ _ e using fun i => Blocks.exists_folds (R := R) (ι := Fin (c * S.volume (γ.n i))) (γ.un S i) (Module.finBasis _ (S.sections (γ.round a i))) m (by simpa using l i)
  refine ⟨c, by simpa, fun j => .mk _ (f · j), isNear_iff.2 (eventually_forall_of_seq fun v => ?_)⟩
  have t : Tendsto (fun i => pair s (v i) (γ.all.stage (fun j => .mk _ (f · j)) i)) γ.filter
    (𝓝 (pair s (fun j => UltraPower.mk γ.filter (v · j)) fun j => .mk _ (f · j))) := by simpa only [Emb.id_apply] using γ.all.tendsto_pair s v fun j => .mk _ (f · j)
  filter_upwards [(((Marked.tendsto_pair γ.filter s v f).sub t).const_mul (c : ℝ)).abs.eventually_le_const (u := ε) (by simpa)] with i h
  erw [e]; simpa [mul_right_comm _ (S.volume _ : ℝ), (γ.volume_pos S i).ne', mul_sub] using h⟩

instance (priority := 90) [γ.HasModels] : γ.HasSections := ⟨fun {S J} _ m a pos s ε p => by
  let m' (j : s.insertNone) : S.Mark := j.1.elim .zero m
  obtain ⟨y, h⟩ := HasModels.out (γ := γ) Unit m' pos (ε := ε / 5) (by positivity)
  generalize hD : γ.dim (∅ : Problem S F Unit) a = D at h
  have Dp : 0 ≤ D := hD ▸ γ.dim_nonneg
  obtain ⟨y, rfl⟩ := Subtype.val_injective.surjective_comp_right y
  obtain ⟨T, c, l⟩ := exists_lies y
  obtain ⟨e, he⟩ := Angles.Exact.exists_onto_compl c
  let U := UltraPower R γ.filter
  have off (x : U) : Lies Tᶜ (copyAlong e x) := he ▸ RamanujanBound.lies_copyAlong e x
  let K (v : Option J → U) : Submodule U U := ⨅ j : s.insertNone, (LinearMap.mulRight U (copyAlong e (v j) * γ.emb (y j))).ker
  have near (v : ℕ → Option J → R) : ∃ d, Tendsto (fun i => rdim R (((S.lineSpace R (γ.un S i) (γ.round a i)).reindex m).solve s (v i)) / S.volume (γ.n i)) γ.filter (𝓝 d) ∧
      |d - D * rdim U (K fun j => .mk _ (v · j))| ≤ ε / 5 := by
    refine ⟨_, (γ.all.tendsto_dim m' (fun j (_ : Unit) => copyAlong e (UltraPower.mk _ (v · j))) (fun j _ i => copyAlong e (v i j)) (fun j _ => by rw [Emb.id_apply, ultraMk_apply]; exact mk_copyAlong γ.filter e (v · j)) a).congr fun i => ?_,
      le_of_eq_of_le (congrArg (|_ - D * ·|) ?_) (h _ fun j _ _ => ⟨T, l.apply j.1, off _⟩)⟩
    · rw [S.cast_volume, ← solve_copy _ e, rdim_solve_eq_dim]
      refine congrArg (fun A : Submodule R _ => rdim R A / _) (Submodule.ext fun r => ?_)
      simp only [Problem.mem_sol, Set.forall_mem_range, mem_sol, Conds.ofTuple, Set.forall_mem_image]
      simp [Option.forall, m', Blocks.Mark.map_zero (γ.un_pos_blocks S i), -Blocks.cast_units]
    · rw [eq_sub_iff_add_eq, ← show rdim U (Unit → U) = Fintype.card Unit by simp, ← Fintype.sum_unique fun _ : Unit => rdim U (K fun j => .mk _ (v · j)), ← Marked.rdim_submodule_pi_eq_sum]
      refine .trans (congrArg (fun A : Submodule U _ => rdim U A + _) (Submodule.ext fun r => ?_)) (realDim_ker_add_lrank _)
      simp [K, funext_iff, vecMul, dotProduct, Unique.forall_iff (α := Unit), mul_assoc, fun j x => (Apart.commute ⟨T, γ.emb.lies_iff.2 (l.apply j), off x⟩).eq]
  have null : D * rdim U (LinearMap.mulRight U (γ.emb (y none))).ker ≤ ε / 5 := by
    obtain ⟨d, t, b⟩ := near fun _ j => j.elim 1 0
    have (i : _) : ((S.lineSpace R (γ.un S i) (γ.round a i)).reindex m).solve s (·.elim 1 0) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun v m => by simpa [← Algebra.TensorProduct.one_def] using ((mem_solve _).1 m).2 none (by simp)
    simp only [fun i => congrArg (fun A : Submodule R _ => rdim R A) (this i)] at t
    obtain rfl : 0 = d := by simpa using t
    grw [realModuleDim_mono (B := K fun j => .mk _ fun _ => j.elim 1 0) (le_iInf fun | ⟨none, _⟩ => by simp [← Pi.one_def] | ⟨some _, _⟩ => by simp [← Pi.zero_def])]
    linarith [(abs_le.1 b).1]
  refine ⟨D + ε / 5, by positivity, (·.elim 0 (y ·)), isNear_iff.2 (eventually_forall_of_seq fun v => ?_)⟩
  obtain ⟨d, t, b⟩ := near v
  refine (t.sub ((γ.tendsto_pair s v _).const_mul _)).abs.eventually_le_const ?_
  generalize (fun j => UltraPower.mk γ.filter (v · j)) = v at b
  have lf (j : Option J) : Lies T (γ.emb (j.elim 0 (y ·))) := γ.emb.lies_iff.2 (by cases j; exacts [(lying F T).zero_mem, l.apply _])
  have eq : pair s v (fun j => γ.emb (j.elim 0 (y ·))) = rdim U ↥(K v ⊓ (LinearMap.mulRight U (copyAlong e (v none))).ker) := by
    refine (solve_copy _ e ..).symm.trans ((solve_apart off lf (fun _ _ => (Apart.commute ⟨T, lf _, off _⟩).symm) v).symm.trans
      (congrArg (fun A : Submodule U U => rdim U A) (Submodule.ext fun r => ?_)))
    simp +contextual [mem_solve_kernels, K, Option.forall, ← mul_assoc, iff_def]
  have sum := realModuleDim_inf_ker_add_map (.mulRight U (copyAlong e (v none))) (K v)
  have le := realModuleDim_mono (A := (K v).map (.mulRight U (copyAlong e (v none)))) (B := (LinearMap.mulRight U (γ.emb (y none))).ker)
    (Submodule.map_le_iff_le_comap.2 (iInf_le_of_le ⟨none, by simp⟩ fun r m => (mul_assoc ..).trans m))
  rw [← eq] at sum
  generalize hp : pair s v _ = q at sum
  have q0 : 0 ≤ q := hp ▸ pair_nonneg
  have q1 : q ≤ 1 := hp ▸ pair_le_one
  rw [← sum, abs_le] at b
  rw [abs_lt]; constructor <;> nlinarith [b.1, b.2, mul_nonneg Dp (realModuleDim_nonneg (R := U) (M := (K v).map (.mulRight U (copyAlong e (v none)))))]⟩

end Germs
end GaussianVarieties
