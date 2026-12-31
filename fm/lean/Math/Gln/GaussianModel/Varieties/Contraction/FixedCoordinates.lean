import Gln.GaussianModel.Varieties.Contraction.CompositeProblem
import Gln.GaussianModel.Varieties.Contraction.IntegralKernel
import Gln.GaussianModel.Varieties.Transfer.SolutionKernel

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound Function Finset TensorProduct Local Local.Value
open Jets (Idx)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} {v : Place A} [Ring Λ] {S : Blocks}

namespace Layout
variable (L : Layout S G) (X : Variety A) [e : Embedded X S] [Jets.Base X]

theorem small {H} (a : (e.bounds L.u).Adm H) {s : ∀ _, Set X.A} (le : ∀ i, s i ⊆ H i) : Small L.frame s := by
  obtain ⟨g, D, l, k⟩ := a
  obtain ⟨C, h⟩ := Jets.exists_basis X D
  choose β b l using fun i => h _ (L.pos i) _ (l i)
  exact small_of_card (fun i k => (b i k).1) (C := C) (by simpa [L.card]) fun i _ m =>
    (Submodule.mem_span_range_iff_exists_fun A).2 (((b i).mem_submodule_iff'.1 (k i (le i m))).imp fun _ => .symm)

variable {X} in
def based {g : G.I → X.G} {β : G.I → Idx} (a : (e.bounds L.u).Adm (X.deg <| g ·)) (b : ∀ i, Basis (β i) A (X.deg (g i))) :
    Based L.frame (e.bounds L.u) (fun i => (X.deg (g i) : Set X.A)) β :=
  .of b (fun _ => (X.O.proj _).codRestrict _ (X.O.proj_mem _)) (fun _ p => Subtype.ext (X.O.proj_of_mem p.2)) fun _ k =>
    L.small X (Bounds.mul _ k a) fun i _ ⟨_, m, j, q⟩ => q ▸ Submodule.mul_mem_mul m (b i j).2

omit [Jets.Base X] in
theorem adm_nat (d : ℕ) : (e.bounds L.u).Adm fun i => X.deg (d • e.unit (L.u i)) := by simpa using L.adm_whole X d

omit [Jets.Base X] in
theorem top_nat (Q : G.Value Λ) (N) (d : ℕ) : L.top X Q N d = Q.sub _ _ _ N ⊓ Q.part _ _ fun i => X.deg (d • e.unit (L.u i)) := by
  simp only [top, ← natCast_zsmul, ← L.degree_int X]; rfl

variable (G S) in
abbrev fixed : Layout S G := { u _ := 1, pos _ _ := one_pos, conj _ := .id _, frame := .one, card := by simp [Blocks.vol] }

end Layout

theorem Place.isUnitLayout_at_each_place_fixed (v : Place A) (C : Factor) : v.IsUnitLayout (fun _ => false) (.fixed v.toLocal (C.blocks false)) :=
  ⟨nofun, by simp [Place.scale, Blocks.units, Factor.blocks], fun _ => rfl⟩

section
variable {T P : v.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)]
  [∀ i, IsScalarTower A (T i) (P i)] {𝒯 : Bounds A T} {E : ∀ i, Set (P i)} {β : Idx} (b : Based (G := v.toLocal) .one 𝒯 E fun _ => β) {Q : v.Value Λ}
  {N : Submodule Λ Q} {s : Q.Tens P .one 𝒯}

theorem eval_const {l} {x : Vec P .one 𝒯} (a : A) (h : ∀ i, l i () (x.1 i ()) = a) (q) : Q.eval (l : Cov P .one) (Q.pure x q) = Q.scalar (algebraMap A _ a) q := by
  rw [eval_pure, show pair l x.1 = fun _ _ _ => a from funext₃ fun i _ _ => h i]; exact congrArg (Q.op · q) (v.mat_const a)

namespace Based

def vec₁ (k : β) : Vec P .one 𝒯 := ⟨fun i _ => b.vec i k, fun K a =>
  have ⟨J, _, v, h⟩ := b.small K a; ⟨J, ‹_›, v, fun i _ ⟨t, m, _, q⟩ => h i ⟨t, m, k, q⟩⟩⟩

def cov₁ (k : β) : Cov (G := v.toLocal) P .one := fun i _ => b.cov i k

theorem eval_vec (k l q) : Q.eval (b.cov₁ k) (Q.pure (b.vec₁ l) q) = if k = l then q else 0 := (eval_const _ (b.dual · k l) q).trans (by split <;> simp)

theorem sum_pure (h : s ∈ Q.part .one 𝒯 E) : ∑ k, Q.pure (b.vec₁ k) (Q.eval (b.cov₁ k) s) = s := Tens.ext fun l => by
  simp only [map_sum, eval_pure]
  exact eval_rel h _ _ l (.of_forall fun i u p m => by simpa [pair, vec₁, cov₁, mul_comm] using congrArg (l i u) (b.sum i p m))

theorem pure_mem (k q) : Q.pure (b.vec₁ k) q ∈ Q.part .one 𝒯 E := (Value.pure_mem (N := ⊤) (fun _ _ => id) trivial fun i _ => Submodule.subset_span (b.mem i k)).2

theorem mem_sub (st : Q.Stable N) (h : s ∈ Q.part .one 𝒯 E) : s ∈ Q.sub P .one 𝒯 N ↔ ∀ k, Q.eval (b.cov₁ k) s ∈ N :=
  ⟨fun m _ => Value.mem_sub.1 m _, fun m => b.sum_pure h ▸ sum_mem fun k _ => (Value.pure_mem st (m k) fun i _ => Submodule.subset_span (b.mem i k)).1⟩

end Based
end

variable (v) (Z : Variety A) [e : Embedded Z S] [Jets.Base Z] (d : ℕ)

def Place.based := (Layout.fixed v.toLocal S).based (β := fun _ => .of (Index Z 1 d)) (Layout.adm_nat _ Z d) fun _ => basis Z 1 d

omit [Jets.Base Z] in
theorem bar_map (f : S.Poly A) : e.bar (f.map (algebraMap A Qbar)) = 1 ⊗ₜ e.reduce f := by
  rw [Embedded.bar, MvPolynomial.aeval_map_algebraMap]
  exact congr($(MvPolynomial.aeval_unique ((Algebra.TensorProduct.includeRight (A := Qbar)).comp e.reduce)) f).symm

omit [Jets.Base Z] in
theorem bar_surjective : Surjective (e.bar (X := Z)) := fun x => by
  induction x with
  | tmul c x => obtain ⟨f, rfl⟩ := e.surjective x; exact ⟨c • f.map (algebraMap ..), by simp [bar_map, smul_tmul']⟩
  | add _ _ a b => exact e.bar.range.add_mem a b

omit [Jets.Base Z] in
theorem proj_mem_mark (m : S.Mark) (u g) {x} (h : x ∈ (m.ideal u).map e.bar) : (Z.O.proj g).baseChange Qbar x ∈ (m.ideal u).map e.bar := by
  obtain ⟨f, n, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (bar_surjective Z)).1 h
  obtain ⟨g, rfl⟩ := e.degree.surjective g
  convert! Ideal.mem_map_of_mem e.bar (Transfer.component_mark n g) using 1
  clear n h
  induction f using MvPolynomial.induction_on' with
  | add _ _ a b => simp only [map_add, a, b]
  | monomial p c =>
    have k {B : Type} [CommRing B] (c : B) := MvPolynomial.isWeightedHomogeneous_monomial (fun s : S.Var => (Pi.single s.1 1 : S.ι → ℤ)) p c rfl
    have : e.bar (.monomial p c) = c ⊗ₜ e.reduce (.monomial p 1) := by
      simpa [smul_tmul', ← map_smul, MvPolynomial.smul_monomial] using congrArg (c • ·) (bar_map Z (.monomial p 1))
    classical rw [MvPolynomial.weightedHomogeneousComponent_of_mem (k c), this, LinearMap.baseChange_tmul, Z.O.proj_eq_ite (m := e.reduce _) ((e.deg_eq _).ge ⟨_, k (1 : A), rfl⟩)]
    simp [apply_ite e.bar, this, tmul_ite, eq_comm]

variable {v d} {Q : v.Value Λ} {N : Submodule Λ Q}

theorem mem_mark_fixed (w : Q.Stable N) (m : S.Mark) {s} (h : s ∈ Q.part .one _ fun _ => (Z.deg (d • e.unit 1) : Set Z.A)) :
    s ∈ (Layout.fixed v.toLocal S).mark Z Q N m ↔ ∀ k ∈ annihilatingForms₃ Z m d, ∑ p, Q.scalar (k p) (Q.eval ((v.based Z d).cov₁ p) s) ∈ N := by
  obtain ⟨i₀⟩ := Filter.nonempty_of_neBot v.filter.1
  rw [Layout.mark, mem_mark, show m.turn (Layout.fixed v.toLocal S).conj = m from funext fun _ => by simp [Blocks.Mark.turn, MvPolynomial.map_id]]
  refine ⟨fun H k ⟨φ, z, q⟩ => H _ k _ fun i _ x n => .trans ?_ (z _ (proj_mem_mark Z m 1 (d • e.unit 1) n)), fun H n ω l z => ?_⟩
  · clear n
    induction x with
    | add _ _ a b => simp only [map_add, mul_add, sum_add_distrib, a, b]
    | tmul c x =>
      have := congrArg (fun x : Z.deg _ => c • φ (1 ⊗ₜ x.1)) ((basis Z 1 d).sum_repr ⟨_, Z.O.proj_mem _ x⟩)
      conv_rhs at this => rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
      refine .trans ?_ this
      simp [-Basis.sum_repr, tmul_sum, mul_sum, sum_mul, q, mul_comm c]; rfl
  let K : Submodule Qbar _ := (((m.ideal 1).map e.bar).restrictScalars Qbar).dualAnnihilator.map (.pi fun p => LinearMap.applyₗ (1 ⊗ₜ (basis Z 1 d p).1))
  let D : Submodule A (Fin n → Index Z 1 d → A) := (K.restrictScalars A).comap (∑ k, ω k • (Algebra.linearMap A Qbar).compLeft _ ∘ₗ .proj k)
  obtain ⟨r, a, sp⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian D)
  choose c q using fun i => (Submodule.mem_span_range_iff_exists_fun A).1 (sp.ge (x := fun k p => l k i () (basis Z 1 d p))
    ⟨∑ k, ω k • (l k i ()).baseChange Qbar, (Submodule.mem_dualAnnihilator _).2 fun x m => by simpa using z i () x m, funext fun p => by simp [Algebra.algebraMap_eq_smul_one]⟩)
  have k j := w.mat .one (fun i => .of fun _ _ => c i j) <| H (fun p => ∑ k, ω k * algebraMap A _ (a j k p)) <|
    have ⟨φ, z, q⟩ := sp.le (Submodule.subset_span ⟨j, rfl⟩)
    ⟨φ, (Submodule.mem_dualAnnihilator _).1 z, fun p => by simpa using (congrFun q p).symm⟩
  have ev k : ∑ x : Fin r × _, Q.op (v.mat .one ((fun i => .of fun _ _ => c i x.1) * fun _ => .of fun _ _ => a x.1 k x.2)) (Q.eval ((v.based Z d).cov₁ x.2) s) = Q.eval (l k) s :=
    eval_rel h _ _ _ <| .of_forall fun i _ p m => by
      conv_rhs => rw [← (v.based Z d).sum i p m]
      simp only [map_sum, map_smul, Fintype.sum_prod_type_right]
      exact sum_congr rfl fun p _ => .trans (by simp [Matrix.mul_apply, ← sum_mul, mul_comm (∑ _, _), Based.cov₁]) (congrArg _ (congrFun₂ (q i) k p))
  have const a : v.mat .one (fun _ => .of fun _ _ => a) = algebraMap Qbar _ (algebraMap A _ a) := v.mat_const a
  convert N.sum_mem fun j (_ : j ∈ univ) => k j using 1
  simp only [← ev, Fintype.sum_prod_type, map_sum, map_mul, const, LinearMap.sum_apply, End.mul_apply, scalar, RingHom.comp_apply,
    op_comm (Algebra.commute_algebraMap_left _ (v.mat _ _))]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

end GaussianVarieties.Contract
