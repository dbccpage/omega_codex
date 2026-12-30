import Gln.GaussianModel.Varieties.Relation.Lifts

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct MulOpposite
open RamanujanBound (IsHard copyAlong)
open Fintype (card)
variable {S : Blocks} {F R J α β ι : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype ι]

instance (X : Factor) : Countable X.Coords :=
  have : Countable Qbar := Cardinal.mk_le_aleph0_iff.1 (by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar); Subtype.countable

namespace Omega

def twoSided (u : S.ι → ℕ) (m m' : S.Mark) : Ideal (S.Ring ⊗[Qbar] S.Ring) :=
  ((m.ideal u).map S.reduce).map (Algebra.TensorProduct.includeLeft (S := Qbar)) ⊔ ((m'.ideal u).map S.reduce).map Algebra.TensorProduct.includeRight

variable (S) in
structure Detects (r : ℕ) (δ : ℝ) (m m' : S.Spot → S.Mark) : Prop where
  le (n p) : S.thick n δ ≤ twoSided (S.units n) (m p) (m' p)
  near (B : ℕ) {ε : ℝ} : 0 < ε → ∃ s : Finset S.Spot, ∀ᶠ n in atTop, ∀ g ∈ Set.Icc (S.degree n r) (S.degree n B), ∀ h ∈ Set.Icc (S.degree n r) (S.degree n B),
    ∃ D : Submodule Qbar (S.Ring ⊗[Qbar] S.Ring), Module.Finite Qbar D ∧ Module.finrank Qbar D ≤ ε * S.volume n ^ 2 ∧
      ∀ f ∈ Submodule.map₂ (mk ..) (S.sections g) (S.sections h), (∀ p ∈ s, f ∈ twoSided (S.units n) (m p) (m' p)) → f ∈ (S.thick n δ).restrictScalars Qbar ⊔ D

variable {u : S.ι → ℕ} {g h : S.ι → ℤ} {n : ℕ}

omit [Fintype α] in
theorem slice_expand (l v) (a : α) : slice l (expand (R := R) g a v) = ∑ p, slice l (v (a, p)) ⊗ₜ (S.basis g p).1 := by
  rw [expand_apply, map_sum]; exact Finset.sum_congr rfl fun p _ => by induction v (a, p) <;> simp_all [add_tmul, smul_tmul']

section
variable {m : S.Mark} {E : Matrix (S.Index g) (S.Index g) Qbar} (e : ∀ r, combo R (S.basis g · |>.1) r ∈ (S.marked R u).mark m ↔ ∀ q, ∑ p, E p q • r p = 0)
include e

omit [Fintype α] in
theorem expand_mem {m' v} (a : α) : expand g a v ∈ ((twoSided u m' m).restrictScalars Qbar).baseChange R ↔ ∀ q, ∑ p, E p q • v (a, p) ∈ (S.marked R u).mark m' := by
  simp only [Blocks.marked_mark, mem_baseChange, slice_expand, map_sum, map_smul, Submodule.restrictScalars_mem, twoSided] at e ⊢
  generalize (m.ideal u).map S.reduce = J at e; generalize (m'.ideal u).map S.reduce = I
  replace e (c : S.Index g → Qbar) : ∑ p, c p • (S.basis g p).1 ∈ J ↔ ∀ q, ∑ p, E p q * c p = 0 := by
    have := e (c · • 1)
    simp only [combo_apply, smul_tmul, ← tmul_sum, slice_tmul, smul_smul, ← Finset.sum_smul, smul_eq_zero, one_ne_zero, or_false] at this
    obtain ⟨l, one⟩ := Module.Projective.exists_dual_eq_one Qbar (one_ne_zero (α := R))
    exact .trans ⟨fun h _ => J.smul_of_tower_mem _ h, fun h => by simpa [one] using h l⟩ this
  refine (forall_congr' fun l => ?_).trans forall_comm
  have key (f) : f ∈ I.map (Algebra.TensorProduct.includeLeft (S := Qbar)) ⊔ J.map Algebra.TensorProduct.includeRight ↔
      (Ideal.Quotient.mkₐ Qbar I).toLinearMap.rTensor _ f ∈ (J.restrictScalars Qbar).baseChange (S.Ring ⧸ I) := by
    have := Algebra.TensorProduct.map_ker (Ideal.Quotient.mkₐ Qbar I) (Ideal.Quotient.mkₐ Qbar J) Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
    rw [show RingHom.ker (Ideal.Quotient.mkₐ Qbar I) = I from Ideal.mk_ker, show RingHom.ker (Ideal.Quotient.mkₐ Qbar J) = J from Ideal.mk_ker] at this
    refine .trans ?_ (lTensor_exact (S.Ring ⧸ I) (f := (J.restrictScalars Qbar).subtype) (g := (Ideal.Quotient.mkₐ Qbar J).toLinearMap)
      (fun _ => by simp [Ideal.Quotient.eq_zero_iff_mem]) Ideal.Quotient.mk_surjective _)
    rw [← this, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]; rfl
  rw [key, mem_baseChange]
  simp only [map_sum, LinearMap.rTensor_tmul, slice_tmul, Submodule.restrictScalars_mem, e]
  refine forall_comm.trans (forall_congr' fun q => .trans ?_ ((Module.forall_dual_apply_eq_zero_iff Qbar (Ideal.Quotient.mkₐ Qbar I _)).trans Ideal.Quotient.eq_zero_iff_mem))
  simp only [map_sum, map_smul]; rfl

theorem contract_mem {v} (deg : v ∈ rows S R _ h) (f : α → R) :
    (∀ φ, ∑ a, contract g φ v a * f a ⊗ₜ 1 ∈ (S.marked R u).mark m) ↔ ∀ q, ∑ p, E p q • ∑ a, v (a, p) * f a ⊗ₜ 1 = 0 := by
  have mul (φ) (x : R ⊗[Qbar] S.Ring) (c) : value φ (x * c ⊗ₜ 1) = value φ x * c := by induction x <;> simp_all [add_mul]
  simp only [contract_eq, Blocks.combo_mul, ← map_sum, e]
  refine forall_comm.trans (forall_congr' fun q => .trans (by simp [mul]) ⟨eq_zero_of_value (h := h)
    (sum_mem fun p _ => Submodule.smul_of_tower_mem _ _ (sum_mem fun a _ => mul_mem _ (deg _ trivial))), fun z _ => by rw [z, map_zero]⟩)

end

variable [DecidableEq α]

def unpack : (α × β → R ⊗[Qbar] S.Ring) →ₗ[R] β → α → R ⊗[Qbar] S.Ring := .pi fun b => .funLeft R _ (·, b)

theorem exists_errors [Countable J] [DecidableEq β] [DecidableEq ι] {M : Option J → Matrix β β R} {f G P Q} (fold : Folds (ι := ι) M f P Q) {s δ} {a b : Rˣ} (ca : Carries s δ G f a)
    (cb : Carries s δ f G b) (y : Marked R R J (α → R ⊗[Qbar] S.Ring)) [FinDim R y.top] {θ : R →ₐ[Qbar] R} (act : ∀ c v k, y.act c v k = v k * θ c.unop ⊗ₜ 1) {X Z}
    (hX : ∀ v, v ∈ X ↔ ∀ i, unpack v i ∈ y.solve s G)
    (hZ : ∀ v, v ∈ Z ↔ (∀ b, unpack v b ∈ y.top) ∧ ∀ j ∈ s.insertNone, ∀ k, y.mat (M j) (unpack v) k ∈ y.cond j) :
    error X Z (.of fun p q => θ (if p.1 = q.1 then a * Q p.2 q.2 else 0)) h ≤ card ι * ((s.card + 1) * δ * rdim R y.top) ∧
      error Z X (.of fun p q => θ (if p.1 = q.1 then P p.2 q.2 * b else 0)) h ≤ card ι * ((s.card + 1) * δ * rdim R y.top) := by
  obtain ⟨one, two⟩ := fold.maps (s := s) (A := {r | (∀ b, r b ∈ y.top) ∧ ∀ j ∈ s.insertNone, ∀ k, y.mat (M j) r k ∈ y.cond j}) y fun _ => .rfl
  have inj (u : Rˣ) {r : ι → _} (z : (y.act (op u.1)).compLeft ι r = 0) : r = 0 :=
    (map_eq_zero_iff _ ((Module.End.isUnit_iff _).1 (u.isUnit.op.map y.act)).1.comp_left).1 z
  have key {β κ : Type} [Fintype β] [Fintype κ] {X Z f G} {u : R} (c : Carries s δ f G u) (N : Matrix β κ R) (L : _ →ₗ[R] ι → _) (mem : ∀ v ∈ X, ∀ i, L (unpack v) i ∈ y.solve s f)
      (k : ∀ v ∈ X, (∀ i, y.act (op u) (L (unpack v) i) ∈ y.solve s G) → (y.mat N (unpack v) = 0 → unpack v = 0) ∧ ∀ w, unpack w = y.mat N (unpack v) → w ∈ Z) :
      error X Z (.of fun (p : α × β) (q : α × κ) => θ (if p.1 = q.1 then N p.2 q.2 else 0)) h ≤ card ι * ((s.card + 1) * δ * rdim R y.top) := by
    have e (v) : unpack (times S (.of fun (p : α × β) (q : α × κ) => θ (if p.1 = q.1 then N p.2 q.2 else 0)) v) = y.mat N (unpack v) := funext₂ fun _ _ => by
      simp [unpack, act, Fintype.sum_prod_type_right, apply_ite θ, ite_tmul]
    let D := (Submodule.pi .univ fun _ => y.solve s G).comap ((y.act (op u)).compLeft ι ∘ₗ L ∘ₗ unpack)
    grw [← c.excess_solve_le_of_carries, ← excess_pi₂]
    refine .trans (b := exc (rows S R _ h ⊓ X) D) ?_ (excess_map_eq_excess_comap.ge.trans (excess_mono₄ (Submodule.map_le_iff_le_comap.2 fun v m i _ => ⟨_, mem v m.2 i, rfl⟩) le_rfl))
    rw [error, excess_comap_add_rdim_ker]
    refine sub_le_sub_left ((realDim_map_eq₂ fun v m z => ?_).ge.trans (realModuleDim_mono (le_inf (Submodule.map_mono inf_le_left) (Submodule.map_le_iff_le_comap.2 fun v m => ?_)))) _
    exacts [funext fun p => congrFun₂ ((k v m.1.2 (m.2 · trivial)).1 (by rw [← e, z, map_zero])) p.2 p.1, (k v m.1.2 (m.2 · trivial)).2 _ (e v)]
  have left (r) : y.mat (.of (a.1 * Q · ·)) r = y.mat Q ((y.act (op a.1)).compLeft ι r) := funext fun _ => by simp
  have right (r) : y.mat (.of (P · · * b.1)) r = (y.act (op b.1)).compLeft ι (y.mat P r) := funext fun _ => by simp
  refine ⟨key ca (.of (a.1 * Q · ·)) .id (fun v => (hX v).1) fun v _ m => ?_, key cb (.of (P · · * b.1)) (y.mat P) (fun v m => (one _ ((hZ v).1 m)).1) fun v m k => ?_⟩
  · obtain ⟨p, q⟩ := two ((y.act (op a.1)).compLeft ι (unpack v)) m
    rw [left]; exact ⟨fun z => inj a (by rw [← q, z, map_zero]), fun w e => (hZ w).2 (e ▸ p)⟩
  · rw [right]; exact ⟨fun z => by rw [← (one _ ((hZ v).1 m)).2, inj b z, map_zero], fun w e => (hX w).2 (e ▸ k)⟩

theorem baseChange_sup {M : Type} [AddCommGroup M] [Module Qbar M] (A B : Submodule Qbar M) : (A ⊔ B).baseChange R = A.baseChange R ⊔ B.baseChange R := by
  simp [Submodule.baseChange_eq_span, ← Submodule.span_union, ← Submodule.span_span_of_tower Qbar R (_ ∪ _), Submodule.span_union (R := Qbar), -Submodule.map_coe]

omit [DecidableEq α] in
theorem exc_omega_le_card_mul_finrank {A : Submodule R (α × S.Index g → R ⊗[Qbar] S.Ring)} [FinDim R A] {I : Ideal (S.Ring ⊗[Qbar] S.Ring)} {D : Submodule Qbar _} [Module.Finite Qbar D] {X}
    (k : ∀ v ∈ A, (∀ φ, contract g φ v ∈ X) ∧ ∀ a l, slice l (expand g a v) ∈ I.restrictScalars Qbar ⊔ D) : exc A (omega g I X) ≤ card α * Module.finrank Qbar D := by
  grw [omega, excess_inf_le₃, excess_eq_zero_of_le₂ (le_iInf fun φ v m => (k v m).1 φ), zero_add, ← iInf_univ, ← Finset.coe_univ]
  refine (excess_iInf_le₂ ..).trans ((Finset.sum_le_card_nsmul _ _ (rdim R (D.baseChange R)) fun a _ => ?_).trans (by simp [rdim_baseChange_eq_finrank]))
  rw [← excess_map_eq_excess_comap, excess_eq_realDim_map_mkQ]
  refine (realModuleDim_mono (B := (D.baseChange R).map (Submodule.mkQ _)) ?_).trans realDim_map_le₂
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ, Submodule.map_le_iff_le_comap]
  exact fun v m => (baseChange_sup ..).le (mem_baseChange.2 ((k v m).2 a))

theorem error_left {X'} (X : Submodule R (α → R ⊗[Qbar] S.Ring)) {Z} {u : Matrix α β R} : error X' Z u h ≤ 2 * error X' X 1 h + error X Z u h := by
  simpa using error_mul (X := X') (u := 1) X u

theorem error_right {X Z'} (Z : Submodule R (α → R ⊗[Qbar] S.Ring)) {u : Matrix β α R} : error X Z' u h ≤ 2 * error X Z u h + error Z Z' 1 h := by
  simpa using error_mul (X := X) (Y := Z') (u := u) Z 1

omit [DecidableEq α] in
theorem error_rows_left {X Z} {u : Matrix α β R} : error (rows S R _ h ⊓ X) Z u h = error X Z u h := by rw [error, error, inf_left_idem]

omit [DecidableEq α] in
theorem error_rows_right {X Z} {u : Matrix α β R} : error X (rows S R _ h ⊓ Z) u h = error X Z u h := by
  rw [error, error, exc, exc, Submodule.comap_inf, ← inf_assoc, inf_of_le_left (a := _ ⊓ X) (b := (rows S R β h).comap _) fun _ m => times_mem m.1]

theorem step_errors [DecidableEq ι] {K : Type} [Countable K] {m m' : S.Spot → S.Mark} {w : K → S.Mark} {c : K → α → R} {ρ : R →ₐ[Qbar] R} (comm : ∀ k a x, Commute (c k a) (ρ x))
    {E : S.Spot × α ⊕ K → Matrix (S.Index g) (S.Index g) Qbar} {f G P Q} (fold : Folds (ι := ι) (fun j => (j.elim 0 E).map (algebraMap _ R)) f P Q)
    (e : ∀ j r, combo R (S.basis g · |>.1) r ∈ (S.marked R (S.units n)).mark (Sum.elim (m' ·.1) w j) ↔ ∀ q, ∑ p, E j p q • r p = 0) {s δ} {a b : Rˣ} (ca : Carries s δ G f a)
    (cb : Carries s δ f G b) (θ : R →ₐ[Qbar] R) (pos : 0 < n) {I : Ideal _} (le : ∀ p, I ≤ twoSided (S.units n) (m p) (m' p)) {D : Submodule Qbar _} [Module.Finite Qbar D]
    (near : ∀ f ∈ Submodule.map₂ (mk ..) (S.sections h) (S.sections g), (∀ p, (∀ a, .inl (p, a) ∈ s) → f ∈ twoSided (S.units n) (m p) (m' p)) → f ∈ I.restrictScalars Qbar ⊔ D) :
    letI X := rows S R _ h ⊓ ⨅ j : ι, Submodule.comap (.funLeft R (R ⊗[Qbar] S.Ring) fun a : α => (a, j)) (solutions n θ <| .range fun k : (Finset.univ (α := α)).disjSum s =>
      (k.1.elim (fun _ => Blocks.Mark.zero) (·.elim (m ·.1) fun _ => .zero), k.1.elim (fun a => (Pi.single a (ρ (G none)) : α → R))
        fun (l : S.Spot × α ⊕ K) a => (l.elim (Pi.single ·.2 1) c : α → R) a * ρ (G l)))
    letI Z := omega g I (solutions n θ (.range fun k : s.toRight => (w k, c k)))
    letI ε := card ι * ((s.card + 1) * δ * rdim R (rows S R α h))
    error X Z (.of fun p q => θ (ρ (if p.1 = q.1 then a * Q p.2 q.2 else 0))) h ≤ 2 * ε + card α * Module.finrank Qbar D ∧
      error Z X (.of fun p q => θ (ρ (if p.1 = q.1 then P p.2 q.2 * b else 0))) h ≤ ε := by
  let x := (S.lineSpace R (S.units n) h).along θ.toRingHom
  let coef (k : S.Spot × α ⊕ K) : α → R := k.elim (Pi.single ·.2 1) c
  have move (k t v) : x.form (coef k) (((x.along ρ.toRingHom).pi α).act t v) = x.form (coef k · * ρ t.unop) v := by
    have (a : α) : Commute (θ (coef k a)) (θ (ρ t.unop)) := .map (by cases k; exacts [by simp [coef, Pi.single_apply, commute_iff_eq], comm ..]) θ
    simp [x, mul_assoc, (this _).eq]
  let y : Marked R R _ _ := ⟨((x.along ρ.toRingHom).pi α).act, rows S R α h, fun k => (x.mark (k.elim (m ·.1) fun _ => .zero)).comap (x.form (coef k)),
    ((x.along ρ.toRingHom).pi α).act_top, fun t k v m => by rw [Submodule.mem_comap, move, form_mul]; exact x.act_mark _ m⟩
  have : FinDim R y.top := inferInstanceAs (FinDim R (rows S R α h))
  let Z := rows S R _ h ⊓ ((⨅ p ∈ s.toLeft, (((twoSided (S.units n) (m p.1) (m' p.1)).restrictScalars Qbar).baseChange R).comap (expand g p.2)) ⊓
    ⨅ φ, (solutions n θ (.range fun k : s.toRight => (w k, c k))).comap (contract g φ))
  have mem (v) : v ∈ Z ↔ v ∈ rows S R _ h ∧ (∀ p, .inl p ∈ s → expand g p.2 v ∈ ((twoSided (S.units n) (m p.1) (m' p.1)).restrictScalars Qbar).baseChange R) ∧
    ∀ φ, contract g φ v ∈ solutions n θ (.range fun k : s.toRight => (w k, c k)) := by simp only [Z, Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_toLeft, Submodule.mem_comap]
  refine (exists_errors (h := h) (Z := Z) (θ := θ.comp ρ) fold ca cb y (fun _ _ _ => rfl) (fun v => ?_) fun v => ?_).imp
    (fun k => (error_right Z).trans (add_le_add (mul_le_mul_of_nonneg_left k zero_le_two) ?_)) fun k => (error_left Z).trans (.trans ?_ k)
  · simp only [Submodule.mem_inf, Submodule.mem_iInf, mem_solve, forall_and]
    refine and_congr ⟨fun m _ _ _ => m _ trivial, fun m p _ => m p.2 p.1 trivial⟩ (forall_congr' fun j => mem_solutions.trans ?_)
    simp only [Set.forall_mem_range, Subtype.forall, Option.forall, cond_some, y, Submodule.mem_comap, move]
    exact Sum.forall.trans (and_congr (by simp [x, unpack, funext_iff, Pi.single_apply, apply_ite θ, ite_tmul, Blocks.Mark.map_zero (S.units_pos pos)])
      (forall_congr' fun k => by simp [x, unpack, coef, mul_assoc]))
  · have mat (M : Matrix (S.Index g) (S.Index g) Qbar) (q) : y.mat (M.map (algebraMap _ R)) (unpack v) q = ∑ p, M p q • unpack v p := funext fun a => by
      simp [y, x, Algebra.algebraMap_eq_smul_one, ← smul_tmul', ← Algebra.TensorProduct.one_def]
    rw [mem, show (∀ b, unpack v b ∈ y.top) ↔ v ∈ rows S R _ h from ⟨fun m p _ => m p.2 p.1 trivial, fun m _ _ _ => m _ trivial⟩]
    simp only [mat]
    refine and_congr_right fun d => .symm (Option.forall.trans ((and_iff_right (by simp)).trans (Sum.forall.trans (and_congr (forall_congr' fun p => ?_) ?_))))
    · rw [expand_mem (m := m' p.1) (e (.inl p))]
      simp [y, x, coef, unpack, Pi.single_apply, apply_ite θ, ite_tmul, ← Algebra.TensorProduct.one_def]
    · simp only [mem_solutions, Set.forall_mem_range]; rw [forall_comm, Subtype.forall]
      refine forall_congr' fun k => ?_
      simp only [contract_mem (m := w k) (e (.inr k)) d, cond_some, y, Submodule.mem_comap, map_sum, LinearMap.map_smul_of_tower]
      simp [x, coef, unpack, Blocks.Mark.map_zero (S.units_pos pos)]
  · refine error_one.trans_le (exc_omega_le_card_mul_finrank fun v k => ?_)
    obtain ⟨d, p, q⟩ := (mem v).1 k.2
    exact ⟨q, fun a l => near _ (slice_expand l v a ▸ sum_mem fun p _ => Submodule.apply_mem_map₂ (mk ..) (mem_baseChange.1 (d _ trivial) l) (S.basis g p).2)
      fun t m => mem_baseChange.1 (p (t, a) (m a)) l⟩
  · rw [error_one, excess_eq_zero_of_le₂ (A := rows S R _ h ⊓ omega g I _) (B := Z) fun v k =>
      (mem v).2 ⟨k.1, fun p _ => mem_baseChange.2 fun l => le _ (mem_baseChange.1 ((mem_omega.1 k.2).2 _) l), (mem_omega.1 k.2).1⟩]; simp

end Omega

namespace Germs
open Omega
variable [DecidableEq α] {γ : Germs F R} {W : Problem S F α} {m m' : S.Spot → S.Mark} {a₀ N : ℕ} {δ : ℝ} {a : S.ι → ℝ}

omit [Algebra Qbar F] in
theorem _root_.GaussianVarieties.Omega.countable_problem (c : W.Countable) (G) : (problem m W G).Countable := have := c.to_subtype; Set.countable_range _

theorem Lifts.errors {K : Type} {m : K → S.Mark} {c : K → α → F} {P} (h : γ.Lifts (.range fun k => (m k, c k)) P) {x : ℕ → K → α → R} (e : ∀ k a, γ.HasGerm (x · k a) (c k a))
    (θ : R →ₐ[Qbar] R) (a) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ s : Finset K in atTop, ∀ᶠ i in γ.filter, letI A := solutions (γ.n i) θ (P i)
      letI B := solutions (γ.n i) θ (.range fun k : s => (m k, x i k)); error A B 1 (γ.round a i) ≤ ε * S.volume (γ.n i) ∧ error B A 1 (γ.round a i) ≤ ε * S.volume (γ.n i) :=
  (h.near e a pos).mono fun _ k => k.mono fun i k => by rwa [error_one, error_one, excess_solutions_eq_excess_sol θ (h.1 i) (Set.finite_range _), excess_solutions_eq_excess_sol θ (Set.finite_range _) (h.1 i)]

theorem exists_Icc {a : S.ι → ℝ} (γ : Germs F R) (l : ∀ k, a₀ ≤ a k) : ∀ᶠ B : ℕ in atTop, ∀ i, γ.round a i ∈ Set.Icc (S.degree (γ.n i) a₀) (S.degree (γ.n i) B) :=
  (eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (a j)).mono fun B h i => ⟨γ.le_round l i, fun k => Int.ceil_le.2 (by grw [h k]; simp [-Blocks.cast_units])⟩

theorem exists_conjugate [IsHard (lin R)] [Countable J] (γ : Germs F R) {f g : ℕ → Option J → R} (h : ∀ s, ∀ ε > 0, ∀ᶠ i in γ.filter, ∀ v, |pair s v (f i) - pair s v (g i)| ≤ ε) :
    ∃ u : ℕ → Rˣ × Rˣ, ∀ s, ∀ ε > 0, ∀ᶠ i in γ.filter, Carries s ε (f i) (g i) (u i).1 ∧ Carries s ε (g i) (f i) (u i).2 := by
  classical
  obtain ⟨t, -, all⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset J)
  obtain ⟨k, top, e⟩ := γ.exists_slow (p := fun k i => ∃ u : Rˣ × Rˣ, Carries (t k) (1 / (k + 1)) (f i) (g i) u.1 ∧ Carries (t k) (1 / (k + 1)) (g i) (f i) u.2) fun k =>
    let ⟨δ, p, mod⟩ := exists_modulus R (t k) (ε := 1 / (k + 1)) (by positivity)
    (h (t k) δ p).mono fun i h => let ⟨u, a⟩ := mod _ _ h; let ⟨v, b⟩ := mod _ _ fun v => (abs_sub_comm ..).trans_le (h v); ⟨(u, v), a, b⟩
  refine e.choice.imp fun u e s ε p => ?_
  filter_upwards [e, (all.comp top).eventually_ge_atTop s, (tendsto_one_div_add_atTop_nhds_zero_nat.comp top).eventually_le_const p] with i h a b using ⟨h.1.mono a b, h.2.mono a b⟩

theorem like_omega [IsHard (lin R)] (det : Detects S a₀ δ m m') (high : ∀ k, a₀ ≤ a k) (count : W.Countable) {G : Option (S.Spot × α ⊕ W) → F}
    (model : γ.Models (Sum.elim (m' ·.1) (·.1.1)) a N G) (big : ∀ i, Module.finrank Qbar (S.sections (γ.round a i)) ≤ N * S.volume (γ.n i)) {e : GaussianFoundations.Site ↪ GaussianFoundations.Site}
    (apart : ∀ w ∈ W, ∀ a, Lies (Set.range e)ᶜ (γ.lift (w.2 a))) (θ : R →ₐ[Qbar] R) :
    γ.Like θ a₀ 2 (fun i => (Sub.of (γ.n i) θ (γ.chosenLift (problem m W (copyAlong e <| G ·)) i)).pow (N * S.volume (γ.n i)))
      fun i => ⟨.of (α × S.Index (γ.round a i)), omega _ (S.thick (γ.n i) δ) (solutions (γ.n i) θ (γ.chosenLift W i))⟩ := by
  classical
  have := count.to_subtype
  have (i : _) : Nonempty (Fin (N * S.volume (γ.n i))) := ⟨0, mul_pos (by simpa using model.1) (by simpa using γ.volume_pos S i)⟩
  choose E f P Q fold eqs type using fun i => Blocks.exists_folds (R := R) (ι := Fin (N * S.volume (γ.n i))) (γ.un S i) (S.basis (γ.round a i))
    (Sum.elim (m' ·.1) (·.1.1) : S.Spot × α ⊕ W → _) (by simpa using big i)
  obtain ⟨u, car⟩ := γ.exists_conjugate (f := γ.stage G) (g := f) fun s ε p => (isNear_iff.1 (model.2 s _ (mul_pos model.1 p))).mono fun i h v => by
    simpa [type, mul_right_comm _ (S.volume _ : ℝ), (γ.volume_pos S i).ne', ← mul_sub, abs_sub_comm (pair s v (f i)), mul_le_mul_iff_right₀ model.1] using h v
  let ρ : R →ₐ[Qbar] R := ⟨copyAlong e, RamanujanBound.copyAlong_algebraMap⟩
  refine exists_and_exists_comm.2 ⟨fun i => Matrix.of fun p q => ρ (if p.1 = q.1 then (u i).1 * Q i p.2 q.2 else 0),
    fun i => Matrix.of fun p q => ρ (if p.1 = q.1 then P i p.2 q.2 * (u i).2 else 0), ?_⟩
  simp only [Omega.Small, ← forall_and, ← eventually_and]
  intro b large ε pos
  obtain ⟨C, dim⟩ := (γ.eventually_finrank_le b).exists
  obtain ⟨η, p, lt⟩ := exists_pos_mul_lt pos (4 * (N + N * card α * C + card α + C))
  obtain ⟨B, ia, ib⟩ := ((γ.exists_Icc high).and (γ.exists_Icc large)).exists
  obtain ⟨t, near⟩ := det.near B p
  have lift := lifts_honest_of_countable (γ := γ) (countable_problem (m := m) count (copyAlong e <| G ·))
  generalize γ.chosenLift (problem m W _) = H at lift
  have one := Lifts.errors (P := H) (m := Sum.elim (fun _ : α => Blocks.Mark.zero) fun k : S.Spot × α ⊕ W => k.elim (m ·.1) fun _ => .zero)
    (c := Sum.elim (Pi.single · (copyAlong e (G none))) fun k a => (k.elim (Pi.single ·.2 1) (·.1.2) : α → F) a * copyAlong e (G k))
    (x := fun i => Sum.elim (Pi.single · (ρ (γ.stage G i none))) fun k a => (k.elim (Pi.single ·.2 1) fun w a => γ.lift (w.1.2 a) i : α → R) a * ρ (γ.stage G i k))
    (by convert lift using 1; exact congrArg Set.range (funext fun k => by cases k <;> rfl))
    (fun | .inl _, _ => ((γ.is_lift _).copy e).single .. | .inr (.inl _), _ => (HasGerm.one.single ..).mul ((γ.is_lift _).copy e)
         | .inr (.inr _), _ => (γ.is_lift _).mul ((γ.is_lift _).copy e)) θ b p
  have two := Lifts.errors (P := γ.chosenLift W) (m := fun w : W => w.1.1) (c := (·.1.2)) (by convert lifts_honest_of_countable (γ := γ) count; exact Subtype.range_coe)
    (x := fun i w a => γ.lift (w.1.2 a) i) (fun _ _ => γ.is_lift _) θ a p
  obtain ⟨s, one, two, sub⟩ := (((Finset.disjSum_mono_right _).tendsto_atTop_finset (Sum.rec (by simp) fun k => ⟨{k}, by simp⟩) : Tendsto Finset.univ.disjSum _ _).eventually one |>.and <|
    (Finset.toRight_monotone.tendsto_atTop_finset fun k => ⟨{.inr k}, by simp⟩).eventually two |>.and (eventually_ge_atTop ((t ×ˢ .univ).disjSum ∅))).exists
  filter_upwards [one, two, car s (η / (s.card + 1)) (by positivity), γ.tendsto.eventually near] with i one two car near
  obtain ⟨D, _, small, near⟩ := near _ (ib i) _ (ia i)
  have three := step_errors (h := γ.round b i) (c := fun (w : W) a => γ.lift (w.1.2 a) i) (ρ := ρ)
    (fun w a x => (Apart.commute ⟨_, RamanujanBound.lies_copyAlong e x, (apart _ w.2 a).apply i⟩).symm) (fold i) (eqs i) car.1 car.2 θ (γ.pos i) (det.le _) (D := D)
    fun f d h => near f d fun p m => h p fun a => sub (by simpa)
  have vol := γ.volume_pos S i
  have dim : (Module.finrank Qbar (S.sections (γ.round b i)) : ℝ) ≤ C * S.volume (γ.n i) := mod_cast dim i
  rw [mul_div_cancel₀ _ (by positivity), rdim_rows_eq_card_mul, error_rows_left, error_rows_right, Fintype.card_fin] at three
  have block {κ : Type} [DecidableEq κ] : Matrix.blockDiagonal (fun _ : κ => (1 : Matrix α α R)) = 1 := Matrix.blockDiagonal_one
  have pow (X Z) := error_pow (S := S) (g := γ.round b i) ⟨.of α, X⟩ ⟨.of α, Z⟩ (1 : Matrix α α R) (N * S.volume (γ.n i))
  have om (X Z) := error_omega (X := X) (Z := Z) (g := γ.round a i) (h := γ.round b i) (u := (1 : Matrix α α R)) (S.thick (γ.n i) δ)
  simp only [block] at pow om
  constructor
  · refine (error_left _).trans ((add_le_add (mul_le_mul_of_nonneg_left ((pow ..).trans (mul_le_mul_of_nonneg_left one.1 (by positivity))) zero_le_two) ((error_right _).trans
      (add_le_add (mul_le_mul_of_nonneg_left three.1 zero_le_two) ((om ..).trans (mul_le_mul_of_nonneg_left two.2 (by positivity)))))).trans ?_)
    grw [dim, small, ← lt.le, ← sub_nonneg]; push_cast; ring_nf; positivity
  · refine (error_left _).trans ((add_le_add (mul_le_mul_of_nonneg_left ((om ..).trans (mul_le_mul_of_nonneg_left two.1 (by positivity))) zero_le_two) ((error_right _).trans
      (add_le_add (mul_le_mul_of_nonneg_left three.2 zero_le_two) ((pow ..).trans (mul_le_mul_of_nonneg_left one.2 (by positivity)))))).trans ?_)
    grw [dim, ← lt.le, ← sub_nonneg]; push_cast; ring_nf; positivity

end Germs
end GaussianVarieties
