import Gln.GaussianModel.Varieties.Relation.SectionValue

noncomputable section
namespace GaussianVarieties
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked TensorProduct
open GaussianFoundations (Site)
open RamanujanBound (IsHard copyAlong)
open Fintype (card)
variable {S : Blocks} {F R α β κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype β] [Fintype κ]

namespace Omega
variable {n L : ℕ} {t : ℤ} {η : ℝ} {θ : R →ₐ[Qbar] R}

omit [Algebra Qbar R] in
theorem rdim_map_linearEquiv {V V' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] (e : V ≃ₗ[R] V') (A : Submodule R V) : rdim R (A.map e.toLinearMap) = rdim R A :=
  (realModuleDim_congr (e.submoduleMap A)).symm

abbrev far := od.trans (ev.trans ev)

theorem exists_others : ∃ e : Site ↪ Site, Set.range e = (Set.range far)ᶜ := by
  have (a b h : _) : Set.range (merge a b h) = .range a ∪ .range b := (Angles.Exact.halves.symm.surjective.range_comp _).trans (Set.Sum.elim_range ..)
  have split {p : Site → Prop} (a : ∀ s, p (od s)) (b : ∀ s, p (ev s)) : ∀ s, p s := Angles.Exact.halves.surjective.forall.2 (Sum.rec a b)
  refine ⟨merge (merge od (od.trans ev)) (ev.trans (ev.trans ev)) (forall_merge (p := fun s => ∀ t, s ≠ ev (ev (ev t))) (by simp) (by simp)), ?_⟩
  refine (this ..).trans ?_
  rw [this]; exact Set.ext (split (by simp) (split (by simp) (split (by simp) (by simp))))

section
variable (D : Submodule Qbar S.Ring) [Module.Finite Qbar D]

variable (R κ) in
theorem exists_frame : ∃ (ι : Jets.Idx) (C : (ι → R) →ₗ[R] κ → R ⊗[Qbar] S.Ring), Function.Injective C ∧ C.range = .pi .univ (fun _ => D.baseChange R) ∧
    (∀ (θ : R →ₐ[Qbar] R) r, C (θ ∘ r) = θ.toLinearMap.rTensor _ ∘ C r) ∧ ∀ c r, C (r · * c) = (C r · * c ⊗ₜ 1) := by
  classical
  let b := Module.finBasis Qbar D
  exact ⟨.of (κ × _), (combo R (b · |>.1)).compLeft κ ∘ₗ (LinearEquiv.curry R R κ _).toLinearMap, (combo_injective b).comp_left.comp (LinearEquiv.curry R R κ _).injective,
    by rw [LinearEquiv.range_comp, LinearMap.range_compLeft, range_combo], fun _ _ => funext fun _ => by simp [combo_apply], fun c r => funext fun k => (Blocks.combo_mul _ (r <| ⟨k, ·⟩) c).symm⟩

theorem rdim_le_rdim_of_rTensor_mem {X A : Submodule R (κ → R ⊗[Qbar] S.Ring)} [FinDim R A] (l : X ≤ .pi .univ fun _ => D.baseChange R) (h : ∀ v ∈ X, θ.toLinearMap.rTensor _ ∘ v ∈ A) :
    rdim R X ≤ rdim R A := by
  obtain ⟨ι, C, inj, range, copy, -⟩ := exists_frame R κ D
  have dim (Y) : rdim R (Submodule.map C Y) = rdim R Y := realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ inj).1
  rw [← Submodule.map_comap_eq_self (l.trans range.ge), dim]
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨Y, le, fg, near⟩ := exists_fg_near (X.comap C) pos
  obtain ⟨m, (M : Matrix _ _ _), rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e (M : Matrix (Fin m) ι R) : rdim R (Submodule.span R (.range M)) = mrank M := congrArg (fun A : Submodule R _ => rdim R A) (range_vecMulLinear M).symm
  have := realModuleDim_mono (A := (Submodule.span R (.range (M.map θ))).map C) (B := A) ((Submodule.map_span_le ..).2 (Set.forall_mem_range.2 fun i =>
    (copy θ (M i)).symm.subst (h _ (le (Submodule.subset_span ⟨i, rfl⟩)))))
  rw [dim, e, mrank_map, ← e] at this; linarith

end

structure Graded (n : ℕ) (t : ℤ) (A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)) : Prop where
  le (a) : A a ≤ rows S R κ (S.degree n (t + a))
  mul_mem {a b f v} (c) : f ∈ S.sections (S.degree n b) → v ∈ A a → (v · * spare c ⊗ₜ f) ∈ A (a + b)

structure Window (n : ℕ) (t : ℤ) (L : ℕ) (η : ℝ) (A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)) : Prop extends Graded n t A where
  fg (a) : (A a).FG
  defect_le (a : ℕ) : a ≤ L → hom (mul R κ <| axis S n ·) (A <| a + ·.card) ≤ η

variable {A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)}

omit [Algebra Qbar R] in
theorem copy_far (c : R) : copyAlong far c = spare (odds c) := (FormsAsCovers.Hall.Angles.Values.copy_copy ..).symm

omit [Fintype κ] in
theorem Graded.stable (h : Graded n t A) (a c v) (m : v ∈ A a) : (v · * spare c ⊗ₜ 1) ∈ A a := by
  simpa using h.mul_mem (b := 0) (f := 1) c (by rw [show S.degree n 0 = 0 from funext fun _ => zero_mul _]; exact (S.var Qbar).one_mem) m

theorem Window.descend (h : Window n t L η A) {e : Site ↪ Site} (he : Set.range e = (Set.range far)ᶜ) : ∃ B, IsWindow n t L η B ∧ ∀ a, extend (copy R e) (B a) = A a := by
  let φ : (κ → R ⊗[Qbar] S.Ring) →ₛₗ[copyAlong (R := R) e] κ → R ⊗[Qbar] S.Ring := ⟨⟨((copy R e).toLinearMap.rTensor _ ∘ ·), by simp [funext_iff]⟩, fun c v => funext fun k => by
    dsimp; induction v k <;> simp [smul_tmul', *] at *⟩
  have comm (f v) : φ (mul R κ f v) = mul R κ f (φ v) := funext fun k => by dsimp [φ]; induction v k <;> simp [add_mul, *]
  let B (a) := rows S R κ (S.degree n (t + a)) ⊓ (A a).comap φ
  have key (a) : (B a).FG ∧ rdim R (B a) = rdim R (A a) ∧ A a ≤ extend (copy R e) (B a) := by
    obtain ⟨ι, C, inj, range, eq, mul⟩ := exists_frame R κ (S.sections (S.degree n (t + a)))
    have self := Submodule.map_comap_eq_self ((h.le a).trans range.ge)
    obtain ⟨M, ker⟩ := exists_equations_off (od := far) (ev := e) (by simp only [he, Set.union_compl_self]; simp) (A := (A a).comap C)
      (Submodule.fg_of_fg_map_injective C inj (self.symm ▸ h.fg a)) fun c v m => by rw [Submodule.mem_comap, mul, copy_far]; exact h.stable _ _ _ m
    have x : A a = (M.map (copyAlong e)).vecMulLinear.ker.map C := self.symm.trans (congrArg _ (Submodule.ext ker))
    have y : B a = M.vecMulLinear.ker.map C := ((Submodule.map_comap_eq C ((A a).comap φ)).trans (congrArg (· ⊓ _) range)).symm.trans <| congrArg _ <| Submodule.ext fun r =>
      (iff_of_eq (congrArg (· ∈ A a) (eq (copy R e) r).symm)).trans ((ker _).trans (by simp [funext_iff, Matrix.vecMul, dotProduct, ← map_mul, ← map_sum, map_eq_zero_iff _ (Neumann.injective _)]))
    refine ⟨y ▸ (Module.Finite.iff_fg.1 inferInstance).map _, ?_, ?_⟩
    · rw [x, y, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ inj).1, realDim_map_eq₂ fun _ _ => (map_eq_zero_iff _ inj).1, eq_sub_of_add_eq (realDim_ker_add_lrank _),
        eq_sub_of_add_eq (realDim_ker_add_lrank _), ← mrank, ← mrank, mrank_map]
    obtain ⟨X, q⟩ := exists_quasi_matrix M
    rw [x, Submodule.map_le_iff_le_comap]
    refine le_trans (b := ((1 - M * X).map (copyAlong e)).vecMulLinear.range) (fun r (z : Matrix.vecMul r _ = 0) => ⟨r, by
      simp [Matrix.map_sub, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, z]⟩) ((range_vecMulLinear _).trans_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)))
    exact Submodule.subset_span ⟨C ((1 - M * X) i), y.ge ⟨_, congrFun (show (1 - M * X) * M = 0 by simp [sub_mul, q]) i, rfl⟩, (eq ..).symm⟩
  refine ⟨B, ⟨fun _ => inf_le_left, (key · |>.1), fun {a b f v} d m => ⟨fun k t => Blocks.mul_mem_values _ (m.1 k t) d fun _ => by ring,
    (comm f v).symm.subst (motive := (· ∈ A _)) (by have := h.mul_mem 1 d m.2; rwa [map_one] at this)⟩, fun a l => (h.defect_le a l).trans' ?_⟩,
    fun a => (key a).2.2.antisymm' (Submodule.span_le.2 (Set.image_subset_iff.2 fun _ m => m.2))⟩
  have (a : _) : FinDim R (A a) := finDim_of_le (h.le a)
  have : FinDim R (strand n (A <| a + ·.card) true) := inferInstance
  have le := rdim_le_rdim_of_rTensor_mem (⨆ T : Finset (Fin (S.width + 1)), S.sections (S.degree n (t + (a + T.card)))) (θ := copy R e) (X := strand n (B <| a + ·.card) true)
    (A := strand n (A <| a + ·.card) true) (by rintro _ ⟨v, m, rfl⟩ k t; exact Submodule.baseChange_mono R (le_iSup_of_le k.1 le_rfl) ((m.1 k.1 t).1 k.2 t)) <| by
      rintro _ ⟨v, m, rfl⟩
      exact ⟨(φ <| v ·), ⟨fun T t => (m.1 T t).2, funext fun T => .trans (by simp only [Bool.cond_true, Jets.kos_apply, map_sum, map_zsmul, comm]) ((congrArg φ (congrFun m.2 T)).trans φ.map_zero)⟩, rfl⟩
  rw [strand, strand, rdim_map_linearEquiv, rdim_map_linearEquiv, Bool.cond_true] at le
  rw [defect, hom, homology, ← exc_ker_eq_rdim_map, ← exc_ker_eq_rdim_map, exc, exc, Marked.rdim_submodule_pi_eq_sum, Marked.rdim_submodule_pi_eq_sum, show koszul n = Jets.kos (mul R κ <| axis S n ·) from rfl]
  simp only [(key _).2.1]; linarith

omit [Fintype α] in
theorem closed_omega {g I} {X : Submodule R (α → R ⊗[Qbar] S.Ring)} (f v) (m : v ∈ omega g I X) : mul R _ f v ∈ omega g I X := by
  obtain ⟨x, y⟩ := mem_omega.1 m
  refine mem_omega.2 ⟨fun φ => ?_, fun a => mem_baseChange.2 fun l => ?_⟩
  · convert x (φ ∘ₗ .mulRight Qbar f) using 1
    exact funext fun a => by rw [contract_apply, contract_apply]; exact Finset.sum_congr rfl fun p _ => by rw [mul_apply]; induction v (a, p) <;> simp [add_mul, *]
  · simpa [slice_expand, slice_mul, Finset.sum_mul] using Ideal.mul_mem_right (f ⊗ₜ 1) I (mem_baseChange.1 (y a) l)

set_option backward.isDefEq.respectTransparency false in
theorem exists_forms (pos : 0 < n) {δ} (d : δ ∈ Set.Ioc 0 1) {s : ℤ} (large : S.room ≤ s) (P : Problem S R α) (θ : R → R) (high : S.room ≤ t) : letI g := S.degree n s
    ∃ (ν : Type) (m : Matrix _ ν (R ⊗[Qbar] S.Ring)),
    (∀ x, (∀ y, Commute (θ y) x) → ∀ b c, Commute (m b c) (x ⊗ₜ 1)) ∧ ∀ v ∈ rows S R _ (S.degree n t), v ∈ omega g (S.thick n δ) (solutions n θ P) ↔ Matrix.vecMul v m = 0 := by
  obtain ⟨D, -, kills, -, inj, -⟩ := (Jets.exists_coefficients (S.var Qbar)).choose_spec (size S pos d)
  have room := (room_spec S).2.2.2.2
  generalize (Jets.exists_coefficients (S.var Qbar)).choose = c at inj room
  obtain ⟨e, rfl⟩ := Int.le.dest (show (c : ℤ) ≤ t by omega)
  obtain ⟨e', rfl⟩ := Int.le.dest (show (c : ℤ) ≤ s by omega)
  have unit (e : ℕ) : c • (S.embedded Qbar).unit (size S pos d).u + (S.embedded Qbar).unit (e • S.units n) = S.degree n (c + e) := funext fun k => (add_mul (c : ℤ) e (S.units n k : ℕ)).symm
  generalize hg : S.degree n (c + e') = g
  choose E eqs using fun m : S.Mark => exists_equations (R := R) (S.basis g · |>.1) (((m.ideal (S.units n)).map S.reduce).restrictScalars Qbar)
  let T (p) : S.Ring ⊗[Qbar] S.Ring →+ S.Ring := (D p).hom.comp (TensorProduct.comm Qbar S.Ring S.Ring).toAddMonoidHom
  have mul (p) (a b : S.Ring) : T p (a ⊗ₜ b) = a * T p (1 ⊗ₜ b) := .trans (congrArg (D p).hom (show b ⊗ₜ[Qbar] a = 1 ⊗ₜ a * b ⊗ₜ 1 by simp)) ((D p).map_mul a _)
  refine ⟨P × S.Index g ⊕ α × _, .of fun b => Sum.elim (fun w => E w.1.1.1 b.2 w.2 • θ (w.1.1.2 b.1) ⊗ₜ 1) fun p => open Classical in 1 ⊗ₜ if b.1 = p.1 then T p.2 (1 ⊗ₜ (S.basis g b.2).1) else 0,
    fun x h b => Sum.rec (by simp [commute_iff_eq, (h _).eq]) (by simp [commute_iff_eq]), fun v deg => mem_omega.trans (.trans (and_congr ?_ ?_) (funext_iff.trans Sum.forall).symm)⟩
  · simp only [mem_solutions]; rw [forall_comm, Prod.forall (α := P), Subtype.forall]
    refine forall_congr' fun w => forall_comm.trans (forall_congr' fun _ => (contract_mem (m := w.1) (eqs _) deg _).trans ?_)
    simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type_right, Finset.smul_sum]
  refine .trans (forall_congr' fun a => mem_baseChange.trans (.trans (b := ∀ l p, T p (slice l (expand g a v)) = 0) (forall_congr' fun l => ⟨fun m p => ?_, fun z => ?_⟩)
    (forall_comm.trans (forall_congr' fun p => .trans ?_ ((mem_baseChange (A := ⊥)).symm.trans (by simp; rfl)))))) Prod.forall.symm
  · exact Jets.FirstVariableOperator.Kills.iSup (fun i r m => kills p i r (Ideal.pow_right_mono (Jets.diag_le_affine _ i) _ m)) _ (swap_mem m)
  · rw [← (TensorProduct.comm ..).symm_apply_apply (slice l _)]
    refine swap_mem (inj (e' • S.units n) (e • S.units n) _ ?_ z)
    rw [unit, unit, hg, slice_expand, map_sum]
    exact sum_mem fun p _ => Submodule.apply_mem_map₂ (TensorProduct.mk ..) (S.basis g p).2 (mem_baseChange.1 (deg _ trivial) l)
  · simp [slice_expand, mul _ (slice _ _), Matrix.vecMul, dotProduct, Fintype.sum_prod_type_right, slice_mul, @Finset.sum_ite_eq' _ _ _ (Classical.decEq α)]

theorem spanned_le {ι ν : Type} [Fintype ι] [Fintype ν] {U : ℤ → Submodule R (ν → R ⊗[Qbar] S.Ring)} (h : Graded n t U) {o : _ →ₗ[R] κ → R ⊗[Qbar] S.Ring}
    (lin : ∀ c f v, o (v · * spare c ⊗ₜ f) = (o v · * spare c ⊗ₜ f)) {Z : Submodule R (β → R ⊗[Qbar] S.Ring)} (closed : ∀ f, ∀ v ∈ Z, mul R β f v ∈ Z) {f : Matrix ι β _} {a b}
    (mem : ∀ p, f p ∈ rows S R _ (S.degree n (b - a)) ∧ (copy R far).toLinearMap.rTensor _ ∘ f p ∈ Z) (B) [FinDim R (B : Submodule R _)] :
    rdim R (spanned (copy R far) f B) ≤ rdim R (cross (U b) Z) - rdim R (cross (U b ⊓ o.ker) Z) + card ι * exc B ((U a).map o) := by
  have (a : _) := finDim_of_le (h.le a)
  rw [show cross (U b ⊓ o.ker) Z = cross (U b) Z ⊓ (o.compLeft β).ker by
    ext; simp only [mem_cross, Submodule.mem_inf, forall_and]; exact and_right_comm.trans (and_congr_right' funext_iff.symm), ← exc, exc_ker_eq_rdim_map, ← excess_pi₂]
  have key {v w} (m : v ∈ U a) (d : w ∈ (S.sections (S.degree n (b - a))).baseChange R) : letI x := (copy R far).toLinearMap.rTensor _ w
      (v · * x) ∈ U b ∧ o (v · * x) = (o v · * x) := by
    obtain ⟨w, rfl⟩ := d
    induction w with
    | tmul c f => simpa [copy_far, lin] using h.mul_mem (odds c) f.2 m
    | add _ _ p q => simp only [map_add, mul_add]; exact ⟨add_mem p.1 q.1, (o.map_add ..).trans (congrArg₂ _ p.2 q.2)⟩
  have left (x : R ⊗[Qbar] S.Ring) {v} (m : v ∈ Z) : (x * v ·) ∈ Z := by
    induction x with
    | tmul c f => convert Z.smul_mem c (closed f v m) with k; dsimp; induction v k <;> simp [mul_add, add_mul, smul_tmul', mul_comm f, *]
    | add _ _ p q => simp only [add_mul]; exact add_mem p q
  unfold spanned
  refine (rdim_le_add_excess₂ _).trans (add_le_add_right (excess_map_eq_excess_comap.trans_le (excess_mono₄ le_rfl fun r m => ?_)) _)
  choose u mu e using fun p => m p trivial
  refine ⟨fun j => ∑ p, (u p · * (copy R far).toLinearMap.rTensor _ (f p j)), mem_cross.2 ⟨fun j => sum_mem fun p _ => (key (mu p) ((mem p).1 j trivial)).1, fun k => ?_⟩,
    funext fun j => ?_⟩
  · convert sum_mem (t := .univ) fun p _ => left (u p k) (mem p).2; simp
  · simp only [LinearMap.compLeft_apply, Function.comp, map_sum, LinearMap.pi_apply, LinearMap.sum_apply, fun p => (key (mu p) ((mem p).1 j trivial)).2, e]; rfl

end Omega

namespace Germs
open Omega
variable (γ : Germs F R) [DecidableEq α] (W : Problem S F α)

abbrev inside (i : ℕ) (A : Submodule R (κ → R ⊗[Qbar] S.Ring)) : ℝ := rdim R (cross A (solutions (γ.n i) (copyAlong far) (γ.chosenLift W i)))

def Lipschitz (b L : ℕ) (C : ℝ) : Prop := ∃ a ≤ L, ∀ t : ℤ, S.room ≤ t → ∀ ε > 0, ∀ᶠ η in 𝓝 0, ∀ B : ℕ, ∀ᶠ i in γ.filter, ∀ {κ ν : Type} [Fintype κ] [Fintype ν] {A U}
  (o : (ν → R ⊗[Qbar] S.Ring) →ₗ[R] κ → R ⊗[Qbar] S.Ring), Window (γ.n i) t L (η * (card κ * S.volume (γ.n i))) A → Graded (γ.n i) t U → card ν ≤ B * card κ →
    (∀ c f v, o (v · * spare c ⊗ₜ f) = (o v · * spare c ⊗ₜ f)) →
      γ.inside W i (A b) ≤ γ.inside W i (U b) - γ.inside W i (U b ⊓ o.ker) + C * exc (A a) ((U a).map o) + ε * (card κ * S.volume (γ.n i))

def IsKernel (C : ℝ) : Prop := ∀ t : ℤ, S.room ≤ t → ∀ ε > 0, ∀ᶠ i in γ.filter, ∃ N > (0 : ℝ), ∃ (β : Jets.Idx) (ν : Type) (m : Matrix β ν (R ⊗[Qbar] S.Ring)), card β ≤ C * N ∧
  (∀ x, (∀ y, Commute (spare y) x) → ∀ b c, Commute (m b c) (x ⊗ₜ 1)) ∧ ∀ {κ : Type} [Fintype κ], ∀ A ≤ rows S R κ (S.degree (γ.n i) t), (∀ c, ∀ v ∈ A, (v · * spare c ⊗ₜ 1) ∈ A) →
    |N * γ.inside W i A - rdim R (cross A (m.vecMulLinear.ker.restrictScalars R))| ≤ N * (ε * (card κ * S.volume (γ.n i)))

variable {γ W} {W' : Problem S F α} {steps : List (ℕ × ℝ)} {N l : ℕ}

theorem Like.inside {Z} (h : γ.Like (copy R far) S.room (l + 1) (fun i => (Sub.of (γ.n i) (copy R far) (γ.chosenLift W i)).pow (N * S.volume (γ.n i) ^ l)) Z) {t : ℤ} (high : S.room ≤ t)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in γ.filter, ∀ {κ : Type} [Fintype κ], ∀ A ≤ rows S R κ (S.degree (γ.n i) t), (∀ c, ∀ v ∈ A, (v · * spare c ⊗ₜ 1) ∈ A) →
      |N * S.volume (γ.n i) ^ l * γ.inside W i A - rdim R (Omega.cross A (Z i).val)| ≤ card κ * (ε * S.volume (γ.n i) ^ (l + 1)) :=
  (h.cross (b := fun (_ : Unit) _ => t) (fun _ _ => mod_cast high) pos).mono fun i h κ _ A le st => by
    have := finDim_of_le le
    have := h A default (fun v m k => γ.round_int (S := S) t i ▸ le m k trivial) fun c => (copy_far c).symm.subst (motive := fun c => ∀ v ∈ A, (v · * c ⊗ₜ 1) ∈ A) (st _)
    rwa [rdim_cross_pow_eq_mul, Nat.cast_mul, Nat.cast_pow] at this

omit [Algebra Qbar F] [OpField F] in
theorem _root_.GaussianVarieties.Omega.Window.mono {n t L L' η η'} {A : ℤ → Submodule R (κ → R ⊗[Qbar] S.Ring)} (h : Window n t L (η * (card κ * S.volume n)) A) (a : L' ≤ L) (b : η ≤ η') :
    Window n t L' (η' * (card κ * S.volume n)) A := ⟨h.1, h.2, fun k l => by grw [h.3 k (l.trans a), b]⟩

variable [IsHard (lin R)]

theorem IsSmoothed.isKernel (h : γ.IsSmoothed S.room W steps N W') (ne : steps ≠ []) : ∀ᶠ C in atTop, γ.IsKernel W' C := by
  obtain ⟨s, _, rfl⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨_, N, V, -, -, count, l, d, o⟩ := h.built
  have like := o.like count l d (copy R far)
  obtain ⟨_, _, ⟨np, -⟩, -, big, -⟩ := o
  filter_upwards [eventually_ge_atTop 1] with C one t high ε pos
  filter_upwards [Like.inside (l := 1) (N := N) (by convert like; simp) high (mul_pos np pos)] with i near
  obtain ⟨ν, m, comm, ker⟩ := exists_forms (γ.pos i) d (s := s.1) (by simpa) (γ.chosenLift V i) (copy R far) high
  refine ⟨N * S.volume (γ.n i), mul_pos np (γ.volume_pos S i), .of _, ν, m, le_trans ?_ (le_mul_of_one_le_left (by positivity) one),
    fun x h => comm x fun y => (copy_far y).symm.subst (motive := (Commute · x)) (h _), fun A le st => ?_⟩
  · have := big i
    rw [show γ.round (fun _ => s.1) i = _ from γ.round_int s.1 i] at this
    norm_cast; exact le_trans (by simp [add_mul]) this
  · rw [show cross A (m.vecMulLinear.ker.restrictScalars R) = _ from Submodule.ext fun r => mem_cross.trans (.trans
      (and_congr_right fun h => forall_congr' fun k => (ker _ fun b t => le (h b) k t).symm) mem_cross.symm)]
    exact le_of_eq_of_le (by rw [pow_one]) ((near A le st).trans_eq (by ring))

def Balanced (γ : Germs F R) {K : Type} [Fintype K] {α : K → Type} [∀ k, Fintype (α k)] (W : ∀ k, Problem S F (α k)) (c : K → ℝ) (b L : ℕ) : Prop :=
  ∀ t : ℤ, S.room ≤ t → ∀ ε > 0, ∀ᶠ η in 𝓝 0, ∀ᶠ i in γ.filter, ∀ {κ : Type} [Fintype κ] {A : ℤ → Submodule R (κ → _)},
    Window (γ.n i) t L (η * (card κ * S.volume (γ.n i))) A → |∑ k, c k * γ.inside (W k) i (A b)| ≤ ε * (card κ * S.volume (γ.n i))

theorem NullAfter.balanced {K : Type} [Fintype K] {α : K → Type} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)] {W W' : ∀ k, Problem S F (α k)} {c : K → ℝ} {N : K → ℕ}
    (null : γ.NullAfter c W steps) (h : ∀ k, γ.IsSmoothed S.room (W k) steps (N k) (W' k)) : ∀ᶠ b in atTop, ∀ᶠ L in atTop, γ.Balanced W' (fun k => c k * N k) b L := by
  obtain ⟨e, he⟩ := exists_others
  filter_upwards [null] with b null
  obtain ⟨L, null⟩ := null e far (he ▸ disjoint_compl_left)
  filter_upwards [eventually_ge_atTop L] with M le t high ε pos
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt pos (∑ k, |c k| + 1)
  obtain ⟨η, q, null⟩ := null t δ p
  filter_upwards [eventually_le_nhds q] with η' small
  filter_upwards [null, eventually_all.2 fun k => ((h k).built.like _).inside (t := t + b) (by omega) p] with i null near κ _ A win
  obtain ⟨A₀, plain, ext⟩ := (win.mono le small).descend he
  replace null : |∑ k, c k * rdim R (cross (A b) (γ.smoothed (W k) (copy R far) steps i).val)| ≤ _ := ext b ▸ null κ A₀ plain
  have vol := γ.volume_pos S i
  refine le_of_mul_le_mul_left ?_ (abs_pos_of_pos (pow_pos vol steps.length))
  rw [← abs_mul, ← sub_add_cancel (_ * _) (∑ k, c k * rdim R (cross (A b) (γ.smoothed (W k) (copy R far) steps i).val)), Finset.mul_sum, ← Finset.sum_sub_distrib]
  grw [abs_add_le, null, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun k _ => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (near k _ (win.le b) (win.stable b)) (abs_nonneg (c k))),
    ← Finset.sum_mul, ← lt.le, abs_of_pos (pow_pos vol _)]
  exacts [le_of_eq (by ring), .trans (congrArg _ (by ring)) (abs_mul ..)]

theorem IsSmoothed.lipschitz (h : γ.IsSmoothed S.room W steps N W') (np : 0 < N) (gen : γ.Generated W steps) : ∀ᶠ b in atTop, ∀ᶠ L : ℕ in atTop, γ.Lipschitz W' b L L := by
  obtain ⟨e, he⟩ := exists_others
  filter_upwards [gen] with b gen
  obtain ⟨a, C, L, gen⟩ := gen e far (he ▸ disjoint_compl_left)
  rw [show (Pairing.copies Qbar R e far _).right = copy R far from rfl] at gen
  filter_upwards [eventually_ge_atTop L, tendsto_natCast_atTop_atTop.eventually_ge_atTop C, eventually_ge_atTop a] with M lM cM le
  refine ⟨a, le, fun t high ε pos => ?_⟩
  obtain ⟨η, p, gen⟩ := gen t _ (half_pos pos)
  filter_upwards [eventually_le_nhds p] with η' small B
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt (half_pos pos) (2 * B + 1)
  filter_upwards [gen, (h.built.like _).inside (t := t + b) (by omega) p] with i gen near κ ν _ _ A U o win gr size lin
  obtain ⟨A₀, plain, ext⟩ := (win.mono lM small).descend he
  obtain ⟨ι, f, few, mem, key⟩ := gen κ A₀ plain
  have := finDim_of_le (win.le a)
  have x := spanned_le gr lin (Z := (γ.smoothed W (copy R far) steps i).val) (by cases steps; exacts [closed_solutions, closed_omega]) mem (A a)
  replace key : rdim R (cross (A b) (γ.smoothed W (copy R far) steps i).val) ≤ rdim R (spanned (copy R far) f (A a)) + _ := ext a ▸ ext b ▸ key
  have one := (abs_le.1 (near _ (win.le b) (win.stable b))).2
  have two := (abs_le.1 (near _ (gr.le b) (gr.stable b))).1
  have three := (abs_le.1 (near (U b ⊓ o.ker) (inf_le_left.trans (gr.le b)) fun c v m => ⟨gr.stable b c v m.1, (lin ..).trans (by simp [show o v = 0 from m.2]; rfl)⟩)).2
  have vol := γ.volume_pos S i
  have big : (1 : ℝ) ≤ N := Nat.one_le_cast.2 np
  have ex := excess_nonneg₅ (A := A a) (B := (U a).map o)
  replace size : (card ν : ℝ) ≤ B * card κ := mod_cast size
  refine le_of_mul_le_mul_left (a := (N * S.volume (γ.n i) ^ steps.length : ℝ)) ?_ (by positivity)
  generalize (S.volume (γ.n i) : ℝ) = w at *; generalize exc (A a) ((U a).map o) = E at *
  linear_combination one + two + three + key.trans (add_le_add_left x _) + E * few + E * w ^ steps.length * cM + 2 * δ * w ^ (steps.length + 1) * size + card κ * w ^ (steps.length + 1) * lt.le +
    w ^ steps.length * (M * E + ε * card κ * w) * big

end Germs
end GaussianVarieties
