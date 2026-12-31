import Gln.GaussianModel.Varieties.Fibre.Composite.ChainBundle
import Gln.GaussianModel.Varieties.Fibre.Composite.Defects

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open Filter Topology RamanujanBound RamanujanBound.Variety Finset Contract Function GaussianCohomology GaussianFoundations.Laurent Kronecker
open Fintype (card)

variable {F R α ι κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype α] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {S S' T : Blocks} {c n : ℕ}

omit [Fintype ι] in
theorem map_scalar {Y Y' : Variety Qbar} (f : Y.A →+* Y'.A) (y) : (scalar (ι := ι) y).map f = scalar (f y) := by ext; simp [Matrix.one_apply, apply_ite f]

namespace Retract
open CategoryTheory hiding Mod
variable {Y : Variety Qbar} [e : Embedded Y S] {v : S.ι → ℕ} {ρ σ} (r : Retract ι Y v n ρ) (s : Retract κ Y v c σ)
include r s

theorem mul : Retract (ι × κ) Y v (n + c) fun j => ρ j ⊗ₖ σ j := ⟨fun j _ _ => Y.mul_mem (r.mem j _ _) (s.mem j _ _) (add_smul ..).symm,
  fun i j => by rw [← Matrix.mul_kronecker_mul, r.eq, s.eq, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_add]⟩

theorem ord_mul : ordSpan R (.range (stack fun j => ρ j ⊗ₖ σ j)) = ordSpan R (.range (stack ρ)) * ordSpan R (.range (stack σ)) := by
  let i := ((Pi.basisFun Y.A ι).tensorProduct (Pi.basisFun Y.A κ)).equivFun
  have k (a b) : i (a ⊗ₜ b) = fun p => a p.1 * b p.2 := funext fun ⟨_, _⟩ => by simp [i, mul_comm]
  clear_value i
  let O : Y.Mod := .pi fun _ : ι × κ => Y.O
  let U := Set.image2 (fun a b => i (a ⊗ₜ b)) (.range (stack ρ)) (.range (stack σ))
  have hom : ∀ v ∈ U, ∃ g, ∀ p, v p ∈ Y.deg g := by rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩; simp only [k]; exact ⟨_, fun _ => Y.mul_mem (r.mem _ _ _) (s.mem _ _ _) rfl⟩
  have := r.homog; have := s.homog; have := O.homog_span (s := U) (hom · · |>.imp fun _ => Mod.mem_pi.2)
  refine (ordSpan_congr (c := n + c) (e.axes v) (Set.forall_mem_range.2 fun _ => ⟨_, (r.mul s).mem _ _⟩) hom
    (Set.range_subset_iff.2 fun p => Submodule.subset_span ⟨_, ⟨(p.1, p.2.1), rfl⟩, _, ⟨(p.1, p.2.2), rfl⟩, k ..⟩) ?_).trans ?_
  · rintro j _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have : (e.axes v).val j ^ (n + c) • ρ a.1 ⊗ₖ σ b.1 = ρ a.1 ⊗ₖ σ b.1 * ρ j ⊗ₖ σ j := by
      rw [← Matrix.mul_kronecker_mul, r.eq, s.eq, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, pow_add]
    simp only [k]
    exact Set.mem_of_eq_of_mem ((congrFun this (a.2, b.2)).trans (Matrix.vecMul_eq_sum _ (ρ j ⊗ₖ σ j))) (sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, p), rfl⟩))
  obtain ⟨θ, eq⟩ : ∃ θ : r.sheaf.tensor s.sheaf ⟶ O, θ.hom = i.toLinearMap ∘ₗ TensorProduct.mapIncl (.span Y.A (.range (stack ρ))) (.span Y.A (.range (stack σ))) :=
    ⟨Mod.tensorDesc _ _ _ (((TensorProduct.mk ..).compr₂ i.toLinearMap).compl₁₂ (Submodule.subtype _) (Submodule.subtype _))
      fun _ _ _ a _ b => Mod.mem_pi.2 fun p => Set.mem_of_eq_of_mem (congrFun (k ..) p) (Y.mul_mem (Mod.mem_pi.1 a _) (Mod.mem_pi.1 b _) rfl), TensorProduct.ext' fun _ _ => rfl⟩
  have range : θ.hom.range = .span Y.A U := by
    rw [eq, LinearMap.range_comp, TensorProduct.range_mapIncl, Submodule.map₂_span_span, Submodule.map_span, Set.image_image2]; rfl
  have inj : Y.InjOn .univ θ.hom := by
    rw [eq, TensorProduct.mapIncl, ← LinearMap.lTensor_comp_rTensor]
    exact (InjOn.of_injective i.injective).comp ((flatOn_of_flat.injOn_lTensor (.of_injective Subtype.val_injective)).comp
      (s.presents.1.flat.injOn_rTensor (.of_injective Subtype.val_injective)))
  rw [r.ord_sheaf, s.ord_sheaf, ClassSpace.ord_mul_bundle .of_finite s.presents.1, ordSpan, Weil.ordSub_eq R O]
  exact .symm <| ClassSpace.ord_of_isoOn ⟨θ.hom.codRestrict _ fun m => range.le ⟨m, rfl⟩, θ.map_mem⟩ <| isoOn_iff.2
    ⟨(Mod.injOn_iff _).2 fun x t m z => (Mod.injOn_iff θ).1 inj x t m congr($z.1), .of_surjective fun a => (range.ge a.2).imp fun _ => Subtype.ext⟩

omit r s in
theorem cancel {f : Matrix ι ι Y.A} {x : ι → Row R α S} {y : Y.A} (h : x ∈ kept R α v n ρ) (k : ρ 0 * f = y • ρ 0) : times f x = times (scalar y) x := by
  have a : times (scalar ((e.axes v).val 0 ^ n)) (times f x) = times (scalar ((e.axes v).val 0 ^ n)) (times (scalar y) x) := by
    have (f : Matrix ι ι Y.A) : times (scalar ((e.axes v).val 0 ^ n)) (times f x) = times (ρ 0 * f) x := by
      rw [← times_times, show times (ρ 0) x = _ from (Submodule.mem_iInf _).1 h 0]; simp [times_times]
    rw [this, this, k]; simp
  refine funext₂ fun p q => (val_ext Y).2 fun l => (mul_cancel_right_mem_nonZeroDivisors (pow_mem (axes_val (Y := Y) v 0 ▸ prod_mem fun k _ => pow_mem (Weil.coord_regular e k _) _) n)).1 ?_
  rw [← val_mul, ← val_mul, ← congrFun₂ (times_scalar _ (times f x)), a, times_scalar]

theorem mem_mul {x : ι × κ → Row R α S} :
    x ∈ kept R α v (n + c) (fun j => ρ j ⊗ₖ σ j) → (∀ p, (x ⟨p, ·⟩) ∈ kept R α v c σ) ∧ ∀ f y, ρ 0 * f = y • ρ 0 → ∀ q, times f (x ⟨·, q⟩) = times (scalar (Y := Y) y) (x ⟨·, q⟩) := fun h => by
  refine ⟨fun p => (Submodule.mem_iInf _).2 fun j => funext₂ fun q a => ?_, fun f y k q => funext₂ fun p a => ?_⟩
  · have := congrFun₂ (cancel (f := 1 ⊗ₖ σ j) (y := (e.axes v).val j ^ c) h (by rw [← Matrix.mul_kronecker_mul, s.eq, mul_one, Matrix.kronecker_smul])) (p, q) a
    simp only [times_scalar] at this ⊢; simpa [times_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite (Class.toRing Y), TensorProduct.tmul_ite] using this
  · have := congrFun₂ (cancel (f := f ⊗ₖ 1) (y := y) h (by rw [← Matrix.mul_kronecker_mul, k, mul_one, Matrix.smul_kronecker])) (p, q) a
    simp only [times_scalar] at this ⊢; simpa [times_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite (Class.toRing Y), TensorProduct.tmul_ite] using this

omit r s in
theorem of_mem {x : ι × κ → Row R α S} (a : ∀ q, (x ⟨·, q⟩) ∈ kept R α v n ρ) (b : ∀ p, (x ⟨p, ·⟩) ∈ kept R α v c σ) : x ∈ kept R α v (n + c) fun j => ρ j ⊗ₖ σ j :=
  (Submodule.mem_iInf _).2 fun j => funext₂ fun p k => calc
    _ = times (σ j) (fun q => times (ρ j) (x ⟨·, q⟩) p.1) p.2 k := by simp [times_apply, Fintype.sum_prod_type_right, sum_mul, mul_assoc]
    _ = times (σ j) (times (scalar ((e.axes v).val j ^ n)) (x ⟨p.1, ·⟩)) p.2 k := by simp only [fun q => show _ = _ from (Submodule.mem_iInf _).1 (a q) j, times_scalar]
    _ = times (scalar ((e.axes v).val j ^ n)) (times (σ j) (x ⟨p.1, ·⟩)) p.2 k := by simp [times_times]
    _ = _ := by rw [show times (σ j) _ = _ from (Submodule.mem_iInf _).1 (b p.1) j, times_times]; simp only [scalar, smul_mul_smul, mul_one, ← pow_add, add_comm c, times_scalar]

end Retract

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {Z : Variety A} [e : Embedded Z T] [Jets.Base Z] {tw : ℕ → ℤ} {d d' : ℕ}
  (X X' C : Variety Qbar) [Embedded X S] [Embedded X' S'] [e' : Embedded C T] (B : Chain Z 1 tw c)

omit [Fintype α] in
variable {X X' C B} in
theorem times_spread (f : Matrix ι ι (X.prod X').A) (x : ι → Row R (α × B.Middle d d') _) (q) :
    times (f.map (ends X X' C).ring) (fun p => spread X X' C B (x p) q) = fun p => spread X X' C B (times f x p) q := funext₂ fun p a => by
  rw [show times f x p = ∑ i, (x i · * 1 ⊗ₜ Class.toRing _ (f i p)) from funext fun _ => by rw [times_apply, Finset.sum_apply], map_sum, times_apply]
  simp only [spread_mul, Finset.sum_apply]; rfl

set_option maxHeartbeats 800000 in
variable (R) in
theorem exists_product {u ρ} (r : Retract ι (X.prod X') u n ρ) : ∃ σ, Retract (ι × B.V 1) (four X X' C) (join T u 1 1) (n + c) σ ∧
    ordSpan R (.range (stack σ)) = ClassSpace.pull (ends X X' C) (ordSpan R (.range (stack ρ))) * ClassSpace.pull (mid X X' C) (chainClass R C B) ∧
    ∀ {α : Type} [Fintype α] {d d'} {U : Submodule R (Row R (α × B.Middle d d') _)} {V}, U.map (spread X X' C B) = all _ V ⊓ (times (onFour X X' C (B.d 0))).ker →
      dimIn u n ρ U = dimIn (join T u 1 1) (n + c) σ V := by
  choose p q ax using split_axes X X' C
  obtain ⟨σ, s⟩ := exists_represents R X X' C B u
  let x := Embedded.axes (X := four X X' C) inferInstance (join T u 1 1)
  let y (j) := (mid X X' C).ring ((Embedded.axes (X := C.prod C) .prod (Sum.elim 1 1)).val (q j)) ^ n
  let τ (j) := y j • (ρ (p j)).map (ends X X' C).ring
  have mul (i j) : (ρ i).map (ends X X' C).ring * (ρ j).map (ends X X' C).ring = (ends X X' C).ring ((Embedded.axes (X := X.prod X') .prod u).val j) ^ n • (ρ i).map (ends X X' C).ring := by
    rw [← Matrix.map_mul, r.eq, ← map_pow]; exact funext₂ fun a b => map_mul (ends X X' C).ring _ (ρ i a b)
  have fix (i j) : (ρ i).map (ends X X' C).ring * τ j = x.val j ^ n • (ρ i).map (ends X X' C).ring := by rw [Matrix.mul_smul, mul, ax, mul_pow, smul_smul, mul_comm]
  have t : Retract ι _ (join T u 1 1) n τ := ⟨fun j a b => Variety.mul_mem _ (Variety.pow_mem _ ((mid ..).map_mem (System.mem ..)) n) ((ends ..).map_mem (r.mem _ a b))
    (by rw [map_nsmul, ← smul_add, add_comm]; exact congrArg _ (unit_join u)), fun i j => by rw [Matrix.smul_mul, fix, smul_comm]⟩
  refine ⟨_, t.mul s.retract, ?_, fun {α _ d d' U V} eq => ?_⟩
  · rw [t.ord_mul s.retract, s.ord, pull_ordSpan (s := .range (stack ρ)) (ends X X' C) (Map.flatOn_of_ring (flat_prodMap (flat_fst ..) (flat_snd ..))) (Set.forall_mem_range.2 fun _ => ⟨_, r.mem _ _⟩)]
    refine congrArg (· * _) (ordSpan_congr (c := n) x (Set.forall_mem_range.2 fun _ => ⟨_, t.mem _ _⟩)
      (Set.forall_mem_image.2 (Set.forall_mem_range.2 fun _ => ⟨_, fun _ => (ends ..).map_mem (r.mem _ _ _)⟩))
      (Set.range_subset_iff.2 fun a => Submodule.smul_mem _ (y a.1) (Submodule.subset_span ⟨_, ⟨(p a.1, a.2), rfl⟩, rfl⟩)) ?_)
    rintro j _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact Set.mem_of_eq_of_mem ((congrFun (fix a.1 j) a.2).symm.trans (Matrix.vecMul_eq_sum _ (τ j))) (sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, b), rfl⟩))
  let J : (ι → Row R (α × B.Middle d d') _) →ₗ[R] ι × B.V 1 → Row R α _ := .pi fun p => .proj p.2 ∘ₗ spread X X' C B ∘ₗ .proj p.1
  refine realModuleDim_congr (Submodule.equivMapOfInjective J (fun _ _ h => funext fun p => spread_injective (X := X) (X' := X') (C := C) (funext fun q => congrFun h (p, q))) _ ≪≫ₗ
    .ofEq _ _ (le_antisymm (Submodule.map_le_iff_le_comap.2 fun z m => ?_) fun z m => ?_))
  · have k (p) := eq.le ⟨_, m.1 p trivial, rfl⟩
    refine ⟨fun p _ => (k p.1).1 p.2 trivial, Retract.of_mem (fun b => (Submodule.mem_iInf _).2 fun j => ?_) fun p => (s.kept α).ge (k p).2⟩
    change times (τ j) (fun p => spread X X' C B (z p) b) = times _ fun p => spread X X' C B (z p) b
    rw [show τ j = (ρ (p j)).map (ends X X' C).ring * scalar (y j) by rw [Matrix.mul_smul, mul_one], ← times_times, times_spread,
      show times (ρ _) z = _ from (Submodule.mem_iInf _).1 m.2 (p j), ← times_spread, times_times, map_scalar, ax, mul_pow, map_pow, smul_mul_smul, mul_one]
  obtain ⟨a, b⟩ := t.mem_mul s.retract m.2
  choose w o k using fun p => eq.ge ⟨fun q _ => m.1 (p, q) trivial, (s.kept α).le (a p)⟩
  obtain rfl : J w = z := funext fun p => congrFun (k p.1) p.2
  refine ⟨w, ⟨fun p _ => o p, (Submodule.mem_iInf _).2 fun j => funext fun i => spread_injective (X := X) (X' := X') (C := C) (funext fun v => ?_)⟩, rfl⟩
  rw [← congrFun (times_spread ..), ← congrFun (times_spread ..), map_scalar, map_pow]
  exact congrFun (b _ _ (by rw [Matrix.smul_mul, mul, smul_comm]) v) i

variable (γ : Germs F R) (fixed : ∀ k, T.moving k = false)

theorem exists_linear : ∃ θ : ℕ → F →ₗ[Qbar] R, (∀ i, θ i 1 = 1) ∧ ∀ {S α ι} [Fintype α] [Fintype ι] {μ} {a : ι → _} {W : Problem S F α}, Problem.Tame μ a → W.Finite →
    Tendsto (fun i => γ.scaled μ (W.map (θ i)) i) γ.filter (𝓝 (γ.limit μ W)) := by
  have one : LinearIndepOn Qbar id {(1 : F)} := .singleton one_ne_zero
  classical
  let θ := (Module.Basis.extend one).constr Qbar fun x => if x.1 = 1 then 1 else γ.lift x.1
  have : (ultraMk Qbar R γ.filter).toLinearMap ∘ₗ θ = (AlgHom.ofClass γ.emb).toLinearMap := (Module.Basis.extend one).ext fun x => by
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]; split_ifs <;> simp [*]
  refine ⟨(.proj · ∘ₗ θ), congrFun (?_ : θ 1 = 1), fun {S α ι _ _ μ a W} t f => ?_⟩
  · exact (congrArg θ (Module.Basis.extend_apply_self one ⟨1, one.subset_extend _ rfl⟩)).symm.trans ((Module.Basis.constr_basis ..).trans (by simp))
  have := f.to_subtype
  convert γ.tendsto_limit t (κ := W) (·.1.1) (·.1.2) (fun w a => θ (w.1.2 a)) (fun _ _ => LinearMap.congr_fun ‹_› _) using 3
  exacts [Set.image_eq_range .., Subtype.range_coe.symm]

theorem ceil_join (a : (S.prod S').ι → ℝ) (u) : ceil (join T a d d') (join T u 1 1) = join T (ceil a u) d d' := by ext ((k | k) | k | k) <;> simp [ceil]

include fixed

theorem units_join (s : (S.prod S').ι → ℕ) (n) : join T s 1 1 * (Four S S' T).units n = join T (s * (S.prod S').units n) 1 1 := by
  ext ((k | k) | k | k) <;> simp [Blocks.units, fixed]

theorem units_four (n : ℕ) : (Four S S' T).units n = join T ((S.prod S').units n) 1 1 := by ext ((k | k) | k | k) <;> simp [Blocks.units, fixed]

theorem vol_four (n : ℝ) : (Four S S' T).vol ((Four S S' T).units n) = (S.prod S').vol ((S.prod S').units n) := by simp [Blocks.vol, Blocks.units, fixed]

variable {J : Type} {l : Filter J}

theorem exists_tendsto_flaw_of_join : ∃ N : ℕ, ∀ {α J : Type} [Fintype α] {l : Filter J} {d d' : ℕ} {V : J → _} {s : _ → ℕ} {a : _ → ℝ}
    {W : J → Problem _ F (α × B.Middle d d')}, (∀ k, 0 < s k) →
    (∀ j, Through R X X' C B (V j) (W j) ∧ (V j).Finite ∧ (W j).Finite) →
    (∀ b, (∀ k, join T a d d' k - N ≤ b k) → Tendsto (fun j => γ.limit (scaledDefect (join T s 1 1) b) (V j)) l (𝓝 0)) → Tendsto (fun j => γ.limit (scaledDefect s a) (W j)) l (𝓝 0) := by
  obtain ⟨⟨N, K, _, H⟩, θ, one, lift⟩ := And.intro (exists_defect_through R X X' C B (F := F)) (exists_linear γ)
  refine ⟨N, fun {α J _ l d d' V s a W} pos h z => ?_⟩
  classical
  have pos' : ∀ k, 0 < join T s 1 1 k := by simp [pos]
  have := (tendsto_finsetSum (Fintype.piFinset fun _ : (Four S S' T).ι => Icc (-N : ℤ) N) fun δ m => z (fun k => join T a d d' k + δ k) fun k =>
    add_le_add_right (mod_cast (mem_Icc.1 (Fintype.mem_piFinset.1 m k)).1) _).const_mul K
  rw [sum_const_zero, mul_zero] at this
  refine squeeze_zero (fun _ => limit_scaledDefect_nonneg pos) (fun j => le_of_tendsto_of_tendsto' (lift (tame_flaw_of_pos pos a) (h j).2.2)
    ((tendsto_finsetSum _ fun _ _ => lift (tame_flaw_of_pos pos' _) (h j).2.1).const_mul K) fun i => ?_) this
  simp only [Germs.scaled, vol_four fixed, ← sum_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Transfer.defect_eq_homology (sol_shrink pos ..) _).ge.trans (H (h j).1 (one i) (Blocks.units_pos _ (γ.pos i)) fun δ m =>
    le_of_eq_of_le (.trans ?_ (Transfer.defect_eq_homology (sol_shrink pos' ..) _)) (single_le_sum (f := fun δ : _ → ℤ => scaledDefect (join T s 1 1) (fun k => join T a d d' k + δ k) _ _)
      (fun _ _ => Problem.homology_nonneg) (Fintype.mem_piFinset.2 fun k => mem_Icc.2 (abs_le.1 (m k)))))) (γ.vol_pos _ i).le
  rw [ceil_add, units_join fixed, units_four fixed, ceil_join]

variable [IsHard (lin R)] [AlgClosed R]

theorem exists_subbundle {P : Subbundle (X.prod X') 1 n} {y b} (h : P.Has γ y) (lim : γ.LimCl (fun _ => chainClass R C B) b) : ∃ Q : Subbundle (four X X' C) 1 (n + c),
    Q.Has γ (Λ.pull (ends X X' C) y * Λ.pull (mid X X' C) b) ∧ ∀ {α : Type} [Fintype α] {d d' V} {W : Problem _ F (α × B.Middle d d')} (a),
      Through R X X' C B V W → V.Finite → W.Finite → P.dim γ a W = Q.dim γ (join T a d d') V := by
  let o (u : (Four S S' T).ι → ℕ) : (S.prod S').ι → ℕ := Sum.elim (u <| .inl <| .inl ·) (u <| .inr <| .inr ·)
  have out (n) : o ((Four S S' T).units n) = (S.prod S').units n := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have back (n) : join T (1 * o ((Four S S' T).units n)) 1 1 = 1 * (Four S S' T).units n := by rw [out, units_four fixed, one_mul, one_mul]
  have ok {m} (p : 0 < m) := (out m).symm.subst (motive := fun u => Retract _ _ (1 * u) n (P.ρ u)) (P.retract p)
  choose! σ r ord dim using fun u => exists_product R X X' C B (n := n) (u := 1 * o u) (ρ := P.ρ (o u))
  obtain ⟨⟨K, k⟩, θ, one, lift⟩ := And.intro P.bound (exists_linear γ)
  let Q : Subbundle (four X X' C) 1 (n + c) := ⟨fun u => .of (P.ι (o u) × B.V 1), σ, (P.w <| o ·), fun _ => P.nonneg _,
    ⟨K * card (B.V 1), fun u => by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (k (o u)) (card (B.V 1)).cast_nonneg⟩, fun p => back _ ▸ r _ (ok p)⟩
  refine ⟨Q, ((h.pull _).mul (lim.pull _)).congr fun i => .trans ?_ (congrArg (Q.w _ • ·) (ord _ (ok (γ.pos i)))).symm, fun {α _ d d' V W} a t f f' =>
    tendsto_nhds_unique (lift ((P.exists_tame a).choose_spec _) f') ((lift ((Q.exists_tame _).choose_spec _) f).congr fun i => congrArg₂ (· / ·) ?_ (vol_four fixed _))⟩
  · change _ = P.w (o _) • _; rw [out, map_smul, smul_mul_assoc]
  have := dim _ (ok (γ.pos i)) (t.map_sol (one i) (Blocks.units_pos _ (γ.pos i)) (ceil a ((S.prod S').units (γ.n i))))
  rw [back, ← ceil_join, ← units_four fixed] at this
  refine (congrArg (P.w (o _) * ·) this.symm).trans ?_
  rw [out]; rfl

end GaussianVarieties.Fibre.Generic
