import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.KernelChain
import Gln.GaussianModel.Varieties.Contraction.Rounding.OperatorRing
import Gln.GaussianModel.Varieties.Contraction.GradedRepresentation

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
noncomputable section
namespace GaussianVarieties.Contract.Layout
open Module RamanujanBound Function Finset TensorProduct Local Local.Value
open Jets (rlen)
open Fibre (Fun action)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ α J J' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks} [Fintype α] [Fintype J] [Fintype J']
  {X : Variety A} [e : Embedded X S] [Jets.Base X] (L : Layout S G) (w : List ℕ)

theorem rlen_map_eq_of_ker_iff {M M' M'' : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [AddCommGroup M''] [Module Λ M''] {f : M →ₗ[Λ] M'} {g : M →ₗ[Λ] M''}
    {N : Submodule Λ M} [FinLen Λ N] (h : ∀ x ∈ N, f x = 0 ↔ g x = 0) : rlen Λ (N.map f) = rlen Λ (N.map g) := by
  linarith [rlen_eq_rlen_inf_ker_add_rlen_map N f, rlen_eq_rlen_inf_ker_add_rlen_map N g, relLength_eq (show N ⊓ f.ker = N ⊓ g.ker from Submodule.ext fun x => and_congr_right (h x))]

theorem sum_products {I ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {w w' P P' : I → Type} [∀ i, Fintype (w i)] [∀ i, Fintype (w' i)] [∀ i, AddCommGroup (P i)]
    [∀ i, Module A (P i)] [∀ i, AddCommGroup (P' i)] [∀ i, Module A (P' i)] {E : ∀ i, Submodule A (P i)} {E' : ∀ i, Submodule A (P' i)} (c : Fibre.Coords J w E)
    (d : Fibre.Coords J' w' E') (i) (τ : κ ≃ w i × w' i) (v : ι → P i × P' i) (k : ι → Dual A (P i) × Dual A (P' i))
    (h : ∀ r, (v r).1 ∈ E i ∧ (v r).2 ∈ E' i ∧ ∀ t, (k t).2 (v r).2 * (k t).1 (v r).1 = (Pi.single r 1 : ι → A) t) (x : ι → A) :
    ∑ j : J × J', ∑ u, (∑ r, d.cov j.2 i (τ u).2 (v r).2 * c.cov j.1 i (τ u).1 (v r).1 * x r) • (fun t => (k t).2 (d.vec j.2 i (τ u).2) * (k t).1 (c.vec j.1 i (τ u).1)) = x := by
  ext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, sum_comm (α := ι)]
  refine (sum_congr rfl fun r _ => ?_).trans (show ∑ r, (Pi.single r 1 : ι → A) t * x r = _ by simp [Pi.single_apply])
  conv_rhs => rw [← (h r).2.2, ← c.sum i _ (h r).1, ← d.sum i _ (h r).2.1]
  simp only [← Fintype.sum_prod_type', map_sum, sum_mul_sum]; rw [sum_mul]
  exact Fintype.sum_equiv ((Equiv.prodCongr (.refl _) τ).trans ((Equiv.prodProdProdComm ..).trans (.prodComm ..))) _ _ fun _ => by simp; ring

variable (X) in
abbrev Forms := ∀ i, (L.power w).w i → Word X (L.u i) w → X.A

variable {L w}

def probe (c : L.Forms X w) (l : Cov (fun _ => X.A) L.frame) : Cov (fun i => Word X (L.u i) w → X.A) (L.frame.mul (L.power w)) :=
  fun i u => l i u.1 ∘ₗ (dotProductBilin A A (c i u.2))

def dot (c v : L.Forms X w) : (L.power w).Mat fun _ => X.A := fun i p q => c i p ⬝ᵥ v i q

def asForms (k : Cov (fun i => Word X (L.u i) w → A) (L.power w)) : L.Forms X w := fun i u x => algebraMap A _ (k i u (Pi.single x 1))

theorem probe_asForms_eq (k l) : probe (L := L) (X := X) (w := w) (asForms k) l = both k l := funext₂ fun i u => LinearMap.ext fun f =>
  .trans (by simp [probe, asForms, dotProduct, ← Algebra.smul_def, mul_comm (l i _ _)]) (congrArg (k i u.2) (pi_eq_sum_univ' (l i u.1 ∘ f)).symm)

theorem exists_times (Q : G.Value Λ) {b : ℤ} (c : Fibre.Coords J L.frame.w (L.whole X b)) (v : L.Forms X w) : ∃ T : L.sec X Q →ₗ[Λ] Fun A Q (L.frame.mul (L.power w)).w fun i => Word X (L.u i) w → X.A,
    (∀ y, T y = ∑ j, (action Q (L.frame.mul (L.power w))).pure (fun i u => c.vec j i u.1 • v i u.2) (Q.eval (c.cov j) y)) ∧
    (∀ F : ∀ i, Submodule A _, (∀ i u, ∀ x ∈ L.whole X b i, x • v i u ∈ F i) → ∀ y, T y ∈ (action Q _).span F) ∧ ∀ y ∈ Q.part _ _ (L.whole X b ·), ∀ c n l,
      Entries (L.whole X n) (dot c v) → T y (probe c l) = Q.eval l ((L.sec X Q).act ((L.power w).ker (dot c v)) y) := by
  obtain ⟨x, hx, sum⟩ := sum_pure_eval (Λ := Λ) (L.isPiece_whole X b) c
  refine ⟨∑ j, (action Q (L.frame.mul (L.power w))).pure (fun i u => (x j).1 i u.1 • v i u.2) ∘ₗ Q.eval (c.cov j), fun _ => by simp only [hx]; exact LinearMap.sum_apply ..,
    fun F h y => Set.mem_of_eq_of_mem (LinearMap.sum_apply ..)
    (sum_mem fun j _ => Fibre.Action.pure_mem _ (fun i u => h i _ _ (hx j ▸ c.mem j i _)) _), fun y m c n l en => ?_⟩
  rw [sec_ker]
  conv_rhs => rw [← sum Q y m]
  rw [LinearMap.sum_apply, Finset.sum_apply]
  refine (sum_congr rfl fun j _ => .trans ?_ (Q.toMod.eval_act ((Bounds.right ..).adm (L.adm_whole X n)) (en.map _) l (x j) _).symm).trans
    ((congrArg _ (map_sum ..)).trans (map_sum ..)).symm
  refine congrArg (fun m => Q.op (G.mat (L.frame.mul (L.power w)) m) _) (funext₃ fun i p q => .trans (congrArg (l i p.1) ?_) (mul_one _).symm)
  exact (dotProduct_smul ..).trans (mul_comm ..)

namespace Kernel
variable {tw : ℕ → ℤ} {c : ℕ} {C : ℕ → ℝ} (K : L.Kernel X tw c C) {i : G.I} {ι : Type}

def entry (k : Dual A (K.P i) × Dual A (ι → X.A)) (v : K.P i × (ι → X.A)) : (X.A ⊗[A] End A (K.P i)) ⊗[A] X.A →ₗ[A] X.A := coef k.1 v.1 ∘ₗ coef k.2 v.2

@[simp] theorem entry_tmul (k v x t y) : K.entry (i := i) (ι := ι) k v ((x ⊗ₜ t) ⊗ₜ y) = (k.2 (y • v.2) * k.1 (t v.1)) • x := by simp [entry, smul_smul]

@[simp] theorem entry_one (k v) : K.entry (i := i) (ι := ι) k v 1 = algebraMap A _ (k.2 v.2 * k.1 v.1) := (K.entry_tmul k v 1 1 1).trans (by simp [Algebra.smul_def])

theorem entry_diff (p k v) : K.entry (ι := ι) k v (K.diff p i) = ∑ a, ∑ b, (v.1 (p + 1) a * k.1 ((K.based p).vec i b)) • coef k.2 v.2 ((K.chain i).d p a b) := by
  rw [diff, elt]; simp only [map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  induction (K.chain i).d p a b with
  | add _ _ a b => rw [map_add, map_add, a, b, map_add, smul_add]
  | tmul x y => rw [mid_tmul, entry_tmul, coef_tmul, smul_smul, mul_comm]; exact congrArg (fun a => (a * _) • x) (k.1.map_smul ..)

structure IsOmega (m l : ℕ) : Prop where
  frame : K.frame = L.power (.replicate l m)
  chain : ∀ i, (K.chain i).IsOmega m l

variable {K} {m l d : ℕ} {E : Ord X}

theorem IsOmega.exists_basis (h : K.IsOmega m l) (s : E.Splits (L.u i) d) : ∃ (v : Word X (L.u i) (E.bundle m d l).word → _) (k : _ → _),
    (∀ r, (v r).1 ∈ K.block 1 i ∧ (v r).2 ∈ L.ambient X E.word d i ∧ ∀ t, (k t).2 (v r).2 * (k t).1 (v r).1 = (Pi.single r 1 : _ → A) t) ∧
    (∀ f b x, x.1 ∈ K.block 1 i → x.2 ∈ L.ambient X E.word d i → ∑ r, K.entry f (v r) b * K.entry (k r) x 1 = K.entry f x b) ∧
    (∀ f ∈ (E.bundle m d l).set (L.u i), ∀ g, ∑ r, K.entry g (v r) (K.diff 0 i) * f r = 0 ∧ ((∀ y ∈ E.deg (L.u i) d, g.2 y = 0) → ∑ r, K.entry g (v r) 1 * f r = 0)) ∧
    ∀ x y, (∀ z ∈ L.whole X (tw 1 - tw 2) i, z • y.2 ∈ E.deg (L.u i) d) → (fun r => x * K.entry (k r) y (K.diff 1 i)) ∈ (E.bundle m d l).set (L.u i) := by
  let B := L.based (β := fun i => .of (Index X (L.u i) d)) (L.adm_nat X d) fun _ => basis ..
  have sum := B.sum i; have dual := B.dual i
  change ∀ y ∈ _, ∑ p, _ • (basis X (L.u i) d p).1 = y at sum
  change ∀ p q, B.cov i p (basis X (L.u i) d q).1 = _ at dual
  generalize B.cov i = ψ at sum dual
  obtain ⟨σ, ker, im⟩ := (h.chain i).exists_equiv s sum
  refine ⟨(fun r => ((K.based 1).vec i r.1, Pi.single r.2.2 (basis X _ d r.2.1).1)) ∘ σ.symm, (fun r => ((K.based 1).cov i r.1, ψ r.2.1 ∘ₗ .proj r.2.2)) ∘ σ.symm,
    σ.surjective.forall.2 fun r => ⟨(K.based 1).mem .., fun j _ => ?_, σ.surjective.forall.2 fun t => ?_⟩, fun f b x m n => ?_, fun f m g => ⟨?_, fun z => ?_⟩, fun x y m => ?_⟩
    <;> simp only [← σ.sum_comp, comp_apply, σ.symm_apply_apply]
  · rw [Pi.single_apply]; split <;> simp [whole]
  · simp [Pi.single_apply, Based.dual, apply_ite (ψ _), dual, Prod.ext_iff, ← ite_and, and_comm]
  · have k (g : Dual A (K.P i)) (l : Dual A (_ → X.A)) : ∑ r : _ × _ × _, l (Pi.single r.2.2 (basis X _ d r.2.1).1) * g ((K.based 1).vec i r.1) *
        (ψ r.2.1 (x.2 r.2.2) * (K.based 1).cov i r.1 x.1) = l x.2 * g x.1 := by
      have : ∑ r : _ × _, ψ r.1 (x.2 r.2) • Pi.single (M := fun _ => X.A) r.2 (basis X _ d r.1).1 = x.2 := funext fun j => by
        simpa [Fintype.sum_prod_type, Pi.single_apply] using sum _ (by simpa [whole] using n j trivial)
      conv_rhs => rw [← this, ← (K.based 1).sum i _ m, map_sum, map_sum, mul_comm, sum_mul_sum, ← Fintype.sum_prod_type']
      exact sum_congr rfl fun _ _ => by simp only [map_smul, smul_eq_mul]; ring
    induction b with
    | add _ _ a b => simp only [map_add, add_mul, sum_add_distrib, a, b]
    | tmul b y => induction b with
      | add _ _ a b => simp only [add_tmul, map_add, add_mul, sum_add_distrib, a, b]
      | tmul b t =>
        simp only [entry_tmul, entry_one, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, ← sum_smul]
        exact congrArg (· • b) ((sum_congr rfl fun _ _ => mul_comm ..).trans (k (f.1 ∘ₗ t) (f.2 ∘ₗ Algebra.lsmul A A _ y)))
  · have k j (a b : X.A) y : coef g.2 (Pi.single j b) y * a = coef g.2 (Pi.single j 1) (a ⊗ₜ[A] b * y) := by
      induction y with
      | add _ _ a b => simp only [map_add, add_mul, mul_add, a, b]
      | tmul => simp [← Pi.single_smul, mul_comm]
    simp only [entry_diff, show ∀ r a, (K.based 1).vec i r (0 + 1) a = _ from fun r a => (K.based 1).dual i a r, ite_mul, ite_smul, one_mul, zero_mul, zero_smul,
      sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, sum_mul, smul_mul_assoc, k]
    refine sum_comm.trans (sum_eq_zero fun w _ => ?_)
    rw [← smul_sum, ← (Equiv.prodAssoc ..).sum_comp, Fintype.sum_prod_type_right, sum_eq_zero fun j _ => ?_, smul_zero]
    simpa [Fintype.sum_prod_type, sum_mul] using congrArg (coef g.2 (Pi.single j 1)) ((ker f m).2 j w)
  · rw [Fintype.sum_prod_type]
    refine sum_eq_zero fun v _ => (forall_dual_apply_eq_zero_iff A _).1 fun φ => ?_
    have := z (∑ r : _ × _, φ (f (σ (v, r))) • Pi.single r.2 (basis X _ d r.1).1) <| Set.mem_of_eq_of_mem (by ext; simp [Fintype.sum_prod_type, Pi.single_apply])
      ⟨(ker f m).1 v φ, fun _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (by simp)⟩
    refine .trans ?_ (mul_eq_zero_of_right (g.1 ((K.based 1).vec i v)) this)
    simp only [entry_one, ← Algebra.smul_def, map_sum, map_smul, mul_sum]; exact sum_congr rfl fun _ _ => by simp only [smul_eq_mul]; ring
  · convert im x y.2 (y.1 2) m using 3 with r
    have k (l : Dual A X.A) j (z : X.A ⊗[A] X.A) : coef (l ∘ₗ .proj j) y.2 z = coef l (y.2 j) z := by induction z <;> simp [*]
    simp [entry_diff, Based.dual, k]

variable [Nonempty S.ι] {s : S.ι → ℕ} {a : ℕ} (r : E.Regular s a) (un : ∀ i, ∃ n > 0, L.u i = n • s) {M : G.Mod Λ (L.integral X)} {Q : G.Value Λ} (j : M →ₗ[Λ] α → L.sec X Q)

set_option maxHeartbeats 1600000 in
theorem IsOmega.exists_between (h : K.IsOmega m l) (inj : Injective j) (comm : ∀ n k, Large (L.whole X n) k → ∀ x a, j (M.act k x) a = (L.sec X Q).act k (j x a))
    {N N' : ℤ → Submodule Λ M} {z} (sh : L.Sheaf X z M N) (sh' : L.Sheaf X z M N') (le : N ≤ N') {g b t : ℤ} {n : ℕ} (hd : b + tw 1 = d) (hn : g + tw 1 + t = n)
    (deg : ∀ g, ∀ x ∈ N' g, ∀ a, j x a ∈ Q.part _ _ (L.whole X (g + t) ·)) (high : a ≤ d) (high₂ : a ≤ b + tw 2) (sp : ∀ i, (E.bundle m d l).Splits (L.u i) n) :
    ∃ P ≤ K.terms M (L.plain r un) N 1 g b ⊓ (K.step M _ 0).ker, K.terms M _ N 1 g b ⊓ (K.terms M _ N' 2 g b).map (K.step M _ 1) ≤ P ∧
      rlen Λ P = L.meet X Q ((N (g + tw 1)).map j) n (E.bundle m d l) := by
  choose v k bas sum ker im using fun i => h.exists_basis (L.splits r un (Nat.cast_le.2 high) i)
  obtain ⟨τ, hτ⟩ := h.frame ▸ L.exists_frame m d E l
  generalize E.bundle m d l = B at *
  choose F π eq pr using sp
  obtain ⟨_, ⟨c₀⟩⟩ := (L.isPiece_whole X n).coords
  have p₁ : IsPiece K.frame K.bounds _ := ⟨_, K.based 1, _, K.card_le 1⟩
  obtain ⟨⟨n₁, ⟨c₁⟩⟩, n₂, ⟨c₂⟩⟩ := And.intro p₁.coords (L.isPiece_free X E.word d).coords
  obtain ⟨v₁, e₁, s₁⟩ := sum_pure_eval (Λ := Λ) p₁ c₁
  obtain ⟨v₂, e₂, s₂⟩ := sum_pure_eval (Λ := Λ) (L.isPiece_free X E.word d) c₂
  letI Cv := Cov K.P K.frame × Cov (L.plain r un).P (L.plain r un).frame
  letI Vc := Vec K.P K.frame K.bounds × Vec (L.plain r un).P (L.plain r un).frame (e.bounds L.u)
  let co (f : Cv) : K.prod M (L.plain r un) →ₗ[Λ] M := (M.eval f.1 : K.half M →ₗ[Λ] M) ∘ₗ (K.half M).eval f.2
  let re (x : Vc) : M →ₗ[Λ] K.prod M (L.plain r un) := (K.half M).pure x.2 ∘ₗ (M.pure x.1 : M →ₗ[Λ] K.half M)
  let cv (f : Cv) i u := (f.1 i (τ i u).1, f.2 i (τ i u).2)
  let vc (x : Vc) i u := (x.1.1 i (τ i u).1, x.2.1 i (τ i u).2)
  let cc (y : ∀ i, _) f : L.Forms X B.word := fun i u r => K.entry (cv f i u) (v i r) (y i)
  let vv (y : ∀ i, _) x : L.Forms X B.word := fun i u r => K.entry (k i r) (vc x i u) (y i)
  have key {y n H H'} (a : K.bounds.Adm H) (a' : (e.bounds L.u).Adm H') (m : ∀ i, y i ∈ tens₂ (tens₂ (L.whole X n i) (H i)) (H' i)) {f x c w}
      (q : ∀ i p q, dot c w i p q = K.entry (cv f i p) (vc x i q) (y i)) : Entries (L.whole X n) (dot (w := B.word) c w) ∧
      ∀ s a, (L.sec X Q).act ((L.power _).ker (dot c w)) (j s a) = j (co f ((K.prod M (L.plain r un)).smul y (re x s))) a := by
    have en : Entries (L.whole X n) (dot c w) := fun i _ _ => q .. ▸ coef_mem _ _ (coef_mem _ _ (m i))
    have a := Bounds.adm_tens (𝓑 := L.integral X) ⟨n, le_rfl⟩ a
    have : G.Has ((L.plain r un).frame.mul .one) := ⟨G.mul_mem (L.plain r un).has.mem G.one_mem⟩
    refine ⟨en, fun s _ => (comm n _ en.large ..).symm.trans (congrArg (j · _) (.trans ?_
      ((congrArg (M.eval _) ((K.half M).eval_act (Bounds.adm_tens a a') (.diagonal m) ..)).trans (M.eval_act a (Entries.diagonal m).coefs _ _ s)).symm))⟩
    exact congrArg (M.act · s) (Frame.ker_congr (hτ · · |>.2) fun i p r => by simp only [q, cv, vc, hτ]; rfl)
  have one i : (1 : (X.A ⊗[A] End A (K.P i)) ⊗[A] X.A) ∈ tens₂ (tens₂ (L.whole X 0 i) 1) 1 := tmul_mem (tmul_mem (by simpa [whole] using X.one_mem) one_mem_one) one_mem_one
  let V (j : Fin n₁ × Fin n₂) : Vc := (v₁ j.1, v₂ j.2)
  let W (j : Fin n₁ × Fin n₂) : Cv := (c₁.cov j.1, c₂.cov j.2)
  let κ f : Cov (fun i => Word X (L.u i) B.word → A) (L.power B.word) := fun i u => dotProductBilin A A fun r => (cv f i u).2 (v i r).2 * (cv f i u).1 (v i r).1
  have hκ f l : probe (cc 1 f) l = both (κ f) l := (congrArg (probe · l) (funext₃ fun _ _ _ => by simp [cc, asForms, κ])).trans (probe_asForms_eq ..)
  let D : Fibre.Coords _ (L.power B.word).w fun i => (⊤ : Submodule A (Word X (L.u i) B.word → A)) :=
    ⟨fun j i u r => (k i r).2 (vc (V j) i u).2 * (k i r).1 (vc (V j) i u).1, κ ∘ W, by simp, fun i x _ => by
      simpa only [κ, cv, vc, V, W, e₁, e₂] using! sum_products c₁ c₂ i (τ i) (v i) (k i) (bas i) x⟩
  have ext {x y} (a : x ∈ (action Q _).span (L.ambient X B.word n)) (b : y ∈ (action Q _).span (L.ambient X B.word n)) (q : ∀ f l, x (probe (cc 1 f) l) = y (probe (cc 1 f) l)) : x = y := by
    simp only [hκ] at q
    rw [← Fibre.Action.expand _ (times c₀ D) a, ← Fibre.Action.expand _ (times c₀ D) b]; exact sum_congr rfl fun _ _ => congrArg _ (q ..)
  have amb : (action Q (L.frame.mul (L.power B.word))).span F ≤ (action Q _).span (L.ambient X B.word n) := Fibre.Action.span_mono _ fun i _ m r _ => ((eq i).ge m).2 r
  choose T dT mT eT using fun j => exists_times Q c₀ (vv 1 (V j))
  obtain ⟨R, hR⟩ : ∃ R : (_ → M) →ₗ[Λ] _, ∀ x, R x = ∑ i, re (V i) (x i) := ⟨∑ i, re (V i) ∘ₗ .proj i, fun _ => LinearMap.sum_apply ..⟩
  obtain ⟨U, hU⟩ : ∃ U : (_ → M) →ₗ[Λ] α → _, ∀ x a, U x a = ∑ i, T i (j (x i) a) := ⟨.pi fun a => ∑ i, T i ∘ₗ .proj a ∘ₗ j ∘ₗ .proj i, fun _ _ => LinearMap.sum_apply ..⟩
  have mU x a : U x a ∈ (action Q _).span (L.ambient X B.word n) := hU x a ▸ sum_mem fun i _ => mT i (L.ambient X B.word n) (fun _ _ x m _ _ => by
    simpa only [vv, Pi.smul_apply, Pi.one_apply, entry_one, smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def] using! Submodule.smul_mem _ _ m) _
  have eU {y : ∀ i, _} {p H H'} (a : K.bounds.Adm H) (a' : (e.bounds L.u).Adm H') (m : ∀ i, y i ∈ tens₂ (tens₂ (L.whole X p i) (H i)) (H' i))
      {x : _ → M} (mx : ∀ i, x i ∈ N (g + tw 1)) c f l : U x c (probe (cc y f) l) = Q.eval l (j (co f ((K.prod M (L.plain r un)).smul y (R x))) c) := by
    simp only [hU, hR, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    have := @key y p H H' a a' m f (V i) (cc y f) (vv 1 (V i)) fun _ _ _ => sum _ _ _ _ (by simp only [vc, V, e₁, c₁.mem]) (by simp only [vc, V, e₂]; exact c₂.mem _ _ _)
    rw [eT i _ (hn ▸ deg _ _ (le _ (mx i)) c) _ _ l this.1, this.2]
  have e1 {x : _ → M} (mx : ∀ i, x i ∈ N (g + tw 1)) c f l : U x c (probe (cc 1 f) l) = Q.eval l (j (co f (R x)) c) := by rw [eU (y := 1) K.bounds.one (Bounds.one _) one mx, Mod.smul_one]; rfl
  have nil {x} (z : ∀ a l, Q.eval l (j x a) = 0) : x = 0 := (map_eq_zero_iff j inj).1 (funext fun a => Tens.ext fun l => (z a l).trans (map_zero _).symm)
  have nil' {s} (z : ∀ f, co f s = 0) : s = 0 := Tens.ext fun l => Tens.ext fun k => (z (k, l)).trans (co (k, l)).map_zero.symm
  have kill {x} (m : x ∈ (action Q (L.frame.mul (L.power B.word))).span F) {c : L.Forms X B.word} (z : ∀ i u, ∀ f ∈ B.set (L.u i), c i u ⬝ᵥ f = 0) l : x (probe c l) = 0 :=
    iSup₂_le (a := (LinearMap.proj (R := Λ) (φ := fun _ => Q) (probe c l)).ker) (by
      rintro v m _ ⟨q, rfl⟩
      have : (fun i u w => probe c l i u (v i w)) = 0 := funext₃ fun i u w => (congrArg (l i u.1) (z i u.2 _ ((eq i).ge (m i w)).1)).trans (map_zero _)
      exact (congrArg ((action Q _).op · q) this).trans (LinearMap.congr_fun (action Q _).op.map_zero q)) m
  have dE : (L.plain r un).deg (b + tw 1) = fun i => E.deg (L.u i) d := hd ▸ L.plain_deg r un (by omega)
  refine ⟨(Submodule.pi .univ (fun _ => N (g + tw 1)) ⊓ (Submodule.pi .univ fun _ => (action Q _).span F).comap U).map R, ?_, ?_, ?_⟩
  · rintro _ ⟨x, ⟨m, u⟩, rfl⟩
    have w := (sh.fine (g + tw 1)).whole
    refine ⟨⟨hR x ▸ sum_mem fun i _ => (pure_mem (Q := (K.half M).toValue) (E := fun _ => .univ) (w.sub.inf whole_part).stable (pure_mem w.stable (m i trivial)
      fun _ _ => Submodule.subset_span (by simp only [V, e₁]; exact c₁.mem ..)) (by simp)).1, mem_part.2 fun l z => Tens.ext fun k => .trans (nil fun a _ => ?_) (map_zero _).symm⟩,
      nil' fun f => nil fun a l => ?_⟩
    · exact (e1 (m · trivial) a (k, l) _).symm.trans (kill (u a trivial) (fun i _ f m => (ker i f m _).2 fun y m => z i _ y ((congrFun dE i).ge m)) _)
    · exact (eU (.inr ⟨0, le_rfl⟩) (L.adm_whole ..) (K.diff_mem 0) (m · trivial) a f l).symm.trans (kill (u a trivial) (fun i _ f m => (ker i f m _).1) l)
  · rintro _ ⟨m, s, ms, rfl⟩
    have mx i : co (W i) (K.step M (L.plain r un) 1 s) ∈ N (g + tw 1) := mem_sub.1 (mem_sub.1 m.1 _).1 _
    have q : R (fun i => co (W i) (K.step M (L.plain r un) 1 s)) = K.step M (L.plain r un) 1 s := by
      rw [hR, Fintype.sum_prod_type_right]
      exact (sum_congr rfl fun i _ => (map_sum ((K.half M).pure (v₂ i)) ..).symm.trans (congrArg _ (s₁ M.toValue _ (mem_sub.1 m.1 (c₂.cov i)).2))).trans
        (s₂ (K.half M).toValue _ (mem_part.2 fun l z => mem_part.1 m.2 l fun i u f k => z i u f fun r _ => ((congrFun dE i).le k).2 r))
    refine ⟨_, ⟨fun i _ => mx i, fun a _ => ?_⟩, q⟩
    suffices ∃ y ∈ (action Q _).span F, ∀ f l, y (probe (cc 1 f) l) = Q.eval l (j (co f (K.step M (L.plain r un) 1 s)) a) from
      have ⟨y, m, e⟩ := this; Set.mem_of_eq_of_mem (ext (mU _ _) (amb m) fun f l => by rw [e, e1 mx, q]) m
    refine K.terms_induction (L.plain r un) (L.isPiece_plain r un high₂) ms ⟨0, by simp⟩ (fun x₁ x₂ mx y my => ?_)
      fun _ _ ⟨x, a, b⟩ ⟨y, c, d⟩ => ⟨x + y, add_mem a c, fun f l => by simp only [map_add, Pi.add_apply, b, d]⟩
    obtain ⟨_, ⟨c⟩⟩ := (L.isPiece_whole X (g + tw 2 + t)).coords
    obtain ⟨T, -, mT, eT⟩ := exists_times Q c (vv (K.diff 1) (x₁, x₂))
    have mul i u z (m : z ∈ L.whole X (tw 1 - tw 2) i) : z • x₂.1 i u ∈ E.deg (L.u i) d := (congrFun dE i).le (by simpa using (L.plain r un).mem _ _ i z m _ (mx i u))
    refine ⟨T (j y a), mT F (fun i u x m => (eq i).le ⟨im i x _ (mul i _), fun r => X.mul_mem m (coef_mem _ _ (coef_mem _ _ (K.diff_mem 1 i))) (by rw [← hn]; module)⟩) _, fun f l => ?_⟩
    have := key (.inr ⟨1, le_rfl⟩) (L.adm_whole ..) (K.diff_mem 1) (f := f) (x := (x₁, x₂)) (c := cc 1 f) (w := vv (K.diff 1) (x₁, x₂)) fun i p q => by
      change ∑ r, K.entry _ _ 1 * K.entry _ _ (K.diff 1 i) = _
      refine tens₂_induction (K.diff_mem 1 i) (by simp) (fun b m z n => ?_) fun _ _ a b => by simp only [map_add, mul_add, sum_add_distrib, a, b]
      refine tens₂_induction m (by simp) (fun b _ t m => ?_) fun _ _ a b => by simp only [add_tmul, map_add, mul_add, sum_add_distrib, a, b]
      simpa only [entry_one, entry_tmul, Algebra.smul_def (A := X.A), sum_mul, mul_assoc] using! congrArg (· * b)
          (sum i (cv f i p) 1 (t (x₁.1 i (τ i q).1), z • x₂.1 i (τ i q).2) (K.mem_into.1 m _) fun r _ => (mul i _ z n).2 r)
    rw [eT _ (deg _ y my a) _ _ l this.1, this.2]; rfl
  rw [L.meet_map (by rintro _ ⟨x, m, rfl⟩ a; simpa only [Fibre.forms, show (n : ℚ) = (n : ℤ) from rfl, degree_int, hn] using deg _ x (le _ m) a) eq fun i => ⟨_, pr i⟩]
  have := (sh.fine (g + tw 1)).fin
  refine (rlen_map_eq_of_ker_iff (g := U) fun x m => ⟨fun z => funext fun a => ext (mU _ _) (zero_mem _) fun f l => by simp [e1 (m.1 · trivial), z],
    fun z => nil' fun f => nil fun a l => by rw [← e1 (m.1 · trivial), z]; rfl⟩).trans (relLength_eq (le_antisymm ?_ fun y ⟨m, sl⟩ => ?_))
  · rintro _ ⟨x, ⟨m, u⟩, rfl⟩
    refine ⟨u, (Submodule.mem_iInf _).2 fun f => ?_⟩
    have en i : Entries (L.whole X 0) (dot (asForms f) (vv 1 (V i))) := fun _ _ _ => sum_mem fun _ _ => by
      simp only [vv, asForms, Pi.one_apply, entry_one, ← map_mul, whole, zero_smul]; exact SetLike.algebraMap_mem_graded ..
    refine ⟨_, ⟨∑ i, _, sum_mem fun i _ => add_zero (g + tw 1) ▸ sh.maps _ 0 (en i) _ (m i trivial), rfl⟩, funext₂ fun a l => ?_⟩
    change Q.eval l (j _ a) = U x a (both f l)
    simp only [hU, map_sum, Finset.sum_apply, ← probe_asForms_eq, comm 0 _ (en _).large, eT _ _ (hn ▸ deg _ _ (le _ (m _ trivial)) a) _ _ l (en _)]
  rw [← Submodule.map_comp] at sl
  choose x mx ex using fun i => (Submodule.mem_iInf _).1 sl (κ (W i))
  have : U x = y := funext fun a => .trans ?_ (Fibre.Action.expand _ (times c₀ D) (amb (m a trivial)))
  exact ⟨x, ⟨fun i _ => mx i, Submodule.mem_comap.2 (this.symm ▸ m)⟩, this⟩
  rw [hU]; conv_rhs => rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => (dT i _).trans (sum_congr rfl fun p _ => ?_)
  have : (fun t u => c₀.vec p t u.1 • vv 1 (V i) t u.2) = (times c₀ D).vec (p, i) := funext₃ fun t u r =>
    (congrArg (c₀.vec p t u.1 * ·) (K.entry_one (k t r) (vc (V i) t u.2))).trans ((mul_comm ..).trans (Algebra.smul_def ..).symm)
  rw [this]; exact congrArg _ (congrFun₂ (ex i) a (c₀.cov p))

end Kernel
end GaussianVarieties.Contract.Layout
