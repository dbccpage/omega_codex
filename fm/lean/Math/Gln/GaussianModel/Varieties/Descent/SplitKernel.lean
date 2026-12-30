import Gln.GaussianModel.Varieties.Descent.ThickDiagonals
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent TensorProduct Filter
open GaussianFoundations (Site)
variable {R α β κ : Type} [OpField R] {S : Blocks} {n : ℕ → ℕ} {T : Set Site} {𝒰 : Ultrafilter ℕ}

variable (𝒰) in
def limRing (s : ℕ → Set R) : Subring (UltraPower R 𝒰) := .map (UltraPower.mk 𝒰) (⨅ i, .comap (Pi.evalRingHom _ i) (.closure (s i)))

theorem limRing_le {s : ℕ → Set R} {B} (A : ℕ → Subring R) (l : ∀ i, s i ⊆ A i) (h : ∀ x : ℕ → R, (∀ i, x i ∈ A i) → .mk 𝒰 x ∈ B) : limRing 𝒰 s ≤ B := by
  rintro _ ⟨x, m, rfl⟩
  exact h x fun i => Subring.closure_le.2 (l i) (Subring.mem_iInf.1 m i)

theorem commute_limRing {s t : ℕ → Set R} (h : ∀ i, ∀ x ∈ s i, ∀ y ∈ t i, Commute x y) : ∀ x ∈ limRing 𝒰 s, ∀ y ∈ limRing 𝒰 t, Commute x y := by
  rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
  exact .map (funext fun i => (Subring.closure_le (t := .centralizer (Subring.closure (s i)))).2 (fun y m x k =>
    ((Subring.closure_le (t := .centralizer (t i))).2 (fun x k y m => (h i x k y m).symm) k y m).symm) (Subring.mem_iInf.1 b i) _ (Subring.mem_iInf.1 a i)) _

variable [Algebra Qbar R]

theorem Real.slice_sum {A : Type} [AddCommGroup A] [Module Qbar A] {Γ : Submodule Qbar A} {N l} (r : Real R T Γ N) (s : Finset α) (x : α → R) :
    r.slice l (∑ a ∈ s, x a) = ∑ a ∈ s, r.slice l (x a) := by simp only [slice, Finset.sum_mul, map_sum, Finset.sum_smul]; exact Finset.sum_comm

variable (S) in
abbrev forms₂ (n : ℕ) (e : ℤ) := Submodule.map₂ (TensorProduct.mk Qbar _ _) (S.sections (e • unit S n)) (S.sections (e • unit S n))

@[elab_as_elim] theorem forms₂_induction {P : S.Ring ⊗[Qbar] S.Ring → Prop} {n e F} (m : F ∈ forms₂ S n e)
    (tmul : ∀ f ∈ S.sections (e • unit S n), ∀ g ∈ S.sections (e • unit S n), P (f ⊗ₜ g)) (add : ∀ F G, P F → P G → P (F + G)) : P F := by
  obtain ⟨F, rfl⟩ := (range_mapIncl ..).ge m
  clear m
  induction F with
  | tmul f g => exact tmul _ f.2 _ g.2
  | add _ _ a b => rw [map_add]; exact add _ _ a b

namespace Window
variable (v w : Window R S n) (i : ℕ)

def forms : Set R := {o | ∃ e : ℤ, ∃ f ∈ S.sections (e • unit S (n i)), v.form i f = o}
def form₂ : S.Ring ⊗[Qbar] S.Ring →ₗ[Qbar] R := .mul' .. ∘ₗ TensorProduct.map (v.form i) (w.form i)
@[simp] theorem form₂_tmul (f g) : v.form₂ w i (f ⊗ₜ g) = v.form i f * w.form i g := rfl

def matrix [Fintype α] [Fintype β] (τ : α → R) (σ : β → R) (F : Matrix α β (S.Ring ⊗[Qbar] S.Ring)) : R := ∑ p, ∑ q, τ p * σ q * v.form₂ w i (F p q)

variable (T) in
def opsAt (e : ℤ) : AddSubgroup R where
  carrier := {o ∈ Subring.closure (v.forms i ∪ w.forms i ∪ lying R T) | (v.varAt i).HasDeg e o ∧ (w.varAt i).HasDeg e o}
  zero_mem' := ⟨zero_mem _, .zero, .zero⟩
  add_mem' a b := ⟨add_mem a.1 b.1, a.2.1.add b.2.1, a.2.2.add b.2.2⟩
  neg_mem' a := ⟨neg_mem a.1, ⟨by simp [a.2.1.1], by simp [a.2.1.2]⟩, by simp [a.2.2.1], by simp [a.2.2.2]⟩

theorem hasDeg_apart {o} (l : Lies T o) (d : Disjoint v.sites T) : (v.varAt i).HasDeg 0 o :=
  Var.hasDeg_zero.2 (by rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact commute_lies v.lies_op l d)

variable {v w i} [Nonempty S.ι] (d : Disjoint v.sites w.sites) (dv : Disjoint v.sites T) (dw : Disjoint w.sites T) {e e' : ℤ} {F G : S.Ring ⊗[Qbar] S.Ring} {o : R}

theorem opsAt_mul {p} (a : o ∈ v.opsAt T w i e) (b : p ∈ v.opsAt T w i e') : o * p ∈ v.opsAt T w i (e + e') := ⟨MulMemClass.mul_mem a.1 b.1, a.2.1.mul b.2.1, a.2.2.mul b.2.2⟩

include dv dw in
theorem commute_form₂ (l : Lies T o) : Commute (v.form₂ w i F) o := by
  induction F with
  | tmul => exact (commute_lies v.lies_op l dv).mul_left (commute_lies w.lies_op l dw)
  | add _ _ a b => rw [map_add]; exact a.add_left b

include d

theorem form₂_mul (a : F ∈ forms₂ S (n i) e) (b : G ∈ forms₂ S (n i) e') : v.form₂ w i (F * G) = v.form₂ w i F * v.form₂ w i G :=
  forms₂_induction a (fun f mf g mg => forms₂_induction b (fun f' mf' g' mg' => by
    simpa [v.form_mul mf mf', w.form_mul mg mg'] using (commute_lies (x := v.form i f') (y := w.form i g) v.lies_op w.lies_op d).mul_mul_mul_comm _ _)
      (by simp +contextual [mul_add])) (by simp +contextual [add_mul])

theorem form₂_mem (a : F ∈ forms₂ S (n i) e) : v.form₂ w i F ∈ v.opsAt T w i e := forms₂_induction a (fun f a g b =>
  ⟨MulMemClass.mul_mem (Subring.subset_closure (.inl (.inl ⟨_, _, a, rfl⟩))) (Subring.subset_closure (.inl (.inr ⟨_, _, b, rfl⟩))),
    add_zero e ▸ (v.hasDeg a).mul (v.hasDeg_apart i w.lies_op d), zero_add e ▸ (w.hasDeg_apart i v.lies_op d.symm).mul (w.hasDeg b)⟩)
    fun _ _ a b => by rw [map_add]; exact add_mem a b

theorem slice_ops {l x} (f g) : ((v.real i).prod (w.real i) d).slice l (x * (v.op i f * w.op i g)) =
    TensorProduct.map (v.cut i * f) (w.cut i * g) (((v.real i).prod (w.real i) d).slice l x) :=
  Real.slice_prod_op (f := v.cut i * f) (g := w.cut i * g) _ _ d (fun a => v.cut_mem (v := f a)) fun a => w.cut_mem (v := g a)

theorem slice_form₂ {l x} : ((v.real i).prod (w.real i) d).slice l (x * v.form₂ w i F) = TensorProduct.map (v.cut i) (w.cut i) (((v.real i).prod (w.real i) d).slice l x * F) := by
  induction F with
  | tmul f g =>
    refine (slice_ops d (.mulRight Qbar f) (.mulRight Qbar g)).trans ?_
    induction ((v.real i).prod (w.real i) d).slice l x with
    | tmul => simp
    | add _ _ a b => rw [map_add, a, b, add_mul, map_add]
  | add _ _ a b => rw [mul_add, map_add, map_add, ← a, ← b]; simp [Real.slice, mul_add, add_mul, add_smul, Finset.sum_add_distrib]

theorem slice_within {l x s t} (m : F ∈ forms₂ S (n i) e) (a : s + e ∈ Finset.Icc (0 : ℤ) v.L) (b : t + e ∈ Finset.Icc (0 : ℤ) w.L) :
    letI y := x * ((v.varAt i).e s * (w.varAt i).e t)
    ((v.real i).prod (w.real i) d).slice l (y * v.form₂ w i F) = ((v.real i).prod (w.real i) d).slice l y * F := by
  have one (v : Window R S n) {s f} (a : s + e ∈ Finset.Icc (0 : ℤ) v.L) (m : f ∈ S.sections (e • unit S (n i))) y :
      v.cut i (v.cut i (proj (v.degree i s) y) * f) = v.cut i (proj (v.degree i s) y) * f := by
    rw [v.cut_apply proj_mem]; split
    exacts [by simp only [v.cut_apply (v.mul_mem proj_mem m), a, ite_true], by simp]
  rw [slice_form₂ d, show ((v.real i).prod (w.real i) d).slice l (x * ((v.varAt i).e s * (w.varAt i).e t)) = _ from slice_ops d (proj (v.degree i s)) (proj (w.degree i t))]
  induction ((v.real i).prod (w.real i) d).slice l x with
  | tmul y z => exact forms₂_induction m (fun f mf g mg => by simp [one v a mf, one w b mg]) fun _ _ a b => by rw [mul_add, map_add, a, b]
  | add _ _ a b => rw [map_add, add_mul, map_add, a, b]

include dv dw
variable [Fintype α] [Fintype β] [Fintype κ]

theorem matrix_mem {τ : α → R} {σ : β → R} (a : ∀ p, Lies T (τ p)) (b : ∀ q, Lies T (σ q)) {F : Matrix α β _} (m : ∀ p q, F p q ∈ forms₂ S (n i) e) :
    v.matrix w i τ σ F ∈ v.opsAt T w i e := sum_mem fun p _ => sum_mem fun q _ => have l := (lying R T).mul_mem (a p) (b q)
  zero_add e ▸ opsAt_mul ⟨Subring.subset_closure (.inr l), v.hasDeg_apart i l dv, w.hasDeg_apart i l dw⟩ (form₂_mem d (m p q))

theorem matrix_mul [DecidableEq β] {K : Type} [Fintype K] (τ : α → R) {σ τ' : K → β → R} {σ' : κ → R} (a : ∀ k p, Lies T (τ' k p)) (b : ∀ q, Lies T (σ' q))
    (c : ∀ p q, ∑ k, σ k p * τ' k q = if p = q then o else 0) (t : ∀ p, τ p * o = τ p) {F : Matrix α β _} {G : Matrix β κ _} (mF : ∀ p q, F p q ∈ forms₂ S (n i) e)
    (mG : ∀ p q, G p q ∈ forms₂ S (n i) e') : ∑ k, v.matrix w i τ (σ k) F * v.matrix w i (τ' k) σ' G = v.matrix w i τ σ' (F * G) := by
  have f q : ∑ k, σ k q * v.matrix w i (τ' k) σ' G = o * ∑ r, σ' r * v.form₂ w i (G q r) := by
    simp only [matrix, mul_assoc, ← Finset.mul_sum]
    simp only [Finset.mul_sum _ _ (σ ..), ← mul_assoc]
    rw [Finset.sum_comm]; simp [← Finset.sum_mul, c]
  have com p q k : Commute (v.form₂ w i (F p q)) (v.matrix w i (τ' k) σ' G) := .sum_right _ _ _ fun _ _ => .sum_right _ _ _ fun _ _ =>
    ((commute_form₂ dv dw (a ..)).mul_right (commute_form₂ dv dw (b _))).mul_right (by rw [commute_iff_eq, ← form₂_mul d (mF _ _) (mG _ _), mul_comm, form₂_mul d (mG _ _) (mF _ _)])
  simp only [matrix.eq_1 v w i τ, Finset.sum_mul, (com _ _ _).right_comm, Finset.sum_comm (γ := K)]
  simp only [← Finset.sum_mul, mul_assoc (τ _) (σ ..), ← Finset.mul_sum, f, ← mul_assoc _ o, t]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.mul_apply, map_sum, mul_comm (F ..), form₂_mul d (mG _ _) (mF _ _), Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
end Window

variable (R S n) in
structure Middle (a l : ℕ) where
  base : Window R S n
  a_eq : base.a = fun _ => ((a + a : ℕ) : ℝ)
  L_eq : base.L = 0
  g : Fin l → Sym
  disjoint : Pairwise fun j k => Disjoint (g j '' base.sites) (g k '' base.sites)
  spare : Frame
  fresh : Disjoint (.range spare) (⋃ k, g k '' base.sites)

namespace Middle
variable {a l : ℕ} (M : Middle R S n a l)
def sites := (⋃ k, M.g k '' M.base.sites) ∪ .range M.spare
abbrev nth (k) := M.base.toModel.copy (M.g k)
abbrev chainAt (v w : Model R S n) (i) := (⨅ k, R ∙ ((M.nth k).real i).top) ⊓ path (Model.thickAt · · i) v (List.ofFn M.nth ++ [w])

theorem Γ_eq (i) : M.base.Γ i = S.sections (rounded (fun _ => (a + a : ℕ)) (n i)) := by simp only [M.base.eq, M.a_eq, M.L_eq]; simp
end Middle

structure SplittingBy [Fintype κ] (e : κ → ℤ) (ops : ℤ → Set R) (z : α → R) (c d : ℕ) (f g : κ → R) : Prop where
  axis_mem (j) : z j ∈ ops 1
  left (i) : f i ∈ ops d
  zero (i k) : f i * g k = 0
  right (i) : g i ∈ ops (e i)
  out (j) : ∃ h h' : κ → R, (∀ i, h i ∈ ops (c - e i) ∧ h' i ∈ ops (c - d)) ∧ ∑ i, g i * h i + ∑ i, h' i * f i = z j ^ c

variable (S) in
def segre := (exists_segre S).choose

variable [Nonempty S.ι]

set_option maxHeartbeats 1000000 in
variable (R S) in
theorem exists_splittingAt : ∀ᶠ a : ℕ in atTop, ∀ᶠ l in atTop, ∃ (c d C : ℕ) (e : Option (Fin C) → ℤ), ∀ {n} (v w : Window R S n) (M : Middle R S n a l), Disjoint v.sites w.sites →
    Disjoint v.sites M.sites → Disjoint w.sites M.sites → ∀ i, ∃ f g : Option (Fin C) → R,
      SplittingBy e (v.opsAt M.sites w i ·) (fun j => (v.varAt i).x (segre S j).1 * (w.varAt i).x (segre S j).2) c d f g ∧
        (R ∙ (v.real i).top) ⊓ (R ∙ (w.real i).top) ⊓ M.chainAt v.1 w.1 i ≤ kernel g ∧
          ∀ (s t : ℤ) k, s + d ∈ Finset.Icc (0 : ℤ) v.L → t + d ∈ Finset.Icc (0 : ℤ) w.L → (v.varAt i).e s * (w.varAt i).e t * f k ∈ M.chainAt v.1 w.1 i := by
  refine (Jets.splits_syzygy (S.var Qbar)).mono fun a h => h.mono fun l ⟨c, b, C, H⟩ => ⟨c, a + b, ⌈C⌉₊, (·.elim 0 fun _ => b - a), fun {n} v w M d dv dw i => ?_⟩
  let z : Jets.Sizes S := ⟨S.units (n i), fun _ k => ⌈(1 : ℝ) * (S.units (n i) k : ℕ)⌉₊, by simpa only [one_mul, Nat.ceil_natCast] using fun _ => S.units_pos (v.n_pos i),
    by simp only [one_mul, Nat.ceil_natCast]; simp⟩
  let r := M.base.real i
  have li : LinearIndependent Qbar r.b := .of_pairwise_dual_eq_zero_one _ r.co (fun _ _ n => by simp [r.dual, n]) (by simp [r.dual])
  let m : (z.nth 0).Middle (S.var Qbar) a := ⟨.of r.β, (Module.Basis.span li).map (.ofEq _ _ (r.span.trans ((M.Γ_eq i).trans (congrArg S.sections (funext fun k =>
    (congrArg _ (Nat.cast_mul ..).symm).trans ((Int.ceil_natCast _).trans (congrArg Nat.cast (add_mul ..))))))))⟩
  obtain ⟨ι, κ, F, G, sp, cι, cκ, rows, kills⟩ := H z m
  obtain ⟨o, σ, τ, cp, lo, idem, norm, top, chain⟩ := exists_chain M.base.1 i m.basis (fun p => congrArg Subtype.val (Module.Basis.span_apply li p)) M.g M.disjoint
  have small {N : ℕ} (h : N ≤ C * (z.nth 0).vol ^ l) : N * ‖o‖ ≤ ⌈C⌉₊ := by
    have : (S.volume (n i) : ℝ) * ‖r.o‖ ≤ 1 := le_trans (by rw [r.card]; gcongr; exact Nat.le_mul_of_pos_left _ M.base.pos) r.units.card_le
    rw [show (z.nth 0).vol = S.volume (n i) by simp [Jets.Size.vol, S.cast_volume, z]] at h
    grw [h, norm, mul_assoc, ← mul_pow]
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)).trans (mul_le_of_le_one_right (by simp) (pow_le_one₀ (by positivity) this))
  have count := Set.countable_iUnion fun k => M.base.countable.image (M.g k)
  obtain ⟨σ₁, τ₁, l₁, e₁⟩ := exists_groups idem (small cι) lo count M.fresh
  obtain ⟨σ₂, τ₂, l₂, e₂⟩ := exists_groups idem (small cκ) lo count M.fresh
  have lσ p : Lies M.sites (σ p) := (cp.1 p).mono Set.subset_union_left
  have lτ p : Lies M.sites (τ p) := (cp.2 p).mono Set.subset_union_left
  have maps {α β : Type} {s t} {F : Matrix α β _} (h : ((z.nth 0).axes₂ (S.var Qbar)).scale.Maps s t F) p q : F p q ∈ forms₂ S (n i) (t - s) := h p q
  have cast {F e e'} (m : F ∈ forms₂ S (n i) e) (h : e = e') : F ∈ forms₂ S (n i) e' := h ▸ m
  have one := maps (Jets.Scale.maps_one (ι := Fin l → r.β) (a := 0))
  have mul {α κ : Type} [Fintype α] [Fintype κ] {τ' : α → R} {σ' : κ → R} {e e' F G} (a b c f) := (Fintype.sum_unique _).symm.trans
    (Window.matrix_mul (i := i) (K := Unit) (e := e) (e' := e') (F := F) (G := G) (σ := fun _ => σ) (σ' := σ') (o := o) d dv dw τ' (fun _ => lτ) a (by simpa using cp.3) b c f)
  have diag x : v.matrix w i τ σ (.diagonal fun _ => x) = (∑ p, τ p * σ p) * v.form₂ w i x := by simp [Window.matrix, Matrix.diagonal_apply, apply_ite (v.form₂ w i), Finset.sum_mul]
  have ax j : ((z.nth 0).axes₂ (S.var Qbar)).val j = axis S (n i) (segre S j).1 ⊗ₜ axis S (n i) (segre S j).2 := (join S S).injective <|
    ((join_reduce _).trans (congrArg (fun u => (S.prod S).reduce ((S.prod S).axes Qbar u j)) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))).trans ((exists_segre S).choose_spec.1 (n i) j)
  have powm j (k : ℕ) : ((z.nth 0).axes₂ (S.var Qbar)).val j ^ k ∈ forms₂ S (n i) k := ((z.nth 0).axes₂ (S.var Qbar)).scale.pow_mem j k
  have unit : v.form₂ w i 1 = ((v.real i).prod (w.real i) d).top := (congrArg₂ (· * ·) v.form_one w.form_one).trans (Real.top_prod ..).symm
  replace chain := chain v.1 w.1 d (dv.mono_right Set.subset_union_left) (dw.mono_right Set.subset_union_left)
  have fix k : v.matrix w i (τ₁ k) σ F * v.matrix w i τ σ 1 = v.matrix w i (τ₁ k) σ F := (mul lσ (l₁ k · |>.2.2) (maps sp.left) one).trans (congrArg _ (Matrix.mul_one _))
  have one' : 1 ∈ v.opsAt M.sites w i 0 := ⟨one_mem _, Var.hasDeg_zero.2 (by simp), Var.hasDeg_zero.2 (by simp)⟩
  have axm j : (v.varAt i).x (segre S j).1 * (w.varAt i).x (segre S j).2 ∈ v.opsAt M.sites w i 1 :=
    Window.form₂_mem d (Submodule.apply_mem_map₂ (TensorProduct.mk ..) (axis_mem ..) (axis_mem ..))
  refine ⟨(·.elim 0 fun k => v.matrix w i (τ₁ k) σ F), (·.elim (1 - v.matrix w i τ σ 1) fun k => v.matrix w i τ (σ₂ k) G),
    ⟨axm, Option.rec (zero_mem _) fun k => by simpa using Window.matrix_mem d dv dw (l₁ k · |>.2.1) lσ (maps sp.left), ?_,
      Option.rec (sub_mem one' (Window.matrix_mem d dv dw lτ lσ one)) fun k => Window.matrix_mem d dv dw lτ (l₂ k · |>.1) (maps sp.right), fun j => ?_⟩, fun x m => ?_, fun s t k ms mt => ?_⟩
  · rintro (_ | k) (_ | k')
    exacts [zero_mul _, zero_mul _, by simp [mul_sub, fix], (mul (l₂ k' · |>.1) (l₁ k · |>.2.2) (maps sp.left) (maps sp.right)).trans ((congrArg _ sp.zero).trans (by simp [Window.matrix]))]
  · obtain ⟨h, h', a, b, e⟩ := sp.out j
    generalize hx : (v.varAt i).x (segre S j).1 * (w.varAt i).x (segre S j).2 = x
    have pow (k : ℕ) : x ^ k ∈ v.opsAt M.sites w i k ∧ v.form₂ w i (((z.nth 0).axes₂ (S.var Qbar)).val j ^ k) = v.form₂ w i 1 * x ^ k := by
      induction k with
      | zero => simpa
      | succ k ih => rw [pow_succ, pow_succ, ← mul_assoc, ← ih.2]; exact ⟨Window.opsAt_mul ih.1 (hx ▸ axm j),
          (Window.form₂_mul d (powm j k) (pow_one (((z.nth 0).axes₂ (S.var Qbar)).val j) ▸ powm j 1)).trans (congrArg _ ((congrArg _ (ax j)).trans hx))⟩
    refine ⟨(·.elim (x ^ c) fun k => v.matrix w i (τ₂ k) σ h), (·.elim 0 fun k => v.matrix w i τ (σ₁ k) h'), Option.forall.2 ⟨⟨by simpa using (pow c).1, zero_mem _⟩, fun k => ⟨?_, ?_⟩⟩, ?_⟩
    · exact Window.matrix_mem d dv dw (l₂ k · |>.2.1) lσ fun p q => cast (maps a p q) (by simp; ring)
    · exact Window.matrix_mem d dv dw lτ (l₁ k · |>.1) fun p q => cast (maps b p q) (by simp; ring)
    have : v.matrix w i τ σ (G * h) + v.matrix w i τ σ (h' * F) = v.matrix w i τ σ 1 * x ^ c :=
      .trans (by simp only [Window.matrix, ← Finset.sum_add_distrib, ← mul_add, ← map_add]; rfl) ((congrArg (v.matrix w i τ σ) e).trans
        ((diag (((z.nth 0).axes₂ (S.var Qbar)).val j ^ c)).trans (by rw [(pow c).2, ← mul_assoc, ← diag]; rfl)))
    simp only [Fintype.sum_option, Option.elim, zero_mul, zero_add]
    rw [Window.matrix_mul d dv dw τ (l₂ · · |>.2.1) lσ e₂ cp.4 (maps sp.right) (maps a), Window.matrix_mul d dv dw τ (l₁ · · |>.2.1) lσ e₁ cp.4 (maps b) (maps sp.left), add_assoc]
    exact (congrArg _ this).trans (by simp [sub_mul])
  · refine mem_kernel.2 (Option.rec ?_ fun k => ?_)
    · rw [Option.elim, mul_one_sub, ← Matrix.diagonal_one, diag, unit, Real.top_prod]
      simp only [← mul_assoc, top.mul m.2.1, (projects_span (Real.top_idem _)).mul m.1.1, (projects_span (Real.top_idem _)).mul m.1.2, sub_self]
    have z q : ∑ p, x * τ p * v.form₂ w i (G p q) = 0 := ((v.real i).prod (w.real i) d).ext
      (by rw [← unit, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by rw [mul_assoc, ← Window.form₂_mul (G := 1) d (maps sp.right p q) (powm 0 0), mul_one]) (zero_mul _) fun φ => by
        rw [Real.slice_sum]; simp only [Window.slice_form₂ d, ← map_sum]
        exact (congrArg _ (congrFun (kills _ ((chain x m.1.1 m.1.2 ((Submodule.mem_iInf _).1 m.2.1)).2 m.2.2 φ)) q)).trans (by simp [Real.slice])
    rw [Option.elim, Window.matrix, Finset.sum_comm]
    simp only [Finset.mul_sum, ← mul_assoc, fun F q => (Window.commute_form₂ (i := i) (F := F) dv dw (l₂ k q).1).symm.right_comm, ← Finset.sum_mul, z, zero_mul, Finset.sum_const_zero]
  obtain _ | k := k; · simp only [Option.elim, mul_zero, zero_mem]
  have lE : Lies M.sites (∑ p, τ p * σ p) := (lying R _).sum_mem fun p _ => mul_mem (lτ p) (lσ p)
  have mem := Ideal.mul_mem_left _ ((v.varAt i).e s * (w.varAt i).e t * v.matrix w i (τ₁ k) σ F) (top.inf ((projects_span (v.real i).top_idem).inf (projects_span (w.real i).top_idem)
    (commute_lies (Real.lies_top _) (Real.lies_top _) d)) ((commute_lies (Real.lies_top _) lE dv).mul_left (commute_lies (Real.lies_top _) lE dw)).symm).mem
  rw [← Real.top_prod _ _ d, ← unit, ← diag, mul_assoc, Matrix.diagonal_one, fix] at mem
  refine ⟨mem.1, (chain _ mem.2.1 mem.2.2 ((Submodule.mem_iInf _).1 mem.1)).1 fun φ => ?_⟩
  have combo (c : ι → ((S.var Qbar).prod (S.var Qbar)).A) : Jets.IsChain (fun i => (S.embedded Qbar).thick (z.t i)) m.basis l (∑ p, c p • F p) :=
    (Jets.mem_chain ..).1 (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ (c p) ((Jets.mem_chain ..).2 (rows p)))
  convert combo fun p => ((v.real i).prod (w.real i) d).slice φ (τ₁ k p * ((v.varAt i).e s * (w.varAt i).e t)) using 1
  funext q
  rw [Finset.sum_apply]
  have : v.matrix w i (τ₁ k) σ F * τ q = ∑ p, τ₁ k p * v.form₂ w i (F p q) := by
    simp only [Window.matrix, Finset.sum_mul, (Window.commute_form₂ dv dw (lτ q)).right_comm]
    simp only [mul_assoc (τ₁ ..) (σ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_eq_single q]
    exacts [by erw [cp.3]; simp [(l₁ k p).2.2], fun _ n => by erw [cp.3, ite_eq_right n]; simp]
  rw [mul_assoc _ _ (τ q), this, Finset.mul_sum, Real.slice_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc _ (τ₁ k p), ((commute_lies (x := (v.varAt i).e s) v.lies_op (l₁ k p).2.1 dv).mul_left (commute_lies (x := (w.varAt i).e t) w.lies_op (l₁ k p).2.1 dw)).eq]
  exact Window.slice_within d (by simpa using maps sp.left p q) ms mt
end GaussianVarieties.Descent
