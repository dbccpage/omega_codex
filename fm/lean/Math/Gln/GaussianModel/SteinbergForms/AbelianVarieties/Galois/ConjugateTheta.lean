import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Periods

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module Asymptotics Filter Topology
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

variable {K K' : Matrix ι ι ℂ} {b : V} {z : ι → ℂ} {c : ℂ}

theorem exists_root (d : Differentiable ℂ f) (e : Differentiable ℂ g) {k : ℕ} (p : 0 < k) (h : f ^ k = c • g ^ k) : ∃ c : ℂ, f = c • g := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c p
  by_contra! n
  obtain ⟨z, n⟩ := (dense_of_mem_residual ((eventually_all_finset (Polynomial.nthRootsFinset k (1 : ℂ))).2 fun r _ =>
    have t := d.sub (e.const_smul (r * c))
    residual_of_dense_open (isOpen_ne_fun t.continuous continuous_const) (dense_ne_zero t (sub_ne_zero.2 (n _))))).nonempty
  refine Finset.prod_ne_zero_iff.2 n ?_
  simpa [mul_assoc, mul_pow, show f z ^ k = _ from congrFun h z] using ((Complex.isPrimitiveRoot_exp k p.ne').pow_sub_pow_eq_prod_sub_mul (f z) (c * g z) p).symm

theorem class_unique (L : Submodule ℤ (ι → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L] (d : Differentiable ℂ f) (n : f ≠ 0)
    (u : ∀ z ∈ L, ∃ c : ℂ, shift K z f = c • f) (v : ∀ z ∈ L, ∃ c : ℂ, shift K' z f = c • f) : K = K' := herm_ext fun x =>
  LinearMap.congr_fun (f := imForm K x) (g := imForm K' x) <| LinearMap.ext_on (IsZLattice.span_top (L := L)) fun z m => by
    obtain ⟨⟨c, u⟩, c', v⟩ := And.intro (u z m) (v z m)
    have e := entire_cancel (g := fun x => Complex.exp (π * (herm (K - K') x z + herm (K - K') z z / 2)) * c) (g' := fun _ => c') d n (by fun_prop) (by fun_prop) fun x => by
      rw [mul_comm, mul_assoc, mul_comm _ c', ← show _ = c * f x from congrFun u x, ← show _ = c' * f x from congrFun v x]
      simp only [shift_apply, ← mul_assoc, ← Complex.exp_add, sub_herm]; ring_nf
    refine congrArg Complex.im (by_contra fun h => ?_)
    have := (congrFun e ((Complex.I / herm (K - K') x z) • x)).trans (congrFun e 0).symm
    rw [herm_smul_left, div_mul_cancel₀ _ (by simpa [sub_eq_zero] using h)] at this
    obtain rfl : c = 0 := by simpa [mul_add, Complex.exp_add, CharZero.neg_eq_self_iff] using this
    exact n (by simpa using u)

theorem conj_principal (σ) (P : A.Principal H) : Conj σ P.θ (twist σ P.θ) := by
  obtain ⟨L, -, _, m⟩ := P.exists_mem_theta
  obtain ⟨L', l, _, a⟩ := (P.integral.rational P.posDef.1).exists_lattice P.posDef L
  exact conj_theta σ a (theta_mono l m)

theorem principal_sign (P : A.Principal H) {k : ℕ} (p : 0 < k) (h : K.IsHermitian) (e : shift (k • K) z (twist σ P.θ ^ k) = c • twist σ P.θ ^ k) :
    ∃ c : ℂ, c ^ 2 = 1 ∧ shift K z (twist σ P.θ) = c • twist σ P.θ := by
  have t := conj_principal σ P
  obtain ⟨c, e⟩ := exists_root (differentiable_shift t.right z) t.right p (shift_pow (H := K) .. ▸ e)
  have neg {K : Matrix ι ι ℂ} (h : K.IsHermitian) {z f} {c : ℂ} (e : shift K z f = c • f) : c • shift K z (fun x => f (-x)) = fun x => f (-x) := by
    have := shift_real (H := K) (-1) z (shift K z f)
    simp only [neg_one_sq, one_smul, neg_smul, shift_neg_shift h] at this
    rw [← map_smul]; exact (e ▸ this :)
  obtain ⟨s, u⟩ := P.unique (f := fun x => P.θ (-x)) (P.differentiable.comp differentiable_id.neg) fun a m => by
    conv_rhs => rw [← neg P.posDef.1 (P.shift_eq a m), smul_smul, ← sq, P.sign_sq, one_smul]
  have v := ((t.zsmul (-1)).inj (t.smul s)).2 (by simpa using u)
  simp only [neg_smul, one_smul] at v
  have w := neg h e
  rw [v, map_smul, e, smul_comm (σ s), smul_smul, ← sq, ← v] at w
  exact ⟨c, smul_left_injective ℂ (fun e => t.ne_zero P.ne_zero (funext fun x => by simpa using congrFun e (-x))) (w.trans (one_smul ..).symm), e⟩

theorem principal_pow (P : A.Principal H) (m : b ∈ P.level) (k : ℕ) : shift ((2 * k) • H) (A.emb b) (P.θ ^ (2 * k)) = P.θ ^ (2 * k) := by
  rw [shift_pow, P.shift_eq b m, smul_pow, pow_mul (P.sign b), P.sign_sq, one_pow, one_smul]

variable [Λ.IsLattice ℚ]

theorem isLattice_insert (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (b : V) : (Λ ⊔ .span ℤ {b}).IsLattice ℚ :=
  .of_le_of_isLattice_of_fg ℚ (M := Λ) le_sup_left ((Submodule.IsLattice.fg (M := Λ)).sup (Submodule.fg_span_singleton b))

theorem mem_periods (a : A.Ample Λ H) : (b, -z) ∈ periods σ A Λ ↔
    ∀ f ∈ A.theta Λ H, ∀ g ∈ A.theta Λ H, ∀ x, ev H σ A f (b, x) * twist σ g (x + z) = ev H σ A g (b, x) * twist σ f (x + z) := by
  rw [show (b, -z) = (b, 0) - (0, z) by simp, ← same_iff a]
  refine ⟨fun h f m g n x => ?_, fun h => ?_⟩
  · obtain ⟨c, h⟩ := h.add a (0, x)
    simp only [Prod.mk_add_mk, add_zero, zero_add, ev_origin, add_comm z] at h
    rw [h f m, h g n]; ring
  · obtain ⟨g, m, n⟩ := exists_ev_ne a σ (0, z)
    exact ⟨ev H σ A g (b, 0) / ev H σ A g (0, z), fun f k => by rw [div_mul_eq_mul_div, eq_div_iff n]; simpa [ev_origin] using h f k g m 0⟩

variable [A.HasCM]

theorem periodLattice_iff (a : A.Ample Λ H) : z ∈ periodLattice σ A Λ ↔
    ∀ f ∈ A.theta Λ H, ∀ g ∈ A.theta Λ H, ∀ x, twist σ f (x + z) * twist σ g x = twist σ g (x + z) * twist σ f x := by
  rw [← neg_mem_iff, mem_periodLattice, mem_periods a]; simp only [ev_origin, mul_comm, eq_comm]

theorem periods_map {B : Torus W κ} {L : Submodule ℤ W} [L.IsLattice ℚ] {u : V → W} {M : Matrix κ ι ℂ} (e : ∀ a, B.emb (u a) = M *ᵥ A.emb a) (l : ∀ a ∈ Λ, u a ∈ L)
    (p : (b, z) ∈ periods σ A Λ) : (u b, M.map σ *ᵥ z) ∈ periods σ B L := fun K k => by
  obtain ⟨H, a⟩ := A.exists_ample Λ
  obtain ⟨c, h⟩ := p _ (a.add_pull k e l)
  obtain ⟨g, m, n⟩ := exists_ev_ne a σ (b, z)
  refine ⟨c * ev H σ A g 0 / ev H σ A g (b, z), fun f t => ?_⟩
  have := h _ (mul_mem_theta m (linear_mem_theta (fun a h => ⟨_, l a h, e a⟩) t))
  simp only [ev_pull_mul e a k m t, Prod.fst_zero, Prod.snd_zero, mulVec_zero, show u 0 = 0 from B.emb_injective (by simp [e])] at this
  rw [div_mul_eq_mul_div, eq_div_iff n, mul_comm, this, mul_assoc]; rfl

theorem periods_nsmul {L : Submodule ℤ V} [L.IsLattice ℚ] {k : ℕ} (l : ∀ a ∈ Λ, k • a ∈ L) (p : (b, z) ∈ periods σ A Λ) : (k • b, k • z) ∈ periods σ A L := by
  classical
  convert periods_map (B := A) (M := diagonal fun _ => k) (u := (k • ·)) (fun a => by ext; simp) l p; ext; simp

theorem periods_mono {L : Submodule ℤ V} [L.IsLattice ℚ] (l : Λ ≤ L) : periods σ A Λ ≤ periods σ A L := fun _ p => by
  simpa using periods_nsmul (L := L) (k := 1) (by simpa using fun _ m => l m) p

theorem periods_zero : (b, 0) ∈ periods σ A Λ ↔ b ∈ Λ := by
  refine ⟨fun p => ?_, fun m H _ => ⟨1, fun f n => by simp [ev, n.2 b m]⟩⟩
  obtain ⟨H, a⟩ := A.exists_ample Λ
  rw [← neg_zero, mem_periods a] at p
  refine (A.emb_mem_lattice Λ).1 (a.mem_lattice fun f m g n x => ?_)
  simpa [mul_assoc] using congrFun ((((conj_ev a m b).mul (conj_theta σ a n)).inj ((conj_ev a n b).mul (conj_theta σ a m))).1 (funext (by simpa using p f m g n))) x

theorem exists_class (σ) (a : A.Ample Λ H) : ∃ K : Matrix ι ι ℂ, K.PosDef ∧ (H.IsDiag → K.IsDiag) ∧
    ∀ f ∈ A.theta Λ H, ∀ z ∈ periodLattice σ A Λ, ∃ c : ℂ, shift K z (twist σ f) = c • twist σ f := by
  obtain ⟨K, h, d, c, b⟩ := exists_green σ a
  simp only [abs_le] at b
  refine ⟨K, posDef_of_herm h fun v n => ?_, d, fun f m z p => ?_⟩
  · by_contra! l
    obtain ⟨t, e, o⟩ := (((tendsto_id.zero_smul_const v).eventually (eventually_periods σ a)).filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ)) |>.and self_mem_nhdsWithin).exists
    refine smul_ne_zero o n (e (sub_zero ((0 : V), id t • v) ▸ (same_iff a).1 ⟨1, fun f m => ?_⟩))
    obtain ⟨r, q, k⟩ := (ev_isBigO (σ := σ) (p := fun t : ℂ => (0, t • v)) a m).exists_pos
    simpa using! ((conj_ev (σ := σ) a m 0).right.comp (differentiable_id.smul_const v)).apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨r * c.exp,
      Set.forall_mem_range.2 fun t => (isBigOWith_top.1 k t).trans <| mul_le_mul_of_nonneg_left (Real.le_exp_of_log_le (by
        have := (b (t • v)).2
        rw [Real.log_mul (size_ne a _) weight_ne, weight, Real.log_exp, herm_smul_left, herm_smul_right, ← mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul] at this
        rw [Real.norm_eq_abs, Real.log_abs]; nlinarith [mul_nonneg Real.pi_pos.le (Complex.normSq_nonneg t)])) q.le⟩) t 0
  obtain ⟨e, d, k⟩ := exists_quotient (u := fun f : A.theta Λ H => shift K z (twist σ f)) (v := fun f => twist σ f)
    (fun f => differentiable_shift (conj_theta σ a f.2).right z) (fun f => (conj_theta σ a f.2).right)
    (fun f g x => by simp [mul_assoc, (periodLattice_iff a).1 p f f.2 g g.2]) fun x => by simpa [ev_origin] using exists_ev_ne a σ (0, x)
  simp only [Subtype.forall] at k
  obtain ⟨c, rfl⟩ := d.exists_eq_const_of_bounded <| isBounded_iff_forall_norm_le.2 ⟨(2 * c).exp, Set.forall_mem_range.2 fun x => Real.le_exp_of_log_le <| by
    have t : size σ A Λ H (0, x + z) * weight K (x + z) = ‖e x‖ * (size σ A Λ H (0, x) * weight K x) := by
      simp only [size, Finset.sum_mul, Finset.mul_sum, ev_origin, ← norm_shift h]
      exact Finset.sum_congr rfl fun f m => by rw [k f (mem_of_gens a m), norm_mul, mul_assoc]
    have n := t ▸ mul_ne_zero (size_ne a _) weight_ne
    have := b (x + z); rw [t, Real.log_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)] at this
    linarith [b x]⟩
  exact ⟨c, funext (k f m)⟩

variable (σ A H) in
def cls : Matrix ι ι ℂ := Classical.epsilon fun K => ∃ (Λ : Submodule ℤ V) (_ : Λ.IsLattice ℚ), A.Ample Λ H ∧
  ∀ f ∈ A.theta Λ H, ∀ z ∈ periodLattice σ A Λ, ∃ c : ℂ, shift K z (twist σ f) = c • twist σ f

theorem exists_ne_zero (a : A.Ample Λ H) : ∃ f ∈ A.theta Λ H, f ≠ 0 := (exists_theta_ne a.1 a.even 0).imp fun _ h => ⟨h.1, fun e => h.2 (congrFun e 0)⟩

theorem cls_spec (σ) (a : A.Ample Λ H) : (cls σ A H).PosDef ∧ (H.IsDiag → (cls σ A H).IsDiag) ∧
    ∀ f ∈ A.theta Λ H, ∀ z ∈ periodLattice σ A Λ, ∃ c : ℂ, shift (cls σ A H) z (twist σ f) = c • twist σ f := by
  obtain ⟨K, h⟩ := exists_class σ a
  obtain ⟨L, _, b, k⟩ : ∃ (Λ : Submodule ℤ V) (_ : Λ.IsLattice ℚ), A.Ample Λ H ∧
      ∀ f ∈ A.theta Λ H, ∀ z ∈ periodLattice σ A Λ, ∃ c : ℂ, shift (cls σ A H) z (twist σ f) = c • twist σ f :=
    Classical.epsilon_spec (p := fun K => ∃ (Λ : Submodule ℤ V) (_ : Λ.IsLattice ℚ), A.Ample Λ H ∧
      ∀ f ∈ A.theta Λ H, ∀ z ∈ periodLattice σ A Λ, ∃ c : ℂ, shift K z (twist σ f) = c • twist σ f) ⟨K, Λ, ‹_›, a, h.2.2⟩
  have := A.finite
  obtain ⟨K', -, -, u⟩ := exists_class (Λ := Λ ⊓ L) σ (a.mono inf_le_left)
  obtain ⟨f, m, n⟩ := exists_ne_zero a
  obtain ⟨g, s, t⟩ := exists_ne_zero b
  rwa [class_unique (periodLattice σ A (Λ ⊓ L)) (conj_theta σ b s).right ((conj_theta σ b s).ne_zero t) (fun z p => k g s z (periods_mono inf_le_right p))
    (u g (theta_mono inf_le_right s)), ← class_unique (periodLattice σ A (Λ ⊓ L)) (conj_theta σ a m).right ((conj_theta σ a m).ne_zero n)
    (fun z p => h.2.2 f m z (periods_mono inf_le_left p)) (u f (theta_mono inf_le_left m))]

theorem cls_eq (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (n : g ≠ 0) (t : Conj σ f g) (h : ∀ z ∈ periodLattice σ A Λ, shift K z g = g) : cls σ A H = K :=
  class_unique (periodLattice σ A Λ) t.right n (t.eq ▸ (cls_spec σ a).2.2 f m) fun z p => ⟨1, by rw [h z p, one_smul]⟩

theorem const_of_one (a : A.Ample Λ H) (p : (b, -z) ∈ periods σ A Λ) (m : f ∈ A.theta Λ H) (n : f ≠ 0)
    (e : shift K z (twist σ f) = c • twist σ (shift H (A.emb b) f)) : ∀ g ∈ A.theta Λ H, shift K z (twist σ g) = c • twist σ (shift H (A.emb b) g) := fun g k =>
  entire_cancel (conj_ev (σ := σ) a m b).right ((conj_ev a m b).ne_zero (by simpa using n)) (differentiable_shift (conj_theta σ a k).right z).continuous
    ((conj_ev a k b).right.continuous.const_smul c) fun x => by
      have u := congrFun e x; have v := (mem_periods a).1 p f m g k x
      simp only [shift_apply, ev, Pi.smul_apply, smul_eq_mul] at u v ⊢
      grind

theorem const_eq_one (a : A.Ample Λ H) (i : ∀ x ∈ Λ, ∃ k : ℤ, A.form H b x = 2 * k)
    (e : ∀ f ∈ A.theta Λ H, shift H (A.emb b) f = f → shift (cls σ A H) z (twist σ f) = c • twist σ f) : c = 1 := by
  have := isLattice_insert Λ b
  have d : A.Divisible (Λ ⊔ .span ℤ {b}) H (2 * 1) := by
    simp only [Divisible, Submodule.mem_sup, Submodule.mem_span_singleton]
    rintro _ ⟨x, m, _, ⟨j, rfl⟩, rfl⟩ _ ⟨y, n, _, ⟨k, rfl⟩, rfl⟩
    obtain ⟨⟨u, e⟩, ⟨v, f⟩, w, g⟩ := And.intro (a.even x m y n) (And.intro (i x m) (i y n))
    exact ⟨u - k * v + j * w, by simp [form_self a.1.1, form_comm a.1.1 x b, e, f, g]; ring⟩
  obtain ⟨P, l⟩ := exists_principal (a.1.smul (by positivity)) (d.div two_pos)
  have h (H : Matrix ι ι ℂ) : 2 • ((2 : ℕ) : ℝ)⁻¹ • H = H := by module
  have s {x} (m : x ∈ Λ ⊔ .span ℤ {b}) : shift H (A.emb x) (P.θ ^ 2) = P.θ ^ 2 := by simpa only [mul_one, h] using principal_pow P (l m) 1
  have t := (conj_principal σ P).pow 2
  have e := e _ ⟨t.left, fun x m => s (Submodule.mem_sup_left m)⟩ (s (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)))
  rw [t.eq, ← h (cls σ A H)] at e
  obtain ⟨d, u, v⟩ := principal_sign P two_pos ((cls_spec σ a).1.1.smul (.all _)) e
  rw [shift_pow, v, smul_pow, u] at e
  exact smul_left_injective ℂ (t.ne_zero (pow_ne_zero 2 P.ne_zero)) e.symm

theorem shift_twist (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (p : z ∈ periodLattice σ A Λ) : shift (cls σ A H) z (twist σ f) = twist σ f := by
  obtain ⟨g, k, n⟩ := exists_ne_zero a
  obtain ⟨c, e⟩ := (cls_spec σ a).2.2 g k z p
  have h := const_of_one (K := cls σ A H) (c := c) (b := 0) (z := z) a (neg_mem p) k n (by simpa using e)
  simp only [map_zero, shift_zero] at h
  rw [h f m, const_eq_one (b := 0) a (fun _ _ => ⟨0, by simp⟩) fun f m _ => h f m, one_smul]

theorem cls_add_pull {B : Torus W κ} [B.HasCM] {L : Submodule ℤ W} [L.IsLattice ℚ] {K} {u : V → W} {M : Matrix κ ι ℂ} (a : A.Ample Λ H) (b : B.Ample L K)
    (e : ∀ a, B.emb (u a) = M *ᵥ A.emb a) (l : ∀ a ∈ Λ, u a ∈ L) : cls σ A (H + Mᴴ * K * M) = cls σ A H + (M.map σ)ᴴ * cls σ B K * M.map σ := by
  obtain ⟨f, m, s⟩ := exists_theta_ne a.1 a.even 0
  obtain ⟨g, n, t⟩ := exists_theta_ne b.1 b.even 0
  have c := (conj_theta σ a m).mul ((conj_theta σ b n).linear M)
  refine cls_eq (a.add_pull b e l) (mul_mem_theta m (linear_mem_theta (fun a h => ⟨_, l a h, e a⟩) n)) (c.ne_zero fun e => by simpa [s, t] using congrFun e 0) c fun z p => ?_
  have q := periods_map (b := 0) e l p
  rw [show u 0 = 0 from B.emb_injective (by simp [e])] at q
  rw [shift_mul, shift_linear, shift_twist a m p, shift_twist b n q]

theorem cls_add (a : A.Ample Λ H) (b : A.Ample Λ H') : cls σ A (H + H') = cls σ A H + cls σ A H' := by
  classical simpa using cls_add_pull (σ := σ) (u := id) (M := 1) a b (by simp) (by simp)

theorem cls_nsmul (a : A.Ample Λ H) {k : ℕ} (p : 0 < k) : cls σ A (k • H) = k • cls σ A H := by
  induction k, p using Nat.le_induction with
  | base => simp
  | succ k p h => rw [succ_nsmul, cls_add (a.nsmul p) a, h, succ_nsmul]

theorem exists_const (a : A.Ample Λ H) (p : (b, -z) ∈ periods σ A Λ) :
    ∃ c : ℂ, ∀ f ∈ A.theta Λ H, shift (cls σ A H) z (twist σ f) = c • twist σ (shift H (A.emb b) f) := by
  have := isLattice_insert Λ b
  have i : b ∈ Λ ⊔ .span ℤ {b} := Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)
  obtain ⟨k, q, d⟩ := a.rational.exists_divisible (Λ ⊔ .span ℤ {b}) 24 (by decide)
  have t : A.Ample _ _ := ⟨(a.nsmul q).1, d⟩
  obtain ⟨g, m, n⟩ := exists_ne_zero t
  have h := const_of_one (K := cls σ A (k • H)) (c := 1) (a.nsmul q) p (theta_mono le_sup_left m) n <| by
    rw [m.2 b i, one_smul, shift_twist t m (mem_periodLattice.2 (by simpa using sub_mem (periods_zero.2 i) (periods_mono le_sup_left p)))]
  obtain ⟨f, m, n⟩ := exists_ne_zero a
  have e := h _ (pow_mem_theta m k)
  rw [cls_nsmul a q, ((conj_theta σ a m).pow k).eq, shift_pow, shift_pow, ((conj_ev a m b).pow k).eq] at e
  exact (exists_root (differentiable_shift (conj_theta σ a m).right z) (conj_ev a m b).right q e).imp fun c => const_of_one a p m n

end Galois
end SteinbergForms.Abelian
