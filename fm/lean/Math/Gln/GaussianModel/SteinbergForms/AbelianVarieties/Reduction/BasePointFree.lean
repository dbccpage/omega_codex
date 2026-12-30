import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.GaussNorm
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.NoetherIntegralClosure

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open Filter Matrix
open scoped Pointwise

theorem depends_of_valuations {K : Type} [Field K] {R : Subring K} {U : Submodule R K} {x : K}
    (h : ∀ O : ValuationSubring K, R ≤ O.toSubring → ∃ u ∈ U, O.valuation x ≤ O.valuation u) : Depends U x := by
  obtain rfl | z := eq_or_ne x 0
  · exact ⟨0, by simp⟩
  suffices Depends (U * (R ∙ x⁻¹)) 1 by simpa [mul_assoc, Submodule.span_mul_span, z, ← Submodule.one_eq_span] using this.mul x
  set W := U * (R ∙ x⁻¹)
  let S := Algebra.adjoin R (W : Set K)
  let I : Ideal S.toSubring := ⟨(W * S.toSubmodule).toAddSubmonoid.comap S.toSubring.subtype, fun c y m =>
    (by rw [mul_left_comm, S.isIdempotentElem_toSubmodule] : S.toSubmodule * (W * S.toSubmodule) = W * S.toSubmodule).le (Submodule.mul_mem_mul c.2 m)⟩
  have top : I = ⊤ := by
    by_contra n
    obtain ⟨O, l, m⟩ := I.image_subset_nonunits_valuationSubring n
    obtain ⟨u, i, le⟩ := h O fun r m => l (S.algebraMap_mem ⟨r, m⟩)
    have j : u * x⁻¹ ∈ W := Submodule.mul_mem_mul i (Submodule.mem_span_singleton_self _)
    have : O.valuation (u * x⁻¹) < 1 := O.mem_nonunits_iff.1 (m ⟨⟨_, Algebra.subset_adjoin j⟩, (by simpa using Submodule.mul_mem_mul (N := S.toSubmodule) j S.one_mem : u * x⁻¹ ∈ W * S.toSubmodule), rfl⟩)
    exact le.not_gt (by simpa [mul_inv_lt_iff₀ (zero_lt_iff.2 (by simpa : O.valuation x ≠ 0))] using this)
  have mono : Monotone fun n : ℕ => (W ⊔ 1) ^ n := pow_right_monotone le_sup_right
  have le : S.toSubmodule ≤ ⨆ n : ℕ, (W ⊔ 1) ^ n := fun y m => (Submodule.mem_iSup_of_directed _ mono.directed_le).2 <| by
    induction m using Algebra.adjoin_induction with
    | mem y m => exact ⟨1, by simpa using Submodule.mem_sup_left m⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero]; exact Submodule.algebraMap_mem r⟩
    | add _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨i + j, add_mem (mono le_self_add a) (mono le_add_self b)⟩
    | mul _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨i + j, by rw [pow_add]; exact Submodule.mul_mem_mul a b⟩
  have := mul_le_mul' (le_refl W) le (I.eq_top_iff_one.1 top)
  rw [Submodule.mul_iSup, Submodule.mem_iSup_of_directed _ (mono.const_mul' W).directed_le] at this
  simpa [Depends, ← Submodule.one_eq_span] using this

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [AddCommGroup W] [Module ℚ W] [Fintype κ] {A : Torus V ι} {B : Torus W κ}
  {H H' : Matrix ι ι ℂ} {Λ : Submodule ℤ V} {f g h k : Fn ι} {q : ℕ} {O : ValuationSubring ℂ} {y : ι → ℂ}

theorem exists_generic {s : Set (Fn ι)} (c : s.Countable) (d : ∀ f ∈ s, Differentiable ℂ f) : ∃ y, ∀ f ∈ s, f y = 0 → f = 0 := by
  refine (dense_of_mem_residual ((eventually_countable_ball c).2 fun f m => ?_)).nonempty
  by_cases z : f = 0
  · simp [z]
  refine mem_of_superset (residual_of_dense_open (isOpen_ne_fun (d f m).continuous (continuous_const (y := 0))) fun x => ?_) fun _ n e => (n e).elim
  refine mem_closure_iff_frequently.2 fun e => z (funext fun y => ?_)
  have a : Differentiable ℂ fun t : ℂ => x + t • (y - x) := by fun_prop
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (g := 0) (z₀ := 0) (fun t _ => ((d f m).comp a).analyticAt t) analyticOnNhd_const
    (((a.continuous.tendsto' 0 x (by simp)).eventually e).mono fun _ => not_not.1)) 1

theorem cross_ne_zero (d : Differentiable ℂ f) (n : f ≠ 0) : cross y f f ≠ 0 := fun e => by
  obtain ⟨x, h⟩ := exists_generic (s := {fun z => f (z + y), fun z => f (z - y)}) (Set.to_countable _) (by rintro _ (rfl | rfl) <;> exact d.comp (by fun_prop))
  obtain z | z := mul_eq_zero.1 (congrFun e x)
  · exact n (funext fun t => by simpa using congrFun (h _ (.inl rfl) z) (t - y))
  · exact n (funext fun t => by simpa using congrFun (h _ (.inr rfl) z) (t + y))

theorem Pos.exists_sec (p : Pos A H) : ∃ f, Sec A H f ∧ f ≠ 0 := by
  obtain ⟨L, _⟩ := exists_lattice A
  obtain ⟨Λ, -, _, a⟩ := p.2.exists_lattice p.1 L
  obtain ⟨f, m, n⟩ := Torus.exists_theta_ne p.1 a.even 0
  exact ⟨f, .of a m, fun e => n (congrFun e 0)⟩

variable (A O H) in
def bdd : Submodule O (Fn ι) where
  carrier := {f | ∀ a, val A H f a ∈ O}
  zero_mem' := by simp
  add_mem' x y a := by simpa using add_mem (x a) (y a)
  smul_mem' c f x a := show val A H (c.1 • f) a ∈ O by simpa using mul_mem c.2 (x a)

variable (A O Λ H) in
def integralSections : Submodule O (Fn ι) := (A.theta Λ H).restrictScalars O ⊓ bdd A H O

theorem mem_bdd : f ∈ bdd A H O ↔ ∀ a, O.valuation (val A H f a) ≤ 1 := by simp only [O.valuation_le_one_iff]; rfl
theorem mul_mem_bdd (a : f ∈ bdd A H O) (b : g ∈ bdd A H' O) : f * g ∈ bdd A (H + H') O := fun x => val_mul f g x ▸ mul_mem (a x) (b x)
theorem Pos.tr_mem_bdd (p : Pos A H) (m : f ∈ bdd A H O) (b) : tr A H b f ∈ bdd A H O := mem_bdd.2 fun a => (p.val_tr O f a b).trans_le (mem_bdd.1 m _)
theorem mul_mem_integralSections (a : f ∈ integralSections A H Λ O) (b : g ∈ integralSections A H' Λ O) : f * g ∈ integralSections A (H + H') Λ O := ⟨Torus.mul_mem_theta a.1 b.1, mul_mem_bdd a.2 b.2⟩

theorem Pos.square_mem (p : Pos A H) (a : f ∈ integralSections A H Λ O) (b : g ∈ integralSections A H Λ O) (x) : tr A H x f * tr A H (-x) g ∈ integralSections A (H + H) Λ O :=
  ⟨Reduction.square_mem p.2.1 a.1 b.1 x, mul_mem_bdd (p.tr_mem_bdd a.2 _) (p.tr_mem_bdd b.2 _)⟩

def along (P : Matrix κ ι ℂ) : Fn κ →ₐ[ℂ] Fn ι := AlgHom.pi fun z => Pi.evalAlgHom ℂ _ (P *ᵥ z)

omit [Fintype κ] in
theorem along_apply (P : Matrix κ ι ℂ) (f z) : along P f z = f (P *ᵥ z) := rfl

section
variable {u : V →ₗ[ℚ] W} {P : Matrix κ ι ℂ} (e : ∀ a, B.emb (u a) = P *ᵥ A.emb a) {K : Matrix κ κ ℂ} {f : Fn κ}
include e

theorem tr_along (a) : tr A (Pᴴ * K * P) a (along P f) = along P (tr B K (u a) f) := by
  have k (z w) : herm (Pᴴ * K * P) z w = herm K (P *ᵥ z) (P *ᵥ w) := by rw [herm, herm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  ext z; simp [tr, along_apply, k, e, mulVec_add]

theorem val_along (a) : val A (Pᴴ * K * P) (along P f) a = val B K f (u a) := by simp [val_apply, tr_along e, along_apply]

theorem along_mem {L} (l : ∀ a ∈ Λ, u a ∈ L) (m : f ∈ integralSections B K L O) : along P f ∈ integralSections A (Pᴴ * K * P) Λ O :=
  ⟨⟨m.1.1.comp (mulVecLin P).toContinuousLinearMap.differentiable, fun a i => (tr_along e a).trans (congrArg _ (m.1.2 _ (l a i)))⟩, fun a => val_along e a ▸ m.2 _⟩

end

variable (A O H y f) in
structure Peak : Prop where
  level : ∃ Λ : Submodule ℤ V, Λ.IsLattice ℚ ∧ f ∈ integralSections A H Λ O
  one : f 0 = 1
  le (a) : O.valuation (val A (H + H) (cross y f f) a) ≤ O.valuation (cross y f f 0)

variable (A O H y f) in
structure Top : Prop where
  differentiable : Differentiable ℂ f
  peak : ∃ g, Peak A H g O y ∧ O.valuation (f y) ^ 2 = O.valuation (cross y g g 0)

omit [Fintype ι] in
theorem cross_mul : cross y (h * k) (f * g) = cross y h f * cross y k g := funext fun _ => mul_mul_mul_comm ..

theorem Peak.mul (a : Peak A H f O y) (b : Peak A H' g O y) : Peak A (H + H') (f * g) O y := by
  obtain ⟨_, l, m⟩ := a.1
  obtain ⟨_, k, n⟩ := b.1
  refine ⟨⟨_, isLattice_inf l k, mul_mem_integralSections ⟨Torus.theta_mono inf_le_left m.1, m.2⟩ ⟨Torus.theta_mono inf_le_right n.1, n.2⟩⟩, by simp [a.2, b.2], fun x => ?_⟩
  rw [cross_mul, add_add_add_comm, val_mul, Pi.mul_apply, map_mul, map_mul]
  exact mul_le_mul' (a.3 x) (b.3 x)

theorem Top.one : Top A 0 1 O y := by
  obtain ⟨Λ, l⟩ := exists_lattice A
  have e : cross y 1 1 = 1 := funext fun _ => mul_one _
  exact ⟨differentiable_const _, 1, ⟨⟨Λ, l, ⟨differentiable_const _, fun a _ => tr_one a⟩, fun a => by simp⟩, rfl, by simp [e]⟩, by simp [e]⟩

theorem Top.mul (a : Top A H f O y) (b : Top A H' g O y) : Top A (H + H') (f * g) O y :=
  let ⟨_, p, e⟩ := a.2; let ⟨_, r, k⟩ := b.2; ⟨a.1.mul b.1, _, p.mul r, by simp [cross_mul, mul_pow, e, k]⟩

protected theorem Top.along {u : V →ₗ[ℚ] W} {P : Matrix κ ι ℂ} (e : ∀ a, B.emb (u a) = P *ᵥ A.emb a) {K f} (t : Top B K f O (P *ᵥ y)) :
    Top A (Pᴴ * K * P) (along P f) O y := by
  obtain ⟨g, p, eq⟩ := t.2
  obtain ⟨L, _, m⟩ := p.1
  obtain ⟨Λ, l⟩ := exists_lattice A
  obtain ⟨n, z, le⟩ := exists_nsmul_le L (l.fg.map (u.restrictScalars ℤ))
  have z : (n : ℚ) ≠ 0 := by positivity
  have k : cross y (along P g) (along P g) = along P (cross (P *ᵥ y) g g) := by ext; simp [cross_apply, along_apply, mulVec_add, mulVec_sub]
  refine ⟨t.1.comp (mulVecLin P).toContinuousLinearMap.differentiable, along P g, ⟨⟨_, isLattice_divide l (inv_ne_zero z), along_mem e (fun a i => ?_) m⟩,
    by simp [along_apply, p.2], fun a => ?_⟩, by simpa [k, along_apply] using eq⟩
  · simpa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ z] using le _ ⟨_, mem_divide.1 i, rfl⟩
  rw [k, ← Matrix.add_mul, ← Matrix.mul_add, val_along e, along_apply, mulVec_zero]; exact p.3 _

namespace Good
variable (G : Good A q O)
include G

theorem nrm_le_one (s : Sec A H f) : nrm A q O H f ≤ 1 ↔ f ∈ bdd A H O := (G.nrm_le s).trans mem_bdd.symm

theorem nrm_orbit (s : Sec A H f) (t : Sec A H g) (m : g ∈ orbit A H Λ O f) : nrm A q O H g ≤ nrm A q O H f :=
  (G.nrm_le t).2 fun a => le_of_mem_orbit (.proj a ∘ₗ val A H) (fun b _ => G.nrm_tr s b ▸ G.le_nrm (s.tr b) a) m

theorem nrm_cross_tr (s : Sec A H f) (t : Sec A H h) (b) : nrm A q O (H + H) (cross y h (tr A H b f)) = nrm A q O (H + H) (cross y h f) := by
  let u (b) := nrm A q O (H + H) (cross y h (tr A H b f))
  have move (a b) : nrm A q O (H + H) (cross y (tr A H b h) (tr A H (a + b) f)) = u a := by
    obtain ⟨c, r, e⟩ := s.1.tr_tr b a
    refine .trans ?_ (G.nrm_tr ((s.tr a).cross t y) b)
    rw [tr_cross, e, map_smul, G.nrm_smul ((s.tr _).cross (t.tr b) y), valuation_root O r, one_mul, add_comm a]
  have add (a b) : u (a + b) * u 0 = u a * u b := by
    rw [← move 0 b, ← move a b, ← G.nrm_mul ((s.tr _).cross t y) ((s.tr _).cross (t.tr b) y), ← G.nrm_mul ((s.tr _).cross (t.tr b) y) ((s.tr _).cross t y)]
    congr 1; ext; simp only [Pi.mul_apply, cross_apply, zero_add]; ring
  suffices u b = u 0 by simpa [u] using this
  by_cases z : u 0 = 0
  · simpa [z] using add b b
  have pow (n : ℕ) : u (n • b) * u 0 ^ n = u 0 * u b ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, pow_succ', ← mul_assoc, add, mul_right_comm, ih, pow_succ, mul_assoc]
  obtain ⟨Λ, _, m⟩ := s.2
  obtain ⟨n, p, i⟩ := exists_nsmul Λ b
  have e : u (n • b) = u 0 := by simp only [u, tr_zero, show tr A H (n • b) f = f from m.2 _ i]
  exact (pow_left_inj₀ zero_le zero_le p.ne').1 (mul_left_cancel₀ z (by rw [← pow n, e]))

theorem nrm_cross_orbit (s : Sec A H f) (t : Sec A H g) (u : Sec A H h) (m : g ∈ orbit A H Λ O f) :
    nrm A q O (H + H) (cross y h g) ≤ nrm A q O (H + H) (cross y h f) :=
  (G.nrm_le (t.cross u y)).2 fun a => le_of_mem_orbit (.proj a ∘ₗ val A (H + H) ∘ₗ cross y h)
    (fun b _ => (G.le_nrm ((s.tr b).cross u y) a).trans (G.nrm_cross_tr s u b).le) m

theorem nrm_cross (s : Sec A H f) (t : Sec A H g) (u : Sec A H h) (y) :
    nrm A q O (H + H) (cross y h f) * nrm A q O H g = nrm A q O (H + H) (cross y h g) * nrm A q O H f := by
  obtain ⟨L₁, l, mf⟩ := s.2
  obtain ⟨L, le, _, -, mg⟩ := t.exists_ample l
  obtain ⟨n, H₀, Λ, θ, eH, le', P⟩ := s.1.exists_smul_isPrincipalTheta L
  obtain ⟨j, k, p, e⟩ := G.exists_square n
  have eq : (q ^ j) ^ 2 • H₀ = H + k • H₀ := by rw [← e, add_nsmul, eH]
  have Q := eq ▸ sq_smul (q ^ j) H₀ ▸ P.dilate (r := (q ^ j : ℕ)) (by simp [G.prime.ne_zero])
  have S := P.sec.pow p
  have key {f} (s : Sec A H f) (m : f ∈ A.theta L H) : nrm A q O (H + H) (cross y h f) *
      (nrm A q O (k • H₀ + k • H₀) (cross y (θ ^ k) (θ ^ k)) * nrm A q O (H + k • H₀) (dilate (q ^ j : ℕ) θ)) =
      nrm A q O H f * (nrm A q O (k • H₀) (θ ^ k) * nrm A q O (H + k • H₀ + (H + k • H₀)) (cross y (h * θ ^ k) (dilate (q ^ j : ℕ) θ))) := by
    have := P.exists_dilate (O := O) (m := q ^ j) (f := f * θ ^ k) (by simp [G.valuation_eq])
    rw [eq] at this
    obtain ⟨c, b, -, x, z⟩ := this (s.mul S) ((Signs.of (Torus.theta_mono le' m)).mul (P.signs.pow k))
    have T := (Q.sec.tr b).smul c
    have a := (G.nrm_orbit T (s.mul S) x).antisymm (G.nrm_orbit (s.mul S) T z)
    have d := (G.nrm_cross_orbit (y := y) T (s.mul S) (u.mul S) x).antisymm (G.nrm_cross_orbit (s.mul S) T (u.mul S) z)
    rw [G.nrm_mul s S, G.nrm_smul (Q.sec.tr b), G.nrm_tr Q.sec] at a
    rw [map_smul, G.nrm_smul ((Q.sec.tr b).cross (u.mul S) y), G.nrm_cross_tr Q.sec (u.mul S)] at d
    rw [← mul_assoc, ← G.nrm_mul (s.cross u y) (S.cross S y), ← cross_mul, add_add_add_comm, d, ← mul_assoc, a, mul_right_comm]
  refine mul_right_cancel₀ (mul_ne_zero (G.nrm_ne_zero (S.cross S y) (cross_ne_zero S.differentiable (pow_ne_zero k P.ne_zero))) (G.nrm_ne_zero Q.sec Q.ne_zero)) ?_
  rw [mul_right_comm, key s (Torus.theta_mono le mf), mul_right_comm _ (nrm A q O H f), key t mg]; ac_rfl

theorem exists_peak (s : Sec A H f) (n : f ≠ 0) (y) : ∃ a, O.valuation (val A H f a) = nrm A q O H f ∧ Peak A H (tr A H a ((val A H f a)⁻¹ • f)) O y := by
  have := G.neBot
  obtain ⟨a, x, z⟩ := ((s.eventually (q := q) (O := O)).and (s.cross s y).eventually).exists
  have n := G.nrm_ne_zero s n
  have t := (s.smul (val A H f a)⁻¹).tr a
  refine ⟨a, x, t.2.imp fun _ h => ⟨h.1, h.2, (G.nrm_le_one t).1 ?_⟩, ?_, fun b => ?_⟩
  · rw [G.nrm_tr (s.smul _), G.nrm_smul s]; simp [x, n]
  · rw [← val_apply, map_smul]; exact inv_mul_cancel₀ (by simpa [← x] using n)
  have e (c : ℂ) : cross y (c • f) (c • f) = (c * c) • cross y f f := funext fun _ => mul_mul_mul_comm ..
  rw [← tr_cross, (s.1.add s.1).val_tr, ← val_apply, e]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, z]
  exact mul_le_mul' le_rfl (G.le_nrm (s.cross s y) _)

theorem exists_top [Λ.IsLattice ℚ] (am : A.Ample Λ H) (y) : ∃ f ∈ integralSections A H Λ O, Top A H f O y := by
  obtain ⟨K, p, d, rfl⟩ : ∃ K, Pos A K ∧ A.Divisible Λ K 2 ∧ H = K + K := ⟨(2⁻¹ : ℚ) • H, (Pos.of am).smul (by simp), fun a i b j =>
    let ⟨k, e⟩ := am.2 a i b j; ⟨6 * k, by rw [smul_form, e]; push_cast; ring⟩, by module⟩
  obtain ⟨f, m, n⟩ := Torus.exists_theta_ne p.1 d 0
  obtain ⟨a, -, pk⟩ := G.exists_peak ⟨p, Λ, ‹_›, m⟩ (fun e => n (congrFun e 0)) y
  replace m := Submodule.smul_mem _ (val A K f a)⁻¹ m
  generalize (val A K f a)⁻¹ • f = f at m pk
  have i : f ∈ integralSections A K Λ O := ⟨m, mem_bdd.2 fun b => by simpa [p.val_tr] using mem_bdd.1 pk.1.choose_spec.2.2 (b - a)⟩
  have j : dilate (-1) f ∈ integralSections A K Λ O := ⟨Torus.theta_mono (Λ := divide Λ (-1)) (fun a h => by simpa) (by simpa using dilate_mem m (-1)),
    fun b => by convert i.2 (-b) using 1; simpa using val_dilate (A := A) (H := K) (-1) f b⟩
  have e : tr A K (-a) (dilate (-1) f) = dilate (-1) (tr A K a f) := by simpa using tr_dilate (A := A) (H := K) (-1) (-a) f
  refine ⟨_, p.square_mem i j a, (p.square_mem i j a).1.1, _, pk.mul pk, ?_⟩
  rw [cross_mul]; simp [e, cross_apply, dilate_apply, sq]

theorem le_top (t : Top A H f O y) (s : Sec A H g) (m : g ∈ bdd A H O) : O.valuation (g y) ≤ O.valuation (f y) := by
  obtain ⟨k, p, e⟩ := t.2
  obtain ⟨Λ, l, i⟩ := p.1
  have K : Sec A H k := ⟨s.1, Λ, l, i.1⟩
  have S : Sec A H (dilate (-1) g) := by simpa using s.dilate (r := -1) (by simp)
  have one : nrm A q O H k = 1 := ((G.nrm_le_one K).2 i.2).antisymm (by simpa [p.2] using G.le_nrm K 0)
  have le {g h} (s : Sec A H g) (m : g ∈ bdd A H O) (u : Sec A H h) (y) : nrm A q O (H + H) (cross y h g) ≤ nrm A q O (H + H) (cross (-y) k h) := by
    rw [← mul_one (nrm ..), ← one, G.nrm_cross s K u]
    refine (mul_le_of_le_one_right' ((G.nrm_le_one s).2 m)).trans_eq (congrArg _ (funext fun z => ?_))
    simp [cross_apply, mul_comm, sub_eq_add_neg]
  have := (G.le_nrm (s.cross S y) 0).trans ((le s m S y).trans (le S (fun b => by
    convert m (-b) using 1; simpa using val_dilate (A := A) (H := H) (-1) g b) K (-y)))
  rw [neg_neg] at this
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans ?_ ((this.trans ((G.nrm_le (K.cross K y)).2 p.3)).trans e.ge))
  simp [cross_apply, dilate_apply, sq]

theorem exists_basis [Λ.IsLattice ℚ] (am : A.Ample Λ H) : ∃ (r : ℕ) (b : Module.Basis (Fin r) ℂ (A.theta Λ H)) (a : Fin r → powAddr q Λ),
    (∀ f i, b.repr f i = val A H f (a i)) ∧ ∀ i, (b i).1 ∈ integralSections A H Λ O := by
  obtain ⟨r, b, a, e, int⟩ := G.span am
  refine ⟨r, b, a, e, fun i => ⟨(b i).2, (G.nrm_le_one (.of am (b i).2)).1 ?_⟩⟩
  obtain ⟨x, m, e⟩ := (G.isGreatest (.of am (b i).2) (.of (b i).2)).1
  exact e ▸ O.valuation_le_one ⟨_, int i x m⟩

end Good

theorem eq_sum {r : ℕ} {b : Module.Basis (Fin r) ℂ (A.theta Λ H)} {a : Fin r → V} (e : ∀ f i, b.repr f i = val A H f (a i)) (m : f ∈ A.theta Λ H) :
    f = ∑ i, val A H f (a i) • (b i).1 := by simpa [e] using (congrArg Subtype.val (b.sum_repr ⟨f, m⟩)).symm

def above (O : ValuationSubring ℂ) : Filter (ValuationSubring ℂ) :=
  .ofCountableInter {S | ∃ c : Set ℂ, c.Countable ∧ c ⊆ O ∧ ∀ O' : ValuationSubring ℂ, c ⊆ O' → O' ∈ S} (fun S n h => by
    choose c a b d using h
    exact ⟨⋃ s, ⋃ m : s ∈ S, c m, n.biUnion a, Set.iUnion₂_subset b, fun O' l s m => d m O' (Set.iUnion₂_subset_iff.1 l s m)⟩)
    fun _ _ ⟨c, a, b, d⟩ l => ⟨c, a, b, fun O' h => l (d O' h)⟩

instance : CountableInterFilter (above O) := countableInter_ofCountableInter ..

theorem eventually_mem {x : ℂ} (h : x ∈ O) : ∀ᶠ O' in above O, x ∈ O' := ⟨{x}, by simp, by simpa, fun _ l => l rfl⟩

theorem countable_addr (A : Torus V ι) : Countable V := have := A.finite; (Module.finBasis ℚ V).equivFun.injective.countable

theorem countable_pos (A : Torus V ι) : {H | Pos A H}.Countable := by
  classical
  have := A.finite
  let b := Module.finBasis ℚ V
  choose! r e using fun H (p : Pos A H) => p.2.2
  refine Set.countable_of_injective_of_countable_image (f := fun H i j => r H (b i) (b j)) (fun H p H' p' h => ?_) (Set.to_countable _)
  let E (H : Matrix ι ι ℂ) : V →ₗ[ℚ] V →ₗ[ℚ] ℝ := .mk₂ ℚ (A.form H) (by simp [Torus.form, herm, mulVec_add]) (by simp [form_smul, Rat.smul_def])
    (by simp [Torus.form, herm]) (by simp [form_smul', Rat.smul_def])
  have k : E H = E H' := LinearMap.ext_basis b b fun i j => (e H p ..).trans (.trans (congrArg _ (congrFun₂ h i j)) (e H' p' ..).symm)
  have all (z w) : (herm H z w).im = (herm H' z w).im := A.denseRange_emb.induction_on₂ (p := fun z w => (herm H z w).im = (herm H' z w).im)
    (isClosed_eq (by unfold herm; fun_prop) (by unfold herm; fun_prop)) (fun x y => congr($k x y)) z w
  ext i j
  exact Complex.ext (by simpa [herm, Pi.single_star] using all (Pi.single j .I) (Pi.single i 1)) (by simpa [herm] using all (Pi.single j 1) (Pi.single i 1))

protected theorem Good.eventually (G : Good A q O) : ∀ᶠ O' : ValuationSubring ℂ in above O, Good A q O' := by
  have := countable_addr A
  have all {u : V → ℂ} {s : AddSubgroup V} (h : ∀ x ∈ s, u x ∈ O) : ∀ᶠ O' in above O, ∀ x ∈ s, u x ∈ O' :=
    (eventually_countable_ball (Set.to_countable (s : Set V))).2 fun x m => eventually_mem (h x m)
  have c : {Λ : Submodule ℤ V | Λ.IsLattice ℚ}.Countable := (Set.countable_range fun s : Finset V => Submodule.span ℤ (s : Set V)).mono fun _ h => h.fg
  choose r b a e int using @G.span
  choose L lat h m one int' using @G.free
  filter_upwards [eventually_mem G.inv, (eventually_countable_ball c).2 fun Λ (l : Λ.IsLattice ℚ) =>
    (eventually_countable_ball (S := {H | A.Ample Λ H}) ((countable_pos A).mono fun _ => Pos.of)).2 fun H am => eventually_all.2 fun i => all (int am i),
    (eventually_countable_ball (countable_pos A)).2 fun H p => (eventually_countable_ball (Set.to_countable (powAddr q (L p) : Set V))).2
      fun y i => all (int' p y i)] with O' x y z
  exact ⟨G.prime, x, fun {Λ} l {H} am => ⟨_, b am, a am, e am, y Λ l H am⟩, fun {H} p => ⟨_, lat p, fun y i => ⟨_, m p y i, one p y i, z H p y i⟩⟩⟩

variable (A H) in
def Free (U : Submodule O (Fn ι)) : Prop := ∃ t : Set (Fn ι), t.Countable ∧ t ⊆ U ∧ ∀ᶠ O' in above O, ∀ y, ∃ u ∈ t, Top A H u O' y

namespace Free
variable {U U' : Submodule O (Fn ι)}

theorem one : Free A 0 (1 : Submodule O (Fn ι)) := ⟨{1}, by simp, by simpa using ⟨1, one_mem _, rfl⟩, .of_forall fun _ _ => ⟨1, rfl, .one⟩⟩

theorem mul (a : Free A H U) (b : Free A H' U') : Free A (H + H') (U * U') := by
  obtain ⟨s, c, l, a⟩ := a
  obtain ⟨t, d, k, b⟩ := b
  refine ⟨s * t, c.image2 d _, Set.mul_subset_iff.2 fun _ i _ j => Submodule.mul_mem_mul (l i) (k j), (a.and b).mono fun O' h y => ?_⟩
  exact let ⟨_, i, a⟩ := h.1 y; let ⟨_, j, b⟩ := h.2 y; ⟨_, Set.mul_mem_mul i j, a.mul b⟩

protected theorem along {u : V →ₗ[ℚ] W} {P : Matrix κ ι ℂ} (e : ∀ a, B.emb (u a) = P *ᵥ A.emb a) {K} {U : Submodule O (Fn κ)} (a : Free B K U) :
    Free A (Pᴴ * K * P) (U.map ((along P).toLinearMap.restrictScalars O)) :=
  let ⟨s, c, l, a⟩ := a
  ⟨along P '' s, c.image _, Set.image_mono l, a.mono fun _ h y => let ⟨_, i, t⟩ := h (P *ᵥ y); ⟨_, ⟨_, i, rfl⟩, t.along e⟩⟩

end Free

theorem Good.basePointFree_integralSections (G : Good A q O) [Λ.IsLattice ℚ] (am : A.Ample Λ H) : Free A H (integralSections A H Λ O) := by
  have := countable_addr A
  obtain ⟨r, b, a, e, int⟩ := G.exists_basis am
  refine ⟨_, Set.countable_range _, Set.range_subset_iff.2 int, ?_⟩
  filter_upwards [G.eventually, eventually_all.2 fun i => eventually_countable_forall.2 fun x => eventually_mem ((int i).2 x)] with O' G' int y
  obtain ⟨f, m, t⟩ := G'.exists_top am y
  have : Nontrivial (A.theta Λ H) := let ⟨g, m, n⟩ := Torus.exists_theta_ne am.1 am.even 0; ⟨⟨g, m⟩, 0, fun e => n congr(($e).1 0)⟩
  have := b.index_nonempty
  obtain ⟨i, max⟩ := Finite.exists_max fun i => O'.valuation ((b i).1 y)
  refine ⟨_, ⟨i, rfl⟩, (b i).2.1, ?_⟩
  rw [(G'.le_top t (.of am (b i).2) (int i)).antisymm ?_]; · exact t.2
  rw [eq_sum e m.1, Finset.sum_apply]
  exact O'.valuation.map_sum_le fun j _ => (map_mul O'.valuation ..).trans_le ((mul_le_of_le_one_left' (mem_bdd.1 m.2 _)).trans (max j))

theorem Good.depends (G : Good A q O) {U : Submodule O (Fn ι)} (F : Free A H U) (s : Sec A H f) (m : f ∈ bdd A H O) : Depends U f := by
  have := countable_addr A
  obtain ⟨t, ct, tU, top⟩ := F
  obtain ⟨c, cc, cO, h⟩ := top.and (G.eventually.and (eventually_countable_forall.2 fun x => eventually_mem (m x)))
  let R := Subring.closure c
  let T := {u ∈ t | Differentiable ℂ u}
  let S := Algebra.adjoin R (insert f T)
  have count {R X : Type} [CommRing R] [Countable R] [CommRing X] [Algebra R X] {s : Set X} (c : s.Countable) : (Algebra.adjoin R s : Set X).Countable := by
    have := c.to_subtype
    rw [Algebra.adjoin_eq_range]; exact Set.countable_range (MvPolynomial.aeval (R := R) ((↑) : s → X))
  have : Countable R := (Algebra.adjoin_int c ▸ count (R := ℤ) cc).to_subtype
  obtain ⟨y, gen⟩ := exists_generic (s := (S : Set (Fn ι))) (count ((ct.mono (Set.sep_subset ..)).insert f)) fun g m => by
    induction m using Algebra.adjoin_induction with
    | mem g m => exact m.elim (· ▸ s.differentiable) (·.2)
    | algebraMap r => exact differentiable_const _
    | add _ _ _ _ a b => exact a.add b
    | mul _ _ _ _ a b => exact a.mul b
  let ev : Fn ι →ₐ[R] ℂ := Pi.evalAlgHom R _ y
  obtain ⟨n, d⟩ : Depends ((Submodule.span R T).map ev.toLinearMap) (ev f) := depends_of_valuations fun O' l => by
    obtain ⟨top, G', m⟩ := h O' (Subring.subset_closure.trans l)
    obtain ⟨u, i, t⟩ := top y
    exact ⟨_, ⟨u, Submodule.subset_span ⟨i, t.1⟩, rfl⟩, G'.le_top t s m⟩
  refine Depends.map (U := Submodule.span R T) ⟨n, ?_⟩ (.id _) (fun r => ⟨⟨r, Subring.closure_le (t := O.toSubring).2 cO r.2⟩, rfl⟩) fun u m => ?_
  · obtain ⟨z, i, e⟩ : ev f ^ (n + 1) ∈ (Submodule.span R T * (Submodule.span R T ⊔ R ∙ f) ^ n).map ev.toLinearMap := by
      rwa [Submodule.map_mul, Submodule.map_pow, Submodule.map_sup, Submodule.map_span _ {f}, Set.image_singleton]
    have a : Submodule.span R T ⊔ R ∙ f ≤ S.toSubmodule := by rw [sup_comm, ← Submodule.span_insert]; exact Algebra.span_le_adjoin ..
    have j := mul_le_mul' (le_sup_left.trans a) (pow_le_pow_left' a n) i
    rw [← pow_succ', S.isIdempotentElem_toSubmodule.pow_succ_eq] at j
    exact sub_eq_zero.1 (gen _ (S.sub_mem j (pow_mem (Algebra.subset_adjoin (.inl rfl)) (n + 1))) (sub_eq_zero.2 e)) ▸ i
  induction m using Submodule.span_induction with
  | mem _ m => exact tU m.1
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | smul r _ _ a => exact U.smul_mem ⟨r, Subring.closure_le (t := O.toSubring).2 cO r.2⟩ a

end SteinbergForms.Abelian.Reduction
