import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.AlgebraicPeriods

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

variable [Λ.IsLattice ℚ] {B : Torus W ι} {Λ' : Submodule ℤ W} [Λ'.IsLattice ℚ] {s : Qbar →+* Qbar} {F : V → MvPowerSeries ι Qbar}

theorem hasTaylor_twist (e : ∀ x, σ (toC x) = toC (s x)) (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (j : A.HasJet H f F) (b) :
    HasTaylor (twist σ (shift H (A.emb b) f)) (((F b).map s).map toC) := by
  have c := conj_ev (σ := σ) a m b
  have := hasTaylor_taylor c.right
  rw [c.taylor_eq, (j b).taylor_eq] at this
  convert this using 1; rfl; ext; simp [e]

theorem mem_span_ample [A.HasCM] (r : A.Rational H) : H ∈ Submodule.span ℝ {H | A.Ample Λ H} := by
  obtain ⟨K, a⟩ := A.exists_ample Λ
  obtain ⟨k, p, d⟩ := r.exists_divisible Λ 24 (by decide)
  obtain ⟨j, b, q⟩ := ((a.eventually_sub (r.nsmul k).1 d).and (Filter.eventually_gt_atTop 0)).exists
  rw [← Submodule.smul_mem_iff _ (s := (k : ℝ)) (by positivity), Nat.cast_smul_eq_nsmul, ← sub_sub_cancel (j • K) (k • H)]
  exact sub_mem (Submodule.subset_span (a.nsmul q)) (Submodule.subset_span b)

theorem cls_level [A.HasCM] {T : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ} (h : ∀ H, A.Ample Λ H → T H = cls σ A H) {L : Submodule ℤ V} [L.IsLattice ℚ] (H) (a : A.Ample L H) :
    T H = cls σ A H := by
  obtain ⟨k, p, d⟩ := a.rational.exists_divisible Λ 24 (by decide)
  refine smul_right_injective _ (r := (k : ℝ)) (by positivity) ?_
  simp only [Nat.cast_smul_eq_nsmul, ← cls_nsmul a p, ← h _ ⟨(a.nsmul p).1, d⟩, map_nsmul]

variable [A.Algebraic]

theorem Twin.exists_jet (t : Twin σ A Λ B Λ') (e : ∀ x, σ (toC x) = toC (s x)) (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (j : A.HasJet H f F) :
    ∃ G, B.HasJet (cls σ A H) (twist σ f) G := Classical.axiomOfChoice (r := fun b G => HasTaylor _ (MvPowerSeries.map toC G)) fun y => by
  obtain ⟨ρ, r⟩ := t.exists_addr
  obtain ⟨x, p⟩ := (ρ.surjective.comp Λ.mkQ_surjective) (Λ'.mkQ y)
  replace p := (r x y).1 p
  obtain ⟨q, -, h⟩ := const_mem p a
  exact ⟨q • (F x).map s, by rw [const_spec p a f m, series_map_smul, h]; exact (hasTaylor_twist e a m j x).smul _⟩

theorem Twin.algebraic (t : Twin σ A Λ B Λ') (e : ∀ x, σ (toC x) = toC (s x)) : B.Algebraic := by
  classical
  have := t.hasComplexMultiplication
  refine algebraic_of_forms fun i => ?_
  obtain ⟨H, a⟩ := A.exists_ample Λ
  obtain ⟨F, m, z, d⟩ := a.exists_linear i
  replace a := a.nsmul two_pos
  obtain ⟨f, m, j⟩ := exists_hasJet m
  obtain ⟨G, k⟩ := t.exists_jet e a m j
  have h := hasTaylor_twist e a m j 0
  rw [map_zero, shift_zero] at h
  exact ⟨_, ⟨Λ', ‹_›, _, t.ample a, _, ⟨t.twist_mem a m, fun a => ⟨_, k.value a⟩⟩, by simp [← h.constantCoeff_eq, z], (h.differentiable 0).hasFDerivAt⟩,
    1, by simp [← h.coeff_single, d]⟩

theorem Twin.exists_conjugate (t : Twin σ A Λ B Λ') (e : ∀ x, σ (toC x) = toC (s x)) {T : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ} (i : Function.Bijective T)
    (h : ∀ H, A.Ample Λ H → T H = cls σ A H) : ∃ c : A.Conjugate Λ s B Λ', c.cls = T := by
  classical
  have := t.algebraic e
  obtain ⟨ρ, r⟩ := t.exists_addr
  have k (H x y) : ∃ q, toC q = if (x, -B.emb y) ∈ periods σ A Λ ∧ A.Ample Λ H then const σ A Λ H x (B.emb y) else 1 := by
    split_ifs with p
    exacts [(const_mem p.1 p.2).imp fun _ => And.right, ⟨1, map_one _⟩]
  choose c k using k
  have pow (H x y) {n : ℕ} (m : n • x ∈ Λ) : c H x y ^ n = 1 := toC.injective <| by
    rw [map_pow, k, map_one]; split_ifs with p; exacts [const_pow p.1 p.2 m, one_pow n]
  have rel {H f F G} (a : A.Ample Λ H) (m : f ∈ A.theta Λ H) (j : A.HasJet H f F) (l : B.HasJet (cls σ A H) (twist σ f) G) (x y) (p : ρ (Λ.mkQ x) = Λ'.mkQ y) :
      G y = c H x y • (F x).map s := series_map_injective toC <| by
    rw [r] at p
    rw [← (l y).taylor_eq, const_spec p a f m, series_map_smul, k, ite_eq_left ⟨p, a⟩, ((hasTaylor_twist e a m j x).smul _).taylor_eq]
  refine ⟨{ addr := ρ, cls := T, bijective := i, const := c, ample a := h _ a ▸ t.ample a, const_tame _ x y _ := pow _ x y
            const_pow H x y := (exists_nsmul_mem Λ x).imp fun _ => And.imp_right (pow H x y)
            of_ample {H} b := ?_, vol_eq {H} a := ?_, const_eq_one a x y v := toC.injective ?_, const_add a b x y := toC.injective ?_
            exists_section a F m := ?_, exists_section' {H} a G m := ?_ }, rfl⟩
  · have a := t.symm.ample b
    rwa [i.1 ((h _ a).trans (t.symm.cls_cls b))] at a
  · rw [h _ a, ← finrank_theta a.1 a.even, ← finrank_theta (t.ample a).1 (t.ample a).even, finrank, finrank]
    congr 2; refine (rank_eq_of_equiv_equiv σ (.ofBijective (AddMonoidHom.mk' (fun f : A.theta Λ H => (⟨_, t.twist_mem a f.2⟩ : B.theta Λ' _))
      fun f g => Subtype.ext ((conj_theta σ a f.2).add (conj_theta σ a g.2)).eq) ⟨fun f g e => ?_, fun g => ?_⟩) σ.bijective
      fun c f => Subtype.ext ((conj_theta σ a f.2).smul c).eq).symm
    · exact Subtype.ext (((conj_theta σ a f.2).inj (conj_theta σ a g.2)).1 (congrArg Subtype.val e))
    · obtain ⟨f, m, e⟩ := (t.image a).ge g.2; exact ⟨⟨f, m⟩, Subtype.ext e⟩
  · rw [k, map_one]; split_ifs with p; exacts [const_one p.1 a v, rfl]
  · simp only [map_mul, k, a, b, a.add b, and_true]; split_ifs with p; exacts [const_add p a b, (mul_one 1).symm]
  · obtain ⟨f, m, j⟩ := exists_hasJet m
    obtain ⟨G, l⟩ := t.exists_jet e a m j
    exact ⟨G, h _ a ▸ l.mem (t.twist_mem a m), rel a m j l⟩
  · obtain ⟨g, m', l⟩ := exists_hasJet (h _ a ▸ m)
    obtain ⟨f, m, rfl⟩ := (t.image a).ge m'
    obtain ⟨F, j⟩ := exists_hasJet_of_values a.1 a.rational m fun x => by
      obtain ⟨y, p⟩ := Λ'.mkQ_surjective (ρ (Λ.mkQ x))
      replace p := (r x y).1 p.symm
      obtain ⟨q, n, u⟩ := const_mem p a
      have : Algebra.IsAlgebraic ℚ Qbar := by convert AlgebraicClosure.isAlgebraic ℚ
      obtain ⟨w, v : s w = _⟩ := (Algebra.IsAlgebraic.algHom_bijective s.toRatAlgHom).2 (constantCoeff (G y) / q)
      refine ⟨w, σ.injective ?_⟩
      rw [e, v, map_div₀, l.value, const_spec p a f m, ← u, ← (conj_ev a m x).value]; exact mul_div_cancel_left₀ _ (by simpa using n)
    exact ⟨F, j.mem m, rel a m j l⟩

end Galois

namespace Torus
open Galois

variable {V W ι κ M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] [Field M] {H : Matrix ι ι ℂ} {σ : Qbar →+* Qbar}
  {A : Torus V ι} {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] [A.Algebraic]

theorem exists_conjugate (A : Torus V ι) [A.Algebraic] (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] (σ) :
    ∃ (B : Torus V ι) (Λ' : Submodule ℤ V), B.Algebraic ∧ Λ'.IsLattice ℚ ∧ Nonempty (A.Conjugate Λ σ B Λ') := by
  obtain ⟨τ, e⟩ := exists_extension σ
  obtain ⟨B, t⟩ := exists_twin τ A Λ
  obtain ⟨T, h⟩ := t.exists_equiv
  exact ⟨B, Λ, t.algebraic e, ‹_›, (t.exists_conjugate e (T := T) T.bijective h).nonempty⟩

namespace Conjugate
variable {B : Torus W ι} {Λ' : Submodule ℤ W} [Λ'.IsLattice ℚ] (c : A.Conjugate Λ σ B Λ')

def Rel (a : V) (b : W) : Prop := c.addr (Λ.mkQ a) = Λ'.mkQ b

section
variable {τ : ℂ ≃+* ℂ} (e : ∀ x, τ (toC x) = toC (σ x))
include e

theorem twist_spec (a : A.Ample Λ H) {f} (m : f ∈ A.theta Λ H) : twist τ f ∈ B.theta Λ' (c.cls H) ∧
    ∀ x y, c.Rel x y → shift (c.cls H) (B.emb y) (twist τ f) 0 = toC (c.const H x y) * ev H τ A f (x, 0) := by
  have l : .span ℂ {g | g ∈ A.theta Λ H ∧ ∃ G, A.IsJet H g G} ≤ A.theta Λ H := Submodule.span_le.2 fun _ => And.left
  replace m := Algebraic.span_jet Λ a m
  induction m using Submodule.span_induction with
  | zero => simp [Conj.zero.eq]
  | add _ _ m n u v =>
    rw [((conj_theta τ a (l m)).add (conj_theta τ a (l n))).eq]
    exact ⟨add_mem u.1 v.1, fun x y r => by rw [map_add, Pi.add_apply, u.2 x y r, v.2 x y r, ev_add a (l m) (l n), mul_add]⟩
  | smul _ _ m u =>
    rw [((conj_theta τ a (l m)).smul _).eq]
    exact ⟨Submodule.smul_mem _ _ u.1, fun x y r => by rw [map_smul, Pi.smul_apply, u.2 x y r, ev_smul a (l m), mul_left_comm]; rfl⟩
  | mem f h =>
    obtain ⟨m, F, j⟩ := h
    obtain ⟨G, n, r⟩ := c.exists_section a F ((j.hasJet m.1).mem m)
    obtain ⟨g, n, k⟩ := exists_hasJet n
    have h := hasTaylor_twist e a m (j.hasJet m.1)
    obtain rfl : g = twist τ f := k.origin.unique (by simpa [r 0 0 (by simp), c.const_eq_one a 0 0 fun _ _ => ⟨0, by simp⟩] using h 0)
    exact ⟨n, fun x y p => by rw [← k.value, r x y p, ev, ← (h x).constantCoeff_eq]; simp⟩

include c in
theorem twin : Twin τ A Λ B Λ' := by
  obtain ⟨H, a⟩ := A.exists_ample Λ
  have b := c.ample a
  have := finite_theta a.1 a.even
  have := finite_theta b.1 b.even
  let φ : A.theta Λ H →ₛₗ[τ.toRingHom] B.theta Λ' (c.cls H) := ⟨⟨fun f => ⟨_, (c.twist_spec e a f.2).1⟩,
    fun f g => Subtype.ext ((conj_theta τ a f.2).add (conj_theta τ a g.2)).eq⟩, fun c f => Subtype.ext ((conj_theta τ a f.2).smul c).eq⟩
  have : RingHomSurjective τ.toRingHom := ⟨τ.surjective⟩
  have s := ((finBasis ℂ _).linearIndependent.map_of_surjective_injectiveₛ τ φ.toAddMonoidHom τ.surjective
    (fun f g e => Subtype.ext (((conj_theta τ a f.2).inj (conj_theta τ a g.2)).1 (congrArg Subtype.val e))) φ.map_smulₛₗ).span_eq_top_of_card_eq_finrank'
      (Nat.cast_injective (R := ℝ) (by rw [Fintype.card_fin, finrank_theta a.1 a.even, finrank_theta b.1 b.even, c.vol_eq a]))
  refine twin_of_image a b (Set.Subset.antisymm (Set.forall_mem_image.2 fun f m => (c.twist_spec e a m).1) fun g m => ?_)
  obtain ⟨f, e⟩ := (Submodule.span_le (p := φ.range)).2 (Set.range_comp_subset_range ..) (s.ge (Submodule.mem_top (x := ⟨g, m⟩)))
  exact ⟨f, f.2, congrArg Subtype.val e⟩

theorem cls_eq (H) (a : A.Ample Λ H) : c.cls H = Galois.cls τ A H := let ⟨_, m, n⟩ := exists_ne_zero a; ((c.twin e).cls_eq a m n (c.twist_spec e a m).1).symm

theorem rel_iff (x y) : c.Rel x y ↔ (x, -B.emb y) ∈ periods τ A Λ := by
  obtain ⟨H, a⟩ := A.exists_ample Λ
  have k (y) (r : c.Rel x y) : (x, -B.emb y) ∈ periods τ A Λ := by
    simpa using neg_mem <| (same_iff (σ := τ) (P := (0, B.emb y)) (Q := (x, 0)) a).1 ⟨toC (c.const H x y) / weight (c.cls H) (B.emb y), fun f m => by
      rw [div_mul_eq_mul_div, ← (c.twist_spec e a m).2 x y r, shift_apply_zero (c.ample a).1.1, ev_origin]; simp⟩
  obtain ⟨z, r⟩ := Λ'.mkQ_surjective (c.addr (Λ.mkQ x))
  obtain ⟨ρ, h⟩ := (c.twin e).exists_addr
  rw [← h, (h x z).2 (k z r.symm), r, Rel]

end

include c in
theorem algebraic : B.Algebraic := let ⟨_, e⟩ := exists_extension σ; (c.twin e).algebraic e

theorem exists_level (L : Submodule ℤ V) [L.IsLattice ℚ] : ∃ (L' : Submodule ℤ W) (d : A.Conjugate L σ B L'), L'.IsLattice ℚ ∧ d.cls = c.cls := by
  obtain ⟨τ, e⟩ := exists_extension σ
  obtain ⟨L', i, t⟩ := (c.twin e).exists_level L
  obtain ⟨d, h⟩ := t.exists_conjugate e c.bijective (cls_level (c.cls_eq e))
  exact ⟨L', d, i, h⟩

theorem compat {L : Submodule ℤ V} [L.IsLattice ℚ] {L' : Submodule ℤ W} [L'.IsLattice ℚ] (d : A.Conjugate L σ B L') (l : Λ ≤ L) :
    Λ' ≤ L' ∧ (∀ a b, c.Rel a b → d.Rel a b) ∧ ∀ H, A.Rational H → d.cls H = c.cls H := by
  obtain ⟨τ, e⟩ := exists_extension σ
  exact ⟨fun b m => (d.twin e).mem_iff.2 (periods_mono l ((c.twin e).mem_iff.1 m)), fun a b r => (d.rel_iff e a b).2 (periods_mono l ((c.rel_iff e a b).1 r)),
    fun H r => LinearMap.eqOn_span (fun H (a : A.Ample L H) => by rw [d.cls_eq e H a, c.cls_eq e H (a.mono l)]) (mem_span_ample r)⟩

theorem exists_hom {V₂ W₂ : Type} [AddCommGroup V₂] [Module ℚ V₂] [AddCommGroup W₂] [Module ℚ W₂] {A₂ : Torus V₂ κ} [A₂.Algebraic] {B₂ : Torus W₂ κ}
    {L : Submodule ℤ V₂} [L.IsLattice ℚ] {L' : Submodule ℤ W₂} [L'.IsLattice ℚ] (d : A₂.Conjugate L σ B₂ L') (φ : A.Hom A₂) (l : ∀ a ∈ Λ, φ.map a ∈ L) :
    ∃ ψ : B.Hom B₂, ψ.mat = φ.mat.map σ ∧ (∀ a b, c.Rel a b → d.Rel (φ.map a) (ψ.map b)) ∧ ∀ H, A₂.Rational H → c.cls (φ.cls H) = ψ.cls (d.cls H) := by
  obtain ⟨τ, e⟩ := exists_extension σ
  have m : (φ.mat.map toC).map τ = (φ.mat.map σ).map toC := Matrix.ext fun _ _ => e _
  obtain ⟨u, h⟩ := exists_map ((c.twin e).mem_range (d.twin e) fun a => ⟨_, φ.emb_map a⟩)
  refine ⟨⟨u, φ.mat.map σ, m ▸ h⟩, rfl, fun a b r => ?_, fun H r => ?_⟩
  · rw [d.rel_iff e, h, ← mulVec_neg]; exact periods_map φ.emb_map l ((c.rel_iff e a b).1 r)
  replace r := mem_span_ample (Λ := L) r
  simp only [Hom.cls, ← m]
  induction r using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ u v => simp only [Matrix.mul_add, Matrix.add_mul, map_add, u, v]
  | smul _ _ _ u => simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, u]
  | mem H b =>
    obtain ⟨K, a⟩ := A.exists_ample Λ
    have := c.cls_eq e _ (a.add_pull b φ.emb_map l)
    rwa [cls_add_pull a b φ.emb_map l, map_add, c.cls_eq e K a, add_right_inj, ← d.cls_eq e H b] at this

theorem exists_action (α : A.Action M) : ∃ β : B.Action M, (∀ i, β.type i = σ.comp (α.type i)) ∧
    ∀ x, (∀ a ∈ Λ, α.act x a ∈ Λ) → ∀ a b, c.Rel a b → c.Rel (α.act x a) (β.act x b) := by
  classical
  obtain ⟨τ, e⟩ := exists_extension σ
  have k (x a) : A.emb (α.act x a) = diagonal (fun i => toC (α.type i x)) *ᵥ A.emb a := by ext; simp [α.emb_act, mulVec_diagonal]
  choose u h using fun x => exists_map ((c.twin e).mem_range (c.twin e) fun a => ⟨_, k x a⟩)
  refine ⟨⟨⟨⟨⟨u, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, fun i => σ.comp (α.type i), fun x a i => (congrFun (h x a) i).trans (by simp [mulVec_diagonal, e])⟩,
    fun _ => rfl, fun x l a b r =>
    (c.rel_iff e _ (u x b)).2 (by rw [h, ← mulVec_neg]; exact periods_map (k x) l ((c.rel_iff e a b).1 r))⟩
  all_goals exact LinearMap.ext fun b => B.emb_injective (funext (by simp [h, mulVec_diagonal, add_mul, mul_assoc]))

end Conjugate
end Torus
end SteinbergForms.Abelian
