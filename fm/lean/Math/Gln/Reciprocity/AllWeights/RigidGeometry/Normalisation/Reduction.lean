import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.Maps
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.KernelCokernelTwist

set_option maxHeartbeats 200000

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Red

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

variable {B A A' A'' : Type} [CommRing B] [CommRing A] [CommRing A'] [CommRing A'']

variable (p n) in
structure Pres (o : B →+* A) (Q : Type) [AddCommGroup Q] [Module B Q] where
  pr : A →+ Q
  surj : Function.Surjective pr
  ker : ∀ x, pr x = 0 ↔ (p : A) ^ n ∣ x
  smul : ∀ r x, r • pr x = pr (o r * x)

variable {o : B →+* A} {o' : B →+* A'} {o'' : B →+* A''} {Q Q' : Type} [AddCommGroup Q] [Module B Q] [AddCommGroup Q'] [Module B Q']

theorem map_pow_mul (f : A →+ A') (x : A) : f ((p : A) ^ n * x) = (p : A') ^ n * f x := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]

theorem Pres.congr (P : Pres p n o Q) (P' : Pres p n o' Q') (f : A →+ A') {x y : A} (h : P.pr x = P.pr y) :
    P'.pr (f x) = P'.pr (f y) := by
  obtain ⟨z, hz⟩ := (P.ker (x - y)).1 (by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, ← map_sub, P'.ker, hz, map_pow_mul]
  exact dvd_mul_right _ _

theorem Pres.sec (P : Pres p n o Q) (P' : Pres p n o' Q') (f : A →+ A') (x : A) :
    P'.pr (f (Function.surjInv P.surj (P.pr x))) = P'.pr (f x) := P.congr P' f (Function.surjInv_eq _ _)

def Pres.lift (P : Pres p n o Q) (P' : Pres p n o' Q') (σ : B →+* B) (f : A →+ A') (h : ∀ r x, f (o r * x) = o' (σ r) * f x) :
    Q →ₛₗ[σ] Q' where
  toFun x := P'.pr (f (Function.surjInv P.surj x))
  map_add' x y := by
    obtain ⟨x, rfl⟩ := P.surj x
    obtain ⟨y, rfl⟩ := P.surj y
    rw [← map_add P.pr, P.sec, P.sec, P.sec, map_add, map_add]
  map_smul' r x := by
    obtain ⟨x, rfl⟩ := P.surj x
    rw [P.smul, P.sec, P.sec, h, P'.smul]

theorem Pres.presentation_lift_proj (P : Pres p n o Q) (P' : Pres p n o' Q') (σ : B →+* B) (f : A →+ A') (h) (x : A) :
    P.lift P' σ f h (P.pr x) = P'.pr (f x) := P.sec P' f x

theorem Pres.pow_smul (P : Pres p n o Q) (e : ℕ) (x : A) : (p : B) ^ e • P.pr x = P.pr ((p : A) ^ e * x) := by
  rw [P.smul, map_pow, map_natCast]

variable {R₀ : Type} [CommRing R₀] (R : Type) [CommRing R] [Algebra R₀ R]

variable (p n) in
def NormalisationModPow (_ : B →+* A) (y : R₀ →+* A) : Type := Hull p R y ⧸ Ideal.span {(p : Hull p R y) ^ n}

instance (o : B →+* A) (y : R₀ →+* A) : CommRing (NormalisationModPow p n R o y) := inferInstanceAs (CommRing (_ ⧸ _))

variable (p n) in
def NormalisationModPow.mk (o : B →+* A) (y : R₀ →+* A) : Hull p R y →+* NormalisationModPow p n R o y := Ideal.Quotient.mk _

instance (o : B →+* A) (y : R₀ →+* A) : Algebra B (NormalisationModPow p n R o y) :=
  ((NormalisationModPow.mk p n R o y).comp ((algebraMap A (Hull p R y)).comp o)).toAlgebra

variable (p n) in
def NormalisationModPow.pres (o : B →+* A) (y : R₀ →+* A) : Pres p n ((algebraMap A (Hull p R y)).comp o) (NormalisationModPow p n R o y) where
  pr := (NormalisationModPow.mk p n R o y).toAddMonoidHom
  surj := Ideal.Quotient.mk_surjective
  ker _ := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  smul _ _ := (map_mul (NormalisationModPow.mk p n R o y) _ _).symm

variable [Module.Finite R₀ R] {y : R₀ →+* A} {y' : R₀ →+* A'} {y'' : R₀ →+* A''}

variable (p n) in
def NormalisationModPow.map (σ : B →+* B) (g : A →+* A') (hy : g.comp y = y') (ho : ∀ r, g (o r) = o' (σ r)) : NormalisationModPow p n R o y →ₛₗ[σ] NormalisationModPow p n R o' y' :=
  (NormalisationModPow.pres p n R o y).lift (NormalisationModPow.pres p n R o' y') σ (Hull.map p R g hy).toAddMonoidHom fun r x => by
    change Hull.map p R g hy (algebraMap A _ (o r) * x) = algebraMap A' _ (o' (σ r)) * Hull.map p R g hy x
    rw [map_mul, (Hull.isMap g hy).1, ho]

variable {R}

theorem NormalisationModPow.map_pr (σ : B →+* B) (g : A →+* A') (hy : g.comp y = y') (ho : ∀ r, g (o r) = o' (σ r)) (x : Hull p R y) :
    NormalisationModPow.map p n R σ g hy ho ((NormalisationModPow.pres p n R o y).pr x) = (NormalisationModPow.pres p n R o' y').pr (Hull.map p R g hy x) := Pres.presentation_lift_proj _ _ _ _ _ x

theorem NormalisationModPow.map_id (g : A →+* A) (hg : ∀ a, g a = a) (hy : g.comp y = y) (ho : ∀ r, g (o r) = o (RingHom.id B r)) (x : NormalisationModPow p n R o y) :
    NormalisationModPow.map p n R (RingHom.id B) g hy ho x = x := by
  obtain ⟨x, rfl⟩ := (NormalisationModPow.pres p n R o y).surj x
  have e : Hull.map p R g hy = RingHom.id _ :=
    Hull.ext (Hull.tf y) (fun a => by rw [(Hull.isMap g hy).1, hg]; rfl) fun a => (Hull.isMap g hy).2 a
  rw [NormalisationModPow.map_pr, e]
  rfl

theorem NormalisationModPow.map_comp {σ σ' σ'' : B →+* B} (g : A →+* A') (g' : A' →+* A'') (g'' : A →+* A'') (hg : ∀ a, g'' a = g' (g a))
    (hy : g.comp y = y') (hy' : g'.comp y' = y'') (hy'' : g''.comp y = y'') (ho : ∀ r, g (o r) = o' (σ r))
    (ho' : ∀ r, g' (o' r) = o'' (σ' r)) (ho'' : ∀ r, g'' (o r) = o'' (σ'' r)) (x : NormalisationModPow p n R o y) :
    NormalisationModPow.map p n R σ'' g'' hy'' ho'' x = NormalisationModPow.map p n R σ' g' hy' ho' (NormalisationModPow.map p n R σ g hy ho x) := by
  obtain ⟨x, rfl⟩ := (NormalisationModPow.pres p n R o y).surj x
  have e : Hull.map p R g'' hy'' = (Hull.map p R g' hy').comp (Hull.map p R g hy) :=
    Hull.ext (Hull.tf y'') (fun a => by rw [RingHom.comp_apply, (Hull.isMap g hy).1, (Hull.isMap g' hy').1, (Hull.isMap g'' hy'').1, hg])
      fun a => by rw [RingHom.comp_apply, (Hull.isMap g hy).2, (Hull.isMap g' hy').2, (Hull.isMap g'' hy'').2]
  rw [NormalisationModPow.map_pr, NormalisationModPow.map_pr, NormalisationModPow.map_pr, e]
  rfl

theorem NormalisationModPow.map_square {D : Type} [CommRing D] {u : B →+* D} {z : R₀ →+* D} {σ₁ σ₂ σ₃ σ₄ : B →+* B} (g₁ : A →+* A') (g₂ : A' →+* D)
    (g₃ : A →+* A'') (g₄ : A'' →+* D) (hg : ∀ a, g₂ (g₁ a) = g₄ (g₃ a)) (h₁ : g₁.comp y = y') (h₂ : g₂.comp y' = z)
    (h₃ : g₃.comp y = y'') (h₄ : g₄.comp y'' = z) (k₁ : ∀ r, g₁ (o r) = o' (σ₁ r)) (k₂ : ∀ r, g₂ (o' r) = u (σ₂ r))
    (k₃ : ∀ r, g₃ (o r) = o'' (σ₃ r)) (k₄ : ∀ r, g₄ (o'' r) = u (σ₄ r)) (x : NormalisationModPow p n R o y) :
    NormalisationModPow.map p n R σ₂ g₂ h₂ k₂ (NormalisationModPow.map p n R σ₁ g₁ h₁ k₁ x) = NormalisationModPow.map p n R σ₄ g₄ h₄ k₄ (NormalisationModPow.map p n R σ₃ g₃ h₃ k₃ x) := by
  have h : (g₂.comp g₁).comp y = z := by rw [RingHom.comp_assoc, h₁, h₂]
  have k (r : B) : g₂.comp g₁ (o r) = u (σ₂.comp σ₁ r) := by rw [RingHom.comp_apply, k₁, k₂, RingHom.comp_apply]
  exact (NormalisationModPow.map_comp g₁ g₂ _ (fun _ => rfl) h₁ h₂ h k₁ k₂ k x).symm.trans (NormalisationModPow.map_comp g₃ g₄ _ hg h₃ h₄ h k₃ k₄ k x)

def tr (t : Trace p R₀ R) (c : Closed p A) (P : Pres p n o Q) (y : R₀ →+* A) : NormalisationModPow p n R o y →ₗ[B] Q :=
  (NormalisationModPow.pres p n R o y).lift P _ (t.t c y).toAddMonoidHom fun r x => by
    change t.t c y (algebraMap A _ (o r) * x) = o r * t.t c y x
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem normalisationModPow_trace_proj (t : Trace p R₀ R) (c : Closed p A) (P : Pres p n o Q) (x : Hull p R y) :
    tr t c P y ((NormalisationModPow.pres p n R o y).pr x) = P.pr (t.t c y x) := Pres.presentation_lift_proj _ _ _ _ _ x

theorem tr_nat (t : Trace p R₀ R) (c : Closed p A) (c' : Closed p A') (P : Pres p n o Q) (P' : Pres p n o' Q') {σ : B →+* B}
    (g : A →+* A') (hy : g.comp y = y') (ho : ∀ r, g (o r) = o' (σ r)) (φ : Q → Q') (hφ : ∀ a, φ (P.pr a) = P'.pr (g a))
    (x : NormalisationModPow p n R o y) : tr t c' P' y' (NormalisationModPow.map p n R σ g hy ho x) = φ (tr t c P y x) := by
  obtain ⟨x, rfl⟩ := (NormalisationModPow.pres p n R o y).surj x
  rw [NormalisationModPow.map_pr, normalisationModPow_trace_proj, normalisationModPow_trace_proj, hφ, t.nat c c' g _ hy (Hull.isMap g hy)]

def mul (ρ : R) (P : Pres p n o Q) (y : R₀ →+* A) : Q →ₗ[B] NormalisationModPow p n R o y :=
  P.lift (NormalisationModPow.pres p n R o y) _ (LinearMap.toSpanSingleton A _ (Hull.r p R y ρ)).toAddMonoidHom fun r x => by
    change (o r * x) • Hull.r p R y ρ = algebraMap A _ (o r) * x • Hull.r p R y ρ
    rw [← Algebra.smul_def, mul_smul]

theorem normalisationModPow_mul_proj (ρ : R) (P : Pres p n o Q) (x : A) : mul ρ P y (P.pr x) = (NormalisationModPow.pres p n R o y).pr (x • Hull.r p R y ρ) :=
  Pres.presentation_lift_proj _ _ _ _ _ x

theorem mul_nat (ρ : R) (P : Pres p n o Q) (P' : Pres p n o' Q') {σ : B →+* B}
    (g : A →+* A') (hy : g.comp y = y') (ho : ∀ r, g (o r) = o' (σ r)) (φ : Q → Q') (hφ : ∀ a, φ (P.pr a) = P'.pr (g a))
    (x : Q) : mul ρ P' y' (φ x) = NormalisationModPow.map p n R σ g hy ho (mul ρ P y x) := by
  obtain ⟨x, rfl⟩ := P.surj x
  rw [hφ, normalisationModPow_mul_proj, normalisationModPow_mul_proj, NormalisationModPow.map_pr, Algebra.smul_def, Algebra.smul_def, map_mul (Hull.map p R g hy), (Hull.isMap g hy).1, (Hull.isMap g hy).2]

theorem sum_mul_tr {ι : Type} [Fintype ι] (ρ : ι → R) (t : ι → Trace p R₀ R) (c : Closed p A) (P : Pres p n o Q) {e : ℕ}
    (h : ∀ x : Hull p R y, ∑ j, (t j).t c y x • Hull.r p R y (ρ j) = (p : A) ^ e • x) (x : NormalisationModPow p n R o y) :
    ∑ j, mul (ρ j) P y (tr (t j) c P y x) = (p : B) ^ e • x := by
  obtain ⟨x, rfl⟩ := (NormalisationModPow.pres p n R o y).surj x
  simp only [normalisationModPow_trace_proj, normalisationModPow_mul_proj]
  rw [← map_sum, h, Pres.pow_smul, Algebra.smul_def, map_pow, map_natCast]

theorem tr_mul_one (t : Trace p R₀ R) (c : Closed p A) (P : Pres p n o Q) {e : ℕ} (h : t.t c y 1 = (p : A) ^ e) (x : Q) :
    tr t c P y (mul 1 P y x) = (p : B) ^ e • x := by
  obtain ⟨x, rfl⟩ := P.surj x
  rw [normalisationModPow_mul_proj, normalisationModPow_trace_proj, map_smul, map_one, h, Pres.pow_smul, smul_eq_mul, mul_comm]

def ev (c : Closed p A) (z : R →+* A) (hz : z.comp (algebraMap R₀ R) = y) : Hull p R y →+* A :=
  (Hull.exists_lift c (RingHom.id A) z hz).choose

theorem ev_spec (c : Closed p A) (z : R →+* A) (hz : z.comp (algebraMap R₀ R) = y) :
    (∀ a, ev c z hz (algebraMap A _ a) = a) ∧ ∀ x, ev c z hz (Hull.r p R y x) = z x :=
  (Hull.exists_lift c (RingHom.id A) z hz).choose_spec

def counit (c : Closed p A) (P : Pres p n o Q) (z : R →+* A) (hz : z.comp (algebraMap R₀ R) = y) : NormalisationModPow p n R o y →ₗ[B] Q :=
  (NormalisationModPow.pres p n R o y).lift P _ (ev c z hz).toAddMonoidHom fun r x => by
    change ev c z hz (algebraMap A _ (o r) * x) = o r * ev c z hz x
    rw [map_mul, (ev_spec c z hz).1]

theorem normalisationModPow_counit_proj (c : Closed p A) (P : Pres p n o Q) (z : R →+* A) (hz : z.comp (algebraMap R₀ R) = y) (x : Hull p R y) :
    counit c P z hz ((NormalisationModPow.pres p n R o y).pr x) = P.pr (ev c z hz x) := Pres.presentation_lift_proj _ _ _ _ _ x

theorem counit_nat (c : Closed p A) (c' : Closed p A') (P : Pres p n o Q) (P' : Pres p n o' Q') {σ : B →+* B}
    (z : R →+* A) (hz : z.comp (algebraMap R₀ R) = y) (z' : R →+* A') (hz' : z'.comp (algebraMap R₀ R) = y')
    (g : A →+* A') (hy : g.comp y = y') (ho : ∀ r, g (o r) = o' (σ r)) (hg : g.comp z = z') (φ : Q → Q')
    (hφ : ∀ a, φ (P.pr a) = P'.pr (g a)) (x : NormalisationModPow p n R o y) : counit c' P' z' hz' (NormalisationModPow.map p n R σ g hy ho x) = φ (counit c P z hz x) := by
  obtain ⟨x, rfl⟩ := (NormalisationModPow.pres p n R o y).surj x
  have e : (ev c' z' hz').comp (Hull.map p R g hy) = g.comp (ev c z hz) :=
    Hull.ext c'.tf (fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, (Hull.isMap g hy).1, (ev_spec _ _ _).1, (ev_spec _ _ _).1])
      fun a => by
        rw [RingHom.comp_apply, RingHom.comp_apply, (Hull.isMap g hy).2, (ev_spec _ _ _).2, (ev_spec _ _ _).2, ← hg]
        rfl
  rw [NormalisationModPow.map_pr, normalisationModPow_counit_proj, normalisationModPow_counit_proj, hφ]
  exact congrArg P'.pr (RingHom.congr_fun e x)

theorem counit_nat₂ {y₀ : R₀ →+* A} (c : Closed p A) (c' : Closed p A') (P : Pres p n o Q) (P' : Pres p n o' Q') {σ : B →+* B}
    (z : R →+* A) (hz : z.comp (algebraMap R₀ R) = y) (z' : R →+* A') (hz' : z'.comp (algebraMap R₀ R) = y')
    (g : A →+* A') (hy : g.comp y₀ = y') (ho : ∀ r, g (o r) = o' (σ r)) (hg : g.comp z = z') (i : A →+* A) (hi : ∀ a, i a = a)
    (hy₀ : i.comp y₀ = y) (ho₀ : ∀ r, i (o r) = o (RingHom.id B r)) (φ : Q → Q') (hφ : ∀ a, φ (P.pr a) = P'.pr (g a))
    (x : NormalisationModPow p n R o y₀) :
    counit c' P' z' hz' (NormalisationModPow.map p n R σ g hy ho x) = φ (counit c P z hz (NormalisationModPow.map p n R (RingHom.id B) i hy₀ ho₀ x)) := by
  obtain rfl : y₀ = y := (RingHom.ext fun a => (hi _).symm).trans hy₀
  rw [NormalisationModPow.map_id i hi]
  exact counit_nat c c' P P' z hz z' hz' g hy ho hg φ hφ x

theorem counit_bijective (c' : Closed p A') (P' : Pres p n o' Q') (z' : R →+* A') (hz' : z'.comp (algebraMap R₀ R) = y')
    (g : A →+* A') (hy : g.comp y = y') (ho : ∀ r, g (o r) = o' (RingHom.id B r)) (e : Hull p R y ≃+* A')
    (l : ∀ a, e (algebraMap A _ a) = g a) (r : ∀ x, e (Hull.r p R y x) = z' x) :
    Function.Bijective fun x : NormalisationModPow p n R o y => counit c' P' z' hz' (NormalisationModPow.map p n R (RingHom.id B) g hy ho x) := by
  have k : (ev c' z' hz').comp (Hull.map p R g hy) = e.toRingHom :=
    Hull.ext c'.tf (fun a => by rw [RingHom.comp_apply, (Hull.isMap g hy).1, (ev_spec _ _ _).1]; exact (l a).symm)
      fun a => by rw [RingHom.comp_apply, (Hull.isMap g hy).2, (ev_spec _ _ _).2]; exact (r a).symm
  have v (x : Hull p R y) : counit c' P' z' hz' (NormalisationModPow.map p n R (RingHom.id B) g hy ho ((NormalisationModPow.pres p n R o y).pr x)) = P'.pr (e x) := by
    rw [NormalisationModPow.map_pr, normalisationModPow_counit_proj]
    exact congrArg P'.pr (RingHom.congr_fun k x)
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := (NormalisationModPow.pres p n R o y).surj a
    obtain ⟨b, rfl⟩ := (NormalisationModPow.pres p n R o y).surj b
    have := P'.congr (NormalisationModPow.pres p n R o y) e.symm.toRingHom.toAddMonoidHom ((v a).symm.trans (h.trans (v b)))
    simpa using this
  · obtain ⟨a, rfl⟩ := P'.surj a
    exact ⟨_, (v (e.symm a)).trans (by rw [e.apply_symm_apply])⟩

theorem retract_pi.{u} {Γ : Type} [Algebra ℤ_[p] B] {S : Setting p Γ B} (T : S.AxTate) {ι : Type} [Fintype ι] {j : ℤ}
    {M L : ℕ → SemilinearOperatorModule.{u} S} (t : HasTwist j M) (φ : ∀ n, ι → (L n).Hom (M n)) (r : ∀ n, ι → (M n).Hom (L n)) (e : ℕ)
    (h : ∀ n x, ∑ i, (r n i).f ((φ n i).f x) = (p : B) ^ e • x) : HasTwist j L := by
  refine HasTwist.retract T (HasTwist.pi fun _ : ι => t)
    (fun n => ⟨LinearMap.pi fun i => (φ n i).f, fun g x => funext fun i => (φ n i).comm g x⟩)
    (fun n => ⟨∑ i, (r n i).f ∘ₗ LinearMap.proj i, fun g x => ?_⟩) ⟨e, fun n x => ?_⟩
  · refine (LinearMap.sum_apply _ _ _).trans (Eq.trans ?_ (congrArg _ (LinearMap.sum_apply _ _ _).symm))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (r n i).comm g (x i)
  · exact (LinearMap.sum_apply _ _ _).trans (h n x)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Red
