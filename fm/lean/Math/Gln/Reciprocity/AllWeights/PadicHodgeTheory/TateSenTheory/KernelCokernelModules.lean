import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.TwistWeight

noncomputable section

open TensorProduct

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Kernel

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

theorem act_pow (N : SemilinearOperatorModule.{u} S) (g : Γ) (k : ℕ) (x : N.X) : N.act g ((p : A) ^ k • x) = (p : A) ^ k • N.act g x := by
  rw [map_smulₛₗ, map_pow, map_natCast]

def scale {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} (k : ℕ) (f : M.Hom N) : M.Hom N where
  f := (p : A) ^ k • f.f
  comm g x := by rw [LinearMap.smul_apply, LinearMap.smul_apply, f.comm, act_pow]

def semilinearOperatorModuleKer {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} (f : M.Hom N) : SemilinearOperatorModule.{u} S where
  X := LinearMap.ker f.f
  act g := ((M.act g).domRestrict _).codRestrict _ fun x => by
    change f.f (M.act g x) = 0
    rw [f.comm, LinearMap.mem_ker.1 x.2, map_zero]

def cokernelModule {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} (f : M.Hom N) : SemilinearOperatorModule.{v} S where
  X := N.X ⧸ LinearMap.range f.f
  act g := Submodule.mapQ _ _ (N.act g) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, f.comm g x⟩)

theorem kill_unit {Y : Type u} [AddCommGroup Y] [Module A Y] {c : ℤ_[p]} (hc : c ≠ 0) {y : Y}
    (h : algebraMap ℤ_[p] A c • y = 0) : (p : A) ^ c.valuation • y = 0 := by
  rw [PadicInt.unitCoeff_spec hc, map_mul, mul_smul, map_pow, map_natCast] at h
  exact (((PadicInt.unitCoeff hc).isUnit.map (algebraMap ℤ_[p] A)).smul_eq_zero).1 h

theorem flat (T : S.AxTate) : Module.Flat ℤ_[p] (A ⧸ S.I) := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  rintro y ⟨⟨c, hc⟩, h⟩
  have key : ∀ (k : ℕ) (a : A), (p : A) ^ k * a ∈ S.I → a ∈ S.I := by
    intro k
    induction k with
    | zero => intro a h; simpa using h
    | succ k ih => intro a h; exact T.tf a (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h' : algebraMap ℤ_[p] A c • Ideal.Quotient.mk S.I a = 0 := by
    rw [algebraMap_smul]; exact h
  have h2 := kill_unit (nonZeroDivisors.ne_zero hc) h'
  exact Ideal.Quotient.eq_zero_iff_mem.2 (key _ a (Ideal.Quotient.eq_zero_iff_mem.1 h2))

section

variable {I : Ideal A} {E : Type} [AddCommGroup E] [Module ℤ_[p] E] {Y : Type u} [AddCommGroup Y] [Module A Y]

theorem ext_one {a b : (A ⧸ I) ⊗[ℤ_[p]] E →ₗ[A] Y} (h : ∀ x, a (1 ⊗ₜ x) = b (1 ⊗ₜ x)) : a = b := by
  refine LinearMap.ext fun t => t.inductionOn (fun r x => ?_)
    fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂]
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  have : (Ideal.Quotient.mk I r) ⊗ₜ[ℤ_[p]] x = r • ((1 : A ⧸ I) ⊗ₜ[ℤ_[p]] x) := by
    rw [smul_tmul', ← Algebra.algebraMap_eq_smul_one]; rfl
  rw [this, map_smul, map_smul, h]

theorem one_smul' (a : (A ⧸ I) ⊗[ℤ_[p]] E →ₗ[A] Y) (c : ℤ_[p]) (x : E) :
    a (1 ⊗ₜ (c • x)) = algebraMap ℤ_[p] A c • a (1 ⊗ₜ x) := by
  rw [← map_smul, algebraMap_smul, tmul_smul]

theorem exists_lift {E' : Type} [AddCommGroup E'] [Module ℤ_[p] E'] (a : (A ⧸ I) ⊗[ℤ_[p]] E →ₗ[A] Y)
    (b : (A ⧸ I) ⊗[ℤ_[p]] E' →ₗ[A] Y) (k : ℕ) (inj : ∀ x : E', b (1 ⊗ₜ x) = 0 → (p : ℤ_[p]) ^ k • x = 0)
    (ex : ∀ x : E, ∃ y : E', b (1 ⊗ₜ y) = (p : A) ^ k • a (1 ⊗ₜ x)) :
    ∃ φ : E →ₗ[ℤ_[p]] E', ∀ t, b (AlgebraTensorModule.lTensor A (A ⧸ I) φ t) = (p : A) ^ (k + k) • a t := by
  choose s hs using ex
  have key : ∀ x y : E', b (1 ⊗ₜ x) = b (1 ⊗ₜ y) → (p : ℤ_[p]) ^ k • x = (p : ℤ_[p]) ^ k • y := fun x y h => by
    rw [← sub_eq_zero, ← smul_sub]
    exact inj _ (by rw [tmul_sub, map_sub, h, sub_self])
  let φ : E →ₗ[ℤ_[p]] E' :=
    { toFun x := (p : ℤ_[p]) ^ k • s x
      map_add' x y := by
        rw [← smul_add]
        exact key _ _ (by rw [hs, tmul_add, tmul_add, map_add, map_add, hs, hs, smul_add])
      map_smul' c x := by
        rw [RingHom.id_apply, smul_comm c]
        exact key _ _ (by rw [hs, one_smul', one_smul', hs, smul_comm]) }
  have : b ∘ₗ AlgebraTensorModule.lTensor A (A ⧸ I) φ = (p : A) ^ (k + k) • a := ext_one fun x => by
    change b (1 ⊗ₜ ((p : ℤ_[p]) ^ k • s x)) = (p : A) ^ (k + k) • a (1 ⊗ₜ x)
    rw [one_smul', hs, map_pow, map_natCast, pow_add, mul_smul]
  exact ⟨φ, fun t => LinearMap.congr_fun this t⟩

end

section

variable {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} {j : ℤ} {e e' : ℕ} {E E' : ModuleCat.{0} ℤ_[p]}
  {a : (A ⧸ S.I) ⊗[ℤ_[p]] E →ₗ[A] M.X} {b : (A ⧸ S.I) ⊗[ℤ_[p]] E' →ₗ[A] N.X} {F : M.Hom N} {φ : E →ₗ[ℤ_[p]] E'}

theorem tw_ker (T : S.AxTate) (hm : ∃ m : ℕ, ∀ x : E, (p : ℤ_[p]) ^ m • x = 0) (ha : IsoUp p e a) (hb : IsoUp p e' b)
    (hg : ∀ g x, M.act g (a (1 ⊗ₜ x)) = S.c g j • a (1 ⊗ₜ x))
    (h : ∀ t, b (AlgebraTensorModule.lTensor A (A ⧸ S.I) φ t) = F.f (a t)) : (semilinearOperatorModuleKer F).IsHodgeTateTwistUpTo j (e' + e) := by
  have := flat T
  let ι := AlgebraTensorModule.lTensor A (A ⧸ S.I) (LinearMap.ker φ).subtype
  have inj : Function.Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := A ⧸ S.I) _ (LinearMap.ker φ).subtype_injective
  have ex : Function.Exact ι (AlgebraTensorModule.lTensor A (A ⧸ S.I) φ) :=
    Module.Flat.lTensor_exact (A ⧸ S.I) (LinearMap.exact_subtype_ker_map φ)
  let c : (A ⧸ S.I) ⊗[ℤ_[p]] (LinearMap.ker φ) →ₗ[A] LinearMap.ker F.f := (a ∘ₗ ι).codRestrict _ fun t => by
    change F.f (a (ι t)) = 0
    rw [← h, ex.apply_apply_eq_zero, map_zero]
  have hi : InjUp p (e' + e) c := fun t ht => by
    have h1 := ha.1 (ι t) (congrArg Subtype.val ht)
    apply inj
    rw [map_smul, map_zero, pow_add, mul_smul, h1, smul_zero]
  have hs : SurjUp p (e' + e) c := fun y => by
    obtain ⟨s, hs⟩ := ha.2 y.1
    have h1 := hb.1 _ ((h s).trans (by rw [hs, map_smul, LinearMap.mem_ker.1 y.2, smul_zero]))
    rw [← map_smul] at h1
    obtain ⟨t, ht⟩ := (ex _).1 h1
    refine ⟨t, Subtype.ext ?_⟩
    change a (ι t) = (p : A) ^ (e' + e) • y.1
    rw [ht, map_smul, hs, pow_add, mul_smul]
  obtain ⟨m, hm⟩ := hm
  exact ⟨ModuleCat.of _ (LinearMap.ker φ), c, ⟨m, fun x => Subtype.ext (hm x.1)⟩, ⟨hi, hs⟩, fun g x => Subtype.ext (hg g x.1)⟩

theorem twist_cokernelModule (hm : ∃ m : ℕ, ∀ x : E', (p : ℤ_[p]) ^ m • x = 0) (ha : IsoUp p e a) (hb : IsoUp p e' b)
    (hg : ∀ g x, N.act g (b (1 ⊗ₜ x)) = S.c g j • b (1 ⊗ₜ x))
    (h : ∀ t, b (AlgebraTensorModule.lTensor A (A ⧸ S.I) φ t) = F.f (a t)) : (cokernelModule F).IsHodgeTateTwistUpTo j (e' + e) := by
  let q := AlgebraTensorModule.lTensor A (A ⧸ S.I) (LinearMap.range φ).mkQ
  have sur : Function.Surjective q := LinearMap.lTensor_surjective (A ⧸ S.I) (LinearMap.range φ).mkQ_surjective
  have ex : Function.Exact (AlgebraTensorModule.lTensor A (A ⧸ S.I) φ) q :=
    lTensor_exact (A ⧸ S.I) (LinearMap.exact_map_mkQ_range φ) (LinearMap.range φ).mkQ_surjective
  obtain ⟨c, hc⟩ : ∃ c : (A ⧸ S.I) ⊗[ℤ_[p]] (E' ⧸ LinearMap.range φ) →ₗ[A] N.X ⧸ LinearMap.range F.f,
      ∀ s, c (q s) = (LinearMap.range F.f).mkQ (b s) := by
    refine ⟨(LinearMap.ker q).liftQ ((LinearMap.range F.f).mkQ ∘ₗ b) (fun s hs => ?_) ∘ₗ
      (q.quotKerEquivOfSurjective sur).symm.toLinearMap, fun s => ?_⟩
    · obtain ⟨r, rfl⟩ := (ex s).1 hs
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, (h r).symm⟩
    · rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]
      rfl
  have hi : InjUp p (e' + e) c := fun t ht => by
    obtain ⟨s, rfl⟩ := sur t
    rw [hc] at ht
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 ht
    obtain ⟨r, hr⟩ := ha.2 y
    have h1 := hb.1 ((p : A) ^ e • s - AlgebraTensorModule.lTensor A (A ⧸ S.I) φ r)
      (by rw [map_sub, h, hr, map_smul, map_smul, hy, sub_self])
    have h2 := congrArg q h1
    rwa [map_smul, map_sub, ex.apply_apply_eq_zero, sub_zero, map_smul, map_zero, ← mul_smul, ← pow_add] at h2
  have hs : SurjUp p (e' + e) c := fun y => by
    obtain ⟨y, rfl⟩ := (LinearMap.range F.f).mkQ_surjective y
    obtain ⟨s, hs⟩ := hb.2 ((p : A) ^ e • y)
    exact ⟨q s, by rw [hc, hs, map_smul, map_smul, pow_add, mul_smul]⟩
  obtain ⟨m, hm⟩ := hm
  refine ⟨ModuleCat.of _ (E' ⧸ LinearMap.range φ), c, ⟨m, fun x => ?_⟩, ⟨hi, hs⟩, fun g x => ?_⟩
  · obtain ⟨x, rfl⟩ := (LinearMap.range φ).mkQ_surjective x
    rw [← map_smul, hm, map_zero]
  · obtain ⟨x, rfl⟩ := (LinearMap.range φ).mkQ_surjective x
    have h1 : c (1 ⊗ₜ (LinearMap.range φ).mkQ x) = (LinearMap.range F.f).mkQ (b (1 ⊗ₜ x)) := hc (1 ⊗ₜ x)
    have h2 := congrArg (LinearMap.range F.f).mkQ (hg g x)
    rw [map_smul, ← h1] at h2
    exact (congrArg ((cokernelModule F).act g) h1).trans h2

end

variable {j j' : ℤ} {M : ℕ → SemilinearOperatorModule.{u} S} {N : ℕ → SemilinearOperatorModule.{v} S}

theorem same (T : S.AxTate) (hM : HasTwist j M) (hN : HasTwist j N) (f : ∀ n, (M n).Hom (N n)) :
    ∃ k, (HasTwist j fun n => semilinearOperatorModuleKer (scale k (f n))) ∧ HasTwist j fun n => cokernelModule (scale k (f n)) := by
  obtain ⟨e, hM⟩ := hM
  obtain ⟨e', hN⟩ := hN
  obtain ⟨k, hk⟩ := exists_of_eigen.{v} T e'
  have key : ∀ n, (semilinearOperatorModuleKer (scale (k + k) (f n))).IsHodgeTateTwistUpTo j (e' + e) ∧ (cokernelModule (scale (k + k) (f n))).IsHodgeTateTwistUpTo j (e' + e) := fun n => by
    obtain ⟨E, a, hm, ha, hg⟩ := hM n
    obtain ⟨E', b, hm', hb, hg'⟩ := hN n
    obtain ⟨h1, h2⟩ := hk j (N n) E' b hm' hb hg'
    obtain ⟨φ, hφ⟩ := exists_lift ((f n).f ∘ₗ a) b k h1 fun x => h2 _ fun g => by
      rw [LinearMap.comp_apply, ← (f n).comm, hg, map_smul]
    exact ⟨tw_ker T hm ha hb hg hφ, twist_cokernelModule hm' ha hb hg' hφ⟩
  exact ⟨k + k, ⟨_, fun n => (key n).1⟩, ⟨_, fun n => (key n).2⟩⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Kernel
