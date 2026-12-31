import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs

noncomputable section

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

variable {j : ℤ} {M : ℕ → SemilinearOperatorModule.{u} S} {N : ℕ → SemilinearOperatorModule.{v} S}

namespace Isogeny

theorem act_pow (N : SemilinearOperatorModule.{u} S) (g : Γ) (e : ℕ) (x : N.X) : N.act g ((p : A) ^ e • x) = (p : A) ^ e • N.act g x := by
  rw [map_smulₛₗ, map_pow, map_natCast]

section

variable {M : Type u} {N : Type v} {L : Type w} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup L] [Module A L]

omit [Fact p.Prime] [Algebra ℤ_[p] A] in
theorem isoUp_comp {e e' : ℕ} {f : M →ₗ[A] N} {g : N →ₗ[A] L} (hf : IsoUp p e f) (hg : IsoUp p e' g) :
    IsoUp p (e + e') (g ∘ₗ f) := by
  refine ⟨fun x hx => ?_, fun z => ?_⟩
  · rw [pow_add, mul_smul]
    exact hf.1 _ (by rw [map_smul]; exact hg.1 _ hx)
  · obtain ⟨y, hy⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by rw [LinearMap.comp_apply, hx, map_smul, hy, pow_add, mul_smul]⟩

omit [Fact p.Prime] [Algebra ℤ_[p] A] in
theorem isoUp_mono {e e' : ℕ} {f : M →ₗ[A] N} (hf : IsoUp p e f) (le : e ≤ e') : IsoUp p e' f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' le
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rw [pow_add, mul_smul, hf.1 x hx, smul_zero]
  · obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨(p : A) ^ c • x, by rw [map_smul, hx, pow_add, mul_smul]⟩

theorem map_mv {ι : Type} [Fintype ι] (f : M →ₗ[A] N) (ψ : Matrix ι ι ℤ_[p]) (x : ι → M) (a : ι) :
    f (mv A ψ x a) = mv A ψ (fun b => f (x b)) a := by
  simp only [mv, map_sum, map_smul]

end

theorem c_add (g : Γ) (j a : ℤ) : S.c g (j + a) = S.c g j * S.c g a := by
  simp only [Setting.c, zpow_add, Units.val_mul, map_mul]

theorem tw_map {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} {e e' : ℕ} (h : M.IsHodgeTateTwistUpTo j e) (f : M.Hom N) (iso : IsoUp p e' f.f) :
    N.IsHodgeTateTwistUpTo j (e + e') := by
  obtain ⟨E, φ, hk, hi, hc⟩ := h
  refine ⟨E, f.f ∘ₗ φ, hk, isoUp_comp hi iso, fun g x => ?_⟩
  rw [LinearMap.comp_apply, ← f.comm, hc, map_smul]

theorem tw_pi {ι : Type} [Finite ι] {M : ι → SemilinearOperatorModule.{u} S} {e : ℕ} (h : ∀ i, (M i).IsHodgeTateTwistUpTo j e) : (SemilinearOperatorModule.pi M).IsHodgeTateTwistUpTo j e := by
  classical
  cases nonempty_fintype ι
  choose E φ hk hi hc using h
  choose m hm using hk
  let π := TensorProduct.piRight ℤ_[p] A (A ⧸ S.I) fun i => (E i : Type)
  let F : (∀ i, TensorProduct ℤ_[p] (A ⧸ S.I) (E i)) →ₗ[A] ∀ i, (M i).X := LinearMap.pi fun i => φ i ∘ₗ LinearMap.proj i
  refine ⟨ModuleCat.of ℤ_[p] (∀ i, E i), F ∘ₗ π.toLinearMap, ⟨Finset.univ.sup m, fun x => funext fun i => ?_⟩,
    ⟨fun x hx => ?_, fun y => ?_⟩, fun g x => funext fun i => hc i g (x i)⟩
  · obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Finset.le_sup (f := m) (Finset.mem_univ i))
    change (p : ℤ_[p]) ^ _ • x i = 0
    rw [hc, pow_add, mul_smul, hm, smul_zero]
  · apply π.injective
    rw [map_smul, map_zero]
    exact funext fun i => (hi i).1 _ (congrFun hx i)
  · choose x hx using fun i => (hi i).2 (y i)
    obtain ⟨z, rfl⟩ := π.surjective x
    exact ⟨z, funext hx⟩

end Isogeny

open Isogeny

theorem SemilinearOperatorModule.Hom.exists_inv {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{v} S} (f : M.Hom N) {e : ℕ} (h : IsoUp p e f.f) :
    ∃ r : N.Hom M, (∀ x, r.f (f.f x) = (p : A) ^ (2 * e) • x) ∧ ∀ y, f.f (r.f y) = (p : A) ^ (2 * e) • y := by
  choose s hs using h.2
  have key : ∀ x y, f.f x = (p : A) ^ e • y → (p : A) ^ e • s y = (p : A) ^ e • x := fun x y hx => by
    rw [← sub_eq_zero, ← smul_sub]
    exact h.1 _ (by rw [map_sub, hs, hx, sub_self])
  refine ⟨⟨{ toFun y := (p : A) ^ e • s y
             map_add' y z := ?_
             map_smul' a y := ?_ }, fun g y => ?_⟩, fun x => ?_, fun y => ?_⟩
  · rw [← smul_add]
    exact key _ _ (by rw [map_add, hs, hs, smul_add])
  · rw [RingHom.id_apply, smul_comm a]
    exact key _ _ (by rw [map_smul, hs, smul_comm])
  · change (p : A) ^ e • s _ = M.act g ((p : A) ^ e • s y)
    rw [act_pow]
    exact key _ _ (by rw [f.comm, hs, act_pow])
  · change (p : A) ^ e • s _ = _
    rw [two_mul, pow_add, mul_smul]
    exact key _ _ (map_smul _ _ _)
  · change f.f ((p : A) ^ e • s y) = _
    rw [map_smul, hs, two_mul, pow_add, mul_smul]

theorem HasTwist.map (h : HasTwist j M) (f : ∀ n, (M n).Hom (N n)) (iso : ∃ e, ∀ n, IsoUp p e (f n).f) : HasTwist j N := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', iso⟩ := iso
  exact ⟨e + e', fun n => tw_map (h n) (f n) (iso n)⟩

theorem HasTwist.comap (h : HasTwist j N) (f : ∀ n, (M n).Hom (N n)) (iso : ∃ e, ∀ n, IsoUp p e (f n).f) : HasTwist j M := by
  obtain ⟨e, iso⟩ := iso
  choose r h₁ h₂ using fun n => (f n).exists_inv (iso n)
  exact h.map r ⟨2 * e, fun n => ⟨fun y hy => by rw [← h₂, hy, map_zero], fun x => ⟨_, h₁ n x⟩⟩⟩

theorem HasTwist.of_kill (j : ℤ) (h : ∃ e : ℕ, ∀ n (x : (M n).X), (p : A) ^ e • x = 0) : HasTwist j M := by
  obtain ⟨e, h⟩ := h
  refine ⟨e, fun n => ⟨ModuleCat.of ℤ_[p] PUnit, 0, ⟨0, fun _ => rfl⟩, ⟨fun x _ => Subsingleton.elim _ _, fun y => ⟨0, ?_⟩⟩,
    fun g x => ?_⟩⟩
  · rw [map_zero, h]
  · rw [LinearMap.zero_apply, map_zero, smul_zero]

theorem HasTwist.pi {ι : Type} [Finite ι] {M : ι → ℕ → SemilinearOperatorModule.{u} S} (h : ∀ i, HasTwist j (M i)) :
    HasTwist j fun n => SemilinearOperatorModule.pi fun i => M i n := by
  choose e he using h
  obtain ⟨b, hb⟩ := (Set.finite_range e).bddAbove
  refine ⟨b, fun n => tw_pi fun i => ?_⟩
  obtain ⟨E, φ, hk, hi, hc⟩ := he i n
  exact ⟨E, φ, hk, isoUp_mono hi (hb ⟨i, rfl⟩), hc⟩

theorem HasTwist.twist (h : HasTwist j M) (a : ℤ) : HasTwist (j + a) fun n => (M n).twist a := by
  obtain ⟨e, h⟩ := h
  refine ⟨e, fun n => ?_⟩
  obtain ⟨E, φ, hk, hi, hc⟩ := h n
  refine ⟨E, φ, hk, hi, fun g x => ?_⟩
  change S.c g a • (M n).act g (φ (1 ⊗ₜ x)) = S.c g (j + a) • φ (1 ⊗ₜ x)
  rw [hc, c_add, mul_comm, mul_smul]

theorem HasWeights.comap {s : Finset ℤ} (h : HasWeights s N) (f : ∀ n, (M n).Hom (N n)) (inj : ∃ e, ∀ n, InjUp p e (f n).f) :
    HasWeights s M := by
  obtain ⟨e, h⟩ := h
  obtain ⟨e', inj⟩ := inj
  refine ⟨e' + e, fun n ι _ _ γ ψ x hγ hψ hx a => ?_⟩
  rw [pow_add, mul_smul]
  refine inj n _ ?_
  rw [map_smul, map_mv]
  refine h n ι γ ψ _ hγ hψ ⟨fun g hg b => ?_, fun b => ?_⟩ a
  · rw [← (f n).comm, hx.1 g hg]
  · rw [← (f n).comm, hx.2, map_mv]

theorem isoUp_of_bijective {M : Type u} {N : Type v} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {f : M →ₗ[A] N}
    (h : Function.Bijective f) : IsoUp p 0 f :=
  ⟨fun x hx => by rw [h.1 (hx.trans (map_zero f).symm), smul_zero], fun y => h.2 _⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
