import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.KernelCokernelTwist
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.SpectralSequencePages

noncomputable section

universe u v w

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime] {Γ A : Type} [CommRing A] [Algebra ℤ_[p] A] {S : Setting p Γ A}

namespace Spectral

section mv

variable {ι : Type} [Fintype ι] {M : SemilinearOperatorModule.{u} S} {N : SemilinearOperatorModule.{u} S}

theorem map_mv (f : M.Hom N) (ψ : Matrix ι ι ℤ_[p]) (x : ι → M.X) (a : ι) : f.f (mv A ψ x a) = mv A ψ (fun b => f.f (x b)) a := by
  simp only [mv, map_sum, map_smul]

theorem act_mv (g : Γ) (ψ : Matrix ι ι ℤ_[p]) (x : ι → M.X) (a : ι) : M.act g (mv A ψ x a) = mv A ψ (fun b => M.act g (x b)) a := by
  simp only [mv, map_sum, LinearMap.map_smulₛₗ, S.sigma_algebraMap₂]

theorem mv_mul (φ ψ : Matrix ι ι ℤ_[p]) (x : ι → M.X) (a : ι) : mv A (φ * ψ) x a = mv A φ (mv A ψ x) a := by
  simp only [mv, Matrix.mul_apply, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem mv_smul (c : A) (ψ : Matrix ι ι ℤ_[p]) (x : ι → M.X) (a : ι) : mv A ψ (fun b => c • x b) a = c • mv A ψ x a := by
  simp only [mv, Finset.smul_sum, smul_comm c]

end mv

theorem extension {L M N : ℕ → SemilinearOperatorModule.{u} S} {s : Finset ℤ} {j : ℤ} (hj : j ∉ s) (hL : HasWeights s L) (hN : HasWeights {j} N)
    (i : ∀ n, (L n).Hom (M n)) (π : ∀ n, (M n).Hom (N n)) (inj : ∀ n, Function.Injective (i n).f)
    (ex : ∀ n y, (π n).f y = 0 → ∃ x, (i n).f x = y) : HasWeights (insert j s) M := by
  obtain ⟨e, hL⟩ := hL
  obtain ⟨e', hN⟩ := hN
  refine ⟨e + e', fun n ι _ _ γ ψ x hγ hψ hx a => ?_⟩
  have h₁ := hN n ι γ ψ (fun b => (π n).f (x b)) hγ hψ
    ⟨fun h hh b => by rw [← (π n).comm, hx.1 h hh], fun b => by rw [← (π n).comm, hx.2, map_mv]⟩
  have hc : Polynomial.aeval ψ (S.poly γ {j}) * ψ = ψ * Polynomial.aeval ψ (S.poly γ {j}) := by
    have := congrArg (Polynomial.aeval ψ) (mul_comm (S.poly γ {j}) Polynomial.X)
    rwa [map_mul, map_mul, Polynomial.aeval_X] at this
  have hp : S.poly γ (insert j s) = S.poly γ s * S.poly γ {j} := by
    rw [Setting.poly, Finset.prod_insert hj, mul_comm, Setting.poly, Setting.poly, Finset.prod_singleton]
  rw [hp, map_mul, mv_mul]
  generalize Polynomial.aeval ψ (S.poly γ {j}) = P at h₁ hc
  choose l hl using fun b => ex n ((p : A) ^ e' • mv A P x b) (by rw [map_smul, map_mv]; exact h₁ b)
  have h₂ := hL n ι γ ψ l hγ hψ
    ⟨fun h hh b => inj n (by
      rw [(i n).comm, hl, LinearMap.map_smulₛₗ, map_pow, map_natCast, act_mv, funext (hx.1 h hh)]),
    fun b => inj n (by
      rw [(i n).comm, hl, LinearMap.map_smulₛₗ, map_pow, map_natCast, act_mv, funext hx.2, map_mv, funext hl, mv_smul, ← mv_mul,
        ← mv_mul, hc])⟩ a
  have h₃ := congrArg (i n).f h₂
  rwa [map_smul, map_mv, funext hl, mv_smul, map_zero, smul_smul, ← pow_add] at h₃

theorem image (T : S.AxTate) {K : ℕ → Cx.{u} S} (F : ∀ n, ℕ → (K n).Sub) (le : ∀ n s m, (F n (s + 1)).W m ≤ (F n s).W m)
    (tw : ∀ s m : ℕ, HasTwist ((s : ℤ) - m) fun n => Cx.QuotientComplexCohomology (F n s) (F n (s + 1)) m) {i k : ℕ} (last : ∀ n, (F n (i + k)).W i = ⊥)
    (c : ℕ) : ∀ s : ℕ, s + c = i + k → HasWeights (Finset.Ico ((s : ℤ) - i) k) fun n => Q (F n s) (K n).bot (K n).bot (F n 0) i := by
  induction c with
  | zero =>
    intro s hs
    obtain rfl : s = i + k := hs
    refine ⟨0, fun n ι _ _ γ ψ x _ _ _ a => ?_⟩
    generalize mv (p := p) A _ x a = y
    rw [pow_zero, one_smul]
    obtain ⟨z, hz, rfl⟩ := cls_surj y
    exact cls_eq_zero.2 (Submodule.mem_sup_left ((last n).le hz.1))
  | succ c ih =>
    intro s hs
    have e : Finset.Ico ((s : ℤ) - i) k = insert ((s : ℤ) - i) (Finset.Ico (((s + 1 : ℕ) : ℤ) - i) k) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [e]
    refine extension (by rw [Finset.mem_Ico]; omega) (ih (s + 1) (by omega)) ((hasTwist_pages T F le tw s 0 s i (by omega)).2.hasWeights T)
      (fun n => incl i (le n s) (fun _ => le_rfl) (fun _ => le_rfl) fun _ => le_rfl)
      (fun n => incl i (fun _ => le_rfl) (fun _ => bot_le) (fun _ => bot_le) fun _ => le_rfl)
      (fun n => (injective_iff_map_eq_zero _).2 fun y hy => ?_) fun n y hy => ?_
    all_goals obtain ⟨x, hx, rfl⟩ := cls_surj y
    · exact cls_eq_zero.2 (cls_eq_zero.1 hy)
    · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (cls_eq_zero.1 hy)
      obtain rfl : a + b = x := e
      refine ⟨cls a ⟨ha, ?_⟩, cls_eq.2 (Submodule.mem_sup_right ?_)⟩
      · have h : ((K n).d i).f (a + b) ∈ (K n).bot.W _ := hx.2
        rwa [map_add, d_bd _ i b hb, add_zero] at h
      · change a - (a + b) ∈ _
        rw [sub_add_cancel_left]
        exact neg_mem hb

end Spectral

theorem hasWeights_of_filtered (T : S.AxTate) (K : ℕ → Cx.{u} S) (F : ∀ n, ℕ → (K n).Sub) (zero : ∀ n m, (F n 0).W m = ⊤)
    (le : ∀ n s m, (F n (s + 1)).W m ≤ (F n s).W m)
    (tw : ∀ s m : ℕ, HasTwist ((s : ℤ) - m) fun n => Cx.QuotientComplexCohomology (F n s) (F n (s + 1)) m) {i k : ℕ} (last : ∀ n, (F n (i + k)).W i = ⊥) :
    HasWeights (Finset.Ico (-i : ℤ) k) fun n => (K n).H i := by
  have h := Spectral.image T F le tw last (i + k) 0 (zero_add _)
  rw [Nat.cast_zero, zero_sub] at h
  change HasWeights _ fun n => Spectral.Q (K n).top (K n).bot (K n).bot (K n).top i
  refine h.comap (fun n => Spectral.incl (U := (K n).top) (Y := (K n).top) i (fun m => (zero n m).ge) (fun _ => le_rfl) (fun _ => le_rfl)
    fun m => (zero n m).ge) ⟨0, fun n y hy => ?_⟩
  rw [pow_zero, one_smul]
  obtain ⟨x, hx, rfl⟩ := Spectral.cls_surj y
  exact Spectral.cls_eq_zero.2 (sup_le_sup_left (Spectral.bd_mono (U := (K n).top) (fun _ => le_top) i) _ (Spectral.cls_eq_zero.1 hy))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
