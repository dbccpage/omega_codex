import Gln.PCurvature.GrothendieckKatz.StatementFields
import Gln.PCurvature.GrothendieckKatz.Basic.Derivations

noncomputable section

namespace GrothendieckKatz

variable {L : Type} [Field L]

theorem zeroModP_of_eq_zero {c : ℕ → L} (h : ∀ p, p.Prime → c p = 0) : ZeroModP c :=
  ⟨⊥, 0, Subalgebra.fg_bot, fun p _ hp => ⟨0, zero_mem _, by simp [h p hp]⟩⟩

theorem zeroModP_congr {c c' : ℕ → L} (h : ZeroModP c) (e : ∀ p, c p = c' p) : ZeroModP c' :=
  funext e ▸ h

theorem zeroModP_add {c c' : ℕ → L} (h : ZeroModP c) (h' : ZeroModP c') :
    ZeroModP fun p => c p + c' p := by
  obtain ⟨R, a, hR, h⟩ := h
  obtain ⟨R', a', hR', h'⟩ := h'
  refine ⟨R ⊔ R', a + a', hR.sup hR', fun p hle hp => ?_⟩
  obtain ⟨r, hr, e⟩ := h p (by omega) hp
  obtain ⟨r', hr', e'⟩ := h' p (by omega) hp
  exact ⟨r + r', add_mem (Algebra.mem_sup_left hr) (Algebra.mem_sup_right hr'),
    by simp only [e, e', mul_add]⟩

theorem zeroModP_pow_mul {c : ℕ → L} (h : ZeroModP c) (z : L) (m : ℕ → ℕ) :
    ZeroModP fun p => z ^ m p * c p := by
  obtain ⟨R, a, hR, h⟩ := h
  refine ⟨R ⊔ Algebra.adjoin ℤ {z}, a,
    hR.sup (Subalgebra.fg_def.2 ⟨{z}, Set.finite_singleton z, rfl⟩), fun p hle hp => ?_⟩
  obtain ⟨r, hr, e⟩ := h p hle hp
  exact ⟨z ^ m p * r, mul_mem (pow_mem (Algebra.mem_sup_right
    (Algebra.self_mem_adjoin_singleton ℤ z)) _) (Algebra.mem_sup_left hr),
    by simp only [e, mul_left_comm]⟩

theorem zeroModP_mul {c : ℕ → L} (h : ZeroModP c) (z : L) : ZeroModP fun p => z * c p := by
  simpa using zeroModP_pow_mul h z fun _ => 1

variable (L) in
def zeroModP : Submodule L (ℕ → L) where
  carrier := {c | ZeroModP c}
  zero_mem' := zeroModP_of_eq_zero fun _ _ => rfl
  add_mem' := zeroModP_add
  smul_mem' z _ h := zeroModP_mul h z

theorem zeroModP_iff {c : ℕ → L} : ZeroModP c ↔ (zeroModP L).mkQ c = 0 :=
  (Submodule.Quotient.mk_eq_zero (zeroModP L)).symm

theorem zeroModP_sum {ι : Type} [Fintype ι] {c : ι → ℕ → L} (h : ∀ i, ZeroModP (c i)) :
    ZeroModP fun p => ∑ i, c i p :=
  zeroModP_congr (c := ∑ i, c i) ((zeroModP L).sum_mem fun i _ => h i)
    fun p => Finset.sum_apply p _ _

theorem zeroModP_linear {K : Type} [Field K] [Algebra K L] [FiniteDimensional K L]
    (φ : L →ₗ[K] K) {c : ℕ → L} (h : ZeroModP c) : ZeroModP fun p => φ (c p) := by
  obtain ⟨_, a, ⟨s, rfl⟩, h⟩ := h
  obtain ⟨m, ⟨b⟩⟩ : ∃ m, Nonempty (Module.Basis (Fin m) K L) := ⟨_, ⟨Module.finBasis K L⟩⟩
  obtain ⟨R, hR, h1, h2, h3⟩ : ∃ R : Subalgebra ℤ K, R.FG ∧ (∀ i, b.repr 1 i ∈ R) ∧
      (∀ i, φ (b i) ∈ R) ∧ ∀ z ∈ s, ∀ i j, b.repr (z * b j) i ∈ R :=
    ⟨Algebra.adjoin ℤ (Set.range (b.repr 1) ∪ (Set.range (fun i => φ (b i)) ∪
      Set.range fun t : s × Fin m × Fin m => b.repr (t.1.1 * b t.2.2) t.2.1)),
      Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union
        ((Set.finite_range _).union (Set.finite_range _)), rfl⟩,
      fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩),
      fun i => Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩)),
      fun z hz i j => Algebra.subset_adjoin (Or.inr (Or.inr ⟨(⟨z, hz⟩, i, j), rfl⟩))⟩
  have lin : ∀ (ψ : L →ₗ[K] K) (w : L), (∀ i, b.repr w i ∈ R) → (∀ j, ψ (b j) ∈ R) → ψ w ∈ R := by
    intro ψ w hw hψ
    rw [← b.sum_repr w, map_sum]
    exact sum_mem fun j _ => by rw [map_smul]; exact mul_mem (hw j) (hψ j)
  have key : ∀ r ∈ Algebra.adjoin ℤ (s : Set L), ∀ w, (∀ i, b.repr w i ∈ R) →
      ∀ i, b.repr (r * w) i ∈ R := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem z hz => exact fun w hw i => lin (b.coord i ∘ₗ LinearMap.mulLeft K z) w hw (h3 z hz i)
    | algebraMap r =>
      intro w hw i
      rw [eq_intCast, ← zsmul_eq_mul, map_zsmul]
      exact zsmul_mem (hw i) r
    | add y z _ _ hy hz =>
      intro w hw i
      rw [add_mul, map_add]
      exact add_mem (hy w hw i) (hz w hw i)
    | mul y z _ _ hy hz =>
      intro w hw
      rw [mul_assoc]
      exact hy _ (hz w hw)
  refine ⟨R, a, hR, fun p hle hp => ?_⟩
  obtain ⟨r, hr, e⟩ := h p hle hp
  refine ⟨φ r, lin φ r (by simpa using key r hr 1 h1) h2, ?_⟩
  change φ (c p) = _
  rw [e, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

section Leibniz
variable {V : Type} [AddCommGroup V] [Module L V] {D : L → L} {θ : V →+ V}
  (hθ : ∀ f v, θ (f • v) = D f • v + f • θ v)
include hθ

theorem iterate_smul (f : L) (v : V) (n : ℕ) : (⇑θ)^[n] (f • v) =
    ∑ i ∈ Finset.range (n + 1), n.choose i • (D^[i] f • (⇑θ)^[n - i] v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Eq.trans ?_ (Finset.sum_choose_succ_nsmul (fun i j => D^[i] f • (⇑θ)^[j] v) n).symm
    rw [Function.iterate_succ_apply', ih, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e : n + 1 - i = n - i + 1 := by have := Finset.mem_range.1 hi; omega
    rw [e, map_nsmul, hθ, Function.iterate_succ_apply', Function.iterate_succ_apply', smul_add,
      add_comm]

theorem zeroModP_leibniz (φ : V →ₗ[L] L) {R : Subalgebra ℤ L} (hR : R.FG) {f : L} {v : V}
    (hf : ∀ i, D^[i] f ∈ R) (hv : ∀ i, φ ((⇑θ)^[i] v) ∈ R) :
    ZeroModP fun p => φ ((⇑θ)^[p] (f • v)) - (f * φ ((⇑θ)^[p] v) + φ v * D^[p] f) := by
  refine ⟨R, 0, hR, fun p _ hp => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  refine ⟨∑ i ∈ Finset.range r, (((r + 1).choose (i + 1) / (r + 1) : ℕ) : L) *
    (D^[i + 1] f * φ ((⇑θ)^[r + 1 - (i + 1)] v)),
    sum_mem fun i _ => mul_mem (natCast_mem _ _) (mul_mem (hf _) (hv _)), ?_⟩
  have e : ∀ i ∈ Finset.range r,
      φ ((r + 1).choose (i + 1) • (D^[i + 1] f • (⇑θ)^[r + 1 - (i + 1)] v)) =
      ((r + 1 : ℕ) : L) * ((((r + 1).choose (i + 1) / (r + 1) : ℕ) : L) *
        (D^[i + 1] f * φ ((⇑θ)^[r + 1 - (i + 1)] v))) := by
    intro i hi
    have hd : r + 1 ∣ (r + 1).choose (i + 1) :=
      hp.dvd_choose_self (by omega) (by have := Finset.mem_range.1 hi; omega)
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd, map_nsmul, map_smul, nsmul_eq_mul,
      smul_eq_mul]
  beta_reduce
  rw [iterate_smul hθ, map_sum, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_congr rfl e, ← Finset.mul_sum]
  simp only [Nat.choose_self, Nat.choose_zero_right, one_smul, Nat.sub_self, Nat.sub_zero,
    Function.iterate_zero_apply, map_smul, smul_eq_mul]
  ring

end Leibniz

theorem iterate_of_stable {α : Type} {f : α → α} (P : α → Prop) (h : ∀ z, P z → P (f z)) {z : α}
    (hz : P z) (i : ℕ) : P (f^[i] z) :=
  Set.MapsTo.iterate (s := {z | P z}) h i hz

variable {k : Type} [Field k] [CharZero k] [Algebra k L] {d : ℕ} {x : Fin d → L}

theorem exists_power (hx : IsTranscendenceBasis k x) (D : Derivation k L L) :
    ∃ δ : Derivation k L ((ℕ → L) ⧸ zeroModP L),
      ∀ z, δ z = (zeroModP L).mkQ fun p => (⇑D)^[p] z := by
  obtain ⟨T, hT⟩ : ∃ T : L →ₗ[k] ℕ → L, ∀ z, T z = fun p => (⇑D)^[p] z :=
    ⟨LinearMap.pi fun p => D.toLinearMap ^ p, fun z => funext fun p =>
      Module.End.pow_apply D.toLinearMap p z⟩
  refine ⟨Derivation.mk' ((zeroModP L).mkQ.restrictScalars k ∘ₗ T) fun a b => ?_,
    fun z => congrArg (zeroModP L).mkQ (hT z)⟩
  change (zeroModP L).mkQ (T (a * b)) = a • (zeroModP L).mkQ (T b) + b • (zeroModP L).mkQ (T a)
  rw [hT, hT, hT, ← map_smul, ← map_smul, ← map_add, ← sub_eq_zero, ← map_sub, ← zeroModP_iff]
  obtain ⟨R, hR, hu, hs⟩ := exists_stable hx D (Set.toFinite {a, b})
  exact zeroModP_leibniz (D := D) (θ := D.toLinearMap.toAddMonoidHom)
    (fun f v => (D.leibniz f v).trans (by rw [add_comm]; exact congrArg (· + _) (mul_comm _ _)))
    LinearMap.id hR (f := a) (v := b) (iterate_of_stable (· ∈ R) hs (hu (by simp)))
    (iterate_of_stable (· ∈ R) hs (z := b) (hu (by simp)))

theorem zeroModP_dual (hx : IsTranscendenceBasis k x) {D : Fin d → Derivation k L L}
    (hD : IsDual x D) (i : Fin d) (z : L) : ZeroModP fun p => (⇑(D i))^[p] z := by
  obtain ⟨δ, hδ⟩ := exists_power hx (D i)
  have e : δ = 0 := by
    refine derivation_ext hx fun j => (hδ _).trans
      (zeroModP_iff.1 (zeroModP_of_eq_zero fun p hp => ?_))
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 + 1 := ⟨p - 2, by have := hp.two_le; omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD i j]
    split_ifs <;> simp
  rw [zeroModP_iff, ← hδ, e]
  rfl

end GrothendieckKatz
