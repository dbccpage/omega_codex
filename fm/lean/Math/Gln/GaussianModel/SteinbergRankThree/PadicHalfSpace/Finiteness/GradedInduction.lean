import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.NoetherReesTheorem

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Set Filter
open Submodule (span)
open Rees

variable [Datum] {P : Type} [Leaf P] {𝕜 : Coef} {Y Y' : Set P} {A : Subalgebra 𝕜.int (P → Cl)} {𝓡 : Finset (P → ℝ≥0)} {s : Finset (P → Cl)}
  {H ρ σ ω : P → ℝ≥0} {f g u : P → Cl} {β κ : Type} [Finite κ]

namespace Rees

theorem mem_sup {L : Submodule 𝕜.int (P → Cl)} {ε} (a : u ∈ Sec 𝕜 Y fun _ => ε) (b : f ∈ Sec 𝕜 Y ρ) (m : (1 - u) * f ∈ L) : f ∈ L ⊔ Sec 𝕜 Y (ε • ρ) :=
  Submodule.mem_sup.2 ⟨_, m, _, mul_mem_Sec a b, by ring⟩

variable (𝕜) in
def tame (H : P → ℝ≥0) (Y : Set P) (ρ : P → ℝ≥0) : Submodule 𝕜.int (P → Cl) where
  carrier := {f | ∀ᶠ n : ℕ in atTop, f ∈ Sec 𝕜 Y (H ^ n * ρ)}
  zero_mem' := .of_forall fun _ => zero_mem _
  add_mem' a b := (a.and b).mono fun _ h => add_mem h.1 h.2
  smul_mem' c _ a := a.mono fun _ => Submodule.smul_mem _ c

theorem mem_tame (l : 1 ≤ H) {n : ℕ} (h : f ∈ Sec 𝕜 Y (H ^ n * ρ)) : f ∈ tame 𝕜 H Y ρ := (eventually_ge_atTop n).mono fun _ k =>
  Sec_mono .rfl (fun z _ => mul_le_mul_left (pow_le_pow_right' (l z) k) _) h

theorem mul_mem_tame (l : 1 ≤ H) (a : f ∈ tame 𝕜 H univ 1) (b : g ∈ tame 𝕜 H Y ρ) : f * g ∈ tame 𝕜 H Y ρ :=
  let ⟨n, a, b⟩ := (Eventually.and a b).exists
  mem_tame l (n := n + n) (Sec_mono .rfl (fun z _ => by simp [pow_add, mul_assoc]) (mul_mem_Sec (Sec_mono (subset_univ _) (fun _ _ => le_rfl) a) b))

theorem _root_.SteinbergRankThree.Half.IsFn.tame (h : IsFn 𝕜 f) : f ∈ tame 𝕜 (fun z => ℓ * height z) univ 1 := by
  have l : 1 ≤ fun z : P => ℓ * height z := fun z => one_le_mul one_lt_ell.le (one_le_height z)
  have k {g} (m : g ∈ generators P) := mem_tame (𝕜 := 𝕜) (Y := univ) (ρ := 1) l (n := 1)
    ⟨isFn_of_mem m, fun z _ => by simpa using le_mul_of_one_le_of_le one_lt_ell.le (le_height m z)⟩
  induction h using IsFn.induction with
  | const c m =>
    obtain ⟨n, b⟩ := pow_unbounded_of_one_lt ‖c‖₊ one_lt_ell
    exact mem_tame l (n := n) ⟨isFn_const m, fun z _ => by simpa using b.le.trans (pow_le_pow_left' (le_mul_of_one_le_right' (one_le_height z)) n)⟩
  | coord i => exact k (.inl ⟨i, rfl⟩)
  | wall a m => exact k (.inr ⟨a, m, rfl⟩)
  | add f g _ _ a b => exact add_mem a b
  | mul f g _ _ a b => exact mul_mem_tame l a b

end Rees

namespace IsModel

theorem induction_pi (M : IsModel Y A) (l : Y ⊆ Y') (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y' ρ) (k : ∀ g ∈ s, IsFn 𝕜 g) (e : EqOn (maxNorm s) ω Y) (C : ℝ≥0)
    (X : (P → ℝ≥0) → ℕ → (κ → P → Cl) → Prop) (b : ∀ σ n f, X σ n f → ∀ S, f S ∈ Sec 𝕜 Y (C • (σ * ω ^ n))) {F : Filter β}
    {Z : β → (P → ℝ≥0) → ℕ → (κ → P → Cl) → Prop} (ev : ∀ σ n f, X σ n f → ∀ᶠ N in F, Z N σ n f) :
    ∀ᶠ N in F, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ n f, X σ n f → ∀ L : AddSubmonoid (κ → P → Cl),
      (∀ τ j g, Z N τ j g → ∀ ρ m, σ = ρ * τ → n = m + j → ∀ a ∈ A, ∀ c ∈ Sec 𝕜 Y' ρ, ∀ q ∈ span 𝕜.int (s : Set (P → Cl)) ^ m, (a * c * q) • g ∈ L) →
      ∀ ε > 0, ∃ u ∈ A, u ∈ Sec 𝕜 Y (fun _ => ε) ∧ (1 - u) • f ∈ L := by
  choose t fn E using fun ρ : 𝓡 => h ρ ρ.2
  obtain ⟨T, H⟩ := M.noetherian (J := Option 𝓡) (s := (·.elim s t)) (Option.rec k fn)
    (α := {x : (𝓡 → ℕ) × ℕ × _ // X (∏ ρ : 𝓡, ρ.1 ^ x.1 ρ) x.2.1 x.2.2}) (fun x j => j.elim x.1.2.1 x.1.1) (·.1.2.2) C fun x S =>
      Sec_mono .rfl (fun z m => by simp [e m, E _ (l m), mul_comm]) (b _ _ _ x.2 S)
  filter_upwards [T.eventually_all.2 fun x _ => ev _ _ _ x.2] with N ev σ m n f x L gen ε p
  obtain ⟨i, rfl⟩ := Submonoid.mem_closure_finset'.1 m
  obtain ⟨u, a, r, sub, c, e, H⟩ := H ⟨(i, n, f), x⟩
  obtain ⟨j, p⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ one_lt_ell)
  have w := mul_mem (natCast_mem A ℓ) a
  refine ⟨_, pow_mem w j, ⟨(M.le (pow_mem w j)).1, fun z m => le_trans ?_ p.le⟩, ?_⟩
  · simpa using pow_le_pow_left' (mul_le_of_le_one_right' ((M.le a).2 z m) (a := (ℓ : ℝ≥0)⁻¹)) j
  obtain ⟨v, w, o⟩ : ∃ v ∈ A, v * (1 - ℓ * u) = 1 - (ℓ * u) ^ j := ⟨_, sum_mem fun i _ => pow_mem w i, geom_sum_mul_neg (ℓ * u) j⟩
  convert L.sum_mem (t := r) (f := fun b => (v * c b) • b.1.2.2) fun b m => ?_ using 1
  · funext S; simp only [← o, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.sum_apply, ← Finset.mul_sum, ← e S]
  obtain ⟨d, e, H⟩ := H b m
  have gen := gen _ _ _ (ev b (sub m)) (∏ ρ : 𝓡, ρ.1 ^ d ρ) (d none)
    (by simp only [← Finset.prod_mul_distrib, ← pow_add]; exact Finset.prod_congr rfl fun ρ _ => congrArg _ (congrFun e (some ρ))) (congrFun e none)
  rw [ideal, Fintype.prod_option] at H
  refine Submodule.mul_induction_on H (fun a m y H => ?_) fun x y a b => by simpa only [mul_add, add_smul] using add_mem a b
  refine Submodule.mul_induction_on H (fun q Q c H => ?_) fun x y a b => by simpa only [mul_add, add_smul] using add_mem a b
  rw [show v * (a * (q * c)) = v * a * c * q by ring]
  have l (ρ : 𝓡) := pow_le_Sec ((span_le_Sec (fn ρ)).trans (Sec_congr (E ρ)).le) (d ρ)
  dsimp only [Option.elim] at H Q
  exact gen _ (mul_mem w m) c (prod_le_Sec l H) q Q

theorem induction (M : IsModel Y A) (l : Y ⊆ Y') (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y' ρ) (k : ∀ g ∈ s, IsFn 𝕜 g) (e : EqOn (maxNorm s) ω Y) (C : ℝ≥0)
    (X : (P → ℝ≥0) → ℕ → (P → Cl) → Prop) (b : ∀ σ n f, X σ n f → f ∈ Sec 𝕜 Y (C • (σ * ω ^ n))) (F : Filter β)
    (Z : β → (P → ℝ≥0) → ℕ → (P → Cl) → Prop) (ev : ∀ σ n f, X σ n f → ∀ᶠ N in F, Z N σ n f) :
    ∀ᶠ N in F, ∀ σ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ n f, X σ n f → ∀ ε > 0, ∀ L : Submodule 𝕜.int (P → Cl),
      (∀ τ j g, Z N τ j g → ∀ ρ m, σ = ρ * τ → n = m + j → ∀ a ∈ A, ∀ c ∈ Sec 𝕜 Y' ρ, ∀ q ∈ span 𝕜.int (s : Set (P → Cl)) ^ m, q * (a * (c * g)) ∈ L) →
      ∃ u ∈ A, u ∈ Sec 𝕜 Y (fun _ => ε) ∧ (1 - u) * f ∈ L :=
  (M.induction_pi l h k e C (fun σ n f => X σ n (f ())) (fun _ _ _ x _ => b _ _ _ x) fun σ n f => ev σ n (f ())).mono fun N H σ m n f x ε p L gen =>
    H σ m n (fun _ => f) x (L.toAddSubmonoid.comap (Pi.evalAddMonoidHom _ ())) (fun τ j g z ρ m x y a i c o q Q =>
      show a * c * q * g () ∈ L by convert gen τ j _ z ρ m x y a i c o q Q using 1; ring) ε p

theorem dense (M : IsModel Y A) (l : 1 ≤ H) (T : ∀ a ∈ A, a ∈ tame 𝕜 H univ 1) (k : ∀ g ∈ s, IsFn 𝕜 g) (h : f ∈ Sec 𝕜 Y (maxNorm s)) {ε} (p : 0 < ε) :
    ∃ u ∈ Sec 𝕜 Y fun _ => ε, (1 - u) * f ∈ tame 𝕜 H univ (maxNorm s) := by
  obtain ⟨N, I⟩ := (M.induction (𝓡 := ∅) (subset_univ Y) (by simp) k (eqOn_refl ..) 1 (fun σ n g => σ = 1 ∧ g = f ^ n)
    (by rintro _ n _ ⟨rfl, rfl⟩; simpa using pow_mem_Sec h n) atTop (fun N σ n g => n ≤ N ∧ σ = 1 ∧ g = f ^ n)
    fun _ n _ x => (eventually_ge_atTop n).mono fun _ l => ⟨l, x⟩).exists
  obtain ⟨u, a, b, I⟩ := I 1 (one_mem _) (N + 1) _ ⟨rfl, rfl⟩ ε p (tame 𝕜 H {z | maxNorm s z < ‖f z‖₊} fun z => maxNorm s z * ‖f z‖₊ ^ N) <| by
    rintro _ j _ ⟨o, rfl, rfl⟩ ρ m x y a i c C q Q
    obtain rfl := x.trans (mul_one _)
    obtain ⟨d, rfl⟩ := exists_add_of_le o
    obtain rfl : m = d + 1 := by omega
    have Q := pow_le_Sec (span_le_Sec (Y := univ) k) _ Q
    rw [mul_left_comm]; refine mul_mem_tame l (T a i) (mem_tame l (n := 0) ⟨Q.1.mul (C.1.mul (h.1.pow j)), fun z (m : maxNorm s z < ‖f z‖₊) => ?_⟩)
    have := m.le
    simp only [Pi.mul_apply, nnnorm_mul]; grw [Q.2 z trivial, C.2 z trivial]
    simp only [Pi.pow_apply, Pi.one_apply, pow_zero, one_mul, nnnorm_pow]; rw [add_comm j, pow_add _ d j, pow_succ', mul_assoc]; gcongr
  refine ⟨u, b, (Eventually.and I (T _ (sub_mem A.one_mem a))).mono fun n ⟨I, T⟩ => ⟨T.1.mul h.1, fun z _ => ?_⟩⟩
  obtain m | m := le_or_gt ‖f z‖₊ (maxNorm s z)
  · simpa using mul_le_mul' (T.2 z trivial) m
  refine le_of_mul_le_mul_right ?_ (pow_pos m.pos N)
  simpa [pow_succ', mul_assoc] using I.2 z m

end IsModel
end SteinbergRankThree.Half
