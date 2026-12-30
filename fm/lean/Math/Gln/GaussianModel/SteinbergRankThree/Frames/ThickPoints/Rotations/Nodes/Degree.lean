import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main

namespace SteinbergRankThree.Rotations
open Half Lam
open scoped NNReal

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {𝕜 𝕜' : Coef} {m n : ℕ} {f g : P → Cl} {ι : Type*} {S : Finset ι}

structure Grows (𝕜 : Coef) (n : ℕ) (f : P → Cl) : Prop where
  isFn : IsFn 𝕜 f
  le {R z} : z ∈ region P R → ‖f z‖₊ ≤ ℓ ^ (n * (R + 1))

theorem exists_grows (h : IsFn 𝕜 f) : ∃ n, Grows 𝕜 n f := h.exists_bound.imp fun _ k => ⟨h, k _ _⟩

namespace Grows

theorem mono (h : Grows 𝕜 m f) (k : 𝕜 ≤ 𝕜') (l : m ≤ n) : Grows 𝕜' n f :=
  ⟨h.isFn.mono k, fun r => (h.le r).trans (pow_le_pow_right₀ one_lt_ell.le (by gcongr))⟩

theorem const {c : Cl} (h : c ∈ 𝕜) (l : ‖c‖₊ ≤ ℓ ^ n) : Grows 𝕜 n fun _ : P => c :=
  ⟨isFn_const h, fun _ => l.trans (pow_le_pow_right₀ one_lt_ell.le (Nat.le_mul_of_pos_right _ (by omega)))⟩

theorem natCast (a : ℕ) : Grows 𝕜 0 fun _ : P => a := const (natCast_mem ..) (by simpa using IsUltrametricDist.nnnorm_natCast_le_one Cl a)

theorem mul (a : Grows 𝕜 m f) (b : Grows 𝕜 n g) : Grows 𝕜 (m + n) fun z => f z * g z :=
  ⟨a.isFn.mul b.isFn, fun r => by grw [nnnorm_mul, a.le r, b.le r, add_mul, pow_add]⟩

theorem pow (a : Grows 𝕜 m f) (n) : Grows 𝕜 (m * n) fun z => f z ^ n :=
  ⟨a.isFn.pow n, fun r => by grw [nnnorm_pow, a.le r, ← pow_mul, mul_right_comm]⟩

theorem sum {f : ι → P → Cl} (h : ∀ a ∈ S, Grows 𝕜 n (f a)) : Grows 𝕜 n fun z => ∑ a ∈ S, f a z :=
  ⟨.sum fun a m => (h a m).isFn, fun r => IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a m => (h a m).le r⟩

theorem prod {f : ι → P → Cl} {n : ι → ℕ} (h : ∀ a ∈ S, Grows 𝕜 (n a) (f a)) : Grows 𝕜 (∑ a ∈ S, n a) fun z => ∏ a ∈ S, f a z :=
  ⟨.prod fun a m => (h a m).isFn, fun r => by
    rw [nnnorm_prod, Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_le_prod fun a m => (h a m).le r⟩

end Grows

theorem exists_grows_monomialAt {x y : P → Q} (a : IsFn 𝕜 x) (b : IsFn 𝕜 y) :
    ∃ c, ∀ d : Var Q →₀ ℕ, Grows 𝕜 (c * d.degree) fun z => monomialAt (x z) d (y z) := by
  choose c h using fun j => exists_grows (((isFn_coord j).comp b).sub ((isFn_coord j).comp a))
  refine ⟨Finset.univ.sup c, fun d => ?_⟩
  rw [Finsupp.degree_eq_sum, Finset.mul_sum]
  exact .prod fun j m => ((h j).mono le_rfl (Finset.le_sup m)).pow _

end SteinbergRankThree.Rotations
