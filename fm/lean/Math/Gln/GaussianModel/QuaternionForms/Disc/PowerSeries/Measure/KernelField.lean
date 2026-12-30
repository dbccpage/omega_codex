import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Main
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.KernelGenerator
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.SquarePart
import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.OneVariable.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function Matrix
open PowerSeries (X C coeff)
open scoped PowerSeries
set_option linter.unusedSectionVars false

variable {F κ : Type} [VField F] [Fintype κ]

namespace SeriesMeasure

variable {L : ConstSubfield F} {K : RIdeal (𝒪 F)⟦X⟧}

variable (L) in
def integralOperators₃ : Subring (𝒪 F) := L.toSubring.comap (𝒪.incl F).toRingHom

theorem inv_mem [DecidableEq κ] {M N : Matrix κ κ (𝒪 F)} (h : M * N = 1) (m : ∀ i j, M i j ∈ integralOperators₃ L) (i j) : N i j ∈ integralOperators₃ L := by
  let φ := (𝒪.incl F).toRingHom.mapMatrix (m := κ)
  obtain ⟨n, x, y, d, d', m, u, e⟩ := (SubAux.IsRat.trans (P := ⟨L.toSubring, L.smul_mem'⟩) (φ M) (φ N) (by rw [← map_mul, h, map_one])
    (by rw [← map_mul, Mx.mul_eq_one_comm h, map_one]) (fun i j => .of_mem (m i j)) i j).exists_sum (Const.incl F).toNHom L.coe_const_mem
  have : d' ∈ L := (Ring.inverse_unit (.mkOfMulEqOne d d' u) ▸ L.inverse_mem m :)
  exact (e ▸ sum_mem fun i _ => mul_mem (mul_mem (L.coe_const_mem _) this) (L.coe_const_mem _) : φ N i j ∈ L)

theorem exists_generator {p : κ → 𝒪 F} {b} (B : IsBasisMod C K p b) (m : ∀ i, p i ∈ integralOperators₃ L) (o : ∀ i, B.rem 1 i ∈ integralOperators₃ L)
    (x : ∀ i j, B.matrix X i j ∈ integralOperators₃ L) : ∃ f, img f = K ∧ ∀ m, coeff m f ∈ integralOperators₃ L := by
  classical
  obtain ⟨γ, h⟩ := DiscSeries.exists_row (DiscSeries.padded B) (replicateCol Unit (B.rem 1))
  let δ (i) := 𝒪.ofConst F (γ () i)
  have d (i) : δ i ∈ integralOperators₃ L := L.coe_const_mem _
  obtain ⟨W, u⟩ : ∃ W, (DiscSeries.padded B + vecMulVec (B.rem 1) δ) * W = 1 := mulVec_surjective_iff_exists_right_inverse.1 fun y => by
    obtain ⟨r, a, e⟩ := DiscSeries.exists_padded_add B y
    rw [vecMulVec_eq Unit]
    exact (Mx.mem_img.1 (h r fun _ => a)).imp fun _ k => k.trans (funext fun i => by simp [← e, mulVec, dotProduct])
  have w : W ∈ (integralOperators₃ L).matrix := inv_mem u fun i j => add_mem (add_mem (x i j) (by
    rw [diagonal_apply]; split; exacts [sub_mem (one_mem _) (m i), zero_mem _])) (mul_mem (o i) (d j))
  refine ⟨_, (DiscSeries.generator_spec B (Mx.mul_eq_one_comm u) u).1, fun n => ?_⟩
  simp only [DiscSeries.generator, map_sub, map_sum, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  exact sub_mem (by split <;> simp) (sum_mem fun i _ => mul_mem (d i) (sum_mem fun j _ => mul_mem (pow_mem w _ i j) (o j)))

variable {p : κ → Const F} {b : κ → (Const F)⟦X⟧} (B : IsBasisMod C K (fun m => 𝒪.ofConst F (p m)) fun m => (𝒪.ofConst F).series (b m))

theorem mul_mem_iff (f) (c : 𝒪 F) : f * C c ∈ K ↔ ∀ m, (B.rem f m : F) * c = 0 := by simp [← B.rem_eq_zero, funext_iff, ← 𝒪.coe_inj]

theorem rem_mem (d : DefinedOver L K) (φ m) : (B.rem ((𝒪.ofConst F).series φ) m : F) ∈ L := by
  classical
  let r (m) : F := B.rem ((𝒪.ofConst F).series φ) m
  obtain ⟨e, P, -, -, U, f, g⟩ := Mx.exists_full (Const F) (Option κ) r
  have c {x : Const F} (h : x ⫫ r) (m) : Commute (x : F) (r m) := (Const.coe_apart (h.symm.apply m).symm).comm
  have pi (i j) : (P.proj i : F) * P.inj j = if i = j then (e : F) else 0 := by rw [← Const.coe_mul, P.proj_mul_inj]; split <;> rfl
  obtain ⟨a, l, k⟩ := d (φ * C (P.proj none) + ∑ i, b i * C (P.proj (some i)))
  replace k (y : 𝒪 F) : (∀ m, (r m * P.proj none + p m * P.proj (some m)) * y = 0) ↔ a * y = 0 := by
    rw [← k, mul_mem_iff B]; simp [B.rem_basis, r]
  replace k (y : F) : (∀ m, (r m * P.proj none + p m * P.proj (some m)) * y = 0) ↔ a * y = 0 := by
    obtain ⟨d, x, u, e⟩ := Valued.Depth.fraction_right y
    simpa only [← e, ← mul_assoc, u.mul_left_eq_zero] using k x
  obtain ⟨a', l', q, -⟩ := L.exists_quasi l
  set N := 1 - a' * a with n
  have o : N ∈ L := sub_mem (one_mem _) (mul_mem l' l)
  obtain ⟨y, s, w, -⟩ := L.exists_quasi (mul_mem (L.coe_const_mem (P.proj none)) o)
  have z : (P.proj none : F) * N * (P.inj none - ∑ i, P.inj (some i) * r i) = e := by
    rw [mul_assoc, n, sub_mul, mul_assoc a', (k _).1 fun m => ?_]
    · simp [mul_sub, Finset.mul_sum, ← mul_assoc, pi]
    · have : p m * r m = r m := congrArg 𝒪.val (B.idem_rem _ m)
      rw [add_mul, mul_assoc, mul_assoc]; simp [mul_sub _ (P.inj none : F), Finset.mul_sum, ← mul_assoc, pi, (c f m).eq, this]
  have t : r m * e ∈ L := by
    have x := (k N).2 (by rw [n, mul_sub, ← mul_assoc, q, mul_one, sub_self]) m
    rw [add_mul, add_eq_zero_iff_eq_neg] at x
    rw [← z, ← w, mul_assoc (_ * y), z]; simp only [← mul_assoc, x]
    exact mul_mem (mul_mem (neg_mem (mul_mem (mul_mem (by simp) (by simp)) o)) s) (by simp)
  have : ∑ i, P.inj i * (r m * e) * P.proj i = r m := by
    simp only [(c (g _).1 m).left_comm, mul_assoc (r m), ← Finset.mul_sum, ← Const.coe_mul, P.inj_mul]
    simp only [← Const.incl_apply, ← map_sum]; rw [U, map_one, mul_one]
  exact (this ▸ sum_mem fun i _ => mul_mem (mul_mem (by simp) t) (by simp) : r m ∈ L)

end SeriesMeasure

open SeriesMeasure

namespace SeriesSpace.IsKernel

variable {T : SeriesSpace F} [VComplete F] {K : RIdeal (𝒪 F)⟦X⟧}

theorem exists_generator (h : T.IsKernel K) {L : ConstSubfield F} (d : DefinedOver L K) : ∃ f, img f = K ∧ ∀ m, ((coeff m f : 𝒪 F) : F) ∈ L := by
  obtain ⟨f, m, p, b, rfl, -, B, -⟩ := h.colattice.exists_division
  refine SeriesMeasure.exists_generator B (fun _ => L.coe_const_mem _) (fun i => ?_) fun i j => ?_
  · have := rem_mem B d 1 i; rwa [map_one] at this
  · have := rem_mem B d (X * b j) i; rwa [map_mul, NHom.series_X₁] at this

set_option linter.unusedVariables false in
theorem definedOver_iff_basis (h : T.IsKernel K) {L : ConstSubfield F} {p : κ → Const F} {b : κ → (Const F)⟦X⟧}
    (B : IsBasisMod C K (fun m => 𝒪.ofConst F (p m)) fun m => (𝒪.ofConst F).series (b m)) : DefinedOver L K ↔
      ∀ φ : (Const F)⟦X⟧, ∃ r : κ → 𝒪 F, (∀ m, (r m : F) ∈ L) ∧ (𝒪.ofConst F).series φ - ∑ m, (𝒪.ofConst F).series (b m) * C (r m) ∈ K := by
  refine ⟨fun d φ => ⟨_, rem_mem B d φ, B.sub_rem _⟩, fun k φ => ?_⟩
  obtain ⟨r, l, k⟩ := k φ
  let x (m) : F := p m * r m
  obtain ⟨γ, c, -, y, -, -, -, e⟩ := Mx.exists_column 0 (replicateCol Unit x)
  refine ⟨∑ m, γ () m * x m, sum_mem fun m _ => mul_mem (L.const_mem (c ..)) (mul_mem (by simp) (l m)), fun b => ?_⟩
  simp only [mul_mem_iff B, B.rem_eq k]
  change (∀ m, x m * b = 0) ↔ _
  refine ⟨fun z => by simp [Finset.sum_mul, mul_assoc, z], fun z m => ?_⟩
  rw [show x m = y m () * ∑ m, γ () m * x m by simpa [mul_apply] using congrFun₂ e m (), mul_assoc, z, mul_zero]

end SeriesSpace.IsKernel
end QuaternionForms
