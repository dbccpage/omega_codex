import Gln.GaussianModel.Ramanujan.Tube.Display.Defs
import Gln.GaussianModel.Ramanujan.Lattice.Defs

noncomputable section
namespace RamanujanBound.Tube.Setup
open RamanujanBound.Witt Matrix
open scoped MatrixGroups
variable {𝔖 : Setup} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S']

theorem σL_eq : 𝔖.σL = 𝔖.F.σK 𝔖.k := rfl

theorem exists_integral (γ : Matrix 𝔖.N 𝔖.N 𝔖.F.K) :
    ∃ (n : ℕ) (G : Matrix 𝔖.N 𝔖.N 𝔖.F.O), G.map (algebraMap _ 𝔖.L) = 𝔖.ϖL ^ n • γ.map (𝔖.F.ofK 𝔖.k) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝔖.F.O) fun i : 𝔖.N × 𝔖.N => γ i.1 i.2
  choose G e using h
  obtain ⟨n, u, k⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero b) (irreducible_unif 𝔖.F.O)
  have c (a : 𝔖.F.O) : algebraMap _ 𝔖.L a = 𝔖.F.ofK 𝔖.k (algebraMap _ _ a) := (𝔖.F.ofK_algebraMap _ a).symm
  refine ⟨n, .of fun i j => u * G (i, j), ?_⟩
  ext i j
  rw [ϖL, ← map_pow, ← k]
  simp only [map_apply, of_apply, c, map_mul, e, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def (b : 𝔖.F.O)]; ring

namespace Display

instance : SMul SL(𝔖.m + 1, 𝔖.F.K) (𝔖.Display S) where
  smul γ x :=
    { __ := x
      g s := γ.1.map (𝔖.F.ofK 𝔖.k) * x.g s
      eq s := by rw [Matrix.map_mul, ← mul_smul_comm, x.eq]; simp [Function.comp_def, σL_eq, Local.σK_ofK, mul_assoc]
      det_g s := by rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, γ.2, map_one, one_mul]; exact x.det_g s
      regular := by
        obtain ⟨n, G, e⟩ := x.regular
        obtain ⟨l, A, k⟩ := exists_integral γ.1
        refine ⟨l + n, A.map (algebraMap _ _) * G, fun s => ?_⟩
        rw [Matrix.map_mul, e, pow_add, ← smul_mul_smul_comm, ← k]; simp [Function.comp_def] }

variable (γ : SL(𝔖.m + 1, 𝔖.F.K)) (x : 𝔖.Display S)

@[simp] theorem sl_U : (γ • x).U = x.U := rfl
@[simp] theorem sl_V : (γ • x).V = x.V := rfl
theorem sl_g (s) : (γ • x).g s = γ.1.map (𝔖.F.ofK 𝔖.k) * x.g s := rfl
@[simp] theorem map_sl (a : S →ₐ[𝔖.k] S') : (γ • x).map a = γ • x.map a := rfl
@[simp] theorem shift_sl (v n) : (γ • x).shift v n = γ • x.shift v n := rfl

instance : MulAction SL(𝔖.m + 1, 𝔖.F.K) (𝔖.Display S) where
  one_smul x := Display.ext (sl_U ..) (sl_V ..) (funext fun s => by rw [sl_g]; simp)
  mul_smul γ δ x := Display.ext (by rw [sl_U, sl_U, sl_U]) (by rw [sl_V, sl_V, sl_V])
    (funext fun s => by rw [sl_g, sl_g, sl_g, Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, mul_assoc])

instance : SMulCommClass SL(𝔖.m + 1, 𝔖.F.K) (𝔖.Gauge S) (𝔖.Display S) := ⟨fun _ _ _ => Display.ext rfl rfl (funext fun _ => (mul_assoc ..).symm)⟩

theorem smul_sl (h : 𝔖.Gauge S) : h • γ • x = γ • h • x := (smul_comm ..).symm

end Display

namespace Gauge

theorem tangent_map' (a : S →ₐ[𝔖.k] S') (h : 𝔖.Gauge S) : tangent (map a h) = (tangent h).map a := by
  ext (i | i) (j | j) <;> simp [tangent, -map_inv, ← map_inv (map a), lin₀_map, lin₁_map]

theorem det_tangent_mul_char (h : 𝔖.Gauge S) : (tangent h).det * char h = 1 := Units.mul_inv ((detMonoidHom.comp tangent).toHomUnits h)

theorem char_map' (a : S →ₐ[𝔖.k] S') (h : 𝔖.Gauge S) : char (map a h) = (char h).map a.toMonoidHom :=
  (congrArg _ (Units.ext ((congrArg det (tangent_map' a h)).trans (a.map_det _).symm))).trans
    (map_inv _ ((detMonoidHom.comp tangent).toHomUnits h)).symm

theorem char_map_zpow (a : S →ₐ[𝔖.k] S') (h : 𝔖.Gauge S) (n : ℤ) : (char (map a h) ^ n).1 = a (char h ^ n).1 := by rw [char_map', ← map_zpow]; rfl

theorem char_surjective (pos : 0 < 𝔖.m) : Function.Surjective (char (𝔖 := 𝔖) (S := 𝔖.k)) := fun c => by
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq c.1 pos
  have n : t ≠ 0 := by rintro rfl; simp [pos.ne', eq_comm] at e
  let D : 𝔖.k →* ParahoricSubring (𝔖.ι₀ 𝔖.k) 𝔖.firstᶜ :=
    { toFun t := ⟨diagonal fun i => if i = 0 then teich _ t else 1, fun i a j b => by simp [ne_of_mem_of_not_mem a b]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' a b := Subtype.ext (by rw [Subring.coe_mul]; simp +contextual) }
  refine ⟨((Units.mk0 t n).map D, 1), Units.ext ?_⟩
  have k := det_tangent_mul_char ((Units.mk0 t n).map D, 1)
  have : tangent ((Units.mk0 t n).map D, 1) = fromBlocks (t⁻¹ • 1) 0 0 1 := by
    ext (i | i) (j | j) <;> simp [tangent, -map_inv, lin₀, lin₁, D, diagonal_apply, one_apply, eq_comm]
  simp [this, e] at k; grind

end Gauge
end RamanujanBound.Tube.Setup
