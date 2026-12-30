import Gln.GaussianModel.Ramanujan.Lattice.UnramifiedExtension
import Gln.GaussianModel.Ramanujan.Tube.WittVectors.Perfect
import Mathlib.FieldTheory.IsAlgClosed.Basic

noncomputable section

namespace RamanujanBound

open scoped MatrixGroups

variable (F : Local) (k : Type) [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] (n : ℕ)

namespace Local

theorem charP_closed : CharP k F.p := charP_of_injective_algebraMap' F.𝔽 _

instance perfect_closed : PerfectRing k F.p := have := F.charP_closed k; inferInstance

abbrev UnramifiedCompletion : Type := FractionRing (F.W k)

instance : Algebra (F.W k) k := Witt.res.toAlgebra

instance : RingHomSurjective (algebraMap (F.W k) k) := ⟨Witt.res_surjective⟩

@[simp] theorem algebraMap_witt (x : F.W k) : algebraMap (F.W k) k x = Witt.res x := rfl

def σK : F.UnramifiedCompletion k →+* F.UnramifiedCompletion k := IsFractionRing.map (A := F.W k) (j := Witt.σ.toRingHom) Witt.σ_bijective.1

def ofK : F.K →+* F.UnramifiedCompletion k := IsFractionRing.map (j := algebraMap F.O (F.W k)) Witt.algebraMap_injective

@[simp] theorem σK_algebraMap (x : F.W k) : F.σK k (algebraMap _ _ x) = algebraMap _ _ (Witt.σ x) := by
  simp [σK, IsFractionRing.map]

@[simp] theorem ofK_algebraMap (a : F.O) : F.ofK k (algebraMap _ _ a) = algebraMap (F.W k) _ (algebraMap _ _ a) := by
  simp [ofK, IsFractionRing.map]

@[simps] def frobMap : Lat.Unram (F.W k) (F.UnramifiedCompletion k) (F.W k) (F.UnramifiedCompletion k) :=
  ⟨Witt.σ.toRingHom, F.σK k, F.σK_algebraMap k, (irreducible_unif _).map (AlgEquiv.ofBijective _ Witt.σ_bijective)⟩

@[simps] def extendMap : Lat.Unram F.O F.K (F.W k) (F.UnramifiedCompletion k) := ⟨algebraMap .., F.ofK k, F.ofK_algebraMap k, Witt.irreducible_ϖ⟩

abbrev WLat : Type := Lat (F.W k) (F.UnramifiedCompletion k) n

abbrev extendGL {n : ℕ} : GL (Fin n) F.K →* GL (Fin n) (F.UnramifiedCompletion k) := Matrix.GeneralLinearGroup.map (F.ofK k)

end Local

variable {F k n}

abbrev Lat.frob (L : F.WLat k n) : F.WLat k n := L.map (F.frobMap k)

variable (k) in
abbrev Lat.extend (A : Lat F.O F.K n) : F.WLat k n := A.map (F.extendMap k)

theorem Local.σK_ofK (x : F.K) : F.σK k (F.ofK k x) = F.ofK k x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective F.O x
  simp only [map_div₀, Local.ofK_algebraMap, Local.σK_algebraMap, AlgHom.commutes]

theorem Lat.frob_smul (g : GL (Fin n) F.K) (L : F.WLat k n) : (F.extendGL k g • L).frob = F.extendGL k g • L.frob := by
  rw [frob, map_smul]; congr 1; ext; exact Local.σK_ofK _

@[simp] theorem Lat.frob_extend (A : Lat F.O F.K n) : (A.extend k).frob = A.extend k :=
  (frob_smul A.rep _).trans (by rw [frob, map_std]; rfl)

variable (F k n) in
@[ext] structure Pair where
  lower : F.WLat k n
  upper : F.WLat k n
  le : lower ≤ upper
  frob_le : lower.frob ≤ upper
  level_lower : lower.level = 0
  level_upper : upper.level = 1

namespace Pair

attribute [simp] level_lower level_upper

theorem level_extendGL (γ : SL(n, F.K)) (L : F.WLat k n) : (F.extendGL k γ.toGL • L).level = L.level := by
  rw [← Lat.level_sl_smul (A := L) (γ.map (F.ofK k)), Lat.sl_smul]; congr 2; ext; rfl

instance : SMul SL(n, F.K) (Pair F k n) where
  smul γ z := ⟨F.extendGL k γ.toGL • z.lower, F.extendGL k γ.toGL • z.upper, Lat.smul_le_smul.2 z.le,
    by rw [Lat.frob_smul]; exact Lat.smul_le_smul.2 z.frob_le, by simp [level_extendGL], by simp [level_extendGL]⟩

theorem lower_smul (γ : SL(n, F.K)) (z : Pair F k n) : (γ • z).lower = F.extendGL k γ.toGL • z.lower := rfl
theorem upper_smul (γ : SL(n, F.K)) (z : Pair F k n) : (γ • z).upper = F.extendGL k γ.toGL • z.upper := rfl

instance : MulAction SL(n, F.K) (Pair F k n) where
  one_smul z := by ext1 <;> simp only [lower_smul, upper_smul, map_one, one_smul]
  mul_smul g h z := by ext1 <;> simp only [lower_smul, upper_smul, map_mul, mul_smul]

def Between (z : Pair F k n) (A B : Lat F.O F.K n) : Prop := A.extend k ≤ z.lower ∧ z.upper ≤ B.extend k

structure Marks (z : Pair F k n) (x y : Fin n → F.UnramifiedCompletion k) : Prop where
  mem_left : x ∈ z.upper.sub
  mem_right : y ∈ z.upper.sub
  left : x ∉ z.lower.sub
  right : y ∉ z.lower.frob.sub

variable (F k n) in
@[ext] structure _root_.RamanujanBound.Marked where
  pair : Pair F k n
  (x y : Fin n → F.UnramifiedCompletion k)
  marks : pair.Marks x y

theorem Marks.smul {z : Pair F k n} {x y} (h : z.Marks x y) (γ : SL(n, F.K)) :
    (γ • z).Marks (F.extendGL k γ.toGL • x) (F.extendGL k γ.toGL • y) := by
  constructor <;> simp only [lower_smul, upper_smul, Lat.frob_smul, Lat.mem_smul, inv_smul_smul]
  exacts [h.1, h.2, h.3, h.4]

instance : SMul SL(n, F.K) (Marked F k n) := ⟨fun γ m => ⟨_, _, _, m.marks.smul γ⟩⟩

@[simp] theorem _root_.RamanujanBound.Marked.pair_smul (γ : SL(n, F.K)) (m : Marked F k n) : (γ • m).pair = γ • m.pair := rfl
theorem _root_.RamanujanBound.Marked.x_smul (γ : SL(n, F.K)) (m : Marked F k n) : (γ • m).x = F.extendGL k γ.toGL • m.x := rfl
theorem _root_.RamanujanBound.Marked.y_smul (γ : SL(n, F.K)) (m : Marked F k n) : (γ • m).y = F.extendGL k γ.toGL • m.y := rfl

instance : MulAction SL(n, F.K) (Marked F k n) where
  one_smul m := by ext1 <;> simp only [Marked.pair_smul, Marked.x_smul, Marked.y_smul, map_one, one_smul]
  mul_smul g h m := by ext1 <;> simp only [Marked.pair_smul, Marked.x_smul, Marked.y_smul, map_mul, mul_smul]

theorem exists_marks (z : Pair F k n) : ∃ x y, z.Marks x y := by
  have h (L : F.WLat k n) (e : L.level = 0) : ∃ x ∈ z.upper.sub, x ∉ L.sub :=
    SetLike.not_le_iff_exists.1 fun l => by simpa [e] using Lat.level_mono (Lat.le_def.2 l)
  obtain ⟨⟨x, a, b⟩, y, c, d⟩ := And.intro (h z.lower (by simp)) (h z.lower.frob (by simp))
  exact ⟨x, y, a, c, b, d⟩

@[simps pair] def mark (z : Pair F k n) : Marked F k n := ⟨z, _, _, z.exists_marks.choose_spec.choose_spec⟩

def HasWeight (T : Set (Pair F k n)) (a b : ℕ) (s : Marked F k n → k) : Prop :=
  ∀ (m m' : Marked F k n) (u v : F.W k), m.pair ∈ T → m'.pair = m.pair → m'.x - u • m.x ∈ m.pair.lower.sub →
    m'.y - v • m.y ∈ m.pair.lower.frob.sub → s m' = u.res ^ b / v.res ^ a * s m

end Pair

class IsSmallLattice (Γ : Subgroup SL(n, F.K)) : Prop where
  cocompact (l : ℤ) : ∃ S : Finset (Lat F.O F.K n), ∀ A : Lat F.O F.K n, A.level = l → ∃ γ ∈ Γ, γ • A ∈ S
  small : ∀ γ ∈ Γ, ∀ A : Lat F.O F.K n, A.scale 4 ≤ γ • A → γ = 1

end RamanujanBound
