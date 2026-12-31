import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.ColumnRowPartitioned
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations Lin.Sub
variable {K : Lin} [Scalars K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix κ ι ℂ)

def matAct {V : Type} [AddCommGroup V] [Module ℂ V] {κ : Type} (A : Matrix κ ι ℂ) : (ι → V) →ₗ[ℂ] κ → V :=
  .pi fun k => ∑ i, A k i • .proj i

@[simp] theorem matAct_apply {V : Type} [AddCommGroup V] [Module ℂ V] {κ : Type} (A : Matrix κ ι ℂ) (v : ι → V) (k) :
    matAct A v k = ∑ i, A k i • v i := by simp [matAct]

def _root_.GaussianFoundations.Mat.toC {ι κ : Type} (f : Mat ι κ) : Matrix κ ι ℂ := fun k i => f.row k i

section
variable {V κ' μ' : Type} [AddCommGroup V] [Module ℂ V] (v : ι → V)

theorem matAct_mul (B : Matrix μ' κ ℂ) (A : Matrix κ ι ℂ) (v : ι → V) : matAct (B * A) v = matAct B (matAct A v) := by
  ext; simp only [matAct_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

@[simp] theorem matAct_diagonal [DecidableEq ι] (d : ι → ℂ) : matAct (.diagonal d) v = fun i => d i • v i := by ext; simp [Matrix.diagonal_apply]

@[simp] theorem matAct_one [DecidableEq ι] : matAct 1 v = v := by ext; simp [Matrix.one_apply]

@[simp] theorem matAct_zero : matAct (0 : Matrix κ' ι ℂ) v = 0 := by ext; simp

theorem matAct_add (A B : Matrix κ' ι ℂ) : matAct (A + B) v = matAct A v + matAct B v := by ext; simp [add_smul, Finset.sum_add_distrib]

theorem matAct_sub (A B : Matrix κ' ι ℂ) : matAct (A - B) v = matAct A v - matAct B v := by ext; simp [sub_smul]

theorem matAct_smul (c : ℂ) (A : Matrix κ' ι ℂ) : matAct (c • A) v = c • matAct A v := by ext; simp [Finset.smul_sum, mul_smul]

@[simp] theorem matAct_fromRows (A : Matrix κ' ι ℂ) (B : Matrix μ' ι ℂ) : matAct (A.fromRows B) v = Sum.elim (matAct A v) (matAct B v) := by
  ext (_ | _) <;> simp

@[simp] theorem matAct_toC (f : Mat ι κ') : matAct f.toC v = f.app v := by
  ext; simp [Mat.toC, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Int.cast_smul_eq_zsmul]

end

def matGraph {L : Lin} (T : κ → ι → L.Sub (Unit ⊕ Unit)) : L.Sub (ι ⊕ κ) :=
  (relOfMat (.of fun u k => ∑ i, u (k, i))).relComp <| inter fun p : κ × ι => (T p.1 p.2).comap (.prod (.pull fun _ => p.2) (.pull fun _ => p))

theorem rel_matGraph {L : Lin} (T : κ → ι → Laurent.Op L) {v w} :
    (matGraph fun k i => (T k i).graph).Rel v w ↔ (fun k => ∑ i, T k i (v i)) = w := by
  have e (u : κ × ι → L.M) : (inter fun p : κ × ι => (T p.1 p.2).graph.comap (.prod (.pull fun _ => p.2) (.pull fun _ => p))).Rel v u ↔
      (fun p : κ × ι => T p.1 p.2 (v p.2)) = u :=
    mem_inter.trans <| (forall_congr' fun p => rel_comap_prod.trans (by simp)).trans funext_iff.symm
  simp [matGraph, e]

variable (K) in
def graphC : K.Sub (ι ⊕ κ) := matGraph fun k i => (scalar (A k i)).graph

@[simp] theorem rel_graphC {v w} : (graphC K A).Rel v w ↔ matAct A v = w := by simp [graphC, rel_matGraph, funext_iff]

def mapC (X : K.Sub ι) : K.Sub κ := Classical.epsilon fun Y : K.Sub κ => ∀ w, w ∈ Y ↔ ∃ v ∈ X, matAct A v = w

def comapC (Y : K.Sub κ) : K.Sub ι := Classical.epsilon fun X : K.Sub ι => ∀ v, v ∈ X ↔ matAct A v ∈ Y

@[simp] theorem mem_mapC {X : K.Sub ι} {w} : w ∈ mapC A X ↔ ∃ v ∈ X, matAct A v = w :=
  Classical.epsilon_spec (p := fun Y : K.Sub κ => ∀ w, w ∈ Y ↔ ∃ v ∈ X, matAct A v = w) ⟨(graphC K A).relImage X, by simp⟩ w

@[simp] theorem mem_comapC {Y : K.Sub κ} {v} : v ∈ comapC A Y ↔ matAct A v ∈ Y :=
  Classical.epsilon_spec (p := fun X : K.Sub ι => ∀ v, v ∈ X ↔ matAct A v ∈ Y) ⟨(graphC K A).relPreimage Y, by simp⟩ v

section
variable (X X' : K.Sub ι) (Y Y' : K.Sub κ)

theorem relImage_graphC : (graphC K A).relImage X = mapC A X := by ext; simp

theorem relPreimage_graphC : (graphC K A).relPreimage Y = comapC A Y := by ext; simp

theorem gcC : GaloisConnection (mapC (K := K) A) (comapC A) := fun X Y => by simp [SetLike.le_def]

variable {A X Y} in
theorem mapC_le_iff : mapC A X ≤ Y ↔ X ≤ comapC A Y := gcC A X Y

variable {X X'} in
@[gcongr] theorem mapC_mono (h : X ≤ X') : mapC A X ≤ mapC A X' := (gcC A).monotone_l h

variable {Y Y'} in
@[gcongr] theorem comapC_mono (h : Y ≤ Y') : comapC A Y ≤ comapC A Y' := (gcC A).monotone_u h

theorem mapC_sup : mapC A (X ⊔ X') = mapC A X ⊔ mapC A X' := (gcC A).l_sup

theorem comapC_inf : comapC A (Y ⊓ Y') = comapC A Y ⊓ comapC A Y' := (gcC A).u_inf

@[simp] theorem mapC_bot : mapC A (⊥ : K.Sub ι) = ⊥ := (gcC A).l_bot

@[simp] theorem comapC_top : comapC A (⊤ : K.Sub κ) = ⊤ := (gcC A).u_top

theorem mapC_mapC (B : Matrix μ κ ℂ) : mapC B (mapC A X) = mapC (B * A) X := by ext; simp [matAct_mul]

theorem comapC_comapC (B : Matrix μ κ ℂ) (Z : K.Sub μ) : comapC A (comapC B Z) = comapC (B * A) Z := by ext; simp [matAct_mul]

@[simp] theorem mapC_one [DecidableEq ι] : mapC 1 X = X := by ext; simp

@[simp] theorem comapC_one [DecidableEq ι] : comapC 1 X = X := by ext; simp

@[simp] theorem comapC_zero : comapC (0 : Matrix κ ι ℂ) Y = ⊤ := by ext; simp

@[simp] theorem mapC_zero : mapC (0 : Matrix κ ι ℂ) X = ⊥ := le_bot_iff.1 (mapC_le_iff.2 (by simp))

@[simp] theorem mapC_toC (f : Mat ι κ) : mapC f.toC X = X.map f := by ext; simp

@[simp] theorem comapC_toC (f : Mat ι κ) : comapC f.toC Y = Y.comap f := by ext; simp

theorem smul_mem_iff {c : ℂ} (n : c ≠ 0) {v} : c • v ∈ X ↔ v ∈ X :=
  ⟨fun h => by simpa [n] using SMulMemClass.smul_mem c⁻¹ h, SMulMemClass.smul_mem c⟩

theorem comapC_smul {c : ℂ} (n : c ≠ 0) : comapC (c • A) Y = comapC A Y := by ext; simp [matAct_smul, smul_mem_iff _ n]

theorem mapC_smul {c : ℂ} (n : c ≠ 0) : mapC (c • A) X = mapC A X := (gcC _).l_unique (gcC A) fun Y => comapC_smul A Y n

theorem mapC_inf_comapC : mapC A (X ⊓ comapC A Y) = mapC A X ⊓ Y := by ext; simp; grind

theorem mapC_comapC : mapC A (comapC A Y) = mapC A ⊤ ⊓ Y := by simpa using mapC_inf_comapC A ⊤ Y

theorem comapC_mapC : comapC A (mapC A X) = X ⊔ comapC A ⊥ := by
  refine le_antisymm (fun v h => ?_) (sup_le ((gcC A).le_u_l X) (comapC_mono A bot_le))
  obtain ⟨u, m, e⟩ := (mem_mapC A).1 ((mem_comapC A).1 h)
  exact mem_sup.2 ⟨u, m, v - u, by simp [e], by simp⟩

variable {A} in
theorem mapC_eq_comapC [DecidableEq ι] [DecidableEq κ] {B : Matrix ι κ ℂ} (h : B * A = 1) (k : A * B = 1) : mapC A X = comapC B X := by
  refine le_antisymm (by simp [mapC_le_iff, comapC_comapC, h]) fun w m => (mem_mapC A).2 ⟨_, (mem_comapC B).1 m, ?_⟩
  simp [← matAct_mul, k]

end

theorem rk_inf_comapC_add_rk_mapC [Ranked K] (X : K.Sub ι) : rk (X ⊓ comapC A ⊥) + rk (mapC A X) = rk X := by
  have := rk_relImage (graphC K A) X
  simp only [← relPreimage_top, ← relPreimage_bot, ← relImage_bot, relImage_graphC, relPreimage_graphC, comapC_top, inf_top_eq, mapC_bot, rk_bot] at this
  linarith

variable [Ranked K] (X X' : K.Sub ι) (Y Y' : K.Sub κ)

theorem rk_mapC_le : rk (mapC A X) ≤ rk X := by simp [← rk_inf_comapC_add_rk_mapC A X]

variable {A X} in
theorem rk_mapC_eq (h : ∀ v ∈ X, matAct A v = 0 → v = 0) : rk (mapC A X) = rk X := by
  have : X ⊓ comapC A ⊥ = ⊥ := le_bot_iff.1 fun v m => mem_bot.2 (h v m.1 (mem_bot.1 ((mem_comapC A).1 m.2)))
  simp [← rk_inf_comapC_add_rk_mapC A X, this]

theorem rk_comapC : rk (comapC A Y) = Fintype.card ι - exc (mapC A ⊤) Y := by
  have a := rk_inf_comapC_add_rk_mapC A (comapC A Y)
  have b := rk_inf_comapC_add_rk_mapC A (⊤ : K.Sub ι)
  rw [← comapC_inf, inf_bot_eq, mapC_comapC] at a
  rw [top_inf_eq, rk_top, Nat.card_eq_fintype_card] at b
  linarith [excess_eq_rank_sub_rank_inf₂ (mapC A ⊤) Y]

theorem excess_mapC_eq_excess_comapC : exc (mapC A X) Y = exc X (comapC A Y) := by
  have a := rk_inf_comapC_add_rk_mapC A (X ⊓ comapC A Y)
  rw [inf_assoc, ← comapC_inf, inf_bot_eq, mapC_inf_comapC] at a
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_inf_comapC_add_rk_mapC A X]

theorem excess_mapC_mapC_le : exc (mapC A X) (mapC A X') ≤ exc X X' := (excess_mapC_eq_excess_comapC ..).trans_le (excess_mono₃ le_rfl ((gcC A).le_u_l _))

theorem excess_comapC_comapC_le : exc (comapC A Y) (comapC A Y') ≤ exc Y Y' := (excess_mapC_eq_excess_comapC ..).symm.trans_le (excess_mono₃ ((gcC A).l_u_le _) le_rfl)

theorem dist_mapC_le : dist (mapC A X) (mapC A X') ≤ dist X X' := add_le_add (excess_mapC_mapC_le ..) (excess_mapC_mapC_le ..)

theorem dist_comapC_le : dist (comapC A Y) (comapC A Y') ≤ dist Y Y' := add_le_add (excess_comapC_comapC_le ..) (excess_comapC_comapC_le ..)

@[fun_prop] theorem continuous_mapC : Continuous (mapC (K := K) A) := (LipschitzWith.mk_one (dist_mapC_le A)).continuous

@[fun_prop] theorem continuous_comapC : Continuous (comapC (K := K) A) := (LipschitzWith.mk_one (dist_comapC_le A)).continuous
