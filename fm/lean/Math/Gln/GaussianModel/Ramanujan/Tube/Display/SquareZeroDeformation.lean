import Gln.GaussianModel.Ramanujan.Tube.Display.Basic
import Gln.GaussianModel.Ramanujan.Tube.WittVectors.SquareZero

noncomputable section
namespace RamanujanBound.Tube.Setup.Display
open RamanujanBound.Witt Matrix Gauge
variable {𝔖 : Setup} {S : Type} [CommRing S] [Algebra 𝔖.k S] {J : Ideal S} {x y : 𝔖.Display S} {v : 𝔖.Dir → S}
  {X : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)} {Y : Matrix 𝔖.N 𝔖.N (𝔖.W₁ S)}

def off (X : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S)) (Y : Matrix 𝔖.N 𝔖.N (𝔖.W₁ S)) : 𝔖.Dir → S := Sum.elim (res <| X ·.succ 0) (res <| Y 0 ·.succ)
def moveCol (v : 𝔖.Dir → S) : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S) := lower fun i => teich _ (v (.inl i))
def moveRow (v : 𝔖.Dir → S) : Matrix 𝔖.N 𝔖.N (𝔖.W₁ S) := (lower fun i => teich _ (v (.inr i)))ᵀ

theorem off_mem (a : Tiny J X) (b : Tiny J Y) : ∀ i, off X Y i ∈ J := Sum.rec (fun _ => res_mem (a ..)) fun _ => res_mem (b ..)

theorem lower_teich {ι : 𝔖.F.𝔽 →+* S} {w : Fin 𝔖.m → S} (m : ∀ i, w i ∈ J) (i j) : ∃ a ∈ J, lower (fun i => teich ι (w i)) i j = teich ι a := by
  refine ⟨lower w i j, ?_, ?_⟩ <;> cases i using Fin.cases <;> cases j using Fin.cases <;> simp [lower, vecMulVec_apply, m]

theorem tiny_col (m : ∀ i, v i ∈ J) : Tiny J (moveCol v) := fun i j => by
  obtain ⟨a, h, e⟩ := lower_teich (ι := 𝔖.ι₀ S) (fun i => m (.inl i)) i j
  rw [moveCol, e]; exact teich_mem h

theorem tiny_row (m : ∀ i, v i ∈ J) : Tiny J (moveRow v) := fun i j => by
  obtain ⟨a, h, e⟩ := lower_teich (ι := 𝔖.ι₁ S) (fun i => m (.inr i)) j i
  rw [moveRow, transpose_apply, e]; exact teich_mem h

variable (x y X Y) in
structure Crystal : Prop where
  g : y.g = x.g
  U : y.U.1 = x.U.1 + Y * x.U.1 - x.U.1 * (𝔖.step₀ S).conj 𝔖.firstᶜ X
  V : y.V.1 = x.V.1 + X * x.V.1 - x.V.1 * (𝔖.step₁ S).conj 𝔖.first Y

theorem crystal_smul_shift (sq : SqZero J) (x : 𝔖.Display S) {h : 𝔖.Gauge S} (a : Tiny J X) (b : Tiny J Y) (m : ∀ i, v i ∈ J)
    (e : (lin₀ h).1 = 1 + X) (e' : (lin₁ h).1 = 1 + Y) : Crystal x (h • x.shift v fun i => sq.nil (m i)) (X + moveCol v) (Y + moveRow v) := by
  have key {ι : 𝔖.F.𝔽 →+* S} {A B C : Matrix 𝔖.N 𝔖.N (Witt ι)} (M) (a : Tiny J A) (b : Tiny J B) (c : Tiny J C) :
      (1 + A) * ((1 + B) * M) * (1 - C) = M + (A + B) * M - M * (C + 0) := by
    simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, sq.mul a (b.mul_right M), sq.mul (a.mul_right M) c, sq.mul (b.mul_right M) c, add_zero]
    abel
  refine ⟨funext fun s => ?_, ?_, ?_⟩
  · have : X.map (𝔖.val s) = 0 := Matrix.ext fun i j => val_eq_zero.2 fun l => apply_nil s (sq.nil (mem_ideal.1 (a i j) l))
    have k := congr($((lin₀ h).inv_mul).map (𝔖.val s))
    simp only [Matrix.map_mul, e, Matrix.map_add _ (map_add _), this, add_zero, Matrix.map_one _ (map_zero _) (map_one _), mul_one] at k
    rw [smul_g, map_inv, k, mul_one, shift_g]
  · rw [sq.conj_add _ a (tiny_col m), sq.conj_eq_zero _ (tiny_col m) fun i _ j _ => (lower_teich (fun _ => m _) i j).imp fun _ => And.right,
      ← key _ b (tiny_row m) (sq.tiny_conj _ a), ← e', ← sq.Φ_inv (g := h.1) _ a e]; rfl
  · rw [sq.conj_add _ b (tiny_row m), sq.conj_eq_zero _ (tiny_row m) fun i _ j _ => (lower_teich (fun _ => m _) j i).imp fun _ => And.right,
      ← key _ a (tiny_col m) (sq.tiny_conj _ b), ← e, ← sq.Φ_inv (g := h.2) _ b e']; rfl

theorem Crystal.exists_gauge (c : Crystal x y X Y) (sq : SqZero J) (a : Tiny J X) (b : Tiny J Y) :
    ∃ h : 𝔖.Gauge S, y = h • x.shift (off X Y) fun i => sq.nil (off_mem a b i) := by
  have m := off_mem a b
  obtain ⟨g, e⟩ := sq.exists_unit (T := 𝔖.firstᶜ) (a.sub (tiny_col m)) <| by
    simp [mem_parahoricSubring, Fin.forall_fin_succ, moveCol, lower, vecMulVec_apply, off]
  obtain ⟨h, e'⟩ := sq.exists_unit (T := 𝔖.first) (b.sub (tiny_row m)) <| by
    simp [mem_parahoricSubring, Fin.forall_fin_succ, moveRow, lower, vecMulVec_apply, off]
  have d := crystal_smul_shift sq x (h := (g, h)) (a.sub (tiny_col m)) (b.sub (tiny_row m)) m e e'
  rw [sub_add_cancel, sub_add_cancel] at d
  exact ⟨_, Display.ext (Units.ext (c.U.trans d.U.symm)) (Units.ext (c.V.trans d.V.symm)) (c.g.trans d.g.symm)⟩

variable (x) in
def loop : 𝔖.W₁ S := ∑ i : Fin 𝔖.m, x.U.1 0 i.succ * (𝔖.step₀ S).φ (x.V.1 i.succ 0)

theorem apply_res_loop (x : 𝔖.Display S) (s : S →ₐ[𝔖.k] 𝔖.k) : s (res x.loop) = 0 := by
  suffices ∀ x : 𝔖.Display 𝔖.k, res x.loop = 0 by simpa [loop] using this (x.map s)
  intro x
  by_contra ne
  obtain ⟨n, G, val, eq⟩ := x.exists_matrix
  have (j : ℕ) : ∃ w u : 𝔖.N → 𝔖.W₀ 𝔖.k, ∃ c ≠ 0, (∀ i, res (w i) = res (x.V.1 i 0) * c) ∧ G *ᵥ w = ϖ (𝔖.ι₀ 𝔖.k) ^ j • u := by
    induction j with
    | zero => exact ⟨(x.V.1 · 0), _, 1, one_ne_zero, by simp, by rw [pow_zero, one_smul]⟩
    | succ j ih =>
      obtain ⟨w, u, c, n, r, e⟩ := ih
      refine ⟨slope x.U.1 x.V.1 *ᵥ (σ ∘ w), σ ∘ u, res ((𝔖.step₁ _).φ x.loop) * c ^ 𝔖.F.q, by simp [n, ne], fun i => ?_, ?_⟩
      · simp only [slope, ← mulVec_mulVec, loop, map_sum, map_mul, φ_φ]
        simp [mulVec, dotProduct, Fin.sum_univ_succ, wt, diagonal_apply, r, mul_pow, Finset.sum_mul, mul_assoc, apply_ite res, eq_comm (a := (0 : 𝔖.N))]
      · rw [mulVec_mulVec, ← eq, smul_mulVec, pow_succ', mul_smul]
        congr 1; ext1 i
        simpa [e] using (RingHom.map_mulVec σ.toRingHom G w i).symm
  have : G.det = 0 := eq_of_tail fun j => by
    obtain ⟨w, u, c, n, r, e⟩ := this j
    have i : IsUnit ((x.V⁻¹.1 *ᵥ w) 0) := Witt.isUnit_iff.2 <| Ne.isUnit <| by
      have := congr(res ($(x.V.inv_mul) 0 0))
      simp only [mul_apply, map_sum, map_mul] at this
      simpa [-coe_units_inv, mulVec, dotProduct, r, ← mul_assoc, ← Finset.sum_mul, this]
    have e := congr(G.adjugate *ᵥ $e)
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at e
    have e := congr((x.V⁻¹.1 *ᵥ $e) 0)
    rw [mulVec_smul, mulVec_smul] at e
    simpa using mem_tail_of_dvd (i.dvd_mul_right.1 ⟨_, e⟩)
  have e := (AlgHom.map_det (𝔖.val (.id _ _)) G).symm
  simp [this, val, ϖL_ne_zero, ((isUnit_iff_isUnit_det _).1 (x.isUnit_g _)).ne_zero] at e

variable (x X) in
def push₀ : Matrix 𝔖.N 𝔖.N (𝔖.W₁ S) := x.U.1 * (𝔖.step₀ S).conj 𝔖.firstᶜ X * x.U⁻¹.1
variable (x Y) in
def push₁ : Matrix 𝔖.N 𝔖.N (𝔖.W₀ S) := x.V.1 * (𝔖.step₁ S).conj 𝔖.first Y * x.V⁻¹.1

theorem crystal_iff : Crystal x y X Y ↔
    y.g = x.g ∧ Y = (y.U.1 - x.U.1) * x.U⁻¹.1 + x.push₀ X ∧ X = (y.V.1 - x.V.1) * x.V⁻¹.1 + x.push₁ Y := by
  have k {A : Type} [AddCommGroup A] (a b c d : A) : c = a - b + d ↔ a = b + c - d := by grind
  simp only [push₀, push₁, ← add_mul, Units.eq_mul_inv_iff_mul_eq, k]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

variable (sq : SqZero J)
include sq

theorem tiny_push₀ (a : Tiny J X) : Tiny J (x.push₀ X) := ((sq.tiny_conj _ a).mul_left _).mul_right _
theorem tiny_push₁ (b : Tiny J Y) : Tiny J (x.push₁ Y) := ((sq.tiny_conj _ b).mul_left _).mul_right _

variable [Algebra.FiniteType 𝔖.k S] (small : ∀ n : S, IsNilpotent n → ∀ b ∈ J, n * b = 0)
include small

theorem push_push_push (b : Tiny J Y) : x.push₁ (x.push₀ (x.push₁ Y)) = 0 := by
  obtain ⟨c, m, e⟩ : ∃ c ∈ ideal _ J, ∀ i, x.push₁ Y i 0 = x.V.1 i 0 * c :=
    ⟨_, (sq.tiny_conj (T := 𝔖.first) (𝔖.step₁ S) b).mul_right x.V⁻¹.1 0 0, fun i => by
      rw [push₁, mul_assoc, mul_apply, Fin.sum_univ_succ, add_eq_left]; simp [mul_apply, sq.conj_apply _ b]⟩
  have t := tiny_push₁ (x := x) sq b
  have z := sq.mul_eq_zero (small _ (nil_of_points x.apply_res_loop)) ((𝔖.step₀ S).δ_mem m)
  have (l : 𝔖.N) : (x.U.1 * (𝔖.step₀ S).conj 𝔖.firstᶜ (x.push₁ Y)) 0 l = 0 := by
    rw [mul_apply, Fin.sum_univ_succ]
    obtain rfl | n := eq_or_ne l 0
    · simpa [sq.conj_apply _ t, e, sq.δ_mul _ _ m, loop, Finset.sum_mul, mul_assoc] using z
    · simp [sq.conj_apply _ t, n]
  rw [push₁, sq.conj_eq_zero _ (tiny_push₀ sq t) fun i a j _ => ⟨0, by rw [Finset.mem_singleton.1 a, push₀, mul_apply]; simp [this]⟩]
  simp

theorem exists_crystal (g : y.g = x.g) (U : Tiny J (y.U.1 - x.U.1)) (V : Tiny J (y.V.1 - x.V.1)) : ∃ X Y, Tiny J X ∧ Tiny J Y ∧ Crystal x y X Y := by
  simp only [crystal_iff]
  replace U := U.mul_right x.U⁻¹.1
  replace V := V.mul_right x.V⁻¹.1
  generalize (y.U.1 - x.U.1) * x.U⁻¹.1 = B at U
  generalize (y.V.1 - x.V.1) * x.V⁻¹.1 = A at V
  have b := U.add (tiny_push₀ (x := x) sq V)
  have c := tiny_push₁ (x := x) sq b
  refine ⟨_, _, V.add c, U.add (tiny_push₀ sq (V.add c)), g, rfl, ?_⟩
  have a₀ {X X'} (a : Tiny J X) (b : Tiny J X') : x.push₀ (X + X') = x.push₀ X + x.push₀ X' := by
    simp only [push₀, sq.conj_add _ a b, mul_add, add_mul]
  have a₁ {X X'} (a : Tiny J X) (b : Tiny J X') : x.push₁ (X + X') = x.push₁ X + x.push₁ X' := by
    simp only [push₁, sq.conj_add _ a b, mul_add, add_mul]
  rw [a₀ V c, ← add_assoc B, a₁ b (tiny_push₀ sq c), push_push_push sq small b, add_zero]

theorem Crystal.eq_zero (c : Crystal x x X Y) (b : Tiny J Y) : X = 0 ∧ Y = 0 := by
  obtain ⟨-, e, e'⟩ := crystal_iff.1 c
  rw [sub_self, zero_mul, zero_add] at e e'
  have := push_push_push (x := x) sq small b
  rw [← e', ← e, ← e'] at this
  exact ⟨this, by rw [e, this, push₀, show (𝔖.step₀ S).conj 𝔖.firstᶜ 0 = 0 from map_zero (𝔖.step₀ S).Φ]; simp⟩

end RamanujanBound.Tube.Setup.Display
