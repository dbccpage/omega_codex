import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Shear
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Boxes

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations Maass Filter Topology Finset 𝔸 Matrix NumberField
open Far hiding res
open GaussianFoundations.Motives (Qbar)

variable {n : ℕ} [HasField n] {p : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕜 : Residue W p}

def column {R : Type} [CommRing R] (x : σ → R) : Matrix (σ ⊕ Unit) (σ ⊕ Unit) R := vecMulVec (Sum.elim x 0) (Pi.single (.inr ()) 1)

theorem column_mulVec {R : Type} [CommRing R] (x : σ → R) (v) : column x *ᵥ v = v (.inr ()) • Sum.elim x 0 := by
  ext; simp [column, mulVec, dotProduct, vecMulVec_apply, mul_comm]

namespace Coords
variable (E : Coords n (σ ⊕ Unit)) (ρ : 𝓞 (Fld n) →+* ZMod p) {N N' : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem int_injective : Function.Injective E.int := fun a b e =>
  funext fun i => Int.cast_injective (congrFun (E.e.injective (a₁ := (a ·)) (a₂ := (b ·)) (funext fun j => by rw [← coe_int, e, coe_int])) i)

def form (j : σ ⊕ Unit) (i : Fin n) : ZMod p := ρ (E.int (Pi.single i 1) j)

omit [Fintype σ] [DecidableEq σ] in
theorem form_dot (j) (v : Fin n → ℤ) : E.form ρ j ⬝ᵥ (v ·) = ρ (E.int v j) := by
  conv_rhs => rw [pi_eq_sum_univ' v]; simp only [map_sum, map_zsmul]
  simp [form, dotProduct, mul_comm]

omit [Fintype σ] [DecidableEq σ] in
theorem form_mem (has : ∀ a : 𝓞 (Fld n), 𝕜.Has (embeddingInAlgebraicClosure₂ n a) (ρ a)) (j) : E.form ρ j ∈ linearResidues 𝕜 1 := by
  refine ⟨_, fieldEmb_mem_linearAt_iff.2 fun c => funext fun i => ?_, fun _ => has _⟩
  have s j : (fun i => ((Pi.single j 1 : Fin n → ℤ) i : ℚ)) = Pi.single j 1 := by ext; simp [Pi.single_apply]
  have := congrFun (E.linear c (Pi.single i 1)) j
  rw [pi_eq_sum_univ' (_ *ᵥ _)] at this
  simp only [map_sum, map_smul] at this
  simpa [coe_int, s, vecMul, dotProduct, Algebra.smul_def, mul_comm] using this

theorem exists_slides (index : ∀ x, ∃ z, E.int z = N • x) (unit : (N : ZMod p) ≠ 0) (unit' : (N' : ZMod p) ≠ 0) {g} (int : finiteGL g ∈ integralGL (Fin n))
    {u a b : 𝓞 (Fld n)} (za : ρ a = 0) (nb : ρ b ≠ 0) (hu : u * a = (p : ℕ) * b) :
    ∃ (c : Crossing n p) (k : ZMod p) (r : Option σ → Fin n → ZMod p), c.g = g ∧ k ≠ 0 ∧ E.form ρ (.inr ()) = k • (c.α · : _ → ZMod p) ∧ LinearIndependent (ZMod p) r ∧
      ((∀ y, ρ y = 0 → ((p : ℕ) : 𝓞 (Fld n)) ∣ y * u) → ∀ (x : σ → ZMod p) (o : σ → 𝓞 (Fld n)), ∃ S Z : Matrix _ _ ℤ, S = N' • Z ∧
        inRing ℚ S = E.mat (column fun j => N' * N * ((x j).val * u + (p : ℕ) * o j)) ∧ S * S = 0 ∧ c.α ᵥ* S = 0 ∧
        (∀ v, c.α ⬝ᵥ v = 0 → ∀ i, ((S *ᵥ v) i : ZMod p) = 0) ∧ ((c.π + S *ᵥ c.π) · : _ → ZMod p) = chart r x) := by
  obtain ⟨f, lift⟩ := Module.projective_lifting_property (Int.castAddHom (ZMod p)).toIntLinearMap ρ.toAddMonoidHom.toIntLinearMap ZMod.intCast_surjective
  replace lift y : (f y : ZMod p) = ρ y := congr($lift y)
  obtain ⟨s, sec⟩ : ∃ s : _ →+ _, ∀ x, E.int (s x) = N • x := by
    choose s h using index; exact ⟨.mk' s fun _ _ => E.int_injective (by simp only [map_add, h, smul_add]), h⟩
  obtain ⟨α, dot⟩ : ∃ α : Fin n → ℤ, ∀ v, α ⬝ᵥ v = f (E.int v (.inr ())) := ⟨fun i => f (E.int (Pi.single i 1) (.inr ())), fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v]; simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
    simp [dotProduct, mul_comm]⟩
  have ne : ((α ⬝ᵥ s 1 : ℤ) : ZMod p) ≠ 0 := by rw [dot, lift, sec]; simpa
  obtain ⟨c, k, rfl, rfl⟩ := exists_crossing_of p int (α := α) (by rintro rfl; simp at ne)
  simp only [smul_dotProduct, smul_eq_mul] at dot ne
  have k0 : (k : ZMod p) ≠ 0 := left_ne_zero_of_mul (Int.cast_mul (α := ZMod p) .. ▸ ne)
  have val v : ρ (E.int v (.inr ())) = k * (c.α ⬝ᵥ v : ℤ) := by rw [← lift, ← dot, Int.cast_mul]
  have kill (y : 𝓞 (Fld n)) (x : σ → 𝓞 (Fld n)) : c.α ⬝ᵥ s (y • Sum.elim x (0 : Unit → _)) = 0 := (mul_eq_zero_iff_left (a := k) (by rintro rfl; simp at k0)).1 (by rw [dot, sec]; simp)
  let T (x : σ → 𝓞 (Fld n)) (i) : ZMod p := N' * s (E.int c.π (.inr ()) • Sum.elim x 0) i
  have deep (y i) : (s ((p : ℕ) • y) i : ZMod p) = 0 := by rw [map_nsmul]; simp
  have sum (x : σ → ZMod p) (o : σ → _) : T (fun j => (x j).val * u + (p : ℕ) * o j) = ∑ j, x j • T (Pi.single j u) := by
    let T' : _ →+ _ := .mk' T fun x y => by ext; simp only [T, Pi.add_apply, ← mul_add, ← Int.cast_add]; rw [← Pi.add_apply, ← map_add, ← smul_add, ← Sum.elim_add_add, add_zero]
    refine (congrArg T' (show _ = ∑ j, (x j).val • Pi.single j u + (p : ℕ) • o by funext j; simp [Pi.single_apply, -ZMod.natCast_val])).trans ?_
    simp only [map_add, map_sum, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]; simp [T']
  refine ⟨c, k, fun o => o.elim (c.π ·) fun j => T (Pi.single j u), rfl, k0, funext fun i => by simp [form, val], Fintype.linearIndependent_iff.2 fun x z => ?_, fun dvd x o => ?_⟩
  · simp only [Fintype.sum_option, Option.elim, ← sum _ 0, Pi.zero_apply, mul_zero, add_zero] at z
    have first : x none = 0 := by
      have := congrArg ((c.α · : _ → ZMod p) ⬝ᵥ ·) z
      change _ ⬝ᵥ (_ + (N' : ZMod p) • fun i => (s _ i : ZMod p)) = _ at this
      simpa only [dotProduct_add, dotProduct_smul, cast_dot, kill, c.dot, dotProduct_zero, Int.cast_zero, smul_zero, add_zero, Int.cast_one, smul_eq_mul, mul_one, mul_zero] using this
    refine Option.rec first fun j => ?_
    choose w e using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_eq_zero_iff_left unit').1 (congrFun (by rwa [first, zero_smul, zero_add] at z : T _ = 0) i))
    have := congrFun (congrArg E.int (show s _ = (p : ℤ) • w from funext e)) (.inl j)
    simp only [sec, natCast_zsmul, map_nsmul, Pi.smul_apply, Sum.elim_inl, smul_eq_mul] at this
    have : N * E.int c.π (.inr ()) * (x j).val * b = E.int w (.inl j) * a := mul_left_cancel₀ (Nat.cast_ne_zero.2 p.2.ne_zero) (by
      linear_combination a * this - N * E.int c.π (.inr ()) * (x j).val * hu)
    simpa [za, nb, unit, val, c.dot, k0, -ZMod.natCast_val, ZMod.natCast_zmod_val] using congrArg ρ this
  obtain ⟨Z, e⟩ := E.exists_int_mat (fun x => ⟨_, sec x⟩) (column fun j => (x j).val * u + (p : ℕ) * o j)
  have app v : Z *ᵥ v = s (E.int v (.inr ()) • Sum.elim (fun j => (x j).val * u + (p : ℕ) * o j) 0) := E.int_injective (funext fun j => RingOfIntegers.ext (by
    rw [E.int_mulVec e, sec]; simp [column, mulVec, dotProduct, vecMulVec_apply, -nsmul_eq_mul]; simp; exact .inl (mul_comm ..)))
  refine ⟨_, Z, rfl, ?_, ext_iff_mulVec.2 fun v => ?_, dotProduct_eq _ _ fun v => ?_, fun v z i => ?_, ?_⟩
  · rw [map_nsmul, show inRing ℚ Z = _ from e, ← map_nsmul]; congr 1
    ext (i | _) (j | _) <;> simp [column, vecMulVec_apply, -nsmul_eq_mul, -ZMod.natCast_val]; ring
  · simp only [← mulVec_mulVec, smul_mulVec, app, map_nsmul, sec]; simp
  · rw [← dotProduct_mulVec, smul_mulVec, dotProduct_smul, app, kill]; simp
  · obtain ⟨y, e⟩ := dvd _ ((val v).trans (by simp [z]))
    rw [smul_mulVec, app, show E.int v (.inr ()) • _ = (p : ℕ) • Sum.elim (fun j => (x j).val * y + E.int v (.inr ()) * o j) (0 : Unit → _) from
      funext (Sum.rec (fun j => by dsimp; linear_combination (x j).val * e) (by simp)), Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, deep, mul_zero]
  · simp only [chart, Option.elim, ← sum x o, smul_mulVec, app]; ext; simp [T]

end Coords

theorem linearResidues_eq {g h : GL (Fin n) 𝔸} (s : IsStable g) (t : IsStable h) (a : Agree p g h) : linearResidues 𝕜 g = linearResidues 𝕜 h := by
  have : linearAt g = linearAt h := by ext; simp [mem_linearAt, show ∀ c, multAt h c = multAt g c by simpa using s.mul_multAt_of_real t (A := 1) (by simp [a.real_eq])]
  ext; change (∃ b ∈ linearAt g, _) ↔ _; rw [this]; rfl

theorem exists_lifts {g h : GL (Fin n) 𝔸} {γ : GL (Fin n) ℤ} {α : Fin n → ℤ} (m : h ∈ linearGL n) (l : (α · : _ → ZMod p) ∈ linearResidues 𝕜 1) (e : α ᵥ* γ.1 = α)
    (a : Agree p g (h * ratGL (intGL γ))) : ∃ x, 𝕜.Lifts g α x := by
  obtain ⟨b, k, has⟩ := l
  refine ⟨⟨_, _⟩, ⟨(isStable_of_mem m).mul_rat _, (isStable_of_mem m).vecMul_mem (linearAt_of_mem m ▸ k) (intGL γ)⟩, a, fun i => ?_⟩
  change 𝕜.Has (∑ j, b j * ((γ.1 j i : ℚ) : Qbar)) _
  rw [← e]; simpa [vecMul, dotProduct, intGL] using has_sum fun j => has_mul (has j) (𝕜.has_int (γ.1 j i))

end FormsAsCovers.Blur.Gauss
