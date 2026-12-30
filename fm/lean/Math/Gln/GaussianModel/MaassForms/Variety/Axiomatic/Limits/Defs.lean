import Gln.GaussianModel.MaassForms.Variety.Degree.Main
import Gln.GaussianModel.MaassForms.Variety.Hull.Main

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {J : Type} {I : J → Type} {Ω : ∀ k, I k → Lin} [∀ k n, Tensor (Ω k n)] {ι : Type} [Fintype ι]

variable (Ω ι) in
structure Sequence where
  𝒱 : Ultrafilter J
  term (k) : Varieties (Ω k) ι
  u : J → ℝ
  pos (k) : 0 < u k

abbrev refinement {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] (𝓕 : Varieties Ω ι) (𝒱 : Ultrafilter J) (u : J → ℝ) (pos : ∀ k, 0 < u k) :
    Sequence (fun _ : J => Ω) ι := ⟨𝒱, fun _ => 𝓕, u, pos⟩

def glue (X : ∀ k n, Sys (Ω k n)) (p : Σ k, I k) : Sys (Ω p.1 p.2) := X p.1 p.2

@[simp] theorem glue_apply (X : ∀ k n, Sys (Ω k n)) (k n) : glue X ⟨k, n⟩ = X k n := rfl
theorem glue_mul (X Y : ∀ k n, Sys (Ω k n)) : glue X * glue Y = glue fun k => X k * Y k := rfl
theorem glue_pow (X : ∀ k n, Sys (Ω k n)) (m : ℕ) : glue X ^ m = glue fun k => X k ^ m := rfl
theorem glue_surjective : Function.Surjective (glue (Ω := Ω)) := fun X => ⟨fun k n => X ⟨k, n⟩, rfl⟩

namespace Sequence
variable (S : Sequence Ω ι)

def limit : Varieties (fun p : Σ k, I k => Ω p.1 p.2) ι where
  𝒰 := S.𝒱.bind fun k => (S.term k).𝒰.map (Sigma.mk k)
  unbounded := by
    choose N h using fun k => (S.term k).unbounded.out
    exact ⟨fun p => N p.1 p.2, tendsto_atTop.2 fun n =>
      show ∀ᶠ k in S.𝒱, ∀ᶠ m in (S.term k).𝒰, n ≤ N k m from .of_forall fun k => (h k).eventually_ge_atTop n⟩
  term p := (S.term p.1).term p.2
  unit p := S.u p.1 * (S.term p.1).unit p.2
  unit_pos _ := mul_pos (S.pos _) ((S.term _).unit_pos _)

theorem eventually_limit {P : (Σ k, I k) → Prop} : (∀ᶠ p in S.limit.𝒰, P p) ↔ ∀ᶠ k in S.𝒱, ∀ᶠ n in (S.term k).𝒰, P ⟨k, n⟩ := .rfl

@[simp] theorem limit_unit (k n) : S.limit.unit ⟨k, n⟩ = S.u k * (S.term k).unit n := rfl

theorem tendsto_fst : Tendsto Sigma.fst (S.limit.𝒰 : Filter (Σ k, I k)) (S.𝒱 : Filter J) :=
  tendsto_iff_eventually.2 fun _ h => S.eventually_limit.2 (h.mono fun _ h => .of_forall fun _ => h)

variable {S} {X Y : ∀ k n, Sys (Ω k n)} {f : (Σ k, I k) → ℝ} {g : J → ℝ} {c Λ : ℝ} {a : ι → ℝ} {d : J → ι → ℝ}

theorem tendsto_limit (h : ∀ᶠ k in S.𝒱, Tendsto (fun n => f ⟨k, n⟩) (S.term k).𝒰 (𝓝 (g k))) :
    Tendsto f S.limit.𝒰 (𝓝 c) ↔ Tendsto g S.𝒱 (𝓝 c) := by
  refine ⟨fun t => (closed_nhds_basis c).tendsto_right_iff.2 fun s m => ?_, fun t => tendsto_nhds.2 fun s o m => ?_⟩
  · filter_upwards [h, S.eventually_limit.1 (t.eventually_mem m.1)] with k using m.2.mem_of_tendsto
  · exact ((t.eventually_mem (o.mem_nhds m)).and h).mono fun k h => h.2 (o.mem_nhds h.1)

theorem over_limit : S.limit.Over (glue X) ↔ ∀ᶠ k in S.𝒱, (S.term k).Over (X k) := .rfl

theorem tendsto_tilt (x : S.limit.Over (glue X)) (i) (l : 0 ≤ Λ) :
    Tendsto (fun k => (S.term k).tilt (X k) i (Λ * S.u k) / S.u k) S.𝒱 (𝓝 (S.limit.tilt (glue X) i Λ)) := by
  refine (tendsto_limit ((over_limit.1 x).mono fun k x => ?_)).1 (x.tendsto_tilt i l)
  refine ((x.tendsto_tilt i (mul_nonneg l (S.pos k).le)).div_const _).congr fun n => ?_
  rw [limit_unit, div_div, mul_assoc, mul_comm _ (S.u k)]; rfl

theorem rational_limit (x : ∀ᶠ k in S.𝒱, (S.term k).Rational (X k)) (h : ∀ i, ∀ ε > 0, ∀ᶠ k in S.𝒱, (S.term k).deg (X k) i ≤ (a i + ε) * S.u k) :
    S.limit.Rational (glue X) ∧ ∀ i, S.limit.deg (glue X) i ≤ a i := by
  have o : S.limit.Over (glue X) := over_limit.2 (x.mono fun _ h => h.over)
  refine o.rational fun i Λ => le_of_forall_pos_le_add fun ε e => le_of_tendsto (tendsto_tilt o i Λ.cast_nonneg) ?_
  filter_upwards [x, h i ε e] with k x h
  have := S.pos k
  exact (div_le_iff₀ this).2 ((x.over.tilt_le_of_nat (x.tilt_le i) (by positivity)).trans h)

theorem even_limit (x : ∀ᶠ k in S.𝒱, (S.term k).Even (X k) (d k)) (t : ∀ i, Tendsto (fun k => d k i / S.u k) S.𝒱 (𝓝 (a i))) :
    S.limit.Even (glue X) a := by
  refine Over.even_of_tendsto (d := fun p i => d p.1 i / S.u p.1) (over_limit.2 (x.mono fun _ h => h.over)) (fun i => (t i).comp S.tendsto_fst)
    fun i ε e => S.eventually_limit.2 (x.mono fun k x => (x.even i _ (lt_min (mul_pos e (S.pos k)) e)).mono fun n h => ?_)
  rw [limit_unit, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (S.pos k).ne']
  exact h.mono (mul_le_mul_of_nonneg_right (min_le_left ..) ((S.term k).unit_pos n).le) (min_le_right ..)

open Classical in
theorem box_limit (x : ∀ᶠ k in S.𝒱, (S.term k).Box (X k) (d k)) (t : ∀ i, Tendsto (fun k => d k i / S.u k) S.𝒱 (𝓝 (a i))) :
    S.limit.Box (glue X) a := by
  obtain ⟨V, v⟩ := skolem.1 (x.mono fun _ h => h.exists_factors)
  refine box_of_factors (V := fun i => glue (V · i)) (fun i => even_limit (v.mono fun _ h => h.1 i) fun j => ?_) (S.eventually_limit.2 (v.mono fun _ h => h.2))
  obtain rfl | n := eq_or_ne j i
  · simpa using t j
  · simp [n]

theorem tendsto_hullIn {κ : (Σ k, I k) → ℝ} (x : S.limit.Over (glue X)) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) [∀ k n, Complete (Ω k n)] :
    Tendsto (fun k => (S.term k).hullIn (X k) (fun n => κ ⟨k, n⟩) Λ) S.𝒱 (𝓝 (S.limit.hullIn (glue X) κ Λ)) :=
  (tendsto_limit ((over_limit.1 x).mono fun _ x => Varieties.tendsto_hullIn x (fun _ => p _) l)).1 (Varieties.tendsto_hullIn x p l)

theorem incl_limit (h : ∀ᶠ k in S.𝒱, (S.term k).Incl (X k) (Y k)) : S.limit.Incl (glue X) (glue Y) :=
  fun ε e => S.eventually_limit.2 (h.mono fun _ h => h ε e)

theorem covers_limit (h : ∀ᶠ k in S.𝒱, (S.term k).Covers (X k) (Y k)) : S.limit.Covers (glue X) (glue Y) :=
  fun ε e => S.eventually_limit.2 (h.mono fun _ h => h ε e)

variable (S) in
def Tame (X : ∀ k n, Sys (Ω k n)) : Prop := ∃ C, ∀ᶠ k in S.𝒱, (S.term k).Rational (X k) ∧ ∀ i, (S.term k).deg (X k) i ≤ C * S.u k

theorem Tame.rational (x : S.Tame X) : S.limit.Rational (glue X) :=
  let ⟨C, h⟩ := x
  (rational_limit (a := fun _ => C) (h.mono fun _ h => h.1) fun i ε e => h.mono fun k h => by nlinarith [h.2 i, S.pos k]).1

theorem Tame.terms (x : S.Tame X) : ∀ᶠ k in S.𝒱, (S.term k).Rational (X k) := let ⟨_, h⟩ := x; h.mono fun _ h => h.1

theorem Tame.mul : S.Tame X → S.Tame Y → S.Tame fun k => X k * Y k := fun ⟨C, x⟩ ⟨C', y⟩ => ⟨C + C', by
  filter_upwards [x, y] with k x y
  exact ⟨x.1.mul y.1, fun i => by rw [deg_mul x.1 y.1]; linarith [x.2 i, y.2 i]⟩⟩

theorem Tame.pow (x : S.Tame X) (m : ℕ) : S.Tame fun k => X k ^ m := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m h => simpa only [pow_succ] using h.mul x

end Sequence
end
end Maass.Varieties.Printed.Limits
