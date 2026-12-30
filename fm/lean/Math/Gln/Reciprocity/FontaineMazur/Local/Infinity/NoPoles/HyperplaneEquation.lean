import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Defs
import Gln.Reciprocity.FontaineMazur.Local.Lattice.LinesHyperplanes

noncomputable section

open Real NumberField FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice

namespace FontaineMazurTheory.Local.Infinity.NoPoles.Large

variable {B : Base} {ι I : Type} [Fintype ι] {S : Scale I} {Ω : I → Type} (σ : InfinitePlace B.E)

section

variable {n N : ℕ} (le : n ≤ N) (M : ℕ)

variable (B) in
def lowLevel : Res B N →+* Res B n := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ le))

def mismatch (z : Res B N × ℂ) : Res B n := lowLevel B le z.1 - residue B n (nearest B σ (M * z.2))

def equation (a : Mat ι (Res B N)) (m : Reg ι (Res B N) M) : Res B n := mismatch σ le M (a * lifts m).trace

def radii : InfinitePlace B.E → ℝ := Pi.single σ (log M)

@[simp] theorem sum_radii : ∑ w, 2 * radii σ M w = 2 * log M := by simp [radii, ← Finset.mul_sum]

end

variable {σ} {f : ∀ i, Ω i → ℂ}

theorem close_nearest {a : ∀ i, Ω i → 𝓞 B.E} (h : Sized S 0 fun i x => Pi.single σ (f i x) - B.emb (a i x)) :
    S.Close (fun i x => nearest B σ (f i x)) a :=
  ⟨Sized.few ((h.sub (sized_sub_floor fun i x => Pi.single σ (f i x))).of_eq (by simp [nearest])) (small_of_nonpos (by simp))⟩

variable (σ)

theorem isAlmostHom_nearest : S.IsAlmostHom fun _ => nearest B σ :=
  have a := sized_sub_floor (S := S) (B := B) fun _ (x : ℂ × ℂ) => Pi.single σ x.1
  ⟨close_nearest ((a.sub ((a.sub a).sub (sized_sub_floor fun _ x => Pi.single σ x.2))).of_eq fun _ _ => by
    simp only [nearest, Pi.single_add, map_add]; abel)⟩

variable {n N M : I → ℕ} (le : ∀ i, n i ≤ N i)

theorem hasSmallRange_nearest_mul : Null S M f → S.HasSmallRange fun i x => nearest B σ (M i * f i x)
  | ⟨g, c, few, mild, near⟩ => by
    have small : S.Close (fun i x => nearest B σ (M i * (f i x - g i x))) fun _ _ => 0 :=
      close_nearest ⟨c, mild, fun i x w => (norm_le_pi_norm _ w).trans (by simpa [Pi.norm_single] using near i x)⟩
    exact (((isAlmostHom_nearest σ).map_add _ fun i x => M i * g i x).fewValues_of_close
      (small.fewValues_of_close_zero.add (few.map fun i z => nearest B σ (M i * z)))).of_eq fun _ _ => by congr 1; ring

theorem isAlmostHom_mismatch : S.IsAlmostHom fun i => mismatch σ (le i) (M i) :=
  .sub (isAlmostHom_of_add (by simp)) <| (isAlmostHom_of_add (θ := fun i => residue B (n i)) (by simp)).comp <|
    (isAlmostHom_nearest σ).comp (isAlmostHom_of_add (by simp [mul_add]))

variable [∀ i, NeZero (M i)] {a : ∀ i, Mat ι (Res B (N i))}

theorem close_mismatch {w : ∀ i, Ω i → Digit (Res B (N i)) (M i)} {z} (h : Reads S w z) :
    S.Close (fun i x => mismatch σ (le i) (M i) (lift (w i x))) fun i x => mismatch σ (le i) (M i) (z i x) :=
  ⟨((isAlmostHom_mismatch σ le).map_sub _ _).symm.fewValues_of_close <|
    ((hasSmallRange_nearest_mul σ h.real).map fun i a => -residue B (n i) a).of_eq fun i x => by simp [mismatch, lift, h.adic]⟩

theorem close_equation {m : ∀ i, Ω i → Reg ι (Res B (N i)) (M i)} {z} (h : ReadsMat S m z) (ha : MildMat S a) :
    S.Close (fun i x => equation σ (le i) (M i) (a i) (m i x)) fun i x => mismatch σ (le i) (M i) (a i * z i x).trace :=
  (close_mismatch σ le ((reads_lifts m).form ha)).symm.trans (close_mismatch σ le (h.form ha))

theorem isAlmostHom_lift : S.IsAlmostHom fun i (w : Digit (Res B (N i)) (M i)) => mismatch σ (le i) (M i) (lift w) :=
  ⟨(close_mismatch σ le ((reads_lift _).add (reads_lift _))).trans ((isAlmostHom_mismatch σ le).map_add _ _)⟩

theorem isAlmostHom_equation (ha : MildMat S a) : S.IsAlmostHom fun i => equation σ (le i) (M i) (a i) :=
  ((isAlmostHom_lift σ le).comp (isAlmostHom_form ha)).congr (close_mismatch σ le ((reads_lifts fun _ m => m).form ha))

theorem close_equation_act [DecidableEq ι] (ha : MildMat S a) :
    S.Close (fun i m => equation σ (le i) (M i) 1 (act 1 (a i) m)) fun i => equation σ (le i) (M i) (a i) :=
  (close_equation σ le ((reads_lifts fun _ m => m).act mildMat_one ha) mildMat_one).trans <| close_of_eq fun i m => by
    rw [one_mul, one_mul, Matrix.trace_mul_comm, equation]

theorem fewValues_mismatch_of_mem_digitSet {w : ∀ i, Ω i → Digit (Res B (N i)) (M i)} (mem : ∀ i x, w i x ∈ digitSet B σ (N i) (M i) (radii σ (M i))) :
    S.HasSmallRange fun i x => mismatch σ (le i) (M i) (lift (w i x)) := by
  choose a ball eq using mem
  have near : S.Close (fun i x => nearest B σ (B.emb (a i x) σ)) a := close_nearest <| sized_of_le fun i x v => by
    by_cases e : v = σ
    · simp [e]
    · simpa [e, radii] using ball i x v
  simp only [← eq]
  refine (close_mismatch σ le ((sized_of_le ball).reads σ N M)).fewValues_of_close ((near.few.map fun i a => -residue B (n i) a).of_eq fun i x => ?_)
  have cancel : (M i : ℂ) * (exp (-radii σ (M i) σ) : ℝ) = 1 := by
    rw [radii, Pi.single_eq_same, exp_neg, exp_log (precision_pos _)]; simp [NeZero.ne]
  simp only [mismatch, number, ← mul_assoc, cancel, one_mul, map_sub, neg_sub]; rfl

theorem maps_equation (ha : MildMat S a) : S.Maps (fun _ m => m)
    (fun i => figure false (a i) (digitSet B σ (N i) (M i) (radii σ (M i)))) fun i => almostKer (equation σ (le i) (M i) (a i)) := by
  obtain ⟨w, close, mem⟩ := ((isAlmostHom_form (M := M) ha).within_preimage (isApprox_digitSet σ N M fun i => radii σ (M i))).1
    (maps_of_mem (θ := fun _ m => m) fun _ _ h => h)
  obtain ⟨s, few, same⟩ := exists_fewValues_section <|
    ((close_mismatch σ le ((reads_lifts _).form ha)).symm.trans ((isAlmostHom_lift σ le).close close)).fewValues_of_close (fewValues_mismatch_of_mem_digitSet σ le mem)
  exact ⟨fun i x => x.1 - (s i x).1, ⟨(few.map fun _ x => x.1).of_eq fun _ _ => (sub_sub_cancel ..).symm⟩,
    fun i x => ⟨_, _, (same i x).symm, rfl⟩⟩

end FontaineMazurTheory.Local.Infinity.NoPoles.Large
