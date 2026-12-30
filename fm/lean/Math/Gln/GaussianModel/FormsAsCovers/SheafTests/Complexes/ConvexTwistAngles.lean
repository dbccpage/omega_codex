import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.FormTorsion

noncomputable section
namespace FormsAsCovers.Tests.Mods
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Real
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g g' a : G} {M N X Y : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ ε : ℝ}

theorem ext_res' (y : Form 𝒜) (M : 𝔸.Mod R) : IsExt ((tw (-y.g)).obj M) M ((tw (-y.g)).obj (res y M)) :=
  ((ext_res y M).map (tw (-y.g))).iso₂ (twAdd M rfl ≪≫ twZero M (add_neg_cancel _))

def IsKoszul (g : G) (n : ℕ) (N : ℕ → 𝔸.Mod R) : Prop := (∀ k ≥ n, IsZero (N k)) ∧ ∀ k, IsExt ((tw (-g)).obj (N k)) (N k) (N (k + 1))

theorem IsKoszul.tail {n} {N : ℕ → 𝔸.Mod R} (h : IsKoszul g (n + 1) N) : IsKoszul g n fun k => N (k + 1) := ⟨fun _ _ => h.1 _ (by omega), fun _ => h.2 _⟩

theorem IsKoszul.ext {n} {N : ℕ → 𝔸.Mod R} (h : IsKoszul g n N) {a b : G} (e : -g + a = b) :
    IsExt ((tw b).obj (N 0)) ((tw a).obj (N 0)) ((tw a).obj (N 1)) := ((h.2 0).map (tw a)).iso₁ (twAdd _ e)

theorem Covers.koszul {l} (h : Covers l M.obj) (d : ∀ y ∈ l, y.g = g) : ∃ N, N 0 = M ∧ IsKoszul g l.length N := by
  induction l generalizing M with
  | nil => have z := FinPart.isZero_iff.2 h.isZero; exact ⟨fun _ => M, rfl, fun _ _ => z, fun _ => .zero_id (Functor.map_isZero _ z) _⟩
  | cons y l ih =>
    obtain ⟨rfl, d⟩ := List.forall_mem_cons.1 d
    obtain ⟨N, e, z, t⟩ := ih (M := (tw (-y.g)).obj (res y M)) (h.tail (fun _ n => (nil_cone' n _).twist) (nil_cone ..).twist) d
    refine ⟨fun | 0 => M | k + 1 => N k, rfl, fun | k + 1, l => z k (by simpa using l), ?_⟩
    rintro (_ | k)
    exacts [(ext_res' y M).iso₃ (eqToIso e.symm), t k]

theorem IsKoszul.below {n} {N : ℕ → 𝔸.Mod R} (h : IsKoszul g n N) (k : ∀ j < n, σ.below (θ + j * π) ((tw (a - (j + 1) • g)).obj (N 0))) :
    σ.below θ ((tw a).obj (N 0)) := by
  induction n generalizing N with
  | zero => exact .zero (Functor.map_isZero _ (h.1 0 le_rfl))
  | succ n ih =>
    refine (h.ext (by module)).below₂ ((k 0 n.succ_pos).mono (by simp)) (ih h.tail fun j l => ?_)
    exact (h.ext (by module)).rot.below₂ (k j (by omega)) (σ.below_shift_one.2 ((k (j + 1) (by omega)).mono (by push_cast; linarith)))

theorem raises_nsmul (h : σ.Raises σ.toSlicing (tw g).obj ε) (n : ℕ) : σ.Raises σ.toSlicing (tw (n • g)).obj (n * ε) := by
  induction n with
  | zero => exact fun _ M b => (b.mono (by simp)).of_iso (twZero M (by simp)).symm
  | succ n ih => exact ((ih.comp h).of_iso fun M => twAdd M (succ_nsmul g n).symm).mono (by push_cast; linarith)

theorem lowers_of_raises (h : σ.Raises σ.toSlicing (tw (-g)).obj ε) : σ.Lowers σ.toSlicing (tw g).obj ε := fun θ M a =>
  σ.above_iff.2 fun N b => ((Perp.map_iff (tw g)).2 (((h b).mono (by linarith)).perp a le_rfl)).of_iso (twAdd N rfl ≪≫ twZero N (neg_add_cancel g)) (.refl _)

def IsMild (σ : Stability (𝔸.Mod R)) : Prop := σ.Raises σ.toSlicing (tw (-𝔸.h)).obj (π / 8)

end Mods

namespace Ample
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Real Mods
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g g' a : G} {M N X Y : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ ε : ℝ} [Module ℝ G] (A : Ample 𝔸)

theorem koszul (h : g ∈ A.nef) (M : 𝔸.Mod R) : ∃ N, N 0 = M ∧ IsKoszul g (r + 1) N := by
  obtain ⟨s, d, n⟩ := A.sections h
  simpa using (covers_ofFn n M.obj).koszul (List.forall_mem_ofFn_iff.2 d)

theorem mono {c c' : ℝ} (h : c • 𝔸.h - g ∈ A.nef) (l : c ≤ c') : c' • 𝔸.h - g ∈ A.nef := by
  convert add_mem h (A.nef.smul_mem (sub_nonneg.2 l) A.mem) using 1; module

theorem exists_small (g : G) : ∃ n : ℕ, 0 < n ∧ 𝔸.h - (n : ℝ)⁻¹ • g ∈ A.nef := by
  obtain ⟨c, h⟩ := A.absorbs g
  obtain ⟨n, l⟩ := exists_nat_ge c
  refine ⟨n + 1, n.succ_pos, ?_⟩
  have := A.nef.smul_mem (r := ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity) (A.mono h (c' := (n + 1 : ℕ)) (by push_cast; linarith))
  rwa [smul_sub, inv_smul_smul₀ (by positivity)] at this

variable (m : IsMild σ)
include m

private theorem step (h : g ∈ A.nef) (e : g + g' = 𝔸.h) (b : σ.below θ M) (k : ∀ i ≤ r, σ.below (θ + 1) ((tw (i • g')).obj M)) (j : ℕ) :
    σ.below θ ((tw (j • g)).obj M) := by
  obtain ⟨N, rfl, K⟩ := A.koszul h M
  induction j using Nat.strong_induction_on with | _ j ih =>
  obtain _ | j := j
  · exact b.of_iso (twZero _ (by simp)).symm
  refine K.below fun n l => ?_
  obtain c | c := le_or_gt n j
  · obtain ⟨i, rfl⟩ := exists_add_of_le c
    rw [show (n + i + 1) • g - (n + 1) • g = i • g by module]
    exact (ih i (by omega)).mono (le_add_of_nonneg_right (by positivity))
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt c
    refine ((raises_nsmul m (i + 1) (k (i + 1) (by omega))).of_iso (twAdd _ (by rw [← e]; module))).mono ?_
    push_cast; nlinarith [two_le_pi, i.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]

private theorem raises_small (h : g ∈ A.nef) (h' : 𝔸.h - g ∈ A.nef) (b : σ.below θ M) (j : ℕ) : σ.below θ ((tw (j • g)).obj M) := by
  have ev (X : 𝔸.Mod R) : ∀ᶠ n : ℕ in .atTop, σ.below (θ + n) X :=
    let ⟨t, b⟩ := σ.exists_below X; (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t - θ)).mono fun _ _ => b.mono
  obtain ⟨n, k⟩ := ((Set.finite_Iic r).eventually_all.2 fun i _ => (ev ((tw (i • g)).obj M)).and (ev ((tw (i • (𝔸.h - g))).obj M))).exists
  refine step A m h (add_sub_cancel ..) b (fun i l => ?_) j
  induction n with
  | zero => exact (k i l).2.mono (by simp)
  | succ n ih =>
    have b := b.mono (le_add_of_nonneg_right n.cast_nonneg)
    rw [Nat.cast_succ, ← add_assoc] at k
    exact ih fun i _ => ⟨step A m h (add_sub_cancel ..) b (fun i l => (k i l).2) i, step A m h' (sub_add_cancel ..) b (fun i l => (k i l).1) i⟩

theorem below (h : g ∈ A.nef) (b : σ.below θ M) : σ.below θ ((tw g).obj M) := by
  obtain ⟨n, p, s⟩ := A.exists_small g
  have := raises_small A m (A.nef.smul_mem (by positivity) h) s b n
  rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)] at this

theorem lowers (h : 𝔸.h - g ∈ A.nef) : σ.Lowers σ.toSlicing (tw g).obj (π / 8) :=
  lowers_of_raises fun _ M b => (m (A.below m h b)).of_iso (twAdd M (by abel))

theorem avoids_cuts {K : Form 𝒜} (h : K.g ∈ A.nef) (s : 𝔸.h - K.g ∈ A.nef) (c : σ.Cuts θ X M Y) (k : Avoids K M.obj) : Avoids K X.obj ∧ Avoids K Y.obj := by
  suffices Avoids K X.obj from ⟨this, (avoidsClass K).fin.ext₃ c.isExt this k⟩
  obtain ⟨f, p, t⟩ := FinPart.isExt_iff.1 c.isExt
  obtain ⟨u, -, n⟩ := nine t (t.map (𝔸.twist R K.g)) (comp_times (x := K.cen) f)
  let C : 𝔸.Mod R := ⟨cone u, fin_cone Y.property u⟩
  have e : IsExt Y ((tw K.g).obj Y) C := FinPart.isExt_iff.2 (ext_cone u)
  have n : IsExt (res K X) (res K M) C := FinPart.isExt_iff.2 n
  have hi : σ.above (θ - π) C := e.rot.above₂ (A.lowers m s c.above).mono (c.above.shift 1)
  have lo : σ.below θ (res K X) := (ext_res K X).rot.below₂ (A.below m h c.below) (c.below.shift 1)
  exact avoids_iff.2 (FinPart.isZero_iff.1 (lo.perp (n.inv.above₂ (hi.shift (θ := θ) (-1)) (.zero (FinPart.isZero_iff.2 (avoids_iff.1 k))))).isZero)

end FormsAsCovers.Tests.Ample
