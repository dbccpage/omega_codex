import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.TotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.ProductWithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Main

noncomputable section
namespace FormsAsCovers.Summit.Total
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField
open Real (exp exp_pos)
open GaussianFoundations (Lin World)
open _root_.FormsAsCovers.Summit.Exact (IsBase Positions moved)
open _root_.FormsAsCovers.Summit.Cover (HasNumbers)

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {L : Lin} [World L] [Arith L] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

local notation "𝔷" => fun p => Chain.z (Pair.det (Prod.fst (place T p)))
local notation "𝔷′" => fun p => Chain.z (Chain.mirror (Pair.det (Prod.fst (place T p))))

def bandClass (s : ℝ) : T.P → ℝ := exp (-s) • 𝔷 + 𝔷′

theorem antitone_bandClass : Antitone T.bandClass := fun _ _ l p => by have := (T.place p).1.det.z_nonneg; dsimp [bandClass]; gcongr

variable {T} in
theorem pseudo_of_numbers {C s : ℝ} {G} (h : HasNumbers 𝔷 𝔷′ (C * exp (-s)) C G) (pos : 0 < C) (A : T.counted.Atlas) : A.model.Pseudo ((4 * C) • T.bandClass s - G) :=
  (T.arePencils.pseudo (X := A.model) rfl h (by positivity) pos).mono (le_of_eq (by rw [bandClass, smul_add, smul_smul, mul_assoc]))

theorem eventually_numbers : ∀ᶠ o in atTop, ∀ {Q : Type} [Divisors Q] {c : Q → Chain (Graph.base n)} {υ Z}, IsBase o c υ Z → ∃ M, ∃ C > 0, ∀ s, ∃ m,
    HasNumbers 𝔷 𝔷′ (C * exp (-s)) C m ∧ ∀ q p, c q = (Exact.scale (-s) (T.place p).1).det → exp (-s) * |Z q| ≤ m p + M * |exp (-s) * υ q| := by
  obtain ⟨j, C, pos, h⟩ := T.isSurface.exists_majorant
  filter_upwards [eventually_ge_atTop j] with o le Q _ c υ Z ⟨_, M, bound⟩
  refine ⟨|M| + 1, (|M| + 1) * C, by positivity, fun s => ?_⟩
  obtain ⟨m, k, l⟩ := h (Exact.shrink _ (-s))
  rw [show 𝔸.absDet (Exact.shrink (Graph.base n) (-s)).1 = exp (-s) from
    (Real.exp_log (𝔸.absDet_pos _)).symm.trans (congrArg exp (neg_injective Exact.shrink_position))] at k
  refine ⟨(exp (-s) * (|M| + 1)) • m, ?_, fun q p e => ?_⟩
  · convert k.smul (t := exp (-s) * (|M| + 1)) (by positivity) using 1 <;> field_simp
  have z : 0 ≤ m p := k.nonneg p
  grw [(bound q _ z fun f => e ▸ (l p f).trans (mul_le_mul_of_nonneg_right (f.gauge_mono le) z)).trans
    (mul_le_mul_of_nonneg_right (show M ≤ |M| + 1 by linarith [le_abs_self M]) (by positivity)), abs_mul, Real.abs_exp]
  dsimp; linarith

theorem eventually_pseudo : ∀ᶠ o in atTop, ∀ {k} {Z : Positions T.P k → ℝ}, IsBase o (moved k (T.place · |>.1) · |>.det) 0 Z → ∃ C > (0 : ℝ), ∀ s,
    letI W := exp (-s) • Z ∘ Exact.place k (-s)
    (∀ A : T.counted.Atlas, A.model.Pseudo ((4 * C) • T.bandClass s - W)) ∧ (IsConvex Z → 0 ≤ Z → HasNumbers 𝔷 𝔷′ (C * exp (-s)) C W) := by
  filter_upwards [T.eventually_numbers] with o h k Z base
  obtain ⟨M, C, pos, h⟩ := h base
  refine ⟨C, pos, fun s => ?_⟩
  obtain ⟨m, num, l⟩ := h s
  have le : exp (-s) • Z ∘ Exact.place k (-s) ≤ m := fun p =>
    (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans ((l (Exact.place k (-s) p) p rfl).trans_eq (by simp))
  exact ⟨fun A => (pseudo_of_numbers num pos A).mono (sub_le_sub_left le _), fun c z =>
    T.arePencils.of_le num ((Exact.pulls_place _ c).const_mul (exp_pos _).le) (fun _ => mul_nonneg (exp_pos _).le (z _)) le⟩

theorem eventually_isWall : ∀ᶠ o in atTop, ∀ {k} {Z : Positions T.P k × ℝ → ℝ}, IsBase o (fun x : _ × ℝ => (moved k (T.place · |>.1) x.1).det) Prod.snd Z →
    IsConvex Z → 0 ≤ Z → ∃ K : ℝ, ∃ C > (0 : ℝ), ∀ (A : T.counted.Atlas) s, ∃ t ∈ Set.Icc 0 K,
      A.model.line.IsWall (C • T.bandClass s ∘ Prod.fst) (t • FormsAsCovers.Near.Line.pt) fun x => exp (-s) * Z (Exact.place k (-s) x.1, exp s * x.2) := by
  filter_upwards [T.eventually_numbers] with o h k Z base c z
  obtain ⟨M, C, pos, h⟩ := h base
  refine ⟨2 * M, 4 * C, by positivity, fun A s => ?_⟩
  obtain ⟨m, num, l⟩ := h s
  refine (pseudo_of_numbers num pos A).exists_wall ?_ (fun _ => mul_nonneg (exp_pos _).le (z _)) fun x => ?_
  · exact .const_mul ((Exact.pulls_thin (exp s)⁻¹ ((Exact.pulls_place (-s)).map c)).congr (by simp [Exact.thin])) (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans ((l (Exact.place k (-s) x.1, _) x.1 rfl).trans_eq (by simp [Real.exp_neg]))

theorem isWall_abs {C s : ℝ} {u} (h : Summit.Cover.IsSized (fun p => (T.place p).1.det) (C * exp (-s)) C u) (pos : 0 < C) (A : T.counted.Atlas) :
    A.model.IsWall ((4 * C) • T.bandClass s) 0 |u| :=
  have c : IsConvex |u| := Divisors.sup_mem (Divisors.unit_mem h.mem) (Divisors.unit_mem (neg_mem h.mem))
  .of_le c (abs_nonneg u) (pseudo_of_numbers (T.arePencils.numbers ⟨c, abs_nonneg u, h.le.imp fun _ => .imp_right fun l p => (l p).trans_eq (add_assoc ..)⟩ (by positivity)) pos A)

end FormsAsCovers.Summit.Total
