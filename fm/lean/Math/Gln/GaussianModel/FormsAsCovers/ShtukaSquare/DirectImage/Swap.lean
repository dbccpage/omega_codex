import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Main

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Image

variable {K F J J' : Type} [OpField K] [OpField F] [Consts K F] {d : ℕ} {U : Ultrafilter J} {U' : Ultrafilter J'}

theorem pos_swap {t : Fin 2 → ℚ} : Pos (t ∘ Fin.rev) ↔ Pos t := Fin.rev_surjective.forall (p := fun j => 0 < t j) |>.symm

theorem monomial_swap (t : Fin 2 → ℚ) : monomial d (t ∘ Fin.rev) = monomial d t := Equiv.prod_comp Fin.revPerm fun j => (t j : ℝ) ^ d

def Tower.swap (X : Tower K F U (Fin 2) d) : Tower K F U (Fin 2) d :=
  { X with
    pad := fun t => X.pad (t ∘ Fin.rev)
    finite := fun _ => X.finite _
    empty := fun n => X.empty (mt pos_swap.1 n)
    stable := fun {t} p => monomial_swap t ▸ X.stable (pos_swap.2 p)
    mul := fun a t => X.mul (pos_swap.2 a) (pos_swap.2 t)
    scalars := fun t => X.scalars (t ∘ Fin.rev)
    scalar := X.scalar
    smul := fun p => X.smul (pos_swap.2 p)
    generate := fun a t p l => X.generate (pos_swap.2 a) (pos_swap.2 t) p (l.trans_eq (congrArg _ (monomial_swap _).symm)) }

theorem excess_flip (μ : ℝ) (N A A' B B' : Set F) : excess K μ (tens N (tens A A')) (od '' tens B B') = excess K μ (tens N (tens A' A)) (od '' tens B' B) ∧
    excess K μ (tens (tens A A') N) (od '' B) = excess K μ (tens (tens A' A) N) (od '' B) := by
  have copy (g g' : 𝔖) (N A B : Set F) : excess K μ (tens N A) (od '' B) = excess K μ (tens ((g • ·) '' N) ((g' • ·) '' A)) (od '' ((g' • ·) '' B)) := by
    let k : 𝔖 := GaussianFoundations.TestsBoundedBy.halves.permCongr (.sumCongr g g')
    have a (s : F) : k • ev s = ev (g • s) := (move_smul _ (by simp [k, GaussianFoundations.TestsBoundedBy.even]) s).symm
    have b (s : F) : k • od s = od (g' • s) := (move_smul _ (by simp [k, GaussianFoundations.TestsBoundedBy.odd]) s).symm
    rw [← excess_copy k]; simp only [tens_eq, image_image2, image2_image_left, image2_image_right, image_image, smul_mul', a, b]
  obtain ⟨g, a, b, -⟩ := exists_swap _ _ even_ne_odd
  have e (A A' : Set F) : (g • ·) '' tens A A' = tens A' A := by
    simp only [tens_eq, image_image2, smul_mul']; exact image2_comm fun _ _ => (congrArg₂ _ (smul_move a _) (smul_move b _)).trans (commute_evenEmbedding_oddEmbedding ..).symm
  exact ⟨by simpa [e] using copy 1 g N (tens A A') (tens B B'), by simpa [e] using copy g 1 (tens A A') N B⟩

variable [NeZero d] [Serves K F] {X : Polarised K Unit d} {x y : X.F →ₒ F} (h : letI : Consts X.F F := ⟨x⟩; IsSquare K y) (k : letI : Consts X.F F := ⟨y⟩; IsSquare K x)

include k in
theorem IsSquare.hasImage_swap : letI : Consts X.F F := ⟨x⟩
    HasImage (h.prod X.tower (U := late) tendsto_id tendsto_id).space₂.swap X.geometry.toSpace (UltraPower.map late y) := by
  have scalars (a b) : image2 (fun c c' => y c * x c') (X.tower.scalars a) (X.tower.scalars b) = image2 (fun c c' => x c * y c') (X.tower.scalars b) (X.tower.scalars a) :=
    (image2_congr fun c m _ _ => ((X.tower.scalar m).map y).commute _).trans (image2_swap ..)
  let X₂ := letI : Consts X.F F := ⟨x⟩; h.prod X.tower (U := late) tendsto_id tendsto_id
  let _ : Consts X.F F := ⟨y⟩
  have main := k.hasImage (X₂ := X₂.swap)
    ⟨fun a _ _ t p => (k.terms X.tower tendsto_id tendsto_id tendsto_fst_pairFilter tendsto_snd_pairFilter a t p).mono fun _ l => l.mono fun _ => (excess_flip ..).1.trans_le,
      fun _ => (scalars ..).le⟩
    ⟨fun a _ _ t p => (k.terms X.tower tendsto_fst_pairFilter tendsto_snd_pairFilter tendsto_id tendsto_id a t p).mono fun _ l => l.mono fun _ => (excess_flip _ _ _ _ _ ∅).2.trans_le,
      fun _ => (scalars ..).ge⟩
  change HasImage X₂.space₂.swap _ _
  clear_value X₂
  have rev (a b : ℝ) : ![a, b] ∘ Fin.rev = ![b, a] := by ext i; fin_cases i <;> rfl
  have sec (a : Fin 2 → ℝ) : X₂.swap.𝒜 a = X₂.𝒜 (a ∘ Fin.rev) := SetLike.ext fun s =>
    (Fin.rev_injective.surjective_comp_right.forall (p := fun t => ∀ ξ ∈ X₂.Γ t, s • ξ ∈ X₂.Γ (a ∘ Fin.rev + t))).symm
  have this (𝒮 Γ m f) (a : X₂.swap.sec₂ = 𝒮) (b : X₂.swap.space₂.Γ = Γ) :
      HasImage (𝒮 := 𝒮) { X₂.swap.space₂ with Γ := Γ, smul_mem := @m, finite := f } X.geometry.toSpace (UltraPower.map late y) := by subst a b; exact main
  exact this _ _ _ _ (funext fun D => (sec _).trans (congrArg _ (rev ..))) (funext fun D => congrArg X₂.Γ (rev D.1 D.2))

end FormsAsCovers.Blur.True
