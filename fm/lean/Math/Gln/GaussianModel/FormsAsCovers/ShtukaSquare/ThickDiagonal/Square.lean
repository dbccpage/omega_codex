import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Shtukas
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.LengthBound
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.ThinLayers
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Main

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Square
open Grand.Variety (late)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground Tower)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem Square.Models.layers {S : Square L n} [NeZero S.d] {K : Type} [OpField K] [Variety.Consts K S.F] [Variety.Serves K S.F] {X : Tower K S.F late (Fin 2) S.d}
    (h : S.Models X) (roots : S.HasRoots) (grows : S.Grows) (scalars : S.HasScalars) (swaps : S.HasSwaps) :
    ∃ N, S.IsGeneric N ∧ ∀ A, S.HasDegreeHalving A → S.HasVolumes A → S.HasThinLayers N A ∧ ∀ᶠ t₁ in atTop, S.LayersAt A t₁ ∧ S.IsReduced A t₁ := by
  obtain ⟨𝒦, bounds⟩ := h.exists_fibre roots
  have grows' : (affine roots).Grows := Grows.affine roots grows
  have agrees : 𝒦.Agrees := Fibre.Bounds.agrees bounds (NeZero.ne S.d) (affine_nested roots) grows'
  refine ⟨_, Fibre.Agrees.isGeneric agrees grows, fun A trade volumes => ?_⟩
  have large := Fibre.eventually_large (Fibre.Agrees.isFlat agrees grows' (scalars.affine roots) (h.solves.affine roots))
    (Fibre.Agrees.hasVolumes agrees grows' (volumes.affine roots)) (trade.affine roots) (NeZero.ne S.d)
  obtain ⟨_, _, _, k⟩ := large.exists
  exact ⟨k.hasThinLayers swaps, large.mono fun _ ⟨_, _, k⟩ => ⟨(k.layersAt (swaps.affine roots)).of_affine roots, (k.isReduced (swaps.affine roots)).of_affine roots⟩⟩

variable {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)] (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

set_option maxHeartbeats 800000

theorem hasImage : Image.HasImage (Q.square mem).whole M.X.geometry.toSpace (Q.square mem).snd :=
  have h := Q.isSquare.hasImage_prod
  { mul_mem := (Q.square mem).mul_mem
    copy_mem := (Q.square mem).copy_mem
    nonneg m := h.nonneg m.1
    generate := h.generate
    empty := h.empty
    snd_mem m := (Q.mem_sec₁ mem m).2
    swaps := h.swaps
    image p := (h.image p).imp fun _ k => ⟨k.1, fun 𝓓 𝓢 x y z => (k.2 𝓓 𝓢 x y fun p m => ⟨(z p m).1, (z p m).2.1⟩).imp fun _ i => ⟨i.1, i.2, i.3, i.4, i.5, i.6⟩⟩ }

theorem isPure : (Q.square mem).IsPure := (models Q mem).isPure

theorem exists_generic : ∃ N, (Q.square mem).IsGeneric N ∧ (Q.square mem).IsLeast N ∧ ∀ B, (Q.square mem).HasDegreeHalving B → (Q.square mem).HasVolumes B →
    (Q.square mem).HasThinLayers N B ∧ ∀ᶠ t₁ in atTop, (Q.square mem).LayersAt B t₁ ∧ (Q.square mem).IsReduced B t₁ := by
  have vol (t) (p : t > 0) : M.X.geometry.len (M.X.geometry.Γ t) = M.X.tower.v * t ^ (2 * frank n - 2) := by simpa using M.X.len_Γ p
  obtain ⟨N, generic, h⟩ := (models Q mem).layers (hasRoots Q mem) (grows (hasImage Q mem) M.X.ample M.X.tower.v_pos.le vol) (Q.hasScalars mem) (Q.hasSwaps mem)
  exact ⟨N, generic, generic.isLeast (hasImage Q mem) M.X.ample M.X.tower.v_pos.le vol, h⟩

theorem hasMonomials {a : Chain n → ℝ} (settles : NearlyContainsFixedTheta γ) (rows : HasRows V a) (orders : HasOrders Q mem a) (decides : Skoda.Decides (Q.square mem) 𝓖) : (Q.square mem).HasMonomials :=
  (hasThetas Q mem settles rows orders).hasMonomials (hasRoots Q mem) decides

end FormsAsCovers.Blur.Diagonal
