import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BaseModels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceModel

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total Total.Core NumberField
open GaussianFoundations.Laurent (Op)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n}

theorem vol_box {T : Core 𝓖 𝓗 S} (full : T.IsFull) : 0 < Volume.vol full.source.numbers fun G => max (G (full.holds.half 0)) 0 + max (G (full.holds.half 1)) 0 := by
  obtain ⟨N, h⟩ := exists_legs full full.has.compositum (full.has.incl_emb · ·) none
  have pos := lead_pos full.source.𝓚 full.source.𝓢 full.source.dim (i := none) (k := 0) two_pos rfl
    (Compositum.hasBase h _ (by norm_num [Over.factors, show frank (Graph.base n) = 1 from rfl]))
  obtain ⟨c, e⟩ := full.source.𝓚.exists_num_eq full.source.𝓢 full.source.dim none (m := 0) two_pos rfl (T := Fin.elim0) nofun
  simp only [Fin.prod_univ_zero, mul_one] at e
  rw [pow_zero, mul_one, ← map_pow, e] at pos
  replace pos := pos_of_mul_pos_left pos ((div_pos_iff_of_pos_right (by positivity)).1 (full.source.R none).big).le
  obtain ⟨Q, eq, big⟩ : ∃ Q : Val (Fin 2 → ℚ) → ℝ, (∀ G, Q G = ∑ j, max (G (Pi.single j 1)) 0) ∧ Volume.vol (S.moderate.sqFactor S.two).numbers Q = 1 :=
    ⟨_, And.symm ⟨S.moderate.vol_cube S.two, fun _ => rfl⟩⟩
  have poly {E : Type} [AddCommGroup E] [Module ℚ E] (a b : E) : IsPolytope fun G : Val E => max (G a) 0 + max (G b) 0 :=
    have k (φ : E) : IsPolytope fun G : Val _ => max (G φ) 0 := by classical exact ⟨{φ, 0}, by simp, by ext; simp⟩
    (k a).add (k b)
  simp only [Fin.sum_univ_two] at eq
  have q : IsPolytope Q := funext eq ▸ poly ..
  replace big := ((S.moderate.sqFactor S.two).vol_inl S.isUnits q).trans big
  have same : Chow.map (.single (fun j => (full.source.𝓕 j).E) none) (.of fun G => Q (G.comp (.inl ..))) = .of fun G => max (G (full.holds.half 0)) 0 + max (G (full.holds.half 1)) 0 := by
    rw [Chow.map_of _ (q.comp _).toric, ← add_zero (Chow.of fun G => max _ _ + _), ← Toric.of_lin (-(full.holds.half 0 + full.holds.half 1)), ← Chow.of_add (poly ..).toric (by fun_prop)]
    refine congrArg _ (funext fun G => (eq _).trans ?_)
    change max (G (full.holds.exp _)) 0 + max (G (full.holds.exp _)) 0 = _
    change _ = max (G (-full.holds.exp _)) 0 + max (G (-full.holds.exp _)) 0 + G (-(-full.holds.exp _ + -full.holds.exp _))
    simp only [G.map_neg, G.map_add]
    linarith [max_zero_sub_max_neg_zero_eq_self (G (full.holds.exp (Pi.single 0 1))), max_zero_sub_max_neg_zero_eq_self (G (full.holds.exp (Pi.single 1 1)))]
  rw [Volume.vol, ← same, ← map_pow]
  exact lt_of_lt_of_eq (mul_pos pos (one_pos.trans_eq big.symm)) ((mul_div_assoc ..).symm.trans (congrArg (· / _) (e _).symm))

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] (T : Total 𝓖 𝓗 S) (full : T.IsFull)

theorem eventually_isBase {Y : Set (Op S.F.lin)} (B : FormsAsCovers.Near.Diagonal.Base S.two Y) : ∀ᶠ A in (T.toBase full).counted.aligned, IsBase (marked (W := (T.toBase full).counted) full.holds) B A := by
  classical
  refine ⟨fun _ => Finset.univ.image full.holds.half, (eventually_suits _ B (scales_self (W := (T.toBase full).counted) full.holds)).mono fun A s h => ?_⟩
  have m (j) := h 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨s, ⟨0, m⟩, vol_poles _ m (vol_box full)⟩

end FormsAsCovers.Summit.Prime.Yoneda
