import Gln.Motives.AbelianVarieties.Model.Table
import Gln.Motives.AbelianVarieties.Model.Tensor
import Gln.Motives.AbelianVarieties.Model.PrimeMeasureSpace
import Gln.Motives.AbelianVarieties.Shtukas.Model.Defs
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory
open MeasureTheory ModelOverPrimes
open GaussianFoundations (Lin Sheaves Places PrimeDivisors On Bdl)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut Loc redAt)
open GaussianFoundations.Integers (PrimePlace placesOver)
open FiniteCoverTheory.DivisibilityMarkings.Host (IsEmb IsProd left left_embed)
open FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees (ht_left)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {Z : Zones L}

theorem HeightedPlaceSystem.In.stage {S : Sites Z.D} [Layers S] {𝒲 : HeightedPlaceSystem} (I : 𝒲.In S) {G : Type} [Group G] [Fintype G] {r : GalQ →* G}
    {A : Finset ℕ} {cost : ℝ} {T : Table L G} (g : T.Generic r A cost) (a : ∀ ω ∈ S.good, T.At Z r A ω)
    (Ω : Type) [Finite Ω] [Nonempty Ω] : Nonempty (Scaling.Stage 𝒲 Ω r A cost) := by
  have l := left_embed (V := L)
  have li (X Y : L.Sub Unit) : left X ⊓ left Y = left (X ⊓ Y) := (l.inf X Y).symm
  have At (ω) := a _ (I.site ω).mem
  have ch {ω q} (h : 𝒲.char ω = q) : (Z.pri (I.site ω).x).p = q := (I.char_site ω).symm.trans h
  have pr (ω) : 𝒲.pri ω = Z.pri (I.site ω).x := I.prime_site ω
  exact ⟨{
    V := L.Sub Unit
    total_eq := FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.total_eq
    right := I.right Ω
    Left := TensorSquare₂.Left
    left_top := TensorSquare₂.left_top
    left_inf := TensorSquare₂.Left.inf
    indep := I.indep
    ht := extendedHeight
    ht_top := GaussianFoundations.Flag.eheight_top
    ht_sup := FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees.ht_sup_zero
    ht_cond := I.ht_cond
    R ω Δ := (I.site ω).Red Δ
    sp ω Δ := (I.site ω).red Δ
    rightAt := I.rightAt Ω
    grade ω Δ _ := (I.site ω).grade_red Δ
    right_stability ω Δ _ := I.red_right ω Δ
    indepAt ω Δ _ _ := I.indepAt ω Δ
    measurable X Y _ := I.measurable_red_inf _ X Y
    det p _ X Y h := I.det p h X Y
    neutral ω Δ _ _ _ := (I.site ω).len_red_inf_neutral Δ
    sym γ :=
      let ⟨f, e, b, c⟩ := I.sym γ
      ⟨f, e.embed, b, c, fun ω Δ _ => (I.site ω).len_red_inf_emb e Δ⟩
    fil p w := left (T.fil p w)
    left_fil h b c := ⟨_, TensorSquare₂.bdl_of_eht_eq_zero (g.ht_fil h b c), rfl⟩
    ht_fil h b c := (ht_left _).trans (g.ht_fil h b c)
    len_fil h b c := (TensorSquare₂.len_left _).trans (g.len_fil h b c)
    fil_mono h b c d := left.mono (g.fil_mono h b c d)
    ker B := left (T.ker B)
    left_ker h := ⟨_, g.isBundleKer h, rfl⟩
    ker_anti h b c d e f := left.mono (g.ker_anti h b c d e f)
    len_ker h b c d := by rw [li, TensorSquare₂.len_left]; exact g.len_ker h b c d
    ht_ker b c := (ht_left _).trans_le (g.ht_ker b c)
    cross hq c fr h cov w := Site.red_left_le _ h ((At _).cross hq (ch c) (pr _ ▸ fr) h cov w)
    cross_fil hq c fr h cov w w' := by
      rw [li, li]; exact Site.red_left_le _ h ((At _).cross_fil hq (ch c) (pr _ ▸ fr) h cov w w')
    vanish hq c ok h b d e := by
      rw [li]; exact Site.red_left_le _ h ((At _).vanish hq (ch c) ok h b d e)
    unit hp hq ne c ok h b d := Site.red_left_sup _ h ((At _).unit hp hq ne (ch c) ok h b d)
    onto hq c h fam per b d := by
      simp only [li]
      exact (Site.gap_red_left _ h ..).trans ((At _).onto hq (ch c) h fam per b d)
    curve v t := left (T.curve v t)
    left_curve t h := ⟨_, TensorSquare₂.bdl_of_eht_eq_zero (g.ht_curve t h), rfl⟩
    ht_curve t h := (ht_left _).trans (g.ht_curve t h)
    curve_anti h _ _ k := left.mono (g.curve_anti h k)
    len_curve h b := (g.len_curve h b).trans_eq (TensorSquare₂.len_left _).symm
    curve_vanish hv ok σ e w h le := Site.red_left_le _ h ((At _).curve_vanish hv ok σ (e.trans (pr _)) w h le)
    upper {p B w ε N C} hp ok lt b c hε le hC cap reg h := by
      simp only [Scaling.cond, li] at h ⊢
      have w0 : 0 ≤ w := (mul_nonneg ok.nonneg (AbelianMotives.logPrime_pos p).le).trans b
      have f := TensorSquare₂.bdl_of_eht_eq_zero (g.ht_fil hp w0 c)
      obtain ⟨N', n, z, ht⟩ := I.upper (GaussianFoundations.Bdl.inf (g.isBundleKer ok) f) f inf_le_right (g.gentle hp ok lt b c)
        (mul_pos hε (Real.exp_pos B.lo)) le hC cap reg
        fun ω Δ d => (h ω Δ d).trans (((I.site ω).red _).mono (sup_le_sup_left inf_le_right _))
      refine ⟨N', n, ?_, ht⟩
      rw [inf_comm (left (T.fil p w)), ← sup_inf_assoc_of_le _ (left.mono inf_le_right), add_mul, mul_assoc]
      exact le_inf z (n.trans le) }⟩

instance : Countable (OpenNormalSubgroup GalQ) := by
  have : Countable (TopologicalSpace.Clopens GalQ) := TopologicalSpace.Clopens.countable_iff_secondCountable.2 inferInstance
  refine Function.Injective.countable (f := fun H : OpenNormalSubgroup GalQ =>
    (⟨H.toOpenSubgroup, H.toOpenSubgroup.isClopen⟩ : TopologicalSpace.Clopens GalQ)) fun H K e => ?_
  exact SetLike.coe_injective (congrArg TopologicalSpace.Clopens.carrier e)

instance : Countable Scaling.Level :=
  Function.Injective.countable (f := fun K => (K.H, K.S)) <| by
    rintro ⟨H, s, _⟩ ⟨H', s', _⟩ ⟨⟩; rfl

theorem ModelOverPrimes.HasTables.hasStages (h : HasTables Z) : ∃ P : PrimePlace L → Prop, (∀ᵐ ω ∂allPlaces Z.D, P ω) ∧
    ∀ (S : Sites Z.D) [Layers S], (∀ ω ∈ S.good, P ω) → ∀ (𝒲 : HeightedPlaceSystem) (_ : 𝒲.In S), Scaling.HasStages 𝒲 := by
  obtain ⟨c, h⟩ := h
  choose G i j r cost T s k z b g a using h
  refine ⟨_, ae_all_iff.2 fun K => ae_all_iff.2 fun A => ae_all_iff.2 fun h => a K A h, fun S _ m 𝒲 I => ⟨c, fun K A h Ω _ _ => ?_⟩⟩
  let _ := i K A h
  let _ := j K A h
  exact ⟨G K A h, i K A h, j K A h, r K A h, cost K A h, s K A h, k K A h, z K A h, b K A h,
    I.stage (g K A h) (fun ω n => m ω n K A h) Ω⟩

end ShtukaTheory
