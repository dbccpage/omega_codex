import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit
import Gln.GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] {I ι κ : Type} [Finite ι] [Finite κ] (W : Stages c U I) (k : Type) [Field k] [Module k L.M] [Scalars k L]

private structure Model (B : Lin) [Module k B.M] [Linear k B] where
  up {ι : Type} [Finite ι] : B.Sub ι → W.Family ι
  onto {ι : Type} [Finite ι] {X : W.Family ι} : W.Has X → ∃ Y, up Y = X
  inf {ι : Type} [Finite ι] (X Y : B.Sub ι) : up (X ⊓ Y) = fun n j => up X n j ⊓ up Y n j
  liftMatrixMap {ι κ : Type} [Finite ι] [Finite κ] (X : B.Sub ι) (f : Matrix κ ι k) : up (X.scalarMap₂ f) = fun n j => (up X n j).scalarMap₂ f ⊔ (W n j).bot
  kcomap {ι κ : Type} [Finite ι] [Finite κ] (X : B.Sub κ) (f : Matrix κ ι k) : up (X.scalarComap f) = fun n j => (up X n j).scalarComap f ⊓ (W n j).top

private theorem exists_model : ∃ (B : Lin) (_ : Module k B.M) (_ : Linear k B), Nonempty (Model W k B) := by
  classical
  let Q (p : {p : Σ n, (W n).J // (W p.1 p.2).lo < (W p.1 p.2).hi}) : Subquot L Unit := ⟨_, _, p.2⟩
  have e {n j} (h : ¬(W n j).lo < (W n j).hi) : (W n j).hi = (W n j).lo := ((W n j).lo_le_hi.eq_of_not_lt h).symm
  refine ⟨.product fun p => (Q p).lin, inferInstance, inferInstance, ⟨fun X n j =>
    if h : (W n j).lo < (W n j).hi then (Q ⟨⟨n, j⟩, h⟩).raise (term (L := fun p => (Q p).lin) _ X) else (W n j).bot, fun {ι _ X} x => ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨family fun p => (Q p).lax (X p.1.1 p.1.2), funext₂ fun n j => ?_⟩
    split_ifs with h
    · rw [term_family, Subquot.raise_lax]; exact (x.has n j).induced_eq
    · exact (x.has n j).bot_le.antisymm ((x.has n j).le_top.trans (pow_mono (e h).le))
  all_goals intros; funext n j; split_ifs with h
  · rw [Hom.map_inf, Subquot.raise_inf]
  · simp
  · rw [Hom.map_scalarMap, Subquot.raise_scalarMap]
  · exact (sup_eq_right.2 (scalarMap_le_iff_le_scalarComap.2 (pow_le_scalarComap ..))).symm
  · rw [Hom.map_kcomap, Subquot.raise_kcomap]
  · rw [Piece.top, e h]; exact (inf_eq_right.2 (pow_le_scalarComap ..)).symm

variable [c.C.toClass.HasScalars k]

private theorem exists_model_has : ∃ (B : Lin) (_ : Module k B.M) (_ : Linear k B) (m : Model W k B),
    ∀ {ι : Type} [Finite ι] (X : B.Sub ι), W.Has (m.up X) := by
  obtain ⟨B, _, _, ⟨m⟩⟩ := exists_model W k
  have bot {ι : Type} [Finite ι] : W.Has (m.up (⊥ : B.Sub ι)) := by rw [← scalarMap_zero (k := k) (⊤ : B.Sub ι), m.liftMatrixMap]; simpa using W.has_bot
  let P : Class B :=
    { Mem X := W.Has (m.up X)
      top {ι} _ := by rw [← scalarComap_zero (k := k) (⊤ : B.Sub ι), m.kcomap]; simpa using W.has_top
      inf h h' := by rw [m.inf]; exact h.inf h'
      map h := by rw [← scalarMap_toK_eq_map (k := k), m.liftMatrixMap]; exact h.stages_has_scalarMap _
      comap h := by rw [← scalarComap_toK (k := k), m.kcomap]; exact h.stages_has_scalarComap _ }
  have : P.HasScalars k := ⟨fun a => by
    rw [show scalar B a = scalarKer (scalarMatrixOf k fun x (_ : Unit) => x (.inr ()) - a • x (.inl ())) by ext; simp [funext_iff, sub_eq_zero]]
    change W.Has _; rw [m.kcomap]; exact bot.stages_has_scalarComap _⟩
  exact ⟨P.lin, inferInstance, inferInstance, ⟨fun X => m.up (P.incl X), fun h => let ⟨Y, e⟩ := m.onto h; ⟨P.toLin Y (show W.Has _ from e ▸ h), e⟩,
    by simp [m.inf], by simp [m.liftMatrixMap], by simp [m.kcomap]⟩, P.incl_mem⟩

theorem exists_limit {𝒰 : Ultrafilter I} (size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)) :
    ∃ (K : Lin) (_ : Ranked K) (_ : Module k K.M) (_ : Linear k K), Nonempty (W.Limit 𝒰 k K) := by
  obtain ⟨B, _, _, m, has⟩ := exists_model_has W k
  have ex (ι : Type) [Finite ι] (X : B.Sub ι) : ∃ r, Tendsto (fun n => (W n).rk (m.up X n)) 𝒰 (𝓝 r) := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := Nat.card ι * 2)).ultrafilter_le_nhds (𝒰.map _) (le_principal_iff.2 ?_)).imp fun _ h => h.2
    exact (size.eventually_le_const one_lt_two).mono fun n l => ⟨(W n).rk_nonneg ((has X).has n), ((W n).rk_le ((has X).has n)).trans (by gcongr)⟩
  choose rank t using ex
  let r : Prerank B :=
    { rank := rank _
      top := tendsto_nhds_unique (t ..) (by rw [← scalarComap_zero (k := k) (⊤ : B.Sub Unit), m.kcomap]; simp only [scalarComap_zero, top_inf_eq, Stage.rk_top]; simpa)
      exact {ι κ} _ _ f X := tendsto_nhds_unique ((t ..).add (t ..)) <| (t ι X).congr fun n => by
        have b : m.up (⊥ : B.Sub κ) = W.bot := by rw [← scalarMap_zero (k := k) X, m.liftMatrixMap]; simp
        rw [Lin.Sub.ker, ← scalarMap_toK_eq_map (k := k), ← scalarComap_toK (k := k), m.inf, m.liftMatrixMap, m.kcomap, b]
        gather_sums; refine Stage.sum_congr _ fun j => ?_
        rw [← ((has X).has n j).rk_exact f, scalarMap_toK_eq_map, scalarComap_toK, ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le ((has X).has n j).le_top)]
      mono l := le_of_tendsto_of_tendsto' (t ..) (t ..) fun n => Stage.rk_mono _ fun j => by rw [← inf_eq_left.2 l, m.inf]; exact inf_le_right }
  refine ⟨r.Quot, inferInstance, inferInstance, inferInstance, ⟨fun X Y => ∃ A, m.up A = X ∧ r.proj A = Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ _ _ _ ⟨A, rfl, -⟩; exact has A
  · exact fun h => let ⟨A, e⟩ := m.onto h; ⟨_, A, e, rfl⟩
  · exact fun Y => let ⟨A, e⟩ := r.proj_surjective Y; ⟨_, A, rfl, e⟩
  · rintro _ _ _ _ _ _ ⟨A, rfl, rfl⟩ ⟨A', rfl, rfl⟩; exact ⟨_, m.inf .., Hom.map_inf ..⟩
  · rintro _ _ _ _ _ _ f ⟨A, rfl, rfl⟩; exact ⟨_, m.liftMatrixMap .., Hom.map_scalarMap ..⟩
  · rintro _ _ _ _ _ _ f ⟨A, rfl, rfl⟩; exact ⟨_, m.kcomap .., Hom.map_kcomap ..⟩
  · rintro _ _ _ _ ⟨A, rfl, rfl⟩; rw [r.rk_proj]; exact t ..

end GaussianFoundations.Points.Construction.Flat.Stages
