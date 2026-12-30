import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Places
import Gln.GaussianModel.AllRanks.Values.Main
namespace FormsAsCovers.Blur.Equation
open Grand Grand.Value GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory 𝔸
open GaussianFoundations.Laurent (lin)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

structure IsFrameAt {E : Type} [QuaternionForms.VField E] (c : Chain n) (T : Frame (Sht (matrices L) n) (FarGroup n) (Fin n → 𝔸)) (U : Frame (lin E) (FarGroup n) (FarGroup n)) : Prop where
  mem : ∃ A : Curve (lin E) (FarGroup n) (FarGroup n), A.IsLine ∧ Curves.IsChainOf A c ∧ U ∈ A.frames
  width : U.width = T.width
  unit : U.unit = T.unit
  sites : U.sites = T.sites

theorem exists_chains {β J : Type} [Finite β] [Countable J] {𝒰 : Ultrafilter J} [Unbounded (𝒰 : Filter J)] {s : β → FarHeightComposite L n} {H}
    (e : H = fun b => (s b).height) (S : ModeratePlaces H 𝒰) {u : Exponent n → J → InvertibleMatrixClass (Sht (matrices L) n)} (a : ∀ b σ, (s b).Agrees 𝒰 (u σ) σ) :
    ∃ c : S.Index → Chain n, (∀ σ, ∀ᵐ x ∂S.μ, (c x).val σ = S.order (u σ) x) ∧ ∀ W T, Full (Sht.line (matrices L) n) W T →
      ∀ᵐ x ∂S.μ, ∃ U, IsFrameAt (c x) T U ∧ ∀ ψ, U.K ψ = (S.place x).point (udiag 𝒰 _ (T.K (ψ.about 0))) := by
  subst e
  obtain ⟨Z⟩ : Nonempty (Stage (matrices L) n) := inferInstance
  obtain ⟨h, far, rfl⟩ : ∃ (h : β → Lens Z.flow) (far : ∀ b, (Z.sight (h b)).IsFar), s = fun b => ⟨_, far b⟩ := by
    choose h e using fun b => Z.exists_lens (s b).isFar
    exact ⟨h, fun b => e b ▸ (s b).isFar, by simp only [e]⟩
  obtain ⟨l, fresh, ne, base⟩ := Z.exists_base
  choose c base using fun b => base (h b)
  obtain ⟨σ, down⟩ : ∃ σ : PartialFieldEmb Z.var.const (Sht (matrices L) n), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), σ (Z.ext.emb X) = X := by
    rw [Z.isOver.const_eq]; exact ⟨Z.ext.emb.invOn, by simp⟩
  let T : Place.Transfer (fun b => (h b).toHeight) fun b => FarHeightComposite.height ⟨_, far b⟩ :=
    ⟨σ, Z.flow.le_const, Z.flow.rich.packings, (swaps_baseConstants Z.flow.rich.swaps).mono le_rfl Z.flow.le_old, by rintro _ _ _ ⟨X, m, rfl⟩; rwa [down],
      fun m z => by obtain ⟨X, rfl⟩ := Z.onto m; rwa [down]⟩
  have map {K : Lin} [Tensor K] (ρ : PartialFieldEmb Z.var.const K) (j : SitedFieldEmbedding _ K) (e : ∀ X : Lin.Sub _ (Unit ⊕ Unit), ρ (Z.ext.emb X) = j X) (X) :
      (InvertibleMatrixClass.emb Z.ext.emb X).Over Z.var.const ∧ (InvertibleMatrixClass.emb Z.ext.emb X).map ρ = InvertibleMatrixClass.emb j X := by
    obtain ⟨x, rfl⟩ : ∃ x, matrixClass x = X := ⟨X.rep, by simp⟩
    have m : Z.var.const (Auto.hom Z.ext.emb.toHom x).1.graph := by rw [Auto.graph_hom]; exact Z.isOver.const _
    rw [InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.map_matrixClass _ m]
    exact ⟨InvertibleMatrixClass.over_matrixClass_iff.2 m, congrArg _ (Units.ext (Lin.Map.graph_injective (by rw [Auto.graph_map _ m, Auto.graph_hom, Auto.graph_hom, e])))⟩
  replace up (b) := map (h b).rationalConstantsEmbedding (Z.sight (h b)).emb fun _ => rfl
  replace down := map σ (.id _) down
  have units : AreUnits (fun b => (h b).toHeight) (fun b => (h b).ρ) 𝒰 fun σ j => InvertibleMatrixClass.emb Z.ext.emb (u σ j) :=
    ⟨fun _ _ => (down _).1, fun b σ => (a b σ).congr fun j => congrArg (disc · _) (up b _).2.symm⟩
  obtain ⟨G, order, all⟩ := Curves.ae_isChainOf ⟨Z.full, Z.pointed, fun p _ => Z.frame_log p, ne, fresh⟩ base (fun b _ _ _ _ k z p q e c _ => Z.powers (far b) k z p q e c) units
    (S.comap T) fun b => disc_shrink (far b) (.mk0 2 two_ne_zero)
  have : Nonempty (Chain n) := have ⟨_, ⟨A, l⟩, k⟩ := all.exists; (k A l).nonempty
  have : Nonempty J := Filter.nonempty_of_neBot (𝒰 : Filter J)
  obtain ⟨c, all⟩ := (all.mono (q := fun x => ∃ c : Chain n, ∃ A, IsLineAt Z.curve Z.var.base ((S.comap T).place x) A ∧ Curves.IsChainOf A c ∧ ∀ σ, c.val σ = G x σ)
    fun x ⟨⟨A, l⟩, k⟩ => (k A l).imp fun c h => ⟨A, l, h⟩).choice
  refine ⟨c, fun σ => ?_, fun W F full => ?_⟩
  · filter_upwards [all, order σ, S.order_comap T (units.scalarlike σ)] with x ⟨_, _, _, e⟩ f o
    simp only [e, f, o, T, (down _).2, InvertibleMatrixClass.emb_id]
  have ker (ψ : Profile _) : (Z.ext.frame F).K (ψ.about Z.var.base) = Z.ext.emb (F.K (ψ.about 0)) := by rw [Z.base, Z.ext.K_about full.mem]
  have run : IsRun 𝒰 (fun b => (h b).toHeight) Z.curve Z.var.base W fun _ => Z.ext.frame F :=
    ⟨fun _ => ⟨Z.ext.mem full.mem, (Z.ext.width_eq full.mem).trans full.width, by simpa [full.top] using ker 0⟩, fun ψ => by
      simp only [kern, ker]; exact bounded_udiag (Z.isOver.const _)⟩
  filter_upwards [all, run.ae_value (S.comap T)] with x ⟨A, l, chain, _⟩ ⟨U, v⟩
  refine ⟨U, ⟨⟨A, l.line, chain, l.mem run v⟩, v.width.trans full.width.symm, v.unit.trans full.unit.symm, by rw [v.sites, Set.iUnion_const, Z.ext.sites_eq full.mem]⟩,
    fun ψ => (v.K ψ).trans (congrArg ((S.place x).point ·) ?_)⟩
  simp only [kern, ker]
  exact (Place.ultrapowerEmbedding_ultralimit _ fun _ => Z.isOver.const _).trans (congrArg (udiag 𝒰 _ ·) (‹∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), σ (Z.ext.emb X) = X› _))

end FormsAsCovers.Blur.Equation
