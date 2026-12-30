import Gln.Reciprocity.FontaineMazur.Cover.Marks
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit

open Real Set Filter MetricLattice

namespace FontaineMazurTheory

open Cover Scales.BundleLimit

variable {K : Type} [Group K] [SheetGroup K] {Λ Λ' : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {r ε h : ℝ} {N : Net K r} {n : ℕ} {s s' : Set ℝ} {ψ : DepthHom Λ Λ'}

theorem Cover.IsMarks.limit {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'}
    {E : ∀ i, Bundle (Λs i)} {E' : Bundle Λ'} (A : c.BundleLimit D E E') {φ : ∀ i, DepthHom Λ (Λs i)}
    (lim : ∀ δ, D.Lim (fun i => c.factor i • φ i δ) (ψ δ)) {M : ∀ i, ℝ → K → (E i).Sub}
    (marks : ∀ i, IsMarks (V.map (φ i)) s N ε n h (M i)) (upper : IsUpperSet s')
    (mem : ∀ u ∈ s', ∀ᶠ i in c.filter, u + log (c.factor i) ∈ s) :
    IsMarks (V.map ψ) s' N ε n h fun u κ => A.limSub fun i => M i (u + log (c.factor i)) κ := by
  have scale (u i) : exp (u + log (c.factor i)) = exp u * c.factor i := by rw [exp_add, exp_log (c.factor_pos i)]
  have deg (u) (hu : u ∈ s') (κ) (hκ : κ ∈ N.points) :
      ∀ᶠ i in c.filter, (M i (u + log (c.factor i)) κ).DegGE (-(h * exp u) * c.factor i) :=
    (mem u hu).mono fun i hi => by simpa [scale, mul_assoc] using (marks i).degGE _ hi κ hκ
  have sub (u hu κ hκ) := (HasLim.of_degGE (A := A) (deg u hu κ hκ)).subLim
  obtain ⟨i₀⟩ := nonempty_of_neBot (c.filter : Filter ι)
  exact {
    one_le := (marks i₀).one_le
    val_le u hu κ hκ := (sub u hu κ hκ).val_le ((mem u hu).mono fun i hi => (marks i).val_le _ hi κ hκ)
    span u hu := (SubLim.finset_sup _ (sub u hu)).le_val ((mem u hu).mono fun i => (marks i).span _)
    degGE u hu κ hκ := (sub u hu κ hκ).degGE (deg u hu κ hκ)
    dist_le u hu v hv near κ hκ := (sub u hu κ hκ).dist_le (sub v hv κ hκ) <| by
      filter_upwards [mem u hu, mem v hv] with i hi hi'
      exact (marks i).dist_le _ hi _ hi' (by simpa using near) κ hκ
    frobenius p good hp u hu g hg κ hκ := by
      refine (sub u hu κ hκ).lengthMod_le (.finset_sup _ fun κ' hκ' => sub _
        (upper (le_add_of_nonneg_right (log_natCast_nonneg p)) hu) κ' (Finset.mem_filter.1 hκ').1)
        ((lim (V.above p (N.cell g))).smul (exp u)) ((mem u hu).mono fun i hi => ?_)
      have := (marks i).frobenius p good hp _ hi g hg κ hκ
      rw [scale, mul_smul, add_right_comm] at this
      exact this.trans_eq (by ring)
    separated p good hp u hu δ hδ Y hY := by
      have ne : N.points.Nonempty := ⟨_, N.round_mem 1⟩
      refine (relVal_mono le_rfl (Finset.sup'_le ne _ hY)).trans ?_
      refine LatLim.o.relVal_le (.finset_sup' ne fun κ hκ => (sub u hu κ hκ).red ((lim (P p)).smul δ))
        ((mem u hu).mono fun i hi => ?_)
      refine ((marks i).separated p good hp _ hi _ (mul_pos hδ (c.factor_pos i)) _ fun κ hκ => ?_).trans_eq (by ring)
      exact Finset.le_sup'_of_le _ hκ (by rw [mul_smul]; rfl) }

variable {G : Ground Λ} {G' : Ground Λ'}

theorem Cover.IsMarks.exists_isMarks_of_iteratedLimit {M : ℝ → K → G.Sub} (marks : IsMarks V s N ε n h M) (upper : IsUpperSet s)
    (later : G.IsIteratedLimit G' ψ) : ∃ M' : ℝ → K → G'.Sub, IsMarks (V.map ψ) s N ε n h M' := by
  induction later with
  | refl => exact ⟨M, marks⟩
  | limit L one_le lim _ ih =>
    choose M' hM' using ih
    exact ⟨_, .limit L.toBundleLimit lim hM' upper fun u hu => .of_forall fun i =>
      upper (le_add_of_nonneg_right (log_nonneg (one_le i))) hu⟩

theorem Cover.IsMarks.subset {W : Bundle Λ} {M : ℝ → K → W.Sub} (marks : IsMarks V s N ε n h M) (le : s' ⊆ s) :
    IsMarks V s' N ε n h M :=
  ⟨marks.one_le, fun u hu => marks.val_le u (le hu), fun u hu => marks.span u (le hu), fun u hu => marks.degGE u (le hu),
    fun u hu v hv => marks.dist_le u (le hu) v (le hv), fun p good hp u hu => marks.frobenius p good hp u (le hu),
    fun p good hp u hu => marks.separated p good hp u (le hu)⟩

namespace Ground.HasMarks

theorem subset (marks : G.HasMarks V s) (le : s' ⊆ s) : G.HasMarks V s' := fun r hr =>
  (marks r hr).imp fun _ H ε hε n => (H ε hε n).imp fun _ ⟨M, hM⟩ => ⟨M, hM.subset le⟩

theorem hasMarks_of_iteratedLimit (marks : G.HasMarks V s) (later : G.IsIteratedLimit G' ψ)
    (upper : IsUpperSet s := by first | exact isUpperSet_univ | exact isUpperSet_Ici _) : G'.HasMarks (V.map ψ) s :=
  fun r hr => (marks r hr).imp fun _ H ε hε n => (H ε hε n).imp fun _ ⟨_, hM⟩ => hM.exists_isMarks_of_iteratedLimit upper later

theorem far {a : ℝ} (marks : G.HasMarks V (Ici a)) {ι : Type} {c : Scales ι} [far : c.IsFar]
    {D : c.DepthLimit (fun _ => Λ) Λ'} (L : c.GroundLimit D (fun _ => G) G') : G'.HasMarks (V.map D.hom) univ :=
  fun r hr => (marks r hr).imp fun _ H ε hε n => (H ε hε n).imp fun _ ⟨M, hM⟩ =>
    ⟨_, .limit (φ := fun _ => .id Λ) (M := fun _ => M) L.toBundleLimit D.lim_hom (fun _ => hM) isUpperSet_univ fun u _ =>
      (tendsto_atTop_add_const_left _ u (tendsto_log_atTop.comp far.tendsto)).eventually_ge_atTop a⟩

theorem exists_ground_hasMarks_univ {a : ℝ} (marks : G.HasMarks V (Ici a)) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ G'.HasMarks (V.map φ) univ := by
  obtain ⟨Λ', D, G', ⟨L⟩⟩ := Scales.far.exists_limit fun _ => G
  exact ⟨Λ', G', _, L.isIteratedLimit_of_one_le_factor (by simp), marks.far L⟩

end Ground.HasMarks

end FontaineMazurTheory
