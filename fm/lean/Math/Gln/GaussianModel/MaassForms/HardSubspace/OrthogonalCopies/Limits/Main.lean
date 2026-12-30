import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.Limit
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.Subquotient
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.DirectSum

noncomputable section
namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub Filter Topology Equiv
open GaussianFoundations.TestsBoundedBy (ends finitary)
variable {K ι S : Type} [Field K] [NumberField K] [Fintype ι] {T : Letters ι} {D B ε : ℝ}

section
variable {L : Lin} [Ranked L] {z : S → GaussianFoundations.Flag (L.Sub ι)}

theorem Nearly.comp (h : Nearly T D B ε z) {S' : Type} {f : S' → S} (i : f.Injective) : Nearly T D B ε fun s => z (f s) :=
  ⟨fun _ => h.1 _, fun _ => h.2 _, fun _ => h.3 _, fun _ => h.4 _, fun _ => h.5 _, fun n => h.6 (i.ne n)⟩

theorem Nearly.meanOn_eq (h : Nearly T D B 0 z) {s s'} (n : s ≠ s') (t) : ((z s).map (repeats ι)).meanOn ((z s' t).left ι) = 0 := by
  set v := (z s).map (repeats ι); set w := (z s').map (repeatsLast ι)
  have le t : v.meanOn (w t) ≤ 0 :=
    (meanOn_le_of_coordinates (y := fun _ => z s) (Y := z s' t) zero_le_one (fun _ => (one_mul _).symm) (one_mul _).symm fun _ => h.semistable s).trans (by simp)
  have m : v.mean = 0 := (v.integrates_mean.unique ((z s).integrates_mean.mul (Nat.card ι)) fun t => by
    split <;> simp [show v t = (z s t).right ι from rfl, mul_sub]).trans
    (by simp [abs_nonpos_iff.1 (h.mean s)])
  have ae := ((v.integrates_pair w).congr (g := fun t => v.meanOn (w t)) (by simp [m]) rfl).ae_eq .zero le (neg_zero.ge.trans (h.orthogonal n))
  exact w.in_of_ae (P := fun Z => v.meanOn Z = 0) (isClosed_eq v.continuous_meanOn continuous_const) ae t

theorem Nearly.exists_symmetric [Complete L] [Degrees L] [Finite S] (h : Nearly T D B ε z) (H : Heights K L) (c : ∀ s t, H.Const (z s t)) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Degrees L) (H : Heights K L) (z : S → GaussianFoundations.Flag (L.Sub ι)) (θ : Perm S →* AddMonoid.End L.M),
      (∀ s t, H.Const (z s t)) ∧ Nearly T D B ε z ∧ (∀ σ, θ σ ∈ ends H.consts) ∧ ∀ σ s t, ∀ x ∈ z s t, (fun i => θ σ (x i)) ∈ z (σ s) t := by
  have := Fintype.ofFinite (Perm S)
  obtain ⟨_, H', k⟩ := H.exists_subquot (whole L (Perm S)) H.consts.bot H.consts.top
  obtain ⟨θ, e⟩ := Heights.exists_action @k (MulAction.toPermHom (Perm S) (Perm S)) (by simp) (by simp)
  refine ⟨_, _, _, H', _, θ, fun s t => k (H.consts.reindex (H.consts.pi fun _ => c _ t)), Nearly.nearly_directSumFlag fun σ : Perm S => h.comp σ⁻¹.injective,
    fun σ => (e σ).1, fun σ s t => (e σ).2 fun x m => ?_⟩
  simp only [mem_reindex, Lin.Sub.mem_pi] at m ⊢
  exact fun τ => by simpa using m (σ⁻¹ * τ)

end

theorem Nearly.of_flagTo {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {M : Lin} [Ranked M] {P : Families L} {Λ : UltraOn 𝒰 P M}
    {y : S → ∀ i, GaussianFoundations.Flag ((L i).Sub ι)} {z : S → GaussianFoundations.Flag (M.Sub ι)} {ε : I → ℝ} {J : I → Finset S} (f : ∀ s, FlagTo Λ (y s) (z s))
    (e : Tendsto ε 𝒰 (𝓝 0)) (m : ∀ s, ∀ᶠ i in 𝒰, s ∈ J i) (h : ∀ i, Nearly T D B (ε i) fun s : J i => y s i) : Nearly T D (B + 1) 0 z := by
  have b s : ∀ᶠ i in 𝒰, y s i (-B) = ⊤ ∧ y s i B = ⊥ := (m s).mono fun i m => (h i).bounded ⟨s, m⟩
  have U s := unifSq_of_bounded (b s)
  refine ⟨fun s => ⟨top_unique ?_, bot_unique ?_⟩, fun s p k t x => ?_, fun s => ?_, fun s => ?_, fun s Y => ?_, fun {s s'} n => ?_⟩
  · exact (Λ.lim_top.ge.trans (Λ.lim_mono P.top ((f s).mem (-B)) ((b s).mono fun _ b => b.1.ge))).trans ((f s).near (by simp)).2
  · exact ((f s).near (by simp)).1.trans ((Λ.lim_mono ((f s).mem B) P.bot ((b s).mono fun _ b => b.2.le)).trans Λ.lim_bot.le)
  · have := (f s).le_comap (f s) (f := .of fun x i => ∑ j, p.1 i j • x j) (tendsto_const_nhds (x := (p.2 : ℝ)))
      ((m s).mono fun i m t x l => by simpa using (h i).obeys ⟨s, m⟩ p k t x l) t
    simpa using @this x
  · exact le_of_tendsto_of_tendsto (Lim.Tends.mean (f s) (U s)).abs e ((m s).mono fun i m => (h i).mean ⟨s, m⟩)
  · exact ge_of_tendsto ((Lim.Tends.norm (f s) (U s)).pow 2) ((m s).mono fun i m => (h i).norm ⟨s, m⟩)
  · obtain ⟨Y, p, rfl⟩ := Λ.surjective Y
    rw [← Λ.lim_pow p]
    exact le_of_tendsto_of_tendsto ((f s).meanOn (U s) (by in_families)) e ((m s).mono fun i m => (h i).semistable ⟨s, m⟩ _)
  · have v := (f s).map (f := fun _ => repeats ι) (g := repeats ι) fun X p => ⟨show P fun i => (X i).right ι by in_families, Λ.lim_right p⟩
    have w := (f s').map (f := fun _ => repeatsLast ι) (g := repeatsLast ι) fun X p => ⟨show P fun i => (X i).left ι by in_families, Λ.lim_left p⟩
    exact le_of_tendsto_of_tendsto e.neg (Lim.Tends.pair v w (unifSq_of_bounded (B := B) ((b s).mono (by simp +contextual)))
      (unifSq_of_bounded (B := B) ((b s').mono (by simp +contextual))))
      (((m s).and (m s')).mono fun i m => (h i).orthogonal (s := ⟨s, m.1⟩) (t := ⟨s', m.2⟩) (by simpa))

theorem exists_copies (h : ∀ (n : ℕ), ∀ ε > 0, ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L) (H : Heights K L)
    (z : Fin n → GaussianFoundations.Flag (L.Sub ι)), (∀ s t, H.Const (z s t)) ∧ Nearly T D B ε z) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L) (H : Heights K L), Nonempty (Copies H T D) := by
  have (I : Finset Site) : ∃ (L : Lin) (_ : Ranked L) (_ : Degrees L) (H : Heights K L) (z : Site → GaussianFoundations.Flag (L.Sub ι)) (θ : Perm I →* AddMonoid.End L.M),
      (∀ s t, H.Const (z s t)) ∧ (Nearly T D B (1 / (I.card + 1)) fun s : I => z s) ∧ (∀ σ, θ σ ∈ ends H.consts) ∧
        ∀ σ (s : I) t, ∀ x ∈ z s t, (fun i => θ σ (x i)) ∈ z (σ s) t := by
    obtain ⟨L, _, _, _, H, z, c, h⟩ := h I.card (1 / (I.card + 1)) (by positivity)
    obtain ⟨L, _, _, H, z, θ, c, h⟩ := (h.comp I.equivFin.injective).exists_symmetric H fun _ => c _
    refine ⟨L, _, _, H, fun s => if m : s ∈ I then z ⟨s, m⟩ else ind ⊥, θ, fun s t => ?_, by simpa only [Finset.coe_mem, dite_true] using h⟩
    dsimp only; split; exact c _ t
    rw [ind_apply]; split_ifs; exacts [H.consts.top, H.consts.bot, H.consts.bot]
  choose L _ _ H y θ c near en maps using this
  have card : Tendsto (Finset.card (α := Site)) atTop atTop := tendsto_card_atTop_atTop
  have : Unbounded (atTop : Filter (Finset Site)) := ⟨_, card⟩
  have le := Ultrafilter.of_le (atTop : Filter (Finset Site))
  obtain ⟨Λ⟩ := Heights.nonempty_limit (.of atTop) H
  generalize Ultrafilter.of (atTop : Filter (Finset Site)) = 𝒰 at *
  have mem s : ∀ᶠ I : Finset Site in 𝒰, s ∈ I := le (eventually_mem_finset s)
  choose z f c using fun s => Λ.exists_flag (c · s) (unifSq_of_bounded ((mem s).mono fun I m => (near I).bounded ⟨s, m⟩))
  have near := Nearly.of_flagTo (J := fun I => I) f (tendsto_one_div_add_atTop_nhds_zero_nat.comp (card.mono_left le)) mem near
  obtain ⟨r, e⟩ : ∃ r : finitary → ∀ I : Finset Site, Perm I, ∀ σ, ∀ᶠ I in 𝒰, Perm.ofSubtype (r σ I) = σ.1 := by
    refine ⟨fun σ I => Function.invFun Perm.ofSubtype σ.1, fun ⟨σ, J, e⟩ => le ((eventually_ge_atTop J).mono fun I l => Function.invFun_eq ?_)⟩
    have k s : σ s ≠ s → s ∈ I := not_imp_comm.1 fun n => e s (mt (@l s) n)
    exact ⟨σ.subtypePerm fun s => by have := k (σ s); have := k s; grind [σ.injective], Perm.ofSubtype_subtypePerm _ k⟩
  obtain ⟨Θ, t⟩ := Λ.exists_action (a := fun σ I => θ I (r σ I)) (fun _ _ => en _ _)
    ((e 1).mono fun I e => by rw [show r 1 I = 1 from Perm.ofSubtype_injective (by simpa using e), _root_.map_one]) fun σ τ => by
      filter_upwards [e σ, e τ, e (σ * τ)] with I a b c
      rw [← map_mul]; congr 1; exact Perm.ofSubtype_injective (by simp [a, b, c])
  refine ⟨_, _, inferInstance, _, Λ.heights, ⟨z, c, ⟨_, near.bounded⟩, near.obeys, fun s => abs_nonpos_iff.1 (near.mean s), near.norm, near.semistable,
    fun t n => near.meanOn_eq n t, Θ, fun σ => (Λ.heights.mem_ends.1 (t σ).2).1, fun σ => (Λ.heights.mem_ends.1 (t σ).2).2,
    fun σ s => (f s).maps (f _) (t σ).1 tendsto_const_nhds ?_⟩⟩
  filter_upwards [mem s, e σ] with I m e
  simpa only [sub_zero, ← e, Perm.ofSubtype_apply_of_mem _ m] using maps I (r σ I) ⟨s, m⟩

end Maass.HardSubspace₂.Copies
