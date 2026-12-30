import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.RealDigitMarks
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.TwoAdicParts
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.AverageOfMarks
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Means
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Setting
variable [Chebotarev] [HeightAverageLaws] [StateTheory] {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m) (τ : ℝ)

def ridRes (i : I) : Res ℤ_[2] (m.O ⊗[ℤ_[2]] ℤ_[2]) (S.n i) ≃+ Res ℤ_[2] m.O (S.n i) :=
  ⟨Shtuka.resEquiv (S.n i) (TensorProduct.rid ℤ_[2] m.O), map_add (Res.map (S.n i) (TensorProduct.rid ℤ_[2] m.O).toLinearMap)⟩

def line (i : I) (z : m.O) : W.Flag (Res ℤ_[2] m.O (S.n i)) := W.move (ridRes S i).toEquiv (GalRep.mark W z (S.β τ i))

def adic (i : I) (_ : ℝ) (θ : S.X.Γ) : W.Flag (Res ℤ_[2] m.O (S.n i)) := line S τ i (m.V.ρ θ.2)

theorem family_adic : Family S (adic S τ) :=
  ⟨fun i u => simple_of S _ i u (fun _ => ()) (.const _) (fun z _ => line S τ i z) (fun _ => rfl) fun z z' h => by
    simp only [line, GalRep.mark_eq_of_mk_eq (W := W) h],
   fun _ _ => Index.Tame.move (S := fun _ => W.toSystem)
    (Index.Tame.along (S := fun _ => W.toSystem) (S.state_β (W.generic I) τ).tame _) _⟩

section
variable {z : I → m.O} (hz : ∀ᶠ i in I.𝒰, IsUnit (z i))
include hz

theorem state_line : (W.generic I).State fun i => line S τ i (z i) := ((S.state_β _ τ).mark S.modulus hz).move (ridRes S)

theorem mor_line : (W.generic I).Mor (S.β τ) (fun i => line S τ i (z i))
    fun i => Res.map (S.n i) (.toSpanSingleton ℤ_[2] m.O (z i)) :=
  have b := S.state_β (W.generic I) τ
  (((b.mark S.modulus hz).mor_move (ridRes S)).comp (b.mor_mark S.modulus hz) b (b.mark S.modulus hz) (state_line S τ hz)).of_eq
    (.of_forall fun _ => Res.hom_ext fun _ => rfl)

theorem line_mor {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)] {T : ∀ i, W.Flag (Y i)}
    {f : ∀ i, Res ℤ_[2] m.O (S.n i) →+ Y i} (t : (W.generic I).State T)
    (h : (W.generic I).Mor (S.β τ) T fun i => (f i).comp (Res.map (S.n i) (.toSpanSingleton ℤ_[2] m.O (z i)))) :
    (W.generic I).Mor (fun i => line S τ i (z i)) T f :=
  have b := S.state_β (W.generic I) τ
  ((b.mark_mor (f := fun i => (f i).comp (ridRes S i).toAddMonoidHom) S.modulus hz t
    (h.of_eq (.of_forall fun _ => Res.hom_ext fun _ => rfl))).comp ((b.mark S.modulus hz).move_mor (ridRes S))
    (state_line S τ hz) (b.mark S.modulus hz) t).ext (by simp)

end

theorem same_frameAverageFlag_rescaledSpreadFlag {s : I → ℝ} (hs : ∀ i, 0 < s i) (φ : W.Fibre I) : φ.Same (FrameAverageFlag S (adic S τ) (fun i => S.x i) s 1 1) (S.RescaledSpreadFlag s τ) := by
  have h := supp_one S hs
  refine .of_eq ?_
  filter_upwards [frameAverageFlag_one (adic S τ), h.weight_d_eq_d_prime, h.frames.spread_eq (M := ℤ_[2]) (m.small I) h.large W,
    (h.frames.marking (m.small I) h.large (S.state_β (W.generic I) τ).tame 1).marks, h.frames.weight_ne_zero (m.small I) h.large]
    with i e d sp mk ne
  simp only [GaussianFoundations.Flag.one_smul] at mk
  have r := rank_pos m
  rw [e s (hs i), Setting.RescaledSpreadFlag, sp, W.avg_dil _ (div_pos (hs i) r) r, mul_div_cancel₀ _ r.ne', System.move_dil,
    GaussianFoundations.Flag.smul_smul _ (inv_pos.2 r).le r.le, inv_mul_cancel₀ r.ne', GaussianFoundations.Flag.one_smul, ← W.avg_move _ mk]
  have st := simple_dil (w := wt S (fun _ => m.V.frame) (fun i => S.x i) i) ((family_adic S τ).visible (fun i => S.x i) 1 1 i) (s i)
  have k (ω) : ((s i * (wt S (fun _ => m.V.frame) (fun i => S.x i) i).d ω : ℝ) • placed S (adic S τ) (fun i => S.x i) 1 1 i ω) =
      ((s i * (m.V.weight m.V.frame (S.x i)).d (W.pri ω) : ℝ) • line S τ i (m.V.ρ (W.pri ω).frob)) := by
    rw [d]
    by_cases z : (m.V.weight m.V.frame (S.x i)).d (W.pri ω) = 0
    · simp [z]
    obtain ⟨w, f⟩ := (ne _).1 z
    rw [W.underlyingPrime_p_eq_char, Galois.mem_window] at w
    have f := ((stable_frame m).place w.1 w.2.1).1 f
    simp [placed, cutoff, Colours.lab, f, adic, m.V.place_eq w.1 w.2.1 ((stable_frame m).sub _ f)]
  simp only [ColourProbabilityWeights.avg, k] at st ⊢
  exact congrArg _ (S.cover.harderNarasimhan_prime (Average.simple_dil (mk.comp (W.move (ridRes S i).toEquiv)) (s i)) st)

def turned (s : I → ℝ) (σ : I → GalQ) : ∀ i, W.Flag (Res ℤ_[2] m.O (S.n i)) :=
  FrameAverageFlag S (adic S τ) (fun i => S.x i) s (fun i => (1, σ i)) fun i => (1, (σ i)⁻¹)

section
variable {s : I → ℝ} {σ σ' : I → GalQ} (hs : ∀ i, 0 < s i) (h : ∀ᶠ i in I.𝒰, σ i ∈ m.V.ker (m.V.expo + 1))
include hs h

theorem supp_turned : Supp S (fun _ => m.V.frame) (fun i => S.x i) s (fun i => (1, σ i)) fun i => (1, (σ i)⁻¹) :=
  ⟨⟨(compatible_one₂ S hs).size, hs, h.mono fun _ h => ⟨one_mem _, h.1⟩, h.mono fun _ h => ⟨one_mem _, (inv_mem h).1⟩⟩,
    h.mono fun _ h => Set.ext fun _ => frame_iff h (inv_mem h)⟩

theorem state_turned : (W.generic I).State (turned S τ s σ) := by
  have t := Fibre.state_whole (φ := W.generic I) (Shtuka.sample_res (R := ℤ_[2]) (M := m.O) S.modulus) zero_le_one
  have b := S.box_β (W.generic I) τ
  refine (supp_turned S hs h).state (family_adic S τ) one_pos fun _ θ g => ?_
  have u : ∀ᶠ i in I.𝒰, IsUnit (m.V.ρ (θ i).2) := g.mono fun _ => m.V.isUnit
  have k := (Fibre.whole_mor (φ := W.generic I) (le_refl 1) fun i => Res.map (S.n i) (.toSpanSingleton ℤ_[2] m.O (m.V.ρ (θ i).2))).comp
    b.mor_whole b.toState (Fibre.state_whole b.sample zero_le_one) t
  unfold adic
  refine ⟨state_line S τ u, line_mor S τ u (f := fun _ => .id _) t ?_⟩
  simpa only [AddMonoidHom.comp_id, AddMonoidHom.id_comp] using k

theorem mor_turned (h' : ∀ᶠ i in I.𝒰, σ' i ∈ m.V.ker (m.V.expo + 1)) :
    (W.generic I).Mor (turned S τ s σ) (turned S τ s σ') (S.flags.conj (σ' * σ⁻¹)) := by
  have a := supp_turned S hs h
  have b := supp_turned S hs h'
  refine a.mor (family_adic S τ) b (family_adic S τ) fun _ θ o _ => ?_
  have u := ((a.left.mul o).mul a.right).mono fun _ k => m.V.isUnit k.2
  have u' := ((b.left.mul o).mul b.right).mono fun _ k => m.V.isUnit k.2
  refine line_mor S τ u (state_line S τ u') ((mor_line S τ u').of_eq ?_)
  filter_upwards [h, h', o] with i h h' o
  have := m.V.map_conj (mul_mem h'.1 (inv_mem h).1) (mul_mem (mul_mem h.1 o.2) (inv_mem h).1)
  refine Res.hom_ext fun c => congrArg (Res.mk ℤ_[2] (S.n i)) ?_
  change c • m.V.ρ (σ' i * (θ i).2 * (σ' i)⁻¹) = m.V.conj (σ' i * (σ i)⁻¹) (c • m.V.ρ (σ i * (θ i).2 * (σ i)⁻¹))
  rw [map_smul, ← this]
  simp [mul_assoc]

end

theorem conj_conj {g h : GalQ} (a : g ∈ m.V.G) (b : h ∈ m.V.G) (z : m.O) : m.V.conj g (m.V.conj h z) = m.V.conj (g * h) z := by
  simp only [GalRep.conj_apply, mul_inv_rev, m.V.map_mul _ a _ b, m.V.map_mul _ (inv_mem b) _ (inv_mem a), mul_assoc]

theorem mor_of_turned {φ : W.Fibre I} {s s' : I → ℝ} {σ σ' : I → GalQ} (hs : ∀ i, 0 < s i) (hs' : ∀ i, 0 < s' i)
    (h : ∀ᶠ i in I.𝒰, σ i ∈ m.V.ker (m.V.expo + 1)) (h' : ∀ᶠ i in I.𝒰, σ' i ∈ m.V.ker (m.V.expo + 1))
    (e : φ.Same (turned S τ s σ) (turned S τ s' σ')) : φ.Mor (S.RescaledSpreadFlag s τ) (S.RescaledSpreadFlag s' τ) (S.flags.conj (σ'⁻¹ * σ)) := by
  have o : ∀ᶠ i in I.𝒰, (1 : I → GalQ) i ∈ m.V.ker (m.V.expo + 1) := .of_forall fun _ => one_mem _
  have f := W.generic_finer φ
  refine (((f.mor (mor_turned S τ hs' h' o)).comp ((f.mor (mor_turned S τ hs o h)).congr (.refl _) e)
    (f.state (state_turned S τ hs o)) (f.state (state_turned S τ hs' h')) (f.state (state_turned S τ hs' o))).congr
    (same_frameAverageFlag_rescaledSpreadFlag S τ hs φ) (same_frameAverageFlag_rescaledSpreadFlag S τ hs' φ)).of_eq ?_
  filter_upwards [h, h'] with i h h'
  simp only [one_mul, inv_one, mul_one]
  exact Res.hom_ext fun z => congrArg (Res.mk ℤ_[2] (S.n i)) (conj_conj (inv_mem h').1 h.1 z)

theorem twoAdicPartFormula_holds : S.TwoAdicPartFormula := fun c h s τ hs md => by
  obtain ⟨Δ, p, sz, k⟩ := h ((family_adic S τ).regular three_pos fun _ _ _ _ _ _ _ => .refl _) (fun i u z => by
    unfold scaled
    split_ifs
    · rw [W.height_dil, adic, line, W.height_move, GalRep.mark, le_bot_iff.1 ((W.height_along ..).trans (S.height_β τ i).le)]
      simp
    · exact W.height_zero) S.size_x (by linarith [S.large, S.cover.one_le]) hs md
  refine ⟨Δ, p, sz, k.mono fun ω k j hj g => ?_⟩
  intro s' F
  obtain ⟨γ, t, e⟩ := k j hj
  have a : ∀ᶠ i in I.𝒰, (γ i).2 ∈ m.V.ker (m.V.expo + 1) := (Keeps.of_tendsto t).mono fun _ => And.right
  have b := (a.and g).mono fun _ k => mul_mem k.1 k.2
  have hs' (i) : 0 < s' i := mul_pos (pow_pos (Nat.cast_pos.2 S.prime.pos) _) (hs i)
  have e : (W.fibre I ω Δ).Same (turned S τ s fun i => (γ i).2) (turned S τ s' ((fun i => (γ i).2) * F)) := e
  exact ⟨by simpa using mor_of_turned S τ hs' hs (σ := (fun i => (γ i).2) * F) b a e.symm,
    by simpa using mor_of_turned S τ hs hs' (σ' := (fun i => (γ i).2) * F) a b e⟩

theorem hasAverages [NoisesExist] (hM : ∀ᶠ i in I.𝒰, S.M i ≤ Real.exp (3 * I.U i)) : S.HasAverages where
  averages e _ h := have := Module.Free.of_equiv e; have := Module.Finite.equiv e; averages S e hM h
  adic {s} τ hs := by
    have b := S.state_β (W.generic I) τ
    refine ((supp_one S hs).mor (family S S.rid b.tame) (supp_one S hs) (family_adic S τ) fun _ θ o _ => ?_).congr (.refl _)
      (same_frameAverageFlag_rescaledSpreadFlag S τ hs _)
    simp only [Pi.one_apply, one_mul, mul_one]
    have u := o.mono fun _ k => m.V.isUnit k.2
    exact S.mark_mor S.rid b u (state_line S τ u) ((mor_line S τ u).of_eq (.of_forall fun _ => Res.hom_ext fun _ => rfl))
      fun l => Fibre.Mor.zero.of_eq (.of_forall fun i => Res.hom_ext fun c => congrArg (Res.mk ℤ_[2] (S.n i)) (smul_zero c).symm)
  loc := by
    intro B Out B' Out' _ _ _ _ _ _ _ _ _ _ _ _ e e' y y' s Δ loc h h' l l' hs hΔ sz
    have := Module.Free.of_equiv e
    have := Module.Finite.equiv e
    have := Module.Free.of_equiv e'
    have := Module.Finite.equiv e'
    refine ((family S e h.tame).loc (family S e' h'.tame) (close S e hM h) (close S e' hM h') loc (light_real S e l)
      (light_real S e' l') hs hΔ sz).mono fun ω k g mor => k _ fun u θ o => ?_
    have v := unit_vec S (u := fun i => max 0 (min (u i) 2)) o
    have f := W.generic_finer (W.fibre I ω Δ)
    have t := f.state (S.state_mark e' h' v)
    exact S.mark_mor e h v t
      (((f.mor (S.mor_mark_vec e' h' v)).comp mor (f.state h) (f.state h') t).of_eq
        (.of_forall fun _ => Res.hom_ext fun _ => by simp [dir_mk]))
      fun l => ((f.mor (S.mor_mark_unit e' h' v l)).comp mor (f.state h) (f.state h') t).of_eq
        (.of_forall fun _ => Res.hom_ext fun _ => by simp [dir_mk])

end ShtukaTheory.Positive.Means
