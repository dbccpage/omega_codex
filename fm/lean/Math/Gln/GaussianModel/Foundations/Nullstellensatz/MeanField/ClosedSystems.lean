import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.GibbsState
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Limit
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Galois Set Filter Topology

namespace ClosedSystem
variable {K L Ω : Lin} [Tensor K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {s : ClosedSystem K} {j : SitedFieldEmbedding K L} {ρ : RankOneConstantFlag L}

theorem Solves.image (h : s.Solves j ρ) (σ : SitedFieldEmbedding L Ω) : s.Solves (σ.comp j) (img σ.toEmb ρ) :=
  have e := Map.isEmb_ofEmb (ι := Unit) σ.toEmb
  ⟨⟨fun t => σ.on (h.state.on t), IsWeight.map h.state.bounded _, (e.mean ρ).trans h.state.mean⟩, fun b m => (h.bound b m).map _,
    by simpa only [Nullstellensatz.entropy, e.law] using h.entropy,
    fun i => s.P.img_statePower h.state.bounded σ _ ▸ (h.pair i).trans (e.pair ..).ge⟩

theorem Solves.exists_flat [Complete K] (h : s.Solves j ρ) (H : ExistsFlatSpecialisation) (rich : Rich K) : ∃ (E : Extension K) (ρ : _), E.IsFlat ∧ s.Solves E.j ρ :=
  let ⟨E, ρ', f, x, b, e, p⟩ := H K rich s.P ⟨L, j⟩ ρ h.state
  ⟨E, ρ', f, x, fun c m => b c (h.bound c m), fun c m => (h.entropy c m).trans e, fun i => (h.pair i).trans (p _ _ (s.isTest i))⟩

end ClosedSystem

theorem Family.steps_img {K L : Lin} [Sited K] [Complete K] [Sited L] [Complete L] {I : Type} (σ : SitedFieldEmbedding K L) (C : I → RankOneConstantFlag K) :
    steps (fun i => img σ.toEmb (C i)) = (steps C).image σ := funext₂ fun n a => by
  simp [steps, tendsto_nhds_unique ((img σ.toEmb (C a.1)).tendsto_above a.2) ((σ.continuous.tendsto _).comp ((C a.1).tendsto_above a.2))]

theorem corollary641_of (H : ExistsFlatSpecialisation) : ConsistentSystemHasFlatSolution := by
  refine fun K _ _ rich => ⟨fun s ⟨_, _, h⟩ => h.exists_flat H rich, fun l h => ?_⟩
  suffices ∃ E : Extension K, E.IsFlat ∧ ∀ s ∈ l, ∃ ρ, s.Solves E.j ρ from
    this.imp fun E k => ⟨k.1, k.2, fun F => let ⟨C, τ, e, _⟩ := k.1.1.amalgam F.j; ⟨C, τ, e⟩⟩
  induction l with
  | nil => exact ⟨_, .refl rich, by simp⟩
  | cons s l ih =>
    obtain ⟨⟨_, _, h⟩, k⟩ := List.forall_mem_cons.1 h
    obtain ⟨E, flat, k⟩ := ih k
    obtain ⟨E', ρ, f, h⟩ := h.exists_flat H rich
    obtain ⟨G, τ, e, g⟩ := f.amalgam E.j (flat.same.rich rich)
    exact ⟨_, flat.trans rich g, List.forall_mem_cons.2 ⟨⟨img τ.toEmb ρ, (congrArg (s.Solves · _) e).mp (h.image τ)⟩,
      fun s m => ⟨_, (k s m).choose_spec.image G.j⟩⟩⟩

theorem corollary642_of (H : ExistsFlatSpecialisation) : SolutionOfApproximateSolutions := by
  intro k K _ _ _ _ c pack swaps s N l _ E C ρ h
  obtain ⟨b, m⟩ := s.nonempty
  obtain ⟨I, 𝒰, _, f, z, bd⟩ : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (f : I → N),
      Tendsto f 𝒰 l ∧ ∀ i, (ρ (f i)).LawSupportedIn (Icc 0 (b + 1)) := by
    let A := {n | (ρ n).LawSupportedIn (Iic (b + 1))}
    have := comap_coe_neBot_of_le_principal (s := A) (le_principal_iff.2 (h.bound b m 1 one_pos))
    have u := Ultrafilter.of_le (l.comap ((↑) : A → N) ×ˢ (atTop : Filter ℕ))
    exact ⟨_, _, ⟨_, tendsto_snd.mono_left u⟩, _, tendsto_comap.comp (tendsto_fst.mono_left u), fun i => (IsWeight.ae (h.state _).bounded).and i.1.2⟩
  obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra 𝒰 fun i => (E (f i)).Ω
  obtain ⟨v, lim⟩ := Λ.exists_flagLim (s.P.countable_sites _) (fun i => (h.state (f i)).on) bd
  choose w tests using fun i => let ⟨_, _, _, c, o⟩ := h.tests i
    show ∃ w, Λ.FlagLim (fun n => C (f n) i) w from Λ.exists_flagLim c (fun n => (o (f n)).1) fun n => (o (f n)).2
  have sup i t : Families.supported _ fun n => (C (f n) i).above t := (tests i).supported.imp fun _ o => ⟨o.1, fun n => In.above (o.2 n) (On.closed _ _) t⟩
  obtain ⟨σ, -, e⟩ := exists_partialFieldEmb_over (tendsto_nhds_unique (h.type.comp z)
    (Λ.tendsto_typeOver (B := fun i => .steps (C (f i))) (fun _ a => Families.pow _ (sup a.1 a.2)) fun i => (E (f i)).j))
  let F := c.range ⊔ (Family.steps s.C).field
  have back {L : Lin} (X : L.Sub Unit) : (X.pow (Fin 1)).comap (.pull fun _ => ()) = X := by ext; simp
  have mem i t : F ((s.C i).above t) := back ((s.C i).above t) ▸ F.comap (SubField.sup_right (Family.mem_field (B := .steps s.C) 1 (i, t)))
  choose D d using fun i => Shadow.exists_img (C := s.C i) F.incl.toEmb fun t => F.exists_incl ((near_rightLim (s.C i).antitone).isIn (F.closed _) (mem i) t)
  have q i : w i = img σ.toSitedFieldEmbedding.toEmb (D i) := (tests i).near.eq fun a b l => by
    obtain ⟨X, x⟩ := F.exists_incl (mem i a)
    have k : Λ.lim (fun n => (C (f n) i).above a) = σ.toSitedFieldEmbedding X := by
      rw [← back (Λ.lim _), ← back (σ.toSitedFieldEmbedding _), ← Λ.lim_pow (sup i a), ← Lax.map_pow]; congr 1
      exact (e 1 (i, a)).symm.trans (congrArg (σ ·) (by simp [Family.steps, ← x]; rfl))
    have d t : F.incl (D i t) = s.C i t := DFunLike.congr_fun (d i) t
    exact ⟨(σ.toSitedFieldEmbedding.mono (F.incl.le_iff.1 (by rw [d, x]; exact le_above _ l))).trans
        (k.ge.trans (Λ.lim_mono (sup i a) ((tests i).mem a) (.of_forall fun _ => above_le _ _))),
      (Λ.lim_mono ((tests i).mem b) (sup i a) (.of_forall fun _ => le_above _ l)).trans
        (k.le.trans (σ.toSitedFieldEmbedding.mono (F.incl.le_iff.1 (by rw [d, x]; exact above_le _ _))))⟩
  let s₀ : ClosedSystem F.lin := { s with
    C := D
    isTest i := by
      obtain ⟨o, b⟩ := d i ▸ s.isTest i
      exact ⟨fun t => F.incl.on_iff.1 (o t), by simpa only [LawSupportedIn, (Map.isEmb_ofEmb _).law] using b⟩ }
  have : s₀.Solves σ.toSitedFieldEmbedding v := ⟨lim.isState fun _ => h.state _,
    fun b m => lawSupportedIn_Iic_iff.2 fun t l => (lawSupportedIn_Icc_iff.1 (lim.lawSupportedIn_limit (a := 0) (b := b + (t - b) / 2)
      ((z.eventually (h.bound b m _ (half_pos (sub_pos.2 l)))).mono fun _ => (IsWeight.ae (h.state _).bounded).and))).2 t (by linarith),
    fun b m => le_of_forall_sub_le fun ε e0 => ge_of_tendsto lim.entropy (z.eventually (h.entropy b m ε e0)),
    fun i => q i ▸ le_of_forall_sub_le fun ε e0 =>
      ge_of_tendsto ((lim.statePower s.P (fun _ => (h.state _).bounded) _).pair (tests i)) (z.eventually (h.pair i ε e0))⟩
  obtain ⟨L, y, flat, x⟩ := this.exists_flat H (.of_image F.incl
    ((congrArg _ F.range_incl).mpr (⟨pack.mono le_sup_left, swaps.mono le_sup_left le_top⟩ : F.Rich)))
  obtain ⟨G, τ, e, flat⟩ := flat.amalgam F.incl ⟨pack.mono le_top, swaps.mono le_top le_rfl⟩
  replace x := e ▸ x.image τ
  exact ⟨G, _, flat, x.state, x.bound, x.entropy, fun i => d i ▸ x.pair i⟩

end GaussianFoundations.Nullstellensatz
