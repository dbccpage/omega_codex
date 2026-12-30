import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Defs

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Filter Topology Powers
open Grand.Variety (late Consts Serves)
open Grand.Volume (ofMap)
open scoped Pointwise

theorem Tower.IsMade.widens {K F E σ : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [AddCommGroup E] [Module ℚ E] [Fintype σ] {D d : ℕ} {Y : Numbers E D}
    {X : Tower K F late σ d} {H : Polar σ d Y} {x P Γ} (h : X.IsMade H x P Γ) (mono : ∀ {δ η N}, δ ≤ η → P δ N → P η N) : X.Widens P := by
  obtain ⟨Θ, J, U, B, f, scalar, -, own, small, v, scalars, pad, thin, -⟩ := h
  have lim {J : Type} {l : Filter J} {N : J → Set F} (h : ∀ δ > 0, ∀ᶠ j in l, P δ (N j)) : Tendsto N l B.narrow :=
    B.tendsto_narrow.2 fun Q q ε p => let ⟨δ, z, k⟩ := small Q q ε p; (h δ z).mono fun _ => k _
  refine ⟨_, _, H.tower (lim own) scalar, ⟨fun {a} p t ε q z => ?_, fun _ => (congrFun scalars _).ge⟩, v.symm, scalars.symm, fun a t ε p q z => ?_⟩
  · refine ((lim fun δ z => let ⟨m, l⟩ := exists_nat_one_div_lt z; (thin m).mono fun _ => mono l.le).eventually (H.eventually_terms (lim own) scalar p q z)).mono fun i h => ?_
    obtain ⟨C, s, fin, e⟩ := H.exists_pad B Θ p (f i)
    rw [pad, e]; exact h C s fin
  have := lim (l := (𝓝[>] 0).bind fun δ => 𝓟 {N | P δ N}) (N := id) fun δ z =>
    eventually_bind.2 (nhdsWithin_le_nhds ((eventually_le_nhds z).mono fun _ l _ => mono l))
  rw [scalars]; exact (eventually_mem_nhdsWithin.and (eventually_bind.1 (this.eventually (H.eventually_terms (lim own) scalar p q z)))).exists

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓔 : Ground L n} {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} (M : HodgeModel 𝓔 𝓖 𝔾 V stable A)

set_option maxHeartbeats 400000 in
theorem HodgeModel.wide [NeZero (2 * frank n - 2)] : ∃ Narrow : ℝ → Set M.X.F → Prop, M.X.tower.Widens Narrow ∧ ∀ δ > 0, ∃ η > 0, ∀ Ψ : Finset {ψ : Exponent n // ψ.val ∈ V},
    ∀ᶠ m in late, ∀ R, (𝓔.fibre 𝓖).smallness.TinySet η R → Narrow δ (Variety.tens
      ((fun ψ : {ψ : Exponent n // ψ.val ∈ V} => M.x (-⟨_, ψ.2⟩) * Variety.emb _ M.X.F (ofMap (𝓖.u ψ.1 m).rep.1)) '' Ψ) (Variety.emb _ M.X.F '' R)) := by
  obtain ⟨R, 𝓢, e, f, i, H, eq, val, made⟩ := M.made
  obtain ⟨𝔏, lim, reads, τ, tiny⟩ := exists_covering (𝓔.fibre 𝓖) 𝓢 e f (x := M.x.compAddMonoidHom i) (fun g _ => (M.scalar _).2 g)
    (adjoins_comp M.adjoins fun a b h => Subtype.ext (Exponent.ext (by rw [← val, ← val, h]))) (NeZero.pos _)
  refine ⟨_, made.widens fun l ⟨g, t, a, b, c⟩ => ⟨g, t, a, b, c.mono fun _ h => h.mono l⟩, fun δ p => ⟨δ / 3, by positivity, fun Ψ => ?_⟩⟩
  have mono (χ) : (Vol.comap ((𝓔.fibre 𝓖).monos 𝓢) f).Mono χ fun m => ofMap (𝓖.u χ.1 m).rep.1 := by
    dsimp only [Vol.comap]; rw [show f χ = Pi.single () χ.1 from DFunLike.congr_fun eq χ]; exact Ground.mono 𝓢 (𝓖.isUnits.agrees_rep χ.1)
  unfold narrowOf; rw [← tiny]
  refine (τ.eventually_narrow (S := .univ) (A := fun m => (fun ψ : {ψ : Exponent n // ψ.val ∈ V} => M.x (-⟨_, ψ.2⟩) * Variety.emb _ M.X.F (ofMap (𝓖.u ψ.1 m).rep.1)) '' Ψ)
    ⟨(fun ψ : {ψ : Exponent n // ψ.val ∈ V} => (-⟨ψ.1, ψ.2⟩, fun m => ofMap (𝓖.u ψ.1 m).rep.1)) '' Ψ, Set.toFinite _, ?_, fun m => ?_⟩ p).mono fun m h R t =>
      h R t 1 _ ((Set.image_congr fun s _ => one_smul _ s).trans (Set.image_id' _)).le
  · rintro _ ⟨ψ, -, rfl⟩
    refine ⟨trivial, ?_⟩
    dsimp only; rw [neg_neg]; exact mono ⟨ψ.1, ψ.2⟩
  · rintro _ ⟨ψ, k, rfl⟩
    exact ⟨_, ⟨ψ, k, rfl⟩, congrArg (M.x · * _) ((map_neg i _).trans (congrArg Neg.neg (Subtype.ext (val _))))⟩

end FormsAsCovers.Blur.True
