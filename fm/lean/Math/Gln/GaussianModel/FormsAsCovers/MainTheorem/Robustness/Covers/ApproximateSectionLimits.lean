import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.GroundRingLattices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.GenericProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}
local notation "𝚽" => UltraPower X.F tripleUltrafilter
variable (Y : X.Over) (𝓐 : Set X.F) {D D' : P → ℝ}

theorem norm_le_of_dvd {F : Type} [OpField F] {a b : F} : a ∣ b → ‖b‖ ≤ ‖a‖ := fun ⟨_, e⟩ => e ▸ rank_mul_le_left ..

def nearIn (D : P → ℝ) : Filter X.F := comap X.self.embed (X.self.nearby D) ⊓ 𝓟 𝓐

def limits (D : P → ℝ) : Set 𝚽 := UltraPower.mk tripleUltrafilter '' {f | Tendsto f tripleUltrafilter (nearIn 𝓐 D)}

theorem limits_mono (l : D ≤ D') : limits 𝓐 D ⊆ limits 𝓐 D' := Set.image_mono fun _ h => h.mono_right (inf_le_inf_right _ (comap_mono (nearby_mono l)))

theorem nearIn_move (J) (h : Set.MapsTo (QuaternionForms.move J) 𝓐 𝓐) : Tendsto (QuaternionForms.move J) (nearIn 𝓐 D) (nearIn 𝓐 D) :=
  (tendsto_comap_iff.2 (((nearby_move J D).comp tendsto_comap).congr fun _ => (Transport.hom_move ..).symm)).inf h.tendsto

theorem exists_moved (h : ∀ J, Set.MapsTo (QuaternionForms.move J) 𝓐 𝓐) {J : Site ↪ Site} {φ} (m : φ ∈ limits 𝓐 D) (l : Lies (.range J) φ) :
    ∃ f, Tendsto f tripleUltrafilter (nearIn 𝓐 D) ∧ UltraPower.mk tripleUltrafilter (QuaternionForms.move J <| f ·) = φ := by
  obtain ⟨⟨f, lim, e⟩, ψ, rfl⟩ := And.intro m (Diagonal.True.exists_eq_move l)
  obtain ⟨g, k⟩ := exists_move_eq J ψ
  refine ⟨_, (nearIn_move 𝓐 (g⁻¹).toEmbedding (h _)).comp lim, (Variety.move_mk ..).symm.trans (congrArg _ ((Variety.move_mk ..).symm.trans ?_))⟩
  rw [e, k, ← Variety.smul_move (g := g⁻¹) (J := .refl _) fun _ => rfl, Transport.move_id, inv_smul_smul]

theorem exists_up : ∃ φ : 𝚽 →+* Y.flat.Fn, ∀ f, φ (.mk tripleUltrafilter f) = mk₃ (Transport.ground Y <| f ·) :=
  ⟨(UltraPower.mk tripleUltrafilter).liftOfSurjective (UltraPower.mk_surjective _) ⟨mk₃.comp ((Transport.ground Y).toRingHom.compLeft _), fun f (z : _ = 0) =>
    norm_eq_zero.1 (tendsto_nhds_unique (tendsto_mk₃ (Transport.ground Y <| f ·)) ((norm_eq_zero.2 z ▸ UltraPower.tendsto_rank tripleUltrafilter f).congr
      fun _ => (norm_hom (Transport.ground Y).toRingHom _).symm))⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩

def up : 𝚽 →+* Y.flat.Fn := (exists_up Y).choose

theorem up_mk (f) : up Y (.mk tripleUltrafilter f) = mk₃ (Transport.ground Y <| f ·) := (exists_up Y).choose_spec f

theorem up_raise : ∀ s, up Y (Diagonal.Seeds.raise s) = Diagonal.PartialClassEmbedding.groundFn Y.flat s := mk₂_surjective.forall.2 fun z => by
  rw [Diagonal.Seeds.raise_mk, up_mk]
  simp only [Diagonal.PartialClassEmbedding.groundFn, mk₂_apply, UltraPower.map_mk]; rfl

theorem nearly_groundFn {ε s} : X.self.IsNearly ε D s → Y.IsNearly ε D (Diagonal.PartialClassEmbedding.groundFn Y s) := fun ⟨τ, x, b, y, l, k⟩ =>
  ⟨_, Diagonal.PartialClassEmbedding.ground_mem Y x, _, Diagonal.PartialClassEmbedding.ground_mem Y y, by
    rw [Diagonal.PartialClassEmbedding.fn_ground, Diagonal.PartialClassEmbedding.fn_ground, ← map_mul, ← map_sub]
    exact ⟨l.trans (norm_hom (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom _).ge, (norm_hom (Diagonal.PartialClassEmbedding.groundFn Y).toRingHom _).trans_le k⟩⟩

theorem nearly_ground {ε f} (h : X.self.IsNearly ε D (X.self.embed f)) : Y.IsNearly ε D (Transport.ground Y f) := groundFn_embed Y f ▸ nearly_groundFn Y h

theorem nearby_ground (D) : Tendsto (Diagonal.PartialClassEmbedding.groundFn Y) (X.self.nearby D) (Y.nearby D) :=
  ((hasBasis_nearby D).tendsto_iff (hasBasis_nearby D)).2 fun ε z => ⟨ε, z, fun _ => nearly_groundFn Y⟩

theorem up_mem {φ} (c : IsConvex D) : φ ∈ limits 𝓐 D → up Y φ ∈ Y.wideSec D := fun ⟨f, lim, e⟩ =>
  .inr ⟨D, c, le_rfl, _, e ▸ (up_mk Y f).symm, ((nearby_ground Y D).comp (tendsto_comap_iff.1 (tendsto_inf.1 lim).1)).congr fun _ => groundFn_embed ..⟩

end FormsAsCovers.Summit.Robustness.Covers
