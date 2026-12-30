import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety

noncomputable section
namespace SteinbergRankThree.Gauss.Cell
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Hodge Surface.Var
open scoped NNReal

variable {F F' : Lin} [Tensor F] [Tensor F'] {σ : SitedFieldEmbedding F F'} {Γ : Cell F} {X : Sys F} {N A C : F.Sub Unit}

abbrev image (σ : SitedFieldEmbedding F F') : Sys F → Sys F' := Sys.map (σ.toPoint.toPPoint ⊤)

@[simp] theorem image_sys : image σ (sys N A) = sys (σ N) (σ A) := Sys.map_sys _ trivial trivial

theorem letters_map (σ : SitedFieldEmbedding F F') (Γ : Cell F) : (Γ.map σ).letters = Γ.letters.mapDomain (image σ) := by
  induction Γ <;> simp [letters, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, *]

variable [Complete F] [Complete F'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {S : Surface F G P} {S' : Surface F' G P'}
  {v : S.Var} {v' : S'.Var} {τ : Scaling G} {ψ : Profile G}

variable (v v' σ τ) in
structure Carries : Prop where
  top : v.field = ⊤
  top' : v'.field = ⊤
  const {ι : Type} [Finite ι] {X : F.Sub ι} : v.const X → v'.const (σ X)
  bound_eq : S'.bound = S.bound
  frame {T} : T ∈ v.frames → ∃ T' ∈ v'.frames, T'.width = τ.scale * T.width ∧ ∀ ψ, σ (T.K v.pt ψ) = T'.K v'.pt (τ.app ψ)
  onto {T'} : T' ∈ v'.frames → ∃ T ∈ v.frames, T'.sites = T.sites ∧ T'.width = τ.scale * T.width ∧ ∀ ψ, σ (T.K v.pt ψ) = T'.K v'.pt (τ.app ψ)

namespace Carries
variable (c : Carries σ v v' τ)

def toMap : v.Map v' τ where
  emb := σ.toPartialFieldEmb _
  bound_le := c.bound_eq.le
  const := c.const
  frame := c.frame

include c

theorem wide_iff {w : ℝ} : S'.bound * (τ.app ψ).peak ≤ τ.scale * w ↔ S.bound * ψ.peak ≤ w := by
  rw [τ.peak_app, c.bound_eq, mul_left_comm, mul_le_mul_iff_right₀ τ.scale_pos]

theorem width {w : ℝ} (n : τ.aut '' S.nhd ⊆ S'.nhd) (x : v.Width ⊥ X w) : v'.Width ⊥ (image σ X) (τ.scale * w) := by
  obtain ⟨ι, _, L, α, l, s, rfl⟩ := x
  choose f m h using fun i => c.frame (l.mem i)
  refine ⟨ι, ‹_›, f, τ.app ∘ α, ⟨m, fun i => ⟨v'.subset (m i), (τ.tsupport_app _).trans_subset ((Set.image_mono (l.fits i).small).trans n),
    (h i).1 ▸ c.wide_iff.2 (l.fits i).wide⟩, by simp, fun i z => l.ne_zero i (τ.app_bijective.1 (z.trans τ.app_zero.symm))⟩, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left s τ.scale_pos.le)
    simp [Finset.mul_sum, h, c.bound_eq, mul_add, mul_left_comm]
  · let φ : Sys F →* Sys F' := ⟨⟨image σ, by simp [Sys.one_def]⟩, fun X Y => by
      obtain ⟨N, A, N', A', R, -, n, a, n', a', rfl, rfl⟩ := X.exists_pair Y
      simp [sys_mul n a n' a', sys_mul (σ.on n) (σ.on a) (σ.on n') (σ.on a')]⟩
    refine (Finset.prod_congr rfl fun i _ => ?_).trans (map_prod φ _ _).symm
    simp [φ, pad, ← (L i).K_zero v.pt, h, (f i).K_zero]

variable [IsRich F] [IsRich F']

omit c in
theorem _root_.SteinbergRankThree.Gauss.Cell.jets_inf_K_le {T} {D₁ D₂ : Profile G} (m : T ∈ v.frames) (f : S.Fits T (D₁ ⊔ D₂)) (a : v.dom T A) :
    v.jets T D₁ A ⊓ T.K v.pt D₂ ≤ v.jets T (D₁ ⊔ D₂) A := by
  have f₁ := f.mono le_sup_left; have f₂ := f.mono le_sup_right; have f₀ := f₁.mono (inf_le_left (b := D₂))
  have area := congr(T.unit * $(area_sup_add_inf D₁ D₂))
  have r := rk_sup_add_inf (T.K v.pt D₁) (T.K v.pt D₂)
  rw [← T.K_sup] at r
  have k : T.K v.pt D₁ ⊔ T.K v.pt D₂ = T.K v.pt (D₁ ⊓ D₂) := eq_of_le_of_rk_le (sup_le (T.K_anti _ inf_le_left) (T.K_anti _ inf_le_right)) <| by
    simp only [S.rk_K, f, f₀, f₁, f₂] at r ⊢; linarith
  have j {D} (l : D ≤ D₁ ⊔ D₂) := (v.jets_of_le m f a l).trans (congrArg _ (Lin.Sub.pow_unit _))
  have s := rk_sup_add_inf (v.jets T D₁ A) (v.jets T D₂ A)
  rw [show v.jets T D₁ A ⊔ v.jets T D₂ A = v.jets T (D₁ ⊓ D₂) A by rw [j le_sup_left, j le_sup_right, j inf_le_sup, ← k, ← sup_sup_distrib_left]] at s
  refine (inf_le_inf_left _ (le_sup_right.trans (j le_sup_right).ge)).trans
    (eq_of_le_of_rk_le (le_inf (le_sup_left.trans (j le_sup_left).ge) (le_sup_left.trans (j le_sup_right).ge)) ?_).ge
  simp only [v.rk_jets m _ a, f, f₀, f₁, f₂, Lin.Sub.pow_unit, k] at r s ⊢
  linarith [congr($area * rk A)]

theorem vanishes (h : v.Vanishes ψ C A) (n : S.nhd ∈ 𝓝ˢ (tsupport ψ)) : v'.Vanishes (τ.app ψ) (σ C) (σ A) := by
  obtain ⟨χ, -, small, one, -⟩ := (⊥ : Level G).exists_cutoff ψ.hasCompactSupport (fun _ k _ => Level.bot_fixes.mul_mem_tsupport k) n
  obtain ⟨R, r, w, h⟩ := (v.fresh_dom h.1).and h.2
  refine ⟨c.top' ▸ trivial, R, r, τ.scale * w, fun T' m' d l B D fits le => ?_⟩
  obtain ⟨T, m, s, w, k⟩ := c.onto m'
  obtain ⟨B, rfl⟩ := τ.app_bijective.2 B
  obtain ⟨D, rfl⟩ := τ.app_bijective.2 D
  obtain ⟨a, h⟩ := h T m (s ▸ d) (le_of_mul_le_mul_left (w ▸ l) τ.scale_pos)
  rw [← τ.app_add, τ.app_le_app] at le
  have f : S.Fits T (D ⊓ D.peak • χ) := ⟨v.subset m, (tsupport_subset inf_le_right).trans ((tsupport_smul_subset ..).trans small),
    (mul_le_mul_of_nonneg_left (peak_mono inf_le_left) S.bound_pos.le).trans (c.wide_iff.1 (w ▸ fits.wide))⟩
  have e : τ.app D = τ.app (D ⊓ D.peak • χ) ⊔ τ.app (D ⊓ B) := by
    rw [← τ.app_sup]; congr 1; ext u
    by_cases z : ψ u = 0
    · simp [show D u ≤ B u by simpa [z] using le_def.1 le u]
    · simp [one u (subset_tsupport _ z), le_peak]
  have j : σ _ = v'.jets _ _ (σ A) := v.emb_jets m f (σ.toPartialFieldEmb _).toPartialRankEmbedding τ m' (fits.mono (τ.app_le_app.2 inf_le_left)) k c.const
    (fun x => ⟨c.top' ▸ trivial, s ▸ σ.on x.2⟩) a
  rw [e] at fits ⊢
  refine (le_inf ?_ (inf_le_of_right_le ?_)).trans (jets_inf_K_le m' fits ⟨c.top' ▸ trivial, s ▸ σ.on a.2⟩)
  · simpa [j, k] using σ.mono (h B _ f (inf_le_of_left_le le))
  · simpa using T'.K_anti _ (τ.app_le_app.2 inf_le_right)

variable [v.Pointed] [v'.Pointed]

theorem finite (x : v.variety.Finite X) : v'.variety.Finite (image σ X) := c.toMap.finite (s := v.tower) (s' := v'.tower) (by simp) x

abbrev cl : v.variety.Cl →L[ℝ] v'.variety.Cl := (c.toMap.hom v.tower v'.tower).cl

theorem cls_image (x : v.variety.Finite X) : v'.variety.cls (image σ X) = c.cl (v.variety.cls X) := (c.toMap.cl_cls _ x).symm

theorem cls_letters {a : Letters F} (x : a.Finite v.variety) : Letters.cls v'.variety (a.mapDomain (image σ)) = c.cl (a.cls v.variety) := by
  rw [Letters.cls, Finsupp.linearCombination_mapDomain]
  simp only [Letters.cls, Finsupp.linearCombination_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun X m => by simp [c.cls_image (x X m), NNReal.smul_def]

theorem finite_letters {a : Letters F} (x : a.Finite v.variety) : Letters.Finite v'.variety (a.mapDomain (image σ)) := fun _ m => by
  classical obtain ⟨X, n, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
  exact c.finite (x X n)

end Carries

variable [IsRich F] [IsRich F']

variable (v) in
theorem carries_act (top : v.field = ⊤) {σ : SitedFieldEmbedding F F} {g : G} (h : ∀ {ι : Type} [Finite ι] (X : F.Sub ι), σ X = v.act g X) :
    Carries σ v v (.inner g) where
  top := top
  top' := top
  const c := by rwa [h, v.act_const g c]
  bound_eq := rfl
  frame m := by simpa only [h] using! (Map.act v g).frame m
  onto m := ⟨_, v.translate_mem m g⁻¹, rfl, (one_mul _).symm, fun ψ => by
    rw [h, v.act_K g (v.translate_mem m g⁻¹), Frame.K_smul, Frame.translate_K]; congr 1; ext; simp⟩

theorem Vanishes.map (h : Γ.Vanishes v ψ) (c : Carries σ v v' τ) (n : S.nhd ∈ 𝓝ˢ (tsupport ψ)) : (Γ.map σ).Vanishes v' (τ.app ψ) := by
  obtain ⟨χ, -, small, one, le⟩ := (⊥ : Level G).exists_cutoff ψ.hasCompactSupport (fun _ k _ => Level.bot_fixes.mul_mem_tsupport k)
    (isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 n))
  refine .mono (ψ := τ.app (χ.weigh ψ 1)) ?_ (τ.app_le_app.2 (le_def.2 fun u =>
    (em (ψ u = 0)).elim (fun z => by simp [z]) fun z => by simp [one u (subset_tsupport _ z)]))
  clear one n
  induction h with
  | @piece N A _ _ r E h =>
    replace h := h.mono (E' := χ.weigh E 1) (le_def.2 fun u => by simpa using mul_le_of_le_one_left (E.nonneg u) (le u)) le_rfl le_rfl h.1
    exact (Vanishes.piece (c.vanishes h (subset_interior_iff_mem_nhdsSet.1 (tsupport_mul_subset_left.trans small)))).mono
      (le_def.2 fun u => by simp [mul_left_comm])
  | add _ _ a b => exact (a.add b).mono (le_def.2 fun u => by simp [mul_add])
  | inf _ _ a b => exact a.inf b
  | smul t _ a => exact (a.smul t).mono (le_def.2 fun u => by simp [mul_left_comm])
  | mono _ l a => exact a.mono (τ.app_le_app.2 (le_def.2 fun u => mul_le_mul_of_nonneg_left (le_def.1 l _) (χ.nonneg u)))

theorem Valid.map [v.Pointed] [v'.Pointed] (h : Γ.Valid v.variety.toPolarised) (c : Carries σ v v' τ) : (Γ.map σ).Valid v'.variety.toPolarised := by
  induction Γ with
  | piece => exact let ⟨n, a, b, r, x⟩ := h; ⟨c.const n, σ.mono a, σ.mono b, by simpa using r, by simpa using c.finite x⟩
  | add _ _ a b | inf _ _ a b => exact ⟨a h.1, b h.2⟩
  | smul _ _ a => exact a h

end SteinbergRankThree.Gauss.Cell
