import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.StarDimension
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.IteratedExpansion
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellKernels
import Gln.GaussianModel.SteinbergForms.Lamination.NormalCrossings

noncomputable section
namespace SteinbergForms.Lam.Lists
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Filter Topology MeasureTheory Function Finset Lin.Sub
open SteinbergRankThree (AdicField)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι]

def ray (k : ι) : Edge (Option ι) := ⟨.inl none, some k⟩

theorem starKer_le {L : Label K (Option ι → Hs₂) (Option ι → Γ) (Option ι → LeafGroup)} (w) {ψ} {α : ι → Set (Gd × Width)}
    (l : ∀ k u a, (u, a) ∈ α k → a ∈ staircaseSet (ψ (some k) u)) : starKer L w none ψ ≤ jointKer L.toCuts ray α := fun s h => by
  simp only [starKer, jointKer, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
  intro δ t Z z k
  let ε (b : Option ι) := b.elim 1 δ
  let x (b : Option ι) : Width := b.elim 0 t
  replace h : L.app (jets w none ε ({x ·})) (L.only Z s) = 0 := (Cuts.only_app _ (isOper_jets ..) s).symm.trans <| h ε _ Z ⟨z, fun g i => by
    rintro (_ | b) n; · exact (n rfl).elim
    obtain ⟨-, c, p, q⟩ := mem_staircaseSet.1 (l _ _ _ (k g i b))
    exact ⟨by simp, fun a e => ⟨c, by simpa [thick, onChart, ε, ray, Edge.addr, shift] using p, mem_singleton.1 e ▸ fun e => (q e).le⟩⟩⟩
  have := app_mem_of_flat (L := L.toCuts) (isOper_rest w none ε ({x ·})) (fun i _ _ h => flat_rest h _ _ _ _ i) (o := none) (map_one unitMat) (t := x)
    (M := ⨆ k, L.boxIdeal ((ray k).dist (δ k)) (t k)) (fun i d a b => mem_ord.2 ⟨a, fun c n => mem_staircaseJets.2 ⟨_, mem_singleton_self _, b c n⟩⟩)
    (by rintro (_ | b) n e; exacts [(n rfl).elim, ⟨_, (ray b).isAxis nofun (δ b) e, le_iSup_of_le b (Cuts.vanishTo_le_boxIdeal _ (t b) e)⟩]) (Cuts.only_univ_cut z s)
  rwa [app_rest, h, map_zero, sub_zero] at this

theorem excess_jointKer_le_prod_area (T : DisjointFramings K (Option ι)) (α : ι → Cell 𝔾) :
    exc T.source.space (T.source.sub (jointKer T.label.toCuts ray fun k => SetLike.coe (α k))) ≤
    (∏ b, cellUnit (T b).label.toCuts) * 𝔾.vol (rate • (∑ b, (T b).w + (cost : ℝ) • ∑ k, (α k).peak)) * ∏ k, (α k).area := by
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun ε => (∏ b, cellUnit (T b).label.toCuts) *
    𝔾.vol (rate • (∑ b, (T b).w + (cost : ℝ) • ∑ k, ((α k).peak · + ε))) * ∏ k, ((α k).area + ε))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp only [add_zero]))) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  choose φ i _ p a using fun k => (α k).exists_outside univ_mem e
  choose s h u v _ b using fun k => exists_stair (i k)
  have z (k) : (0 : Width) ≤ ((α k).peak · + ε) := fun j => add_nonneg ((α k).peak_nonneg j) e.le
  have t : dim (T.label.sections T.cocycle) ≠ ⊤ := by rw [← inf_top_eq (T.label.sections _), ← T.source.ofReal_rk_sub]; exact ENNReal.ofReal_ne_top
  have n := mul_nonneg (prod_nonneg fun b (_ : b ∈ univ) => (cellUnit_pos (T b).label.toCuts).le) (𝔾.vol_nonneg (smul_nonneg rate_pos.le
    (add_nonneg (sum_nonneg fun b (_ : b ∈ univ) => (T b).pos.le) (smul_nonneg (cost.cast_nonneg (α := ℝ)) (sum_nonneg fun k (_ : k ∈ univ) => z k)))))
  refine (excess_mono₃ T.source.sub_top.ge (T.source.sub_mono (starKer_le (fun b => (T b).w) (ψ := (·.elim (plateau (G := 𝔾) ∅ 0) s)) v))).trans <|
    le_trans ?_ (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun k _ => staircaseArea_nonneg (s k)) fun k _ => (b k).trans (a k)) n)
  rw [T.source.excess_sub_eq_realModuleDim, inf_top_eq]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg n (prod_nonneg fun k _ => staircaseArea_nonneg _)) <|
    (dim_star_le T.label (p := (·.elim 0 fun k => ((α k).peak · + ε))) (.pi fun b => keeps_metric (T b).w) (fun b => (T b).pos) ?_ ?_ ?_).trans_eq (congrArg _ ?_)
  · rintro (_ | k); exacts [.plateau .empty isCompact_empty .rfl 0, h k]
  · rintro (_ | k) -; exacts [le_rfl, z k]
  · rintro (_ | k) n g c x; exacts [(n rfl).elim, (Cell.le_peak (u k g c x)).trans (p k)]
  rw [show T.label.unit = ∏ b, (T b).label.unit from rfl, show univ.erase (none : Option ι) = univ.map .some by ext (_ | _) <;> simp]
  simp only [cellUnit, mul_div_assoc, prod_mul_distrib, prod_const, card_univ, sum_map, Finset.prod_map]; rfl

theorem rk_le (F : Framing K) : rk F.source.space ≤ cellUnit F.label.toCuts * 𝔾.vol (rate • F.w) := by
  let T : DisjointFramings K (Option Empty) := ⟨fun _ => F, Subsingleton.pairwise⟩
  have h := excess_jointKer_le_prod_area T Empty.elim
  rw [Label.Source.sub, show T.label.sections T.cocycle ⊓ jointKer _ _ _ = ⊥ from le_bot_iff.1 fun s ⟨a, b⟩ => by
    simp only [SetLike.mem_coe, jointKer, Submodule.mem_iInf, Submodule.mem_comap, iSup_of_empty] at b
    exact (Label.mem_sections.1 a).1 ▸ b 1 0 _ .univ nofun, show T.source.space = _ from Label.Source.space_pi ..] at h
  simpa [exc, T] using h

end SteinbergForms.Lam.Lists
