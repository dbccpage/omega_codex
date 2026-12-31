import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.MixedRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.MapsAndRelations

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Covers
open GaussianFoundations.Laurent hiding reach
open Summit.Model Summit.Model.Over
open Compare (RespectsRatios IsNearIsoToQuotients borne acts)
open Summit.Transport (ground)
open Weak (ample)
open scoped ENNReal

noncomputable section

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {r θ θ' x m : ℝ} {pos : 0 < r} {η δ : ℝ≥0∞}

section

variable {a b c p t : Deg H}

variable (X) in
theorem vol_nonneg (k : Cvx a) : 0 ≤ X.vol a := one_mul (X.vol a) ▸ Free.dim_module (Y := X.self) (pos := one_pos) k ▸ dim_nonneg

theorem respects_ratio_iff {M : Y.Mod H} {R f} : RespectsRatios p θ (.ofReal x) f (M := M) (R a) (R b) ↔ Obeys (M := M) p R θ x a b f := by
  refine (Equiv.subLeft a).surjective.forall.trans (forall_congr' fun e => ?_)
  change (∀ σ q, Covers.IsRatio p θ _ (a - (a - e)) f σ q → Rk ((R a).comap (Over.mul M (a - e) a σ).hom) ((R b).comap (Over.mul M (a - e) b q).hom) ≤ _) ↔ _
  exact forall₂_congr fun σ q => imp_congr (by rw [sub_sub_cancel]) (by rw [Rk.map_left])

theorem RespectsRatios.comap {M N : Y.Mod H} {U V : Submodule _ _} {f} (u : M ⟶ N) (h : RespectsRatios (M := N) (a := a) (b := b) p θ δ f U V) :
    RespectsRatios p θ δ f (U.comap (u.app a).hom) (V.comap (u.app b).hom) := fun c _ _ r =>
  (gauge_le Rk (u.app c).hom fun v m => ⟨(congrArg (· ∈ U) (map_mul_apply u v)).mp m, (congrArg (· ∈ V) (map_mul_apply u v)).mpr⟩).trans (h r)

theorem free_coker (cp : Cvx p) (low : Cvx (a - p)) (i : θ ∈ Set.Icc 0 1) (e : c + θ • p = a) {s} (k : s ∈ Y.flat.all.sec ↑(θ • p)) (rank : 1 - θ ≤ ‖Y.flat.fn s‖) :
    Rk ⊤ (Over.mul (Free.module Y pos H) c a s).hom.range ≤ .ofReal ((d + 1) * θ * (r * X.vol a)) := by
  subst e
  have ca : Cvx (c + θ • p) := (low.add cp).congr
  have z := sub_nonneg.2 i.2
  have fin a : elen ((Free.module Y pos H).obj a) ≠ ⊤ := (Free.sheaf Y pos H).finite a
  have ker : Kernels (Free.module Y pos H) c (θ • p) 0 := fun s m u => by
    have := ker_eq (M := Free.module Y pos H) (b := c + θ • p) (s := s) (fin c)
    rw [LinearMap.ker_eq_bot.2 (Free.injective (mem_step m c) (u.map _)), Rk.self, ENNReal.toReal_zero] at this; linarith only [this]
  have le := ker.le (Free.isPlain.isOver c) (cp.smul i.1) k
  have vol := vol_le X (ca.smul z) (b := c) (low.smul i.1).congr
  rw [Submodule.coe_smul, X.vol_smul ca z] at vol
  rw [ENNReal.le_ofReal_iff_toReal_le (Rk_row_ne_top (fin _) _ _) (by have := i.1; have := vol_nonneg X ca; positivity), coker_eq (fin _), Free.dim_module ca]
  rw [Free.dim_module (show Cvx c from (low.add (cp.smul z)).congr)] at le
  have v0 := vol_nonneg X ca
  have : (1 - (d + 1) * θ) * (r * X.vol ↑(c + θ • p)) ≤ r * X.vol c * ‖Y.flat.fn s‖ := by
    grw [← vol, ← rank, show 1 - (d + 1) * θ ≤ (1 - θ) ^ (d + 1) by simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -θ) (by linarith) (d + 1)]
    exact le_of_eq (by ring)
  linarith only [this, le]

variable [Fact (X.IsBig H)] {𝕋 : Summit.Near.EvenSiteBaseChange Y} {A : Values.Space H 𝕋} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {Z : Values.Rel M A.R} {ρ : A.Roof pos}
  {U : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)} {V : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj b)}

variable (t Z ρ U) in
def lifts : Submodule 𝕋.base.flat.Cᵐᵒᵖ (((Free.module 𝕋.base pos H).twist t).obj a) := (borne t Z ρ U).comap (Free.rows 𝕋.base pos ↑(a + t)).subtype

theorem ties_top_lifts_of_fits {N} (h : IsNearIsoToQuotients ⊤ U N η) (map : Z.IsMap) (g : ample H a) (onto : ∀ k, Rk ⊤ (U ⊓ Values.bwd (Z.row a) ⊤ ⊔ N k) ≤ δ + δ) (fits : ρ.Fits t θ a) :
    IsNearIsoToQuotients ⊤ (lifts t Z ρ U) (lifts t Z ρ <| N ·) (η + (δ + δ) + (.ofReal θ + .ofReal θ)) := (Compare.ties_admissiblePolytope h map g onto fits).subtype fun _ => inf_le_left

set_option maxHeartbeats 800000 in
theorem respects_ratio_lifts {f : X.F} {ε σ q} (h : RespectsRatios p θ (.ofReal x) (ev (ground Y f)) U V) (am : Transport.IsAmple (Y.all.rich H) p) (z : 0 ≤ x) (map : Z.IsMap)
    (gb : ample H b) (gc : ample H (a - θ' • p)) (i : θ' ∈ Set.Icc 0 1) (lt : θ' < θ) (ratio : Covers.IsRatio p θ' (b - a) (θ' • p) (ground Y f) σ q) (low : ρ.Fits t ε (a - θ' • p))
    (fits : ρ.Fits t ε a) (ca : Cvx (a + t - p)) (cb : Cvx (b + t)) (size : r * X.vol ↑(a + t) ≤ m ∧ r * X.vol ↑(b + t) ≤ m) :
    RespectsRatios p θ (.ofReal (x + (d + 3) * θ * m)) (ground 𝕋.base.flat f) (lifts t Z ρ U) (lifts t Z ρ V) := fun c τ β k => by
  have cp : Cvx p := am.nef
  have num := k.num; rw [sub_add_sub_cancel] at num
  have val {a b : Deg H} {s} (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (v) : (Over.mul ((Free.module 𝕋.base pos H).twist t) a b s v).1 = 𝕋.base.flat.fn s • v.1 := by
    rw [mul_twist]; exact Free.mul_module (by rwa [add_sub_add_right_eq_sub]) v
  have := h.carry (ρ := ρ) (t := t) (ε := .ofReal ((d + 1) * θ' * (r * X.vol ↑(a + t)))) am z map (sub_add_cancel a (θ' • p) ▸ (ample H).add gc (cp.smul i.1)) gb gc lt
    ((sub_sub_cancel a (θ' • p)).symm ▸ ratio) low.total fits.single (fun s m rank => by
      refine le_trans (Rk.mono (Submodule.map_subtype_top _).ge ?_) ((Rk.map_le (Free.rows 𝕋.base pos ↑(a + t)).subtype ..).trans
        (free_coker (c := a - θ' • p + t) cp ca i (by abel) (by rwa [sub_sub_cancel] at m) rank))
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v.1, v.2, (Free.mul_module (by rwa [add_sub_add_right_eq_sub]) v).symm⟩) (τ := 𝕋.base.flat.fn τ) num (by erw [Compare.extend_eq]; exact k.near)
  refine (gauge_le Rk (Free.rows 𝕋.base pos ↑(c + t)).subtype fun v m => ?_).trans (this.trans ?_)
  · exact ⟨⟨v.2, (congrArg (· ∈ borne t Z ρ U) (val k.den v)).mp m⟩, (congrArg (· ∈ borne t Z ρ V) (val num v)).mpr⟩
  have θ0 := i.1.trans lt.le
  have v0 := vol_nonneg X (show Cvx (a + t) from (ca.add cp).congr)
  have m0 := (mul_nonneg pos.le v0).trans size.1
  have len : Rk (Free.rows 𝕋.base pos ↑(b + t)) ⊥ ≤ .ofReal m :=
    (Rk.top_bot_subtype _).ge.trans ((ENNReal.le_ofReal_iff_toReal_le ((Free.sheaf 𝕋.base pos H).finite (b + t)) m0).2 ((Free.dim_module cb).trans_le size.2))
  grw [len, lt, size.1]
  simp (disch := positivity) only [← ENNReal.ofReal_add, ← ENNReal.ofReal_mul]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

end

namespace PolarisedCircleProduct

variable {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} {a b p : Deg H'} {U : Submodule Y.Cᵐᵒᵖ (M.obj (T.mid a))}

variable (U) in
def part : Submodule Y.line.Cᵐᵒᵖ ((T.times M).obj a) := U.comap (T.incl M a ∘ₛₗ inverseRegroupMap (T.long M) a)

theorem ties_top_part_of_mul_const_mem {N} (h : IsNearIsoToQuotients ⊤ U N η) (t : tame M (T.mid a) = ⊤) 
    (keeps : ∀ V ∈ insert U (Set.range N), ∀ v ∈ V, Over.mul M _ _ (Y.const (T.share a)) v ∈ V) : IsNearIsoToQuotients ⊤ (T.part U) (T.part <| N ·) η := fun k => by
  have le (V W) : Rk (T.part (M := M) (a := a) V) (T.part W) ≤ Rk V W := Rk_le_semilinear (T.incl M a ∘ₛₗ inverseRegroupMap (T.long M) a) fun _ m => ⟨m, id⟩
  replace h := h k
  simp only [Transport.Frame.gauge_eq] at h ⊢
  refine ⟨le_trans (Rk.anti_right fun v m => ?_) ((le _ _).trans h.1), fun j => (le _ _).trans (h.2 j)⟩
  obtain ⟨x, i, y, j, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨⟨x', p⟩, y', q⟩ := And.intro ((T.range_incl t).ge ⟨x, rfl⟩) ((T.range_incl t).ge ⟨y, rfl⟩)
  refine Submodule.mem_sup.2 ⟨x', ⟨(congrArg (· ∈ U) p).mpr (keeps U (.inl rfl) x i.1), trivial⟩, y', (congrArg (· ∈ N k) q).mpr (keeps _ (.inr ⟨k, rfl⟩) y j), T.incl_injective ?_⟩
  exact (congrArg₂ (· + ·) p q).trans ((map_add ..).symm.trans ((congrArg _ e).trans ((T.mem_row t).1 v.2)))

theorem respects_ratio_part {U : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)} {f} (h : RespectsRatios (T.mid p) θ (.ofReal x) (T.fn f) (U (T.mid a)) (U (T.mid b))) :
    RespectsRatios p θ (.ofReal x) f (T.part (U (T.mid a))) (T.part (U (T.mid b))) :=
  have := T.obeys_rel (M := fun _ : Unit => M) (R := fun a => (U a).comap ((Covers.proj (fun _ : Unit => M) ()).app a).hom) (respects_ratio_iff.1 (RespectsRatios.comap (Covers.proj _ ()) h))
  RespectsRatios.comap (N := total fun _ : Unit => T.times M) (homOf (fun _ => .pi fun _ => .id) fun _ _ _ _ v => funext fun j => (mul_total (M := fun _ : Unit => T.times M) (fun _ => v) j).symm)
    (respects_ratio_iff.2 this)

end PolarisedCircleProduct

end

end FormsAsCovers.Summit.Robustness.Link
