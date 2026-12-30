import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.LocalSolutions
import Gln.Motives.AbelianVarieties.Model.Matrix.SectionsAndSolutions
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.Mx.Global
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory
open GaussianFoundations (Lin Sheaves Places On Bdl Neutral rk exc ht)
open GaussianFoundations.Motives (Aut Loc redAt imAt HasTotalLengthLeCost)
open GaussianFoundations.Sheaf (sat sheaf height ideal Lies)
open Finset

variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] {Zn : ModelOverPrimes.Zones L} (M : ModelOverPrimes.Mx Zn)
  {A : Type} [Fintype A] {G : Germs A} {g : Grid} {Δ : ℝ}

variable (G g) in
def all : L.Map (polys G.D g.κ).ι ((A × Fin g.m) × (jets g.η).ι) := .tuple fun c => op M (tay G g.κ g.η c.1 c.2)

omit [Sheaves L] in
theorem mor_all (ok : g.HasPositiveParameters) : (all M G g).Mor (fun _ => 0) fun _ => Zn.div ((g.m * g.η) • G.b) :=
  .tuple fun c => mor_op M (sizeLe_tay G ok c)

omit [Fintype A] in
theorem simple_mul_smul_b : AlgebraicPrime.Simple ((g.m * g.η) • G.b) :=
  ⟨G.simple.loc.map ((g.m * g.η) • ·), G.simple.supp.imp fun _ z u hu => by simp [z u hu]⟩

omit [Fintype A] in
theorem grid_mul_smul_nonneg (ok : g.HasPositiveParameters) : 0 ≤ (g.m * g.η) • G.b := fun u => mul_nonneg (mul_nonneg g.m.cast_nonneg ok.2.le) (G.nonneg u)

omit [Sheaves L] [Fintype A] in
theorem r_H (ok : g.HasPositiveParameters) : rk ((polys G.D g.κ).ob M) = G.D * g.κ := (rank_object_eq_dim M _).trans (dim_polys M.le_atTop _ ok.1.le)

variable (G) in
def eqns (ok : g.HasPositiveParameters) : Eqns L M.sites (A × Fin g.m) (jets g.η).ι where
  r := G.D * g.κ
  F := imSheaf (all M G g) ((polys G.D g.κ).ob M) (Zn.div ((g.m * g.η) • G.b))
  J := (jets g.η).ob M
  rk_le := by
    rw [sat_imSheaf (mor_all M ok).bundle_graph₃ (neutral_object M _).1, ← r_H M ok]
    exact Lin.Map.rk_image_le ..
  lies := lies_imSheaf (by
    rw [all, Lin.Map.graph_tuple]
    exact (On _).inter fun c => (On _).comap (on_op M ⟨_, sizeLe_tay G ok c⟩)) (on_sites_object M _) _
  neutral := neutral_object M _
  on := on_sites_object M _
  sat_le := by
    rw [sat_imSheaf (mor_all M ok).bundle_graph₃ (neutral_object M _).1]
    exact Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (Lin.Sub.mem_right.2 fun c => operator_mem_object M ⟨_, sizeLe_tay G ok c⟩ x)

theorem r_J (ok : g.HasPositiveParameters) : rk (eqns M G ok).J = g.η := (rank_object_eq_dim M _).trans (dim_jets M.le_atTop ok.2.le)

theorem height_le (ok : g.HasPositiveParameters) : height (eqns M G ok).F ≤ G.D * g.κ * (g.m * g.η * ∫ v, G.b v) := by
  refine (height_imSheaf_le (mor_all M ok) (Zn.div_nonneg simple_mul_smul_b (grid_mul_smul_nonneg ok)) (neutral_object M _).1).trans_eq ?_
  rw [(neutral_object M _).2, zero_add, r_H M ok, Zn.divisorDegree_div simple_mul_smul_b]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem rk_inf_preimage {K : Lin} [GaussianFoundations.Ranked K] {ι κ : Type} [Finite ι] [Finite κ] (f : K.Map ι κ) (H Q) :
    rk (H ⊓ f.preimage Q) = rk H - exc (f.image H) Q := by
  have a := f.rk_exact (H ⊓ f.preimage Q)
  have b := f.rk_exact H
  rw [f.image_inf_preimage, inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le)] at a
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
  linarith

variable [Places L] {S : ModelOverPrimes.Sites Zn.D}

theorem sol_eq (ok : g.HasPositiveParameters) (ω : ModelOverPrimes.Site S) (p : 0 < Δ) {P : A × Fin g.m → L.Sub Unit} (o : ∀ c, On M.sitesᶜ (P c)) :
    sol (Δ := Δ) M ω (conds G g ω.pri) (fun c => redAt _ _ (P c)) = (eqns M G ok).loc ω.v (Δ * ω.ord) P := by
  have a (c : A × Fin g.m) : Admissible (tay G g.κ g.η c.1 c.2) := ⟨_, sizeLe_tay G ok c⟩
  have u := admissible_unif ω.pri (g.m * g.η * G.b ω.pri) (polys G.D g.κ)
  have s (c) := (conds_small G ok ω.pri c).unif_self
  have e : (all M G g).comp (op M (scal (polys G.D g.κ) (unif ω.pri (g.m * g.η * G.b ω.pri)))) =
      .tuple fun c : A × Fin g.m => op M fun D => tay G g.κ g.η c.1 c.2 D * scal (polys G.D g.κ) (unif ω.pri (g.m * g.η * G.b ω.pri)) D := by
    simp only [op_mul M (a _) u]
    rfl
  have i := imAt_eq M ω p (c := g.m * g.η * G.b ω.pri) (mor_all M ok) (ω.hasOrder_div simple_mul_smul_b (grid_mul_smul_nonneg ok))
  rw [e, locMap_tuple ω.regular (mul_pos p ω.ord_pos) fun c => poleAt_zero M ω ((a c).mul u) (s c),
    ← funext fun c => act_of_admissible M ω p (s c) ((a c).mul u)] at i
  have r : (eqns M G ok).r = rk (amb M ω Δ (polys G.D g.κ)) := ((GaussianFoundations.Spec.rk_eq ..).trans (r_H M ok)).symm
  rw [Eqns.loc, r, show imAt _ _ (eqns M G ok).F = _ from i, ← rk_inf_preimage, Eqns.redAt_tgt _ _ _ o]
  refine congrArg (fun U => rk (_ ⊓ U)) (Lin.Sub.ext fun x => ?_)
  simp only [Cond.cut, Lin.Sub.mem_finsetInf, mem_univ, true_implies, Lin.Map.mem_preimage, Lin.Sub.mem_pi]
  rfl

variable {𝒲 : HeightedPlaceSystem} (I : 𝒲.In S) {Ω : Type} {ω : 𝒲.Place}

open Classical in
def gen (G : Germs A) (g : Grid) (P : A → ℕ → 𝒲.L Ω) : ℝ :=
  if ok : g.HasPositiveParameters then (eqns M G ok).gen fun c => I.sub (P c.1 c.2) else 0

def loc (ω : 𝒲.Place) (Δ : ℝ) (G : Germs A) (g : Grid) (P : A → ℕ → Formula (𝒲.L Ω)) : ℝ :=
  sol M (I.site ω) (conds G g (𝒲.pri ω)) fun c => (I.site ω).expr Δ (Model.rename I.sub (P c.1 c.2))

theorem gen_eq (ok : g.HasPositiveParameters) (P : A → ℕ → 𝒲.L Ω) : gen M I G g P = (eqns M G ok).gen fun c => I.sub (P c.1 c.2) :=
  dite_eq_left ok

theorem cost_equation_loss_le_of_isSectionHeightBound (ok : g.HasPositiveParameters) {P : A → ℕ → 𝒲.L Ω} {H : ℝ} (t : IsSectionHeightBound 𝒲 G g P H) :
    (∀ c : A × Fin g.m, Bdl (I.sub (P c.1 c.2))) ∧ (eqns M G ok).cost (fun c => I.sub (P c.1 c.2)) ≤ H := by
  obtain ⟨h, p, le, k⟩ := t
  have r (c : A × Fin g.m) := (GaussianFoundations.Flag.eheight_le_iff p).1 (I.ht_eq _ ▸ le c.1 c.2 c.2.2)
  refine ⟨fun c => (r c).1, ?_⟩
  have := sum_le_sum fun c (_ : c ∈ univ) => mul_le_mul_of_nonneg_left (r c).2 ok.2.le
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at this
  simp only [Eqns.cost, r_J]
  linarith [height_le M (G := G) ok]

variable {M I} (d : Disjoint M.sites I.sites) [Finite Ω] [Nonempty Ω]
include d

theorem on_sub (X : 𝒲.L Ω) : On M.sitesᶜ (I.sub X) := (I.on_sub X).imp fun _ h => ⟨h.1.trans d.subset_compl_left, h.2⟩

theorem loc_eq (ok : g.HasPositiveParameters) (p : 0 < Δ) (P : A → ℕ → 𝒲.L Ω) :
    loc M I ω Δ G g (fun a j => .var (P a j)) = (eqns M G ok).loc (I.site ω).v (Δ * (I.site ω).ord) fun c => I.sub (P c.1 c.2) := by
  rw [loc, I.prime_site]
  exact sol_eq M ok _ p fun _ => on_sub d _

theorem gen_le (P Q : A → ℕ → 𝒲.L Ω) (ok : g.HasPositiveParameters) :
    gen M I G g P ≤ gen M I G g Q + g.η * ∑ a, ∑ j ∈ range g.m, GaussianFoundations.exc (P a j) (Q a j) := by
  rw [gen_eq M I ok, gen_eq M I ok]
  refine (Eqns.gen_le _ (Q := fun c => I.sub (Q c.1 c.2)) (fun _ => on_sub d _) fun _ => on_sub d _).trans_eq ?_
  simp only [r_J, (I.embed Ω).excess_map₃, Fintype.sum_prod_type, sum_range, mul_sum]

theorem gen_map (e : Ω ≃ Ω) (P : A → ℕ → 𝒲.L Ω) (ok : g.HasPositiveParameters) :
    gen M I G g P ≤ gen M I G g fun a j => 𝒲.map e (P a j) := by
  obtain ⟨f, o, h⟩ := I.iso e
  simp only [gen_eq M I ok, h]
  exact (Eqns.gen_map _ (o.imp fun _ h => ⟨h.1.trans d.subset_compl_left, h.2⟩) _).ge

theorem gen_le_loc (P : A → ℕ → 𝒲.L Ω) (p : 0 < Δ) (ok : g.HasPositiveParameters) : gen M I G g P ≤ loc M I ω Δ G g fun a j => .var (P a j) := by
  rw [gen_eq M I ok, loc_eq d ok p]
  exact Eqns.gen_le_loc ..

theorem liouville {P : A → ℕ → 𝒲.L Ω} {H s δ : ℝ} (w : Weight) (ok : g.HasPositiveParameters) (t : IsSectionHeightBound 𝒲 G g P H) (hs : 0 < s) (hδ : 0 < δ) :
    𝒲.weighted w {ω | gen M I G g P + δ < loc M I ω (s * w.d (𝒲.pri ω)) G g fun a j => .var (P a j)} ≤ .ofReal (H / (s * δ)) := by
  refine weighted_le I (((eqns M G ok).cost_bounds_loc_sub_gen (fun _ => on_sub d _) (cost_equation_loss_le_of_isSectionHeightBound M I ok t).1).le (cost_equation_loss_le_of_isSectionHeightBound M I ok t).2) w hs hδ fun ω b p => ?_
  rw [Set.mem_setOf_eq, gen_eq M I ok, loc_eq d ok (mul_pos hs p)] at b
  exact lt_sub_iff_add_lt'.2 b

end ShtukaTheory.Theta.Mx.Global
