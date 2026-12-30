import Gln.GaussianModel.RankTwo.SecondReduction.Series.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.VaryingPlaces
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) {ι κ : Type} [Finite ι] [Finite κ] {θ ε : ℝ} {S : Set Site}

theorem eventually_unit : ∀ᶠ i in Φ.𝒰, 0 < Q.unit (Φ.p i, Φ.v i) := Φ.huge.eventually Q.eventually_unit

theorem tendsto_log : Tendsto (fun i => log (Φ.p i : ℕ)) Φ.𝒰 atTop :=
  (Q.tendsto_log_large.comp (Φ.huge.mono_right Q.hugeFor_le_large)).congr fun _ => by simp

theorem tendsto_leg_atTop (u : Posn) : Tendsto (fun i => u + (Φ.p i).frob) Φ.𝒰 Posn.atTop := Posn.tendsto_atTop.2 (tendsto_atTop_add_const_left _ u.1 Φ.tendsto_log)

theorem tendsto_leg (u : Posn) : Tendsto (fun i => u + (Φ.p i).frob) Φ.𝒰 (cocompact Posn) := (Φ.tendsto_leg_atTop u).mono_right Posn.atTop_le_cocompact

instance : Unbounded (Φ.𝒰 : Filter Φ.I) := ⟨_, tendsto_nat_floor_atTop.comp Φ.tendsto_log⟩

theorem tendsto_reductionRankModulo (X Y : Φ.I → L.Sub ι) [HasLim X] [HasLim Y] (p : 0 < θ) :
    Tendsto (fun i => Q.reductionRankModulo (Φ.p i, Φ.v i) θ (X i) (Y i)) Φ.𝒰 (𝓝 (excMod (Φ.unit * θ) (Φ.limit.lim X) (Φ.limit.lim Y))) := by
  have u := Φ.unit_pos
  set r := fun i => Φ.unit * θ / (Q.unit (Φ.p i, Φ.v i) / ord (Planes.power W (Φ.p i) 1) (Φ.v i))
  have t : Tendsto r Φ.𝒰 (𝓝 θ) := by simpa [u.ne'] using! (tendsto_const_nhds (x := Φ.unit * θ)).div Φ.tendsto_unit u.ne'
  have z : Tendsto (fun i => (|r i - θ| / r i + |θ - r i| / θ) * Nat.card ι) Φ.𝒰 (𝓝 0) := by
    simpa using (((t.sub_const θ).abs.div t p.ne').add ((t.const_sub θ).abs.div_const θ)).mul_const (Nat.card ι : ℝ)
  refine (Φ.limit.tendsto_excMod X Y (mul_pos u p)).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ z)
  filter_upwards [Φ.eventually_unit, Φ.tendsto_unit.eventually_const_lt u, t.eventually_const_lt p] with i a b c
  have o := (div_pos_iff_of_pos_left a).1 b
  have e : Q.reductionRankModulo (Φ.p i, Φ.v i) (r i) (X i) (Y i) = Tests.exc (testAt (Planes.power W (Φ.p i) 1) (Φ.v i)) (Φ.unit * θ) (X i) (Y i) := by
    rw [reductionRankModulo, show r i * Q.unit (Φ.p i, Φ.v i) = ord (Planes.power W (Φ.p i) 1) (Φ.v i) * (Φ.unit * θ) by simp only [r]; field_simp,
      excTo_eq_testAt _ _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]
  have k : exc (X i) (Y i) ≤ Nat.card ι := (excess_le_rk₂ ..).trans (rk_le_card _)
  have h := Q.reductionRankModulo_le_add_depth (x := (Φ.p i, Φ.v i)) (X i) (Y i) p.le c
  have h' := Q.reductionRankModulo_le_add_depth (x := (Φ.p i, Φ.v i)) (X i) (Y i) c.le p
  grw [k] at h h'
  have : 0 ≤ |r i - θ| / r i * Nat.card ι := by positivity
  have : 0 ≤ |θ - r i| / θ * Nat.card ι := by positivity
  rw [← e, Real.dist_eq, abs_le]; constructor <;> linarith

section
variable (X Y : L.Sub ι) (Z : L.Sub κ) (f : Mat ι κ)

@[simp] theorem rk_baseSubspace : rk (Φ.old X) = rk X := Φ.limit.rk_lim_eq tendsto_const_nhds

theorem excMod_baseSubspace (p : 0 < θ := by positivity) : excMod θ (Φ.old X) (Φ.old Y) = exc X Y := by
  have q := div_pos p Φ.unit_pos
  simpa [mul_div_cancel₀ _ Φ.unit_pos.ne'] using
    tendsto_nhds_unique (Φ.tendsto_reductionRankModulo (fun _ => X) (fun _ => Y) q) ((Q.tendsto_reductionRankModulo (P := ⊤) trivial trivial q).comp Φ.huge)

@[simp] theorem excess_baseSubspace : exc (Φ.old X) (Φ.old Y) = exc X Y :=
  (Φ.limit.excess_lim_le₂ (.of_forall fun _ => le_rfl)).antisymm ((Φ.excMod_baseSubspace X Y one_pos).ge.trans (reducedExcess_le_excess ..))

@[simp] theorem excess_red_baseSubspace : exc (red (Φ.old X)) (red (Φ.old Y)) = exc X Y :=
  tendsto_nhds_unique (tendsto_excMod_zero ..) (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ p => (Φ.excMod_baseSubspace X Y p).symm))

def baseSubspaceEmb : SitedFieldEmbedding L Φ.K := ((Φ.limit.point.toPPoint ⊤).after (udiag Φ.𝒰 L) fun _ _ _ => trivial).toSitedFieldEmbedding fun _ _ X Y => by
  have := Φ.excess_baseSubspace X Y; rw [exc, exc, rk_baseSubspace] at this; exact (sub_left_inj.1 this).ge

def baseResidueEmb : SitedFieldEmbedding L Φ.K.Res := ((Φ.limit.redPoint.toPPoint ⊤).after (udiag Φ.𝒰 L) fun _ _ _ => trivial).toSitedFieldEmbedding fun _ _ X Y => by
  have := Φ.excess_red_baseSubspace X Y; rw [exc, exc, red.rk_eq, rk_baseSubspace] at this; exact (sub_left_inj.1 this).ge

theorem baseSubspaceEmb_apply : Φ.baseSubspaceEmb X = Φ.old X := rfl
theorem baseResidueEmb_apply : Φ.baseResidueEmb X = red (Φ.old X) := rfl

theorem auxiliaryOperator_top : Φ.old (⊤ : L.Sub ι) = ⊤ := by simp
theorem baseSubspace_bot : Φ.old (⊥ : L.Sub ι) = ⊥ := by simp
@[simp] theorem baseSubspace_inf : Φ.old (X ⊓ Y) = Φ.old X ⊓ Φ.old Y := by simp [← baseSubspaceEmb_apply]
@[simp] theorem baseSubspace_sup : Φ.old (X ⊔ Y) = Φ.old X ⊔ Φ.old Y := by simp [← baseSubspaceEmb_apply]
@[simp] theorem compatible_with_map : Φ.old (X.map f) = (Φ.old X).map f := by simp [← baseSubspaceEmb_apply]
@[simp] theorem baseSubspace_comap : Φ.old (Z.comap f) = (Φ.old Z).comap f := by simp [← baseSubspaceEmb_apply]
theorem baseSubspace_prod : Φ.old (X.prod Z) = (Φ.old X).prod (Φ.old Z) := by simp [← baseSubspaceEmb_apply]
theorem baseSubspace_pow (X : L.Sub Unit) : Φ.old (X.pow ι) = (Φ.old X).pow ι := by simp [← baseSubspaceEmb_apply]
theorem baseSubspace_perm (g) : Φ.old (perm g X) = perm g (Φ.old X) := Φ.limit.lim_perm ..

variable {X Y} in
@[gcongr] theorem auxiliaryOperator_mono (l : X ≤ Y) : Φ.old X ≤ Φ.old Y := Φ.limit.lim_le_lim fun _ => l

variable {X} in
theorem on_baseSubspace (o : On S X) : On S (Φ.old X) := Φ.baseSubspaceEmb.on o

theorem red_eq_red_const_map : red (Φ.old (X.map f)) = (red (Φ.old X)).map f := by simp only [← baseResidueEmb_apply]; simp

theorem test_compatible (p : 0 < θ := by positivity) : test θ f (Φ.old X) = rk (X.map f) :=
  le_antisymm (by grw [test_le_rk_map f _ p, ← compatible_with_map, rk_baseSubspace]) (by grw [← rk_map_red_le_test f _ p, ← red_eq_red_const_map, red.rk_eq, rk_baseSubspace])

theorem lat_embed_map : lat (Φ.old (X.map f)) = (lat (Φ.old X)).map f := by
  refine (eq_of_le_of_lead_le (by simpa using lat_map_le f (Φ.old X)) fun t => ?_).symm
  rcases le_or_gt 0 t with h | h
  · rw [lead_lat _ h, red_eq_red_const_map, ← fib_lat_map]; simpa [lead, twist_zero] using lead_mono h (le_refl ((lat (Φ.old X)).map f))
  · simp [lead_eq_bot (lat_le_ball _) h]

theorem lat_embed_sup : lat (Φ.old (X ⊔ Y)) = lat (Φ.old X) ⊔ lat (Φ.old Y) := by
  rw [Lin.Sub.sup_eq_map, lat_embed_map, baseSubspace_prod, lat_prod, ← Lin.Sub.sup_eq_map]

theorem len_baseSubspace (p : 0 ≤ θ) : len (lat (Φ.old X)) (sub (Φ.old Y) ⊔ ball θ) = θ * exc X Y := by
  rcases p.eq_or_lt with rfl | p
  · rw [zero_mul]; exact len_of_le (le_sup_of_le_right (lat_le_ball _))
  · rw [← mul_excMod _ _ p, Φ.excMod_baseSubspace X Y p]

end

variable {P P' : SubField L} {A B : Posn → L.Sub ι} {C : Posn → L.Sub κ}

@[simp] theorem far_const (X : L.Sub ι) (u) : Φ.far (fun _ => X) u = Φ.old X := rfl

theorem far_add_const (A : Posn → L.Sub ι) (s u) : Φ.far (fun t => A (t + s)) u = Φ.far A (u + s) := by simp only [far, add_right_comm]

theorem hasLim (a : Q.IsFn P A) (u) : HasLim fun i => A (u + (Φ.p i).frob) := have ⟨_, c, o⟩ := a.sites; .of_on c fun _ => o _

variable (a : Q.IsFn P A)
include a

theorem rk_far (u) : rk (Φ.far A u) = grk A := have := Φ.hasLim a u; Φ.limit.rk_lim_eq (a.tendsto_rk.comp (Φ.tendsto_leg u))

theorem on_far (o : ∀ t, On S (A t)) (u) : On S (Φ.far A u) := have := Φ.hasLim a u; Φ.limit.on_lim (.of_forall fun _ => o _)

theorem far_perm (g u) : Φ.far (fun t => perm g (A t)) u = perm g (Φ.far A u) := have := Φ.hasLim a u; Φ.limit.lim_perm ..

theorem far_prod (c : Q.IsFn P' C) (u) : Φ.far (fun t => (A t).prod (C t)) u = (Φ.far A u).prod (Φ.far C u) :=
  have := Φ.hasLim a u; have := Φ.hasLim c u; Φ.limit.lim_prod ..

omit a in
theorem far_pow {A : Posn → L.Sub Unit} (a : Q.IsFn P A) (u) : Φ.far (fun t => (A t).pow ι) u = (Φ.far A u).pow ι :=
  have := Φ.hasLim a u; Φ.limit.lim_pow ..

theorem excess_far_le (b : Q.IsFn P' B) (h : ∀ᶠ t in Posn.atTop, exc (A t) (B t) ≤ ε) (u) : exc (Φ.far A u) (Φ.far B u) ≤ ε :=
  have := Φ.hasLim a u; have := Φ.hasLim b u; Φ.limit.excess_lim_le₂ ((Φ.tendsto_leg_atTop u).eventually h)

theorem dist_far_le {u u'} (h : ∀ᶠ t in Posn.atTop, dist (A (u + t)) (A (u' + t)) ≤ ε) : dist (Φ.far A u) (Φ.far A u') ≤ ε :=
  have := Φ.hasLim a u; have := Φ.hasLim a u'; Φ.limit.dist_lim_le (by simpa using (Φ.tendsto_leg_atTop 0).eventually h)

theorem uniformContinuous_far : UniformContinuous (Φ.far A) := by
  refine Metric.uniformContinuous_iff_le.2 fun ε e => (a.uniform e).imp fun δ ⟨d, h⟩ => ⟨d, fun u u' l => Φ.dist_far_le a ?_⟩
  filter_upwards [(((Posn.tendsto_add_atTop u').congr (add_comm · u')).mono_right Posn.atTop_le_cocompact).eventually h] with t h
  exact h _ (by simpa [dist_eq_norm] using! l)

theorem continuous_far : Continuous (Φ.far A) := (Φ.uniformContinuous_far a).continuous

theorem excMod_far (b : Q.IsFn P' B) (p : 0 < θ) (u) : excMod (Φ.unit * θ) (Φ.far A u) (Φ.far B u) = Q.taylor θ u A B :=
  have := Φ.hasLim a u; have := Φ.hasLim b u
  tendsto_nhds_unique (Φ.tendsto_reductionRankModulo _ _ p) (by simpa only [Function.comp_def] using (a.toTop.tendsto_taylor b.toTop p u).comp Φ.huge)

theorem excess_far_eq_genericExcess (b : Q.IsFn P' B) (u) : exc (Φ.far A u) (Φ.far B u) = genericExcess A B := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun _ h => Φ.excess_far_le a b (Posn.atTop_le_cocompact ((a.tendsto_excess₂ b).eventually_le_const h)) u) ?_
  refine le_of_tendsto (a.toTop.taylor_deep b.toTop u) ((eventually_gt_atTop 0).mono fun θ p => ?_)
  rw [← Φ.excMod_far a b p]; exact reducedExcess_le_excess _ _ (mul_pos Φ.unit_pos p)

theorem far_mono (b : Q.IsFn P' B) (l : ∀ t, A t ≤ B t) (u) : Φ.far A u ≤ Φ.far B u :=
  have := Φ.hasLim a u; have := Φ.hasLim b u; Φ.limit.lim_le_lim fun _ => l _

theorem far_sup (b : Q.IsFn P' B) (u) : Φ.far (fun t => A t ⊔ B t) u = Φ.far A u ⊔ Φ.far B u := by
  have c := a.toTop.sup b.toTop
  refine (eq_of_le_of_rk_le (sup_le (Φ.far_mono a c (by simp) u) (Φ.far_mono b c (by simp) u)) ?_).symm
  have := Φ.excess_far_eq_genericExcess a b u
  rw [a.genericExcess_eq b, exc, Φ.rk_far b] at this; rw [Φ.rk_far c]; linarith

theorem far_inf (b : Q.IsFn P' B) (u) : Φ.far (fun t => A t ⊓ B t) u = Φ.far A u ⊓ Φ.far B u :=
  have := Φ.hasLim a u; have := Φ.hasLim b u; Φ.limit.lim_sup_iff_inf.1 (Φ.far_sup a b u)

theorem far_map (f : Mat ι κ) (u) : Φ.far (fun t => (A t).map f) u = (Φ.far A u).map f := by
  have := Φ.hasLim a u
  refine dist_eq_zero.1 ((Φ.limit.dist_lim_inf_ker f _).symm.trans (dist_eq_zero.2 ?_))
  simpa [Lin.Sub.ker] using! Φ.far_inf a (IsFn.const (Q := Q) (P := ⊤) (X := Lin.Sub.ker f) trivial) u

theorem far_comap (f : Mat κ ι) (u) : Φ.far (fun t => (A t).comap f) u = (Φ.far A u).comap f := by
  have h {L : Lin} (X : L.Sub ι) : X.comap f = ((⊤ : L.Sub κ).prod X ⊓ relOfMat f).map .fst := by
    ext x; rw [mem_map_fst]; simp [Lin.Sub.Rel, relOfMat, sub_eq_zero]
  have t : Q.IsFn ⊤ fun _ => (⊤ : L.Sub κ) := .const trivial
  have r : Q.IsFn ⊤ fun _ => (relOfMat f : L.Sub _) := .const trivial
  simp only [h]; rw [Φ.far_map ((t.prod a.toTop).inf r), Φ.far_inf (t.prod a.toTop) r, Φ.far_prod t a]; simp

end RankTwoForms.Integers.HugePrime
