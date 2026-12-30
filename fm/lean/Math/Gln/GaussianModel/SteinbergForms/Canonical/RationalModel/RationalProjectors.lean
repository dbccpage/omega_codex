import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.MiddleFibre
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Descent
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFunctions.Spans
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.Limit
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.AlgebraicReading
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.SectionRatio

noncomputable section

namespace SteinbergForms.Canonical.Model.Const

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filling Filter Topology Lin.Sub Cover Cover.Lengths
open Filling.Divisor (std)
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep deep_iff)
open PairedFactors (dep)

variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ : Type} [Finite ι] [Finite κ] {θ ε : ℝ} {U : Set Site}

theorem dep_preact {f : K.Map ι κ} {R : K.Sub ι} (i : f.act (ball 0) ≤ ball 0) (X : K.Sub κ) (p : 0 < θ) :
    dep θ (lat R) (f.submodulePreimage (ball θ ⊔ sub X)) = θ * excMod θ (f.graph ⊓ R.comap .fst) (X.comap .snd) := by
  have a : f.act (lat R) = (lat (f.graph ⊓ R.comap .fst)).map .snd := by
    rw [lat, lat, ← ball_prod (ι := ι) (κ := κ)]; ext y
    simp only [mem_act, mem_map_snd, Lin.Sub.Rel, mem_inf, Hom.map_inf, Hom.map_graph, Hom.map_comap, Lin.Map.mem_graph]
    refine exists_congr fun x => ?_
    have := fun h : x ∈ ball 0 => i ((mem_act _).2 ⟨x, h, rfl⟩)
    aesop (erase simp ball_prod)
  have b : (sub X ⊔ ball θ).comap .snd = sub (X.comap .snd) ⊔ (ball θ : K.Mod (ι ⊕ κ)) := by
    have (Z : K.Mod κ) : Z.comap .snd = (⊤ : K.Mod ι).prod Z := by simp [Lin.Sub.prod]
    rw [Hom.map_comap, this, this, ← ball_prod, ← Lin.Sub.prod_sup, top_sup_eq]
  rw [mul_excMod, ← b, ← len_map .snd (lat _) (sub X ⊔ ball θ), ← a, sup_comm (sub X), FilledFibreForms.len_act_eq _ _ _ (((act_mono _ (lat_le_ball _)).trans i).trans_within (by within)), dep,
    inf_of_le_left (lat_le_ball _), sup_of_le_right (act_le_iff.1 ((act_ball_le i θ).trans le_sup_left))]

variable [SteinbergRankThree.Datum]

structure Along (A : K.Sub Unit) (P : Bop K) : Prop where
  deep : Deep 0 P
  kills : (Bop.val P).image A ≤ ⊥
  range : (Bop.val (1 - P)).range ≤ A

theorem Along.smul {A} {P : Bop K} (h : Along A P) (g : Equiv.Perm Site) : Along (perm g A) (g • P) :=
  ⟨h.deep.perm g, by simpa using (perm g).mono h.kills, by simpa using (perm g).mono h.range⟩

theorem on_smul {P : Bop K} (o : P.On U) (g : Equiv.Perm Site) : (g • P).On (g '' U) := by simpa [Bop.On] using On.image o g

theorem Along.preact_ball_eq_sup_sub {A} {P : Bop K} (h : Along A P) : (Bop.val P).submodulePreimage (ball θ) = ball θ ⊔ sub A := by
  refine le_antisymm ?_ (act_le_iff.1 (by grw [act_sup, act_sub, h.kills, act_ball_le (deep_iff.1 h.deep)]; simp))
  nth_rw 1 [← act_one ((Bop.val P).submodulePreimage _), ← _root_.map_one Bop.val, ← add_sub_cancel P 1, _root_.map_add]
  exact (act_add_le ..).trans (sup_le_sup (act_le_iff.2 le_rfl) (by grw [← h.range, ← act_sub]; exact act_mono _ (by simp)))

theorem exists_along_near {A C : K.Sub Unit} (l : rk C ≤ 1 - rk A) :
    ∃ P, Along A P ∧ dist (Bop.val P).graph (C.comap .snd ⊓ A.comap (.fst - .snd)) ≤ 2 * (1 - rk A - exc (red C) (red A)) := by
  obtain ⟨Z, -, i, near⟩ := (rich_top (Ω := K.Res)).exists_isCompl_near (X := red A) (D := red C) auxiliaryOperator_top trivial
  obtain ⟨B, rfl, close⟩ := exists_lift_near C Z
  have j := isCompl_of_red i.symm
  have int : (projAlong j).act (ball 0) ≤ ball 0 := (act_projAlong j (by
    simpa [j.sup_eq_top, lat, inf_comm] using (lat_sup (red_sup_of_disjoint' i.symm.disjoint)).symm)).trans_le inf_le_left
  obtain ⟨P, e⟩ := Cover.Rational.exists_bop_val_eq (int.trans_within (by within))
  refine ⟨P, ⟨deep_iff.2 (by rwa [Bop.lattice, e]), by simp [e, image_projAlong, j.symm.inf_eq_bot],
    Lin.Map.image_le_iff.2 fun x _ => by simpa [e] using sub_projAlong_mem j x⟩, ?_⟩
  grw [e, projAlong, Lin.Map.graph_ofGraph, dist_inf_inf, dist_comap_le, dist_comm, close, dist_comm, near]
  have := rk_sup_add_inf (red A) (red C)
  simp [exc, sup_comm (red C)] at this ⊢; linarith

theorem exists_along_family {P : Type} {A : P → K.Sub Unit} {C : K.Sub Unit} (c : U.Countable) (o : ∀ y, On U (A y)) (l : ∀ y, rk C ≤ 1 - rk (A y)) :
    ∃ S : Set Site, S.Countable ∧ ∀ y, ∃ f, Along (A y) f ∧ f.On S ∧
      dist (Bop.val f).graph (C.comap .snd ⊓ (A y).comap (.fst - .snd)) ≤ 2 * (1 - rk (A y) - exc (red C) (red (A y))) := by
  obtain ⟨R, cR, oC⟩ := exists_on C
  obtain ⟨S, -, s, into⟩ := Canonical.exists_perm_into (c.union cR) Set.countable_empty (Set.empty_disjoint _)
  refine ⟨S, s, fun y => ?_⟩
  obtain ⟨f, a, l⟩ := exists_along_near (l y)
  obtain ⟨V, v, on⟩ := exists_on (Bop.val f).graph
  obtain ⟨g, fix, sub⟩ := into V v
  rw [← (perm g).dist_eq, Hom.map_inf, Hom.map_comap, Hom.map_comap, On.fixed (On.inl (o y)) fix, On.fixed (On.inr oC) fix, Hom.map_graph] at l
  exact ⟨g • f, On.fixed (On.inl (o y)) fix ▸ a.smul g, (on_smul on g).mono sub, l⟩

variable {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {Γ P : Type} [Group Γ] {G : DimGroup} [MulAction G P] {X : Variety K G P} {T : Y.Toric Γ} {var : X.Var} {φ : Mapped T var}
  {k k₀ : SubField K} (𝒮 : Set (Set Y.Pt)) (h : φ.Contains k k₀) (σ : PairedFactors.Scales) {A : K.Sub Unit} (m : var.field A) (c : U.Countable) (d : Disjoint Y.sites U)
  (o : ∀ y, On U (φ.emb y A))
include m

theorem near_of {C : K.Sub Unit} {f : Y.Pt → Bop K} (x : k C)
    (le : (Y.gauss.mean fun y => dist (Bop.val (f y)).graph (C.comap .snd ⊓ (φ.emb y A).comap (.fst - .snd))) ≤ ε) : (nearly 𝒮 h σ).Near ε f := by
  have mem := PiecewiseExpression.of (𝒮 := 𝒮) (((Mapped.Formula.const (φ := φ) x).comap (.snd : Mat (Unit ⊕ Unit) _)).inf ((Mapped.Formula.emb m).comap (.fst - .snd)))
  exact ⟨fun _ => _, mem, fun _ => le⟩

include c o

include h in
theorem exists_transverse (p : 0 < ε) : ∃ C, k C ∧ rk C ≤ 1 - rk A ∧ (Y.gauss.mean fun y => 2 * (1 - rk A - exc (red C) (red (φ.emb y A)))) ≤ ε := by
  obtain ⟨_, ⟨C, x, rfl⟩, small, general⟩ := Rational.Turns.exists_general (Rational.Turns.red (Rational.turns_emb h m (b := 1) Class.HasMap.one) h.toSplit)
    (h.rich.range _) c (fun y => red.on (by simpa using o y)) (sub_nonneg.2 (rk_le_one A)) (half_pos p)
  refine ⟨C, h.le x, (red.rk_eq C).ge.trans small, ?_⟩
  rw [Weight.const_mul, Weight.map_sub]
  change _ ≤ (Y.gauss.mean fun y => exc (red C) _) + _ at general
  simp [excess_of_ge₂, (φ.emb _).rk_eq m] at general ⊢; linarith

include d

theorem exists_near_along (p : 0 < ε) : ∃ (S : Set Site) (f : _), S.Countable ∧ Disjoint Y.sites S ∧ (nearly 𝒮 h σ).Near ε f ∧ ∀ y, Along (φ.emb y A) (f y) ∧ (f y).On S := by
  have r y : rk (φ.emb y A) = rk A := (φ.emb y).rk_eq m
  obtain ⟨C, x, small, general⟩ := exists_transverse h m c o p
  obtain ⟨S, s, all⟩ := exists_along_family (C := C) (A := (φ.emb · A)) c o fun y => by rwa [r]
  simp only [r] at all
  choose f along on near using all
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint c s Y.countable d
  replace near := near_of 𝒮 h σ m x ((Y.gauss.mean.mono near).trans general)
  exact ⟨_, g • f, s.image g, off, (nearly 𝒮 h σ).perm g near, fun y => ⟨by simpa only [On.fixed (o y) fix, Pi.smul_apply] using (along y).smul g, on_smul (on y) g⟩⟩

variable {𝒮 h σ} {V : ValuedPow (hyperfilter ℕ) 1 K} {v : SteinbergRankThree.Limit.Scaled V} {Z : Twigs (common 𝒮 h σ)}

omit m c d o in
open Ultra in
theorem dep_ultra (B : K.Sub Unit) (w E) (p : 0 < θ) :
    dep θ (lat ((ultra Y v).frame _)) (((ultra Y v).gauss.jet (std n w) E).submodulePreimage ((ball θ ⊔ sub (V.diag one_pos B)).pow _)) =
      dep θ (lat (Y.frame _)) ((Y.gauss.jet (std n w) E).submodulePreimage ((ball θ ⊔ sub B).pow _)) := by
  have key {ι κ : Type} [Finite ι] [Finite κ] {f : K.Map ι κ} {g R R'} (e : (V.diag one_pos).onMap ((scalarMap 0).comp f) = g) (r : R' = V.diag one_pos R)
      (i : f.act (ball 0) ≤ ball 0) (j : g.act (ball 0) ≤ ball 0) :
      dep θ (lat R') (g.submodulePreimage ((ball θ ⊔ sub (V.diag one_pos B)).pow _)) = dep θ (lat R) (f.submodulePreimage ((ball θ ⊔ sub B).pow _)) := by
    have := dep_preact (R := R') j (V.diag one_pos (B.pow _)) p
    conv_rhs at this => rw [← e, r, ← Hom.map_graph, ← Hom.map_comap, ← Hom.map_comap, ← Hom.map_inf, (V.isScalingEmbedding₂ one_pos).excMod_eq _ _ p, mul_one,
      ← dep_preact (by simpa [act_comp] using i) _ p]
    have z (M : K.Mod κ) : ((scalarMap 0).comp f).submodulePreimage M = f.submodulePreimage M := eq_of_forall_le_iff fun _ => by simp [← act_le_iff, act_comp]
    simpa [z, Lin.Sub.pow_sup] using this
  exact key (onMap_diag ((ultra Y v).tends_jet E fun _ => height_std ..)) (frame_ultra _) (jet_ball w E) (jet_ball (Y := (ultra Y v).toFibre) w E)

open Ultra in
theorem spans_emb [HasRationals V.K] (slow : Z.Slow) (plain : Plain Z) {R : Rules (ultra Y v).toFibre} (eq : R.ring = ring (ultra Y v) (nearly 𝒮 h σ))
    (span : Spanning (fun _ : ℕ => Y) fun _ => (φ.emb · A)) : R.rationals.Spans U fun w => V.diag one_pos (sections Y (wt n w) (φ.emb · A)) := by
  have d' : Disjoint (ultra Y v).sites U := (sites_limit (ultra Y v)).symm ▸ d
  have reads := Spanning.reads (ultra Y v) span c d' fun _ => o
  have same := reads.value_eq.trans (V.diag_apply one_pos (value Y (φ.emb · A))).symm
  choose S G s off near along on using fun i => exists_near_along 𝒮 h σ m c d o (Nat.one_div_pos_of_nat (n := i))
  obtain ⟨P, rep⟩ := exists_rep (L := ultra Y v) (along · · |>.deep)
  have seq : (nearly 𝒮 h σ).Seq (hyperfilter ℕ) G := fun _ p =>
    ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).eventually_le_const p).mono fun i _ => Nearly.mono _ (near i)
  have above := rep.above (.of_forall fun i => .of_forall (along i · |>.deep))
  have lim : ∀ᶠ x in (ultra Y v).gauss.mean.ae, Along (V.lim fun i => φ.emb ((ultra Y v).pt x i) A) (P x) := (rep.and above).mono fun x ⟨g, a⟩ =>
    ⟨a, (Filling.Tends.image_le g _).trans (by simp [le_bot_iff.1 (along _ _).kills]), by
      simpa using (Filling.Tends.image_le (Goes.one.sub g) fun _ => ⊤).trans (V.lim_mono (.of_forall fun i => (along i _).range))⟩
  have cuts : R.Cuts U (fun x => V.lim fun i => φ.emb ((ultra Y v).pt x i) A) P := by
    refine ⟨⟨reads.value_eq ▸ reads, fun _ => V.on_lim (.of_forall fun _ => o _)⟩, c, d', ⟨eq ▸ ⟨_, _, above, rep, seq⟩, above⟩,
      eventually_congr (lim.mono fun x a => by rw [← a.preact_ball_eq_sup_sub, ← act_le_iff, ← Bop.lattice_mul, deep_iff]; rfl), fun pw b pb δ pδ => ?_⟩
    obtain ⟨w, w₀, rfl⟩ := exists_width σ Y pw
    obtain ⟨ε, ⟨⟨N, H⟩, p⟩, thin⟩ := (((exists_descent (L := ultra Y v) (N := nearly 𝒮 h σ) slow plain Iff.rfl w₀ pb).and self_mem_nhdsWithin).and <| eventually_all.2 fun i =>
      nhdsWithin_le_nhds (((continuous_const_mul (σ.scale i)).tendsto 0).eventually_le_const (u := δ) (by simpa))).exists
    refine ⟨_, N, fun i => ⟨mul_pos (σ.pos i) p, thin i⟩, fun θ one e few => ?_⟩
    have θ₀ : 0 < θ := by positivity
    rw [eq, show e + θ * b = θ * ((σ.chart Y).vol w + b) - (θ * (σ.chart Y).vol w - e) by ring]
    refine H θ one (Set.countable_iUnion s) (Set.disjoint_iUnion_right.2 off) rep seq (fun i y => ⟨(along i y).deep, (on i y).mono (Set.subset_iUnion S i)⟩)
      fun a pa => .of_forall fun i => ⟨_, le_rfl, .inl ⟨_, U, c, d, o, Spanning.reads_term (ultra Y v) span c d' (fun _ => o) 0, Y.gauss.mean.le_const (fun y => ?_) (by have := θ₀.le; fun_prop), fun E => ?_⟩⟩
    · exact (len_of_le (le_sup_of_le_right (by simpa [(along i y).preact_ball_eq_sup_sub] using le_sup_of_le_right (lat_le_sub _)))).trans_le (by positivity)
    have l := few E
    rw [null, same, dep_ultra _ _ _ θ₀, dep, inf_of_le_left (lat_le_ball _)] at l
    exact l.trans (sub_sub_cancel ..).ge
  convert cuts.spans using 2
  exact (sections_ultra (height_standard _) _).trans (by rw [sections, same]; rfl)

end SteinbergForms.Canonical.Model.Const
