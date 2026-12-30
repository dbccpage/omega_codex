import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Lift

namespace SteinbergForms.Canonical.Folding.Generate
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open RankTwoForms.Heights (Nearly)
open Cover.Lengths (value)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {X : Target Y} {s : Scales} {α : Type} [Finite α]
  {S T U V : Set Site} {a b d t w β ε θ ρ : ℝ} {κ : Y.Pt → Bop K} {B : Y.Pt → K.Sub Unit} {A : α → Y.Pt → K.Sub Unit}

variable (Y s) in
structure FrameQuotientSections (T V : Set Site) (A : α → Y.Pt → K.Sub Unit) (B : Y.Pt → K.Sub Unit) (ν a θ γ ρ : ℝ) where
  g : Equiv.Perm Site
  σ : K.Map (Fin (Y.dim (level s n a))) Unit
  W : Set Site
  fix : ∀ x ∈ T, g x = x
  sites : Y.sites ⊆ W ∧ g '' W ⊆ V ∧ Disjoint T W
  on : On W σ.graph
  integral : σ.act (ball 0) ≤ ball 0
  values (i) : (Y.gauss.mean fun y => exc (perm g (σ.image (sec Y s a (A i)))) (A i y ⊔ B y)) ≤ ρ * ν
  long {I c e} : I ≤ R Y s a → Lies (Y.sites ∪ T) I → Nearly c (e * size Y s a) (R Y s a) I → c < θ →
    ν * (θ * (1 - γ - 2 * e) - 2 * c) ≤ Y.gauss.mean fun y => dep θ (move g (σ.act I)) (sub (B y))

set_option maxHeartbeats 800000 in
theorem exists_thinCell (packs : X.Packs s.div) (values : Values X s) (h : IsBase X s U B b w (ε * w) ε κ) (expr : IsExpr X B)
    (gen : (Y.gauss.mean fun y => gens (ball d) ((κ y).lattice ⊔ sub (B y)) + (b - exc ⊤ (B y))) ≤ ρ * b) (cT : T.Countable) (far : Disjoint (Y.sites ∪ T) U)
    (dT : Disjoint Y.sites T) (fam : ∀ i, Fam Y T (A i) ∧ IsExpr X (A i)) (pw : 0 < w) (pε : 0 < ε) (pρ : 0 < ρ) (pd : 0 ≤ d) (pθ : 0 < θ) (wide : 2 * ε * w ≤ β) :
    ∃ V Z q ν t, Disjoint T V ∧ 0 < ν ∧ β + w ≤ t ∧ Nonempty (Line X V Z (fun _ => (1 + 4 * ε) * w) ν (2 * ε * w)) ∧
      Trivial s V Z κ q ν (β + w) β t (size Y s (β + (1 + 4 * ε) * w) - (1 - 4 * ρ) * size Y s (β + w)) (4 * ρ) ∧
        Nonempty (FrameQuotientSections Y s T V A Z ν (2 * ε * w + w) θ (5 * ρ + 2 * d / θ + (size Y s ((1 + 6 * ε) * w) / size Y s (2 * ε * w + w) - 1)) (4 * ρ)) := by
  obtain ⟨ℓ⟩ := h.line
  have pεw := mul_pos pε pw
  have pt : 0 < 2 * ε * w := by positivity
  have pb := h.pos
  have dU : Disjoint Y.sites U := by sites
  have off : Off Y.sites κ := fun y => (h.on y).mono dU.subset_compl_left
  obtain ⟨z, narrow⟩ := (h.base.eventually off (u := 2 * ε * w) (by linarith)).exists
  obtain ⟨t, base, top⟩ := ((h.base.eventually off (u := β) (by linarith)).and (eventually_ge_atTop (β + w))).exists
  have long := base.1.long pd ℓ.corank gen
  obtain ⟨p, dp⟩ := packs (fun _ => 2 * ε * w) (fun _ => pt) _ (cT.union ℓ.countable)
  have dR : Disjoint p.R.sites (T ∪ U) := by rw [p.sites_eq]; sites
  obtain ⟨σ, W, cW, dW, oσ, lifts⟩ := long.exists_lifts p ℓ.fam h.on ℓ.countable cT (by sites) (by sites) ℓ.corank (by positivity) narrow
  obtain ⟨N, cN, lN, dN, wN⟩ : ∃ N : Set Site, N.Countable ∧ U ⊆ N ∧ Disjoint (p.R.sites ∪ T) N ∧ W ⊆ p.R.sites ∪ N :=
    ⟨U ∪ W \ p.R.sites, ℓ.countable.union (cW.mono Set.sdiff_subset), le_sup_left, by sites, by sites⟩
  replace oσ := On.mono oσ wN
  obtain ⟨g, fix, dg⟩ := exists_copy (cT.union cN) p.R.countable (p.R.countable.union (cT.union cN)) (by sites)
  let r := Scales.reader p fun _ => 2 * ε * w + w
  have sub : Y.sites ⊆ p.R.sites := r.subset
  have pair : Pair (T ∪ N) r r g := have d : Disjoint p.R.sites (T ∪ N) := (by sites); ⟨fix, d, d, dg.mono_left le_sup_left⟩
  have pu := p.R.unit_pos
  have width : r.R.width = _ := p.width_eq
  have vals (i) := values p (M := σ.image (sec Y s _ (A i))) (cT.union cN) pair.off ((fam i).1.inl.sup (ℓ.fam.mono lN).inr) ((fam i).2.sup expr)
    (Class.HasMap.image (On.mono oσ (by sites)) (On.mono ((fam i).1.reads.on_sections cT (fam i).1.on) (by sites)))
    (lifts.jets (fam i).1) (4 * ρ * (b * p.R.unit)) (by positivity)
  obtain ⟨ψ, ⟨thin, ne, peak⟩, vals, joint⟩ := ((r.thin.and (Cell.thin_ne_zero.and (thin_peak X (a := 0) (c := fun _ => ε * w) fun _ => pεw))).and ((eventually_all.2 vals).and
    (pair.product ℓ (le_sup_of_le_right lN) (u := fun _ => (1 + 6 * ε) * w) (fun _ => by rw [width]; linarith) (fun _ => by rw [width]; linarith) (cT.union cN) pθ))).exists
  have pa := Cell.area_pos.2 ne
  obtain ⟨x, near, mem⟩ := (((X.near thin.1 (c := ρ * (b * (p.R.unit * ψ.area))) (by positivity)).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT ℓ.pos)).exists
  simp only [Pi.zero_apply, zero_add] at peak
  obtain ⟨L⟩ := line_pad ℓ r thin.1 (g := g) (v := fun _ => (1 + 4 * ε) * w) (τ' := 2 * ε * w) (show Disjoint _ (g '' p.R.sites) by sites) mem
    (fun i => by rw [width]; linarith [peak i]) fun i => by linarith [peak i]
  change Line X (U ∪ g '' p.R.sites) _ _ (b * (p.R.unit * ψ.area)) _ at L
  have le (y) : r.pad g ψ B y ≤ r.pad g (ψ.lower x) B y := sup_le_sup_left (pow_mono ((perm g).mono (sup_le_sup_right (r.R.K_anti _ (Cell.lower_le_self ..)) _))) _
  have loss {θ} (pθ : 0 ≤ θ) (M : _ → K.Mod Unit) : (Y.gauss.mean fun y => dep θ (M y) (ValuedField.sub (r.pad g ψ B y))) ≤
      (Y.gauss.mean fun y => dep θ (M y) (ValuedField.sub (r.pad g (ψ.lower x) B y))) + θ * (ρ * (b * (p.R.unit * ψ.area))) := by
    rw [← mean_const Y.gauss.mean (θ * _), ← Weight.map_add]
    refine Weight.mono _ fun y => (dep_sub_le pθ ..).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans ?_ (near (X.pt y)).le) pθ))
    grw [excess_le_dist₂, Reader.pad, dist_sup_sup]; simp only [pow_unit, Emb.dist_eq, Reader.Z]; grw [dist_sup_sup]; simp
  have famZ := pair.fam thin.1
  have padded : Long (r.pad g (ψ.lower x) B) (b * (p.R.unit * ψ.area)) d (2 * ρ) κ := fun θ pθ => by
    have k := loss pθ.le (κ · |>.lattice)
    have dU : Disjoint (g '' p.R.sites) U := by sites
    have e (y) : dep θ (κ y).lattice (ValuedField.sub (r.pad g ψ B y)) = p.R.unit * ψ.area * dep θ (κ y).lattice (ValuedField.sub (B y)) := by
      rw [Reader.pad, dep_pad (M := (κ y).lattice) pθ.le (famZ.on y) (Lies.act (by simp) (On.compl (h.on _) dU)) (On.compl (ℓ.fam.on _) dU), r.excess_top_perm_eq thin.1]; try ac_rfl
    simp only [e, Weight.const_mul] at k
    linarith [mul_le_mul_of_nonneg_left (long θ pθ) (mul_pos pu pa).le]
  have dY : Disjoint Y.sites (U ∪ g '' p.R.sites) := by sites
  obtain ⟨V, q, lV, dV, triv⟩ := padded.exists_trivial (V := U ∪ g '' p.R.sites ∪ N) L.fam.inl (fun y => (h.on y).mono (by sites))
    (L.countable.union cN) cT (by sites) L.corank (by positivity)
    ⟨base.1, base.2.1, base.2.2.trans (sup_le_sup_left (ValuedField.sub.mono (ℓ.fam.reads.sections_mono L.fam.reads fun _ => le_sup_left)) _)⟩
    (excess_frame_level_sec_le_size packs L dY (pt.trans_le wide) (by positivity) wide)
  rw [show 2 * (2 * ρ) = 4 * ρ by ring] at triv
  refine ⟨V, _, q, _, t, dV, by positivity, top, line_pull L (φ := 1) triv.countable (le_sup_left.trans lV) triv.fam (Bop.On.one (K := K)) (by simp) le_rfl le_rfl, triv,
    ⟨g, σ, p.R.sites ∪ N, (fix · ∘ .inl), ⟨le_sup_of_le_left sub, .trans ?_ lV, by sites⟩, oσ, lifts.integral, fun i => le_trans (Weight.mono _ fun y => ?_) ((vals i).trans_eq (by ring)),
      fun {I c e} i lies near lt => ?_⟩⟩
  · rw [Set.image_union, Set.EqOn.image_eq_self (s := N) (f := g) (fix · ∘ .inr)]; exact sup_le_sup_right le_sup_right _
  · refine (excess_mono₃ le_rfl (le_trans (le_of_eq ?_) (sup_le_sup_left (le y) _))).trans (Emb.excess_hom_eq (perm g) ..).le
    rw [Hom.map_sup, Hom.map_sup, On.fixed (On.inl ((fam i).1.on y)) fix, On.fixed (On.inr ((ℓ.fam.mono lN).on y)) fix, Reader.pad, pow_unit, sup_assoc]; try rfl
  have int : σ.act I ≤ ball 0 := (act_mono _ (i.trans (lat_le_ball _))).trans lifts.integral
  have moved : move g (σ.act I) ≤ ball 0 := by simpa using (move g).mono int
  have out : Lies p.R.sitesᶜ (move g (σ.act I)) := Lies.compl (Lies.image (Lies.act (Lies.mono lies (sup_le_sup sub le_sup_left)) (On.mono oσ (sup_le_sup_left le_sup_right _))) g) <| by
    change Disjoint _ (g '' (p.R.sites ∪ (T ∪ N))); rw [Set.image_union, Set.EqOn.image_eq_self fix]; exact pair.apart.union_right pair.off
  have k₁ := lifts.long i lies near lt
  have k₂ := joint _ le_rfl _ int (lies_ball ..) (Lies.act (Lies.mono lies (sup_le_sup sub le_sup_left)) (On.mono oσ (sup_le_sup_left le_sup_right _)))
  have k₃ := r.length_le pθ (.const (M := move g (σ.act I)) (Lies.mono out (Set.compl_subset_compl.2 sub))) (ℓ.fam.inl.sup famZ.inr.pow) moved (r.jet_le_left out)
    (show Disjoint p.R.sites (U ∪ g '' p.R.sites) by sites) fun _ => out
  have pos := size_pos Y s (add_pos pt pw)
  have pQ := pos_of_mul_pos_left (Scales.unit_eq p ▸ pu) (s.unit_pos Y).le
  have vol : X.G.vol (fun _ => (1 + 6 * ε) * w) * p.R.unit = rk p.Q * size Y s (2 * ε * w + w) * (size Y s ((1 + 6 * ε) * w) / size Y s (2 * ε * w + w)) := by
    rw [mul_assoc (rk _), mul_div_cancel₀ _ pos.ne', size, s.rk_frame X fun _ => by positivity, Scales.unit_eq]; ring
  simp only [ball_smul, twist_zero, dep_ball pθ.le, r.excess_top_Z_eq_unit_mul_area thin.2, mean_const, Cell.area_star] at k₂
  rw [show r.size = rk p.Q * size Y s (2 * ε * w + w) from rfl] at k₂ k₃
  rw [show r.R = p.R from rfl] at k₂
  refine le_of_mul_le_mul_left ?_ (mul_pos pQ pos)
  linear_combination k₂ + k₃ + rk p.Q * size Y s (2 * ε * w + w) * loss pθ.le (fun _ => move g (σ.act I)) +
    p.R.unit * ψ.area * (2 * k₁ + r.length_mono (θ := θ) (A := B) int + θ * b * vol + rk p.Q * size Y s (2 * ε * w + w) * b * (4 * ρ * near.depth - mul_div_cancel₀ (2 * d) pθ.ne'))

end SteinbergForms.Canonical.Folding.Generate
