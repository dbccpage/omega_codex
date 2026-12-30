import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.LatticeBasis
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.RowKernel

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Fintype α] {U V : Set Site} {θ η γ : ℝ} {v w : Width}

theorem dep_le_lost {f : K.Map Unit Unit} {W A Z : K.Sub Unit} {I M N : K.Mod α} (r : K.Map α Unit) (p : 0 ≤ θ) (d : Disjoint U V) (or : On U r.graph) (oI : Lies U I)
    (oA : On V A) (of : On (U ∪ V)ᶜ f.graph) (oW : On (U ∪ V)ᶜ W) (oZ : On (U ∪ V)ᶜ Z) (oN : Lies Vᶜ N) (i : f.act (ball 0) ≤ ball 0) (j : N ≤ ball 0)
    (rW : rk W ≤ exc ⊤ Z) (m : M ≤ (lat W).pow α) (l : (diag α f).act M ≤ N ⊔ (ball θ ⊔ (sub (A ⊔ Z)).pow α)) : dep θ M (I ⊔ (sub A).pow α) ≤
      exc ⊤ A * (dep θ N (I ⊔ (sub Z).pow α) + (dep θ (ball 0) (f.act (lat W) ⊔ sub Z) + exc ⊤ Z * dep θ (r.submodulePreimage (ball θ)) I)) := by
  have iF : (diag α f).act (ball 0) ≤ ball 0 := by grw [← ball_pow, act_diag_pow, i]
  have iW : (lat W).pow α ≤ ball 0 := by grw [lat_le_ball, ball_pow]
  have := Lies.act (lies_lat.2 oW) of
  have x := len_le_add_lost (J := ball θ ⊔ (I ⊔ (sub A).pow α)) (J' := ball θ ⊔ (diag α f).submodulePreimage (ball θ ⊔ (I ⊔ (sub Z).pow α ⊔ (sub A).pow α))) m
    (sup_le_sup_left (act_le_iff.1 ((diag_le_self (U := U ∪ V) i (by sites)).trans (le_sup_of_le_right (by gcongr; simp)))) _)
  rw [← dep_eq iW, ← dep_eq iW, ← dep_eq (m.trans iW), ← dep_eq (m.trans iW), ← dep_act iF iW, ← dep_act iF (m.trans iW)] at x
  have y := dep_le_of_le (θ := θ) (N := I ⊔ (sub Z).pow α ⊔ (sub A).pow α) (l.trans (by rw [sup_comm A, Hom.map_sup, pow_sup]; gcongr; simp)) j
  have k := (act_mono _ iW).trans iF
  have z := dep_split (θ := θ) k k (I ⊔ (sub Z).pow α ⊔ (sub A).pow α)
  rw [act_diag_pow] at x z
  rw [← sup_assoc, dep_sup_pow (M := ball 0) p oA, dep_sup_pow (M := ball 0) p oA, dep_sup_pow (M := ball 0) p oZ] at z
  rw [dep_sup_pow (M := (lat W).pow α) p oA, show (lat W).pow α = ball 0 ⊓ (sub W).pow α by rw [lat, pow_inf, ball_pow, inf_comm], dep_inf_pow oW] at x
  rw [dep_sup_pow (M := N) p oA] at y
  have := exc_nonneg ⊤ A; have := dep_nonneg θ (ball 0) I
  linear_combination x + y + z + exc ⊤ A * (dep θ (ball 0) I * rW + dep_row (N := I) (W := f.act (lat W)) (Z := Z) p r or)

theorem dep_absorb {G S Γ : K.Mod Unit} {M : K.Mod α} {ρ} (p : 0 ≤ θ) (iG : G ≤ ball 0) (iS : S ≤ ball 0) (l : frk G ≤ ρ) (a : Apart G S) (b : Apart G M) :
    dep θ (S.pow α) (M ⊔ Γ.pow α) ≤ Nat.card α * dep θ S (G • S ⊔ Γ) + ρ * dep θ (ball 0) M := by
  refine (dep_via (M' := G • ball 0) p (smul_le_self iG) _ _).trans (add_le_add ?_ ((dep_mono le_rfl (le_sup_of_le_left (smul_le_self iG))).trans (dep_smul_le iG le_rfl l)))
  rw [← dep_pow_pow, pow_sup, show (G • S).pow α = G • S.pow α from (smul_pow_eq a).symm]
  exact dep_mono le_rfl (sup_le_sup (smul_le_right (by grw [iS, ball_pow])) le_sup_right)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {σ : Scales} {T : Stalk K X.G X.P} {r : Y.Pt → K.Map α Unit} {H I : Y.Pt → K.Mod α}
  {N : K.Mod α}

theorem thin_below {G : DimGroup} {p : Cell G → Prop} (h : ∀ᶠ ψ in G.thin, p ψ) : ∀ᶠ χ in G.thin, ∀ ψ ≤ χ, 0 < Cell.area ψ → p ψ := by
  obtain ⟨V, v, δ, z, h⟩ := Cell.eventually_thin.1 h
  exact Cell.eventually_thin.2 ⟨V, v, δ, z, fun χ _ a b ψ l z => h ψ (Cell.area_pos.1 z) ((Cell.supp_subset l).trans a) fun i => (Cell.peak_mono l i).trans (b i)⟩

theorem wide_eq (p : X.Pack v (σ.div v)) (E) : (wide α (divisorCoordinateFunction p E).ρ).act (ball 0) = (σ.jets Y v E).right α ⊓ (sub p.Q).pow _ := by
  have := p.on_Q; have := p.disjoint; have := lies_jets (σ := σ) (Y := Y) v E
  rw [wide_ball, Reader.ρ_ball]; change right _ (lat p.Q • σ.jets Y v E) = _
  rw [lat_smul]; ext; simp [forall_and]

theorem Kernel.dep_le (h : Kernel σ U θ η v w r H N) (p : 0 ≤ θ) (E) :
    dep θ ((σ.jets Y v E).right α) (N.left _) ≤ η + θ * rk (Y.frame (σ.div (v + w))) := by
  obtain ⟨P, -, -, a, b⟩ := h.few E
  replace b := (b (.bot (U := ∅)) (by simp)).trans (dep_jets_le p ..)
  exact (dep_triangle p _ P _).trans (add_le_add a (by simpa [Cover.Lengths.Reads.bot.value_eq] using b))

def Relations (S : Set Site) (θ γ c e : ℝ) (I : Y.Pt → K.Mod α) : Prop := ∃ ν > 0, ∃ W, On Sᶜ W ∧ (1 - γ) * ν ≤ rk W ∧ ∃ M ≤ (lat W).pow α,
  dep θ ((lat W).pow α) M ≤ ν * c ∧ (Y.gauss.mean fun y => dep θ M (I y)) ≤ ν * e

theorem relations {R : Set Site} {A Z : Y.Pt → K.Sub Unit} [Y.gauss.mean.IsMeanExchangeable Z] {Γ S μ ν c e} (θ₀ : 0 < θ) (γ₀ : 0 < γ) (ν₀ : 0 < ν) (cR : R.Countable)
    (cU : (U ∪ V).Countable) (d : Disjoint U V) (dR : Disjoint (U ∪ V) R) (or : ∀ y, On U (r y).graph) (oI : ∀ y, Lies U (I y)) (oA : ∀ y, On V (A y))
    (oZ : ∀ y, On R (Z y)) (oS : Lies R S) (oN : Lies Vᶜ N) (iS : S ≤ ball 0) (iN : N ≤ ball 0) (rA : ∀ y, exc ⊤ (A y) = μ) (rZ : ∀ y, exc ⊤ (Z y) = ν)
    (box : ∀ y, Γ ≤ A y ⊔ Z y) (gen : (1 - 2 * γ) * (θ * ν) ≤ Y.gauss.mean fun y => dep θ S (sub (Z y))) (few : dep θ (S.pow α) (N ⊔ (sub Γ).pow α) ≤ ν * c)
    (inside : (Y.gauss.mean fun y => dep θ N (I y ⊔ (sub (Z y)).pow α)) + ν * (3 * γ * θ + Y.gauss.mean fun y => dep θ ((r y).submodulePreimage (ball θ)) (I y)) ≤ ν * e) :
    Relations (U ∪ V) θ (3 * γ) c (μ * e) fun y => I y ⊔ (sub (A y)).pow α := by
  obtain ⟨G, le, oG, rG, near⟩ := exists_general Y.gauss.mean Z θ₀ (show 0 < γ * θ * ν by positivity) cR cU dR oZ oS iS (rZ · |>.le)
  have iG := le.trans iS
  obtain ⟨f, W, of, oW, rW, eq, all⟩ := exists_basis Unit iG.within ((rk_mono le_top).trans_eq rk_top) cU oG
  rw [frk_eq_rk_of_within_ball G, ← rW] at rG
  simp only [dep_split le iG (sub _)] at gen
  rw [Weight.map_add] at gen
  have iF : (diag α f).act (ball 0) ≤ ball 0 := by grw [← ball_pow, act_diag_pow, all, iG]
  refine ⟨ν, ν₀, W, oW, le_of_mul_le_mul_left ?_ θ₀, (lat W).pow α ⊓ (diag α f).submodulePreimage (ball θ ⊔ (N ⊔ (sub Γ).pow α)), inf_le_left, ?_, ?_⟩
  · rw [rW]; linarith [Y.gauss.mean.le_const fun y => dep_le_rk θ₀.le iG (sub (Z y))]
  · grw [dep_preact iF (by grw [lat_le_ball, ball_pow]), act_diag_pow, eq, le, few]
  refine (Y.gauss.mean.mono fun y => dep_le_lost (r y) θ₀.le d (or y) (oI y) (oA y) of oW (On.compl (oZ y) dR) oN (all.trans_le iG) iN (rG.trans (rZ y).ge) inf_le_left
    (act_le_iff.2 (inf_le_of_right_le (by grw [sup_left_comm, box y])))).trans ?_
  have e y : dep θ (ball 0) (G ⊔ sub (Z y)) = θ * ν - dep θ G (sub (Z y)) := by rw [← rZ y, ← dep_ball θ₀.le, dep_split iG iG (sub _)]; ring
  simp only [rA, rZ, eq, e, mul_left_comm ν μ]
  rw [Weight.const_mul]
  simp (disch := fun_prop) only [Weight.map_add, Weight.map_sub, mean_const, Weight.const_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (rA Y.gauss.mean.nonempty.some ▸ exc_nonneg ..)

theorem Wide.upper (W : Wide X σ.div) (packs : X.Packs σ.div) (boxed : X.Boxed) (v₀ : v.Pos) (γ₀ : 0 < γ) : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ ≥ 1, ∀ T ∈ X.V.frames,
    T.width = (fun _ => δ) → ∀ {α : Type} [Fintype α] {U η w r H I} {N : K.Mod α}, Kernel σ U θ η v w r H N → Solved X U θ (γ / 8) I → Disjoint (Y.sites ∪ U) T.sites →
      (Y.gauss.mean fun y => dep θ ((r y).submodulePreimage (ball θ)) (I y)) ≤ γ * θ → η ≤ γ * θ → ∃ L : Set Site, L.Countable ∧ Disjoint L T.sites ∧ ∀ᶠ β in X.G.thin,
      ∀ {V φ}, Based T V φ → Disjoint (L ∪ U) V → Relations (U ∪ V) θ (3 * γ) (T.unit / σ.unit Y * θ * ((1 + γ) ^ 2 * (rk (Y.frame (σ.div (v + w))) + γ) + γ))
        (T.unit * β.area * (7 * γ * θ)) fun y => I y ⊔ (sub (fibre T φ β y)).pow α := by
  obtain ⟨C, C₀, gen⟩ := W.generates v₀ γ₀
  filter_upwards [(Continuous.tendsto (f := fun δ : ℝ => X.G.vol (v + fun _ => δ)) (by fun_prop) 0).eventually_lt_const (u := X.G.vol v + γ ^ 2 / C)
    (by simp [← Pi.zero_def]; positivity)]
  intro δ narrow θ one T m width α _ U η w r H I N h solved dT close small
  have θ₀ : 0 < θ := by positivity
  obtain ⟨p, off⟩ := packs v v₀ _ (h.countable.union T.countable)
  replace off : Disjoint p.R.sites (U ∪ T.sites) := by have := h.off; rw [p.sites_eq]; sites
  obtain ⟨E, inside⟩ := W.inside packs p solved h.countable (by sites) one γ₀
  obtain ⟨χ, z, f, f', vol, below⟩ := (Cell.thin_ne_zero.and <| (X.thin_fits p.mem).and <| (X.thin_fits m).and <| (thin_vol X _ narrow).and <|
    Cell.tendsto_star_thin.eventually (thin_below ((X.thin_fits p.mem).and (inside.and (gen θ one p))))).exists
  replace z := Cell.area_pos.2 z
  obtain ⟨a, a₀, pos, big⟩ := ((χ.star.tendsto_area_lower.eventually_const_lt (u := 0) (by simpa)).and
    ((χ.star.tendsto_area_lower.const_mul (1 + γ)).eventually_const_le (u := χ.area) (by simpa [z]))).exists_gt
  obtain ⟨fit, inside, gen⟩ := below _ (χ.star.lower_le_self a) pos
  obtain ⟨Γ, star, jets, box⟩ := boxed p.is f f' (by sites)
  refine ⟨_, p.R.countable, by sites, ?_⟩
  filter_upwards [X.thin_fits m, χ.star.thin_inGraphs a₀] with β fβ graph V φ b d
  generalize χ.star.lower a = ψ at pos big fit inside gen graph
  have := T.unit_pos; have := p.R.unit_pos; have := σ.unit_pos Y; have := pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) this.le; have := p.sites_eq.ge
  obtain ⟨G, iG, oG, rG, S, iS, oS, absorb, full⟩ := (b.diagonal p f' (by sites) star jets (width ▸ vol)).absorb (ρ := 1 + γ)
    (ε := rk p.Q * ψ.area * T.unit * θ * γ / (Nat.card α + 1)) (b.fam f') (b.exc_top_fibre f') (by positivity) b.countable (p.R.countable.union h.countable) d.symm (by simp) θ₀
    (by linarith) (by positivity)
  let R := divisorCoordinateFunction p E
  have : Y.gauss.mean.IsMeanExchangeable (p.Z ψ) := by
    obtain ⟨g, -, k⟩ := exists_copy Set.countable_empty p.R.countable Y.countable (by simp)
    have := (R.fam_Z fit k).old
    simpa [show R.Z = p.Z from rfl] using Weight.IsMeanExchangeable.perm (w := Y.gauss.mean) (A := fun y => perm g (R.Z ψ y)) g⁻¹
  have oM : Lies (p.R.sites ∪ U) (ball 0 ⊓ (wide α R.ρ).submodulePreimage (ball θ ⊔ N.left _)) :=
    Class.inf _ (by simp) (Lies.lies_submodulePreimage (by sites [h.lies']) (On.inl (on_wide R.on_ρ)))
  replace inside := inside ((Weighs.ball θ).sup h.weighs) (fun y => Class.sup _ (by simp) (h.lies y)) inf_le_left oM
    (act_le_iff.2 (by rw [left_sup, ball_left]; exact inf_le_right))
  have few := dep_preact (θ := θ) (R.jet_le_ball le_rfl) le_rfl (N.left _)
  grw [wide_eq, dep_inf_pow R.on_Q (by sites [lies_jets (σ := σ) (Y := Y) v E]) (show Lies (p.R.sites \ _)ᶜ _ by sites [h.lies'])] at few
  replace few := few.trans_le (mul_le_mul_of_nonneg_left (h.dep_le θ₀.le E) (rk_nonneg p.Q))
  have iM : ball 0 ⊓ (wide α R.ρ).submodulePreimage (ball θ ⊔ N.left _) ≤ ball 0 := inf_le_left
  generalize ball 0 ⊓ (wide α R.ρ).submodulePreimage (ball θ ⊔ N.left _) = M at oM inside few iM
  refine relations (Z := p.Z ψ) (Γ := φ.preimage (Γ ⊔ p.φ.ker)) θ₀ γ₀ (mul_pos p.R.unit_pos pos) p.R.countable (h.countable.union b.countable) (by sites) (by sites) h.on
    (solved.lies · |>.1) (b.fam fβ).on (R.on_Z ψ) oS (Lies.compl oM d.symm) iS iM (b.exc_top_fibre fβ) (R.excess_top_Z_eq_unit_mul_area fit)
    (fun y => b.le (by grw [box y (inGraphs_star.1 graph), Target.Pack.Z]; order) (On.compl (R.on_Z ψ y) (d.symm.mono_right le_sup_left))) ((gen S iS oS).trans' ?_) ?_ ?_
  · have : C * dep θ (ball 0) S ≤ θ * p.R.unit * γ := le_of_mul_le_mul_left (by simp at full; field_simp at full; linear_combination γ * full) γ₀
    linear_combination ψ.area * this
  · have := dep_nonneg θ (ball 0) M
    refine (dep_absorb θ₀.le iG iS rG (by sites) (by sites)).trans ?_
    have η₀ : 0 ≤ η := (Y.gauss.mean.nonneg fun _ => add_nonneg (dep_nonneg ..) (dep_nonneg ..)).trans h.near
    have := rk_nonneg (Y.frame (σ.div (v + w))); have := dep_nonneg θ S (G • S ⊔ sub (φ.preimage (Γ ⊔ p.φ.ker)))
    grw [le_add_of_nonneg_right (a := (Nat.card α : ℝ)) zero_le_one, absorb, few, big, small, Scales.unit_eq]
    exact le_of_eq (by simp only [R]; field_simp; ring)
  have := Y.gauss.mean.mono fun y => (dep_triangle θ₀.le (H y) ((r y).submodulePreimage (ball θ)) (I y)).trans
    (add_le_add (le_add_of_nonneg_right (dep_nonneg θ ((r y).submodulePreimage (ball θ)) (H y))) le_rfl)
  rw [Weight.map_add] at this
  simp only [dep_ball_sup θ₀.le] at inside
  linear_combination inside + p.R.unit * ψ.area * (this.trans (add_le_add h.near close) + close + small)

end SteinbergForms.Canonical.PairedFactors
