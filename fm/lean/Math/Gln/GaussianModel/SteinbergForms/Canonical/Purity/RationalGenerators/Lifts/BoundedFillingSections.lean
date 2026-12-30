import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Lifts.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Lifts.TwoReadingsAgree

namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology
open Cover.Lengths (Reads value)
variable {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {σ : Scales} {ι : Type} [Fintype ι]
  {U : Set Site} {D θ γ δ ε b : ℝ} {v w z : Width} {A B : Y.Pt → K.Sub ι}
set_option linter.unusedSectionVars false

theorem _root_.SteinbergForms.Canonical.Target.Tells.solved (h : X.Tells B) (o : ∀ y, On U (B y)) (one : 1 ≤ θ) (p : 0 < ε) : Solved X U θ ε fun y => ball θ ⊔ sub (B y) :=
  have ⟨κ, _, G, f, l⟩ := h θ one (θ * ε) (by positivity)
  ⟨fun _ => ⟨by sites, le_sup_left⟩, _, inferInstance, .inl, G, f, by simpa only [(gap_ball (zero_le_one.trans one)).2] using l⟩

theorem Window.exists_inside (h : Window Y σ D θ γ δ w B) (W : Wide X σ.div) (packs : X.Packs σ.div) (tells : X.Tells B) (b : Fam Y U B) (a : Fam Y U A)
    (u : U.Countable) (s : h.sites ⊆ U) (o : Lies (Y.sites ∪ U) h.M) (D₀ : 0 ≤ D) (one : 1 ≤ θ) (γ₀ : 0 < γ) (close : (Y.gauss.mean fun y => exc (A y) (B y)) ≤ 2 * γ)
    (thick : (w + fun _ => δ) ≤ z) (p : X.Pack v (σ.div v)) (d : Disjoint p.R.sites U) (le : (fun _ => δ) ≤ v) : ∃ M, (Scales.reader p z).Inside U B D θ (2 * γ * θ) M ∧
      rk p.Q * (θ * (rk (Y.frame (σ.div w)) - γ * (2 * rk (Y.frame (σ.div z)) + 2 * Y.dim (σ.div z)))) ≤ (Scales.reader p z).length (D + θ) A M := by
  have θ₀ : 0 < θ := by positivity
  have Θ₁ : 1 ≤ D + θ := by linarith
  have dj : Disjoint p.sites (Y.sites ∪ U) := p.disjoint.symm.union_right (d.mono_left (by simp [p.sites_eq]))
  obtain ⟨M, i, oM, eq⟩ := exists_packed p (M := ((Y.act _ _ 1).right ι).act h.M)
    (by grw [h.le, act_right, lat_le_ball]; exact right_mono (act_one_le fun k => mul_le_mul_of_nonneg_left (le _) (σ.pos k).le))
    (Lies.act o (.right ((Frames.Acts.one (Y := Y.toFrames) (σ.div_mono le)).on fun _ => .one))) (by sites)
  replace eq E : _ = _ • ((Y.gauss.jet _ E).right ι).act h.M := (eq E).trans <| congrArg _ <| by rw [← act_comp, ← Y.gauss.jet_one (σ.div_mono le) E]; congr 1; ext; simp
  have oV E : Lies (Y.sites ∪ U) (((Y.gauss.jet _ E).right ι).act h.M) := Lies.act o (.right (On.inl (Y.gauss.on_jet ..)))
  have jV E : ((Y.gauss.jet _ E).right ι).act h.M ≤ (lat (Y.gauss.jets E)).right ι := by grw [h.le, act_right, lat_le_ball, σ.jet_le]
  have iV E : ((Y.gauss.jet _ E).right ι).act h.M ≤ ball 0 := by grw [jV, lat_le_ball, ball_right]
  have weighs : Weighs Y (fun y => twist θ (h.H y ⊓ ball 0)) (twist θ (h.J ⊓ ball 0)) := by
    simpa using (h.weighs.inf (.ball 0)).act (f := fun _ => scalarMap θ) (φ := scalarMap θ) (.const (by simp))
  have oH y : Lies U (twist θ (h.H y ⊓ ball 0)) := by have := h.on y; sites
  have near : (Y.gauss.mean fun y => dep (D + θ) (twist θ (h.H y ⊓ ball 0)) (sub (B y))) ≤ γ * θ := by
    simpa only [add_comm D, dep_deeper θ₀.le (inf_le_right (a := h.H _)), dep_inf_ball] using h.near
  have deep E : twist θ (((Y.gauss.jet _ E).right ι).act h.M) ≤ (twist θ (h.J ⊓ ball 0)).left _ := by
    grw [le_inf (h.jets E) (iV E), ← Lax.map_left, left_inf, ball_left]
  have jets E : (wide ι ((Y.gauss.jet _ E).comp p.φ)).act (twist θ M) ≤ (twist θ (h.J ⊓ ball 0)).left _ := by
    grw [← deep, act_twist, eq, smul_le_self (lat_le_ball _) (Lies.apart (lies_lat.2 p.on_Q) (oV E) dj)]
  obtain ⟨E, inside⟩ := W.inside (ε := γ * θ / (D + θ)) packs p (tells.solved b.on Θ₁ (by positivity)) u d Θ₁ (by positivity)
  refine ⟨M, ⟨i, oM, ⟨_, _, weighs, oH, jets _, near.trans (by gcongr; linarith)⟩, inside.mono fun ψ k => ?_⟩, ?_⟩
  · have x := k weighs oH ((twist_le _ θ₀.le).trans i) (by sites) (jets E)
    have := p.R.unit_pos; have := ψ.area_nonneg
    simp only [sup_assoc, dep_sup_ball, mul_div_cancel₀ _ (show D + θ ≠ 0 by positivity)] at x
    simp only [Hom.map_sup, Lax.map_pow]
    exact x.trans (by linear_combination p.R.unit * ψ.area * near)
  have x := weighs.dep_le b.reads.weighs (θ := D + θ) (by positivity) (σ.div z) (by grw [twist_le _ θ₀.le, jV, lat_le_sub]) (deep _)
  have y := dep_split (θ := D + θ) (twist_le _ θ₀.le) ((twist_le _ θ₀.le).trans (iV (σ.div z))) ((sub (value Y B)).left _)
  have k := dep_layer (Θ := D + θ) θ₀.le (iV (σ.div z)) ((value Y B).left _) ((value Y A).left _)
  have r : exc ((value Y A).left (Fin (Y.dim (σ.div z)))) ((value Y B).left _) = Y.dim (σ.div z) * exc (value Y A) (value Y B) := by
    simp only [exc, ← left_sup, rk_left]; simp; ring
  rw [r, a.reads.excess_eq_gauss_mean b.reads, Lax.map_left, Lax.map_left] at k
  rw [Reader.length, Reader.ρ, eq, lat_smul (Lies.apart (lies_sub.2 p.on_Q) (oV _) dj),
    dep_inf_pow p.on_Q (Lies.compl (oV _) dj) (Lies.compl (Class.left _ (lies_sub.2 (a.reads.on u a.on))) dj)]
  have := rk_nonneg (Y.frame (σ.div z))
  exact mul_le_mul_of_nonneg_left (by linear_combination h.long z thick + x + y + k + rk (Y.frame (σ.div z)) * near + θ * Y.dim (σ.div z) * close) (rk_nonneg _)

theorem Wide.lifts (W : Wide X σ.div) (packs : X.Packs σ.div) (w₀ : w.Pos) (b₀ : 0 < b) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ᶠ w in 𝓝 w, ∀ δ₀ > 0, ∀ e > 0,
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {ι : Type} [Fintype ι] {θ D U} {B : Y.Pt → K.Sub ι} {T}, 1 ≤ θ → 0 ≤ D → X.IsLine w δ B → X.Tells B → Window Y σ D θ δ δ w B →
      Fam Y U B → U.Countable → Disjoint Y.sites U → T ∈ X.V.frames → T.width = (fun _ => δ₀) → Disjoint T.sites (Y.sites ∪ U) →
        ∃ s : Solves T B (fun y => ball D ⊔ sub (B y)) U (σ.div fun _ => ε) (σ.div (w + fun _ => ε)) (D + θ) e k (θ * (rk (Y.frame (σ.div w)) - b)) (Y.sites ∪ T.sites),
          (Y.gauss.mean fun y => len s.S (ball D ⊔ sub (B y ⊔ (s.Z y).pow _))) ≤ e * θ * s.ν := by
  have κ₀ := σ.unit_pos Y
  rw [eventually_nhdsWithin_iff]
  let loss (ε : ℝ) (w : Width) := σ.unit Y * ((1 + ε) * (X.G.vol (w + fun _ => ε) * ε + X.G.vol (w + fun _ => 4 * ε)) + 3 * ε + 12 * ε * X.G.vol (w + fun _ => ε) - X.G.vol w)
  filter_upwards [(Continuous.tendsto (f := (loss · w)) (by fun_prop) 0).eventually_lt_const (u := b) (by simpa [loss, ← Pi.zero_def])] with ε small (ε₀ : 0 < ε)
  obtain ⟨C, C₀, gen⟩ := W.generates (v := fun _ => ε) (fun _ => ε₀) ε₀
  filter_upwards [eventually_gt_atTop (X.G.vol (w + fun _ => ε) * (1 + ε) * C), eventually_ge_atTop 0] with k big k₀
  filter_upwards [(Continuous.tendsto (f := loss ε) (by fun_prop) w).eventually_le_const small, eventually_all.2 fun i => ((continuous_apply i).tendsto w).eventually_const_lt (w₀ i),
    (Continuous.tendsto (f := fun w => X.G.vol (w + fun _ => ε) * (1 + ε) * C) (by fun_prop) w).eventually_le_const big] with w small (w₀ : Width.Pos w) big δ₀ pos e e₀
  unfold loss at small
  have z₀ : Width.Pos (w + fun _ => ε) := fun i => add_pos (w₀ i) ε₀
  have c₀ := X.G.vol_pos z₀
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds ε₀, eventually_le_nhds (half_pos e₀),
    ((continuous_mul_const (2 * rk (Y.frame (σ.div (w + fun _ => ε))) + 2 * Y.dim (σ.div (w + fun _ => ε)))).tendsto' 0 0 (by simp)).eventually_le_const (mul_pos κ₀ ε₀),
    (Continuous.tendsto (f := fun δ : ℝ => X.G.vol ((fun _ => δ₀) + fun _ => δ)) (by fun_prop) 0).eventually_lt_const
      (u := (1 + e) * X.G.vol fun _ => δ₀) (by simp [← Pi.zero_def, pos, e₀])] with δ δε δe lost narrow (δ₀ : 0 < δ)
  intro ι _ θ D U B T one D₀ line tells h fam u d m width dT
  have θ₀ : 0 < θ := by positivity
  obtain ⟨O, cO, oO⟩ := exists_lies h.M
  obtain ⟨V, A, ℓ, dV, UV, BA, close⟩ := line.exists_line fam.inl (u.union (h.countable.union (cO.mono (Set.sdiff_subset (t := Y.sites))))) Y.countable
    (d.union_right (h.off.union_right Set.disjoint_sdiff_right)) le_rfl δ₀
  simp only [Set.union_subset_iff, Set.sdiff_subset_iff] at UV
  have lift {v} (l : δ ≤ v) : ∃ (p : X.Pack (fun _ => v) (σ.div fun _ => v)) (M : _), Disjoint p.R.sites V ∧ (Scales.reader p (w + fun _ => ε)).Inside V B D θ (2 * δ * θ) M ∧
      p.R.unit * (θ * (X.G.vol w - ε)) ≤ (Scales.reader p (w + fun _ => ε)).length (D + θ) A M := by
    obtain ⟨p, off⟩ := packs (fun _ => v) (fun _ => δ₀.trans_le l) _ ℓ.countable
    replace off : Disjoint p.R.sites V := p.sites_eq ▸ dV.union_left off.symm
    obtain ⟨M, i, long⟩ := h.exists_inside (z := w + fun _ => ε) W packs tells (fam.mono UV.1) ℓ.fam ℓ.countable UV.2.1 (Lies.mono oO UV.2.2) D₀ one δ₀ close
      (fun _ => by simp [δε.le]) p off fun _ => l
    have := rk_nonneg p.Q
    rw [σ.rk_frame X w₀] at long
    exact ⟨p, M, off, i, by rw [Scales.unit_eq]; linear_combination long + rk p.Q * θ * lost⟩
  obtain ⟨p, M, off, ins, long⟩ := lift δε.le
  obtain ⟨p', M', off', ins', long'⟩ := lift le_rfl
  let r := Scales.reader p (w + fun _ => ε); let r' := Scales.reader p' (w + fun _ => ε)
  obtain ⟨g, pair, dg⟩ := exists_pair (r := r) (r' := r') ℓ.countable T.countable off off'
  have fills := pair.window (u := w + fun _ => 4 * ε) ℓ D₀ θ₀ (ins.mono BA) (ins'.mono BA) (fun _ => by simpa [r, Reader.R, p.width_eq])
    (fun _ => by simp [r, r', Reader.R, p.width_eq, p'.width_eq]; linarith) (Scales.size_eq p z₀) (Scales.size_eq p' z₀) long long'
  have tiny k := ((Cell.tendsto_area_thin (G := X.G) |>.const_mul p'.R.unit).const_mul k).eventually_le_const (u := 1) (by simp)
  obtain ⟨ψ, ⟨Γ, oΓ, corank, box⟩, fills, gen, inside, z, thin, tiny⟩ := ((r'.exists_diagonal (e := e) m dg (by rwa [width, p'.width_eq])).and_eventually
    (fills.and <| (Cell.tendsto_star_thin.eventually (gen θ one p)).and <| ins'.fibres.and <| Cell.thin_ne_zero.and <| r'.thin.and <| (tiny 2).and (tiny k))).exists
  replace z := Cell.area_pos.2 z
  have := p.R.unit_pos; have := p'.R.unit_pos
  have Z := pair.fam thin.1
  have s := ℓ.countable.union (r'.R.countable.image g)
  have a := ℓ.fam.inl.sup (Z.pow (ι := ι)).inr
  have oM := Lies.copy (Set.union_comm .. ▸ ins'.lies) pair.fix
  have apart := pair.off.union_right pair.apart
  have iM := (move_le_ball (g := g)).2 ins'.le
  obtain ⟨S, le, oS, rS, I, iI, oI, spans⟩ := exists_hall (θ := D + θ) (J := r.kernel (D + θ) (r'.pad g ψ A)) (k := k * (p'.R.unit * ψ.area))
    (e := ψ.area * p.R.unit * p'.R.unit * θ * ε) iM s r.R.countable apart oM
    (Lies.lies_submodulePreimage (Class.sup _ (lies_ball ..) (Class.left _ (lies_sub.2 (On.mono (a.reads.on s a.on) (by grw [Set.union_comm, r.subset]))))) (On.inr (on_wide r.on_ρ)))
    (by positivity) (by positivity)
  have iS := le.trans iM
  have cut {S : K.Mod ι} (i : S ≤ ball 0) (B Z) : dep (D + θ) S (ball D ⊔ sub B ⊔ sub Z) = len S (ball D ⊔ sub (B ⊔ Z)) := by
    rw [dep_eq i, sup_assoc, ← sup_assoc, sup_eq_right.2 (ball_le_ball (K := K) (ι := ι) (le_add_of_nonneg_right θ₀.le)), Hom.map_sup]
  replace inside : (Y.gauss.mean fun y => dep (D + θ) S (ball D ⊔ sub (B y) ⊔ sub ((perm g (r'.Z ψ y)).pow ι))) ≤ e * θ * (p'.R.unit * ψ.area) := by
    refine (Y.gauss.mean.mono fun y => ?_).trans (inside.trans (by linear_combination 2 * θ * p'.R.unit * ψ.area * δe))
    grw [le, cut iM, ← dep_eq iM, add_comm D, dep_deeper θ₀.le ins'.le, ← dep_move g M', move_sub]
    simp [On.fixed (fam.on y) fun s m => pair.fix s (UV.1 m), r']
  refine (Solves.exists_move ⟨_, _, _, Γ, S, mul_pos p'.R.unit_pos z, tiny, r'.R.countable.image g,
    ((pair.apart.mono_left r.subset).union_left dg).union_left (pair.fresh.mono_left (UV.1.trans (by simp))), Z, oΓ, Lies.mono oS (compl_le_compl r.subset),
    r'.excess_top_perm_eq thin.1 g, corank, box, iS, rS, inside.trans (by gcongr; linarith), ?_⟩ fam u (by have := fam.on; sites) dT).imp fun t k => ?same
  case same => dsimp only at k; simpa only [← cut t.le, k.1, k.2] using inside
  have b := (fam.mono UV.1).inl.sup (Z.pow (ι := ι)).inr
  have shallow : dep θ (ball 0) I ≤ dep (D + θ) (ball 0) I := by unfold dep; gcongr; linarith
  rw [← r.length_eq iS, ← r.length_eq ((smul_le_self iI (Lies.apart oI oM apart)).trans iM)] at spans
  grw [r.length_anti a b fun y => sup_le_sup_right (BA y) _, r.length_eq_probe_of_disjoint_sites b s iS apart oS, ← shallow, ← fills I iI oI] at spans
  replace gen := gen I iI oI
  simp only [Cell.area_star, show r'.size = _ from Scales.size_eq p' z₀, show r.Z = p.Z from rfl, show r.R = p.R from rfl, show r'.R = p'.R from rfl, Scales.unit_eq p] at spans gen
  have q₀ := pos_of_mul_pos_left (Scales.unit_eq p ▸ p.R.unit_pos) κ₀.le
  have := dep_nonneg θ (ball 0) I; have := X.G.vol_pos (w := w + fun _ => 4 * ε) fun i => add_pos (w₀ i) (by positivity)
  rw [σ.rk_frame X w₀]; refine le_of_mul_le_mul_left ?_ q₀
  linear_combination spans + p'.R.unit * (X.G.vol (w + fun _ => ε) * (1 + δ) * gen + ψ.area * (dep θ (ball 0) I * (big + X.G.vol (w + fun _ => ε) * C * δε.le) +
    rk p.Q * θ * (small + σ.unit Y * (X.G.vol (w + fun _ => ε) * (ε + 12) + X.G.vol (w + fun _ => 4 * ε)) * δε.le)))

end SteinbergForms.Canonical.PairedFactors
