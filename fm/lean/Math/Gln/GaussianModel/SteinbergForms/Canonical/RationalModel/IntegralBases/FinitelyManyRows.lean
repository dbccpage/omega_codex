import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.Constants
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.RowRelations
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.Main
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {σ : Scales} {Q : Common fun _ : Unit => σ.chart Y}
  {U : Set Site} {θ ε δ : ℝ}

variable (Q) in
structure Source where
  X : Target Y
  packs : X.Packs σ.div
  wide : Wide X σ.div
  boxed : X.Boxed
  tells {a : Type} [Finite a] {B : Y.Pt → K.Sub a} : Q.Mem (fun _ => B) → X.Tells B
  twig {U : Set Site} : U.Countable → ∀ δ > 0, ∃ T : FrameWithKernels Q, Disjoint U T.sites ∧ T.From (p := ()) ⟨X, packs⟩ δ

set_option maxHeartbeats 600000 in
theorem Source.exists_based (S : Source Q) (u : U.Countable) (δ₀ : 0 < δ) : ∃ T ∈ S.X.V.frames, T.width = (fun _ => δ) ∧ Disjoint (Y.sites ∪ U) T.sites ∧
    ∀ θ > 0, ∀ e > 0, ∃ᶠ β in S.X.G.thin, ∀ L : Set Site, L.Countable → Disjoint L T.sites → ∃ V φ Λ, Based T V φ ∧ Disjoint L V ∧ rk Λ = rk T.space ∧
      Q.Mem (fun _ => fibre T φ β) ∧ Balanced Y.gauss.mean V Λ (fibre T φ β) (T.unit * β.area) θ e := by
  obtain ⟨T, d, N, m, cell, t, width, sites, space, eq⟩ := S.twig u δ δ₀
  refine ⟨N, m, width, by rw [sites]; exact (T.off ()).union_left d, fun θ θ₀ e e₀ => t.frequently (Eventually.frequently ?_)⟩
  filter_upwards [eq, T.exc_eq, T.list (min 1 (e / 8) ^ 2) (by positivity), t.eventually (S.X.thin_fits m)] with β eq μ list f L cL dL
  obtain ⟨c, list⟩ := list ()
  obtain ⟨y⟩ := Y.gauss.mean.nonempty
  obtain ⟨V, φ, Λ, kφ, -, sub, dV, oφ, range, rΛ, bal⟩ := Q.exists_balanced (T.mem β) T.rational μ.1 θ₀ (μ.1.trans_le (((μ.2 () y).ge.trans (excess_le_rk₂ ..)).trans_eq ((Q.emb ()).rk_eq _))) (by positivity)
    inf_le_left T.countable (Y.countable.union cL) ((T.off ()).union_left (by rwa [← sites])) (T.on β) T.on_space (T.le β) μ.2 () list
  have a : fibre (Y := Y) N ((Q.emb ()).onMap φ) (cell β) = fun y => ((Q.emb ()).onMap φ).preimage (T.K β () y) := funext fun y => congrArg _ (eq y)
  have b : N.unit * (cell β).area = T.μ β := (S.X.exc_K f (S.X.pt y)).symm.trans ((congrArg₂ exc space (eq y)).trans (μ.2 () y))
  replace bal := bal ()
  refine ⟨V, (Q.emb ()).onMap φ, Q.emb () Λ, ⟨bal.countable, sites.trans_subset sub, dV.mono_left le_sup_left, by rw [← Hom.map_graph]; exact (Q.emb ()).on oφ,
    .trans (by simp [← range]) space.symm⟩, by sites, .trans (by simp [rΛ]) congr(rk $space.symm), ?_, ?_⟩
  · rw [a]; exact Q.map .fst (Q.inf (Q.comap .snd (T.mem β)) (by simpa using Q.const_mem _ kφ))
  rw [a, b]
  exact { bal with pos := ⟨bal.pos.1, θ₀, bal.pos.2.2.1, e₀.le⟩, le := fun Z l => (bal.le Z l).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [min_le_right 1 (e / 8)]) θ₀.le) (rk_nonneg _))) }

variable (Q) in
structure RowAt (α : Type) [Fintype α] (U : Set Site) (θ Θ η : ℝ) (v z w : Width) (N : K.Mod α) : Prop where
  out : ∃ r H H' N', Kernel σ U θ η v w r H N ∧ Kernel σ U Θ η z w r H' N' ∧ Q.NearMap η fun _ => r

theorem RowAt.sites {α} [Fintype α] {Θ η v z w N} : RowAt Q α U θ Θ η v z w N → U.Countable ∧ Disjoint Y.sites U := fun ⟨_, _, _, _, h, _⟩ => ⟨h.countable, h.off⟩

theorem RowAt.le {α} [Fintype α] {Θ η v z w N} : RowAt Q α U θ Θ η v z w N → η ≤ ε → RowAt Q α U θ Θ ε v z w N :=
  fun ⟨_, _, _, _, a, b, c⟩ l => ⟨_, _, _, _, a.le l, b.le l, c.mono l⟩

structure Serves (σ : Scales) (C : SubField K) {α : Type} [Fintype α] {k E} (j : Fin k → K.Map Unit (Fin (Y.dim E))) (P : K.Sub Unit) (θ ε : ℝ) (v w : Width)
    (N : K.Mod α) (Z : K.Sub α) : Prop where
  mem : C Z
  indep : Indep Z P
  corank : k * rk P * exc ⊤ Z ≤ rk (Y.frame (σ.div w)) + ε
  null : dep θ (Finset.univ.sup fun i => (wide α (j i)).act (lat Z)) (N.left _) ≤ ε
  onto : dep θ ((σ.jets Y v E).right α) ((Finset.univ.sup fun i => ((j i).act (lat P)).right α) ⊔ N.left _) + dep θ ((σ.jets Y v E).right α) (N.left _) ≤
    θ * rk (Y.frame (σ.div w)) + ε

omit [SteinbergRankThree.Datum] in
theorem exists_rational_rk {C k₀ : SubField K} (h : Cover.Rational.Split C k₀) (u : U.Countable) {r} (l : r ∈ Set.Icc 0 1) : ∃ P : K.Sub Unit, C P ∧ On Uᶜ P ∧ rk P = r := by
  exact (h.rich.ample.exists_rk u l.1 l.2).imp fun _ => And.imp_left (h.le ·)

set_option maxHeartbeats 400000 in
theorem Source.exists_maps (S : Source Q) {C k₀ : SubField K} (ground : Cover.Rational.Split C k₀) (le : Q.k ≤ C.preimage (Q.emb ())) {J : Type} [Finite J]
    (w : J → Width) (w₀ : ∀ i, (w i).Pos) (E) (one : 1 ≤ θ) (ε₀ : 0 < ε) : ∃ Θ > 0, ∃ z v, Width.Pos v ∧ ∀ (α : J → Type) [∀ i, Fintype (α i)], ∃ η > 0,
      ∀ {R : Set Site} {U : J → Set Site} {N : ∀ i, K.Mod (α i)}, R.Countable → Disjoint Y.sites R → (∀ i, U i ⊆ R) → (∀ i, RowAt Q (α i) (U i) θ Θ η v z (w i) (N i)) →
        ∃ (k : ℕ) (j : Fin k → K.Map Unit (Fin (Y.dim E))) (P : _), (∀ i, On Rᶜ (j i).graph ∧ (j i).act (ball 0) ≤ ball 0) ∧ C P ∧ On Rᶜ P ∧
          ∀ i, ∃ Z, On (R \ U i)ᶜ Z ∧ Serves σ C j P θ ε v (w i) (N i) Z := by
  have θ₀ : 0 < θ := by positivity
  have κ₀ := σ.unit_pos Y; have := rk_nonneg (Y.frame E)
  obtain ⟨γ, γ₀, γ₁, small, big⟩ : ∃ γ > 0, γ < 1 ∧ (1 + γ) * (rk (Y.frame E) * ((1 + γ) * θ * γ + γ) + γ) < ε ∧ ∀ i,
      (1 + γ) ^ 3 * (σ.unit Y * S.X.G.vol ((fun _ => γ) + w i) + γ ^ 2) < rk (Y.frame (σ.div (w i))) + ε ∧
      (1 + γ) * (θ * σ.unit Y * (S.X.G.vol ((fun _ => γ) + w i) + γ) + (rk (Y.frame E) * γ * θ + γ)) < θ * rk (Y.frame (σ.div (w i))) + ε := by
    refine (Eventually.and ?_ (.and ?_ (eventually_all.2 fun i => .and ?_ ?_))).exists_gt <;>
      exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [← Pi.zero_def, ε₀, σ.rk_frame S.X (w₀ _), mul_assoc])
  choose η η₀ upper using fun i => S.wide.rational Q S.packs S.boxed S.tells (v := fun _ => γ) (fun _ => γ₀) (w i) (pow_pos γ₀ 2)
  obtain ⟨δ, δ₀, δγ, upper⟩ := ((eventually_le_nhds (half_pos γ₀)).and (eventually_all.2 upper)).exists_gt
  obtain ⟨e, e₀, div⟩ := S.wide.divides S.packs S.boxed γ₀ γ₁.le
  obtain ⟨v, v₀, vγ, div⟩ := ((eventually_le_nhds (half_pos γ₀)).and (div _ fun _ => δ₀)).exists_gt
  refine ⟨θ / γ + θ, by positivity, fun _ => γ, fun _ => v, fun _ => v₀, fun α _ => ?_⟩
  obtain ⟨m, card⟩ := Finite.exists_le fun i => Nat.card (α i)
  obtain ⟨ξ, ξ₀, div⟩ := div v₀ θ one E m
  obtain ⟨t, t₀, tξ, tγ, tη⟩ := ((eventually_le_nhds ξ₀).and ((eventually_le_nhds γ₀).and (eventually_all.2 fun i => eventually_le_nhds (η₀ i)))).exists_gt
  refine ⟨t, t₀, fun {R U N} cR dR sub row => ?_⟩
  choose r H H' N' ker ker' near using (row · |>.out)
  obtain ⟨T, mem, width, dT, based⟩ := S.exists_based cR δ₀
  obtain ⟨L, cL, dL, div⟩ := div t tξ T mem width R cR (dR.union_right (dT.mono_left le_sup_left))
  choose M cM dM upper using fun i => upper i θ one (θ / γ) (by positivity) T mem width ((ker' i).le (tη i)) ((near i).mono (tη i))
    (dT.mono_left (Set.union_subset_union_right _ (sub i)))
  obtain ⟨β, based, f, z, div, upper, few⟩ := ((based θ θ₀ e e₀).and_eventually <| (S.X.thin_fits mem).and <| Cell.thin_ne_zero.and <| div.and <|
    (eventually_all.2 upper).and <| eventually_all.2 fun i => length_thickJets_thinTwig_le (w := (fun _ => v) + w i) S.packs S.boxed mem (fun k => add_pos v₀ (w₀ i k))
      (lt_add_of_le_of_pos (S.X.G.vol_mono (b := (fun _ => γ) + w i) (fun k => by simp [width]; linarith [w₀ i k]) fun k => by simp [width]; linarith) γ₀) θ₀.le).exists
  obtain ⟨V, φ, Λ, b, dV, rΛ, mA, bal⟩ := based _ ((cL.union cR).union (Set.countable_iUnion cM))
    ((dL.union_left (dT.mono_left le_sup_right)).union_left (Set.disjoint_iUnion_left.2 dM))
  rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at dV
  obtain ⟨ν, ν₁, k, c, c₀, cμ, kν, div⟩ := div b dV.1 rΛ bal
  obtain ⟨P, kP, oP, rP⟩ := exists_rational_rk ground (cR.union b.countable) ν₁
  obtain ⟨L, cL, dL, j, oj, div⟩ := div P oP rP
  refine ⟨k, j, P, oj, kP, On.mono oP (by simp), fun i => ?_⟩
  obtain ⟨Z, kZ, rZ, null⟩ := upper i b (dV.2 i) mA
  obtain ⟨W, lW, cW, oP⟩ := On.exists_countable oP
  obtain ⟨W', cW', oZ⟩ := exists_on (Q.emb () Z)
  replace dV := dV.1.mono_left le_sup_right; replace sub := sub i
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint ((ker i).countable.union b.countable) cW' ((cR.mono (Set.sdiff_subset (t := U i))).union (cL.union cW))
    (by clear * - dV sub lW dL; sites)
  replace oZ := On.compl (On.image oZ g) d
  obtain ⟨x, y⟩ := div (ker i) sub (card i)
  have := Cell.area_pos.2 z; have := T.unit_pos; have := S.X.G.vol_pos (w := (fun _ => γ) + w i) fun k => add_pos γ₀ (w₀ i k); have := ν₁.1
  refine ⟨_, On.mono oZ (by gcongr; simp), C.perm_mem g (le kZ), (On.indep_compl oP (On.mono oZ (compl_le_compl (le_sup_of_le_right le_sup_right)))).symm, ?_, ?_, ?_⟩
  · rw [σ.rk_frame S.X (w := (fun _ => γ) + w i) fun k => add_pos γ₀ (w₀ i k), ← le_div_iff₀' (by positivity)] at rZ
    grw [← (big i).1, pow_succ, ← kν, rP, show exc ⊤ (perm g (Q.emb () Z)) = exc ⊤ Z by simp [excess_of_ge₂], rZ]; exact le_of_eq (by field_simp)
  · have oA := (b.fam f).on; have oH := (ker i).lies; have oI y := Lies.lies_submodulePreimage (lies_ball _ θ) ((ker i).on y)
    have dU := (dV.mono_left sub).symm
    have q := Y.gauss.mean.mono fun y => show dep θ (lat (perm g (Q.emb () Z))) (H i y ⊔ (ValuedField.sub (fibre T φ β y)).pow _) ≤
        dep θ (lat (Q.emb () Z)) ((r i y).submodulePreimage (ball θ) ⊔ (ValuedField.sub (fibre T φ β y)).pow _) + T.unit * β.area * gap θ (H i y) ((r i y).submodulePreimage (ball θ)) by
      rw [← move_lat, ← Lies.fixed (Class.sup _ (Lies.inl (oH y)) (Lies.inr (Class.pow _ (lies_sub.2 (oA y))))) fix, dep_move]
      grw [dep_sup_pow_le θ₀.le (oA y) _ (Lies.compl (oH y) dU) (Lies.compl (oI y) dU), b.exc_top_fibre f, gap, ← dep_nonneg θ (H i y), zero_add]
    grw [Weight.map_add, Weight.const_mul, null, (ker i).near, tγ] at q
    grw [x _ (On.mono oZ (compl_le_compl (le_sup_of_le_right le_sup_left))), q, ← small]; nth_grw 1 [← cμ]; exact le_of_eq (by field_simp)
  · simp only [Lax.map_top, pow_top, inf_top_eq, one_mul] at y
    grw [y, few i b, ← (big i).2, ← cμ]; exact le_of_eq (by ring)

end SteinbergForms.Canonical.PairedFactors
