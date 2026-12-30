import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.BandClosedOrbitIntersection

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Galois Rules Lin.Sub Places Graphs MeasureTheory Filter Topology Powers.Bands
open GaussianFoundations.Motives.GaloisCurveConstruction (Divisible)
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {ι : Type} [Finite ι] {θ θ' φ φ' f α β : Z → ℝ} {ε δ η : ℝ}
  {F G : Rules.Factor c.square} {Φ Ψ : L.Sub (ι ⊕ Unit)}

theorem hasDiv_ratio {K K' : L.Sub ι} {J J' : L.Place → ℝ} {m : ℝ} (j : Divisible J) (j' : Divisible J') (k : Bdl K') (p : Neutral Φ) (q : Neutral Ψ) (l : K' ≤ K)
    (l' : (Φ.map .fst ⊔ Ψ.map .fst) ⊓ K ≤ K') (v : excMod J (Φ.map .fst) K' ≤ 0) (v' : excMod J' (Ψ.map .fst) K' ≤ 0) (z : 0 ≤ m) (a : m ≤ ∫ v, J v)
    (b : m ≤ ∫ v, J' v) : HasDiv (J - J') (ratio K Φ Ψ) (ht K' - exc (Φ.map .fst) K * m + ((∫ v, J v) - m) + ((∫ v, J' v) - m)) := by
  have cut {J : L.Place → ℝ} (j : Divisible J) (a : m ≤ ∫ v, J v) : ∃ E, Divisible E ∧ E ≤ᵐ[volume] J ∧ ∫ v, E v = m ∧ Integrable E ∧ Integrable J := by
    obtain ⟨_, i, n, -⟩ := j.regular
    refine ⟨_, j.smul (div_nonneg z (z.trans a)), n.mono fun v n => mul_le_of_le_one_left n (div_le_one_of_le₀ a (z.trans a)), ?_, i.smul _, i⟩
    exact (integral_const_mul ..).trans (div_mul_cancel_of_imp fun e => by linarith)
  obtain ⟨E, e, le, d, i, I⟩ := cut j a; obtain ⟨E', e', le', d', i', I'⟩ := cut j' b
  obtain ⟨bdl, t⟩ := twist_ratio e e' (d.trans d'.symm) k p q l l'
  refine ⟨bdl, I.sub I', E, E', e, e', d.trans d'.symm, ?_⟩
  have : ∫ v, |(J - J') v - (E v - E' v)| ≤ ∫ v, J v - E v + (J' v - E' v) := integral_mono_ae ((I.sub I').sub (i.sub i')).abs (by fun_prop) (by
    filter_upwards [le, le'] with v a b; rw [Pi.sub_apply, abs_le]; constructor <;> linarith)
  rw [integral_add (by fun_prop) (by fun_prop), integral_sub I i, integral_sub I' i'] at this; rw [d] at t
  linarith [excMod_mono_left I le (Φ.map .fst) K', excMod_mono_left I' le' (Ψ.map .fst) K']

def Reaches (F G : Rules.Factor c.square) (α β φ : Z → ℝ) (w : ℝ) (N : L.Sub ι) : Prop := N ≤ (F.T w).pow ι ∧
  ∀ z, ∀ᶠ u in comap Z.pos atTop, excMod (nodes c (seen z u φ)) N ((F.K (Z.shift u α) ⊓ F.T w ⊔ G.K (Z.shift z β)).pow ι) ≤ 0

theorem seen_nonneg (n : 0 ≤ φ) (z u : Z) : 0 ≤ seen z u φ := fun _ => mul_nonneg (div_pos (Z.exp_pos _) (Z.exp_pos _)).le (n _)

variable [Crossings.Arith c]

theorem exists_reaches (cyc : ∀ᶠ p in cofinite, IsCyclic c p) (n : Null c.square θ) (p : 0 < η) (η1 : η ≤ 1) :
    ∃ φ ψ, IsBump φ ∧ 0 ≤ φ ∧ φ ≤ θ ∧ mass φ = (1 - η) * mass θ ∧ IsOpenProfile ψ ∧ ψ ≤ θ ∧ ∃ δ > 0, ∀ {F G : Rules.Factor c.square} {α β m} {N : L.Sub (Fin m)},
      Disjoint F.sites G.sites → c.square.Diagonal δ α → c.square.Diagonal δ β → mass θ + mass α ≤ F.width → N ≤ (G.Γ (F.K ψ)).pow _ →
        N ≤ (F.T (mass θ + mass α)).pow _ → Reaches F G α β φ (mass θ + mass α) N := by
  obtain ⟨φ, ψ, w, o, l, m⟩ := n.exists_within (sub_nonneg.2 η1) (sub_lt_self _ p)
  obtain ⟨χ, e, w₁, w₂⟩ := c.square.exists_elementary w o
  obtain ⟨δ₁, p₁, lead⟩ := Rules.Factor.leading c.square w₂.adj o.adj
  obtain ⟨δ, room, d⟩ := ((eventually_room w₁ e.isOpen).and (Ioo_mem_nhdsGT p₁)).exists
  have bump : IsBump φ := ⟨w.continuous, w.isOpen.compact⟩
  have zero := (IsOpenProfile.zero (Z := Z)).profile
  refine ⟨φ, ψ, bump, w.isOpen.nonneg, (w.le o).trans l, m, o, l, δ, d.1, fun {F G α β m N} dis a b wide sub inT => ⟨inT, fun z => ?_⟩⟩
  filter_upwards [eventually_vanishes cyc bump w.isOpen.nonneg e.isOpen a.fin.isOpen (room α a.thin) z] with u van
  have i := (bump.seen z u).integrable_nodes c
  have pos : 0 ≤ᵐ[volume] nodes c (seen z u φ) := .of_forall (nodes_nonneg (seen_nonneg w.isOpen.nonneg z u))
  have le : G.Γ (F.K ψ) ≤ G.K (Z.shift z β) ⊔ F.K (Z.shift z χ) := by
    have := lead dis.symm (z := z) (α := Z.shift z β) (by simpa using (b.thin.mono d.2.le).shift z) zero zero
    simpa [Rules.Factor.symm dis o] using this
  have fχ := (e.fin.shift z).1; have fα := (a.fin.shift u).1; have oY := G.on_K (Z.shift z β)
  rw [sup_comm]
  refine (excMod_mono i pos ((le_inf sub inT).trans ((pow_inf ..).ge.trans (pow_mono ?_))) le_rfl).trans (excMod_pow_le (S := F.sites) i pos (G.bundle_kernel_of_finite (b.fin.shift z).1)
    (F.bundle_kernel_inf_truncation fχ wide).1 (F.bundle_kernel_inf_truncation fα wide).1 (On.mono oY dis.subset_compl_left) (by member) (by member) (integral_eq_zero_of_ae (van.mono fun v h => ?_)).le)
  · rw [sup_comm, inf_sup_indep (On.indep (F.on_K _) oY dis) (On.indep (F.on_T _) oY dis)]
    exact inf_le_inf (le.trans_eq (sup_comm ..)) le_sup_left
  exact excTo_K_T F h fχ.profile fα.profile (by simpa using n.mass_le e.isOpen ((w₂.le o).trans l)) (add_pos_of_nonneg_of_pos n.mass_nonneg a.mass_pos) wide

theorem eventually_hasDiv {μ : ℝ} (h : Basis F G α β θ η Φ) (h' : c.C Ψ) (r : Reaches F G α β φ (μ + mass α) (Φ.map .fst))
    (r' : Reaches F G α β φ' (μ + mass α) (Ψ.map .fst)) (d : Disjoint F.sites G.sites) (s : IsBump φ ∧ 0 ≤ φ ∧ mass φ = (1 - η) * μ)
    (s' : IsBump φ' ∧ 0 ≤ φ' ∧ mass φ' = (1 - η) * μ) (a : c.square.Diagonal η α) (b : c.square.Fin β) (l : μ + mass α ≤ F.width) (l' : mass β ≤ G.width)
    (μ0 : 0 ≤ μ) (η0 : 0 < η) (η1 : η ≤ 1) (card : Nat.card ι * (mass α * mass β) = F.width * G.width) (z : Z) : ∀ᶠ u in comap Z.pos atTop,
    HasDiv (nodes c (seen z u φ) - nodes c (seen z u φ')) (ratio (c.tr u ((F.K α).pow ι) ⊔ c.tr z ((G.K β).pow ι)) Φ Ψ) (Z.exp u * (η * (10 + 4 * μ))) := by
  have W := F.width_pos; have W' := G.width_pos
  have a₁ : c.Alg ((F.K α).pow ι) := Class.pow _ (F.alg_K α)
  have a₂ : c.Alg ((G.K β).pow ι) := Class.pow _ (G.alg_K β)
  have k : c.C (Φ.map .fst) := Class.map _ h.const
  have sup := Class.sup _ (c.alg_of_const k) a₂
  obtain ⟨-, -, t⟩ := (eventually_joint (c.alg_tr z sup) (c.alg_tr 1 a₁)).exists
  rw [joint_tr sup a₁, joint_swap a₁ a₂ k, c.tr_one, PHom.map_sup _ (c.alg_of_const k) a₂, c.tr_const k] at t
  have deg {φ} (s : IsBump φ ∧ 0 ≤ φ ∧ mass φ = (1 - η) * μ) : ∀ᶠ u in comap Z.pos atTop,
      Z.exp u * ((1 - η) * μ - η) ≤ ∫ v, nodes c (seen z u φ) v ∧ ∫ v, nodes c (seen z u φ) v ≤ Z.exp u * ((1 - η) * μ + η) :=
    ((s.2.2 ▸ s.1.tendsto_nodes c z).eventually (Icc_mem_nhds (sub_lt_self _ η0) (lt_add_of_pos_right _ η0))).mono fun u h =>
      ⟨(le_div_iff₀' (Z.exp_pos u)).1 h.1, (div_le_iff₀' (Z.exp_pos u)).1 h.2⟩
  have tr (F : Rules.Factor c.square) {α} (p : IsProfile α) (z) : c.tr z ((F.K α).pow ι) = (F.K (Z.shift z α)).pow ι :=
    (PHom.map_pow _ (F.alg_K α)).trans (congrArg _ (F.tr_K p z))
  have far : comap Z.pos atTop ≤ cocompact Z := (comap_mono atTop_le_cocompact).trans (comap_cocompact_le Z.continuous_pos)
  filter_upwards [t.eventually_const_le (u := Nat.card ι - 3 * η) (h.onto.trans_lt' (by linarith)) |>.filter_mono far, deg s, deg s', r.2 z, r'.2 z,
    ((Real.tendsto_exp_atTop.comp tendsto_comap).atTop_mul_const η0).eventually_ge_atTop (Nat.card ι * ht (G.K (Z.shift z β)))]
    with u onto m m' v v' (big : _ ≤ Z.exp u * η)
  have ez := Z.exp_pos u; have fα := a.fin.shift u
  rw [sup_assoc, sup_comm (c.tr z _)] at onto
  rw [tr F a.thin.profile, tr G b.profile, ← pow_sup] at onto ⊢
  have rY := G.rk_K (b.shift z).1.profile; have rK := F.rk_K fα.1.profile; have oY := G.on_K (Z.shift z β); have bY := G.bundle_kernel_of_finite (b.shift z).1
  rw [mass_shift, max_eq_left (by linarith)] at rK rY
  generalize G.K (Z.shift z β) = Y at onto v v' big rY oY bY ⊢
  set K := F.K (Z.shift u α) ⊓ F.T (μ + mass α) with eK
  have oK : On F.sites K := by unfold K; member
  obtain ⟨bK, hK⟩ : Bdl K ∧ F.width * ht K ≤ Z.exp u * ((μ + η) * mass α) := by
    refine (F.bundle_kernel_inf_truncation fα.1 l).imp_right fun k => k.trans ?_
    rw [fα.2, comass_shift, a.comass, mass_shift, add_sub_cancel_right, max_eq_left μ0]
    linarith [mul_le_mul_of_nonneg_left a.E_le ez.le]
  replace rY : 1 - rk Y = mass β / G.width := by rw [eq_div_iff W'.ne']; linarith
  replace rK : 1 - rk (F.K (Z.shift u α)) = mass α / F.width := by rw [eq_div_iff W.ne']; linarith
  replace card : Nat.card ι * (mass α / F.width * (mass β / G.width)) = 1 := by field_simp; linarith
  have rank : rk ((F.K (Z.shift u α) ⊔ Y).pow ι) = Nat.card ι - 1 := by rw [rk_pow, (On.indep (F.on_K _) oY d).rk_sup, rY, rK]; linarith
  have pos : 0 ≤ min (∫ v, nodes c (seen z u φ) v) (∫ v, nodes c (seen z u φ') v) :=
    le_min (integral_nonneg (nodes_nonneg (seen_nonneg s.2.1 z u))) (integral_nonneg (nodes_nonneg (seen_nonneg s'.2.1 z u)))
  refine (hasDiv_ratio (K' := (K ⊔ Y).pow ι) ((s.1.seen z u).divisible c (seen_nonneg s.2.1 z u)) ((s'.1.seen z u).divisible c (seen_nonneg s'.2.1 z u))
    (Class.pow _ (Bdl.sup bK bY)) (c.C.neutral h.const) (c.C.neutral h') (pow_mono (sup_le_sup_right inf_le_left _)) (by
      rw [eK, inf_sup_indep (On.indep (F.on_K _) oY d) (On.indep (F.on_T _) oY d), pow_inf]
      exact le_inf inf_le_right (inf_le_left.trans ((sup_le r.1 r'.1).trans (pow_mono le_sup_left)))) v v' pos (min_le_left ..) (min_le_right ..)).mono ?_
  have k₁ : ht ((K ⊔ Y).pow ι) ≤ Z.exp u * (μ + η) + Nat.card ι * ht Y := by
    have := Rules.mass_nonneg b.profile; have := ht_nonneg bY
    grw [ht_pow (Bdl.sup bK bY), (On.indep oK oY d).ht_sup bK bY, rY, (le_div_iff₀' W).2 hK, ← rk_nonneg K]
    apply le_of_eq; linear_combination Z.exp u * (μ + η) * card
  have k₂ : 1 - 3 * η ≤ exc (Φ.map .fst) ((F.K (Z.shift u α) ⊔ Y).pow ι) := by rw [exc]; linarith
  have : 0 ≤ Z.exp u * μ * η ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right k₂ pos; have := mul_le_mul_of_nonneg_left η1 (mul_pos ez η0).le
  linarith [mul_le_mul_of_nonneg_left ((min_le_left _ (∫ v, nodes c (seen z u φ') v)).trans m.2) η0.le, mul_pos ez η0, le_min m.1 m'.1, m.2, m'.2]

def onGraph (e : Eqn c) (u z : Z) : L.Sub (Unit ⊕ Unit) := ratio (c.tr u (e.K₁.pow _) ⊔ c.tr z (e.K₂.pow _)) e.Φ e.Ψ

def CutsFar (e : Eqn c) (θ : Z → ℝ) (ε : ℝ) : Prop := ∀ f, IsBump f → ∀ z, ∀ᶠ u in comap Z.pos atTop,
  HasDiv (nodes c (seen z u f)) (onGraph e u z) (Z.exp u * (ε + ∫ σ, |f σ - θ σ|))

theorem cutsFar_of {e : Eqn c} (b : IsBump φ) (b' : IsBump φ') (i : Integrable θ) (l : δ + ∫ σ, |θ σ - (φ σ - φ' σ)| < ε)
    (h : ∀ z, ∀ᶠ u in comap Z.pos atTop, HasDiv (nodes c (seen z u φ) - nodes c (seen z u φ')) (onGraph e u z) (Z.exp u * δ)) : CutsFar e θ ε := fun f k z => by
  have g := (k.sub (b.sub b')).abs
  have tri := HasDiv.integral_abs_le (f := f - (φ - φ')) (k.integrable.sub i) (i.sub (b.sub b').integrable) fun _ => by simp
  filter_upwards [h z, (g.tendsto_nodes c z).eventually_le_const (show _ < ε - δ + ∫ σ, |f σ - θ σ| from tri.trans_lt (by dsimp; linarith))] with u h small
  refine (h.change ((k.seen z u).integrable_nodes c)).mono ?_
  have : ∫ v, |nodes c (seen z u f) v - (nodes c (seen z u φ) - nodes c (seen z u φ')) v| ≤ _ :=
    integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((g.seen z u).integrable_nodes c) (.of_forall fun v => by
      dsimp only [Pi.sub_apply]
      rw [← (b.seen z u).nodes_sub (b'.seen z u)]
      refine ((k.seen z u).abs_nodes_sub ((b.seen z u).sub (b'.seen z u)) v).trans_eq (congrArg (nodes c · v) (funext fun y => ?_))
      simp only [seen, Pi.sub_apply, ← mul_sub, abs_mul, abs_of_pos (div_pos (Z.exp_pos u) (Z.exp_pos y))])
  linarith [(div_le_iff₀' (Z.exp_pos u)).1 small]

omit [Crossings.Arith c] in
theorem degree_le {m : ℕ} (a : c.square.Diagonal η α) (η1 : η ≤ 1) (b : IsProfile β) (l : mass β ≤ G.width) (card : m * (mass α * mass β) = F.width * G.width) :
    m * ((1 - rk (G.K β)) * ht (F.K α)) ≤ F.width + 1 := by
  have h := (F.bundle_kernel_inf_truncation a.fin le_rfl).2; have r := G.rk_K b; have a0 := a.mass_pos
  rw [F.T_width, inf_top_eq, a.comass] at h
  rw [max_eq_left (sub_nonneg.2 l)] at r
  grw [max_le (sub_le_self _ a0.le) F.width_pos.le, a.E_le, η1] at h
  refine le_of_mul_le_mul_left ?_ (mul_pos F.width_pos G.width_pos)
  calc _ = m * mass β * (F.width * ht (F.K α)) := by rw [show mass β = G.width * (1 - rk (G.K β)) by linarith]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (mul_nonneg m.cast_nonneg (Rules.mass_nonneg b))).trans_eq (by rw [← card]; ring)

theorem exists_eqn (cyc : ∀ᶠ p in cofinite, IsCyclic c p) (n : Null c.square θ) (n' : Null c.square θ') (rich : (consts c).Rich) (e : mass θ' = mass θ)
    (e' : comass θ' = comass θ) (p : 0 < ε) : ∃ q : Eqn c, (q.Cuts (θ - θ') ε ∧ q.swap.Cuts (Z.adj (θ - θ')) ε) ∧
      (CutsFar q (θ - θ') ε ∧ CutsFar q.swap (Z.adj (θ - θ')) ε) ∧ q.degree ≤ mass θ + 3 ∧ q.swap.degree ≤ comass θ + 3 := by
  have μ := n.mass_nonneg; have ν : 0 ≤ comass θ := by simpa using n.adj.mass_nonneg
  obtain ⟨η, η0, η1, small⟩ : ∃ η > 0, η ≤ 1 ∧ η * (11 + 6 * mass θ + 6 * comass θ) ≤ ε :=
    ⟨min 1 (ε / (11 + 6 * mass θ + 6 * comass θ)), by positivity, by simp, (le_div_iff₀ (by positivity)).1 (by simp)⟩
  have factor {w : ℝ} (p : 0 ≤ w) {S : Set Site} (s : S.Countable) : ∃ F : Rules.Factor c.square, w + 1 ≤ F.width ∧ F.width ≤ w + 2 ∧ Disjoint S F.sites :=
    (c.square.exists_factor_eq s ⌈w⌉₊.succ_pos).imp fun F h => by
      rw [h.1, Nat.cast_succ]; exact ⟨by linarith [Nat.le_ceil w], by linarith [Nat.ceil_lt_add_one p], h.2⟩
  obtain ⟨F, l, wide, -⟩ := factor μ Set.countable_empty
  obtain ⟨G, l', wide', d⟩ := factor ν F.countable
  let Good {m} (F G : Rules.Factor c.square) α β θ (Φ : L.Sub (Fin m ⊕ Unit)) :=
    Basis F G α β θ η Φ ∧ ∃ φ, (IsBump φ ∧ 0 ≤ φ ∧ mass φ = (1 - η) * mass θ) ∧ φ ≤ θ ∧ Reaches F G α β φ (mass θ + mass α) (Φ.map .fst)
  have one := c.square.eventually_mass_le one_pos
  have basis {θ} (n : Null c.square θ) (l : mass θ + 1 ≤ F.width) (l' : comass θ + 1 ≤ G.width) : ∀ᶠ α in c.square.thin, ∀ᶠ β in c.square.thin, ∀ m : ℕ,
      m * (mass α * mass β) = F.width * G.width → ∃ Φ : L.Sub (Fin m ⊕ Unit), Good F G α β θ Φ ∧ Good G F β α (Z.adj θ) Φ := by
    obtain ⟨φ, ψ, b, z, le, m, o, k, δ, δ0, r⟩ := exists_reaches cyc n η0 η1
    obtain ⟨φ', ψ', b', z', le', m', o', k', δ', δ0', r'⟩ := exists_reaches cyc n.adj η0 η1
    have O := o.sup o'.adj
    have ev := ((c.square.eventually_diagonal δ0).and (c.square.eventually_diagonal δ0')).and one
    filter_upwards [n.eventually_basis rich d l l' η0 η1 O (sup_le k (by simpa using adj_mono k')), ev] with α h x
    filter_upwards [h, ev] with β h y j card
    obtain ⟨Φ, sub, s, t⟩ := h j card
    obtain ⟨-, M, -, -, -, s₁, s₂, -⟩ := s.van; obtain ⟨-, M', -, -, -, t₁, t₂, -⟩ := t.van
    refine ⟨Φ, ⟨s, φ, ⟨b, z, m⟩, le, r d x.1.1 y.1.1 (by linarith [x.2]) (sub.trans (pow_mono (G.Γ_mono (F.K_anti o.profile O.profile le_sup_left)))) (s₁.trans (pow_mono s₂))⟩,
      t, φ', ⟨b', z', m'⟩, le', r' d.symm y.1.2 x.1.2 (by rw [mass_adj]; linarith [y.2]) (sub.trans (pow_mono ?_)) (t₁.trans (pow_mono t₂))⟩
    exact (G.Γ_mono (F.K_anti o'.adj.profile O.profile le_sup_right)).trans (by rw [Rules.Factor.symm d.symm o'])
  have side {m} {F G : Rules.Factor c.square} {α β θ θ'} {Φ Ψ : L.Sub (Fin m ⊕ Unit)} (s : Good F G α β θ Φ) (s' : Good F G α β θ' Ψ) (d : Disjoint F.sites G.sites)
      (n : Null c.square θ) (n' : Null c.square θ') (e : mass θ' = mass θ) (a : c.square.Diagonal η α) (b : c.square.Diagonal η β) (l : mass θ + mass α ≤ F.width)
      (l' : mass β ≤ G.width) (card : Nat.card (Fin m) * (mass α * mass β) = F.width * G.width) (small : η * (11 + 6 * mass θ) ≤ ε) {i j k h} :
      Eqn.Cuts (c := c) ⟨m, F.K α, G.K β, i, Φ, Ψ, j, k, h⟩ (θ - θ') ε ∧ CutsFar (c := c) ⟨m, F.K α, G.K β, i, Φ, Ψ, j, k, h⟩ (θ - θ') ε := by
    obtain ⟨s, φ, x, le, r⟩ := s; obtain ⟨s', φ', x', le', r'⟩ := s'
    have := mul_nonneg η0.le n.mass_nonneg
    rw [e] at x' r'
    refine ⟨fun z z' => (s.cuts s' d n n' e a b.fin.isOpen l l' η1 card z z').mono fun y h =>
      ⟨h.1.mono (by linarith), h.2.mono (mul_le_mul_of_nonneg_left (by linarith) (Z.exp_pos z).le)⟩,
      cutsFar_of x.1 x'.1 (n.integrable.sub n'.integrable) ?_ (eventually_hasDiv s s'.const r r' d x x' a b.fin l l' n.mass_nonneg η0 η1 card)⟩
    have i := n.integrable.sub x.1.integrable; have i' := n'.integrable.sub x'.1.integrable
    have k : ∫ σ, |(θ - θ') σ - (φ σ - φ' σ)| ≤ mass θ - mass φ + (mass θ' - mass φ') :=
      (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.add i') (.of_forall fun σ => by dsimp; rw [abs_le]; constructor <;> linarith [le σ, le' σ])).trans_eq
        ((integral_add' i i').trans (congrArg₂ _ (integral_sub' n.integrable x.1.integrable) (integral_sub' n'.integrable x'.1.integrable)))
    linarith [x.2.2, x'.2.2]
  have ev := (c.square.eventually_diagonal η0).and one
  obtain ⟨α, ⟨i, ei⟩, ⟨a, a1⟩, h, h'⟩ := ((c.square.frequently_thin F.width_pos).and_eventually (ev.and ((basis n l l').and (basis n' (e ▸ l) (e' ▸ l'))))).exists
  obtain ⟨β, ⟨j, ej⟩, ⟨b, b1⟩, h, h'⟩ := ((c.square.frequently_thin G.width_pos).and_eventually (ev.and (h.and h'))).exists
  have card : ((i * j : ℕ) : ℝ) * (mass α * mass β) = F.width * G.width := by rw [← ei, ← ej]; push_cast; ring
  obtain ⟨Φ, s, t⟩ := h _ card
  obtain ⟨Ψ, s', t'⟩ := h' _ card
  have := mul_nonneg η0.le μ; have := mul_nonneg η0.le ν
  rw [show Z.adj (θ - θ') = Z.adj θ - Z.adj θ' from funext fun _ => mul_sub ..]
  refine ⟨⟨i * j, F.K α, G.K β, On.indep (F.on_K α) (G.on_K β) d, Φ, Ψ, ⟨F.alg_K α, F.bundle_kernel_of_finite a.fin⟩, ⟨G.alg_K β, G.bundle_kernel_of_finite b.fin⟩, s.1.const, s'.1.const⟩, and_assoc.1
    ⟨and_and_and_comm.1 ⟨side s s' d n n' e a b (by linarith) (by linarith) (by rwa [Nat.card_fin]) (by linarith),
      side t t' d.symm n.adj n'.adj (by simpa) b a (by rw [mass_adj]; linarith) (by linarith) (by rw [Nat.card_fin]; linarith) (by rw [mass_adj]; linarith)⟩, ?_, ?_⟩⟩
  · exact (degree_le a η1 b.thin.profile (by linarith) card).trans (by linarith)
  exact (degree_le (F := G) (G := F) (m := i * j) b η1 a.thin.profile (by linarith) (by linarith)).trans (by linarith)

end
end FormsAsCovers.Graph.Base
