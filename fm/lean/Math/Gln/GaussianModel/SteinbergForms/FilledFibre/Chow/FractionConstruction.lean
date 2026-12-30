import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.OneStage
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.SharpSections

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Cells
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (IsProj Deep)
open SteinbergForms.Leaf (Pt Setting)
open Stokes (Interior coords region)
open Stokes.Make (Room affinoidFractionFilter)
open scoped Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {B E Θ θ δ η : ℝ}

theorem pair_fill {e J a b v : Bop K} {N : K.Mod Unit} (big : ball 0 ≤ N) (p : IsProj e) (d : Deep (-δ) v) (d0 : 0 ≤ δ) (t) (l : θ ≤ Θ) :
    pair e N θ t J b ≤ pair e N θ t a b + δ * (a.rank + b.rank) + (J - a * v).len Θ := by
  have w (x : Bop K) := x.lattice_within
  have le : ((1 - e) * J).lattice ⊔ twist t b.lattice ≤ twist (-δ) (((1 - e) * a).lattice ⊔ twist t b.lattice) ⊔ ((1 - e) * (J - a * v)).lattice := by
    rw [Hom.map_sup, sup_right_comm, twist_twist]
    refine sup_le_sup ?_ (by gcongr; linarith)
    grw [Bop.lattice.eq_1 (_ * a), ← act_ball, ← Bop.deep_iff.1 d, ← Bop.lattice_mul, ← Bop.lattice_add_le, mul_assoc, ← mul_add, add_sub_cancel]
  refine (len_mono_left le _).trans ((len_sup_le ..).trans (add_le_add ?_ ((len_mono_right _ ((twist θ).mono big)).trans (by rw [twist_ball]; exact p.compl.deep.len_mul_left _))))
  rw [len_twist_left _ _ _, twist_twist, neg_neg, add_comm δ]
  refine (cost_colength_add_le big (by within) d0).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ d0))
  simp only [Hom.map_sup, span_twist, Bop.span_lattice]; exact (rk_sup_le ..).trans (add_le_add (Bop.rank_mul_le_right ..) le_rfl)

variable [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {𝒜 : Set (Set (Pt (m + 1)))}
  {Ψ : Pt (m + 1) → ℝ} {Y : Set (Pt (m + 1))} {A : Leaf.Annulus} {b : Stage.Back L} {R : Room L}

set_option maxHeartbeats 800000 in
theorem eventually_fraction (fin : 𝒜.Finite) (plain : ∀ V ∈ 𝒜, Plain V ∧ IsWeight V Ψ) (int : Interior A (coords m) (⋃₀ 𝒜)) (inY : ⋃₀ 𝒜 ⊆ Y) (bd : ∀ z ∈ ⋃₀ 𝒜, |Ψ z| ≤ B)
    (pB : 0 < B) (pΘ : 0 ≤ Θ) (pE : 0 < E) : ∀ᶠ t in affinoidFractionFilter b R A Y, ∀ (Q) {S : L.Fun}, Disjoint Q.sites (R.all ∪ R.far) → S.On Q.freeᶜ → L.left R.cut S = S →
      S.IsSection (region A (coords m) t.quality) t.quality → S.IsBoundedByPow univ (⋃₀ 𝒜) (fun z => Leaf.pw (-Ψ z)) → ∃ X : Fraction L Q b.home 𝒜 Ψ B Θ E, X.rank = R.cut.rank * t.fractionData.rank ∧
      (∀ x : G × Y, x.1 ∈ b.home → x.2.1 ∈ ⋃₀ 𝒜 → X.J x.1 x.2 = R.cut * (t.fractionData.cell x).jets ∧ X.b x.1 x.2 = (t.fractionData.cell x).read S) ∧
        ∀ U r, t.plan.leaves.supp ⊆ U → t.plan.radius ≤ r → X.Reads (R.all ∪ R.far) S U r := by
  classical
  have c0 := R.pos; have bdd := int.bounded
  obtain ⟨δ, same, ⟨d0, dB⟩, -, dE⟩ := ((fin.eventually_all.2 fun V v => (plain V v).2.eventually (plain V v).1.affinoid).and
    (inter_mem (Ioo_mem_nhdsGT pB) (Ioo_mem_nhdsGT (by positivity : 0 < E * R.cut.rank / (6 + 10 * (Θ + B)))))).exists
  obtain ⟨C, top⟩ := Stokes.exists_abs_le bdd (int.slow_low Stokes.border_mem)
  obtain ⟨η, e0, narrow⟩ := exists_pos_mul_lt d0 C
  filter_upwards [Stokes.Make.eventually_err d0, Stokes.Make.eventually_narrow e0, Stokes.Make.eventually_region int 0, Stokes.Make.of_radius (Ioo_mem_nhdsGT d0),
    Stokes.Make.eventually_of_eventually_cellData (p := fun P => P.loss ≤ δ ∧ 5 * B + 8 * (Θ + B) ≤ P.err * P.depth) (Stokes.Make.eventually_cellData_of_eventually_parameters (eventually_mem_nhdsWithin.mono fun e p =>
      mem_of_superset (Ioo_mem_nhdsGT d0) fun l k => ((tendsto_id.const_mul_atTop p).eventually_ge_atTop (5 * B + 8 * (Θ + B))).mono fun θ h =>
        .of_forall fun _ => ⟨_, univ_mem, fun P a b c _ _ => ⟨b.trans_le k.2.le, by rwa [a, c]⟩⟩)),
    Stokes.Make.eventually_affinoidFractionFilter (p := fun t => Cells.Fits t.plan t.shape (⋃₀ 𝒜) (L.toSL '' {γ | ∃ g ∈ closure L.window, ∃ z ∈ ⋃₀ 𝒜, L.toG γ * g ∈ L.window ∧ L.toSL γ • z ∈ ⋃₀ 𝒜}) ∧
      ∀ V ∈ 𝒜, ∀ D : Discs t.shape, HasPieces t.plan D V) (.of_forall fun P => ⟨_, univ_mem, ((eventually_fits P bdd ((finite_moves L bdd bdd).image L.toSL)).and
        (fin.eventually_all.2 fun V v => (plain V v).1.eventually_pieces P)).mono fun _ h => .of_forall fun _ t a b _ _ => by rwa [a, b]⟩)]
    with T ⟨⟨err0, err⟩, ⟨loss0, _⟩, loss'⟩ ripe ⟨reg, qual⟩ ⟨_, rad⟩ ⟨loss, deep⟩ ⟨fits, pieces⟩ Q S dZ oS cut sec le
  have l0 := T.plan.loss_pos; have μ0 := T.fractionData.rank_pos; have sub := T.fractionData.subset; have rad := rad.le
  have lZ : T.fractionData.sites ⊆ R.all ∪ R.far := sub.2.trans subset_union_left
  have oc : R.cut.On (R.all ∪ R.far) := R.on_cut.mono fun _ i => .inl i.1
  have (x : b.home ×ˢ ⋃₀ 𝒜) : ∃ c : Cell L T.plan T.discs (R.all ∪ R.far) T.fractionData.rank x,
      c.read = (T.fractionData.cell (x.1.1, ⟨_, inY x.2.2⟩)).read ∧ c.jets = (T.fractionData.cell (x.1.1, ⟨_, inY x.2.2⟩)).jets := by
    have e : b.rep (x.1.1, x.1.2) = x := by simp [Stage.Back.rep, b.eq_one _ x.2.1]
    suffices ∀ y, y = x.1 → ∀ d : Cell L T.plan T.discs T.fractionData.sites T.fractionData.rank y, ∃ c : Cell L T.plan T.discs (R.all ∪ R.far) T.fractionData.rank x, c.read = d.read ∧ c.jets = d.jets from this _ e _
    rintro _ rfl d
    exact ⟨{ d with
      on_jets := d.on_jets.mono lZ, on_core := d.on_core.mono lZ, on_lift := d.on_lift.mono (lZ.trans subset_union_left), on_read := fun l => d.on_read (lZ.trans l)
      read_left := fun φ o => d.read_left φ (o.mono (compl_subset_compl.2 lZ))
      coarse_core := fun a b c => (d.coarse_core a b c).imp fun _ => .imp_left (·.mono lZ) }, rfl, rfl⟩
  choose c eR eJ using this
  replace sec := sec.mono (θ' := T.plan.depth) reg (by linarith); have secT := ripe.1.mono (θ' := T.plan.depth) reg (by linarith)
  have lowT : Low T.fractionData.narrow univ (⋃₀ 𝒜) (-δ) := (ripe.2.onto reg).weaken fun z i => by simp; nlinarith [neg_le_of_abs_le (top z i)]
  have oT : T.fractionData.narrow.On (R.all ∪ R.far) := T.fractionData.on_narrow.mono fun _ i => .inl (.inl i)
  have jets {φ} (h : L.left R.cut φ = φ) (x) : R.cut * (c x).jets * (c x).read φ = (c x).read φ := by rw [eR, eJ, T.fractionData.jets_read h]
  have int (x) : Deep 0 ((c x).read T.fractionData.narrow) := by simpa [eR, R.isSwap.copy_copy] using (T.fractionData.fractionConstruction.plain.deep_frame (x.1.1, ⟨_, inY x.2.2⟩)).perm R.swap
  have inv (x) : ∃ v : Bop K, v.On (R.all ∪ R.far) ∧ Deep (-δ) v ∧ (R.cut * (c x).jets - (c x).read T.fractionData.narrow * v).rank ≤ δ * T.fractionData.rank := by
    have τ := T.fractionData.fractionConstruction.plain; have r := τ.right (x.1.1, ⟨_, inY x.2.2⟩)
    refine ⟨R.swap • (τ.gen * τ.inv (x.1.1, ⟨_, inY x.2.2⟩)), ((τ.on_gen.mul (τ.on_inv _)).perm _).mono (image_subset_iff.2 fun s i => or_iff_not_imp_left.2 fun n => ?_),
      (τ.deep_gen.mul (τ.deep_inv _)).perm _, ?_⟩
    · have i := T.fractionData.fractionConstruction.subset i; rwa [R.isSwap.fix s (R.isSwap.disjoint.notMem_of_mem_right i) n]
    rw [← Bop.rank_perm R.swap, smul_sub, smul_mul' _ ((c x).read _), R.isSwap.copy_copy, ← mul_assoc, eR, eJ]
    exact r.trans (by grw [T.fractionData.fractionConstruction.rank_unit, R.cut.rank_le_one, err, one_mul])
  replace dE := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 dE.le) μ0.le
  replace err := mul_le_mul_of_nonneg_right (T.fractionData.err_le.trans err.le) μ0.le
  have ball {z y r} (j : z ∈ ⋃₀ 𝒜) (k : y ∈ T.plan.ball z r) : y ∈ ⋃₀ 𝒜 ∧ Ψ y = Ψ z := let ⟨V, v, j⟩ := j; (same V v z j y (k.1.trans rad)).imp_left (⟨V, v, ·⟩)
  have window {g} (i : g ∈ b.home) : g • T.plan.leaves.supp ⊆ L.window := smul_set_subset_iff.2 fun _ u => b.window (mul_mem_mul i (T.fractionData.supp u))
  have win {g} (i : g ∈ b.home) : g ∈ L.window := window i ⟨1, T.plan.leaves.one_mem, mul_one g⟩
  have low : Low S univ (⋃₀ 𝒜) (-B) := le.weaken fun z j => by simpa using le_of_abs_le (bd z j)
  have rank (x φ) : ((c x).read φ).rank ≤ T.fractionData.rank := by grw [← (c x).jets_read, Bop.rank_mul_le_left, (c x).rank_jets]
  have ext (f : b.home ×ˢ ⋃₀ 𝒜 → Bop K) : ∃ F : G → _ → _, ∀ {g z} (i : g ∈ b.home) (j : z ∈ ⋃₀ 𝒜), F g z = f ⟨(g, z), i, j⟩ :=
    ⟨fun g z => if h : _ then f ⟨(g, z), h⟩ else 0, fun i j => by simp only [mk_mem_prod i j, ↓reduceDIte]⟩
  obtain ⟨⟨J, ej⟩, ⟨a, ea⟩, s, eb⟩ := And.intro (ext fun x => R.cut * (c x).jets) (And.intro (ext fun x => (c x).read T.fractionData.narrow) (ext fun x => (c x).read S))
  have free : R.all ∪ R.far ⊆ Q.freeᶜ := (dZ.mono_left Q.subset).subset_compl_left
  have oJ (x) : (c x).jets.On T.fractionData.sites := eJ x ▸ Cell.on_jets _
  have δμ := mul_pos d0 μ0; have Θμ := mul_nonneg pΘ δμ.le; have Bμ := mul_le_mul_of_nonneg_right dB.le δμ.le; have := mul_pos pB δμ
  refine ⟨⟨_, mul_pos c0 μ0, J, a, s, fun i j => ?_, fun i j => ?_, fun {g z} i j => ?_, fun {g z γ N θ t} i j i' j' big lies l k => ?_, fun {g z N θ t} i j big l => ?_,
    fun {V g θ w} v i l h k => ?_⟩, rfl, fun x i j => by simp only [ej i j, eb i j, eR, eJ, and_self], fun U r u l g i z j =>
    ⟨(ej i j ▸ oc.mul (Cell.on_jets _) : (J g z).On _), fun e t o h => ?_⟩⟩
  · rw [ej i j, T.fractionData.cut.2.rank_mul (oJ _) disjoint_sdiff_left, Cell.rank_jets]
    exact ⟨R.proj.mul (Cell.proj_jets _) (T.fractionData.cut.2.commute (oJ _) disjoint_sdiff_left), rfl⟩
  · rw [ej i j, ea i j, eb i j]
    exact ⟨(oc.mul (Cell.on_jets _)).mono dZ.subset_compl_left, (Cell.on_read _ le_rfl oT).mono free, Cell.on_read _ free oS⟩
  · rw [ej i j, ea i j, eb i j]
    have key {x φ t} (e : L.left R.cut φ = φ) (h : Deep (-t) ((c x).read φ)) : twist t ((c x).read φ).lattice ≤ (R.cut * (c x).jets).lattice := by
      rw [← jets e, Bop.lattice_mul, ← act_twist]; exact act_mono _ (by simpa using (twist t).mono (Bop.deep_iff.1 h))
    exact ⟨by simpa using key (t := 0) T.fractionData.cut_narrow (int ⟨(g, z), i, j⟩).mono,
      key cut (Cell.deep_of_ball _ fits j (le.mono (subset_univ _) (fun _ k => (ball j k).1) fun _ k => by rw [(ball j k).2]))⟩
  · rw [ea i j, eb i j, ea i' j', eb i' j']
    replace rank := rank ⟨(g, z), i, j⟩
    generalize c ⟨(g, z), i, j⟩ = c₁ at rank; generalize c ⟨(_, _), i', j'⟩ = c'
    obtain ⟨u, o, d, h⟩ := c₁.exists_move fits c' j j' (γ := γ) ⟨γ, ⟨g, subset_closure (win i), z, j, win i', j'⟩, rfl⟩ (by simpa only [inv_mul_cancel] using T.plan.leaves.one_mem_step)
      (window i) (by simpa using fits.wide_pos.le) (by simpa using T.discs.inner_pos.le)
    have key {φ : L.Fun} (s : φ.IsSection (⋃₀ 𝒜) T.plan.depth) (b : Low φ univ (⋃₀ 𝒜) (-B)) :
        (c'.read φ - u * c₁.read φ).len (Θ + B) ≤ (Θ + B - -(4 * (Θ + B))) * (δ * T.fractionData.rank) := by
      have tame {z} (j : z ∈ ⋃₀ 𝒜) : Tamed T.plan T.discs z (-B) φ := let ⟨V, v, k⟩ := id j
        ⟨(s.near V (subset_sUnion_of_mem v) (plain V v).1.affinoid).mono (fun y d => (same V v z k y (d.1.trans rad)).1) (by simp [pB.le]),
          b.of_le le_rfl fun _ k => (ball j k).1, b.of_le le_rfl (fun _ k => (ball j k).1) (sub_le_self _ T.discs.rise_nonneg)⟩
      refine ((h φ _ (tame j) (tame j') (Low.of_le (s.invariant γ) le_rfl
        (inter_subset_inter (fun _ k => (ball j' k).1) (smul_set_mono fun _ k => (ball j k).1)))).2.mono (by linarith) err).len_le ?_
      exact .sub (c'.deep_of_ball fits j' (Low.of_le (tame j').outer (subset_univ _) le_rfl)) (d.mul (c₁.deep_of_ball fits j (Low.of_le (tame j).outer (subset_univ _) le_rfl le_rfl)))
    refine (pair_le (Θ := Θ + B) big lies Q.isProj (Q.on_new.mono sdiff_subset) (o.mono dZ.subset_compl_left) d (by linarith) (by linarith)
      (by linarith [neg_le_of_abs_le (bd z j)]) (c₁.read T.fractionData.narrow) (c₁.read S) ..).trans ?_
    grw [key sec low, key secT (lowT.of_le le_rfl le_rfl), rank, rank, loss]; linarith
  · obtain ⟨v, -, d, r⟩ := inv ⟨(g, z), i, j⟩
    rw [ej i j, ea i j, eb i j]
    grw [pair_fill (a := (c ⟨(g, z), i, j⟩).read T.fractionData.narrow) big Q.isProj d d0.le t l, rank, rank,
      Bop.len_le_rank (.sub (R.proj.deep.mul (Cell.proj_jets _).deep) ((int _).mul d) : Deep (-δ) _) (by linarith), r] <;> linarith
  · obtain ⟨M, hi⟩ := h.bdd
    have le := subset_sUnion_of_mem v; have aff := (plain V v).1.affinoid
    refine ⟨θ + 2 * max M (2 * B), fun N an hN => (exists_subnorm (φ := ![T.fractionData.narrow, S]) (Θ := Θ + B) (fun y : V => c ⟨(g, y), i, le y.2⟩) fits le (pieces V v _) aff
      (fun z j y d => (same V v z j y (d.trans rad)).1) Q.countable (R.isSwap.left.union R.isSwap.right) dZ (sub.1.trans lZ) (Fin.forall_fin_two.2 ⟨secT.near V le aff, sec.near V le aff⟩)
      (Fin.forall_fin_two.2 ⟨lowT.of_le le_rfl le le_rfl, low.of_le le_rfl le le_rfl⟩) oT (fun y => (inv ⟨(g, y), i, le y.2⟩).imp fun v ⟨o, d, r⟩ => ⟨o, d, fun k => by
        nth_rw 1 [← jets (φ := ![T.fractionData.narrow, S] k) (by fin_cases k; exacts [T.fractionData.cut_narrow, cut])]
        grw [← mul_assoc, ← sub_mul, Bop.rank_mul_le_left]; exact r⟩) err d0 dB.le l.1.le
      (by linarith [l.2]) (by linarith) Q.isProj (Q.on_new.mono sdiff_subset) h.subnorm (fun y => ⟨k y y.2, le_max_of_le_left (le_of_abs_le (hi y y.2))⟩) le_sup_right an hN).imp
        fun ψ => .imp_right fun h z => ?_⟩
    rw [ea i (le z.2), eb i (le z.2)]; exact (h z).trans (by linarith)
  · simp only [eb i j, ← Cell.read_left _ _ o]
    exact Cell.deep_of_ball _ fits j (h.of_le (smul_set_mono u) fun _ k => k.1.trans l)

end SteinbergForms.Filling.Chow
