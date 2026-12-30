import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.FixedDepthFractions
import Gln.GaussianModel.SteinbergForms.FilledFibre.Restriction.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.OperatorLimits
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.FlatWeightUnits

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set
open SteinbergForms.Filling.Stokes SteinbergForms.Filling.Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {Q : Problem K (m + 1) G} {c : Rim}
  {α β κ θ δ ε η μ ρ w N : ℝ} {ψ : Pt (m + 1) → ℝ} {a : G × Pt (m + 1) → Bop K}

variable [m.AtLeastTwo] {X : Region L}

variable (X b) in
structure Stocks : Prop where
  full (B k) : ∀ᶠ f in fractions X.A b (low · (|B| • border m) - |B|), f.1 ∈ X.Z.Frac B k

theorem Stocks.exists_form (st : Stocks b X) {Q : ℕ → Problem K (m + 1) G} {E : Set Site} (cE : E.Countable) (dj : ∀ k, Disjoint (Q k).sites (X.sites ∪ E))
    {T : Finset ((Rim →₀ ℝ) × ℝ)} {P : _ → Prop} {C B l : ℝ} {M : ℕ → ℝ} (pw : 0 ≤ w)
    (h : ∀ k, ∀ η ∈ Ioc (0 : ℝ) 1, ∃ᶠ f in fractions X.A b (low · (|C| • border m) - |C|), ∃ a, (∃ p ∈ T, P p ∧ Serves b Y (Q k) c θ η N (level w p.1 p.2) a B (M k) l) ∧
      ∃ V ⊇ Y, f.1 = (Prod.snd ⁻¹' V).indicator a) :
    ∃ p, P p ∧ ∃ a ∈ X.above E (level w p.1 p.2 ·.2), ∀ᶠ k in X.𝒦, Serves b Y (Q k) c θ 1 N (level w p.1 p.2) (a.1 k) B (M k) l := by
  obtain ⟨n, t⟩ := X.grows.out
  have e (k) : (1 / (n k + 1) : ℝ) ∈ Ioc 0 1 := ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  obtain ⟨Ω, cΩ, iΩ, dΩ⟩ := Stage.exists_room ((L.countable.union (X.countable.union cE)).union (countable_iUnion (Q · |>.countable)))
  have H (k) : ∃ a ∈ X.Z.Frac C (n k), (∀ x, (a x).On (((Q k).sites ∪ Ω) \ L.sites)) ∧ ∃ p ∈ T, P p ∧ Serves b Y (Q k) c θ (1 / (n k + 1)) N (level w p.1 p.2) a B (M k) l := by
    obtain ⟨f, ⟨a, ⟨p, i, z, h⟩, V, sV, eq⟩, mem, S, sS, cS, oS⟩ := ((h k _ (e k)).and_eventually ((st.full C (n k)).and eventually_sites)).exists
    obtain ⟨g, fix, into⟩ := Limit.exists_perm_into (T := Ω) (L.countable.union (Q k).countable) cS
      (by rwa [(dΩ.mono_left (union_subset_union subset_union_left (subset_iUnion (Q · |>.sites) k))).symm.sdiff_eq_left])
    exact ⟨g • f.1, X.Z.perm mem fun s i => fix s (.inl i), fun x => ((oS x).perm g).mono (into.trans (union_subset
      (fun _ i => ⟨.inl (i.2.resolve_left (sS i.1)), sS i.1⟩) fun _ i => ⟨.inr i, fun j => disjoint_left.1 dΩ (.inl (.inl j)) i⟩)), p, i, z, eq ▸ h.move sV fun s i => fix s (.inr i)⟩
  choose a mem on H using H
  obtain ⟨p, -, H⟩ := (Ultrafilter.eventually_exists_mem_iff (f := X.𝒦) T.finite_toSet).1 (.of_forall H)
  obtain ⟨F, bd⟩ := exists_level_le p.1
  have ge : X.AnnulusValuationGe a (level w p.1 p.2 ·.2) := fun q => by
    filter_upwards [H, (tendsto_one_div_add_atTop_nhds_zero_nat.comp t).eventually_le_const q.pos] with k h (l : 1 / (n k + 1 : ℝ) ≤ _) x _
    exact ((h.2.deep x).mono (min_le_of_right_le (by linarith))).small q.pos.le
  obtain ⟨f, rfl, o⟩ := X.exists_form (S := E) ⟨Subring.subset_closure ⟨fun k => ⟨_, fun _ => And.right, ((Q k).countable.union cΩ).mono sdiff_subset, on k⟩,
    .inl ⟨C, n, t, .of_forall mem⟩⟩, fun k x => (on k x).mono (sdiff_subset.trans (union_subset (dj k).subset_compl_right
      (dΩ.mono_left (subset_union_right.trans subset_union_left)).subset_compl_left))⟩
    ((Nef.low (border_smul_mem w) (deg_nonneg (smul_nonneg pw border_nonneg))).add (.const (p.2 - F))) fun q => (ge q).mono fun _ h x i => (h x i).mono (by
      have : -F ≤ baseWeightValuation x.2.base p.1 := neg_le_of_abs_le (bd _)
      gcongr; dsimp only [level, Pi.add_apply]; linarith [(low_pole pw (q.interior.choose_spec.2.1.log_ne i.2)).1]) le_rfl
  exact ⟨p, H.exists.choose_spec.1, f, ⟨o, ge⟩, H.mono fun k h => { h.2 with deep x := (h.2.deep x).mono (by linarith [(e k).2]) }⟩

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {S : Shared L}

theorem exists_eventually_generic_depthSum_eq (c : Rim) (β : Rim →₀ ℝ) : ∃ t, ∀ᶠ y in generic c, baseWeightValuation y β = t :=
  ⟨β.sum fun r e => e * -Leaf.Potential.lg (max (c.size r.centre) (Leaf.pw r.depth)), (β.support.eventually_all.2 fun r _ => generic_mem c r.centre).mono fun _ h =>
    Finsupp.sum_congr fun r i => by simp [Rim.size, h r i]⟩

section
variable {𝒦} (B : Built 𝒦 S)

abbrev _root_.SteinbergForms.Filling.Stokes.Built.points (i) := range ((B.levels.level i).list (1, 0)).point

theorem _root_.SteinbergForms.Filling.Stokes.Built.ae_points : ∀ᶠ x in B.fibre.gauss.mean.ae, ∀ i, x i ∈ B.points i := B.levels.stages.ae_mean _ fun j i => ⟨j i, rfl⟩

variable {B}

theorem mem_points {i x} (h : x ∈ B.points i) : x ∈ S.back.home ×ˢ B.levels.pieces (1, 0) i :=
  let ⟨j, e⟩ := h; have k := e ▸ ((B.levels.level i).list (1, 0)).point_mem j; ⟨S.leaves_eq ▸ (B.levels.level i).leaves_subset _ j k.1, mem_iUnion.2 ⟨j, k.2⟩⟩

theorem _root_.SteinbergForms.Filling.Stokes.Built.IsGeneric.tendsto (h : B.IsGeneric c) : Tendsto (fun i => (B.levels.plan i).area.centre) B.𝒰 (generic c) :=
  tendsto_iInf.2 fun x => tendsto_principal.2 ((B.eventually_iff (p := fun _ y => ‖y - x‖₊ = c.size x)).2 (.of_forall (h · x)))

theorem _root_.SteinbergForms.Filling.Stokes.Built.IsGeneric.pieces (h : B.IsGeneric c) {U} (u : U ∈ generic c) :
    ∀ᶠ i in B.𝒰, ∀ z ∈ B.levels.pieces (1, 0) i, (∀ l ∈ coords m, z.wall l.1 l.2 = 1) ∧ z.base ∈ U := by
  have : Nonempty (Pt (m + 1)) := ⟨.torsion _ 0⟩
  filter_upwards [pieces_walls B.levels, disc_subset h.tendsto u, Limit.uniform (p := fun i (z : Pt (m + 1)) => z.base ∈ B.levels.disc i) fun _ => B.levels.base_mem (1, 0)]
    with i a b c z k using ⟨a z k, b (c z k)⟩

theorem _root_.SteinbergForms.Filling.Stokes.Built.IsGeneric.long (g : B.IsGeneric c) {l} {a : ℕ → G × Pt (m + 1) → Bop K} (h : ∀ᶠ k in 𝒦, Long S.back Y c θ l (a k))
    (sub : ∀ᶠ i in B.𝒰, B.levels.pieces (1, 0) i ⊆ Y) :
    ∀ᶠ i in B.𝒰, l ≤ (B.levels.level i).mass (1, 0) fun j => (a (B.index (B.out i)) (((B.levels.level i).list (1, 0)).point j)).len θ := by
  let p (k) {v V} (X : L.Listing v V) := (∀ j, X.leaves j ⊆ S.back.home ∧ X.piece j ⊆ Y) → l ≤ ∑ j, X.share (X.leaves j) * (a k (X.point j)).len θ
  let q (k y) := ∀ᶠ r in 𝓝[>] 0, ∀ c : Rim, c.size y ≤ r → ∀ᶠ X in lists L {c}, p k X
  have H := B.levels.fine (p := fun o N => q (B.index o) (B.levels.outline o).area.centre → p (B.index o) (N.list (1, 0))) fun o => level_imp fun h => by
    generalize B.levels.outline o = P at h
    obtain ⟨r, h, q⟩ := (h.and self_mem_nhdsWithin).exists
    filter_upwards [P.tendsto_pw_rim_depth.eventually (Ioc_mem_nhdsGT (NNReal.coe_pos.2 q))] with q k
    have : ∀ᶠ X in Limit.lists L (P.vertex (1, 0)) {P.frameCircle q}, p (B.index o) X := by rw [vertex_gauss]; exact lists_le_lists (h _ (max_le (by simp [Limit.Outline.frameCircle]) k.2))
    exact ((tendsto_eval_pi (fun v => Limit.lists L (P.vertex v) {P.frameCircle q}) (1, 0)).eventually this).mono fun _ h => .of_forall fun _ _ _ => h
  filter_upwards [H, (B.eventually_iff (p := q)).2 (h.mono fun k => Eventually.filter_mono (le_iInf fun x => le_principal_iff.2 (g k x))), sub] with i H h sub
  simpa [Limit.Level.mass] using H h fun j => ⟨S.leaves_eq ▸ (B.levels.level i).leaves_subset _ j, (subset_iUnion _ j).trans sub⟩

end

variable {B : Fin 2 → Built X.𝒦 S} (P : Passage B X)

theorem _root_.SteinbergForms.Filling.Stokes.Passage.res_const (v : Bop K) (o i) : (P.res i).res (X.incl (X.const v o)) =ᶠ[(B i).fibre.large] fun _ => limitBoundedOperator (B i).V fun _ => v :=
  (P.isLimit i).incl _

theorem Stocks.exists_element (st : Stocks S.back X) {c : Fin 2 → Rim} (gen : ∀ i, (B i).IsGeneric (c i)) {Q : ℕ → Problem K (m + 1) G} {E : Set Site} (cE : E.Countable)
    {p C l i₀} {M : ℕ → ℝ} {a} (flat : IsFlat X.A p) (zero : ∀ᶠ y in generic (c i₀), baseWeightValuation y p.1 + p.2 = 0) (mem : a ∈ X.above E (level w p.1 p.2 ·.2))
    (h : ∀ᶠ k in X.𝒦, Serves S.back Y (Q k) (c i₀) θ 1 N (level w p.1 p.2) (a.1 k) C (M k) l) (sub : ∀ n, ∀ᶠ i in (B n).𝒰, (B n).levels.pieces (1, 0) i ⊆ Y) :
    ∃ x ∈ X.ge cE (low ·.2 (pole m w)), ∃ (T : Set Site) (f : ℕ → G × Pt (m + 1) → Bop K), T.Countable ∧ (∀ k y, (Q k).Column T (f k y)) ∧
      l - 1 ≤ (B i₀).fibre.gauss.mean (fun y => (limitBoundedOperator (B i₀).V fun i => f ((B i₀).index ((B i₀).out i)) (y i)).len θ) ∧ ∀ n,
        let k i := (B n).index ((B n).out i)
        (∀ᶠ i in (B n).𝒰, ∀ y ∈ (B n).points i, (Q (k i)).Affords C N θ (M (k i)) 0 y (f (k i) y)) ∧
          ∀ᶠ y in (B n).fibre.gauss.mean.ae, ((P.res n).res x y).lattice = (limitBoundedOperator (B n).V fun i => f (k i) (y i)).lattice := by
  obtain ⟨β, t, miss, eq⟩ := flat
  obtain ⟨u, gu, gv⟩ := X.exists_unit_of_flatWeight cE P.ruled.complete P.ruled.home miss
  choose T _ cT oT using exists_form_sites a
  choose f col same using fun k => show ∃ f : _ → Bop K, (∀ y, (Q k).Column (⋃ k, T k) (f y)) ∧
      (Serves S.back Y (Q k) (c i₀) θ 1 N (level w p.1 p.2) (a.1 k) C (M k) l → f = scaled (level w p.1 p.2) (a.1 k)) from
    Classical.byCases (fun h : Serves S.back Y (Q k) (c i₀) θ 1 N (level w p.1 p.2) (a.1 k) C (M k) l =>
      ⟨_, fun y => column_scaled ((oT k y).mono (subset_iUnion T k)) (h.new y) (h.deep y), fun _ => rfl⟩) fun n => ⟨0, fun _ => ⟨.zero, .zero, mul_zero _⟩, (n · |>.elim)⟩
  have index (n) := ((B n).eventually_iff (p := fun k _ => Serves S.back Y (Q k) (c i₀) θ 1 N (level w p.1 p.2) (a.1 k) C (M k) l)).2 (h.mono fun _ h => .of_forall fun _ => h)
  have lim (n) (y : _ → _) : Limited (B n).𝒰 fun i => f ((B n).index ((B n).out i)) (y i) :=
    ⟨⟨_, countable_iUnion cT, fun _ => (col ..).on.mono sdiff_subset⟩, _, .of_forall fun _ => (col ..).deep⟩
  refine ⟨X.incl (a * X.const (power K (1 - t)).1 (by simp)) * u⁻¹.1, Region.ge_mono .rfl (fun V int y i => ?_) (Region.mul_mem_ge (c := cE)
    (isFrac (X.mul_above mem (X.const_above _ (by simp) (.power _)) fun _ => le_rfl)) gv), _, f, countable_iUnion cT, col, ?_, fun n => ⟨?_, ?_⟩⟩
  · dsimp only [level, Pi.add_apply]; linarith [eq _ (set_anti _ int.choose_spec.1.le (int.choose_spec.2.2.choose_spec.2 i.2).1)]
  · have := (gen i₀).long (l := l - 1) (θ := θ) (a := f) (Y := {z ∈ Y | level w p.1 p.2 z = 0})
      (h.mono fun k h => same k h ▸ (h.long.mono (sep_subset ..) le_rfl fun _ _ => rfl).scaled fun _ => And.right) (by
        filter_upwards [sub i₀, (gen i₀).pieces zero] with i s k z j using ⟨s j, by rw [level, low_eq_zero (k z j).1 (pole_mem_poles _), zero_add]; exact (k z j).2⟩)
    have e {K : Lin} [Tensor K] [ValuedField K] {x : Bop K} (d : Deep 0 x) : lenIn 0 θ x = x.len θ := by rw [lenIn, inf_eq_left.2 (Bop.deep_iff.1 d)]; rfl
    have k := (B i₀).levels.stages.tendsto_mean (B i₀).V (1, 0) (a := fun i => f ((B i₀).index ((B i₀).out i))) (fun _ => lim i₀ _) 0 θ
    simp only [limFun, e (col ..).deep, fun y : _ → _ => e (norm_limitBoundedOperator_le (B i₀).V (.of_forall fun i => (col ((B i₀).index ((B i₀).out i)) (y i)).deep))] at k
    exact ge_of_tendsto k this
  · filter_upwards [index n, sub n] with i h s y j
    exact same _ h ▸ (h.affords y ((mem_points j).imp_right (s ·))).scaled
  obtain ⟨r, const⟩ := exists_eventually_generic_depthSum_eq (c n) β
  obtain ⟨μ, pμ, inside⟩ := (P.holds n).inside
  have ruled := (B n).back ▸ P.ruled; have le := (B n).fibre.gauss.ae_le
  have holds : X.A.Holds μ (c n) := by
    obtain ⟨i, k, a, b⟩ := (inside.and ((gen n).tendsto.eventually ((generic_mem _ X.A.centre).and (X.A.holes.eventually_all.2 fun x _ => generic_mem _ x.1)))).exists
    exact ⟨a ▸ k.1, fun x j => b x j ▸ k.2 x j⟩
  filter_upwards [(B n).ae_points, le ((P.isLimit n).deep ruled gu), le ((P.isLimit n).deep ruled gv), le ((P.res n).res_mul u⁻¹.1 u), le (P.res n).res_one,
    le ((P.res n).res_mul (X.incl (a * X.const (power K (1 - t)).1 (by simp))) u⁻¹.1), le ((P.isLimit n).incl (a * X.const (power K (1 - t)).1 (by simp)))]
    with y pts du dv inv one mul incl
  have near := ((gen n).pieces (inter_mem const (generic_holds holds))).mono fun i h => h _ (mem_points (pts i)).2
  replace du := du r (near.mono fun i h => by rw [Stage.Back.rep, Make.base_move]; exact h.2.1.ge)
  replace dv := dv (-r) (near.mono fun i h => by rw [Stage.Back.rep, Make.base_move]; exact neg_le_neg h.2.1.le)
  have unit : ((P.res n).res u⁻¹.1 y).lattice = ball (-r) := (Bop.deep_iff.1 dv).antisymm <| by
    have := du.lattice_mul_le ((P.res n).res u⁻¹.1 y)
    rw [← Pi.mul_apply, ← inv, u.inv_mul, one] at this; simpa [le_twist_iff] using this
  have e : ∀ᶠ i in (B n).𝒰, level w p.1 p.2 (y i).2 = r + t := near.mono fun i k => by
    rw [level, low_eq_zero k.1 (pole_mem_poles _), zero_add, eq _ (set_anti _ pμ.le k.2.2), k.2.1]
  have la : Limited (B n).𝒰 fun i => a.1 ((B n).index ((B n).out i)) (y i) := ⟨⟨_, countable_iUnion cT, fun _ => (oT ..).mono (subset_iUnion T _)⟩, _,
    (e.and (index n)).mono fun i h => show Deep (r + t - 1) _ from h.1 ▸ h.2.deep (y i)⟩
  rw [mul, Pi.mul_apply, Bop.lattice_mul, unit, incl, ← add_zero (-r), ← twist_ball, act_twist, ← Bop.lattice,
    limitBoundedOperator_congr (B n).V ((e.and (index n)).mono fun i h => by rw [same _ h.2, scaled, h.1]) (lim n y) (la.mul (.const (power K (1 - (r + t))).1))]
  change twist _ (limitBoundedOperator (B n).V fun i => a.1 ((P.holds n).index ((B n).out i)) (y i) * (power K (1 - t)).1).lattice = _
  rw [P.index_eq, limitBoundedOperator_mul _ la, limitBoundedOperator_mul _ la, lim_power, lim_power, Limit.lattice_mul_power, Limit.lattice_mul_power, twist_twist]; ring_nf

end SteinbergForms.Filling.Chow
