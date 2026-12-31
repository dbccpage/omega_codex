import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.StageLimits
import Gln.GaussianModel.RankTwo.Heights.Sizes.FunctionField
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.Defs

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Planes Points Descent Filter Topology ValuedField Heights Real

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {𝒢 : Heights.Ground Q R j} {𝓛 : Heights.Legs S j} {ι α : Type} [Finite ι] [Finite α] {t : ℕ → ℝ} {c : ℝ} {𝒩 : Net}
set_option linter.unusedSectionVars false

theorem exists_exhaustion {α : Type*} {s : Set α} (c : s.Countable) : ∃ t : ℕ → Finset α, (∀ k, ↑(t k) ⊆ s) ∧ ∀ a ∈ s, ∀ᶠ k in atTop, a ∈ t k := by
  classical
  have := c.to_subtype
  obtain ⟨t, h⟩ := (atTop : Filter (Finset s)).exists_seq_tendsto
  exact ⟨fun k => (t k).image (↑), by simp, fun a m => (h.eventually_ge_atTop {⟨a, m⟩}).mono fun _ => by simp [m]⟩

theorem SubspacePairCondition.on_sup (q : SubspacePairCondition Ω) : On (zone 1 ∪ zone 3) (q.A ⊔ q.A') := Class.sup _ (On.inl q.on_A) (On.inr q.on_A')

theorem rep_block {I : Type} {l : Filter I} {K k : Lin} [Sited K] [Sited k] (V : Prelimit l (fun _ => K) k) {X : Member → k.Sub Unit} {x : I → Member → K.Sub Unit}
    (h : ∀ m, V.Rep (X m) (x · m)) (p : α → Equiv.Perm Site) (m) : V.Rep (blockOf X p m) fun i => blockOf (x i) p m :=
  V.inter fun _ => V.comap _ (V.perm _ (h _))

theorem rep_of_mean {I : Type} {l : Filter I} {P : I → Type} {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] (V : Limit (inMean l w) (fun _ => L) Ω) {A : Ω.Sub ι}
    {a : (Σ i, P i) → L.Sub ι} (h : ∀ ε > 0, ∃ B b, V.Rep B b ∧ dist A B ≤ ε ∧ ∀ᶠ i in l, (w i fun z => dist (a ⟨i, z⟩) (b ⟨i, z⟩)) ≤ ε) : V.Rep A a := by
  obtain ⟨x, -, r⟩ := V.exists_rep A
  refine V.congr r (tendsto_inMean (Metric.tendsto_nhds.2 fun ε e => ?_))
  obtain ⟨B, b, r', d, h⟩ := h (ε / 3) (by positivity)
  filter_upwards [h, (tendsto_mean (V.dist r r')).eventually_lt_const (u := ε / 2) (by linarith)] with i h k
  simp only [sub_zero, abs_dist, Real.dist_eq]
  grw [abs_of_nonneg ((w i).nonneg fun _ => dist_nonneg), (w i).mono fun z => dist_triangle_right _ _ (b ⟨i, z⟩), Weight.map_add]; linarith

theorem Run.exists_table (r : Run W) (h : (r.seqs R 𝒩).HasType (r.mean 𝒩)) :
    ∃ 𝒯 : Table r.toFar (r.const R) fun i => 𝒩.w (r.c i), 𝒯.value = fun i k => 𝒩.member Y (r.p i).leg ⟨_, k⟩ := by
  obtain ⟨V, v⟩ := exists_limit_rep_ultralimit (𝒰 := r.𝒰) (K := fun _ => L) (l := r.𝒰) (L := fun _ => L) id (fun _ => (SitedFieldEmbedding.id L).toPoint) (SitedFieldEmbedding.id _).toPoint
    (fun X => ⟨X, rfl⟩) fun m X _ => by simpa [ultralimit_map₂] using tendsto_rk_ultralimit r.𝒰 fun i => (X i).map m
  obtain ⟨𝒮, rfl, -, m⟩ := exists_generic_stages_of_tendsto S (r.const R) (w := fun i => 𝒩.w (r.c i)) V (fun x => 𝒩.member Y (r.p x.1).leg ⟨_, x.2⟩) fun α _ p m C => by
    obtain ⟨C, _, rfl⟩ := exists_ultralimit_eq C
    have ae := h.tendsto_excess (Tracks.const (X := Fun.const _ (ulim r.𝒰 C)) ⟨_, trivial, rfl⟩) (Tracks.sigma fun a => (Tracks.gen (m a)).copy (p a))
    rw [SitedFieldEmbedding.invOn_apply, tendsto_ae_iff] at ae
    refine ⟨_, v C, ae ▸ Weight.tendsto_ultralimit₃ _ fun z => (Tendsto.sub_const ?_ _).abs⟩
    simpa [blockOf] using tendsto_exc_ultralimit r.𝒰 C fun i => blockOf (𝒩.member Y (r.p i).leg ⟨_, z i⟩) p m
  exact ⟨⟨fun i k => 𝒩.member Y (r.p i).leg ⟨_, k⟩, fun _ _ _ => R.sites_eq ▸ Y.on _, fun _ _ _ => Y.rk_val _, 𝒮.value, m, fun C =>
    let ⟨c, l, e⟩ := exists_ultralimit_eq (r.const R C); ⟨c, l, e, 𝒮.value_const (e ▸ v c)⟩⟩, rfl⟩

variable (Q) in
structure Table.Supplies {F : Far W} {f} {P : F.I → Type} {w : ∀ i, Weight (P i)} [∀ i, (w i).IsMean] (𝒯 : Table (S := S) F f w) (Z : ∀ i, Stage L Ω (P i))
    (g : ∀ i, P i → Lattices.Lat) (ρ : SitedFieldEmbedding Ω Ω) (𝒟 : Set (SubspacePairCondition Ω)) (𝒵 : Set (Pad S)) (d : F.I → ℝ) (J : Pad S → F.I → L.Sub Unit) : Prop where
  rank : ∀ q ∈ 𝒟, ∀ᶠ i in F.𝒰, rk ((Z i).Γ q) ≤ q.ρ * (1 - rk q.A) ∧ rk ((Z i).Γ' q) ≤ q.ρ' * (1 - rk q.A')
  above {q A Λ m} : q ∈ 𝒟 → q.Gives (ρ A) Λ m →
    𝒯.Above Z (fun i => (w i).restrict (g i ⁻¹' q.U)) (fun i => (Z i).Γ q ⊓ (Z i).Γ' q) A (Λ / 2) ((1 - rk A) * m / 2)
  small {X N A δ h} : X ∈ 𝒵 → X.Gives (ρ (S.const.incl N)) (ρ A) δ h → 𝒯.Small Q Z d (J X) A δ ∧ exc (f N) (ulim F.𝒰 (J X)) ≤ h

theorem Table.supplies {F : Far W} {f} {P : F.I → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)] (𝒯 : Table (S := S) F f fun i => .uniform (P i))
    {Z : ∀ i, Stage L Ω (P i)} {g : ∀ i, P i → Lattices.G} {𝒟 : Set (SubspacePairCondition Ω)} {𝒵 : Set (Pad S)} {d ε : F.I → ℝ} {N J : Pad S → F.I → L.Sub Unit}
    {b : Ω.Sub Unit → (Σ i, P i) → L.Sub Unit} (unit : F.HasUnit Q c) (zero : Tendsto ε F.𝒰 (𝓝 0)) (off : ∀ A, On (zone 1 ∪ zone 3) A → ∀ x, On ownᶜ (b A x))
    (lim : ∀ X, HasLim (J X) ∧ HasLim (N X) ∧ ulim F.𝒰 (N X) = f X.N)
    (meets : ∀ q ∈ 𝒟, 𝒯.fns.Rep (q.A ⊔ q.A') (b (q.A ⊔ q.A')) ∧ ∀ᶠ i in F.𝒰, (Z i).Meets W Q (g i) (F.p i, F.v i) q (b (q.A ⊔ q.A') ⟨i, ·⟩) (ε i) (ε i))
    (pads : ∀ X ∈ 𝒵, 𝒯.fns.Rep X.A (b X.A) ∧ ∀ᶠ i in F.𝒰, exc (N X i) (J X i) ≤ X.rank * X.v / 2 + 2 * ε i ∧
      (Weight.uniform _ fun k => Q.reductionRankModulo (F.p i, F.v i) (d i) (J X i) ((Z i).ker k ⊔ b X.A ⟨i, k⟩)) ≤ (Z i).r * (X.err + 2 * ε i)) :
    𝒯.Supplies Q Z (fun i k => g i k) (.id Ω) 𝒟 𝒵 d J := by
  have small (x : ℝ) {η} (e : 0 < η) : ∀ᶠ i in F.𝒰, ε i * x ≤ η := (zero.mul_const x).eventually_le_const (by simpa)
  refine ⟨fun q x => (meets q x).2.mono fun _ h => ⟨h.1, h.2⟩, fun {q A Λ μ} x ⟨price, le⟩ => ?_, fun {X C A δ v} x ⟨err, le⟩ => ?_⟩
  · refine .intro (m' := q.rank * q.m / 2) (meets q x).1 (off _ q.on_sup) (fun _ => Weight.restrict_le _ _) (half_pos q.pos).le (by linarith)
      (by simp only [SitedFieldEmbedding.id_apply] at le; linarith) fun η e θ p => ?_
    filter_upwards [(meets q x).2, small q.Λ e, unit.tendsto.eventually_const_lt unit.pos, (zero.mul unit.tendsto).eventually_le_const (u := θ) (by simpa)]
      with i h a o b s c
    exact sub_le_iff_le_add.1 ((sub_le_sub_left a _).trans (h.hull o (b.trans c)))
  refine ⟨⟨_, _, _, (pads X x).1, On.compl X.on_A (by simp (disch := decide) [disjoint_zone]), off _ (On.inl X.on_A), err, fun η e => ?_⟩, ?_⟩
  · filter_upwards [(pads X x).2, small 2 e] with i h a using h.2.trans (by nlinarith [(Z i).pos])
  obtain ⟨_, _, e⟩ := lim X
  refine (excess_triangle₄ _ (f X.N) _).trans (le_trans (add_le_add (by simp) ?_) le)
  refine e ▸ le_of_forall_pos_le_add fun η e => le_of_tendsto (tendsto_exc_ultralimit ..) ?_
  filter_upwards [(pads X x).2, small 2 e] with i h a using by linarith [h.1]

theorem exists_rational [Q.Taylor] {β : Type*} {s : Set β} {z : ℕ → Finset β} {T : Set Site} {J : ℕ → β → ℕ → Posn → L.Sub ι} {q : Run W → Prop}
    (l : Tendsto t atTop atTop) (slow' : ∀ᶠ r in slow W Θ t, q r) (all : ∀ X ∈ s, ∀ᶠ m in atTop, X ∈ z m)
    (h : ∀ᶠ m in atTop, ∀ X ∈ z m, Q.Rational Θ.field atTop t (J m X) ∧ ∀ᶠ n in atTop, ∀ σ, On T (J m X n σ)) :
    ∃ J' : β → ℕ → Posn → L.Sub ι, (∀ X ∈ s, Q.Rational Θ.field atTop t (J' X)) ∧ (∀ X n σ, On T (J' X n σ)) ∧
      ∀ᶠ r in slow W Θ t, ∃ c k, q ⟨r.toFar, r.n, c, k⟩ ∧ ∀ X ∈ s, ∀ᶠ i in r.𝒰, J' X (r.n i) = J (c i) X (r.n i) := by
  classical
  obtain ⟨ε, -, pos, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨m, late, rat, B, usual, main⟩ := exists_stages_slow slow' fun m => eventually_imp_distrib_left.2
    fun h : ∀ X ∈ z m, Q.Rational Θ.field atTop t (J m X) ∧ ∀ᶠ n in atTop, ∀ σ, On T (J m X n σ) =>
      (z m).eventually_all.2 fun X x => (h X x).2.and ((h X x).1.isFn.and ((h X x).1.near _ (pos m)))
  let J' (X n σ) := if On T (J (m n) X n σ) then J (m n) X n σ else ⊤
  replace rat (X) (x : X ∈ s) := (rat.and (late.eventually (h.and (all X x)))).mono fun _ h => h.1 h.2.1 X h.2.2
  have eq (X x) : ∀ᶠ n in atTop, J' X n = J (m n) X n := (rat X x).mono fun _ h => funext fun _ => ite_eq_left (h.1 _)
  refine ⟨J', fun X x => ⟨l, ?_, fun η e => ?_⟩, fun _ _ _ => by unfold J'; split_ifs; exacts [‹_›, Class.top _], ?_⟩
  · filter_upwards [eq X x, rat X x] with n e h using e ▸ h.2.1
  · filter_upwards [eq X x, rat X x, late.eventually (zero.eventually_le_const e), l.eventually_ge_atTop 0] with n e ⟨_, _, B, b, d⟩ u o
    exact ⟨B, b.mono u (by gcongr), fun σ s => e ▸ (d σ s).trans u⟩
  filter_upwards [slow_eventually (q := fun c y => y ∈ B ∧ c ≤ y.1) (.of_forall fun c => Eventually.and usual (tendsto_fst_usual.eventually_ge_atTop c))] with r mem
  have n : Tendsto r.n r.𝒰 atTop := tendsto_atTop_mono' _ (mem.mono fun _ => And.right) r.tendsto_c
  exact ⟨_, late.comp n, main _ rfl (mem.mono fun _ => And.left), fun X x => n.eventually (eq X x)⟩

variable [Q.Rationals] [Q.Taylor] [M : Q.HasMembers Y]

theorem stands_value (g m) {e} : Stands 𝒢 (fun σ => Y.member (.ofPoint g (.exp σ.lift) 1 e) m) (j (S.const.toLin (S.value g m e))) := by
  convert stands_mirror 𝒢 (M.isFn ⟨g, e⟩ m) using 1
  exacts [funext fun σ => (IteratedFunctionField.side_fn Q ⟨g, e⟩ m σ.lift).symm.trans (by rw [position_lift]; rfl), 𝒢.j_value ⟨g, e⟩ m]

namespace Concrete
variable (con : Concrete 𝒢 𝓛 c)
include con

def stands : Prelimit Posn.atTop (fun _ => L) E :=
  have top {ι : Type} [Finite ι] : Stands 𝒢 (fun _ => ⊤) (⊤ : E.Sub ι) := by
    obtain ⟨_, h⟩ := exists_stands 𝒢 (⊤ : E.Sub ι); convert h.comap (0 : Mat ι ι) <;> ext <;> simp
  { Rep X A := Stands 𝒢 A X, top, inf := Stands.inf, map m _ _ h := h.map m, comap m _ _ h := h.comap m, perm g _ _ h := h.copy g
    rk {ι _ _ _} h := by simpa [dist_of_le le_top] using (con.tendsto_dist h top).const_sub (Nat.card ι : ℝ) }

theorem ultralimit_frobenius_eq_const (r : Run W) {A} {C : S.const.lin.Sub ι} (h : Stands 𝒢 A (j C)) : (ulim r.𝒰 fun i => A (r.p i).frob) = r.const R C := by
  have big : Tendsto (fun i => (r.p i).frob) r.𝒰 Posn.atTop := Posn.tendsto_atTop.2 (tendsto_log_atTop.comp r.tendsto_real)
  let φ {ι : Type} [Finite ι] (X : E.Sub ι) := ulim r.𝒰 fun i => (exists_stands 𝒢 X).choose (r.p i).frob
  have lim {ι : Type} [Finite ι] {A} {X : E.Sub ι} (h : Stands 𝒢 A X) := h.1.hasLim fun i => (r.p i).frob
  have e {ι : Type} [Finite ι] {A} {X : E.Sub ι} (h : Stands 𝒢 A X) : φ X = ulim r.𝒰 fun i => A (r.p i).frob :=
    have k := (exists_stands 𝒢 X).choose_spec; have := lim h; have := lim k
    ultralimit_eq_iff.2 (dist_self X ▸ (con.tendsto_dist k h).comp big)
  have k {ι : Type} [Finite ι] (X : E.Sub ι) := (exists_stands 𝒢 X).choose_spec
  have {ι : Type} [Finite ι] (X : E.Sub ι) := lim (k X)
  let σ : SitedFieldEmbedding E (FieldUltrapower r.𝒰 L) := ⟨⟨.mk' φ (fun X Z => (e ((k X).inf (k Z))).trans (ultralimit_inf ..)) (fun m X => (e ((k X).map m)).trans (ultralimit_map₂ ..))
    fun m X => (e ((k X).comap m)).trans (ultralimit_comap ..), fun X => tendsto_nhds_unique (tendsto_rk_ultralimit ..) ((con.stands.rk (k X)).comp big)⟩,
    fun g X => (e ((k X).copy g)).trans (ultralimit_perm ..)⟩
  have := R.ext_const ((σ.comp j).compPartialFieldEmb S.const.toLin) (R.atLegs r.isFar_one.generic) (fun X b => by
    rw [R.atLegs_base _ b, SitedFieldEmbedding.compPartialFieldEmb_apply, SitedFieldEmbedding.comp_apply, 𝒢.j_base b]
    exact e ⟨.const (Θ.neutral_mem (R.neutral b)), congrArg _ (funext fun _ => Θ.tr_neutral _ (R.neutral b))⟩)
    (fun g m _ => (e (stands_value g m)).trans (by simp)) (S.const.incl_mem C)
  rw [SitedFieldEmbedding.compPartialFieldEmb_apply, S.const.toLin_incl] at this
  exact (e h).symm.trans this

theorem slow_rep (l : Tendsto t atTop atTop) {s} (fair : 𝒩.IsGenericEquidistributed 𝓛 s) (filter : 𝒩.l = atTop) {A : Ω.Sub Unit} {a} {b : 𝒩.P → Posn → L.Sub Unit}
    (v : 𝒩.Values S j (fn S j A) a) (h : ∀ x, Stands 𝒢 (b x) (a x)) : ∀ᶠ r in slow W Θ t, ∀ 𝒯 : Table r.toFar (r.const R) fun i => 𝒩.w (r.c i),
      𝒯.value = (fun i k => 𝒩.member Y (r.p i).leg ⟨_, k⟩) → 𝒯.fns.Rep A fun x => b ⟨_, x.2⟩ (r.p x.1).frob := by
  refine (eventually_forall_pos (q := fun ε (r : Run W) => ∀ 𝒯 : Table r.toFar (r.const R) fun i => 𝒩.w (r.c i), 𝒯.value = (fun i k => 𝒩.member Y (r.p i).leg ⟨_, k⟩) →
    ∃ B y, 𝒯.fns.Rep B y ∧ dist A B ≤ ε ∧ ∀ᶠ i in r.𝒰, (𝒩.w _ fun k => dist (b ⟨_, k⟩ (r.p i).frob) (y ⟨i, k⟩)) ≤ ε) (fun ε e => ?_)
    fun l h 𝒯 e => let ⟨B, y, r, d, k⟩ := h 𝒯 e; ⟨B, y, r, d.trans l.le, k.mono fun _ k => k.trans l.le⟩).mono fun r h 𝒯 e => rep_of_mean _ fun ε p => h ε p 𝒯 e
  obtain ⟨α, _, p, m, C, -, -, d⟩ := exists_normal S (A := A) Set.countable_empty (by simp) (half_pos e)
  obtain ⟨ψ, k⟩ := exists_stands 𝒢 (j C)
  have near := tendsto_mean (fair.generic.tendsto_dist v
    ((Tracks.sigma fun a => (Tracks.gen (m a)).copy (p a)).image (Tracks.const (X := Fun.const E (j C)) ⟨_, trivial, rfl⟩)))
  have eq : (Fun.const E (j C)).relImage (sigma fun a => perm (p a) (fn S j (S.member (m a)))) = fn S j ((S.const.incl C).relImage (blockOf S.member p m)) := by
    have : fn S j (S.const.incl C) = _ := fnOver_const S j (S.const.incl_mem C)
    simp only [Hom.map_relImage, this, S.const.toLin_incl, blockOf, Lax.map_sigma, SitedFieldEmbedding.map_perm]
  rw [filter, SitedFieldEmbedding.invOn_apply, eq, Emb.dist_eq] at near
  filter_upwards [slow_tendsto (k := near) (u := fun c y => 𝒩.w c fun k => dist (b ⟨c, k⟩ y.2.1.frob)
    ((ψ y.2.1.frob).relImage (blockOf (𝒩.member Y (.exp y.2.1.frob.lift) ⟨c, k⟩) p m))) fun c => by
      simp only [Weight.uniform_apply]
      exact (tendsto_finsetSum _ fun _ _ => (con.tendsto_dist (h _) (con.stands.relImage k (rep_block con.stands (stands_value _ ·) p m))).comp
        ((Posn.tendsto_atTop (f := fun y : ℕ × PrimePlace L => y.2.1.frob)).2 (tendsto_log_usual l))).div_const _] with r near 𝒯 value
  obtain ⟨c, _, u, const⟩ := 𝒯.const C
  have := k.1.hasLim fun i => (r.p i).frob
  replace const := 𝒯.fns.congr const ((ultralimit_eq_iff.1 (u.trans (con.ultralimit_frobenius_eq_const r k).symm)).comp tendsto_fst_inMean)
  simp only [RayPrime.lift_frob, Leg.exp_log] at near
  exact ⟨_, _, 𝒯.fns.relImage const (rep_block _ 𝒯.member p m), by linarith, value ▸ near.eventually_le_const (by linarith)⟩

theorem exists_series {s 𝒜} (net : 𝒩.Serves S Y s 𝒜) (typ : s ∈ typicalFar W) (same : ∀ p, Θ.primes.div p = W.primes.div p) {𝒟 : Set (SubspacePairCondition Ω)}
    {𝒵 : Set (Pad S)} (cD : 𝒟.Countable) (cZ : 𝒵.Countable) (fair : ∀ s : Finset (SubspacePairCondition Ω), ↑s ⊆ 𝒟 → 𝒩.IsGenericEquidistributed 𝓛 s)
    (stages : ∀ (s : Finset (SubspacePairCondition Ω)) (z : Finset (Pad S)), ↑s ⊆ 𝒟 → ↑z ⊆ 𝒵 → HasStages 𝒢 𝓛 s z) {a : Ω.Sub Unit → 𝒩.P → E.Sub Unit}
    (val : ∀ A, On (zone 1 ∪ zone 3) A → 𝒩.Values S j (fn S j A) (a A) ∧ ∀ x, On (zone 1 ∪ zone 3) (a A x))
    {d : ℕ → ℝ} (l : Tendsto t atTop atTop) (big : Tendsto d atTop atTop) (mod : ∀ ε > 0, ∀ᶠ n in atTop, d n ≤ exp (ε * t n)) :
    ∃ J : Pad S → ℕ → Posn → L.Sub Unit, (∀ X ∈ 𝒵, Q.Rational Θ.field atTop t (J X)) ∧ (∀ X n σ, On (zone 0 ∪ reserved ∪ zone 6) (J X n σ)) ∧
      ∀ᶠ r in slow W Θ t, r.toFar ∈ s → ∀ u, r.HasUnit Q u → ∀ f (good : r.IsGood R f), ∃ (P : r.I → Type) (w : ∀ i, Weight (P i)) (_ : ∀ i, (w i).IsMean)
        (𝒯 : Table r.toFar (r.const R) w) (Z g : _), 𝒯.IsGeneric f ∧ (∀ U ∈ 𝒜, 𝒯.HasLaw g good.quadrics U) ∧
          𝒯.Supplies Q Z g (.id Ω) 𝒟 𝒵 (d ∘ r.n) fun X i => J X (r.n i) (r.p i).frob := by
  obtain ⟨⟨D, sD, eD⟩, z, sZ, eZ⟩ := And.intro (exists_exhaustion cD) (exists_exhaustion cZ)
  have witness (A x) : ∃ b, Stands 𝒢 b (a A x) ∧ (On (zone 1 ∪ zone 3) A → ∀ σ, On (own ∪ zone 5)ᶜ (b σ)) := by
    obtain ⟨b, h⟩ := exists_stands 𝒢 (a A x)
    by_cases o : On (zone 1 ∪ zone 3) A; swap; exact ⟨b, h, (absurd · o)⟩
    obtain ⟨g, h, k⟩ := h.exists_off (countable_auxSet.union (countable_zone 5)) (On.compl ((val A o).2 x) (by simp (disch := decide) [disjoint_zone]))
    exact ⟨_, h, fun _ => k⟩
  choose b hb ob using witness
  obtain ⟨ε, -, pos, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, large, h⟩ := exists_slow fun k => net.filter ▸ stages _ _ (sD k) (sZ k) _ (pos k) _ (mul_pos (pos k) con.pos) 𝒩 a (fair _ (sD k))
    fun A o => ⟨(val A o).1, fun x => On.mono ((val A o).2 x) (Set.subset_sdiff.2 ⟨by grind, by simp (disch := decide) [disjoint_zone]⟩)⟩
  obtain ⟨J, h⟩ := Eventually.choice <| h.mono fun m h => (h _ le_rfl).elim fun 𝒞 h => (h t (d · * c) l (big.atTop_mul_const con.pos) fun η e => by
      filter_upwards [mod _ (half_pos e), big.eventually_ge_atTop c] with n a b
      have := con.pos
      grw [a, b, a, ← exp_add]; gcongr; linarith).elim fun ker h => h.elim fun rel h =>
    con.usual_stage (𝒩.point m) (b := fun A k => b A ⟨m, k⟩) (N := fun X => (exists_stands 𝒢 (j X.N)).choose) l
      (fun δ p => ((mod δ p).and (big.eventually_ge_atTop 1)).mono fun n h => ⟨one_pos.trans_le h.2,
        (abs_of_nonneg (log_nonneg h.2)).trans_le ((log_le_iff_le_exp (one_pos.trans_le h.2)).2 h.1)⟩) (pos (k m)) (pos (k m)) (fun _ _ => hb ..)
      (fun A o _ _ => On.mono (ob A _ o _) (Set.compl_subset_compl.2 Set.subset_union_right)) (fun X => (exists_stands 𝒢 (j X.N)).choose_spec) h.1 h.2.1 h.2.2
  have rep (A) (o : On (zone 1 ∪ zone 3) A) := con.slow_rep l (fair ∅ (by simp)) net.filter (val A o).1 (hb A)
  obtain ⟨J', rat, on, main⟩ := exists_rational (z := z ∘ k) l ((net.slow_hasType R typ same l).and <| (net.slow_alike R typ same l).and <|
    ((eventually_countable_ball cD).2 fun q _ => rep _ q.on_sup).and <| ((eventually_countable_ball cZ).2 fun X _ => rep _ (On.inl X.on_A)).and <|
      slow_eventually (h.mono fun _ => And.right)) (fun X x => large.eventually (eZ X x)) (h.mono fun _ => And.left)
  refine ⟨J', rat, on, main.mono fun r main typ u unit f good => ?_⟩
  obtain ⟨m, late, ⟨type, law, repD, repZ, stage⟩, eq⟩ := main
  obtain ⟨𝒯, value⟩ := Run.exists_table _ (type typ f good).1
  obtain ⟨Z, stage⟩ := skolem.1 stage
  refine ⟨fun i => Fin (𝒩.size (m i) + 1), fun i => 𝒩.w (m i), inferInstance, 𝒯, Z, fun i z => 𝒩.point _ z, ?_, ?_, ?_⟩
  · obtain ⟨⟩ := 𝒯; obtain rfl := value
    exact ⟨fun X => by simpa using ((Far.embeds_iff.1 good.embeds).eq_point r.isFar_one.generic (S.const.incl_mem X)).symm, (type typ f good).1, (type typ f good).2⟩
  · obtain ⟨⟩ := 𝒯; obtain rfl := value; exact law typ f good
  have stands (X : Pad S) := (exists_stands 𝒢 (j X.N)).choose_spec
  refine 𝒯.supplies (b := fun A x => b A ⟨m x.1, x.2⟩ (r.p x.1).frob) unit (zero.comp (large.comp late))
    (fun A o _ => On.mono (ob A _ o _) (Set.compl_subset_compl.2 Set.subset_union_left))
    (fun X => ⟨.of_on (by simp [countable_zone]) fun _ => on _ _ _, (stands X).1.hasLim _, con.ultralimit_frobenius_eq_const r (stands X)⟩)
    (fun q x => ⟨repD q x 𝒯 value, ?_⟩) fun X x => ⟨repZ X x 𝒯 value, ?_⟩
  · filter_upwards [stage, (large.comp late).eventually (eD q x)] with i h using h.1 q
  · filter_upwards [stage, (large.comp late).eventually (eZ X x), eq X x] with i h x e
    rw [e]; exact h.2 X x

end Concrete
end RankTwoForms.Lift.Near
