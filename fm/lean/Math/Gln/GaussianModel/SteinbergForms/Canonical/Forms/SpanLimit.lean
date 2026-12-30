import Gln.GaussianModel.SteinbergForms.Canonical.Forms.RationalSequences

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Topology
open GaussianFoundations.Laurent (Lies lies_pi)
open SteinbergRankThree (Bop)

set_option linter.unusedSectionVars false

variable {m : ℕ} [NeZero m] {ε a a' b : ℝ} {w W : Width} {t : ℕ → ℝ} {N : ℕ}

namespace ChartWithDepth
variable {τ} (C : ChartWithDepth m τ)

abbrev joint (f r : C.Fn) : ℝ := C.gauss.len (fun _ => 0) (.of fun i (_ : Unit) => ![f, r] i)

theorem joint_le (y f r u : C.Fn) : C.joint (y * f * u) (r * u) ≤ C.joint f r := Len.le _ (.diagonal ![y, 1]) (.of fun _ _ => u) (by tauto) <| Matrix.ext fun i _ => by
  rw [Matrix.diagonal_mul]; fin_cases i <;> simp [Matrix.mul_apply, mul_assoc]

theorem joint_smul (g : Laurent.Sym) (f r) : C.joint (g • f) (g • r) = C.joint f r :=
  Eq.trans (Len.reindex _ (.refl _) (.refl _) (by simp)) (C.gauss_smul g (fun _ => 0) (.of fun i (_ : Unit) => ![f, r] i))

theorem eventually_close (F u x : C.seq) (l : C.joint (C.cls F * C.cls u) (C.cls x) < C.norm (C.cls x) + a) :
    ∀ᶠ k in 𝒰, C.length C.θ !![F.1 k * u.1 k; x.1 k] ≤ C.size C.θ (x.1 k) + a * C.θ := by
  refine ((C.tendsto_gauss !![F * u; x]).eventually_lt ((C.tendsto_norm x).add_const (a * C.θ)) ?_).mono fun k l => ?_
  · rw [← add_mul]; exact mul_lt_mul_of_pos_right (l.trans_le' (Len.sub _ id 0 (by simp))) C.pos
  convert l.le using 2; ext1 i j; fin_cases i <;> simp

@[simp] theorem size_one : C.size C.θ 1 = C.θ := by simpa using C.tendsto_norm 1

theorem length_zero {f u x : C.Fun} (h : f = 0) (k : x = 0) : C.length C.θ !![f * u; x] ≤ C.size C.θ x + 0 * C.θ := by
  subst h k
  let := C.datum
  rw [show !![_; _] = (0 : Matrix _ _ C.Fun) by ext1 i; fin_cases i <;> simp]
  simp [Chart.length, Chart.size, Filling.lenIn, show Bop.toMap (0 : Matrix (Fin 2) (Fin 1) (Bop C.K)) = 0 by ext; simp [Bop.toMap_apply]]

theorem exists_sections (z : Tendsto t 𝒰 (𝓝 0)) (nef : 0 ≤ w) (Q : C.seq) (H : Fin N → C.seq) (s c : ℕ → Fin N → C.Fun)
    (h : ∀ k i, C.Narrow C.θ (t k) (c k i) ∧ C.IsForm (w + dg ε) (s k i) ∧ C.size C.θ (s k i - Q.1 k * (H i).1 k * c k i) ≤ t k) :
    ∃ x : Fin N → C.Form, (∀ i, x i ∈ form (w + dg ε) ∧ x i = C.cls Q * C.cls (H i)) ∧ ∀ (r : C.bounded) a, (∀ᶠ k in 𝒰, ∃ v, C.IsForm v (r.1 k) ∧
      C.θ * (∏ k, w k) ^ m ≤ C.image C.θ w (w + v) !![(r.1 k).1] + C.image C.θ (dg ε) (w + dg (2 * ε)) (.of fun _ : Unit => s k) + a * C.θ) →
        vol m w - (C.boundedLen.row w fun _ : Unit => r) - a ≤ C.formLen.row (dg ε) x := by
  let S i : C.bounded := ⟨fun k => ⟨s k i, w + dg ε, (h k i).2.1.1⟩, w + dg ε, fun _ d => .of_forall fun k => C.integral_mono (le_add_of_nonneg_right fun _ => d.le) (h k i).2.1.1⟩
  have ws i : S i ∈ form (w + dg ε) := fun _ d => .of_forall fun k => C.integral_mono (le_add_of_nonneg_right fun _ => d.le) (h k i).2.1.1
  have wc i δ (d : δ > 0) : ∀ᶠ k in 𝒰, c k i ∈ C.integral (0 + dg δ) := (z.eventually_le_const d).mono fun k l => C.integral_mono (a := dg (t k)) (by widths) (h k i).1.1.1
  let D i : C.bounded := ⟨fun k => ⟨c k i, dg (t k), (h k i).1.1.1⟩, 0, wc i⟩
  have den i : D i ∈ C.ore.den := ⟨wc i, C.unit_of (f := C.toSeq (D i)) z fun k => (h k i).1.2⟩
  have eq i : C.cls Q * C.cls (H i) * C.toFn (D i) = C.toFn (S i) := by
    rw [toFn, RingHom.comp_apply, ← C.cls.map_mul, ← C.cls.map_mul]
    exact (C.eq_of (f := C.toSeq (S i)) z (.of_forall fun k => by rw [Subring.coe_mul, Subring.coe_mul, Pi.mul_apply, Pi.mul_apply]; exact (h k i).2.2)).symm
  have frac i : C.ore.Frac (w + dg ε) (C.cls Q * C.cls (H i)) := ⟨D i, den i, S i, ws i, eq i⟩
  refine ⟨fun i => ⟨_, _, frac i⟩, fun i => ⟨frac i, rfl⟩, fun r a test => le_trans (b := C.boundedLen.row (dg ε) S) ?_ ?_⟩
  · refine le_of_tendsto_of_tendsto (((C.tendsto_len ..).const_sub _).sub_const _) (C.tendsto_len ..) (test.mono fun k ⟨v, f, l⟩ => le_of_mul_le_mul_left ?_ C.pos)
    have i := C.image_eq (f := !![r.1 k]) (v := w) (w := v) (by simpa) le_rfl
    have j := C.image_eq (f := .of fun (_ : Unit) i => (S i).1 k) (v := dg ε) (w := w + dg ε) (u := w + dg (2 * ε)) fun _ i => (h k i).2.1
    rw [show !![r.1 k].map Subtype.val = !![(r.1 k).1] by ext1; simp,
      Len.reindex _ (f := .of fun _ _ : Unit => r.1 k) (g := !![r.1 k]) (v := fun _ => w) (.ofUnique ..) (.ofUnique ..) (by simp)] at i
    dsimp only; rw [vol_eq nef, mul_sub, mul_sub, sub_le_iff_le_add, sub_le_iff_le_add', ← add_assoc, mul_comm _ a]
    exact l.trans_eq congr($i + $j + _)
  · refine (C.formLen_map ..).ge.trans (C.formLen.le 1 (.diagonal fun i => C.ore.map (D i)) (fun i _ => ?_) ?_)
    · rw [Matrix.diagonal_apply, sub_self]; split; exacts [Ore.Frac.of (den i).1, zero_mem _]
    · rw [Matrix.one_mul]; ext _ i; rw [Matrix.mul_diagonal]; exact eq i

end ChartWithDepth

namespace Setting
variable {ι : Type} [Fintype ι] [Nonempty ι] {X : Setting m ι}

theorem reaches {q F : ℕ → Tuple X.C} {f : X.near} {U : (R X.A)ˣ} (z : Tendsto t 𝒰 (𝓝 0)) (nef : 0 ≤ w) (h : ∀ k, X.Q.Reaches X.θ (t k) ε w N (q k) (F k) a a')
    (e : F =ᶠ[𝒰] f.1) (hq : ∀ p, (q · p) ∈ (X.slab p).seq) (hU : ∀ p, U.1 p = ChartWithDepth.cls _ ⟨_, hq p⟩) (u r : ∀ p, (X.slab p).bounded)
    (test : ∀ p, ∀ᶠ k in 𝒰, ((X.C p).IsForm (dg a') ((u p).1 k) ∧ X.θ - a' * X.θ ≤ (X.C p).size X.θ ((u p).1 k)) ∧ Lies (X.C p).sitesᶜ ((r p).1 k) ∧
      (X.C p).length X.θ !![F k p * (u p).1 k; (r p).1 k] ≤ (X.C p).size X.θ ((r p).1 k) + a' * X.θ) :
    ∃ s : Fin N → X.A, (∀ i, s i ∈ sec U (w + dg ε)) ∧ ∀ p, (X.slab p).gauss.row 0 (fun i => (X.toFn f * (U⁻¹.1 * emb (s i))) p) ≤ a ∧
      vol m w - ((X.slab p).boundedLen.row w fun _ : Unit => r p) - a ≤ (lenAt _ p).row (dg ε) s := by
  choose h s c near forms kills spans using h
  let H i : X.near := ⟨(h · i), X.near_of z (near · i)⟩
  choose x hx l using fun p => (X.slab p).exists_sections (ε := ε) z nef ⟨_, hq p⟩ (X.toSeq p <| H ·) (s · · p) (c · · p) (forms · p)
  have cancel i : U⁻¹.1 * emb (A := X.A) (x · i) = X.toFn (H i) := U.inv_mul_eq_iff_eq_mul.2 (funext fun p => (hx p i).2.trans congr($(hU p) * X.toFn (H i) p).symm)
  refine ⟨fun i p => x p i, fun i => ⟨⟨H i, (cancel i).symm.trans (mul_one _).symm⟩, (hx · i |>.1)⟩, fun p => ⟨le_of_mul_le_mul_right ?_ X.pos,
    l p _ a ((test p).mono fun k ⟨n, o, l⟩ => have f := (X.slab p).isForm ((r p).1 k).2.choose_spec o; ⟨_, f, spans k p _ _ _ n f l⟩)⟩⟩
  simp only [cancel]
  refine le_of_tendsto ((X.slab p).tendsto_gauss (.of fun (_ : Unit) i => X.toSeq p f * X.toSeq p (H i))) (e.mono fun k e => (kills k p).trans' ?_)
  rw [e]; rfl

def Fits (w : Width) (a ε : ℝ) (f : R X.A) (r : X.A) : Prop := ∀ S : Set Site, S.Countable → ∃ q : (R X.A)ˣ, Lies Sᶜ q ∧ Gives q (w + dg ε) (dg ε) (vol m w - ε) ∧
  ∃ (N : ℕ) (s : Fin N → X.A), (∀ i, s i ∈ sec q (w + dg ε)) ∧
    ∀ p, (X.slab p).gauss.row 0 (f p * s · p) ≤ a ∧ vol m w - (ℓ.row w fun _ : Unit => r p) - a ≤ ℓ.row (dg ε) (s · p)

set_option maxHeartbeats 600000 in
theorem fits_off {r : X.A} {f : X.near} {u x : ∀ p, (X.slab p).bounded} (nef : 0 ≤ w) (span : X.Q.SpansAt X.θ w a a') (z : 0 < ε) (low : ∀ᶠ k in 𝒰, (f.1 k).Above 0)
    (narrow : ∀ p, ∀ᶠ k in 𝒰, (u p).1 k ∈ form (dg a') ∧ X.θ - a' * X.θ ≤ (X.C p).size X.θ ((u p).1 k))
    (close : ∀ p, (X.slab p).joint (X.toFn f p * ChartWithDepth.toFn _ (u p)) (ChartWithDepth.toFn _ (x p)) < ChartWithDepth.norm _ (ChartWithDepth.toFn _ (x p)) + a')
    (same : ∀ p, (ℓ.row w fun _ : Unit => r p) = (X.slab p).boundedLen.row w fun _ : Unit => x p)
    (off : ∀ p k, Lies (X.C p).sitesᶜ (f.1 k, (u p).1 k, (x p).1 k)) : Fits w a ε (X.toFn f) r := fun S c => by
  simp only [Laurent.lies_prod] at off
  obtain ⟨δ, ⟨N, span⟩, d, lt⟩ := (span.and_eventually (Ioo_mem_nhdsGT z)).exists
  obtain ⟨T, -, cT, on⟩ := f.2.1.exists_countable
  obtain ⟨t, j, t0, e, h⟩ := exists_errors (P := fun η k => ∃ q : Tuple X.C, q.Above (-η) ∧ q.HasValuesOnCountablePart (T ∪ S)ᶜ ∧
      (∀ p, X.θ - η ≤ (X.C p).size X.θ (q p)) ∧ X.Q.Reaches X.θ η δ w N q (f.1 k) a a' ∧ X.Q.Reaches X.θ η δ w N q 0 δ 0) <| span.mp <| Lim.pos fun η n ⟨η', p, h⟩ => by
    filter_upwards [low, f.2.2 η' p] with k a b using h _ _ (cT.union c) b.1 a (X.lies_tuple.1 ((on.apply k).mono (by simp))) fun p => X.lies_tuple.1 (off p k).1
  choose _ q above far full h₁ h₂ using h
  replace far p : Lies (T ∪ S)ᶜ (q · p) := lies_pi.2 fun k => (X.lies_tuple.2 (far k)).of fun _ e => congrFun e p
  have hq p : (q · p) ∈ (X.slab p).seq := ⟨(far p).mono (by simp), fun _ z =>
    eventually_curry_iff.2 ((t0.eventually_le_const z).mono fun k _ => .of_forall fun y => Low.mono ⟨above k p y⟩)⟩
  obtain ⟨U, hU⟩ : IsUnit (M := R X.A) fun p => ChartWithDepth.cls _ ⟨_, hq p⟩ := Pi.isUnit_iff.2 fun p => ChartWithDepth.unit_of _ (f := ⟨_, hq p⟩) t0 (full · p)
  have lies : Lies (T ∪ S)ᶜ U.1 := hU ▸ lies_all fun p => ChartWithDepth.lies_cls _ (f := ⟨_, hq p⟩) (far p)
  obtain ⟨s, hs, l⟩ := reaches (f := f) t0 nef h₁ (e.mono fun _ => congrArg _) hq (congrFun hU) u x fun o =>
    (e.and ((narrow o).and ((X.slab o).eventually_close (X.toSeq o f) (ChartWithDepth.toSeq _ (u o)) (ChartWithDepth.toSeq _ (x o)) (close o)))).mono fun k ⟨e, n, l⟩ =>
      ⟨n.imp_left (ChartWithDepth.isForm _ · (off o k).2.1), (off o k).2.2, by rwa [e]⟩
  obtain ⟨s', hs', l'⟩ := reaches (f := 0) t0 nef h₂ .rfl hq (congrFun hU) (fun _ => 1) (fun _ => 0) fun o => .of_forall fun k =>
    ⟨⟨(X.slab o).isForm (f := 1) Filtered.one_mem (.of_fixed smul_one), le_trans (by simp) (X.slab o).size_one.ge⟩, .of_fixed smul_zero, (X.slab o).length_zero (by rfl) (by rfl)⟩
  replace l' : vol m w - ε ≤ ℓ.row (dg δ) s' := Finset.le_expect Finset.univ_nonempty fun o _ => (l' o).2.trans' (by erw [Len.row, Len.zero]; linarith)
  have comm := commute_of (A := R X.A) (x := X.toFn f) ((lies_sub.1 on).of fun _ e => congrArg X.toFn e) (lies.mono (by simp))
  refine ⟨U, (lies_val _).1 (lies.mono (by simp)), reach_zero.1 ((reach_zero.2 ⟨_, _, s', hs', l'⟩).mono le_rfl), N, s, fun i => ⟨(hs i).1, widen (hs i).2⟩,
    fun p => ⟨(l p).1.trans' (Len.le_left _ (.of fun _ _ => U.1 p) ?_), same p ▸ (l p).2.trans (Len.row_mono _ (s · p))⟩⟩
  ext _ i; rw [Matrix.mul_apply, Fintype.sum_unique]
  exact (congrFun ((comm.left_comm _).symm.trans (congrArg _ (U.mul_inv_cancel_left (emb (s i))))) p :)

theorem fits {u r : X.A} {f : X.near} {δ} (nef : 0 ≤ w) (span : X.Q.SpansAt X.θ w a a') (z : 0 < ε) (hu : u ∈ form (dg δ)) (lt : δ < a') (full : ∀ p, 1 - a' < γ (u p))
    (close : ∀ p, (X.slab p).joint (X.toFn f p * u p) (r p) < γ (r p) + a') : Fits w a ε (X.toFn f) r := fun S countable => by
  obtain ⟨y, unit, low⟩ := X.exists_integral f
  obtain ⟨W, hr⟩ := Filtered.exists_form r
  choose c den x mem eq using fun p => (X.slab p).ore.clear (w := (cond · (dg δ) W)) (x := fun b => (cond b u r p).1) (Bool.rec (hr p) (hu p))
  obtain ⟨g, -, off⟩ := (Lies.of_fixed (x := ()) fun _ => rfl).exists_copy (Set.countable_iUnion fun p => let := (X.C p).datum; (X.C p).Y.countable)
    (Laurent.lies_prod.2 ⟨(y * f).2.1, Laurent.Nominal.lies fun k b p => (x p b).1 k⟩)
  have norm p x : (X.slab p).norm (g • x) = ChartWithDepth.norm _ x := ChartWithDepth.gauss_smul _ g _ (.of fun _ _ => x)
  have size p b : ChartWithDepth.norm _ (ChartWithDepth.toFn _ (g • x p b)) = γ (cond b u r p) := by rw [ChartWithDepth.toFn_smul, norm]; exact eq p b ▸ ChartWithDepth.norm_unit _ _ (den p).2
  have val p : X.toFn (g • (y * f)) p = g • (X.toFn y p * X.toFn f p) := rfl
  obtain ⟨q, o, gives, N, s, hs, l⟩ := fits_off (r := r) (f := g • (y * f)) (u := (g • x · true)) (x := (g • x · false)) nef span z
    (low.mono fun _ h p y => ((Low.perm ⟨h p y⟩ g).1 :))
    (fun p => ((ChartWithDepth.smul_bounded _ g (mem p true) _ (sub_pos.2 lt)).mono fun _ h => widen (w := dg δ + dg (a' - δ)) (w' := dg a') h).and <| (ChartWithDepth.tendsto_norm _ (ChartWithDepth.toSeq _ (g • x p true))).eventually_const_le <|
      one_sub_mul a' X.θ ▸ mul_lt_mul_of_pos_right ((full p).trans_eq (size p true).symm) X.pos)
    (fun p => by
      rw [size, val, ChartWithDepth.toFn_smul, ChartWithDepth.toFn_smul, ← smul_mul', ChartWithDepth.joint_smul]
      exact eq p true ▸ eq p false ▸ (close p).trans_le' (by simpa only [mul_assoc] using! ChartWithDepth.joint_le _ (X.toFn y p) (X.toFn f p * u p) (r p) (ChartWithDepth.toFn _ (c p))))
    (fun p => (row_smul g w fun _ => r p).symm.trans <| ChartWithDepth.formLen_eq _ _ (ChartWithDepth.smul_den _ g (den p)) fun _ _ => (smul_mul' g (r p).1 _).symm.trans congr(g • $(eq p false)))
    (fun p k => (off.mono (Set.compl_subset_compl.2 (Set.subset_iUnion _ p))).of fun _ e => congrArg (fun z => (z.1 k, z.2 k true p, z.2 k false p)) e) _ (countable.image g)
  refine ⟨_, (o.image g⁻¹).mono (by simp +contextual [Set.subset_def]), gives.smul g⁻¹, N, g⁻¹ • s, (smul_sec _ <| hs ·), fun p =>
    ⟨(ChartWithDepth.gauss_smul _ g ..).ge.trans ((l p).1.trans' (Len.le_left _ (.of fun _ _ => g • (unit p).unit⁻¹.1) ?_)), (l p).2.trans (row_smul g⁻¹ _ (s · p)).ge⟩⟩
  ext; simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, val, ← mul_assoc, ← smul_mul', IsUnit.val_inv_mul]; simp

instance : Spanning X.A := .mk fun {r q w} ⟨f, e⟩ p => by
  obtain ⟨W, hr⟩ := Filtered.exists_form r
  refine ⟨W + (w + dg 1), fun ε z S c => ?_⟩
  obtain ⟨a, pos, span⟩ := X.spans w p ε z.1
  replace e p : X.toFn f p = q⁻¹.1 p * r p := (congrFun e p).trans (mul_one _)
  obtain ⟨n, o, gives, N, s, hs, l⟩ := fits (u := 1) (r := r) (f := f) (p · |>.le) (span _ X.τ.2) z.1 Filtered.one_mem pos (by simpa)
    (fun p => lt_add_of_le_of_pos (Len.le_left _ (.of fun i _ => ![q⁻¹.1 p, 1] i) (by ext i; fin_cases i <;> simp [Matrix.mul_apply, e])) pos) S c
  have i := Finset.expect_le_expect (s := .univ) fun o _ => (l o).2
  simp only [Finset.expect_sub_distrib, Fintype.expect_const] at i
  refine ⟨n, o, ⟨_, inferInstance, s, hs, i, fun v => Finset.expect_le Finset.univ_nonempty fun p _ =>
    ((X.slab p).formLen_le v (w := W + (w + dg 1)) fun _ i => mul_form hr (hs i).2 (by have := z.2; widths) p).trans ?_⟩, gives⟩
  rw [mul_comm]; refine mul_le_mul_of_nonneg_right ((l p).1.trans' (Len.le_left _ (.of fun _ _ => q.1 p) ?_)) (vol_nonneg ..)
  ext; simp [Matrix.mul_apply, e, ← mul_assoc, show q.1 p * q⁻¹.1 p = 1 from congrFun q.mul_inv p]; rfl

end Setting
end SteinbergForms.Canonical.Forms
