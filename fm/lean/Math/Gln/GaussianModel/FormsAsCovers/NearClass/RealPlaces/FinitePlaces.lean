import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.FinitePlaces
import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.Node
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests

namespace FormsAsCovers.Near.Copy
open Grand Grand.Limit Filter Topology NumberField Tests Tests.Space
open FormsAsCovers.Graph (Pair IsDivisor IsGauss IsChains graph)
open FormsAsCovers.Tests.Flat (Label std frame seen)
open FormsAsCovers.Tests.Global (Charts space look columns)
open FormsAsCovers.Tube (view)
open MvPolynomial (X rename)
open scoped Matrix.Norms.Operator

section
variable {P Q Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {Z : Space Q} {e B D ξ η : P → ℝ}

theorem op_eq_of_part (π : Patch Y k Λ) (w : Weight Λ) (de : e ∈ Y.Div) (pe : 0 ≤ e) (le : e ≤ π.e) (dB : B ∈ Y.Div) (dD : D ∈ Y.Div) (pD : 0 ≤ D) (low : D ≤ B)
    (h : Hyperplanes (Cross.clip π de pe) ξ η) (cover : ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → 0 ≤ π.main p ∧ (B p ≤ e p ∨ B p ≤ π.main p)) :
    ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn B) a χ → π.IsFar T w B χ t →
      ∀ M, T.LiesOn B M → T.op (X (weigh π.label w (D ⊓ e)) * theta k ξ η) χ M = T.op (X D) t M := by
  have eq : (Cross.clip π de pe).e = e := inf_eq_right.2 le
  have sum p (q : 0 < π.e p) (ne : w (π.label p) ≠ 0) : B p ≤ e p + π.main p := by have := cover p q ne; have a : 0 ≤ e p := pe p; clear * - this a; grind
  filter_upwards [h.op_eq (w := w) (c := 1) ⟨dB, pD.trans low, one_pos, fun p q ne => by rw [eq, one_mul]; exact sum p (lt_min_iff.1 q).1 ne⟩ dD (inf_div dD de)
      (.of_le (le_inf pD pe) (inf_le_right.trans eq.ge)) fun p q ne => by
        have := cover p (lt_min_iff.1 q).1 ne; have a : D p ≤ B p ∧ 0 ≤ e p := ⟨low p, pe p⟩
        show |D p - min (D p) (e p)| ≤ 1 * π.main p
        clear * - this a; grind,
    π.vanishes (w := w) dB (sub_mem dB de) zero_le_one fun p _ q ne => by dsimp; linarith [sum p q ne],
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_null (null_mono (D' := B ⊓ (Cross.clip π de pe).piece i j) (Cross.clip_piece_le_and_form_sub_mem_null π de pe w i j).2
      fun _ _ => min_le_right ..) (inf_div dB (Patch.piece_div _ i j)),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_inf dB ((Cross.clip π de pe).piece_div i j)] with T main zero null inf a χ t test far
  refine main a χ t test ⟨far.additive, fun {i j M} x y => ?_, 1, fun M on => ?_⟩
  · have := null i j (test.mono fun _ m => m.mono fun _ _ => min_le_left ..) (inf i j M x y)
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero] at this
    exact (far.cycle x (y.mono (Cross.clip_piece_le_and_form_sub_mem_null π de pe w i j).1)).trans this
  rw [eq, Nat.cast_one, one_smul] at on
  exact zero a χ t (test.mono fun _ m => m.mono fun _ _ => min_le_left ..) far M (on.mono fun p _ => sub_le_self _ (pe p)) on

theorem thom_eq {z ξ η : Q → ℝ} {Θ} (thom : IsThom Z k z ξ η Θ) {φ : P → Q} (off : ∀ p, z (φ p) = 0) :
    Y.toChow B (rename (· ∘ φ) Θ) = Y.toChow B (theta k (ξ ∘ φ) (η ∘ φ)) := by
  obtain ⟨γ, mem, -, rfl⟩ := thom
  have green : γ ∈ (Y.null B).comap (rename fun v : Z.Div => v.1 ∘ φ) := Ideal.span_le.2 (by
    rintro _ ⟨v, ⟨c, l⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, MvPolynomial.rename_X, show v.1 ∘ φ = 0 from funext fun p => by simpa [off] using l (φ p)]
    exact cls_eq_zero.1 Space.cls_zero) mem
  rw [map_add, map_add, MvPolynomial.rename_rename]
  exact (add_eq_left.2 (Space.mem_null.1 green)).trans (by simp [theta, geom])

end

variable {n N : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] [NeZero n] [NeZero N] {pr : P → Pair n} {S : Set P}

set_option maxHeartbeats 800000 in
theorem cycle_eq (K : Charts S (fun p => (pr p).chain) (fun p => graph (pr p).det) N) (off : ∀ p ∈ S, (pr p).chain.z = 0) (V : IsChains fun p => (pr p).det)
    (trop : ∀ p ∈ S, Tube.Tropical (pr p).chain (graph (pr p).det)) {i C t l} (bases : IsBases i C t l) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {j d W D δ M} (A : Tubes j N d pr W D ε δ t l), IsDivisor W → IsQuarter pr N d M W → ∀ {Θ ξ η c},
      (∀ q : Many n P j, max |A.data.ξ q - ξ q| |A.data.η q - η q| ≤ c * (q.1.size ^ j * (pr q.2).chain.z)) →
      IsThom (whole _) (frank n) (fun q : Many n P j => q.1.size ^ j * (pr q.2).chain.z) ξ η Θ →
      ∀ (h : Unimodular n) (w : Weight (Label n)), (∀ y, w y ≠ 0 → n * dist y std ≤ min δ ε) →
      letI B : S → ℝ := fun p => max (W p) 0
      ∀ᶠ T in (space S).rich, ∀ a χ t, T.IsTest (T.LiesOn B) a χ → (K.patch h.1).IsFar T w B χ t → ∀ M, T.LiesOn B M →
        T.op (rename (· ∘ fun p : S => show Many n P j from (h, p.1)) (patchClass Θ (D ·.2) A.e A.data.g w)) χ M = T.op (X (fun p : S => D p)) t M := by
  have lim := (Units.continuous_val.tendsto _).comp (Flat.tendsto_frame (n := n))
  have unit : ∀ᶠ y in 𝓝 (std (n := n)), columns (frame y).1 = y :=
    ((Continuous.matrix_transpose (A := fun y : Label n => Matrix.of y) continuous_id).continuousAt.eventually
      (Units.isOpen.mem_nhds ⟨1, by rw [← Global.columns_one]; rfl⟩)).mono fun y ⟨g, e⟩ => by
        rw [show y = columns g.1 from congrArg columns e.symm, Global.frame_columns]
  filter_upwards [Flat.eventually_near (unit.and (((lim.sub_const 1).norm.eventually_le_const (u := K.δ) (by simpa using K.pos)).and
    ((((continuous_id.matrix_det.tendsto _).comp lim).log (by simp)).abs.eventually_le_const (u := 1 / 5) (by simp)))), self_mem_nhdsWithin]
    with ε near (pε : 0 < ε) j d W D δ M A dW under Θ ξ η c close thom h w supp
  let φ (p : S) : Many n P j := (h, p.1)
  have chart := K.isChart h.1
  have see (p : S) y : seen (view ((φ p).pair pr).chain 1) y = look (view (pr p).chain 1) (Global.move h.1 y) := by rw [Global.seen_eq, Many.view_eq, Global.look_look]; rfl
  have zp (p : S) M : (view ((φ p).pair pr).chain 1).zp M = (pr p).chain.zp M := by simp [Many.pair, Pair.move, φ]
  have z (p : S) : (view ((φ p).pair pr).chain 1).z = 0 := (Tube.view_z.trans (Chain.smul_z ..)).trans (off p p.2)
  have copy : IsCopy (space S) (whole _) ⟨φ, fun _ _ e => Subtype.ext (congrArg Prod.snd e)⟩ := fun u c => ⟨_, c.2 h, rfl⟩
  have de : A.e ∘ φ ∈ _ := copy.div A.data.tube.div.2
  have pe : 0 ≤ A.e ∘ φ := fun p => (le_min_iff.1 (A.data.tube.edge.nonneg (φ p))).1
  have core (p : S) (q : 0 < A.e (φ p)) : (K.patch h.1).label p = A.data.g (φ p) ∧ A.e (φ p) ≤ (K.patch h.1).e p := by
    have := A.data.labelled _ q
    generalize A.data.g (φ p) = y at this
    obtain ⟨-, d, s, acc, le⟩ | k := this
    swap; · exact absurd (z p) k.1.z_pos.ne'
    replace near := near (d.trans (half_le_self pε.le))
    rw [see] at s acc le; rw [zp, ← Tube.view_zParameter (h := 1)] at le
    obtain ⟨a, b⟩ := chart.core near.2.1 s acc (sub_pos.1 (q.trans_le le))
    exact ⟨by rw [← near.1, ← a, chart.frame (q.trans_le (le.trans b.ge))]; rfl, le.trans b.ge⟩
  have null {u v : Many n P j → ℝ} {a : S → ℝ} {T} (f : (whole _).FlatOn T fun q => u q - v q) (du : u ∈ (whole _).Div) (da : a ⊓ A.e ∘ φ ∈ (space S).Div) (pa : ∀ p, 0 ≤ a p)
      (e : ∀ p, 0 < A.e (φ p) → a p = min ((K.patch h.1).e p) (v (φ p)) ∧ (v (φ p) ≤ (K.patch h.1).e p → φ p ∈ T)) :
      X (u ∘ φ) - X (a ⊓ A.e ∘ φ) ∈ (space S).null ((K.patch h.1).e ⊓ A.e ∘ φ - a ⊓ A.e ∘ φ) := by
    replace du : u ∘ φ ∈ _ := copy.div du
    have on p (q : 0 < min ((K.patch h.1).e p) (A.e (φ p)) - min (a p) (A.e (φ p))) : φ p ∈ T ∧ min (a p) (A.e (φ p)) = v (φ p) := by
      have x := pa p; have y := e p; clear * - q x y; grind
    rw [Space.mem_null, map_sub, mk_X, mk_X, ← cls_sub du da]
    obtain ⟨⟨_, c, x⟩, _, c', y⟩ := f
    exact cls_flat ⟨⟨_, copy _ c, fun p m => (congrArg (u (φ p) - ·) (on p m).2).trans (x (on p m).1)⟩,
      _, copy _ c', fun p m => (congrArg (fun x => -(u (φ p) - x)) (on p m).2).trans (y (on p m).1)⟩ (sub_mem du da)
  have ages (p : S) (q : 0 < (K.patch h.1).e p) := bases.ages (pr p).fixed (h := Global.Frame.toGL (Global.move h.1 ((K.patch h.1).label p)))
    ((Global.frames n).mul_mem h.1.2 (chart.linear q)) (by rw [Global.view_toGL]; exact chart.stays q)
  simp only [Global.view_toGL] at ages
  have dB : (fun p : S => max (W p) 0) ∈ (space S).Div := Flat.mem_div_iff.2 ⟨_, dW.max .zero, fun _ => rfl⟩
  have main := op_eq_of_part (ξ := A.data.ξ ∘ φ) (η := A.data.η ∘ φ) (D := (fun p : S => D p)) (K.patch h.1) w de pe
    (fun p => (le_or_gt _ 0).elim (·.trans ((K.patch h.1).isLabel.nonneg p)) (core p · |>.2)) dB (copy.div A.data.tube.div.1)
    (fun p => A.data.tube.nonneg (φ p)) (fun p => A.data.tube.le (φ p))
    ⟨fun i => null (A.data.finite.left i) A.data.tube.edge.left.div (inf_div ((K.patch h.1).left.div i) de) ((K.patch h.1).left.nonneg i) fun p q =>
      have r := q.trans_le (core p q).2; ⟨by rw [see, ← (core p q).1, (ages p r i).1, chart.a r], fun _ => ⟨q, z p⟩⟩,
    fun i => null (A.data.finite.right i) A.data.tube.edge.right.div (inf_div ((K.patch h.1).right.div i) de) ((K.patch h.1).right.nonneg i) fun p q =>
      have r := q.trans_le (core p q).2; ⟨by rw [see, ← (core p q).1, (ages p r i).2, chart.b r], fun le => ⟨⟨q, z p⟩, le.trans (by
        rw [see, ← (core p q).1]; linarith [chart.le r, (view (pr p).chain 1).fibreWeight_nonneg N])⟩⟩⟩ fun p q ne => by
      obtain ⟨pos, main, -⟩ := K.band_eq_graph_mul₂ (ψ := 0) V trop q (by simp)
      obtain ⟨l₁, l₂⟩ := le_min_iff.1 ((supp _ ne).trans' (le_mul_of_one_le_left dist_nonneg (Nat.one_le_cast.2 NeZero.one_le)))
      have band := (under p).finite (le_of_eq_of_le (by rw [Charts.point, Global.spot_span, Global.move, Prod.fst_mul, Units.val_mul, Matrix.det_mul, abs_mul, h.2]; simp) (near l₂).2.2) pos.ne'
      obtain ⟨_, F, finds, e⟩ := A.finds
      have deep := finds.le_sharp (z p) l₁ (see p _ ▸ chart.stays q) (see p _ ▸ chart.accurate q)
      rw [see, zp, zp] at deep
      rw [off p p.2, Charts.point, Global.spot_span] at band
      have : 4 * W p ≤ max (F (φ p)) 0 + (K.patch h.1).main p := by linarith [chart.main q]
      rw [Function.comp, e, Infinity.Pole.cutOff, show (φ p).2 = p.1 from rfl]
      clear * - this main; grind
  have same : A.data.ξ ∘ φ = ξ ∘ φ ∧ A.data.η ∘ φ = η ∘ φ := by
    simp only [funext_iff, ← forall_and]; intro p; simpa [show (pr (φ p).2).chain.z = 0 from off p p.2, sub_eq_zero] using close (φ p)
  have weights : weigh A.data.g w ((D ·.2) ⊓ A.e) ∘ φ = weigh (K.patch h.1).label w ((fun p : S => D p) ⊓ A.e ∘ φ) := funext fun p => by
    obtain o | q := (show 0 ≤ A.e (φ p) from pe p).eq_or_lt'
    · simp [weigh, o, show (φ p).2 = p.1 from rfl, show 0 ≤ D p from A.data.tube.nonneg (φ p)]
    · rw [weigh, (core p q).1]; rfl
  filter_upwards [main, eventually_null (ζ := rename (· ∘ φ) (patchClass Θ (D ·.2) A.e A.data.g w) -
    X (weigh (K.patch h.1).label w ((fun p : S => D p) ⊓ A.e ∘ φ)) * theta (frank n) (A.data.ξ ∘ φ) (A.data.η ∘ φ)) (by
      rw [← toChow_eq, patchClass, map_mul, map_mul, map_mul, MvPolynomial.rename_X, weights, thom_eq thom (φ := φ) fun p => mul_eq_zero_of_right _ (off p p.2), same.1, same.2]) dB]
    with T main null a χ t test far M on
  have := null test on
  rwa [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, main a χ t test far M on] at this

end FormsAsCovers.Near.Copy
