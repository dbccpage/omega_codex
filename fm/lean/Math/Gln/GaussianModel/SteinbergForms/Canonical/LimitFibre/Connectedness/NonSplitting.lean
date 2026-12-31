import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.CommonMarkedRing
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.DiagonalLimits

noncomputable section
namespace SteinbergForms.Canonical.Sequence.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filter Topology Canonical.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n]

def _root_.SteinbergForms.Filling.Fibre.Joined {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) (Z : Y.Pt → Bool) (E : Divisor n) (κ M : ℝ) : Prop :=
  ∃ s ∈ Y.forms E, (∀ᶠ y in Y.gauss.mean.ae, Deep (if Z y = true then 1 * M else 0) (s y)) ∧ ∀ θ > 0, ∀ F, Y.Integral (.std n fun _ => θ * κ) F →
    (∀ᶠ y in Y.gauss.mean.ae, Deep (θ * M) (s y * F y)) → ∀ᶠ y in Y.gauss.mean.ae, Deep (θ / 4 * M) (F y)

omit [NeZero n] in
private theorem off {X : Type} {K : Lin} [Tensor K] [ValuedField K] (f : X → Bop K) : Off ∅ f := fun _ => (Bop.exists_on _).choose_spec.2.mono (by simp)

theorem lenIn_add_le {K : Lin} [Tensor K] [ValuedField K] {a b : Bop K} {M θ : ℝ} (m : 0 < M) (pθ : 0 < θ) (da : a.lattice ≤ ball 0) (db : b.lattice ≤ ball 0)
    (k : (Bop.val a).act b.lattice ≤ ball (θ / 4 * M)) : lenIn 0 (θ / 4 * M) a + lenIn 0 (θ * M) b ≤ θ * M := by
  have deep : (Bop.val a).act (ball (θ * M)) ≤ ball (θ * M) := by
    have := (twist (θ * M)).mono da; rwa [Bop.lattice, ← act_twist, twist_ball, add_zero] at this
  have le : (Bop.val a).act (b.lattice ⊔ ball (θ * M)) ≤ ball (θ / 4 * M) := by
    rw [act_sup]; exact sup_le k (deep.trans (ball_le_ball (by nlinarith only [m, pθ])))
  have w : (ball 0 : K.Mod Unit) ≲ b.lattice ⊔ ball (θ * M) := by within
  have x := (len_mono_right ((Bop.val a).act (ball 0)) le (w.act _)).trans (len_act_le _ _ _ w)
  have z := len_eq_of_le_left db (ball (θ * M))
  rw [FilledFibreForms.lenIn_eq da, FilledFibreForms.lenIn_eq db]
  refine (add_le_add x le_rfl).trans (z.ge.trans ?_); simp [len_ball_ball, (mul_pos pθ m).le]

theorem length_le_of_joined {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {E G s a} {M θ w : ℝ} (m : 0 < M) (pθ : 0 < θ) (pw' : 0 < w) (mem : s ∈ Y.forms E) (ma : a ∈ Y.forms G)
    (ds : ∀ᶠ y in Y.gauss.mean.ae, Deep 0 (s y)) (da : ∀ᶠ y in Y.gauss.mean.ae, Deep 0 (a y)) (narrow : ∀ k, Divisor.deg G k ≤ w / 2)
    (key : ∀ F, Y.Integral (.std n fun _ => w) F → (∀ᶠ y in Y.gauss.mean.ae, Deep (θ * M) (s y * F y)) → ∀ᶠ y in Y.gauss.mean.ae, Deep (θ / 4 * M) (F y)) :
    Y.gauss.length 0 (θ / 4 * M) a ≤ (E + G + .std n fun _ => w / 2).volume / (Divisor.std n fun _ => w / 2).volume * Y.gauss.length 0 (θ * M) (s * a) := by
  let W := Divisor.std n fun _ => w / 2
  have hW (x) : Y.gauss.height (.std n fun _ => x) = 0 := by simp only [Divisor.std_apply, map_sum, ← Finsupp.smul_single_one _ x, map_smul, Y.gauss_height]; simp
  have v : Y.gauss.Vanishes (E + G) (Y.gauss.height (E + G)) (s * a) :=
    (Y.gauss.vanishes_iff_ae (Y.mul_mem mem ma)).2 ((ds.and da).mono fun _ h => Bop.deep_iff.1 (h.1.mul h.2 (by simp)))
  obtain ⟨b, int, -, w, l⟩ := Y.gauss.exists_kernel_mod (θ := θ * M) (E := W) Set.countable_empty
    ((v.vanishes_power_mul (-Y.gauss.height (E + G))).mono (by linarith)).integral (off _) (fun _ => by simpa [W] using pw') (by positivity)
  have db : ∀ᶠ y in Y.gauss.mean.ae, Deep 0 (b y) := int.vanishes.ae.mono fun _ l => Bop.deep_iff.2 (by simpa [W, hW] using l)
  obtain ⟨c, mc, -, lat⟩ := Y.exists_monomial (D := W - G) (E := .std n (Divisor.deg (W - G))) (Divisor.std_nonneg fun k => by simpa [W] using narrow k) (by simp) Set.countable_empty
  obtain ⟨t, lat⟩ : ∃ t, ∀ᶠ y in Y.gauss.mean.ae, ((pw t * c : _ → Bop K) y).lattice = ball 0 := ⟨Y.gauss.height (W - G - .std n (Divisor.deg (W - G))), by
    filter_upwards [Y.gauss.ae_le lat, Y.gauss.height_eq (W - G - .std n (Divisor.deg (W - G)))] with y l e
    rw [← e]; simp [l, Frames.List.weight, Y.gauss_metric, -Divisor.deg_std]⟩
  have k := key (a * b * (pw t * c)) (Fibre.integral_iff.1 ((Y.gauss.vanishes_iff_ae (t := 0) (Y.mul_mem' (Y.mul_mem ma int.mem)
    (Y.mul_mem (Y.const_mem _) mc) (by rw [show _ + _ = W + W by abel, ← map_add]; congr 1; ext; simp))).2 (by
      filter_upwards [da, db, lat] with y a b c; exact Bop.deep_iff.1 ((a.mul b le_rfl).mul (Bop.deep_iff.2 c.le) (by simp [hW])))).integral) (by
      filter_upwards [w.ae, lat] with y w c
      rw [Pi.mul_apply, ← mul_assoc]; exact Deep.mul (Bop.deep_iff.2 (by simpa [mul_assoc, twist_le_iff, W, hW] using w : _ ≤ ball (θ * M))) (Bop.deep_iff.2 c.le) (add_zero _).ge)
  have : Y.gauss.length 0 (θ / 4 * M) (a) + Y.gauss.length 0 (θ * M) b ≤ θ * M := by
    simpa using! Y.gauss.mean.mono_ae (f := fun y => lenIn 0 (θ / 4 * M) (a y) + lenIn 0 (θ * M) (b y)) (g := fun _ => θ * M) (by
      filter_upwards [k, lat, da, db] with y k c da db
      rw [Bop.deep_iff] at k da db; rw [Pi.mul_apply, Bop.lattice_mul, c, ← Bop.lattice, Pi.mul_apply, Bop.lattice_mul] at k
      exact lenIn_add_le m pθ da db k)
  simp only [Frames.List.depth, Frames.List.length_power_mul, sub_self, hW, W, neg_zero, sub_zero, sub_neg_eq_add, sub_add_cancel] at l
  linarith

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} (L : 𝒴.Limit)
  {Z : ∀ i, (𝒴.Y i).Pt → Bool} {E : Divisor n} {θ κ : ℝ}

omit [NeZero n] in
theorem tendsto_length {a : 𝒴.Fun} {f} (h : ∀ᶠ x in L.gauss.mean.ae, Goes V (fun i => a i (L.pt x i)) (f x)) (s t : ℝ) :
    Tendsto (fun i => (𝒴.Y i).gauss.length (s * M i) (t * M i) (a i) / M i) 𝒰 (𝓝 (L.gauss.length s t f)) := by
  have := Sequence.tendsto_length (𝒴 := 𝒴) (a := a) (f := f ∘ L.pt.symm) (by rw [Sequence.mean, ← L.mean_eq, Weight.ae_map]; simpa using h) s t
  rw [Sequence.mean, ← L.mean_eq] at this; simpa using! this

theorem joined_of (h : ∀ i, (𝒴.Y i).Joined (Z i) E κ (M i)) (pκ : 0 < κ) (p : θ ∈ Set.Ioc 0 1) {e} (int : L.Integral (.std n fun _ => θ * κ / 4) e)
    (kills : ∀ σ : L.Pt → Bop V.K, (∀ᶠ x in L.gauss.mean.ae, Deep (if L.side Z x then 1 else 0) (σ x)) → L.gauss.length 0 θ (σ * e) = 0) :
    ∀ᶠ x in L.gauss.mean.ae, Deep (θ / 4) (e x) := by
  choose s mem deep key using h
  have pM := 𝒴.scaled.pos; have pθ := p.1
  obtain ⟨u, _, unit, -, -, -, -, H⟩ := L.fraction (f := fun _ : Unit => e) Set.countable_empty fun _ => ⟨int, off e⟩
  obtain ⟨a, reg, -, ga⟩ := H ()
  have rs : 𝒴.Regular E 0 s := .of_mem mem fun i => (deep i).mono fun _ h => h.mono (by split <;> simp [(pM i).le])
  obtain ⟨σ, -, -, gs⟩ := L.exists_form rs fun _ => off _
  obtain ⟨G, g, tG⟩ := reg.poles
  have zero := L.tendsto_length (a := s * a) (L.gauss.ae_le ((gs.and ga).mono fun _ h => h.1.mul h.2)) 0 θ
  rw [L.gauss.length_eq_of_lattice (b := σ * e) (unit.2.mono fun _ h => by rw [← mul_assoc, Bop.lattice_mul, h]; rfl),
    kills σ (Fibre.low_coe.1 (Lim.low (L := L) (fun i => Fibre.low_coe.2 (deep i)) ⟨s, σ, rfl, rfl, gs⟩))] at zero
  let W := Divisor.std n fun _ => θ * κ / 2
  have null : L.gauss.length 0 (θ / 4) (fun x => e x * u x) ≤ _ := le_of_tendsto_of_tendsto (L.tendsto_length (L.gauss.ae_le ga) 0 (θ / 4))
      (((tendsto_volume (G := (E + G · + W)) (E := E + .std n (fun _ => θ * κ / 4) + W) (by simpa only [map_add] using (tG.const_add _).add_const _)).div_const W.volume).mul zero) <| by
    filter_upwards [eventually_all.2 fun k => (tG.apply_nhds k).eventually_le_const (u := θ * κ / 2) (by rw [Divisor.deg_std]; linarith [mul_pos pθ pκ])] with i narrow
    simpa only [zero_mul, ← mul_div_assoc, Pi.mul_apply] using div_le_div_of_nonneg_right
      (length_le_of_joined (pM i) pθ (mul_pos pθ pκ) (mem i) (g i).2 (by simpa using rs.deep i) (by simpa using reg.deep i) narrow (key i θ pθ)) (pM i).le
  rw [mul_zero, L.gauss.length_eq_of_lattice (b := e) (unit.2.mono fun _ h => by rw [Bop.lattice_mul, h]; rfl)] at null
  simpa [Bop.deep_iff, L.height_eq] using (L.gauss.vanishes_of_depth (t := θ / 4) (Fibre.integral_iff.2 int) (by simpa [Frames.List.depth, L.height_eq] using null)).ae

theorem joined (h : ∀ i, (𝒴.Y i).Joined (Z i) E κ (M i)) (pκ : 0 < κ) (p : θ ∈ Set.Ioc 0 1) {e} (int : L.Integral (.std n fun _ => θ * κ / 4) e)
    (low : L.Low (if L.side Z · = false then θ else 0) e) : ∀ᶠ x in L.gauss.mean.ae, Deep (θ / 4) (e x) :=
  L.joined_of h pκ p int fun _ d => L.gauss.length_eq_zero (t := θ) ((d.and (Fibre.low_coe.1 low)).mono fun x h =>
    Bop.deep_iff.1 (Deep.mul h.1 h.2 (by cases L.side Z x <;> simp [p.2]))) _

theorem length_lt (h : ∀ i, (𝒴.Y i).Joined (Z i) E κ (M i)) (pκ : 0 < κ) (mass : 0 < L.gauss.mean.prob {x | L.side Z x}) {u : Bool → _}
    (int : ∀ p, L.Integral (.std n fun _ => κ / 4) (u p)) (low : ∀ p, L.Low (if L.side Z · = p then 1 else 0) (u p)) : L.gauss.length 0 1 (u true + u false) < 1 := by
  have := L.gauss.mean.mono_ae (f := fun x => lenIn 0 1 ((u true + u false) x) + if L.side Z x then 1 / 4 else 0) (g := fun _ => 1) <| by
    filter_upwards [L.joined h pκ ⟨one_pos, le_rfl⟩ (by simpa using int false) (low false), Fibre.low_coe.1 (low true)] with x a b
    have : Deep (if L.side Z x then 1 / 4 else 0) (u true x + u false x) := (Deep.mono b (by split <;> norm_num)).add (a.mono (by split <;> norm_num))
    grw [lenIn, Pi.add_apply, len_mono_left (inf_le_of_left_le (Bop.deep_iff.1 this)) _]; split <;> norm_num [len_ball_ball]
  simp [Weight.ite_const] at this; exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) this

end SteinbergForms.Canonical.Sequence.Limit
