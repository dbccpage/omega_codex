import Gln.GaussianModel.RankTwo.MainComponent.Basic.ConstantExponents
import Gln.GaussianModel.RankTwo.MainComponent.Local.HilbertFunction
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace RankTwoForms.Component.Surface.IsFrame
open GaussianFoundations GaussianFoundations.Galois Maass Lattices ValuedField Filter Topology MeasureTheory

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] [Maximum 𝓢 𝒰]
  {κ : I → ℝ} {N : Fam K P I} {Y Z J : I → K.Mod Unit} {m m' : Level} {a b c k t x : ℝ}

theorem _root_.RankTwoForms.Component.Surface.Even.share_sub_mono (e : 𝓢.Even N.familySample) (i : Z ≤ Y) (l : Y ≤ N.lat) (h : m ≤ m') :
    𝓢.share 𝒰 N Y m - 𝓢.share 𝒰 N Z m ≤ 𝓢.share 𝒰 N Y m' - 𝓢.share 𝒰 N Z m' := by
  have t (m) := (e.tendsto_share (𝒰 := 𝒰) l m).sub (e.tendsto_share (i.trans l) m)
  refine le_of_tendsto_of_tendsto' (t m) (t m') fun j => ?_
  have w (m : Level) := N.withinAll j (l j) fun z => m (𝓢.plane z)
  simp only [← sub_div, ← 𝓢.w.lenShare_quot (i j) _ (w _)]
  refine div_le_div_of_nonneg_right (𝓢.w.lenShare_mono (fun z => sup_le_sup_right ?_ _) le_rfl (w m').sup_left) (e.rank_pos j).le
  exact vanish_le_vanish (h (𝓢.plane z))

variable (h : 𝓢.IsFrame 𝒰 N.familySample κ a b)
include h

theorem deep_loss (y : 𝓢.Has 𝒰 N Y (m ⊓ k) k) (p : 0 ≤ k) :
    𝓢.dim 𝒰 κ N Y m k + a * b * ((∫ Λ, m Λ) - (∫ Λ, (m ⊓ k) Λ) - 𝓢.share 𝒰 N Y m) ≤ 𝓢.dim 𝒰 κ N N.lat m k - 𝓢.dim 𝒰 κ N N.lat (m ⊓ k) k := by
  have n := h.sized
  have j := n.has_largest m k
  have big := (n.has_largest (m ⊓ k) k).sup n.toEven y
  have l := sup_le y.le j.le
  let Z := N.lat ⊓ fun i => twist (-k) ((Y ⊔ n.largest m k) i)
  have d := n.dim_le_add_length (n.largest_le _ _) ((n.isLargest ..).ge big) m k
  rw [n.dim_largest inf_le_left le_rfl] at d
  have e : 𝓢.LengthLe 𝒰 κ N (n.largest (m ⊓ k) k ⊔ Y) (Y ⊔ n.largest m k) _ :=
    .of_tendsto n.toScaled (fun i => (n.within_largest m k i).mono (big.le i) le_sup_right) <| ((n.tendsto_dim big.le m k).sub (n.tendsto_dim y.le m k)).congr fun i => by
      simp only [Pi.sup_apply]
      rw [len_eq_of_le_left (Y := Y i) le_sup_right _ ((big.le i).trans_within (n.within_largest ..))]; simp [add_div]
  have z := h.flat.le_length (m := (m - k) ⊔ 0) (J := Z) le_sup_right inf_le_left <| ((e.twist (-k)).mono (Z := N.lat)
    (fun i => twist_le_iff.1 (le_sup_of_le_left (n.twist_le_largest p inf_le_right le_rfl i))) le_rfl).of_len_le fun i w => ⟨.inf .rfl w, (len_inf ..).le⟩
  have s := n.share_mono (𝒰 := 𝒰) (Y := fun i => twist k (Z i)) (fun i => twist_le_iff.2 inf_le_right) l (le_refl m)
  rw [share_twist inf_le_left, j.share_sup n.toEven y.le] at s
  rw [share_sup_zero inf_le_left, show (m - k) ⊔ 0 = m - m ⊓ k by ext; dsimp; grind, SimpleFunc.coe_sub, integral_sub' m.integrable (Level.integrable _)] at z
  linarith [mul_le_mul_of_nonneg_left s (mul_pos h.flat.fst_pos h.flat.snd_pos).le]

variable [OppositeSectionBounds 𝓢 𝒰]

theorem dim_sub_le_share_sub (y : 𝓢.Has 𝒰 N Y 0 k) (p : 0 ≤ k) (m₀ : 0 ≤ m) (l : m ≤ m') (c₀ : 0 ≤ c) (d : ∀ Λ, m Λ < m' Λ → density a b k (m' Λ) ≤ c) :
    𝓢.dim 𝒰 κ N Y m' k - 𝓢.dim 𝒰 κ N Y m k ≤ c * (𝓢.share 𝒰 N Y m' - 𝓢.share 𝒰 N Y m) := by
  have n := h.sized
  have z := (n.has_largest m k).of_le n.toEven (inf_le_right (a := Y))
  let f : Level := (m.pair m').map fun x => if x.1 < x.2 then x.2 else 0
  have o (Λ) : 0 ≤ m Λ ∧ m Λ ≤ m' Λ ∧ f Λ = if m Λ < m' Λ then m' Λ else 0 := ⟨m₀ Λ, l Λ, rfl⟩
  have e : f ⊔ m = m' := by ext Λ; have := o Λ; dsimp; grind
  have s := n.share_sub_mono (𝒰 := 𝒰) (inf_le_left (b := n.largest m k)) y.le l
  have := OppositeSectionBounds.dim_le (m := f) h z.snd p (fun Λ => by have := o Λ; dsimp; grind) c₀ fun Λ => by have := o Λ; have := d Λ; grind
  rw [← n.dim_of_has z, e, max_self] at this
  grw [n.dim_add (n.isLargest m k) y.le l le_rfl, add_sub_cancel_left, this, n.share_mono le_rfl z.le (le_sup_left.trans e.le)]
  gcongr; linarith [z.points]

variable [Exact 𝓢 𝒰] (small : k ≤ min a b)
include small

theorem shallow_loss (y : 𝓢.Has 𝒰 N Y 0 k) (m₀ : 0 ≤ m) (l : m ≤ m') (top : m' ≤ k) (d : ∀ Λ, m Λ < m' Λ → c ≤ density a b k (m Λ)) :
    𝓢.dim 𝒰 κ N Y m' k - 𝓢.dim 𝒰 κ N Y m k + c * ((∫ Λ, m' Λ) - (∫ Λ, m Λ) - (𝓢.share 𝒰 N Y m' - 𝓢.share 𝒰 N Y m)) ≤
      𝓢.dim 𝒰 κ N N.lat m' k - 𝓢.dim 𝒰 κ N N.lat m k := by
  have o (Λ) : 0 ≤ m Λ ∧ m Λ ≤ m' Λ ∧ m' Λ ≤ k := ⟨m₀ Λ, l Λ, top Λ⟩
  have p : 0 ≤ k := (m₀.trans l).trans top (1 : G)
  have mono := monotone_density a b k
  let f (t : ℝ) : Level := m ⊔ m' ⊓ t
  have val (t Λ) : f t Λ = max (m Λ) (min (m' Λ) t) := rfl
  let Φ (x : Level) := 𝓢.dim 𝒰 κ N Y x k + c * ((∫ Λ, x Λ) - 𝓢.share 𝒰 N Y x) - 𝓢.dim 𝒰 κ N N.lat x k
  suffices Φ (f k) ≤ Φ (f 0) by
    rw [show f k = m' by ext Λ; grind, show f 0 = m by ext Λ; grind] at this
    dsimp only [Φ] at this; linarith
  refine HarderNarasimhanLattice.le_of_increments (f := fun t => Φ (f t)) (m := density a b k) p fun s t _ i _ => ?_
  have le : f s ≤ f t := fun Λ => by grind
  obtain e | ⟨Λ, lt⟩ : f s = f t ∨ ∃ Λ, f s Λ < f t Λ := or_iff_not_imp_right.2 fun n => le.antisymm fun Λ => not_lt.1 fun l => n ⟨Λ, l⟩
  · rw [e, sub_self]; exact mul_nonneg (sub_nonneg.2 i) (sub_nonneg.2 (mono i))
  have c₁ : c ≤ density a b k t := (d Λ (by grind)).trans (mono (by grind))
  have up := h.dim_sub_le_share_sub (c := density a b k t) y p (m₀.trans le_sup_left) le (by unfold density; positivity) fun Λ _ => mono (by grind)
  have int (x : Level) := x.integrable_comp fun x => ∫ τ in x..k, density a b k τ
  have sub := integral_sub (f t).integrable (f s).integrable
  have down : density a b k s * ∫ Λ, f t Λ - f s Λ ≤ 𝓢.dim 𝒰 κ N N.lat (f t) k - 𝓢.dim 𝒰 κ N N.lat (f s) k := by
    rw [Exact.dim_eq h small (by grind), Exact.dim_eq h small (by grind), sub_sub_sub_cancel_left, ← integral_sub (int _) (int _), ← integral_const_mul]
    refine integral_mono (((f t).integrable.sub (f s).integrable).const_mul _) ((int _).sub (int _)) fun Λ => ?_
    obtain e | _ := (le Λ).eq_or_lt
    · simp [e]
    dsimp only
    grw [← intervalIntegral.integral_add_adjacent_intervals (a := f s Λ) (b := f t Λ) mono.intervalIntegrable mono.intervalIntegrable, add_sub_cancel_right,
      ← (integral_slice mono (le Λ)).1, mul_comm (_ - _)]
    exact mul_le_mul_of_nonneg_right (mono (by grind)) (by linarith)
  have share := h.sized.share_le_add (𝒰 := 𝒰) y.le (f t) (f s)
  simp only [max_eq_left (sub_nonneg.2 (le _))] at share
  have thin : ∫ Λ, f t Λ - f s Λ ≤ t - s := by
    simpa using integral_mono ((f t).integrable.sub (f s).integrable) (integrable_const (t - s)) fun Λ => by dsimp; grind
  have x := mul_le_mul_of_nonneg_right thin (sub_nonneg.2 (mono i))
  have y := mul_le_mul_of_nonneg_right share (sub_nonneg.2 c₁)
  rw [sub] at down x y
  dsimp only [Φ]; linarith

theorem loss (y : 𝓢.Has 𝒰 N Y m k) (m₀ : 0 ≤ m) (top : m ≤ k) (l : m ≤ m') (d : ∀ Λ, m Λ < m' Λ → c ≤ density a b k (m Λ)) :
    𝓢.dim 𝒰 κ N Y m' k + c * ((∫ Λ, m' Λ) - (∫ Λ, m Λ) - 𝓢.share 𝒰 N Y m') ≤ 𝓢.dim 𝒰 κ N N.lat m' k - 𝓢.dim 𝒰 κ N N.lat m k := by
  have n := h.sized
  obtain rfl | ⟨Λ, lt⟩ : m = m' ∨ ∃ Λ, m Λ < m' Λ := or_iff_not_imp_right.2 fun n => l.antisymm fun Λ => not_lt.1 fun l => n ⟨Λ, l⟩
  · simp [n.dim_eq_zero y, y.points]
  have c₁ : c ≤ a * b := by simpa [density, h.flat.fst_nonneg, h.flat.snd_nonneg] using (d Λ lt).trans (monotone_density a b k (top Λ))
  have z := (n.has_largest (m' ⊓ k) k).of_le n.toEven (inf_le_right (a := Y))
  have one := h.shallow_loss small y.snd m₀ (le_inf l top) inf_le_right fun Λ i => d Λ (i.trans_le inf_le_left)
  have two := h.deep_loss z (m₀.trans top Λ)
  have s := n.share_sub_mono (𝒰 := 𝒰) (inf_le_left (b := n.largest (m' ⊓ k) k)) y.le (inf_le_left (a := m') (b := k))
  have share := n.share_le_add (𝒰 := 𝒰) y.le m' (m' ⊓ k)
  simp only [max_eq_left (sub_nonneg.2 ((inf_le_left (a := m') (b := k)) _)), integral_sub m'.integrable (Level.integrable _)] at share
  rw [n.dim_eq_zero y, y.points] at one
  rw [z.points] at s
  linarith [n.dim_add (n.isLargest (m' ⊓ k) k) y.le inf_le_left le_rfl, mul_le_mul_of_nonneg_left s (mul_pos h.flat.fst_pos h.flat.snd_pos).le,
    mul_le_mul_of_nonneg_left share (sub_nonneg.2 c₁)]

variable (j : 𝓢.IsLargest 𝒰 κ N J m k) (m₀ : 0 ≤ m) (top : m ≤ k)
include j m₀ top

theorem le_colength (y : 𝓢.Has 𝒰 N Y m k) (e : 𝓢.LengthLe 𝒰 κ N J Y x) (l : m ≤ m') (d : ∀ Λ, m Λ < m' Λ → c ≤ density a b k (m Λ)) :
    c * ((∫ Λ, m' Λ) - (∫ Λ, m Λ) - 𝓢.share 𝒰 N Y m') ≤ x := by
  have := h.sized.dim_add j le_rfl l le_rfl
  rw [inf_of_le_right j.le] at this
  linarith [h.loss small y m₀ top l d, h.sized.dim_le_add_length y.le e m' k]

theorem share_largest (l : m ≤ m') : 𝓢.share 𝒰 N J m' = (∫ Λ, m' Λ) - ∫ Λ, m Λ := by
  have n := h.sized
  have lip {x y : Level} (l : x ≤ y) : 𝓢.share 𝒰 N J y ≤ 𝓢.share 𝒰 N J x + ((∫ Λ, y Λ) - ∫ Λ, x Λ) := by
    simpa only [max_eq_left (sub_nonneg.2 (l _)), integral_sub y.integrable x.integrable] using n.share_le_add j.le y x
  refine le_antisymm (by linarith [lip l, j.points]) (le_of_forall_pos_le_add fun δ p => ?_)
  let f : Level := m ⊔ (min δ k : ℝ)
  have i := j.inf n.toEven (n.isLargest (min δ k : ℝ) k)
  rw [max_self] at i
  have pos : 0 < density a b k (min δ k) := by
    have := h.flat.fst_pos; have := h.flat.snd_pos
    exact mul_pos (posPart_pos (by grind)) (posPart_pos (by grind))
  have := nonpos_of_mul_nonpos_right (h.le_colength (m := f) (m' := m' ⊔ f) small i (m₀.trans le_sup_left) (sup_le top fun _ => min_le_right ..) i.toHas
    (.of_le n.toScaled le_rfl) le_sup_right fun Λ _ => monotone_density a b k (le_max_right ..)) pos
  have near : (∫ Λ, f Λ) - ∫ Λ, m Λ ≤ δ := by
    simpa [integral_sub f.integrable m.integrable] using
      integral_mono (f.integrable.sub m.integrable) (integrable_const δ) fun Λ => by have : 0 ≤ m Λ := m₀ Λ; dsimp [f]; grind
  linarith [lip (le_sup_left (a := m') (b := f)), n.share_mono (𝒰 := 𝒰) (inf_le_left (b := n.largest (min δ k : ℝ) k)) j.le (le_refl (m' ⊔ f))]

end RankTwoForms.Component.Surface.IsFrame
