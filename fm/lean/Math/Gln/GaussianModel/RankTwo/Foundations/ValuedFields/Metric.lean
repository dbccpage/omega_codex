import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Length
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {T : Type*} {l : Filter T} {M N : K.Mod ι} {ε C : ℝ}

open Classical in
def extendedLength (Y Z : K.Mod ι) : ENNReal := if Y ≲ Z then .ofReal (len Y Z) else ⊤

theorem elen_le_add_of_len_le_add {Y Z : K.Mod κ} {U V : K.Mod μ} (h : M ≲ N → Y ≲ Z → U ≲ V ∧ len U V ≤ len M N + len Y Z) : extendedLength U V ≤ extendedLength M N + extendedLength Y Z := by
  by_cases a : M ≲ N <;> by_cases b : Y ≲ Z <;> simp only [extendedLength, a, b, if_true, if_false, add_top, top_add, le_top]
  rw [if_pos (h a b).1]; exact (ENNReal.ofReal_le_ofReal (h a b).2).trans ENNReal.ofReal_add_le

instance : EMetricSpace (K.Mod ι) where
  edist Y Z := extendedLength Y Z + extendedLength Z Y
  edist_self := by simp [extendedLength]
  edist_comm _ _ := add_comm ..
  edist_triangle X Y Z := by
    have h (X Z : K.Mod ι) : extendedLength X Z ≤ extendedLength X Y + extendedLength Y Z := elen_le_add_of_len_le_add fun a b => ⟨a.trans b, len_triangle X Y Z⟩
    exact (add_le_add (h X Z) (h Z X)).trans_eq (by ring)
  eq_of_edist_eq_zero {Y Z} e := by
    have h {Y Z : K.Mod ι} (e : extendedLength Y Z = 0) : Y ≤ Z := by
      by_cases w : Y ≲ Z <;> simp [extendedLength, w] at e
      exact le_of_len w e
    exact (h (add_eq_zero.1 e).1).antisymm (h (add_eq_zero.1 e).2)

theorem edist_eq_elen_add_elen (Y Z : K.Mod ι) : edist Y Z = extendedLength Y Z + extendedLength Z Y := rfl
theorem edist_eq_len (w : M ≲ N) (w' : N ≲ M) : edist M N = .ofReal (len M N + len N M) := by simp [edist_eq_elen_add_elen, extendedLength, w, w', ENNReal.ofReal_add]

theorem eventually_within (M : K.Mod ι) : ∀ᶠ Y in 𝓝 M, Y ≲ M ∧ M ≲ Y := by
  filter_upwards [(tendsto_iff_edist_tendsto_0.1 (tendsto_id (x := 𝓝 M))).eventually_lt_const ENNReal.zero_lt_top] with Y h
  constructor <;> by_contra n <;> simp [edist_eq_elen_add_elen, extendedLength, n] at h

theorem tendsto_iff_len {Y : T → K.Mod ι} (w : ∀ᶠ n in l, Y n ≲ M ∧ M ≲ Y n) :
    Tendsto Y l (𝓝 M) ↔ Tendsto (fun n => len (Y n) M + len M (Y n)) l (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0, tendsto_congr' (w.mono fun n w => edist_eq_len w.1 w.2), ← ENNReal.tendsto_toReal_iff (by simp) (by simp)]
  simp [add_nonneg]

theorem _root_.Filter.Tendsto.len {Y Z : T → K.Mod ι} (y : Tendsto Y l (𝓝 M)) (z : Tendsto Z l (𝓝 N)) (w : M ≲ N := by within) :
    Tendsto (fun n => len (Y n) (Z n)) l (𝓝 (len M N)) := by
  have a := y.eventually (eventually_within M)
  have b := z.eventually (eventually_within N)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ?_ (by simpa using ((tendsto_iff_len a).1 y).add ((tendsto_iff_len b).1 z)))
  filter_upwards [a, b] with n ⟨a, a'⟩ ⟨b, b'⟩
  have := len_triangle _ _ _ a (w.trans b'); have := len_triangle _ _ _ w b'
  have := len_triangle _ _ _ a' (a.trans w); have := len_triangle _ _ _ (a.trans (w.trans b')) b
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [len_nonneg (Y n) M, len_nonneg M (Y n), len_nonneg (Z n) N, len_nonneg N (Z n)]

theorem eventually_len_lt (M : K.Mod ι) (e : 0 < ε) : ∀ᶠ Y in 𝓝 M, len Y M < ε ∧ len M Y < ε :=
  ((tendsto_id.len tendsto_const_nhds (.refl M)).eventually_lt_const (by simpa)).and
    ((tendsto_const_nhds.len tendsto_id (.refl M)).eventually_lt_const (by simpa))

theorem continuous₂_of_len {F : K.Mod ι → K.Mod κ → K.Mod μ}
    (h : ∀ M N Y Z, M ≲ N → Y ≲ Z → F M Y ≲ F N Z ∧ len (F M Y) (F N Z) ≤ len M N + len Y Z) : Continuous fun p : _ × _ => F p.1 p.2 := by
  refine LipschitzWith.continuous (K := 2) fun p q => (add_le_add (elen_le_add_of_len_le_add (h _ _ _ _)) (elen_le_add_of_len_le_add (h _ _ _ _))).trans ?_
  rw [add_add_add_comm, ENNReal.coe_two, two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..)

theorem continuous_of_len {F : K.Mod ι → K.Mod κ} (h : ∀ Y Z, Y ≲ Z → F Y ≲ F Z ∧ len (F Y) (F Z) ≤ len Y Z) : Continuous F :=
  (continuous₂_of_len (F := fun Y (_ : K.Mod ι) => F Y) fun M N _ _ w _ => (h M N w).imp_right (·.trans (by simp))).comp (Continuous.prodMk_left ⊥)

theorem continuousOn_of_len {f : K.Mod ι → ℝ} {P : Set (K.Mod ι)} (C : ℝ)
    (h : ∀ Y ∈ P, ∀ Z ∈ P, Y ≲ Z → Z ≲ Y → f Y ≤ f Z + C * (len Y Z + len Z Y)) : ContinuousOn f P := fun M m => by
  have w : ∀ᶠ Y in 𝓝[P] M, _ := (eventually_within M).filter_mono nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ?_ (by simpa using ((tendsto_iff_len w).1 nhdsWithin_le_nhds).const_mul C))
  filter_upwards [w, eventually_mem_nhdsWithin] with Y w y
  exact abs_le.2 ⟨by linarith [h M m Y y w.2 w.1], by linarith [h Y y M m w.1 w.2]⟩

instance : TopologicalLattice (K.Mod ι) where
  continuous_inf := continuous₂_of_len fun _ _ _ _ a b => ⟨a.inf_inf b, len_inf_inf _ _ _ _ a b⟩
  continuous_sup := continuous₂_of_len fun _ _ _ _ a b => ⟨a.sup_sup b, len_sup_sup _ _ _ _ a b⟩

instance : OrderClosedTopology (K.Mod ι) := by
  refine ⟨IsSeqClosed.isClosed fun Y p h y => ?_⟩
  obtain ⟨n, a, b⟩ := ((y.fst_nhds.eventually (eventually_within _)).and (y.snd_nhds.eventually (eventually_within _))).exists
  have w := (a.2.trans_le (h n)).trans b.1
  exact le_of_len w (le_of_tendsto' (y.fst_nhds.len y.snd_nhds w) fun n => (len_of_le (h n)).le)

@[fun_prop] theorem continuous_mod_map (f : Mat ι κ) : Continuous fun Y : K.Mod ι => Y.map f := continuous_of_len fun Y Z w => ⟨w.map f, len_map_le f Y Z⟩

@[fun_prop] theorem continuous_mod_comap (f : Mat κ ι) : Continuous fun Y : K.Mod ι => Y.comap f :=
  continuous_of_len fun Y Z w => ⟨w.comap f, len_comap_le f Y Z⟩

@[fun_prop] theorem continuous_move (g) : Continuous fun Y : K.Mod ι => move g Y := continuous_of_len (by simp)

theorem eventually_span_eq (M : K.Mod ι) : ∀ᶠ Y in 𝓝 M, span Y = span M := (eventually_within M).mono fun _ w => w.1.span_le.antisymm w.2.span_le

@[fun_prop] theorem continuous_span : Continuous fun Y : K.Mod ι => span Y :=
  continuous_iff_continuousAt.2 fun M => tendsto_nhds_of_eventually_eq (eventually_span_eq M)

theorem tendsto_of_twist_le {Y : T → K.Mod ι} {e : T → ℝ} (z : Tendsto e l (𝓝 0)) (h : ∀ᶠ n in l, twist (e n) (Y n) ≤ M ∧ twist (e n) M ≤ Y n) :
    Tendsto Y l (𝓝 M) := by
  have k {Y Z : K.Mod ι} {t} (h : twist t Y ≤ Z) := len_le_mul_card (abs_nonneg t) ((antitone_twist Y (le_abs_self t)).trans h)
  have z := z.abs.mul_const (Nat.card ι : ℝ)
  exact (tendsto_iff_len (h.mono fun n h => ⟨⟨_, h.1⟩, _, h.2⟩)).2 <|
    squeeze_zero' (by simp [add_nonneg]) (h.mono fun n h => add_le_add (k h.1) (k h.2)) (by simpa using z.add z)

section
variable [TopologicalSpace T] {Y Z : T → K.Mod ι} {V : T → K.Mod κ} {R : T → K.Mod (ι ⊕ κ)}

@[fun_prop] theorem continuous_twist {t : T → ℝ} (h : Continuous t) (y : Continuous Y) : Continuous fun n => twist (t n) (Y n) := by
  refine (continuous_prod_of_continuous_lipschitzWith (fun p : K.Mod ι × ℝ => twist p.2 p.1) 1 (fun M => ?_) fun t M N => ?_).comp (y.prodMk h)
  · refine continuous_iff_continuousAt.2 fun s => tendsto_of_twist_le (e := fun t => |t - s|) (Continuous.tendsto' (by fun_prop) _ _ (by simp)) ?_
    simp only [twist_twist]
    exact .of_forall fun t => ⟨antitone_twist M (by linarith [neg_abs_le (t - s)]), antitone_twist M (by linarith [le_abs_self (t - s)])⟩
  · have e (M N : K.Mod ι) : extendedLength (twist t M) (twist t N) = extendedLength M N := by by_cases w : M ≲ N <;> simp [extendedLength, w, len_twist]
    simp [edist_eq_elen_add_elen, e]

theorem continuous_len (y : Continuous Y) (z : Continuous Z) (w : ∀ n, Y n ≲ Z n := by within) : Continuous fun n => len (Y n) (Z n) :=
  continuous_iff_continuousAt.2 fun n => (y.tendsto n).len (z.tendsto n) (w n)

theorem continuousOn_len {P : Set T} (y : ContinuousOn Y P) (z : ContinuousOn Z P) (w : ∀ n ∈ P, Y n ≲ Z n := by within) :
    ContinuousOn (fun n => len (Y n) (Z n)) P := fun n m => Tendsto.len (y n m) (z n m) (w n m)

@[fun_prop] theorem continuous_mod_prod (y : Continuous Y) (v : Continuous V) : Continuous fun n => (Y n).prod (V n) := by unfold Lin.Sub.prod; fun_prop
@[fun_prop] theorem continuous_mod_reindex (e : ι ≃ κ) : Continuous fun Y : K.Mod ι => Y.reindex e := continuous_mod_comap _

theorem continuous_mod_inter {Y : T → κ → K.Mod ι} (y : ∀ a, Continuous (Y · a)) : Continuous fun n => inter (Y n) :=
  Continuous.finset_inf_apply (f := fun a n => Y n a) fun a _ => y a

@[fun_prop] theorem continuous_mod_pi : Continuous fun Y : κ → K.Mod ι => Lin.Sub.pi Y := continuous_mod_inter fun _ => by fun_prop
@[fun_prop] theorem continuous_mod_left : Continuous fun Y : K.Mod ι => Y.left κ := continuous_mod_inter fun _ => by fun_prop
@[fun_prop] theorem continuous_mod_right : Continuous fun Y : K.Mod ι => Y.right κ := continuous_mod_inter fun _ => by fun_prop
@[fun_prop] theorem continuous_mod_pow : Continuous fun Y : K.Mod Unit => Y.pow κ := continuous_mod_inter fun _ => by fun_prop
@[fun_prop] theorem continuous_mod_tens (y : Continuous Y) (v : Continuous V) : Continuous fun n => (Y n).tens (V n) := by unfold tens; fun_prop

@[fun_prop] theorem continuous_mod_relImage (r : Continuous R) (y : Continuous Y) : Continuous fun n => (R n).relImage (Y n) := by
  unfold relImage; fun_prop

@[fun_prop] theorem continuous_mod_relPreimage (r : Continuous R) (v : Continuous V) : Continuous fun n => (R n).relPreimage (V n) := by
  unfold relPreimage; fun_prop

end

theorem Lies.closed (S : Set Site) : IsClosed {Y : K.Mod ι | Lies S Y} := IsSeqClosed.isClosed fun X Y hX lim => by
  obtain ⟨T, hT, c, h⟩ := Lies.exists_countable_family (X := X) hX
  refine ⟨T, hT, c, fun g hg => tendsto_nhds_unique (((continuous_move g).tendsto _).comp lim) ?_⟩
  simpa only [Function.comp_def, Lies.fixed (h _) hg] using lim

theorem Lies.of_tendsto [l.NeBot] {S : Set Site} {Y : T → K.Mod ι} (y : Tendsto Y l (𝓝 M)) (h : ∀ᶠ n in l, Lies S (Y n)) : Lies S M :=
  (Lies.closed S).mem_of_tendsto y h

end RankTwoForms.ValuedField
