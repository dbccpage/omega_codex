import Gln.GaussianModel.RankTwo.Points.Balance.LatticeDegree
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Points.Balance
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Component Filter Topology Equiv

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A A' : P → K.Sub Unit} {N N' U : K.Sub Unit} {Y Y' Z Z' : K.Mod Unit}
  {R : K.Sub (Unit ⊕ Unit)} {X M : Samp K P} {d d' m Θ ε : ℝ}

theorem exists_small_perm (g : Perm Site) {S : Set Site} (c : S.Countable) :
    ∃ (h : Perm Site) (T : Set Site), T.Countable ∧ (∀ s ∈ S, g s = h s) ∧ ∀ s ∉ T, h s = s := by
  classical
  refine ⟨.ofSubtype (g.subtypePerm (p := fun s => ∃ t ∈ S, g.SameCycle t s) (by simp)), ⋃ n : ℤ, (g ^ n) '' S,
    Set.countable_iUnion fun _ => c.image _, fun s m => ?_, fun s m => Perm.ofSubtype_apply_of_not_mem _ ?_⟩
  · rw [Perm.ofSubtype_apply_of_mem _ ⟨s, m, .rfl⟩]; rfl
  · exact fun ⟨t, k, n, e⟩ => m (Set.mem_iUnion.2 ⟨n, t, k, e⟩)

theorem exists_within_sup (Y : K.Mod Unit) (e : 0 < ε) : ∃ U ≤ span Y, rk U ≤ ε ∧ lat (span Y) ≲ Y ⊔ sub U := by
  obtain ⟨t, h⟩ := ((tendsto_lead_atTop Y).eventually_const_lt (sub_lt_self _ e)).exists
  obtain ⟨X, l, r⟩ := exists_lat_le (twist (-t) Y)
  obtain ⟨G, g, k, n⟩ := exists_generators (lat (span Y)) (lat X)
  have x : X ≤ span Y := by simpa using span.mono l
  refine ⟨span G, by simpa using span.mono g, ?_, t, twist_le_iff.2 (k.trans ?_)⟩
  · rw [lead, ← r, red.rk_eq] at h
    rw [n, gens_lat, lat_inf_sub, inf_eq_left.2 x, fib_lat, red.rk_eq]; linarith
  · rw [Hom.map_sup, twist_sub]; exact sup_le_sup l (le_sub_span G)

theorem relImage_sup_indep (h : GraphIso R ⊥ N ⊥ N') {B J : K.Sub Unit} {S : Set Site} (r : On Sᶜ R) (b : On Sᶜ B) (j : On S J) :
    R.relImage (B ⊔ J) = R.relImage B ⊔ N' ⊓ J := by
  have n : On Sᶜ N := h.source ▸ Class.map _ r
  have e := relImage_inf_pow h (Z := J) (by sites) ⊤
  have k := inf_inf_sup (N' := ⊤) (A' := J) n b (by sites) (by sites)
  rw [pow_unit, top_inf_eq, relImage_top, h.target] at e
  rw [inf_top_eq, top_inf_eq] at k
  rw [← relImage_source_inf h, ← k, relImage_source_inf h, h.relImage_sup inf_le_left, e, relImage_source_inf h]

theorem Net.row_le_row (x : Net K P) (h : ∀ z, Z ⊔ sub (A z) ≤ Z' ⊔ sub (A' z)) (r t) : x.row A Z r t ≤ x.row A' Z' r t :=
  inf_mono_fun fun _ _ => sup_le_sup_right (h _) _

theorem Row.bdd_len' (v : Y ≲ Z) : Bdd (Row.len A Y Z 0 m) := by
  obtain ⟨k, p, h⟩ := v.exists_pos
  refine .of_mem (a := 0) (b := |m| * k) fun ⟨x, r, π⟩ => ⟨x.rowLen_nonneg .., ?_⟩
  grw [← mass_seg_le_abs π 0 m]
  refine (x.rowLen_le_sum v).trans ((sum_le_card_nsmul _ _ (x.γ.ε / x.μ * (k * x.μ)) fun c _ => ?_).trans_eq ?_)
  · refine mul_le_mul_of_nonneg_left ((len_mono (Y := Y ⊔ sub (x.cone.ker r c)) (Z := twist k (Y ⊔ sub (x.cone.ker r c))) le_sup_left ?_
      (within_twist ..)).trans ?_) x.unit_pos.le
    · simpa only [Hom.map_sup, twist_sub, Net.cell] using sup_le_sup_right (le_sup_of_le_left h) _
    · refine le_of_le_of_eq ?_ (congrArg (k * ·) (x.cone.exc_ker r c))
      rw [len_twist_eq_freeRk _ p.le, freeRk, exc, top_sup_eq]
      gcongr; exacts [le_top, le_core_iff.2 le_sup_right]
  · have := x.pos; rw [nsmul_eq_mul, Axis.mass]; field_simp

namespace Nets
variable (𝒩 : Nets K w)

theorem len_congr (h : ∀ᶠ x in 𝒩.E.ae, ∀ r t, ValuedField.len Y (x.row A Z r t) = ValuedField.len Y' (x.row A' Z' r t)) (v : Y ≲ Z) (v' : Y' ≲ Z') :
    𝒩.len A Y Z m = 𝒩.len A' Y' Z' m :=
  le_antisymm (𝒩.line_mono _ _ (h.mono fun _ h _ _ => (congrArg (_ * ·) (h _ _)).le) (Row.bdd_len' v) (Row.bdd_len' v'))
    (𝒩.line_mono _ _ (h.mono fun _ h _ _ => (congrArg (_ * ·) (h _ _)).ge) (Row.bdd_len' v') (Row.bdd_len' v))

theorem len_sub_le [HasLim A] [HasLim A'] (h : ∀ z, Z ⊔ sub (A z) ≤ Z' ⊔ sub (A' z)) (b : Y ≲ ball 0) (p : 0 ≤ m) (v : Y ≲ Z) (v' : Y ≲ Z') :
    𝒩.len A Y Z m - m * w (gap A Y Z) ≤ 𝒩.len A' Y Z' m - m * w (gap A' Y Z') := by
  have := 𝒩.line_mono (fun y => y.len A Y Z 0 m - y.total (gap A Y Z) 0 m) (fun y => y.len A' Y Z' 0 m - y.total (gap A' Y Z') 0 m) (by
    filter_upwards [𝒩.on A, 𝒩.on A', 𝒩.lies Y, 𝒩.lies Z, 𝒩.lies Z'] with x a a' y z z' r π
    simp only [Row.len, Row.total, x.total_gap a y z v, x.total_gap a' y z' v', Net.rowLen, ← mul_sum, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ x.unit_pos.le
    generalize seg π 0 m = t
    have u (c) : Y ≲ x.cell A Z r c := v.trans_le (x.le_cell ..)
    have k := (len_finsetInf_le t (Y ⊓ x.row A' Z' r t) (x.cell A Z r) fun c _ => inf_le_left.trans_within (u c)).trans <|
      sum_le_sum (g := fun c => ValuedField.len Y (x.cell A Z r c) - ValuedField.len Y (x.cell A' Z' r c)) fun c i => by
        rw [len_eq_of_le_right Y (show x.cell A Z r c ≤ x.cell A' Z' r c from sup_le_sup_right (h _) _) (u c), add_sub_cancel_left]
        exact len_mono_left (inf_le_inf_left _ (Finset.inf_le i)) _ (inf_le_left.trans_within (u c))
    rw [sum_sub_distrib, ← Net.row] at k
    linarith [len_eq_of_le_right Y (x.row_le_row h r t) (v.trans_le (x.le_row ..))])
  simpa only [Weight.map_sub, line_len, 𝒩.line_total (bdd_gap v) p, 𝒩.line_total (bdd_gap v') p] using this

theorem len_le_of_sup [HasLim A] (h : Y ⊔ sub U = Y' ⊔ sub U) (b : Y ≲ ball 0) (p : 0 ≤ m) (t : 0 ≤ Θ) :
    𝒩.len A Y (twist Θ Y) m ≤ 𝒩.len A Y' (twist Θ Y') m + m * Θ * w.mass * rk U := by
  have k := 𝒩.len_sub_le (A := A) (A' := fun z => A z ⊔ U) (Z := twist Θ Y) (fun z => sup_le_sup_left (sub.mono le_sup_left) _) b p (by within) (by within)
  have l : 𝒩.len (fun z => A z ⊔ U) Y (twist Θ Y) m ≤ 𝒩.len A Y' (twist Θ Y') m := by
    refine 𝒩.line_mono _ _ (.of_forall fun x r π => mul_le_mul_of_nonneg_left ?_ x.unit_pos.le) (Row.bdd_len' (by within)) (Row.bdd_len' (by within))
    have u : sub U ≤ x.row (fun z => A z ⊔ U) (twist Θ Y) r (seg π 0 m) :=
      Finset.le_inf fun _ _ => le_sup_of_le_left (le_sup_of_le_right (sub.mono le_sup_right))
    have e : twist Θ Y ⊔ sub U = twist Θ Y' ⊔ sub U := by simpa using congrArg (twist Θ ·) h
    dsimp only
    rw [← len_sup_of_le u, h, len_sup_of_le u]
    exact len_mono_right _ (x.row_le_row (fun z => by rw [Hom.map_sup]; order) ..) ((within_twist Θ _).trans_le (x.le_row ..))
  have s : w.share A (span Y) ≤ w.share (fun z => A z ⊔ U) (span Y) + w.mass * rk U := by
    rw [Weight.share, Weight.share, ← w.const, ← w.map_add]
    refine w.mono fun z => (excess_triangle₄ _ (A z ⊔ U) _).trans ?_
    gcongr; exact (excess_le_rk₂ U (A z)).trans_eq' (by rw [exc, exc]; congr 2; order)
  rw [mean_gap_self t b, mean_gap_self t b] at k
  nlinarith [mul_nonneg p t]

theorem len_relImage [HasLim A] (h : GraphIso R ⊥ N ⊥ N') (l : Y ≤ sub N) :
    𝒩.len (fun z => R.relImage (A z)) ((sub R).relImage Y) (twist Θ ((sub R).relImage Y)) m = 𝒩.len A Y (twist Θ Y) m := by
  have k : GraphIso (sub R) ⊥ (sub N) ⊥ (sub N') := by simpa using h.hom sub
  obtain ⟨S, c, o⟩ := exists_lies (sub R)
  refine 𝒩.len_congr ?_ (within_twist ..) (within_twist ..)
  filter_upwards [𝒩.on A, 𝒩.off c] with x a d r t
  rw [← k.len_relImage l bot_le ((within_twist Θ _).trans_le (x.le_row A _ r t)), ← len_inf_of_le k.relImage_le]
  congr 1
  induction t using Finset.induction with
  | empty => simpa [Net.row, relImage_top] using k.target.symm
  | insert c t _ ih =>
    simp only [Net.row, inf_insert] at ih ⊢
    rw [k.relImage_inf bot_le, ← ih, inf_inf_distrib_right]
    congr 1
    have e := relImage_sup_indep h (by sites [lies_sub.1 o]) (a (x.pt r c)) (x.cone.on_ker r c)
    rw [Net.cell, Net.cell, sup_inf_assoc_of_le _ (sup_le (twist_le_sub.2 k.relImage_le) (sub.mono h.relImage_le)), sup_assoc (twist Θ Y),
      k.relImage_sup (twist_le_sub.2 l), ← Hom.map_sup, ← Hom.map_relImage sub, e]
    simp [sup_assoc, inf_comm]

theorem degLE_relImage [HasLim A] (h : GraphIso R ⊥ N ⊥ N') (l : Y ≤ sub N) :
    𝒩.ElementaryDivisorCountLE (fun z => R.relImage (A z)) ((sub R).relImage Y) d ↔ 𝒩.ElementaryDivisorCountLE A Y d := by
  simp only [ElementaryDivisorCountLE, 𝒩.len_relImage h l]
  rw [Hom.map_relImage, span_sub, w.share_relImage h (span_le_iff.2 l)]

theorem degLE_move [HasLim A] (g) : 𝒩.ElementaryDivisorCountLE (fun z => perm g (A z)) (move g Y) d ↔ 𝒩.ElementaryDivisorCountLE A Y d := by
  suffices ∀ Θ m, 𝒩.len (fun z => perm g (A z)) (move g Y) (twist Θ (move g Y)) m = 𝒩.len A Y (twist Θ Y) m by simp [ElementaryDivisorCountLE, this, Weight.share]
  obtain ⟨S, c, -, a⟩ := exists_common_sites ⊤ A
  obtain ⟨S', c', y⟩ := exists_lies Y
  obtain ⟨h, T, t, e, f⟩ := exists_small_perm g (c.union c')
  refine fun Θ m => 𝒩.len_congr ((𝒩.off t).mono fun x d r t => ?_) (within_twist ..) (within_twist ..)
  rw [← len_move h Y, Lies.congr y fun s m => e s (.inr m)]
  congr 1
  induction t using Finset.induction with
  | empty => simp [Net.row]
  | insert c t _ ih =>
    simp only [Net.row, inf_insert, Hom.map_inf] at ih ⊢
    rw [ih]
    simp [Net.cell, move_sub, On.congr (a _) fun s m => e s (.inl m), On.fixed (x.cone.on_ker r c) fun s m => f s (d.notMem_of_mem_left m)]

theorem degLE_inf [HasLim A] (l : Y ≤ sub N) : 𝒩.ElementaryDivisorCountLE (fun z => N ⊓ A z) Y d ↔ 𝒩.ElementaryDivisorCountLE A Y d := by
  have h := graphIso_refl N
  rw [← 𝒩.degLE_relImage h l, ← 𝒩.degLE_relImage h l]
  simp only [relImage_source_inf h]

variable {𝒩} in
theorem ElementaryDivisorCountLE.weaken (h : 𝒩.ElementaryDivisorCountLE A Y d) (l : d ≤ d') : 𝒩.ElementaryDivisorCountLE A Y d' := fun Θ t m p => (h Θ t m p).trans (by gcongr)

def Deg (X : Samp K P) (d : ℝ) : Prop := 𝒩.ElementaryDivisorCountLE X.kernel (lat X.source) d

def AllDeg (X : Samp K P) (d : ℝ) : Prop := ∀ ⦃M⦄, X.Iso M → 𝒩.Deg M d

variable {𝒩} in
theorem AllDeg.mono (h : 𝒩.AllDeg X d) (l : d ≤ d') : 𝒩.AllDeg X d' := fun _ i => ElementaryDivisorCountLE.weaken (h i) l

theorem deg_samp_iff [HasLim A] : 𝒩.Deg (sampledSystem₂ N A) d ↔ 𝒩.ElementaryDivisorCountLE A (lat N) d := by
  obtain ⟨g, a, b⟩ := Samp.exists_perm N A
  rw [Deg, a, b, ← move_lat, 𝒩.degLE_move (A := fun z => N ⊓ A z) g, 𝒩.degLE_inf (lat_le_sub N)]

theorem allDeg_samp_iff [HasLim A] : 𝒩.AllDeg (sampledSystem₂ N A) d ↔ ∀ Y ≤ lat N, lat N ≲ Y → 𝒩.ElementaryDivisorCountLE A Y d := by
  refine ⟨fun H Y l v => ?_, fun H M i => ?_⟩
  · have b : Y ≲ ball 0 := by within
    obtain rfl : span Y = N := le_antisymm (by simpa using span.mono l) (by simpa using v.span_le)
    obtain ⟨e⟩ := nonempty_basis_span Y
    have h : GraphIso e.rel.relSymm ⊥ (span Y) ⊥ (span Y) := by simpa only [core_eq_bot b] using e.iso.symm
    have k : (sub e.rel.relSymm).relImage Y = lat (span Y) := by simpa [-Basis.down_self, Basis.down] using e.down_self
    rw [← 𝒩.degLE_relImage h (le_sub_span Y), k, ← deg_samp_iff]
    exact H (Samp.iso_sampled_relImage h A)
  obtain ⟨N', R, h, rfl⟩ := Samp.iso_iff.1 i
  have k : GraphIso (sub R) ⊥ (sub N) ⊥ (sub N') := by simpa using h.hom sub
  refine 𝒩.deg_samp_iff.2 fun Θ t m p => ?_
  have T : Tendsto (fun ε => w.share A N * Θ ^ 2 / 2 + d * Θ + m * Θ * w.mass * (ε + ε)) (𝓝[>] 0) (𝓝 (w.share A N * Θ ^ 2 / 2 + d * Θ)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  have s := w.share_relImage (A := A) h le_rfl
  rw [h.relImage_source] at s
  rw [span_lat, s]
  refine ge_of_tendsto T (eventually_mem_nhdsWithin.mono fun ε (e : 0 < ε) => ?_)
  obtain ⟨U, u, r, v⟩ := exists_within_sup ((sub R).relImage (lat N)) e
  obtain ⟨U', u', r', v'⟩ := exists_within_sup ((sub R.relSymm).relImage (lat N')) e
  rw [Hom.map_relImage, span_sub, span_lat, h.relImage_source] at u v
  rw [Hom.map_relImage, span_sub, span_lat, h.symm.relImage_source] at u' v'
  obtain ⟨j, v⟩ := v
  set Z := twist j (lat N') ⊔ sub (U ⊔ R.relImage U') with z
  have i : Z ≤ sub N' := sup_le (by simp) (sub.mono (sup_le u h.relImage_le))
  have E : (sub R).relImage (lat N ⊓ (sub R).relPreimage Z) = (sub R).relImage (lat N) ⊓ Z := by
    rw [k.relImage_inf bot_le, k.relImage_relPreimage, sup_bot_eq, inf_eq_left.2 i]
  have W : lat N ≲ lat N ⊓ (sub R).relPreimage Z := by
    refine .inf .rfl (v'.trans (.sup ⟨j, ?_⟩ (.of_le ?_)))
    · rw [Hom.map_relImage, twist_sub, Hom.map_relSymm, relImage_relSymm]; gcongr; exact le_sup_left
    · refine le_trans ?_ (relPreimage_mono le_rfl (le_sup_of_le_right (sub.mono le_sup_right)))
      rw [Hom.map_relImage, k.relPreimage_relImage]; exact le_sup_of_le_left (le_inf le_rfl (sub.mono u'))
  have l := 𝒩.len_le_of_sup (A := fun z => R.relImage (A z)) (Y := twist j (lat N')) (Y' := (sub R).relImage (lat N) ⊓ Z) (U := U ⊔ R.relImage U') (by
    rw [← z, sup_comm, ← sup_inf_assoc_of_le _ (le_sup_right : _ ≤ Z), right_eq_inf, z, Hom.map_sup]; order) (by within) p t
  rw [twist_comm, 𝒩.len_twist _ (within_twist ..), ← E, 𝒩.len_relImage h (inf_le_of_left_le (lat_le_sub N))] at l
  have H := H _ inf_le_left W Θ t m p
  rw [le_antisymm (span.mono inf_le_left) W.span_le, span_lat] at H
  have := w.mass_nonneg
  grw [l, H, rk_sup_le, h.rk_relImage, inf_eq_left.2 u', excess_bot₂, rk_bot, add_zero, r, r']

end Nets
end RankTwoForms.Points.Balance
