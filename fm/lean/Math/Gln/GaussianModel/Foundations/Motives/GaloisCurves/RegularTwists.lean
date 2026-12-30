import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Divisors
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.TwistProperties
import Gln.GaussianModel.Foundations.Limit.Defs

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {D : ι → named L} {E E' : L.Place → ℝ} {J : ι → L.Place → ℝ}

structure Splits (D : ι → named L) (E : L.Place → ℝ) (J : ι → L.Place → ℝ) : Prop where
  top : Regular E
  regular (i) : Regular (J i)
  eq (i) : ∀ᵐ v, value (D i) v = E v - J i v

theorem exists_splits (D : ι → named L) : ∃ E J, Splits D E J :=
  let ⟨E, e, h⟩ := exists_above fun i => value_mem (D i)
  ⟨E, _, e.regular, fun i => (h i).regular, by simp⟩

omit [Finite ι] [Finite κ] in
theorem Splits.comp (h : Splits D E J) (e : κ → ι) : Splits (fun k => D (e k)) E fun k => J (e k) := ⟨h.top, fun _ => h.regular _, fun _ => h.eq _⟩

def newVol (D : ι → named L) (X : L.Sub ι) : ℝ := rk X * (∫ v, (exists_splits D).choose v) - colength (exists_splits D).choose_spec.choose X

theorem Splits.vol_eq (h : Splits D E J) (X) : newVol D X = rk X * (∫ v, E v) - colength J X := by
  suffices ∀ E' J', Splits D E' J' → rk X * (∫ v, E' v) - colength J' X = _ from this _ _ (exists_splits D).choose_spec.choose_spec
  intro E' J' k
  have := congrFun (colength_congr (J := fun i => E + J' i) (J' := fun i => E' + J i) fun i => by
    filter_upwards [h.eq i, k.eq i] with v a b using by simp only [Pi.add_apply]; linarith) X
  linarith [colength_add h.regular k.top X, colength_add k.regular h.top X]

omit [Finite ι] [Finite κ] in
theorem Splits.add {D' : κ → named L} {J'} (h : Splits D E J) (k : Splits D' E' J') :
    Splits (fun p : ι × κ => D p.1 + D' p.2) (E + E') fun p => J p.1 + J' p.2 :=
  ⟨h.top.add k.top, fun _ => (h.regular _).add (k.regular _), fun p => by
    filter_upwards [h.eq p.1, k.eq p.2, value_add (D p.1) (D' p.2)] with v a b c using by simp only [Pi.add_apply]; linarith⟩

theorem newVol_toNamedDiv (V : ι → L.Div) (X) : newVol (fun i => toNamedDiv (V i)) X = vol V X := by
  obtain ⟨U, p, l⟩ := exists_abs_le V
  replace l i := sub_nonneg.2 ((le_abs_self _).trans (l i))
  rw [Splits.vol_eq ⟨(divisible_order p).regular, fun i => (divisible_order (l i)).regular, fun i => ?_⟩, colength_order l, integral_order p]
  · simpa [add_comm] using (vol_add_const (fun i => V i - U) U X).symm
  filter_upwards [(names_self_value (toNamedDiv (V i))).unique (names_point_signedOrder (V i)), signedOrder_sub_of_nonneg p (l i)] with v a b using by simpa [a] using b

theorem degree_eq {f : named L} (e : Regular E) (e' : Regular E') (h : ∀ᵐ v, value f v = E v - E' v) : (newDivisors L).degree f = (∫ v, E v) - ∫ v, E' v :=
  (integral_congr_ae h).trans (integral_sub e.integrable e'.integrable)

theorem newVol_diagonal (f g m : named L) (inf : m.1 = f.1 ⊓ g.1) :
    newVol (Sum.elim (fun _ => f) fun _ => g) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = (newDivisors L).degree m := by
  obtain ⟨E, J, h⟩ := exists_splits (Sum.elim (fun _ : Unit => f) fun _ : Unit => g)
  have e : J = Sum.elim (fun _ => J (.inl ())) fun _ => J (.inr ()) := by ext (_ | _) <;> rfl
  have r : rk (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = 1 := by
    have : (⊤ : L.Sub (Unit ⊕ Unit)).map (.fst - .snd) = ⊤ := top_unique fun x _ => ⟨Sum.elim x 0, trivial, by simp [funext_iff]⟩
    norm_num [rk_comap, this]
  rw [h.vol_eq, degree_eq h.top ((h.regular (.inl ())).sup (h.regular (.inr ()))), ← colength_diagonal (h.regular _) (h.regular _), ← e, r, one_mul]
  have := (((names_self_value f).smul (-1)).sup ((names_self_value g).smul (-1))).smul (-1)
  simp only [neg_smul, one_smul, neg_sup, neg_neg, ← inf] at this
  filter_upwards [h.eq (.inl ()), h.eq (.inr ()), (names_self_value m).unique this] with v a b c
  rw [c, Pi.sup_apply, ← min_sub_sub_left, ← a, ← b]; rfl

variable (L) in
@[reducible] def newDegrees : Degrees L := { (inferInstance : Degrees L) with
  divisors := newDivisors L
  vol := newVol
  continuous_vol D := by unfold newVol; fun_prop
  vol_zero X := by simpa using newVol_toNamedDiv 0 X
  vol_bot D := by obtain ⟨E, J, h⟩ := exists_splits D; simp [h.vol_eq, colength_bot h.regular]
  vol_add D f X := by
    obtain ⟨E, J, h⟩ := exists_splits D
    obtain ⟨E', J', k⟩ := exists_splits fun _ : Unit => f
    rw [((h.add k).comp (·, ())).vol_eq, h.vol_eq, degree_eq k.top (k.regular ()) (k.eq ()), integral_add' h.top.integrable k.top.integrable]
    simp only [add_comm (J _), colength_add h.regular (k.regular ())]; ring
  vol_prod D D' X Y := by
    obtain ⟨E, J, h⟩ := exists_splits (Sum.elim D D')
    have a : Splits D E (J ∘ .inl) := h.comp .inl
    have b : Splits D' E (J ∘ .inr) := h.comp .inr
    have := colength_prod a.regular b.regular X Y
    rw [Sum.elim_comp_inl_inr] at this
    rw [h.vol_eq, a.vol_eq, b.vol_eq, this, rk_prod]; ring
  vol_diagonal f g := newVol_diagonal f g _ rfl
  exact {ι κ _ _ f D D' X} i x := by
    classical
    obtain ⟨E, J, h⟩ := exists_splits (Sum.elim D D')
    have a : Splits D E (J ∘ .inl) := h.comp .inl
    have b : Splits D' E (J ∘ .inr) := h.comp .inr
    rw [a.vol_eq, a.vol_eq, b.vol_eq, ← rk_exact f X]
    suffices l : _ by linarith [colength_exact a.regular (fun k => (b.regular k).integrable) f l x]
    intro k j n
    have l : D j ≤ D' k := by_contra fun l => n (by simpa [Mat.app_single] using i k (Pi.single j 1) fun j' m => Pi.single_eq_of_ne (show j' ≠ j by rintro rfl; exact l m) _)
    have := (names_self_value (D j)).sup (names_self_value (D' k))
    rw [sup_eq_right.2 (by exact l)] at this
    filter_upwards [a.eq j, b.eq k, this.unique (names_self_value _)] with v p q r using by linarith [max_eq_right_iff.1 r] }

variable (L) in
@[reducible] def regularTwistWorld : World L := by
  refine @World.mk L inferInstance inferInstance (newDegrees L)
    (@Invariant.mk L _ (newDegrees L) (Invariant.bdl_perm (L := L)) (Invariant.ht_perm (L := L)) fun g D X => ?_) (World.exists_packing (L := L)) ?_ ?_
  · change newVol _ _ = newVol _ _; simp [newVol, colength_perm]
  · intro ι κ _ _ D D' S X Y x y a b
    obtain ⟨E, J, h⟩ := exists_splits D
    obtain ⟨E', J', k⟩ := exists_splits D'
    change newVol (fun p : ι × κ => D p.1 + D' p.2) _ - ht (X.tens Y) = _ * (newVol D _ - ht X) + _ * (newVol D' _ - ht Y)
    erw [(h.add k).vol_eq, h.vol_eq, k.vol_eq, Tensor.rk_tens x y, integral_add' h.top.integrable k.top.integrable]
    linarith [(colength_tens h.regular k.regular x x y y a a b b le_rfl le_rfl).1]
  · intro ι κ _ _ (D : ι → named L) (D' : κ → named L) S X' X Y' Y x' x y' y a' a b' b l l'
    obtain ⟨E, J, h⟩ := exists_splits D
    obtain ⟨E', J', k⟩ := exists_splits D'
    have d {ι : Type} [Finite ι] {D : ι → named L} {E J} (h : Splits D E J) (X) :
        @deg L ι _ _ (newDegrees L) D X = rk X * (∫ v, E v) - (ht X + colength J X) := by
      change newVol _ _ - ht X = _; rw [h.vol_eq]; ring
    have r : rk (X'.tens Y ⊔ X.tens Y') = rk X' * rk Y + rk X * rk Y' - rk X' * rk Y' := by
      rw [← Tensor.rk_tens x' y, ← Tensor.rk_tens x y', ← Tensor.rk_tens x' y', ← rk_sup_add_inf, eq_sub_iff_add_eq]; congr 2
      exact le_antisymm (le_inf (by gcongr) (by gcongr)) (inf_le_inf inf_le_left inf_le_right)
    obtain ⟨p, q, s⟩ := colength_tens h.regular k.regular x' x y' y a' a b' b l l'
    intro F
    have f Z : @deg L _ _ _ (newDegrees L) F Z = _ := d (h.add k) Z
    simp only [SlopesLe, f, d h, d k, integral_add' h.top.integrable k.top.integrable]
    refine ⟨?_, fun σ τ u w Z z m n => ?_⟩
    · rw [r, Tensor.rk_tens x' y, Tensor.rk_tens x y', Tensor.rk_tens x' y']
      linarith [(colength_tens h.regular k.regular x' x' y y a' a' b b le_rfl le_rfl).1,
        (colength_tens h.regular k.regular x x y' y' a a b' b' le_rfl le_rfl).1, (colength_tens h.regular k.regular x' x' y' y' a' a' b' b' le_rfl le_rfl).1]
    · linarith [s (σ - ∫ v, E v) (τ - ∫ v, E' v) (fun Z z m n => by linarith [u Z z m n]) (fun Z z m n => by linarith [w Z z m n]) Z z m n]

def newDiv (j : Divisible E) : named L := ⟨(E ·.2), E, j.mem, .self E⟩

theorem newVol_pres (j : Divisible E) (p : Pres L Unit) : vol (fun i => -p.V i) p.X - lenMod E p.val ≤
    newVol (Sum.elim (fun i => toNamedDiv (-p.V i)) fun _ => -newDiv j) (p.X.map (.pair (1 : Mat p.κ p.κ) p.f)) := by
  rw [Splits.vol_eq (E := 0) (J := Sum.elim (fun i => order (p.V i)) fun _ => E)]
  · simpa using neg_le_neg (colength_pres j.regular.integrable p)
  refine ⟨.zero, Sum.forall.2 ⟨fun i => (divisible_order (p.nonneg i)).regular, fun _ => j.regular⟩, Sum.forall.2 ⟨fun i => ?_, fun _ => ?_⟩⟩
  · filter_upwards [(names_self_value (toNamedDiv (-p.V i))).unique (names_point_signedOrder _), signedOrder_of_nonneg (p.nonneg i)] with v a b using a.trans (by simp [signedOrder_neg, b])
  · simpa using (names_self_value (-newDiv j)).unique (.self (-E))

theorem newVol_graph (j : Divisible E) (f : Mat ι κ) {X : L.Sub ι} (b : Bdl X) {c : ℝ} (p : 0 ≤ c) :
    -newVol (Sum.elim (fun _ => 0) fun _ => -(c • newDiv j)) (X.map (.pair (1 : Mat ι ι) f)) = lenMod (c • E) ((sheaf X).map f) := by
  rw [Splits.vol_eq (E := 0) (J := Sum.elim (fun _ => 0) fun _ => c • E), colength_graph (j c p) f b]
  · simp
  refine ⟨.zero, Sum.forall.2 ⟨fun _ => .zero, fun _ => j c p⟩, Sum.forall.2 ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · simpa using (names_self_value (0 : named L)).unique (.self 0)
  · simpa using (names_self_value (-(c • newDiv j))).unique (.self (-(c • E)))

theorem degree_toNamedDiv (V : L.Div) : (newDivisors L).degree (toNamedDiv V) = ddeg V := by
  rw [degree_eq (divisible_order (posPart_nonneg V)).regular (divisible_order (negPart_nonneg V)).regular ((names_self_value (toNamedDiv V)).unique (names_point_signedOrder V)),
    integral_order (posPart_nonneg V), integral_order (negPart_nonneg V), ← map_sub, posPart_sub_negPart]

variable (L) in
theorem exists_divisors : ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (u : ∀ J : L.Place → ℝ, Divisible J → L'.Div), φ.Keeps ∧
    ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧ (∀ J E j e, J ⊓ E = 0 → u J j ⊓ u E e = 0) ∧
    ∀ J j, (0 ≤ J → 0 ≤ u J j) ∧ ddeg (u J j) = ∫ v, J v ∧ (∀ p : Pres L Unit, vol (fun i => -p.V i) p.X - lenMod J p.val ≤
      vol (Sum.elim (fun i => φ.div (-p.V i)) fun _ => -u J j) (φ (p.X.map (.pair (1 : Mat p.κ p.κ) p.f)))) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X}, Bdl X →
      ∀ c ≥ (0 : ℝ), lenAt (c • u J j) f (φ X) = lenMod (c • J) ((sheaf X).map f) := by
  refine ⟨L, regularTwistWorld L, @Ext.mk L L _ _ _ (newDegrees L) (.id L) .rfl (fun _ => rfl) toNamedDiv (fun U V => Subtype.ext (funext fun x => (point x).2 U V))
    degree_toNamedDiv newVol_toNamedDiv fun _ _ => rfl, fun _ => newDiv, fun ι _ V w a m R' R _ h X b => ?_, id, fun J E _ _ h => Subtype.ext (funext fun x => congrFun h x.2),
    fun J j => ⟨fun h x => h x.2, integral_congr_ae ((names_self_value (newDiv j)).unique (.self J)), newVol_pres j, fun f _ b _ => newVol_graph j f b⟩⟩
  have := h X b; rw [deg, ← newVol_toNamedDiv] at this; exact this

end GaussianFoundations.Motives.GaloisCurveConstruction
