import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ThinTubes
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.GeneralPosition
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.Embeddings
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.LocalCells

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Fibre RankTwoForms RankTwoForms.ValuedField Hodge Gauss.Lists
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {δ : ℝ}

namespace Setting
variable (𝓢 : Setting 𝓜 x)

theorem keeps_const : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : 𝓜.Fn.Sub ι⦄, 𝓜.v.const X → 𝓢.V.const (𝓢.old X) := fun _ _ _ => 𝓢.toOver.carries.const

instance : KeepsPackings (𝓢.B.c.comp (𝓢.old.toPoint.toPPoint 𝓜.v.const) 𝓢.keeps_const) := ⟨fun ι _ _ => by
  obtain ⟨Φ, p, q⟩ := x.packings ι
  refine ⟨𝓜.const Φ, p.hom 𝓜.const.toHom, 𝓜.const_eq.ge (by simp), ?_⟩
  change IsPacking (𝓢.B.c (𝓢.old (𝓜.const Φ)))
  rw [𝓢.const_compatibility, c_const, ← 𝓢.scales.res_red]; exact q.hom 𝓢.scales.res.toHom⟩

abbrev plain : Fibre 𝓜.v.const := 𝓢.B.restrict 𝓢.old 𝓢.keeps_const

abbrev plainType (τ : 𝓢.B.Test → ℝ) (t : 𝓢.plain.Test) : ℝ := τ (𝓢.old t.1, t.2)

end Setting

theorem eventually_plain {p : Fibre 𝓜.v.const → Prop} (h : ∀ᶠ B in faithful _, p B) : ∀ᶠ x in sound W σ, ∀ 𝓢 : Setting 𝓜 x, p 𝓢.plain := by
  suffices Tendsto (fun s : Σ x, Setting 𝓜 x => s.2.plain) (comap Sigma.fst (sound W σ)) (faithful _) from
    (eventually_comap.1 (this.eventually h)).mono fun x h 𝓢 => h ⟨x, 𝓢⟩ rfl
  refine tendsto_faithful.2 fun X Y a b => tendsto_order.2 ⟨fun r l => ?_, fun r l => .of_forall fun s => (s.2.plain.c.exc_value_le₂ a b).trans_lt l⟩
  obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le a
  obtain ⟨Y, -, rfl⟩ := 𝓜.const_eq.le b
  obtain ⟨ε, e, l⟩ := exists_pos_add_of_lt' l
  refine Eventually.comap (show ∀ᶠ x in sound W σ, _ from mem_inf_of_right (mem_iInf_of_mem X (mem_iInf_of_mem Y (mem_iInf_of_mem _
    (mem_iInf_of_mem (half_pos e) (mem_principal_self _)))))) _ |>.mono fun ⟨x, 𝓢⟩ h => ?_
  change r < exc (𝓢.B.c (𝓢.old (𝓜.const X))) (𝓢.B.c (𝓢.old (𝓜.const Y)))
  have : exc X Y ≤ exc (red (x.old (σ 1 X))) (red (x.old (σ 1 Y))) + ε / 2 := h 1
  rw [𝓢.const_compatibility, 𝓢.const_compatibility, 𝓢.c_const, 𝓢.c_const, ← 𝓢.scales.res_red, ← 𝓢.scales.res_red, 𝓢.scales.res.excess_hom_eq]
  simp only [σ.one_apply, 𝓜.const.excess_hom_eq] at this l; linarith

theorem Lists.eventually_special [SmallTileData 𝔾] (t : Finset (Question 𝓜.v)) (k : ℕ) :
    ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (Y : Fin k → _), ∃ y : 𝓢.B.Rat, ∀ a, Answers t (𝓢.plainType y.type) (Y a) := by
  filter_upwards [eventually_plain (eventually_answers (s := .range 𝓜.cm)
    ((𝓜.dense (Classical.arbitrary Special).point).mono fun _ ⟨g, h⟩ => ⟨_, (map_smul ..).trans h.symm⟩) (Set.forall_mem_range.2 𝓜.rational) t k)] with x h 𝓢 Y
  choose y reduces using show ∀ p : Set.range 𝓜.cm, ∃ y : 𝓢.B.Rat, Reduces 𝓜.v p.1 (y.restrict 𝓢.old 𝓢.keeps_const) by
    rintro ⟨_, p, rfl⟩; exact ⟨𝓢.cm p, fun T ψ g f => congrArg (fun X => red X) (𝓢.val_K p g f)⟩
  exact (h 𝓢 _ reduces Y).elim fun p h => ⟨y p, h⟩

theorem Lists.Near.old {Γ A} (n : Near Γ A δ) {𝓢 : Setting 𝓜 x} (y : 𝓢.B.Rat) (w) (z : (Γ.map 𝓢.old).order y w ≠ 0) : w.centre.gap y (𝓢.old A) ≤ δ :=
  n (y.restrict 𝓢.old 𝓢.keeps_const) (w.restrict 𝓢.old 𝓢.keeps_const) (order_map 𝓢.old 𝓢.keeps_const Γ y w ▸ z)

variable [𝓜.v.Pointed]

theorem Lists.HasStableMass.old {Γ m} (h : HasStableMass 𝓜.v Γ m) {𝓢 : Setting 𝓜 x} (M : Multiplicity 𝓢.V) : M.Fills (Γ.map 𝓢.old) m :=
  h.fills 𝓢.toOver.carries (congrArg Frames.nhd 𝓢.toFrames_eq).ge M

namespace Lists
variable [SmallTileData 𝔾] {A₀ : 𝓜.Fn.Sub Unit} {δ₀ : ℝ} (tame : Tame 𝓜.v A₀ δ₀) (d₀ : 0 < δ₀)

theorem Room.volume_map {Λ a₁ m₁} (R : Room 𝓜.v Λ a₁ m₁) (𝓢 : Setting 𝓜 x) :
    Letters.cls 𝓢.V (R.a.mapDomain (Cell.image 𝓢.old)) ⬝ Letters.cls 𝓢.V (R.a.mapDomain (Cell.image 𝓢.old)) < R.r * R.m + m₁ := by
  simpa [𝓢.toOver.carries.cls_letters R.finite, show (1 : Scaling 𝔾).scale = 1 from rfl] using R.volume

include tame d₀

theorem exists_room {𝒜 : Set (𝓜.Fn.Sub Unit)} (f : 𝒜.Finite) (d : 0 < δ) :
    ∃ (Γ Λ : _) (m : ℝ) (R : Room 𝓜.v Λ Γ.letters m), HasStableMass 𝓜.v Γ m ∧ Near R.Δ A₀ δ₀ ∧ ∀ A ∈ 𝒜, Near Γ A δ ∧ Near R.Δ A δ := by
  obtain ⟨ζ, Λ, z, valid, vanishes, near⟩ := exists_near (s := 𝓜.v.tower) 𝓜.field_eq (f.insert A₀) (fun _ _ => 𝓜.field_eq.ge trivial) (lt_min d d₀)
  have area := area_pos.2 z.ne_zero
  obtain ⟨_, gauge⟩ := z.exists_gauge valid vanishes one_pos le_rfl (half_lt_self area)
  obtain ⟨g, heavy, -⟩ := gauge 1 one_pos
  have one : Near Λ A₀ δ₀ := fun _ _ y w n => (near _ (.inl rfl) y w n).trans (min_le_right ..)
  have two (A) (m : A ∈ 𝒜) : Near Λ A δ := fun _ _ y w n => (near _ (.inr m) y w n).trans (min_le_left ..)
  obtain ⟨R⟩ := z.room valid vanishes tame one heavy.valid.finite_letters (show 0 < 1 ^ 2 * (ζ.area / 2) by positivity)
  exact ⟨_, _, _, R, heavy, R.near one, fun A m => ⟨fun _ _ y w n => two A m y w (g.tube y w n), R.near (two A m)⟩⟩

theorem eventually_holds (A : 𝓜.Fn.Sub Unit) (d : 0 < δ) (q : Question 𝓜.v) : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V)
    (l : Filter 𝓢.B.Rat), Steady l (𝓢.old A) δ → ∀ Y, ∀ᶠ y in l, q.Holds (𝓢.plainType y.type) Y := by
  obtain ⟨p, fills⟩ := q.fills
  obtain ⟨η, e, slack⟩ := exists_pos_mul_lt (sub_pos.2 fills) (q.n * 2)
  let q' : Question 𝓜.v := { q with δ := q.δ - q.n * 2 * η, fills := ⟨p, by linarith⟩ }
  obtain ⟨Γ, Λ, m, R, heavy, close, near⟩ := exists_room tame d₀ ((Set.finite_range q.K).insert A) (lt_min d e)
  obtain ⟨t, 𝓑, faithful, lists⟩ := R.lists
  obtain ⟨t', whole, sub⟩ := ((tame {q'}).and (eventually_ge_atTop t)).exists
  filter_upwards [eventually_plain faithful, eventually_plain whole, eventually_special t' 3] with x faithful whole fixed 𝓢 M l steady Y
  have c := 𝓢.toOver.carries
  obtain ⟨list, right, triangular⟩ := lists 𝓢.old 𝓢.keeps_const 𝓢.B (faithful 𝓢) (fun y => Answers t' (𝓢.plainType y.type) Y) fun Y' =>
    (fixed 𝓢 ![Y, ⊤, Y']).imp fun y h => ⟨h 0, fun q m => h 1 q (sub m), fun q m => h 2 q (sub m)⟩
  filter_upwards [eventually_all.2 fun j => steady (𝓢.old (q.K j), q.sub (B := 𝓢.plain) Y) η e] with y steady
  by_contra wrong
  let f (τ : 𝓢.B.Test → ℝ) := ∑ j, τ (𝓢.old (q.K j), q.sub (B := 𝓢.plain) Y)
  have continuous : Continuous f := by fun_prop
  obtain ⟨b, u, finite, order, zero, top⟩ := exists_order (dense_finite_top 𝓢.field_eq)
    (𝓢.B.isCompact_types.inter_right (isClosed_le (continuous_const (y := rk (q.sub (B := 𝓢.plain) Y) - q'.δ)) continuous)) Set.inter_subset_left
    (𝓢.B.isCompact_types.inter_right (isClosed_le continuous (continuous_const (y := f y.type + q.n * 2 * η)))) Set.inter_subset_left
    fun τ ⟨_, (a : _ ≤ f τ)⟩ τ' ⟨_, (b : f τ' ≤ _)⟩ l => wrong (show _ ≤ q.δ + f y.type by
      linarith [show f τ ≤ f τ' from Finset.sum_le_sum fun _ _ => l _, show q'.δ = q.δ - q.n * 2 * η from rfl])
  refine (R.volume_map 𝓢).not_ge (add_le_of_triangular (y' := y) ⟨heavy.valid.map c, R.heavy.valid.map c⟩ ⟨heavy.old M, R.heavy.old M⟩
    ((Cell.letters_map ..).trans_le (Finsupp.mapDomain_mono R.le₁)) (R.apart_map 𝓢.old) (c.finite_letters R.finite) finite triangular order
    (fun w n => top.self_of_nhdsSet _ ⟨⟨_, rfl⟩, ?_⟩ w rfl) fun i w n => zero.self_of_nhdsSet _ ⟨⟨_, rfl⟩, ?_⟩ w rfl)
  · refine (Finset.sum_le_sum (g := fun j => y.type (𝓢.old (q.K j), q.sub (B := 𝓢.plain) Y) + 2 * η) fun j _ => ?_).trans_eq (by simp [f, Finset.sum_add_distrib, mul_assoc])
    have gap : w.centre.gap y (𝓢.old (q.K j)) ≤ η := ((near _ (.inr ⟨j, rfl⟩)).1.old y w n).trans (min_le_right ..)
    linarith [steady j w.centre w.toPt (((near A (.inl rfl)).1.old y w n).trans (min_le_left ..)) w.centre_le,
      (abs_le.1 ((w.centre.abs_type_sub_gap y _ (q.sub (B := 𝓢.plain) Y)).trans gap)).2]
  · exact sub_le_iff_le_add'.2 (whole 𝓢 ((list i).restrict 𝓢.old 𝓢.keeps_const) (w.restrict 𝓢.old 𝓢.keeps_const) Y (close.old (list i) w n)
      (right i) q' (by simp))

theorem eventually_steady (A : 𝓜.Fn.Sub Unit) (d : 0 < δ) (t : Finset (Question 𝓜.v)) : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V)
    (l : Filter 𝓢.B.Rat), Steady l (𝓢.old A) δ → ∀ Y, ∀ᶠ y in l, Answers t (𝓢.plainType y.type) Y :=
  (t.eventually_all.2 fun q _ => eventually_holds tame d₀ A d q).mono fun _ h 𝓢 M l s Y => t.eventually_all.2 fun q m => h q m 𝓢 M l s Y

end Lists

variable (contacts : 𝓜.v.HasContacts) (A : 𝓜.Fn.Sub Unit) (d : 0 < δ)
include contacts d

theorem eventually_generic (C : 𝓜.Fn.Sub Unit) {Y : 𝓜.Fn.Sub Unit} (c : 𝓜.v.const Y) {b : ℝ} (lt : b < exc Y C) : ∀ᶠ x in sound W σ,
    ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V) (l : Filter 𝓢.B.Rat), Steady l (𝓢.old A) δ → ∀ᶠ y in l, b ≤ y.type (𝓢.old C, 𝓢.B.c (𝓢.old Y)) := by
  obtain ⟨_, A₀, δ₀, d₀, tame⟩ := exists_tame contacts
  obtain ⟨t, h⟩ := (eventually_le_type (𝓜.field_eq.ge trivial) c lt).exists
  filter_upwards [eventually_plain h, eventually_steady tame d₀ A d t] with x h k 𝓢 M l s
  exact (k 𝓢 M l s ⊤).mono fun y => h 𝓢 (y.restrict 𝓢.old 𝓢.keeps_const).toPt

theorem eventually_sharp : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (M : Multiplicity 𝓢.V) (l : Filter 𝓢.B.Rat) [l.NeBot], Steady l (𝓢.old A) δ →
    M.Sharp l (𝓢.old A) δ := by
  obtain ⟨_, A₀, δ₀, d₀, tame⟩ := exists_tame contacts
  obtain ⟨Γ, Λ, m, R, heavy, -, near⟩ := exists_room tame d₀ (Set.finite_singleton A) d
  obtain ⟨t, 𝓑, faithful, lists⟩ := R.lists
  filter_upwards [eventually_plain faithful, eventually_steady tame d₀ A d t] with x faithful h 𝓢 M l _ s
  have c := 𝓢.toOver.carries
  have thick {Γ m} (h : HasStableMass 𝓜.v Γ m) (l : Γ.letters ≤ R.a) (n : Near Γ A δ) : M.Thick 𝓢.B (𝓢.old A) δ (R.a.mapDomain (Cell.image 𝓢.old)) (Γ.map 𝓢.old) m :=
    ⟨h.valid.map c, (Cell.letters_map ..).trans_le (Finsupp.mapDomain_mono l), h.old M, n.old⟩
  exact ⟨_, _, _, _, _, _, _, thick heavy R.le₁ (near A rfl).1, thick R.heavy (le_add_self.trans R.apart) (near A rfl).2,
    c.finite_letters R.finite, R.apart_map 𝓢.old, R.volume_map 𝓢, fun S mem =>
    (lists 𝓢.old 𝓢.keeps_const 𝓢.B (faithful 𝓢) (· ∈ S) fun Y => (Eventually.and mem ((h 𝓢 M l s ⊤).and (h 𝓢 M l s Y))).exists).imp fun y h => ⟨fun i _ => h.1 i, h.2⟩⟩

end SteinbergRankThree.Gauss
