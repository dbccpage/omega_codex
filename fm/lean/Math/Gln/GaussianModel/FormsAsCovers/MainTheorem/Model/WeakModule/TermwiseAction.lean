import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)
open EvenSiteBaseChange (op_smul_mulVec pad_eq span_pad value)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {𝕋 : EvenSiteBaseChange Y} {a b : Deg H} {F : Type} [OpField F] [Consts Y.C F] {Z : X.Over} {D : P → ℝ} {s : Y.Ring}

local notation "𝐡" => Tests.Space.polar H

section
variable (c : Change Y.K Y.F Z.K Z.F) (same : ∀ s, c.hom (Y.change.hom s) = Z.change.hom s)

def spread : Y.Ring →+* Z.Ring := (UltraPower.map late c.hom).toRingHom.compLeft ℕ

include same

theorem spread_chart {n Q s} (m : s ∈ (Y.variety n).𝒜 Q) : UltraPower.map late c.hom s ∈ (Z.variety n).𝒜 Q :=
  have e (Y : X.Over) D j : (Y.variety n).pad D j = Y.change.hom '' (X.chart n).variety.pad D j := (X.chart n).pad_map ..
  Powers.BaseChange.mem (j := c.j) (X := (Y.variety n).toPads) (Y := (Z.variety n).toPads) ⟨c.hom, c.const, fun _ => same _, rfl, rfl,
    fun D j => (e ..).trans (((congrArg (c.hom '' ·) (e Y D j)).trans (image_image c.hom Y.change.hom _)).trans (image_congr fun s _ => same s)).symm, c.excess⟩ (Y.variety n).axioms m

open Tests Tests.Sec in
theorem spread_mem (m : s ∈ Y.all.sec D) : spread c s ∈ Z.all.sec D := by
  obtain rfl | ⟨U, Q, q, le, m⟩ := m
  · exact .inl (map_zero _)
  obtain ⟨R, r, pos⟩ : ∃ R, X.Near X.first R ∧ 0 ≤ R :=
    let ⟨_, r⟩ := X.exists_near X.isConvex_first; ⟨_, sup_eq_left.2 X.isBig_first.nonneg ▸ r.sup .zero, le_sup_right⟩
  let N (j : ℕ) n := ((1 / (j + 1) : ℚ) : ℝ) • R n
  replace pos j n : 0 ≤ N j n := smul_nonneg (by positivity) (pos n)
  obtain ⟨J, top, frac⟩ := Tests.Tower.exists_slow (F := fun n j => Cover.Model.IsFraction (Y.tower.X n) (s n) (Q n) (N j n) j)
    (fun n => ⟨1, 1, Tests.Sec.one_mem_𝒜 (pos 0 n), by simp⟩) fun j => by
      have k : Y.tower.Near _ (N j) := r.smul (t := fun _ => 1 / (j + 1)) (fun _ => by positivity) tendsto_const_nhds
      filter_upwards [(ENNReal.Tendsto.const_mul (a := 2 ^ j) (m k).comap (by simp)).eventually_lt (ENNReal.tendsto_ofReal (Y.tower.tendsto k))
        ((mul_zero _).trans_lt (ENNReal.ofReal_pos.2 (X.isBig_first.smul (by positivity)).pos))] with n k
      exact exists_const_fraction (pos j n) (by rwa [Rk_Γ])
  refine Z.sec_le le (Cover.Model.mem_sec_of_fractions (T := Z.tower) (N := fun n => N (J n) n) q (show X.Near 0 _ from zero_smul ℝ X.first ▸ r.smul (t := fun n => 1 / (J n + 1)) (fun _ => by positivity)
    (by push_cast; exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top)) top fun n => ?_)
  obtain ⟨σ, t, x, small, y⟩ := frac n
  replace y := spread_chart c same y
  obtain ⟨t, rfl⟩ := UltraPower.mk_surjective late t
  refine ⟨σ.map (UltraPower.map late c.hom).toRingHom, UltraPower.map late c.j (.mk late t), spread_chart c same x, (OpHom.rank_map ..).trans_le small, mem_of_eq_of_mem (.symm ?_) y⟩
  refine (map_mul (UltraPower.map late c.hom) ..).trans (congrArg _ ((map_sub (UltraPower.map late c.hom) ..).trans (congrArg _ ?_)))
  change UltraPower.map late c.hom (emb _ (UltraPower Y.F late) (UltraPower.mk late t)) = emb _ (UltraPower Z.F late) _
  simp only [emb_mk, UltraPower.map_mk, c.const]

end

namespace Conversion
variable (C : Conversion Y F) (A : Action G (emb Y.C F)) [C.Fits A] (big : X.IsBig H)

variable (Y) in
def toFlat : Change Y.K Y.F Y.flat.K Y.flat.F := ((Change.ultra Y.K Y.F late).trans (.ultra _ _ late)).trans (.ultra _ _ late)

def extend : Change Y.K Y.F C.Y'.K C.Y'.F := (((Change.ultra Y.K Y.F late).trans (.ultra _ _ late)).trans C.change).trans (.ultra _ _ late)

theorem extend_eq (s) : C.extend.hom (Y.change.hom s) = C.Y'.change.hom s := congrArg (UltraPower.diag late) (C.embed s)

theorem terms (m : s ∈ Y.all.sec ↑(b - a)) : (C.rows A big).act a b (spread C.extend s) = (C.wide A big).act a b (Y.flat.fn (spread (toFlat Y) s)) := by
  have new {D s} := spread_mem (D := D) (s := s) C.extend C.extend_eq
  have old {D s} m : _ ∈ Y.wide.sec D := fn_mem_wideSec (spread_mem (D := D) (s := s) (toFlat Y) (fun _ => rfl) m)
  have mem {D Q} {s : Y.Ring} (q : X.Near D Q) (m : ∀ n, s n ∈ (Y.variety n).𝒜 (Q n)) : s ∈ Y.all.sec D := (Tests.Tower.mem_sec (T := Y.tower) q).2 (.of_mem m)
  have key {D Q} {s : Y.Ring} {a b : Deg H} (q : X.Near D Q) (m : ∀ n, s n ∈ (Y.variety n).𝒜 (Q n)) (l : a.1 + D ≤ b.1) :
      (C.rows A big).act a b (spread C.extend s) = (C.wide A big).act a b (Y.flat.fn (spread (toFlat Y) s)) := by
    have k := mem q m
    obtain ⟨t, rfl, lim⟩ : ∃ t : ℕ → ℕ → Y.F, (fun n => UltraPower.mk late (t n)) = s ∧ ∀ n, Tendsto (fun k => {t n k}) late ((Y.variety n).sections (Q n)) := by
      obtain ⟨t, rfl⟩ := (UltraPower.mk_surjective late).comp_left s
      exact ⟨t, rfl, fun n => (Y.variety n).axioms.mk_mem_iff.1 (m n)⟩
    have e : Y.flat.fn (spread (toFlat Y) fun n => UltraPower.mk late (t n)) = Y.seq fun q _ => UltraPower.diag late (t q.1 q.2.1) :=
      congrArg Y.flat.fn (funext fun n => UltraPower.map_mk ..)
    exact (C.slow A big (x := fun q => C.change.hom (Y.embed (t q.1 q.2.1))) (fun n => ⟨_, lim n, fun _ => Submodule.subset_span ⟨_, ⟨_, rfl, rfl⟩, rfl⟩⟩) q (new k)
      (congrArg C.Y'.fn (funext fun n => UltraPower.map_mk ..)) (.of_forall fun _ => rfl) (e ▸ old k) l).trans (congrArg _ e.symm)
  obtain rfl | ⟨D, Q, q, l, k⟩ := id m
  · have x := (C.rows A big).add (a := a) (b := b) (zero_mem _) (zero_mem _); have y := (C.wide A big).add (a := a) (b := b) (zero_mem _) (zero_mem _)
    rw [add_zero, left_eq_add] at x y
    simp only [_root_.map_zero, x, y]
  obtain ⟨N, τ, n, x, y, u⟩ := exists_narrow_terms q ((Tests.Tower.mem_sec q).2 k)
  have o : τ ∈ Y.all.sec ↑(a - a) := by rw [sub_self]; exact mem n x
  obtain ⟨W, inv⟩ : ∃ W, (C.wide A big).act a a (Y.flat.fn (spread (toFlat Y) τ)) * (C.wide A big).act a a W = (C.wide A big).act a a 1 := by
    obtain ⟨σ, den, β, fat, e⟩ := exists_den big (old (mem n x))
    replace u : IsUnit (Y.flat.fn (spread (toFlat Y) τ)) := (congrArg IsUnit (UltraPower.map_mk ..)).mp (u.map (UltraPower.map late (UltraPower.map late (toFlat Y).hom)))
    obtain ⟨w, k, inv⟩ := IsDen.exists_inv big ⟨fat, e ▸ u.mul den.2⟩
    exact ⟨Y.seq σ * w, by rw [(C.wide A big).mul' (fun h _ => h) (s := Y.seq σ * w) (by simpa using! mul_mem_wideSec (den.1.mem big (zero_mem (convex P).Convex)) k) (old o), ← mul_assoc, e, inv]⟩
  rw [← (C.rows A big).mul_one (new m), C.one A big le_rfl, ← C.wide_steady A big (Y.all.one_mem_sub a), ← (C.wide A big).mul_one (old m), show Y.seq (fun _ => 1) = 1 from map_one Y.seq,
    ← inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (C.wide A big).mul' (fun h _ => h) (old o) (old m), ← key n x (add_zero _).le, (C.rows A big).mul' (fun h _ => h) (new o) (new m),
    ← _root_.map_mul, ← _root_.map_mul, ← _root_.map_mul, key (add_zero D ▸ q.add n) y (le_sub_iff_add_le'.1 l)]

theorem fixed {f : Y.F} (m : (fun _ => UltraPower.diag late f) ∈ Y.all.sec ↑(b - a)) :
    (C.rows A big).act a b (spread C.extend fun _ => UltraPower.diag late f) = (A.R.act a b fun _ => UltraPower.diag late f).map C.values :=
  (C.terms A big m).trans (.trans (congrArg _ (congrArg Y.flat.fn (funext fun _ => UltraPower.map_mk (toFlat Y).hom fun _ => f))) (C.wide_steady A big m))

end Conversion

end FormsAsCovers.Summit.Weak
