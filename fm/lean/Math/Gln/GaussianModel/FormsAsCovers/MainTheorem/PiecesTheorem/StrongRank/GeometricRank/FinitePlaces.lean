import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Modules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RoundScale

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory Filter Topology Transport RamanujanBound Tests.Filtration Tests.Mods
open Grand.Limit (Divisors IsConvex majorant)

variable {P R : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W B h a g : Deg H} {Ω : Set P} [Ring R] [BigLength R]

theorem div_of_deg (g : Deg H) : g.1 ∈ (convex P).Div :=
  g.2.elim fun c k => (add_mem_cancel_left (Submodule.smul_mem _ c (Tests.Space.mem_div H.2))).1 (Tests.Space.mem_div k.1)

theorem has_part [NeZero d] [Algebra ℚ R] {E : (Y.all.axes H).Mod R} (sees : Generic.SeesOnly Y z Ω) (am : IsAmple (Y.all.rich H) h) (has : (Generic.kind Y z W).Has h E)
    (mem : B.1 ∈ Set.Icc 0 W.1) (same : ∀ p ∈ Ω, W.1 p ≤ B.1 p) : (Generic.kind Y z B).Has h E := by
  obtain ⟨thick, away⟩ := Generic.isAway_of am has
  have pos : 0 ≤ (W - B).1 := sub_nonneg.2 mem.2
  have zero := sees R (a := W - B) (b := W - B) pos pos (by rw [inf_idem]; exact div_of_deg (W - B))
    (fun p => (min_self _).trans (sub_eq_zero.2 ((same p p.2).antisymm (mem.2 p)))) _
    ⟨(Y.narrow H).triClass.ext₃ (ext_res ((Y.all.cox H).form (W - B)) E) thick (thick.tw _), (avoidsClass _).ext₃ (Descent.ext_cone _) away (away.twist _)⟩ (Grand.GradedComplexes.nil_cone ..) (Grand.GradedComplexes.nil_cone ..)
  have kills := Generic.kills_iff.2 (has.kill _ rfl)
  rw [← add_sub_cancel B W, (Y.all.cox H).form_add mem.1 pos, Grand.GradedComplexes.kills_mul] at kills
  replace zero : Avoids ((Y.all.cox H).form (W - B)) E.obj := avoids_iff.2 ((ObjectProperty.ι _).map_isZero zero)
  replace kills := zero.eq_zero kills
  exact ⟨has.thick, fun _ e => e ▸ (Generic.kills_iff (y := (Y.all.cox H).form B)).1 kills, has.unit⟩

theorem has_larger {E : (Y.all.axes H).Mod R} [NeZero d] [Algebra ℚ R] (has : (Generic.kind Y z B).Has h E) (pos : 0 ≤ B.1) (le : B.1 ≤ W.1) : (Generic.kind Y z W).Has h E :=
  ⟨has.thick, fun _ e => e ▸ Generic.kills_iff.1 ((Generic.kills_iff.2 (has.kill _ rfl)).of_dvd
    ⟨_, (congrArg _ (add_sub_cancel B W).symm).trans ((Y.all.cox H).form_add pos (sub_nonneg.2 le))⟩), has.unit⟩

variable {V : GrMod (Y.all.deg H) (ModuleCat.{0} R)} {κ : Robustness.Ranks.Kind (Y.all.deg H)}

omit [BigLength R] in
variable (V) in
theorem act_of {b c s t} (m : s ∈ Y.all.sec ↑(b - a : Deg H)) (k : t ∈ Y.all.sec ↑(c - b : Deg H)) :
    V.act a c (Y.all.of (c - a) (t * s)) = V.act a b (Y.all.of (b - a) s) ≫ V.act b c (Y.all.of (c - b) t) := by
  rw [of_mul k m (sub_add_sub_cancel ..), Generic.act_comp V (of_mem ..)]

theorem injective_pow (weak : Generic.IsWeak (Y.all.rich H) κ h V) {y s} (unit : y ∈ κ.unit) (cv : y.g ∈ (Y.all.rich H).nef) (m : s ∈ Y.all.sec y.g) (eq : Y.all.of y.g s = y.x) (k : ℕ) :
    s ^ k ∈ Y.all.sec ↑(k • y.g) ∧ ∀ a ∈ (Y.all.rich H).nef, Function.Injective (V.act a (a + k • y.g) (Y.all.of (a + k • y.g - a) (s ^ k))) := by
  induction k with
  | zero => rw [zero_smul, pow_zero]; exact ⟨Y.all.one le_rfl, fun a _ => by rw [add_zero, sub_self, of_one, V.act_one]; exact fun _ _ => id⟩
  | succ k ih =>
    refine ⟨by rw [pow_succ, succ_nsmul]; exact Y.all.mul ih.1 m, fun a nef => ?_⟩
    rw [pow_succ', succ_nsmul, ← add_assoc, act_of V (b := a + k • y.g) (by simpa using ih.1) (by simpa using m), add_sub_cancel_left _ y.g, eq]
    exact (weak.unit (add_mem nef (nsmul_mem cv k)) y unit rfl).1.comp (ih.2 a nef)

set_option maxHeartbeats 800000 in
theorem weak_kills_of (weak : Generic.IsWeak (Y.all.rich H) κ h V) (fading : Generic.HasNarrowDenominators X z.1 Ω) {y} (kind : κ = { Generic.kind Y z W with unit := {y, (Y.all.cox H).form z} })
    (cz : IsConvex z.1 ∧ 0 ≤ z.1) (large : IsConvex h.1 ∧ ∃ δ > (0 : ℝ), δ • majorant ≤ h.1) (pos : 0 ≤ W.1 ∧ 0 ≤ g.1) (le : ∀ p ∈ Ω, W.1 p ≤ g.1 p)
    (nef : IsConvex a.1 ∧ IsConvex (a + W).1 ∧ IsConvex (a + g).1) (cy : IsConvex y.g.1) {j : ℕ} (dom : IsConvex (j • y.g + (g - W)).1) : V.act a (a + g) (Y.all.of g 1) = 0 := by
  subst kind
  obtain ⟨ch, δ, δ0, large⟩ := large
  refine ModuleCat.hom_ext (LinearMap.range_eq_bot.1 (weak.solid nef.2.2 (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε ε0 => ?_))))
  obtain ⟨θ, thick, θ0 : 0 < θ⟩ := ((weak.thick (c := a + g) nef.2.2 ε0).and self_mem_nhdsWithin).exists
  obtain ⟨k, eff⟩ := fading (W - g).1⁺ (Tests.Space.sup_div (div_of_deg (W - g)) (zero_mem _)) (fun p m => posPart_eq_zero.2 (sub_nonpos.2 (le p m))) _ (mul_pos θ0 δ0)
  obtain ⟨⟨t, unit, broad⟩, s, ms, eq⟩ := And.intro (eff Y) (exists_of y.mem)
  have less : (θ * δ) • majorant ≤ θ • h.1 := by grw [mul_smul, large]
  have narrow : t ∈ Y.all.sec ↑(θ • h) := one_mul t ▸ broad.mem (Divisors.smul_mem θ0.le ch) ((zero_add _).trans_le ((sub_le_self _ (posPart_nonneg _)).trans less)) (Y.all.one le_rfl)
  obtain ⟨⟨m₁, first⟩, m₂, second⟩ := And.intro (injective_pow weak (.inl rfl) cy ms eq j) (injective_pow weak (.inr rfl) cz.1 (Y.all.one cz.2) (ite_eq_left cz.2).symm k)
  have top : a + g + θ • h ∈ (Y.all.rich H).nef := add_mem (S := PointedCone ℝ _) nef.2.2 ((Y.all.rich H).nef.smul_mem θ0.le ch)
  replace first := first _ top
  replace second := second _ (add_mem top (nsmul_mem (S := (Y.all.rich H).nef) cy j))
  have deep : s ^ j * t ∈ Y.all.sec ↑(a + g + θ • h + j • y.g + k • z - (a + W)) := broad.mem (((dom.add (ch.const_mul θ0.le)).add (cz.1.const_mul k.cast_nonneg)).congr fun _ => by simp; ring)
    (by grw [less, ← le_posPart, ← le_posPart]; exact le_of_eq (by ext; simp; ring)) m₁
  have zero := act_of V (a := a) (Y.all.one (by simpa using pos.1)) deep
  rw [add_sub_cancel_left a W, show Y.all.of W 1 = _ from (ite_eq_left pos.1).symm] at zero
  replace zero := zero.trans ((congrArg (· ≫ _) (weak.kill nef.1 _ rfl nef.2.1)).trans Limits.zero_comp)
  have same {s u v} (m : s ∈ Y.all.sec u) (e : u = v) : s ∈ Y.all.sec v := e ▸ m
  have one : (1 : Y.Ring) ∈ Y.all.sec ↑(a + g - a) := Y.all.one (by simpa using pos.2)
  have two : t * 1 ∈ Y.all.sec ↑(a + g + θ • h - a) := same (Y.all.mul narrow one) (by push_cast; abel)
  rw [mul_assoc, ← one_mul (s ^ j * _), act_of V (b := a + g + θ • h + j • y.g) (same (Y.all.mul m₁ two) (by push_cast; abel)) (by simpa using m₂),
    act_of V two (by simpa using m₁), act_of V one (by simpa using narrow), add_sub_cancel_left a g, add_sub_cancel_left _ (θ • h)] at zero
  rw [one_pow] at second
  refine le_trans (le_trans (QuaternionForms.Gauge.mono_left _ ?_) le_self_add) (thick _ ⟨_, t, narrow, unit, rfl⟩ (of_mem ..))
  rintro _ ⟨v, rfl⟩
  exact (map_eq_zero_iff _ first).1 ((map_eq_zero_iff _ second).1 congr($zero v))

theorem weak_kills (weak : Generic.IsWeak (Y.all.rich H) κ h V) (fading : Generic.HasNarrowDenominators X z.1 Ω) {y} (kind : κ = { Generic.kind Y z W with unit := {y, (Y.all.cox H).form z} })
    (cz : IsConvex z.1 ∧ 0 ≤ z.1) (large : IsConvex h.1 ∧ ∃ δ > (0 : ℝ), δ • majorant ≤ h.1) (pos : 0 ≤ W.1 ∧ 0 ≤ g.1) (le : ∀ p ∈ Ω, W.1 p ≤ g.1 p)
    (nef : IsConvex a.1 ∧ IsConvex (a + g).1) (cy : IsConvex y.g.1) {j : ℕ} (dom : IsConvex (j • y.g + (g - W)).1 ∧ IsConvex (j • y.g + W).1) : V.act a (a + g) (Y.all.of g 1) = 0 := by
  obtain ⟨s, ms, eq⟩ := exists_of y.mem
  obtain ⟨m, inj⟩ := injective_pow weak (kind ▸ .inl rfl) cy ms eq j
  have more := cy.const_mul j.cast_nonneg
  have zero := weak_kills_of (a := a + j • y.g) weak fading kind cz large pos le
    ⟨(nef.1.add more).congr (by simp), (nef.1.add dom.2).congr (by simp [add_assoc]), (nef.2.add more).congr (by simp [add_right_comm])⟩ cy dom.1
  have one := act_of V (a := a) (b := a + j • y.g) (c := a + j • y.g + g) (by simpa using m) (Y.all.one (by simpa using pos.2))
  rw [add_sub_cancel_left _ g, zero, Limits.comp_zero, add_right_comm, one_mul, ← mul_one (s ^ j), act_of V (b := a + g) (Y.all.one (by simpa using pos.2)) (by simpa using m),
    add_sub_cancel_left a g] at one
  exact ModuleCat.hom_ext (LinearMap.ext fun v => (map_eq_zero_iff _ (inj (a + g) nef.2)).1 congr($one v))

end FormsAsCovers.Summit.Prime.Strong
