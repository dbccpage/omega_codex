import Gln.GaussianModel.Ramanujan.Cycles.Devissage
import Gln.GaussianModel.Ramanujan.Cycles.Jacobian.MinkowskiCount
import Gln.GaussianModel.Ramanujan.Cycles.Jacobian.ConnectingSubvarieties
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedPoints
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

namespace RamanujanBound.Jacobian

open Variety Filter Module CategoryTheory Pointwise

variable {k : Type} [Field k] {X : Variety k} {x y : X.Point} {g h : X.G} {a t : X.A} {I J : Ideal X.A} {B : Type*} [AddCommGroup B]
  {l : X.Mod → B} {S : Set X.Point} {V : X.Mod}

theorem isExt_quot [X.Homog I] [X.Homog J] (s : X.Form) (e : ∀ a, a ∈ I ↔ a * s.val ∈ J) :
    Mod.IsExt ((X.O.quot I).twist (-s.deg)) (X.O.quot J) (X.O.quot (Ideal.span {s.val} ⊔ J)) := by
  refine ⟨⟨I.mapQ J (.toSpanSingleton _ _ s.val) fun a => (e a).1, ?_⟩, ⟨Submodule.factor le_sup_right, ?_⟩,
    (injective_iff_map_eq_zero _).2 ?_, ?_, Submodule.factor_surjective le_sup_right⟩
  · rintro g _ ⟨a, h, rfl⟩
    exact ⟨a * s.val, X.mul_mem h s.mem (by abel), rfl⟩
  · rintro g _ ⟨a, h, rfl⟩
    exact ⟨a, h, rfl⟩
  · rintro ⟨a⟩ z
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((e a).2 (Ideal.Quotient.eq_zero_iff_mem.1 z))
  · refine LinearMap.exact_of_comp_of_mem_range ?_ ?_
    · ext
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton'.2 ⟨1, rfl⟩))
    rintro ⟨a⟩ z
    obtain ⟨b, c, h, rfl⟩ := Ideal.mem_span_singleton_sup.1 (Ideal.Quotient.eq_zero_iff_mem.1 z)
    exact ⟨I.mkQ b, Ideal.Quotient.eq.2 (by simpa)⟩

theorem on_quot [X.Homog I] (h : X.zeros I ⊆ S) : (X.O.quot I).IsCoherentSupportedIn S := .of_finite (supp_quot_ring.trans_subset h)

abbrev divisor (x : X.Point) (s : X.Form) : X.Mod := X.O.quot (Ideal.span {s.val} ⊔ x.ideal)

theorem divisor_eq (hl : IsAdditive (.Ici x) l) {s : X.Form} (hs : s.val ∉ x.ideal) : l (divisor x s) = l x.sheaf - l (x.sheaf.twist (-s.deg)) :=
  eq_sub_of_add_eq' (hl.ext x.over.on (isExt_quot (I := x.ideal) s fun a => by simp [x.isPrime.mul_mem_iff_mem_or_mem, hs])).symm

theorem null_of_lt [X.Homog I] (my : IsMax y) (h : y.ideal < I) : X.Null (X.O.quot I) :=
  (on_quot fun z (hz : I ≤ z.ideal) => my.not_lt (b := z) (h.trans_le hz)).null

variable [X.Projective]

theorem twist_point (hl : IsAdditive (.Ici y) l) (my : IsMax y) (g : X.G) : l (y.sheaf.twist g) = l y.sheaf := by
  have null (s : X.Form) (h : s.val ∉ y.ideal) : X.Null (divisor y s) := null_of_lt my (by simpa)
  have key {l : X.Mod → B} (hl : IsAdditive (.Ici y) l) {g} : g ∈ y.cone → l y.sheaf = l (y.sheaf.twist (-g)) := fun ⟨a, ha, ay⟩ =>
    sub_eq_zero.1 ((divisor_eq hl (s := ⟨g, a, ha⟩) ay).symm.trans (hl.null (null _ ay)))
  obtain ⟨h, hh⟩ := X.exists_ample
  obtain ⟨a, b, -, ha, -, hb, rfl⟩ := hh.exists_sub g
  rw [key (hl.twist _) (ha y), key hl (hb y), hl.twist_twist y.over.on, show a - b + -a = -b by abel]

theorem twist_finite (hl : IsAdditive S l) (o : V.IsCoherentSupportedIn S) (max : ∀ y ∈ X.supp V, IsMax y) (g : X.G) : l (V.twist g) = l V := by
  refine sub_eq_zero.1 (((hl.twist g).sub hl).mem o ⊥ fun y hy e => sub_eq_zero.2 ?_)
  have hl := hl.mono (T := .Ici y) fun _ h => o.supp (mem_supp_of_le hy h)
  rw [hl.twist_twist y.over.on, twist_point hl (max y hy), twist_point hl (max y hy)]

theorem finite_values (hl : IsAdditive S l) (max : ∀ y ∈ S, IsMax y) (I : Ideal X.A) (hI : X.Homog I) (sub : X.zeros I ⊆ S) :
    ∃ T : Finset B, ∀ J [X.Homog J], I ≤ J → l (X.O.quot J) ∈ T := by
  classical
  induction I using WellFoundedGT.induction with | _ I ih
  by_cases irr : X.irr ≤ I
  · exact ⟨{0}, fun J _ h => by simpa using hl.null (on_quot fun z hz => z.relevant (irr.trans (h.trans hz))).null⟩
  by_cases! prime : ∀ s t : X.Form, s.val * t.val ∈ I → s.val ∈ I ∨ t.val ∈ I
  · have := isPrime_of_forms (I := I) (fun e => irr (e ▸ le_top)) prime
    refine ⟨{l (X.O.quot I), 0}, fun J _ h => ?_⟩
    obtain rfl | h := h.eq_or_lt
    · simp
    · simp [hl.null (null_of_lt (max ⟨I, irr⟩ (sub (le_refl I))) h)]
  obtain ⟨s, t, st, hs, ht⟩ := prime
  have step {s : X.Form} (hs : s.val ∉ I) := @ih (.span {s.val} ⊔ I) (by simpa) inferInstance ((zeros_anti le_sup_right).trans sub)
  obtain ⟨T, hT⟩ := step hs
  obtain ⟨U, hU⟩ := step ht
  refine ⟨U + T, fun J _ h => ?_⟩
  have le : Ideal.span {t.val} ⊔ I ≤ J.colon (Ideal.span {s.val}) :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_colon_span_singleton.2 (mul_comm s.val _ ▸ h st))) (h.trans Ideal.le_colon)
  have o := on_quot ((zeros_anti (le_sup_right.trans le)).trans sub)
  rw [hl.ext (on_quot ((zeros_anti h).trans sub)) (isExt_quot s fun _ => Ideal.mem_colon_span_singleton),
    twist_finite hl o fun y hy => max y (o.supp hy)]
  exact Finset.add_mem_add (hU _ le) (hT _ (sup_le_sup_left h _))

theorem additive_euler : IsAdditive S fun V : X.Mod => V.euler 0 :=
  ⟨fun h => Mod.euler_of_null h 0, fun _ _ o i e s => (ShortExact.of_exact i e s).euler o.coherent 0⟩

theorem euler_point [IsAlgClosed k] (my : IsMax y) : y.sheaf.euler 0 = 1 := by
  obtain ⟨h, hh, -⟩ := X.exists_polarises_generated
  obtain ⟨n, good, gen⟩ := ((hh.eventually_good y.sheaf 0).and (hh.ample.eventually_generated 0)).exists
  obtain ⟨b, hb, b_y⟩ := gen y
  rw [← twist_point additive_euler my (n • h), Mod.euler_twist, good.euler, Nat.cast_eq_one]
  refine finrank_eq_one ⟨_, b, hb, rfl⟩ (fun e => b_y (Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val e))) ?_
  rintro ⟨_, a, ha, rfl⟩
  exact (Point.exists_ratio my ha hb b_y).imp fun c e => Subtype.ext (Ideal.Quotient.eq.2 e).symm

theorem isMax_of_mem (d : x.dim = 1) (ax : a ∉ x.ideal) (hy : y ∈ X.zeros (.span {a} ⊔ x.ideal)) : IsMax y := by
  rw [mem_zeros, sup_le_iff, Ideal.span_singleton_le_iff_mem] at hy
  have := Point.dim_lt (x := x) (y := y) (lt_of_le_of_ne hy.2 fun e => ax (e ▸ hy.1))
  exact Point.dim_eq_zero.1 (by omega)

theorem divisor_nsmul (hl : IsAdditive (.Ici x) l) (d : x.dim = 1) {s t : X.Form} (hs : s.val ∉ x.ideal) (ht : t.val ∉ x.ideal) {n : ℕ}
    (e : t.deg = n • s.deg) : l (divisor x t) = n • l (divisor x s) := by
  rw [divisor_eq hl ht, e]
  clear e
  induction n with
  | zero => simp [hl.twist_zero x.over.on]
  | succ n ih =>
    rw [succ_nsmul (l _), ← ih, ← twist_finite hl (V := divisor x s) (on_quot (zeros_anti le_sup_right))
      (fun y hy => isMax_of_mem d hs (supp_quot_ring.le hy)) (-(n • s.deg)), divisor_eq (hl.twist _) hs, hl.twist_twist x.over.on, succ_nsmul, neg_add]
    abel

theorem exists_bounded [Infinite k] (hk : ∀ u : kˣ, IsOfFinOrder u) (d : x.dim = 1) (xy : x ≤ y) (my : IsMax y) (hh : X.Polarises h) :
    ∃ M : X.Form, M.val ∉ x.ideal ∧ ∃ᶠ β : ℕ in atTop, ∃ b : X.Form, b.deg = β • h ∧ b.val ∉ x.ideal ∧
      X.zeros ((Ideal.span {b.val} ⊔ x.ideal).colon (Ideal.span {M.val})) ⊆ {y} := by
  obtain ⟨n, n0, gen, pow, cut⟩ := ((eventually_gt_atTop 0).and <| hh.ample.generated.and <| hh.eventually_pow_deg.and <|
    hh.ample.eventually_cut (IsNoetherian.noetherian y.ideal) 0).exists
  rw [zero_add] at cut
  obtain ⟨u, hu, uy, ux⟩ := cut x fun c => by have := Point.dim_eq_zero.2 (my.mono (b := x) c); omega
  have fin : (X.zeros (.span {u} ⊔ x.ideal)).Finite :=
    have zero (z hz) := Point.dim_eq_zero.2 (isMax_of_mem (y := z) d ux hz)
    (finite_top_dim (X.isClosed_zeros _) fun z hz => (zero z hz).le).subset fun z hz => ⟨hz, zero z hz⟩
  obtain ⟨t, ht, tz⟩ := exists_avoid fin fun z _ => gen z
  obtain ⟨v, ⟨hv, vy⟩, vz⟩ := exists_avoid (V := X.deg (n • h) ⊓ y.ideal.restrictScalars k) (fin.inter_of_left (X.zeros y.ideal)ᶜ) fun z hz =>
    (cut z hz.2).imp fun _ => and_assoc.2
  let π := Ideal.Quotient.mkₐ k x.ideal
  have zero {a} : π a = 0 ↔ a ∈ x.ideal := Ideal.Quotient.eq_zero_iff_mem
  let V := (X.deg (n • h)).map π.toLinearMap
  have lift {r : ℕ} {b} (hb : b ∈ V ^ r) : ∃ a ∈ X.deg (r • n • h), π a = b := by
    rw [← Submodule.map_pow] at hb
    refine Submodule.map_mono (p' := X.deg (r • n • h)) ?_ hb
    obtain rfl | r0 := eq_or_ne r 0
    exacts [by simpa [Submodule.one_le] using X.one_mem, (pow r r0).le]
  have H : Pencil V (π t) (π u) := by
    refine ⟨(X.fg_deg _).map _, ⟨t, ht, rfl⟩, ⟨u, hu, rfl⟩, fun c => tz y (by simpa [uy]) (xy (zero.1 c)), mt zero.1 ux, ?_⟩
    have : X.Homog (.span {t}) := X.homog_span (by simpa using ⟨_, ht⟩)
    have : X.Homog (.span {u}) := X.homog_span (by simpa using ⟨_, hu⟩)
    obtain ⟨r, r0, hr⟩ := ((eventually_ne_atTop 0).and (eventually_mem (hh.nsmul n0.ne') (I := .span {t} ⊔ (.span {u} ⊔ x.ideal))
      (fun z c => tz z (le_sup_right.trans c) (by simpa using le_sup_left.trans c)) (n • h))).exists
    refine ⟨r, fun b hb => ?_⟩
    obtain ⟨a, ha, rfl⟩ := lift hb
    rw [succ_nsmul'] at ha
    obtain ⟨p, _, m, rfl⟩ := Ideal.mem_span_singleton_sup.1 (hr a ha)
    obtain ⟨q, c, hc, rfl⟩ := Ideal.mem_span_singleton_sup.1 m
    have mem {w} (hw : w ∈ X.deg (n • h)) (m : π w ∈ ({π t, π u} : Set _)) (p) :
        π (X.O.proj (n • h + r • n • h) (p * w)) ∈ Submodule.span k {π t, π u} * V ^ r := by
      rw [mul_comm p, ← smul_eq_mul w, X.O.proj_add_smul hw, ← Submodule.map_pow, pow r r0]
      exact Submodule.mul_mem_mul (Submodule.subset_span m) (Submodule.mem_map_of_mem (f := π.toLinearMap) (X.O.proj_mem _ p))
    rw [← X.O.proj_of_mem ha]
    simp only [map_add, zero.2 (X.O.proj_mem_of_mem (S := x.ideal) hc _), add_zero]
    exact add_mem (mem ht (by simp) p) (mem hu (by simp) q)
  have : (y.ideal.map π).IsPrime := Ideal.map_isPrime_of_surjective (f := π) Ideal.Quotient.mk_surjective fun _ c => xy (zero.1 c)
  obtain ⟨γ, _, MV, M0, freq⟩ := H.frequently' hk (y.ideal.map π) (fun c => tz y (by simpa [uy]) ((Ideal.mem_quotient_iff_mem xy).1 c))
    (Ideal.mem_map_of_mem π uy) ⟨v, hv, rfl⟩ (Ideal.mem_map_of_mem π vy)
  obtain ⟨M, hM, rfl⟩ := lift MV
  refine ⟨⟨_, M, hM⟩, mt zero.2 M0, (strictMono_mul_right_of_pos n0).tendsto_atTop.frequently (freq.mono ?_)⟩
  rintro β ⟨_, bV, b0, du, dv⟩
  obtain ⟨b, hb, rfl⟩ := lift bV
  refine ⟨⟨_, b, hb⟩, smul_smul .., mt zero.2 b0, fun z hz => ?_⟩
  have mem {w} : (∃ j : ℕ, π b ∣ π M * π w ^ j) → w ∈ z.ideal := by
    rintro ⟨j, ⟨q⟩, e⟩
    exact z.isPrime.mem_of_pow_mem j <| hz <| Ideal.mem_colon_span_singleton.2 <|
      Ideal.mem_span_singleton_sup.2 ⟨q, M * w ^ j - b * q, Ideal.Quotient.eq.1 e, by ring⟩
  exact my.eq_of_ge <| by_contra fun c =>
    vz z ⟨sup_le (by simpa using mem du) (le_sup_right.trans (Ideal.le_colon.trans (X.mem_zeros.1 hz))), c⟩ (mem dv)

variable [IsAddTorsionFree B] [IsAlgClosed k] (hk : ∀ u : kˣ, IsOfFinOrder u) (hl : IsAdditive (.Ici x) l) (d : x.dim = 1) (xy : x ≤ y) (my : IsMax y)

include hk hl d xy my

theorem divisor_eq_zero (ly : l y.sheaf = 0) {s : X.Form} (hh : X.Polarises s.deg) (hs : s.val ∉ x.ideal) : l (divisor x s) = 0 := by
  obtain ⟨M, Mx, freq⟩ := exists_bounded hk d xy my hh
  obtain ⟨T, hT⟩ := finite_values (hl.mono (zeros_anti le_sup_right)) (fun _ => isMax_of_mem d Mx) (.span {M.val} ⊔ x.ideal) inferInstance subset_rfl
  obtain ⟨i, -, j, -, ne, e⟩ := (Nat.frequently_atTop_iff_infinite.1 freq).exists_ne_map_eq_of_mapsTo (f := (· • l (divisor x s))) (by
    rintro β ⟨b, e, bx, sub⟩
    have o := (on_quot sub).twist (-M.deg)
    have z := hl.mem (o.mono (by simpa)) ⊥ fun z hz g => by
      obtain rfl := o.supp hz
      exact (twist_point (hl.mono (by simpa)) my g).trans ly
    beta_reduce
    rw [← divisor_nsmul hl d hs bx e, hl.ext (on_quot (zeros_anti le_sup_right)) (isExt_quot M fun _ => Ideal.mem_colon_span_singleton),
      AddSubgroup.mem_bot.1 z, zero_add]
    exact hT _ (sup_le_sup_left le_sup_right _)) T.finite_toSet
  by_contra c
  exact ne (injective_nsmul_iff_not_isOfFinAddOrder.2 (not_isOfFinAddOrder_of_isAddTorsionFree c) e)

theorem curve {y' : X.Point} (xy' : x ≤ y') (my' : IsMax y') : l y.sheaf = l y'.sheaf := by
  obtain ⟨h, hh, gen⟩ := X.exists_polarises_generated
  obtain ⟨t, ht, tx⟩ := gen x
  let s : X.Form := ⟨h, t, ht⟩
  have key {y} (xy : x ≤ y) (my : IsMax y) : l (divisor x s) = (divisor x s).euler 0 • l y.sheaf := sub_eq_zero.1 <|
    divisor_eq_zero hk (hl.sub (additive_euler.map (zmultiplesHom B (l y.sheaf)))) d xy my (by simp [euler_point my]) (s := s) hh tx
  refine zsmul_right_injective ?_ ((key xy my).symm.trans (key xy' my'))
  have := (Coherent.fwdDiff_euler_pos (M := x.sheaf) .of_finite [h] (by simpa using hh.ample)
    (fun z hz => (Point.dim_anti (x.over.on.supp hz)).trans d.le) ⟨x, by simp, d⟩ (-h)).ne'
  simpa [divisor_eq additive_euler (s := s) tx, fwdDiff]

end RamanujanBound.Jacobian
