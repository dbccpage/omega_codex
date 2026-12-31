import Gln.GaussianModel.RankTwo.Multipliers.Nagata.Schwarz
import Gln.GaussianModel.MaassForms.Variety.Roof.Main

namespace RankTwoForms.Nagata
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Varieties

variable {K L : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {a : Fin 2 → ℝ} {δ ε : ℝ} {X Y : ℕ → Sys (Fun K.k)}

theorem box_up (f : K.Hom L) (x : (fam K u).Box X a) : (fam L u).Box (up f X) a := let ⟨e, h⟩ := exists_changes f u; h ▸ e.box x

theorem eventually_isPad_up (f : K.Hom L) : ∀ᶠ T : (fam K u).Pad in (fam K u).late .univ, (fam L u).IsPad (up f T.sys) T.κ T.width :=
  let ⟨e, h⟩ := exists_changes f u; h ▸ e.eventually_isPad₂ _

theorem hullIn_up (f : K.Hom L) {κ Λ} (x : (fam K u).Over X) (p : ∀ n, 0 < κ n) (l : 0 ≤ Λ) : (fam L u).hullIn (up f X) κ Λ = (fam K u).hullIn X κ Λ :=
  let ⟨e, h⟩ := exists_changes f u; h ▸ e.hullIn x p l

theorem dot_up (f : K.Hom L) (x : (fam K u).Rational X) (y : (fam K u).Rational Y) :
    (fam L u).dot ((fam L u).cls (up f X)) ((fam L u).cls (up f Y)) = (fam K u).dot ((fam K u).cls X) ((fam K u).cls Y) := by
  obtain ⟨e, h⟩ := exists_changes f u
  rw [dot_apply, dot_apply, ← h, e.inter_cls x y]

theorem length_up (f : K.Hom L) (x : (fam K u).Rational X) (y : (fam K u).Rational Y) :
    ‖(fam L u).cls (up f X) - (fam L u).cls (up f Y)‖ ^ 2 = ‖(fam K u).cls X - (fam K u).cls Y‖ ^ 2 := by
  simp only [length_sq, map_sub, LinearMap.sub_apply, dot_up, x, y, dot_rulings_cls, rational_up, deg_up f x.over, deg_up f y.over]

theorem cls_box_le (x : (fam K u).Box X a) (l : ∀ i, a i ≤ ε) : (fam K u).cls X ≤ ε • (fam K u).rulings := by
  rw [x.cls_eq, rulings, Finset.smul_sum]
  exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (l i) (nef_ruling _ i).nonneg

theorem vol_mono {ξ η : (fam K u).Cl} (x : Nef ξ) (y : Nef η) (l : ξ ≤ η) : (fam K u).vol ξ ≤ (fam K u).vol η := by
  simpa only [volume_eq_vol x, volume_eq_vol y] using volume_mono x y l

theorem eventually_lt {f : ℝ → ℝ} (l : f 0 < δ) (c : Continuous f := by fun_prop) : ∀ᶠ ε in 𝓝[>] 0, f ε < δ :=
  nhdsWithin_le_nhds ((c.tendsto 0).eventually_lt_const l)

theorem exists_beside (O : Origin K) (z : Centre K L) (B n) (X : Sys (Fun L.k)) : ∃ (N A : _) (b : O.Copy z B n), sys N A = X ∧ On b.sitesᶜ N ∧ On b.sitesᶜ A := by
  obtain ⟨b, c, -⟩ := O.exists_copy z B n Set.countable_empty
  obtain ⟨N, A, T, -, d, n, a, e⟩ := X.exists_off c
  exact ⟨N, A, b, e, On.compl n d, On.compl a d⟩

theorem exists_tendsto_of_two_mul_dot_lt (h : O.Small B) (z : Centre K L) {X} (x : K.S.Fixed X) (p : 0 < δ)
    (big : 2 * Surf.dot (K.S.cls X) (K.S.cls (O.prod B.members)) < Surf.dot (K.S.cls X) (K.S.cls X)) : ∃ u, Tendsto u 𝒩 atTop ∧
    letI 𝓕 := fam L u
    letI i := 𝓕.cls fun n => (O.ham z B (u n)).sub
    letI ξ := 𝓕.cls fun n => (Fun.map z.emb).sysMap X ^ u n
    ∃ N S Z, 𝓕.Rational S ∧ 𝓕.Rational Z ∧ 𝓕.cls S ≤ N ∧ 𝓕.cls Z ≤ N ∧ 𝓕.cls S + i ≤ 𝓕.cls Z + 𝓕.cls (fun n => (O.ham z B (u n)).whole) ∧
      (1 - δ) * (2 * O.weight B) ≤ 𝓕.dot i (N - 𝓕.cls Z) ∧ 𝓕.vol ξ ≤ 𝓕.hull S (𝓕.vol ξ) + (5 + 4 * O.weight B) * δ ∧ ‖N - ξ‖ ≤ δ := by
  have y := O.fixed_prod B.members
  set α := K.S.cls X with ea
  set β := K.S.cls (O.prod B.members) with eb
  let vol (γ : K.S.SystemClass₂) (ε : ℝ) := Surf.dot (ε • (1, 0) + γ) (ε • (1, 0) + γ) / 2
  let v := Surf.dot (α + β) (α + β) / 2
  have v0 : 0 < v := by
    simp only [v, Surf.dot_add_left, Surf.dot_add_right, Surf.dot_comm β α]
    linarith [(Surf.nef_cls (S := K.S) X).dot_nonneg (β := β) (by simp [β]), (show Surf.Nef β by simp [β]).dot_nonneg (β := β) (by simp [β])]
  obtain ⟨Λ, l, price⟩ := ((eventually_ge_atTop v).and ((tendsto_id.atTop_mul_const p).eventually_ge_atTop (v + δ / 2))).exists
  have l0 := v0.trans_le l
  obtain ⟨ε, (e : 0 < ε), few, thin, near⟩ := (eventually_mem_nhdsWithin.and <|
    (eventually_lt (f := fun ε => Λ / v * (vol (α + β) ε - v)) (δ := δ / 2) (by simpa only [vol, v, zero_smul, zero_add, sub_self, mul_zero] using half_pos p)).and <|
    (eventually_lt (f := vol β) (lt_add_of_pos_right _ p)).and <|
    eventually_lt (f := fun ε => 20 * ε ^ 2 + 4 * ε * (ε + Surf.dot (1, 0) α)) (δ := δ ^ 2) (by simpa using pow_pos p 2)).exists
  obtain ⟨u, ⟨R, r, ie, ix, hi⟩, top⟩ := (((siu_theorem y x (sub_pos.2 big) (by simp [α, β, Surf.dot_cls, sq])).1.frequently e).and_eventually slow_tendsto).exists
  replace top : Tendsto u 𝒩 atTop := top
  have rx := rational_pow top x
  have re := rational_pow top y
  have tx := hasTerms_pow top x
  have line := (x.fixed_line top (tendsto_self top)).mul (y.fixed_line top (tendsto_self top))
  have nef := (fam K u).nef_rulings.smul e.le
  have hull : (fam K u).hull (R * fun n => O.prod B.members ^ u n) Λ < v + δ / 2 := by
    have lo := ((ix.covers rx.over r.over).mul_right re.over).hull_le (r.mul re).over line.over v0.le
    rw [line.hull_eq v0.le, cls_mul rx re, (tx.add (hasTerms_pow top y)).vol_eq top, min_self] at lo
    have := hull_sub_le (r.mul re) v0 l ((price_hull_le_parameter₂ (r.mul re).over v0.le).antisymm lo)
    grw [volume_eq_vol (.cls _), show (fam K u).vol _ ≤ vol (α + β) ε from (vol_mono (.cls _) (nef.add (.add (.cls _) (.cls _)))
      (by grw [cls_mul r re, hi]; apply le_of_eq; abel)).trans_eq (((HasTerms.rulings.smul ε).add (tx.add (hasTerms_pow top y))).vol_eq top)] at this
    linarith
  have late := tendsto_hullOver .univ (r.mul re).over l0.le
  simp only [Pad.unit_univ, hullOver_univ (r.mul re).over l0.le] at late
  obtain ⟨T, pad, late, width⟩ := ((eventually_isPad_up z.toHom).and ((late.eventually_lt_const hull).and (eventually_width_le_of_mem .univ e))).exists
  choose N A b eq off using fun n => exists_beside O z B (u n) (up z.toHom (T.sys * R) n)
  have o : (fam L u).Over fun n => sys (N n) (A n) := funext eq ▸ over_up _ (T.over.mul r.over)
  have p0 (n) := mul_pos l0 (T.κ_pos n)
  rw [← hullIn_up z.toHom (T.over.mul (r.mul re).over) T.κ_pos l0.le, ← mul_assoc, map_mul, ← whole_eq, ← funext eq] at late
  replace late := Stable.eventually_hull_le (o.mul (rational_whole z top).over) T.κ_pos l0.le late
  have g : Null u _ := .of_terms (.of_forall fun n => (b n).null)
  have x' := fixed_map z.toHom x
  have tx' := cls_map z.toHom x ▸ hasTerms_pow top x'
  have line := x'.fixed_line top (tendsto_self top)
  have ex : up z.toHom (fun n => X ^ u n) = fun n => (Fun.map z.emb).sysMap X ^ u n := by ext; simp [up_apply]
  have oi := h.proper.over_sub (k := u) z top
  have ur := over_up z.toHom r.over
  have cover := ((ex ▸ incl_up z.toHom ix).covers line.over ur).mul_right oi
  have length := Origin.Copy.eventually_colength b h top o off (fun n => (p0 n).le) (c := O.weight B + δ) T.κ_pos l0.le (late.mono fun _ h => ⟨le_rfl, h⟩) (by
    grw [funext eq, map_mul, mul_assoc, ← pad.hull_le (ur.mul oi) l0.le,
      ← cover.hull_le (ur.mul oi) (line.over.mul oi) l0.le, ← h.proper.le_hull_sub z top line tx' l0.le]
    rw [Origin.rest, add_sub, ← map_add]
    simp only [Surf.dot_sub_left, Surf.dot_sub_right, Surf.dot_comm (O.divisor ..) (z.cl _), (h.isGeneric z).orthogonal, h.dot_divisor, Surf.IsChange.dot_cl]
    exact lt_min (by simp only [v, α, β]; linarith) (by linarith [h.weight_pos]))
  have j : L.OverSub _ := o.mono fun n o => (b n).over_relations o (off n) (p0 n).le
  obtain ⟨S, Z, s, rz, a, c, d, f, many⟩ := exists_ideals (Y := fun n => (b n).sections (N n) (A n) (Λ * T.κ n)) h z top pad T.rational (r.mul g.1) (ie.comp (incl_mul r.over g.1.over)) p
    ((o.and length).mono fun n ⟨o, l⟩ => ⟨(b n).over_sections o (off n) (p0 n).le, by rw [(b n).whole_sections (off n), eq, ← mul_assoc, map_mul]; rfl, l⟩)
    ((Origin.Copy.error_sections b h top o off fun n => (p0 n).le).trans <| le_of_tendsto (O.tendsto_error z B u j) <| (j.and (o.and late)).mono fun n ⟨j, o, l⟩ =>
      (Spot.share_le _ j).trans <| le_of_mul_le_mul_left (((b n).share_relations o (off n) (p0 n).le).trans (l.trans ((mul_le_mul_of_nonneg_right price (T.κ_pos n).le).trans_eq (mul_right_comm Λ δ _)))) (p0 n))
    (by
      have tv := hasTerms_whole (O := O) (B := B) z top
      refine (vol_mono (.add (.cls _) (.cls _)) (((fam L u).nef_rulings.smul e.le).add (.cls _)) (add_le_add (cls_box_le pad.box (by simpa using width)) le_rfl)).trans ?_
      rw [((HasTerms.rulings.smul ε).add tv).vol_eq top, tv.vol_eq top]
      simpa [vol] using thin.le)
  have ix := ix.comp (incl_mul r.over g.1.over)
  have rn := T.rational.mul (r.mul g.1)
  refine ⟨u, top, _, S, Z, s, rz, a, c, d, f, ?_, abs_le_of_sq_le_sq' ?_ p.le |>.2⟩
  · have v := (volume_nonneg (.cls _)).trans_eq (volume_eq_vol (Nef.cls (𝓕 := fam L u) fun n => (Fun.map z.emb).sysMap X ^ u n))
    have ur := over_up z.toHom (r.mul g.1).over
    have cover := (ex ▸ incl_up z.toHom ix).covers line.over ur
    grw [← many _ v, ← cover.hull_le ur line.over v, line.hull_eq v, min_self]
  have lo := (ix.cls_le rx.over (r.mul g.1)).trans (le_add_of_nonneg_left (Nef.cls T.sys).nonneg)
  have hi : (fam K u).cls (T.sys * (R * fun n => sys (b n).trivial (b n).kernel)) ≤ (fam K u).cls (fun n => X ^ u n) + (2 * ε) • (fam K u).rulings := by
    grw [cls_mul T.rational (r.mul g.1), cls_mul r g.1, g.cls, hi, cls_box_le T.box (ε := ε) (by simpa using width)]
    apply le_of_eq; module
  rw [← cls_mul T.rational (r.mul g.1)] at lo
  grw [← ex, length_up _ rn rx, Nef.length_sq_le (.cls _) (.cls _) (.of_le hi) (.of_le (lo.trans (le_add_of_nonneg_right ((nef_rulings _).smul (by positivity)).nonneg))),
    (fam K u).nef_rulings.dot_mono hi]
  simp only [map_add, map_smul, dot_rulings_self, HasTerms.rulings.dot_eq top tx, smul_eq_mul]
  linarith

end RankTwoForms.Nagata
