import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.RiemannInequality
import Gln.GaussianModel.RankTwo.Points.Rows.IntegralMatrixAction

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass RankTwoForms.Planes Filter Topology Finset Lin.Sub Polynomial
open Maass.Reduction.ValuationRanks.Valuations (ord)
open RankTwoForms.Planes.Logs (logs logs_mul)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear] {p : Nat.Primes} {α : Type} {κ r t : ℝ} {e c : Qbar}

instance instFactEqDivMinInftyDivPrimesSplittingOfNat : Fact (W.infty ⊓ W.splitting.div p = 0) := ⟨W.infty_inf_div p⟩

variable (W p) in
abbrev Whole (c : Qbar) : Prop := Powers (W.Integral (W.splitting.div p)) c

variable (W p) in
structure HasDepth (t : ℝ) (e : Qbar) : Prop where
  ne : e ≠ 0
  nonneg : 0 ≤ t
  size {z} : (W.splitting.div p).1 z ≠ 0 → (W.size e).1 z = -(t * (W.splitting.div p).1 z) ∧ (W.size e⁻¹).1 z = t * (W.splitting.div p).1 z

theorem size_pow (n : e ≠ 0) (k : ℕ) : W.size (e ^ k) = (k : ℝ) • W.size e := by
  obtain ⟨j, m⟩ := Fields.exists_mem_layer e
  obtain ⟨a, rfl⟩ : ∃ a, algebraMap (Fields.layer j) Qbar a = e := ⟨⟨e, m⟩, rfl⟩
  rw [← map_pow, W.size_eq, W.size_eq, ← map_smul]
  congr 1; ext v; cases v <;> simp [Spot.abs, NumberField.house_pow, mul_left_comm]

theorem size_pow_apply (n : e ≠ 0) (k : ℕ) (z) : (W.size (e ^ k)).1 z = k * (W.size e).1 z := by rw [size_pow n]; rfl

theorem HasDepth.whole (h : HasDepth W p t e) : Whole W p e :=
  .of_size fun z n => (h.size n).1.trans_le (neg_nonpos.2 (mul_nonneg h.nonneg (W.splitting.div_nonneg p z)))

theorem HasDepth.pow (h : HasDepth W p t e) (k : ℕ) : HasDepth W p (k * t) (e ^ k) := ⟨pow_ne_zero _ h.ne, mul_nonneg k.cast_nonneg h.nonneg, fun n => by
  simp only [← inv_pow, size_pow_apply h.ne, size_pow_apply (inv_ne_zero h.ne), h.size n]; constructor <;> ring⟩

theorem hasDepth_root {k : ℕ} (z : k ≠ 0) (h : e ^ k = (p : ℕ)) : HasDepth W p (Real.log p / k) e := by
  have ne : e ≠ 0 := ne_zero_pow z (by simp [h, p.2.ne_zero])
  refine ⟨ne, by positivity, fun {x} n => ?_⟩
  have fin : W.infty.1 x = 0 := by have : min (W.infty.1 x) ((W.splitting.div p).1 x) = 0 := congrArg (·.1 x) (W.infty_inf_div p); grind
  have a : (W.size (p : ℕ)).1 x = Real.log p * (W.infty.1 x - (W.splitting.div p).1 x) := congrArg (·.1 x) (W.size_prime p)
  have b : (W.size ((p : ℕ) : Qbar)⁻¹).1 x = -(W.size (p : ℕ)).1 x := by
    have z : ((p : ℕ) : ℚ) ≠ 0 := by simp [p.2.ne_zero]
    have : W.size (Rat.castHom _ (p : ℕ)⁻¹) = -W.size (Rat.castHom _ (p : ℕ)) := by
      rw [W.size_eq, W.size_eq, eq_neg_iff_add_eq_zero, ← map_add, ← logs_mul (inv_ne_zero z) z, inv_mul_cancel₀ z,
        show logs (1 : ℚ) = 0 by simpa using logs_mul one_ne_zero one_ne_zero, map_zero]
    simpa using congrArg (·.1 x) this
  rw [a, ← h, ← inv_pow, size_pow_apply (inv_ne_zero ne)] at b
  rw [← h, size_pow_apply ne] at a
  rw [fin] at a b
  generalize (W.size e⁻¹).1 x = y at *
  constructor <;> field_simp <;> linarith

variable (W p) in
structure Depth where
  v : L.Place
  θ : ℝ
  lies : 0 < ord (W.splitting.div p) v
  pos : 0 < θ

namespace Depth
variable (d : Depth W p) (F : Frame W Q) {S : Finset α} {s s' : α → Qbar} {ψ : α → ℝ} {w : ℝ}

abbrev red : Spec L (Loc d.v (ord (W.splitting.div p) d.v * d.θ)) := redAt _ _

def acts : RankTwoForms.Planes.Acts Q (W.Integral (W.splitting.div p)) (Loc d.v (ord (W.splitting.div p) d.v * d.θ)) :=
  F.modAt (W.splitting.div_nonneg p) d.lies (mul_pos d.lies d.pos)

theorem red_model (h : ∀ t ∈ S, Whole W p (s t)) : d.red (F.model w S s ψ) = (d.acts F).model w S s ψ := by
  refine eq_of_le_of_rk_le ?_ (by rw [Spec.rk_eq, (d.acts F).rk_model_eq h, F.rk_model_eq (by simp)])
  rcases le_total w 0 with l | l
  · rw [Acts.model, F.multiples_eq_bot (.model (by simp) ψ) (l.trans (by positivity)), d.red.map_bot]; exact bot_le
  refine le_inf ((d.red.mono inf_le_left).trans (F.redAt_polys _ _ _ l).le) fun x m => ?_
  simpa using! (F.reducesAt_oper (W.splitting.div_nonneg p) d.lies (mul_pos d.lies d.pos) (IsMonic.model (Q := Q) h ψ).rem).mapsTo (X := F.model w S s ψ)
    (fun x h => Lin.Map.mem_preimage.1 h.2) x m

theorem range_pow (h : HasDepth W p t e) {n} (q : Q.Ratio n r) (z : 0 ≤ r) :
    ((d.acts F).act fun i => e ^ n i • 1).range = twistAt _ _ (r * Q.scale * t * ord (W.splitting.div p) d.v) := by
  have q := Q.ratio_N q
  refine F.range_modAt _ _ _ ((AllFields.SizeOn.pow _ q).mono_on le_rfl fun z n => ?_) ?_ (fun _ => pow_ne_zero _ h.ne) (mul_nonneg (mul_nonneg z Q.scale_nonneg) h.nonneg)
  · simp [(h.size n).1, mul_assoc]
  · simp only [Pi.inv_def, ← inv_pow]
    exact (AllFields.SizeOn.pow _ q).mono_on le_rfl fun z n => by simp [(h.size n).2, mul_assoc]

theorem dist_model_le (h : HasDepth W p t e) (z : 0 ≤ r) (l : d.θ ≤ r * Q.scale * t) (a : ∀ t ∈ S, Whole W p (s t)) (b : ∀ t ∈ S, Whole W p (s' t)) :
    dist (d.red (F.model w S (fun t => s t + e * s' t) ψ)) (d.red (F.model w S s ψ)) ≤ 2 * r * #S := by
  have i t m := (a t m).add (h.whole.mul (b t m))
  rw [d.red_model F i, d.red_model F a]
  refine (d.acts F).motion i a z fun t m => ?_
  have : ((d.acts F).act fun i => e ^ Q.len r i • 1) = 0 := Lin.Map.ext fun x => mem_bot.1 <|
    ((d.range_pow F h (Q.ratio_len z) z).trans (twistAt_eq_bot (mul_pos d.lies d.pos) (by nlinarith [d.lies]))).le (by simp)
  have e := (d.acts F).act_mul (.scalar (h.whole (Q.short_len r))) (.scalar (b t m (Q.short_len r)))
  rw [this, zero_mul] at e
  rw [add_sub_cancel_left]
  exact ⟨h.whole.mul (b t m) (Q.short_len r), by simpa [mul_pow, smul_smul, mul_comm] using e⟩

theorem corank_cells_le (h : HasDepth W p t e) (z : 0 ≤ κ) {U : Finset Qbar} (out : c ∉ U) (fit : (#U + 1) * κ ≤ 1) (a : Whole W p c) (b : ∀ u ∈ U, Whole W p u)
    {f} (o : Whole W p f) (eq : f * ∏ u ∈ U, (c - u) = e) : corank₃ (d.red (cells F κ {c}) ⊔ d.red (cells F κ U)) ≤ κ * (2 * κ * Q.scale * t / d.θ) := by
  classical
  have b' : ∀ u ∈ insert c U, Whole W p u := forall_mem_insert .. |>.2 ⟨a, b⟩
  have a' : ∀ u ∈ ({c} : Finset _), Whole W p u := by simpa
  have lin {u} (w : Whole W p u) := sub_mem X_mem_powerRing w.mem
  obtain ⟨g, m, k⟩ : ∃ g ∈ powerRing (W.Integral (W.splitting.div p)), (X - C c) * g + ∏ u ∈ U, (X - C u) = C (∏ u ∈ U, (c - u)) := by
    clear out fit eq b'
    induction U using Finset.cons_induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | cons u U _ ih =>
      rw [forall_mem_cons] at b
      obtain ⟨g, m, k⟩ := ih b.2
      exact ⟨_, sub_mem (mul_mem (sub_mem a.mem b.1.mem) m) (prod_mem fun u m => lin (b.2 u m)), by rw [prod_cons, prod_cons, C_mul, ← k, C_sub]; ring⟩
  obtain ⟨u, v, pu, pv, bezout⟩ := RankTwoForms.Planes.exists_add_pow (mul_mem (lin a) (mul_mem m o.mem)) (mul_mem (prod_mem fun u m => lin (b u m)) o.mem) (Q.short_len κ) (Q.short_len κ)
  rw [← mul_assoc, ← add_mul, k, ← C_mul, mul_comm _ f, eq] at bezout
  have int := h.whole ((Q.short_len κ).add (Q.short_len κ))
  have ran := d.range_pow F h (n := fun i => Q.len κ i + Q.len κ i) (by simpa [Width.Ratio, add_div] using (Q.ratio_len z).add (Q.ratio_len z)) (add_nonneg z z)
  have on : (On ∅).HasMap ((d.acts F).act fun i => e ^ (Q.len κ i + Q.len κ i) • 1) :=
    (congrArg (On ∅).Mem (F.graph_modAt _ _ _ (.scalar int))).mpr (on_redAt (On.mono (F.on_scalar int.adm) (by simp)))
  have le : ((d.acts F).act fun i => e ^ (Q.len κ i + Q.len κ i) • 1).image (d.red (cells F κ {c}) ⊓ d.red (cells F κ U)) ≤ d.red (cells F κ (insert c U)) := by
    unfold cells
    rw [d.red_model F (s := id) a', d.red_model F (s := id) b, d.red_model F (s := id) b']
    unfold Acts.model
    rintro _ mem
    obtain ⟨x, h, rfl⟩ := Lin.Map.mem_image.1 mem
    simp only [Lin.Sub.mem_inf, Acts.mem_multiples_iff] at h
    rw [Acts.mem_multiples_iff]
    have q := IsMonic.model (Q := Q) (s := id) b' fun _ => κ
    have A := q.rem.comp (.mul ((pu.mul (.pow (mul_mem (mul_mem (lin a) m) o.mem) (Q.short_len κ)))))
    have B := q.rem.comp (.mul ((pv.mul (.pow (mul_mem (prod_mem fun u m => lin (b u m)) o.mem) (Q.short_len κ)))))
    have sc : ((d.acts F).act fun i => e ^ (Q.len κ i + Q.len κ i) • 1) x = (d.acts F).oper Unit Unit (fun i p => C (e ^ (Q.len κ i + Q.len κ i)) * p) x := by
      funext k; rw [(d.acts F).oper_C_mul int .id]; simp
    refine ⟨F.scalar_mem_modAt _ _ _ int h.1.1, ?_⟩
    rw [sc, Acts.rem, (d.acts F).oper_oper q.rem (.mul (.const int)) (fun _ _ => by rw [C_mul']; exact degree_smul_le ..), ← (d.acts F).oper_congr (A.add B) (.of_forall fun i p => by
      rw [← add_modByMonic, ← add_mul, bezout, C_pow]), (d.acts F).oper_add A B, Lin.Map.add_apply,
      (d.acts F).oper_eq_zero_of_rem A (.model (s := id) b _) _ h.2.2, (d.acts F).oper_eq_zero_of_rem B (.model (s := id) a' _) _ h.1.2, add_zero]
    all_goals
      refine .of_forall fun i y => (modByMonic_eq_zero_iff_dvd (q.monic i)).2 ?_
      simp only [Width.equation, Width.root, prod_insert out, prod_singleton, id, mul_pow, ← prod_pow]
    exacts [⟨v i * C f ^ Q.len κ i * y, by ring⟩, ⟨u i * g ^ Q.len κ i * C f ^ Q.len κ i * y, by ring⟩]
  generalize ((d.acts F).act fun i => e ^ (Q.len κ i + Q.len κ i) • 1) = y at *
  have all {X : L.Sub Unit} : On ∅ᶜ X := by simp
  have i := rk_mono (le_inf (show y.image _ ≤ y.range from y.image_mono le_top) le)
  have j := rk_mono (show d.red (cells F κ {c}) ⊓ d.red (cells F κ U) ⊓ y.ker ≤ y.ker ⊓ d.red (cells F κ U) by order)
  rw [rk_inf_redAt (ran ▸ on_twistAt) all, rk_cells F z, card_insert_of_notMem out, max_eq_left (by simpa)] at i
  rw [rk_inf_redAt (show On ∅ y.ker by convert Class.comap _ on (f := .inl); ext; simp [Lin.Map.mem_graph, Pi.zero_def]) all, rk_cells F z, max_eq_left (by linarith)] at j
  have big : 1 - 2 * κ * Q.scale * t / d.θ ≤ rk y.range := by
    have := d.lies; have := d.pos; have := h.nonneg; have := Q.scale_nonneg
    grw [ran, rk_twistAt_eq (by positivity), min_le_right, max_eq_right (by positivity)]; exact le_of_eq (by field_simp; ring)
  rw [corank₃, rk_sup_eq, Spec.rk_eq, Spec.rk_eq, rk_cells F z, rk_cells F z]
  grw [← le_max_left, ← le_max_left]
  have u := y.rk_exact (d.red (cells F κ {c}) ⊓ d.red (cells F κ U))
  have v := y.rk_ker_add_range
  simp only [Nat.card_unique, card_singleton, Nat.cast_one, Nat.cast_add] at *
  rw [show rk y.ker = 1 - rk y.range by linarith] at j
  nlinarith [mul_le_mul_of_nonneg_left big z]

end Depth
end FormsAsCovers.Blur.Gauss
