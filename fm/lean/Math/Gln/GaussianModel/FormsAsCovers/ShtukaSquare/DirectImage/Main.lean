import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Lengths
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Corner
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Geometry
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Nullstellensatz.Defs

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Image

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] {d : ℕ}

theorem Tower.copy_mem' [Fintype σ] [Serves K F] (X : Tower K F late σ d) (g : 𝔖) {a s} (m : s ∈ X.𝒜 a) : g • s ∈ X.𝒜 a := by
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := UltraPower K late) g ∅ (fun _ => s) countable_empty (by simp)
  have := X.mul_mem (X.mul_mem (X.const_mem θ) m) (X.const_mem θ⁻¹.1)
  rwa [show emb _ _ θ.1 * s = g • s * emb _ _ θ.1 from e 0, mul_assoc, ← map_mul, θ.mul_inv, map_one, mul_one, zero_add, add_zero] at this

variable [NeZero d]

abbrev Tower.sec₂ (X : Tower K F late (Fin 2) d) (D : ℝ × ℝ) : AddSubgroup (UltraPower F late) := X.𝒜 ![D.1, D.2]

abbrev Tower.space₂ (X : Tower K F late (Fin 2) d) : Space₂ X.sec₂ where
  Λ := (Values K)ᵐᵒᵖ
  G := Rk
  Amb := X.AmbientFunctions
  Γ D := X.Γ ![D.1, D.2]
  smul_mem s m := by simpa using s _ _ m
  finite _ := Rk_ne_top (X.fg_Γ _) _

theorem Polarised.generate (X : Polarised K Unit d) {a T : ℝ} (pa : 0 ≤ a) (pT : 0 < T) : X.geometry.G (X.geometry.Γ (a + T)) (⨆ s : sec X.Lim a, X.geometry.im s T) = 0 := by
  have rat (e : ℚ) (p : 0 < e) : X.geometry.G (X.geometry.Γ (a + e)) (⨆ s : {s // s ∈ sec X.Lim a ∧ IsScalar s}, X.geometry.im s e) = 0 := by
    obtain rfl | pa := pa.eq_or_lt
    · exact Gauge.eq_zero _ (le_iSup_of_le ⟨1, const_mem (one_mem _), isUnit_one, smul_one⟩ (by simp))
    exact (Gauge.le_closure_iff _).1 (X.tower.le_of_scalars (t := const _ (a + e)) (e := const _ e) (fun _ => p) (fun _ => by simpa [real]) (Gauge.closed_closure ..)
      fun θ m s => (Gauge.le_closure ..).trans' (le_iSup_of_le ⟨θ, add_sub_cancel_right a e ▸ (m : θ ∈ sec X.Lim (a + e - e)), s⟩ le_rfl))
  have ample := X.ample
  generalize X.geometry.toSpace = Y at rat ample
  obtain ⟨v, -, d, vol⟩ := ample.volume
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
  obtain ⟨l, lt, h⟩ := exists_Ioc_subset_of_mem_nhds ((eventually_gt_nhds pT).and
    ((Continuous.tendsto (f := fun e => v * (a + T) ^ d - v * (a + e) ^ d) (by fun_prop) T).eventually_le_const (u := (ε : ℝ)) (by simpa))) (exists_lt T)
  obtain ⟨e, le, lt⟩ := exists_rat_btwn lt
  obtain ⟨pe, small⟩ := h ⟨le, lt.le⟩
  obtain ⟨σ, m, u⟩ := ample.unit (sub_nonneg.2 lt.le)
  have sub : Y.im σ (a + e) ≤ Y.Γ (a + T) := (Y.im_le m _).trans (congrArg _ (by ring)).le
  refine (Y.G.triangle _ (Y.im σ (a + e)) _).trans ((add_le_add ?_ ((Y.G.anti_right ?_).trans ((Y.G.map_le ..).trans (rat e (Rat.cast_pos.1 pe)).le))).trans (add_comm ..).le)
  · have := Y.len_sup sub le_rfl
    rw [sup_eq_right.2 sub, Y.len_times u, vol _ (by positivity), vol _ (by positivity)] at this
    exact ((ENNReal.le_ofReal_iff_toReal_le (Y.ne_top le_rfl) ε.coe_nonneg).2 (by linarith)).trans ENNReal.ofReal_coe_nnreal.le
  · refine (Y.times_iSup ..).trans_le (iSup_le fun s => le_iSup_of_le ⟨s, s.2.1⟩ ?_)
    rw [← Y.times_mul, ← (s.2.2.commute σ).eq]; simpa using Y.im_mul_le s m e

variable (F) in
theorem exists_terms : ∃ rep : UltraPower F late → ℕ → F, (∀ f, UltraPower.mk late (rep f) = f) ∧ rep 0 = 0 ∧ rep 1 = 1 := by
  have this (f : UltraPower F late) : ∃ z, UltraPower.mk late z = f ∧ (f = 0 → z = 0) ∧ (f = 1 → z = 1) := by
    by_cases a : f = 0; exact ⟨0, by simp [a]⟩
    by_cases b : f = 1; exact ⟨1, by simp [b]⟩
    simpa [a, b] using UltraPower.mk_surjective late f
  choose rep a b c using this
  exact ⟨rep, a, b 0 rfl, c 1 rfl⟩

namespace IsSquare
variable [Serves K F] {X : Polarised K Unit d} [Consts X.F F] {y : X.F →ₒ F} (h : IsSquare K y) {X₂ : Tower K F late (Fin 2) d} (up : X₂.Above (h.mixed X.tower))
include up

local notation "x" => UltraPower.map late (emb X.F F)

theorem snd_mem {b : ℝ} {s : X.Lim} (m : s ∈ sec X.Lim b) : x s ∈ X₂.sec₂ (0, b) := X₂.mem_of_rat fun e _ => by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  obtain ⟨u, T, eq⟩ : ∃ u T, real e = ![u, T] := ⟨_, _, (FinVec.etaExpand_eq _).symm⟩
  obtain ⟨j, gov, sends⟩ := ((h.governs up ![![u, T], ![u, b + T]]).and (h.sends_snd X.tower u)).exists
  refine X₂.saturated_Γ _ ?_
  simpa [eq] using gov ![(emb X.F F <| s ·), 1] {0} {1} 0 le_rfl fun ε p => (sends s b T m _ (half_pos p)).mono fun _ k => k.mono fun _ k => by
    simpa [Set.singleton_one, one_tens] using Close.of_excess (Nat.cast_nonneg _) (k.trans_lt (half_lt_self p))

variable (down : (h.mixed X.tower).Above X₂)
include down

set_option maxHeartbeats 1600000 in
theorem exists_image {t : ℝ} {N : ℕ} (pt : 0 < t) (big : X.tower.len (const _ t) < N) {𝓓 : Set ℝ} {𝓢 : Set ((ℝ × ℝ) × UltraPower F late)} (c𝓓 : 𝓓.Countable)
    (c𝓢 : 𝓢.Countable) (mem : ∀ p ∈ 𝓢, 0 ≤ p.1.1 ∧ p.2 ∈ X₂.sec₂ p.1) :
    ∃ Φ, IsImage X₂.space₂ X.geometry.toSpace x t (X₂.v / (X.tower.v * X.tower.v) * N) 𝓓 𝓢 Φ := by
  classical
  have := c𝓓.to_subtype; have := c𝓢.to_subtype; have v := X.tower.v_pos; have v₂ := X₂.v_pos
  have pos : 0 < N := Nat.cast_pos.1 ((X.tower.len_nonneg _).trans_lt big)
  obtain ⟨rep, mk, rep₀, rep₁⟩ := exists_terms F
  have m₁ (p : 𝓢) : UltraPower.mk late (rep p.1.2) ∈ X₂.𝒜 ![p.1.1.1, p.1.1.2] := by rw [mk]; exact (mem p p.2).2
  have m₂ (p : 𝓢) : UltraPower.mk late (fun m => ev (rep p.1.2 m)) ∈ X₂.𝒜 ![p.1.1.1, p.1.1.2] := by
    obtain ⟨g, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even (UltraPower.mk late (rep p.1.2))
    rw [← ev_mk]; exact mem_of_eq_of_mem e (X₂.copy_mem' g (m₁ p))
  let src (p : 𝓢) (T : ℝ) : Fin 2 → ℝ := ![t - p.1.1.1, T - p.1.1.2]
  have add (p : 𝓢) (T) : ![p.1.1.1, p.1.1.2] + src p T = ![t, T] := by simp [src]
  obtain ⟨j, ⟨P, a, slice⟩, spans, reps, snd, sends, sends', bounds, gov⟩ := ((h.exists_slice X.tower big).and <|
    (eventually_countable_forall.2 fun p : 𝓢 => h.exists_spans X.tower (u := t - p.1.1.1) (N := N) (big.trans_le' (by
      simp only [Tower.len, const_apply]; gcongr; linarith [(mem p p.2).1]))).and <|
    (eventually_countable_forall.2 fun p => h.exists_represents down (m₁ p) pt pos).and <| (h.sends_snd X.tower t).and <|
    (eventually_countable_forall.2 fun q : 𝓢 × 𝓓 × 𝓓 => h.sends down (m₂ q.1) (src q.1 (q.2.1 - q.2.2))).and <|
    (eventually_countable_forall.2 fun q : 𝓢 × ℚ => h.sends down (m₁ q.1) ![t - q.1.1.1.1, q.2]).and <|
    (eventually_countable_forall.2 fun T : 𝓓 => h.bounds X.tower ![t, T]).and <|
    eventually_countable_forall.2 fun q : 𝓓 × Σ n, Fin n → 𝓢 × 𝓓 =>
      h.governs up (Matrix.vecCons ![t, q.1] fun k => src (q.2.2 k).1 (q.1 - (q.2.2 k).2))).exists
  have this (u) : ∃ Q, (u = 0 → Q = P) ∧ ∀ p : 𝓢, p.1.1.1 = u → X.tower.Spans y j N (t - u) Q := by
    by_cases z : u = 0; exact ⟨P, by simp [z, slice.spans]⟩
    by_cases e : ∃ p : 𝓢, p.1.1.1 = u
    · obtain ⟨p, rfl⟩ := e; obtain ⟨Q, -, k, -⟩ := spans p; exact ⟨Q, by simp [z, k]⟩
    · exact ⟨P, fun _ => rfl, fun p k => (e ⟨p, k⟩).elim⟩
  choose gen gen₀ spans using this
  let A : X.Lim := .mk late fun m => od (a m)
  have idem : A * A = A := (map_mul ..).symm.trans (mk_congr (slice.fix.mono fun m e => by simp [← map_mul, e.1]))
  have const : A ∈ consts X.Lim := by obtain ⟨c, rfl⟩ := slice.const; exact ⟨_, (emb_mk fun m => od (c m)).trans (by simp [A])⟩
  have this (D f) : ∃ φ : X.Lim, (D = 0 → f = 1 → φ = A) ∧ (f = 0 → φ = 0) ∧ A * φ = φ ∧
      ((D, f) ∈ 𝓢 → ∃ ζ, UltraPower.mk late ζ = φ ∧ Represents (fun m => X.tower.κ (j m) * N) P a (gen (Prod.fst D)) (rep f) ζ) := by
    by_cases z : f = 0
    · exact ⟨0, by simp [z], by simp, by simp, fun _ => ⟨0, map_zero _, by rw [z, rep₀]; exact .zero⟩⟩
    by_cases one : D = 0 ∧ f = 1
    · exact ⟨A, by simp, by simp [z], idem, fun _ => ⟨_, rfl, .of_eq (slice.fix.mono fun m e => ⟨dvd_rfl, by simp [one, rep₁, gen₀, ← map_mul, e.2]⟩)⟩⟩
    by_cases m : (D, f) ∈ 𝓢; swap
    · exact ⟨0, fun a b => (one ⟨a, b⟩).elim, by simp [m]⟩
    obtain ⟨ζ, k⟩ := reps ⟨_, m⟩ P a _ slice (spans D.1 ⟨_, m⟩ rfl)
    exact ⟨.mk late ζ, fun a b => (one ⟨a, b⟩).elim, by simp [z], (map_mul ..).symm.trans (mk_congr ((slice.fix.and (k 1 one_pos)).mono
      fun m ⟨e, ⟨c, k⟩, _⟩ => by simp [k, ← mul_assoc, ← map_mul, e.1])), fun _ => ⟨ζ, rfl, k⟩⟩
  choose Φ one zero left repr using this
  replace one := one 0 1 rfl rfl
  refine ⟨Φ, one ▸ const, one ▸ idem, one ▸ left, fun D => zero D 0 rfl, fun {D f} m => X.tower.mem_of_rat fun e _ => ?_, fun {κ Ω _ _ D f b s T} mT mb mf ms => ?_⟩
  · obtain ⟨ζ, eq, k⟩ := repr D f m
    have := h.Rk_le (X := X.tower) (S := {0}) (S' := {1}) (D := ![![t - D.1, e ()], ![t, D.2 + e ()]]) (P' := ![gen D.1, P]) (z := ![rep f, 1]) (ζ := ![ζ, (od <| a ·)])
      slice pos (Fin.forall_fin_two.2 ⟨spans _ ⟨_, m⟩ rfl, slice.spans⟩)
      (Fin.forall_fin_two.2 ⟨k, .of_eq (slice.fix.mono fun m e => ⟨dvd_rfl, by simp [← map_mul, e.2]⟩)⟩) le_rfl fun ε p =>
        (sends' (⟨_, m⟩, e ()) _ (half_pos p)).mono fun _ k => k.mono fun _ k => by
          simpa [Set.singleton_one, one_tens] using Close.of_excess (Nat.cast_nonneg _) (k.trans_lt (half_lt_self p))
    rw [Finset.iSup_singleton, Finset.iSup_singleton, mul_zero, ENNReal.ofReal_zero] at this
    rw [← eq]
    exact X.tower.saturated_Γ _ (nonpos_iff_eq_zero.1 ((Rk.anti_right (Submodule.map_le_iff_le_comap.2 fun _ =>
      X.geometry.const_smul_mem (t := D.2 + e ()) const)).trans this))
  obtain e | ⟨⟨o⟩⟩ := isEmpty_or_nonempty Ω
  · rw [Gauge.eq_zero _ (Subsingleton.elim ..).le, Gauge.eq_zero _ (Subsingleton.elim ..).le, mul_zero]
  have := Fintype.ofFinite Ω; have : Nonempty Ω := ⟨o⟩
  obtain ⟨Z, c, l⟩ := exists_lies s
  obtain ⟨E, units, k⟩ := exists_const_units X.Lim Ω c
  have comm (i p q) : Commute (s i) (E p q) := ((l.apply i).apart (k p q).2 disjoint_compl_right).comm
  have odE (p q) : od (E p q) ∈ consts X.Lim := let ⟨g, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd (E p q); mem_of_eq_of_mem e (CField.smul_const g (k p q).1)
  rw [len_pack _ ((units.map (x).toRingHom).map od) o (fun i ω p q => (commute_evenEmbedding_oddEmbedding ..).mul_left (((comm i p q).map x).map od))
      fun i p q ξ m => by simpa using X₂.space₂.smul_mem (h.snd_mem up (const_mem (odE p q))) m,
    len_pack _ (units.map od) o (fun i ω p q => (commute_evenEmbedding_oddEmbedding ..).mul_left ((comm i p q).map od)) fun _ p q _ => X.geometry.const_smul_mem (odE p q), mul_left_comm]
  congr 1
  choose ζ mkζ repr using fun i ω => repr _ _ (mf i ω)
  choose w mkw using fun i ω => UltraPower.mk_surjective late (E ω o * s i)
  have sum (i) (S : Finset Ω) : Represents (fun m => X.tower.κ (j m) * N) P a (gen (D i).1) (∑ ω ∈ S, fun m => ev (rep (f i ω) m) * od (emb X.F F (w i ω m)))
      (∑ ω ∈ S, fun m => move room (ζ i ω m) * ev (od (w i ω m))) ∧
      X.tower.Sends y j (∑ ω ∈ S, fun m => ev (rep (f i ω) m) * od (emb X.F F (w i ω m))) (src ⟨_, mf i o⟩ (T - b i)) ![t, T] := by
    induction S using Finset.induction with
    | empty => exact ⟨.zero, .zero⟩
    | insert ω S n ind =>
      obtain ⟨g, e⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd (E ω o * s i)
      have a := snd (od <| w i ω ·) (b i) (T - b i) (by rw [← oddEmbedding_mk, mkw]; exact mem_of_eq_of_mem e (X.tower.copy_mem' g (const_mul_mem (k ω o).1 (ms i))))
      have b := sends (⟨_, mf i ω⟩, ⟨T, mT⟩, ⟨_, mb i⟩)
      rw [add] at b; simp only [add_sub_cancel, map_oddEmbedding] at a
      simp only [Finset.sum_insert n]
      exact ⟨((repr i ω).twist _).add ind.1, .add (by simp only [(commute_evenEmbedding_oddEmbedding ..).eq]; exact a.mul b) ind.2⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨r, e₂, e₁⟩ := h.exists_len slice pos (gov (⟨T, mT⟩, ⟨n, fun i => (⟨_, mf (e.symm i) o⟩, ⟨_, mb (e.symm i)⟩)⟩)) (bounds ⟨T, mT⟩)
    (fun i => spans _ ⟨_, mf (e.symm i) o⟩ rfl) (fun i => (sum (e.symm i) .univ).1) (fun i => (sum (e.symm i) .univ).2) <| by
      have := X.geometry.len_const const T
      rw [tendsto_nhds_unique (UltraPower.tendsto_rank late _) (by simpa only [norm_hom] using slice.rank)] at this
      refine (ENNReal.ofReal_toReal (X.geometry.ne_top (X.geometry.im_le (const_mem const) T))).symm.trans (congrArg _ (this.trans ?_))
      change _ * (Rk (X.tower.Γ _) ⊥).toReal = _
      rw [X.tower.Rk_Γ, ENNReal.toReal_ofReal (X.tower.len_nonneg _)]; ring
  obtain ⟨g, glue⟩ := exists_glue (fun b => cond b room (GaussianFoundations.TestsBoundedBy.odd.trans GaussianFoundations.TestsBoundedBy.even)) (fun b => cond b GaussianFoundations.TestsBoundedBy.even GaussianFoundations.TestsBoundedBy.odd)
    (by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, disjoint_room.symm, disjoint_room, (n rfl).elim])
    (by rintro (_ | _) (_ | _) <;> simp [disjoint_halves, disjoint_halves.symm])
    ((countable_range fun p : κ × Ω => Φ (D p.1) (f p.1 p.2)).union (countable_range fun p : κ × Ω => E p.2 o * s p.1))
  replace e₁ := (len_copy X.geometry.toSpace g _ fun i => T - b (e.symm i) - (D (e.symm i)).2).trans e₁
  rw [← e.symm.iSup_comp, ← e.symm.iSup_comp]
  refine .trans (congrArg (Rk · ⊥) (iSup_congr fun i => ?_)) (e₂.trans (.trans (by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp)
    (congrArg _ (e₁.symm.trans (congrArg (X.geometry.G · ⊥) (iSup_congr fun i => ?_))))))
  · refine congrArg₂ X₂.im ?_ (by simp [src, sub_right_comm])
    beta_reduce; rw [map_sum]
    refine Finset.sum_congr rfl fun ω _ => .trans ?_ (map_mul (UltraPower.mk late) (fun m => ev _) fun m => od _).symm
    rw [← ev_mk, ← oddEmbedding_mk, mk, ← UltraPower.map_mk, mkw, map_mul, map_mul]; exact ((commute_evenEmbedding_oddEmbedding ..).left_comm _).symm
  · refine congrArg₂ X.geometry.im ?_ (sub_right_comm ..)
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ω _ => (congrArg (g • ·) (map_mul (UltraPower.mk late) (fun m => move room _) fun m => ev _)).trans ?_
    rw [← move_mk, ← ev_mk, ← oddEmbedding_mk, mkw, mkζ, ← (commute_evenEmbedding_oddEmbedding ..).left_comm, ← map_mul od]
    exact (smul_mul' ..).trans (congrArg₂ _ (glue true _ (.inl ⟨(e.symm i, ω), rfl⟩)) ((congrArg _ (move_move' ..)).trans (glue false _ (.inr ⟨(e.symm i, ω), rfl⟩))))

theorem hasImage : HasImage X₂.space₂ X.geometry.toSpace x where
  mul_mem a b := by simpa [Tower.sec₂] using X₂.mul_mem a b
  copy_mem g _ _ := X₂.copy_mem' g
  nonneg {D f} m n := not_lt.1 fun l => by
    obtain ⟨_, -, e⟩ := X₂.exists_solution (ι := Empty) (β := Unit) (g := 0) (a := fun _ => f) (D := 0) <|
      (tendsto_inv_atTop_nhds_zero_nat.eventually_lt_const (neg_pos.2 l)).mono fun n l ξ k => ⟨0, by simp, fun _ => by
        simpa [eq_comm, X₂.Γ_eq_bot (t := ![D.1, D.2] + const _ (n : ℝ)⁻¹) fun p => (p 0).not_gt (lt_neg_iff_add_neg'.1 l), -Matrix.cons_add] using m _ ξ k⟩
    exact n (by simpa using (e ()).symm)
  generate := X.generate
  empty _ l := X₂.Γ_eq_bot fun p => (p 0).not_ge l
  snd_mem := h.snd_mem up
  swaps g f := by
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := UltraPower K late) g ∅ f countable_empty (by simp)
    have this (c : UltraPower K late) : x (emb _ X.Lim c) = emb _ (UltraPower F late) c := by
      obtain ⟨c, rfl⟩ := UltraPower.mk_surjective late c; simp only [emb_mk, UltraPower.map_mk, h.x_emb]
    exact ⟨θ.map (show UltraPower K late →* consts X.Lim from (emb (UltraPower K late) X.Lim).toRingHom.rangeRestrict.toMonoidHom),
      fun n => (congrArg (· * _) (this θ)).trans ((e n).trans (congrArg _ (this θ).symm))⟩
  image {t} p := let ⟨N, l⟩ := exists_nat_gt (X.tower.len (const _ t))
    ⟨_, mul_pos (div_pos X₂.v_pos (mul_pos X.tower.v_pos X.tower.v_pos)) ((X.tower.len_nonneg _).trans_lt l), fun _ _ => h.exists_image up down p l⟩

omit up down in
theorem hasImage_prod : HasImage (h.prod X.tower (U := late) tendsto_id tendsto_id).space₂ X.geometry.toSpace x := h.hasImage (h.above ..) (h.above ..)

end IsSquare
end FormsAsCovers.Blur.True
