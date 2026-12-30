import Gln.GaussianModel.RankTwo.FatPointMass.FatDiagonals.Colength.SmallDegreeFrames

noncomputable section
namespace RankTwoForms.Diagonals.Colength
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Hulls Jets

variable {K : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} {J : ℕ → SubsystemClass (Fun K.k)} {H N A R : (Fun K.k).Sub Unit} {ε θ Λ : ℝ}

def mixed (Λ : ℝ) (H A : (Fun K.k).Sub Unit) : ℝ := rawHull (K.upow (hyperfilter ℕ)).S.V.const Λ (Fun.const _ H) (Fun.map K.centre.emb A)

theorem const_eq (r : K.S.V.const R) : Fun.const (Fun K.k) R = Fun.map K.centre.emb R := K.centre.const_value r

theorem freeze_eq (H N A) : K.centre.freeze (subsystemClassMk H N A) = subsystemClassMk (Fun.const _ H) (Fun.map K.centre.emb N) (Fun.map K.centre.emb A) := by
  obtain ⟨g, a, b, c⟩ := SubsystemClass.exists_perm H N A
  rw [← subsystemClassMk_perm g (Fun.const _ H), Centre.freeze, a, b, c]
  congr 1 <;> exact SitedFieldEmbedding.map_perm ..

theorem mixed_const (r : K.S.V.const R) (a : K.S.V.field A) (l : 0 ≤ Λ) : mixed Λ R A = rawHull K.S.V.const Λ R A := by
  rw [← rawHull_map K.centre.toHom r a l, ← const_eq r]; rfl

theorem mixed_le_add (l : 0 ≤ Λ) (N H A : (Fun K.k).Sub Unit) : mixed Λ N A ≤ mixed Λ H A + exc N H :=
  (rawHull_le_add_excess l _ (Fun.const _ H) _).trans_eq (by rw [Emb.excess_hom_eq]; rfl)

theorem mixed_sup (r : K.S.V.const R) (a : K.S.V.field A) (l : 0 ≤ Λ) (H) : mixed Λ (H ⊔ R) A + mixed Λ (H ⊓ R) A ≤ mixed Λ H A + Λ * exc R A := by
  grw [← unnormalisedHull_le_mul r l, ← mixed_const r a l]
  exact le_trans (by simp only [mixed, sup_idem, inf_idem, Hom.map_sup, Hom.map_inf, le_rfl]) (unnormalisedHull_submodular l ..)

theorem rawHull_le_mixed (n : K.S.V.const N) (r : K.S.V.const R) (a : K.S.V.field A) (l : 0 ≤ Λ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (H) :
    rawHull K.S.V.const (θ * Λ) N A ≤ mixed (θ * Λ) H A + exc N (H ⊔ R) + θ * (exc R H + (Λ * exc R A - rawHull K.S.V.const Λ R A)) := by
  have p := mul_nonneg t0 l
  have c : θ * mixed Λ (H ⊓ R) A ≤ mixed (θ * Λ) (H ⊓ R) A := mul_unnormalisedHull_le l t0 t1
  rw [← mixed_const n a p, ← mixed_const r a l, ← excess_inf_self₂ R H]
  linear_combination mixed_le_add p N (H ⊔ R) A + mixed_sup r a p H + c + θ * mixed_le_add l R (H ⊓ R) A

structure IsIdeal (J : ℕ → SubsystemClass (Fun K.k)) : Prop where
  part (n) : K.S.V.field (J n).part
  whole (n) : (J n).whole.Over K.S.V.const K.S.V.field
  share : Tendsto (fun n => (K.centre.freeze (J n)).share) (hyperfilter ℕ) (𝓝 1)

abbrev frozen (J : ℕ → SubsystemClass (Fun K.k)) (n : ℕ) := (K.centre.freeze (J n)).sub

def colength (u : ℕ → ℕ) (J : ℕ → SubsystemClass (Fun K.k)) (X : ℕ → Sys (Fun K.k)) (Λ : ℝ) : ℝ :=
  (K.scaled u).hull (X * fun n => (J n).whole) Λ - ((K.upow (hyperfilter ℕ)).scaled u).hull (seq K.centre.toHom X * frozen J) Λ

theorem IsIdeal.over (j : IsIdeal J) (u) : ((K.upow (hyperfilter ℕ)).scaled u).Over (frozen J) := (j.share.eventually_ne one_ne_zero).mono fun n h => by
  rw [Centre.freeze, share_subsys] at h
  rw [frozen, Centre.freeze, sub_subsystemClassMk]
  exact Sys.over_sys.2 ⟨const_const _, field_map _ (Sys.over_sys.1 (j.whole n)).2.1, (exc_nonneg ..).lt_of_ne' (div_ne_zero_iff.1 h).1⟩

theorem IsIdeal.tendsto (j : IsIdeal J) (x : (K.scaled u).Over X) (l : 0 ≤ Λ) :
    Tendsto (fun E : (K.scaled u).Pad => colength u J (E.sys * X) Λ) ((K.scaled u).late .univ) (𝓝 (colength u J X Λ)) := by
  let e := changes K.centre.toHom u
  have a := x.mul (.of_forall j.whole)
  have b := (e.over x).mul (j.over u)
  have := (tendsto_hullOver_pad .univ a l).sub <| tendsto_hullOver_mul (s := .univ) b (.of_forall fun E : Pad _ => e.rational E.rational)
    (fun i m => (tendsto_width_free m).congr fun E => by rw [(e.even E.even).deg_eq]) l
  simp only [mul_comm _ (e.sys (Pad.sys _))] at this
  simpa only [hullOver_univ a l, hullOver_univ b l, hullOver_univ ((Pad.over _).mul a) l, hullOver_univ ((e.over (Pad.over _)).mul b) l, colength, seq_mul, mul_assoc] using! this

theorem thins_rawHull (x : (K.scaled u).Over X) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ p in thins O B u, ∀ᶠ n in hyperfilter ℕ, ∀ N A, sys N A = p.pad n * X n →
    |rawHull K.S.V.const (Λ * p.κ n) N A - (K.scaled u).hull X Λ * (p.κ n * exc N A)| ≤ ε * (p.κ n * exc N A) := by
  filter_upwards [(tendsto_pad x l).eventually (eventually_abs_sub_lt _ e).eventually_nhds] with p h
  filter_upwards [(tendsto_hullIn (p.line.over.mul x) p.κ_pos l).eventually h, p.line.over.mul x] with n h o N A s
  rw [Pi.mul_apply, ← s] at h o
  have pos := mul_pos (p.κ_pos n) (Sys.over_sys.1 o).2.2
  rw [Sys.hull_sys, div_div, mul_comm (exc N A), div_sub' pos.ne', abs_div, abs_of_pos pos, div_lt_iff₀ pos, mul_comm (_ * _)] at h
  exact h.le

theorem IsIdeal.thins (j : IsIdeal J) (x : (K.scaled u).Over X) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ p in thins O B u, ∀ᶠ n in hyperfilter ℕ, ∀ H N A,
    subsystemClassMk H N A = J n * full (p.pad n * X n) →
      |mixed (Λ * p.κ n) H A - ((K.upow (hyperfilter ℕ)).scaled u).hull (seq K.centre.toHom X * frozen J) Λ * (p.κ n * exc N A)| ≤ ε * (p.κ n * exc N A) := by
  have z := ((changes K.centre.toHom u).over x).mul (j.over u)
  filter_upwards [(tendsto_seq K.centre.toHom z l).eventually (eventually_abs_sub_lt _ e).eventually_nhds] with p h
  have o := (p.isPad_seq K.centre.toHom).box.even.over.mul z
  have t := (tendsto_hullIn o p.κ_pos l).mul j.share
  rw [mul_one] at t
  filter_upwards [t.eventually h, o, p.line.over.mul x] with n h o ox H N A s
  rw [Pi.mul_apply] at ox
  have pos : 0 < p.κ n * exc N A := mul_pos (p.κ_pos n) <| by
    rw [← Sys.rank_sys, ← whole_subsystemClassMk H, s, whole_mul, whole_full]; exact ((j.whole n).mul ox).pos
  replace s := congr(K.centre.freeze $s)
  rw [freeze_eq, K.centre.freeze_mul_full (j.part n) ox.source] at s
  have sub : sys (Fun.const _ H) (Fun.map K.centre.emb A) = (seq K.centre.toHom p.pad * ((changes K.centre.toHom u).sys X * frozen J)) n := by
    simpa only [sub_subsystemClassMk, SubsystemClass.sub_mul, sub_full, Pi.mul_apply, map_mul, mul_comm (SubsystemClass.sub _), mul_assoc] using! congr(SubsystemClass.sub $s)
  have sh := congr(SubsystemClass.share $s)
  rw [share_mul, SubsystemClass.share.eq_1 (full _), sub_full, whole_full, div_self (Balls.over_map _ ox).pos.ne', mul_one, share_subsys, Emb.excess_hom_eq] at sh
  rw [← sub, ← sh, Sys.hull_sys, div_right_comm, div_mul_div_cancel₀ (Sys.over_sys.1 (sub ▸ o)).2.2.ne', div_div, div_sub' pos.ne', abs_div, abs_of_pos pos,
    div_lt_iff₀ pos, mul_comm (_ * _)] at h
  exact h.le

theorem thins_corank (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (x : (K.scaled u).Line X) (e : 0 < ε) :
    ∀ᶠ p in thins O B u, ∀ᶠ n in hyperfilter ℕ, ∀ H N A, subsystemClassMk H N A = O.moving B (u n) * full (p.pad n * X n) →
      ∃ R, K.S.V.const R ∧ R ≤ N ∧ (∀ S, On S N → On S A → On S R) ∧ exc R A ≤ ε * exc N A ∧ exc N (H ⊔ R) ≤ (O.weight B + ε) * (p.κ n * exc N A) := by
  have y := x.mul (O.line_power t B.members)
  have j : IsIdeal fun n => O.moving B (u n) := ⟨fun _ => O.moving_mem .., fun _ => by simpa using (O.fixed_prod _).isOver.pow _,
    by simpa only [Origin.freeze_moving] using! (h.proper.tendsto_share K.centre).comp t⟩
  have many := fun {Λ} => h.min_le_hull K.centre t (Y := Nagata.up K.centre.toHom X) (Λ := Λ) (x.map (changes _ u))
  have few := fun {Λ} => y.hull_eq (Λ := Λ)
  have v0 := Growth.vol_nonneg (Varieties.Nef.cls (𝓕 := K.scaled u) (X * O.power B.members u))
  rw [h.vol_hammingBallSystem _ t x.rational, vol_up _ y.rational] at many
  generalize (K.scaled u).vol _ = v at many few v0
  obtain ⟨Λ, l, big⟩ : ∃ Λ > v, (v + ε) / ε ≤ Λ := ((eventually_gt_atTop _).and (eventually_ge_atTop _)).exists
  have l0 := v0.trans_lt l
  replace many := (min_eq_left (by linarith [h.weight_pos])).ge.trans (many l0.le)
  filter_upwards [thins_rawHull y.over l0.le (half_pos e), j.thins x.over l0.le (half_pos e)] with p hi lo
  filter_upwards [hi, lo, p.line.over.mul x.over] with n hi lo o H N A s
  have ⟨m, w, pos⟩ := O.moving_of_eq B _ o s
  have κ0 := p.κ_pos n
  have z := mul_pos l0 κ0
  have r := isMinimiser m.source z.le A
  replace hi := (abs_le.1 (hi N A (w.trans (by simp only [Pi.mul_apply]; ac_rfl)))).2
  replace lo := (abs_le.1 (lo H N A s)).1
  rw [few l0.le, min_eq_left l.le, r.eq] at hi
  rw [div_le_iff₀ e] at big
  refine ⟨_, r.mem, r.le, fun _ => on_minimiser z.le, le_of_mul_le_mul_left ?_ z, ?_⟩
  · linear_combination hi + p.κ n * exc N A * (big + e / 2) + exc_nonneg N (minimiser K.S.V.const (Λ * p.κ n) N A)
  · have := mixed_le_add z.le H (minimiser K.S.V.const (Λ * p.κ n) N A) A
    grw [mixed_const r.mem m.kernel z.le, unnormalisedHull_le_mul r.mem z.le] at this
    rw [sup_comm, exc_sup_eq_sub_of_le m.le]
    rw [show O.hammingBallSystem K.centre B u = frozen fun n => O.moving B (u n) from funext fun _ => by rw [frozen, O.freeze_moving], show Nagata.up _ X = seq K.centre.toHom X from rfl] at many
    linear_combination hi + lo + this + p.κ n * exc N A * many

end RankTwoForms.Diagonals.Colength
