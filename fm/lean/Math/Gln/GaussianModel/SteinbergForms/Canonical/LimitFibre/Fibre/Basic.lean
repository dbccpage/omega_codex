import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.UnitsLargeSets

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub Filling.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Limit (Scaled)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable {I ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} {S : Set Site} {s t : ℝ} {L : Lin} [Tensor L] [ValuedField L]

namespace Limit

theorem tendsto_len_twist {M X : L.Mod ι} (l : M ≤ X) (w : X ≲ ball 0) : Tendsto (fun θ => len M (twist θ X) / θ) atTop (𝓝 (rk (ValuedField.span M))) := by
  obtain ⟨s, p, b⟩ := w.exists_pos
  have up : ∀ᶠ θ in atTop, len M (twist θ X) / θ ≤ rk (ValuedField.span M) :=
    (eventually_gt_atTop 0).mono fun θ p => (div_le_iff₀' p).2 (len_le_mul_rk p.le (twist_le_twist le_rfl l))
  refine tendsto_order.2 ⟨fun r lt => ?_, fun r lt => up.mono fun _ h => h.trans_lt lt⟩
  obtain ⟨u, lt, pos⟩ := (((tendsto_lead_atTop M).eventually_const_lt lt).and (eventually_ge_atTop 0)).exists
  obtain ⟨V, le, e⟩ := exists_lat_le (twist (-u) M)
  rw [lead, ← e, red.rk_eq] at lt
  filter_upwards [eventually_gt_atTop (s + u), (((tendsto_const_nhds (x := (s + u) * rk V)).div_atTop tendsto_id).const_sub (rk V)).eventually_const_lt
    (u := r) (by simpa)] with θ big h
  have pθ : 0 < θ := by linarith
  refine h.trans_le ((le_div_iff₀ pθ).2 ?_)
  calc _ = (θ - s - u) * rk V := by dsimp; field_simp; ring
    _ = len (lat V) (ball (θ - s - u)) := (len_lat_ball _ (by linarith)).symm
    _ ≤ len (twist (-u) M) (twist (-u) (twist θ X)) := len_mono le (by simpa [twist_twist, show θ - s - u + s = -u + θ by ring] using twist_le_twist (le_refl (θ - s - u)) b)
    _ = _ := len_twist ..

theorem tendsto_len_ball {A : L.Mod ι} (l : A ≤ ball 0) : Tendsto (fun θ => len A (ball θ) / θ) atTop (𝓝 (rk (span A))) := by
  simpa using tendsto_len_twist l .rfl

theorem tame [Countable I] {a : ∀ i, (K i).Map ι κ} (h : ∀ᶠ i in 𝒰, (a i).act (ball 0) ≤ ball (t * M i)) : Tame 𝒰 M a := by
  choose S c o using fun i => exists_on (a i).graph
  exact .of_on (Set.countable_iUnion c) (fun i => On.mono (o i) (Set.subset_iUnion S i)) h

theorem exists_limit [Countable I] (v : Scaled V) {a : ∀ i, (K i).Map ι κ} (h : ∀ i, (a i).act (ball 0) ≤ ball 0) : ∃ b, Tends V a b :=
  (tame (t := 0) (.of_forall (by simpa only [zero_mul]))).exists_tends v

theorem tends_of_rank {a c : ∀ i, (K i).Map ι κ} {b} (h : Tends V a b) (k : Tame 𝒰 M c) (r : Tendsto (fun i => rk (a i - c i).range) 𝒰 (𝓝 0)) : Tends V c b :=
  have := h.sites; have := k.sites
  ⟨k, h.lim ▸ (V.lim_eq_of_tendsto (by simpa only [Lin.Map.dist_graph, mul_zero] using r.const_mul 2)).symm⟩

theorem tends_diag {a : ∀ i, (K i).Map Unit Unit} {b} (h : Tends V a b) : Tends V (fun i => diag ι (a i)) (diag ι b) := by
  classical
  have := Fintype.ofFinite ι
  have e {L : Lin} [Tensor L] (a : L.Map Unit Unit) :
      diag ι a = ∑ j, (Lin.Map.ofMat (.extend fun _ => j)).comp (a.comp (.ofMat (.pull fun _ => j))) := by
    ext; simp [Maass.Reduction.ValuationRanks.Valuations.diag_apply, Function.extend_def, Subsingleton.elim (Classical.choose _) ()]
  simp only [e]; exact .sum _ fun j _ => (Tends.ofMat _).comp (h.comp (.ofMat _))

theorem exists_lift (v : Scaled V) (b : V.K.Map ι κ) (w : b.act (ball 0) ≲ ball 0) [Countable I] : ∃ a : ∀ i, (K i).Map ι κ, (∀ i, (a i).act (ball 0) ≲ ball 0) ∧ Tends V a b := by
  obtain ⟨a, l, e⟩ := V.exists_lim_map b
  obtain ⟨t, w, p⟩ := (w.eventually.and (eventually_gt_atTop 0)).exists
  have D {L : Lin} [Tensor L] [ValuedField L] (a : L.Map ι κ) : (lat a.graph).map .fst = a.submodulePreimage (ball 0) ⊓ ball 0 := by
    ext; rw [mem_map_fst, lat, ← ball_prod]; simp only [rel_inf, rel_prod, mem_inf, preact_eq_relPreimage, mem_relPreimage]; tauto
  have T (s) (p : 0 < s) := V.tendsto_len (.of_forall v.pos) (fun i => (a i).graph) (fun i => (⊥ : (K i).Sub ι)) .fst 1 p
  simp only [ValuedLimit.lim_bot, lat_bot, Lin.Sub.map_bot, bot_sup_eq, e, D] at T
  have B : ball t ≤ b.submodulePreimage (ball 0) ⊓ ball 0 := le_inf (act_le_iff.1 (by rwa [act_ball])) (ball_le_ball p.le)
  replace T := (T (t + 1) (by positivity)).sub (T t p)
  rw [len_eq_of_le_right _ (ball_le_ball (lt_add_one t).le), inf_eq_right.2 B, len_ball_ball (lt_add_one t).le] at T
  have H (i) : ∃ c : (K i).Map ι κ, c.act (ball 0) ≤ ball (-((t + 1) * M i)) ∧
      rk (a i - c).range ≤ Nat.card ι - rk (lead ((t + 1) * M i) ((a i).submodulePreimage (ball 0) ⊓ ball 0)) := by
    obtain ⟨X, h⟩ := exists_isStage ((t + 1) * M i) ((a i).submodulePreimage (ball 0) ⊓ ball 0)
    obtain ⟨q, -, x, y⟩ := exists_proj_act (ball 0) X
    refine ⟨(a i).comp q, ?_, ?_⟩
    · simpa [y, inf_comm, lat, twist_le_iff, -Hom.map_inf] using (act_twist ..).ge.trans (act_le_iff.2 (h.low.trans inf_le_left))
    · rw [← h.red_eq, red.rk_eq]
      linarith [(a i - (a i).comp q).rk_ker_add_range, rk_mono (show X ≤ (a i - (a i).comp q).ker from fun u m => by simp [x u m])]
  choose c y z using H
  have k : Tame 𝒰 M c := tame (t := -(t + 1)) (.of_forall (by simpa only [neg_mul]))
  have := k.sites
  refine ⟨c, fun i => within_ball (y i) 0, k, e ▸ (V.lim_eq_of_tendsto (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa using (T.const_sub (Nat.card ι : ℝ)).const_mul 2))).symm⟩
  have := (slope_len_ball ((a i).submodulePreimage (ball 0) ⊓ ball 0) (mul_lt_mul_of_pos_right (lt_add_one t) (v.pos i))).2
  rw [Lin.Map.dist_graph]; rw [← sub_mul, add_sub_cancel_left, one_mul, sub_div] at this
  linarith [z i]

variable (V) in
def Fills (A : ∀ i, (K i).Mod κ) (N : V.K.Mod κ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a : ∀ i, (K i).Map ι κ) (b : _), Tends V a b ∧ (fun i => (a i).act (ball 0)) = A ∧ b.act (ball 0) = N

theorem fills {a : ∀ i, (K i).Map ι κ} {b} (h : Tends V a b) : Fills V (fun i => (a i).act (ball 0)) (b.act (ball 0)) := ⟨_, _, a, b, h, rfl, rfl⟩

namespace Fills
variable {A B : ∀ i, (K i).Mod κ} {N P : V.K.Mod κ}

theorem congr (h : Fills V A N) (e : ∀ i, A i = B i) : Fills V B N := funext e ▸ h

protected theorem sup : Fills V A N → Fills V B P → Fills V (fun i => A i ⊔ B i) (N ⊔ P) := by
  rintro ⟨ι, _, a, b, h, rfl, rfl⟩ ⟨μ, _, a', b', h', rfl, rfl⟩
  have e {L : Lin} [Tensor L] [ValuedField L] (a : L.Map ι κ) (b : L.Map μ κ) :
      (a.comp (.ofMat .fst) + b.comp (.ofMat .snd)).act (ball 0) = a.act (ball 0) ⊔ b.act (ball 0) := by
    rw [show a.comp (.ofMat .fst) + b.comp (.ofMat .snd) = (Lin.Map.ofMat (.fst + .snd)).comp (a.prod b) by ext; simp, act_comp, ← ball_prod,
      act_prod, act_ofMat, Lin.Sub.sup_eq_map]
  simpa only [e] using fills ((h.comp (.ofMat .fst)).add (h'.comp (.ofMat .snd)))

theorem finsetSup {α : Type*} (s : Finset α) {A : α → ∀ i, (K i).Mod κ} {N : α → V.K.Mod κ} (h : ∀ j, Fills V (A j) (N j)) :
    Fills V (fun i => s.sup (A · i)) (s.sup N) := by
  induction s using Finset.cons_induction with
  | empty => simpa using fills (Tends.zero (V := V) (ι := κ) (κ := κ))
  | cons j s _ k => simpa only [Finset.sup_cons] using (h j).sup k

protected theorem act {a : ∀ i, (K i).Map κ μ} {b} (h : Tends V a b) : Fills V A N → Fills V (fun i => (a i).act (A i)) (b.act N) := by
  rintro ⟨_, _, _, _, k, rfl, rfl⟩; simpa only [act_comp] using fills (h.comp k)

variable (v : Scaled V)
include v

theorem bounded : Fills V A N → N ≲ ball 0 := by rintro ⟨_, _, _, _, k, rfl, rfl⟩; exact within_ball_iff.2 (k.exists_le v)

theorem tendsto_sup (t : ℝ) : Fills V A N → Fills V B P → Tendsto (fun i => len (A i) (B i ⊔ ball (t * M i)) / M i) 𝒰 (𝓝 (len N (P ⊔ ball t))) := by
  rintro ⟨ι, _, a, b, h, rfl, rfl⟩ ⟨μ, _, a', b', h', rfl, rfl⟩; exact h.tendsto_len_sup v h' t

theorem tendsto (t : ℝ) : Fills V A N → Tendsto (fun i => len (A i) (ball (t * M i)) / M i) 𝒰 (𝓝 (len N (ball t))) := by
  rintro ⟨ι, _, a, b, h, rfl, rfl⟩; exact h.tendsto_len v t

theorem le_of_tendsto (h : Fills V A N) (k : Fills V B P) (l : ∀ t, Tendsto (fun i => len (A i) (B i ⊔ ball (t * M i)) / M i) 𝒰 (𝓝 0)) : N ≤ P :=
  have := h.bounded v
  le_of_forall_le_sup_ball fun t => le_of_len (by within) (tendsto_nhds_unique (h.tendsto_sup v t k) (l t)).le

theorem le (h : Fills V A N) (k : Fills V B P) (l : ∀ i, A i ≤ B i) : N ≤ P :=
  h.le_of_tendsto v k fun t => by simp [len_of_le (le_sup_of_le_left (l _))]

theorem eq (h : Fills V A N) (k : Fills V B P) (l : ∀ i, A i = B i) : N = P := (h.le v k (l · |>.le)).antisymm (k.le v h (l · |>.ge))

theorem le_ball (h : Fills V A N) (l : ∀ i, A i ≤ ball 0) : N ≤ ball 0 := by simpa using h.le v (fills .one) (by simpa)

theorem summand {X : ∀ i, (K i).Sub κ} (h : Fills V (fun i => lat (X i)) N) : N = lat (span N) ∧ Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (rk (span N))) := by
  have l := h.le_ball v fun _ => lat_le_ball _
  have T (t) (p : 0 < t) : Tendsto (fun i => rk (X i)) 𝒰 (𝓝 (len N (ball t) / t)) := ((h.tendsto v t).div_const t).congr fun i => by
    have := v.pos i; rw [len_lat_ball _ (by positivity)]; field_simp
  have e : rk (span N) = len N (ball 1) / 1 := tendsto_nhds_unique (tendsto_len_ball l)
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun t p => tendsto_nhds_unique (T 1 one_pos) (T t p)))
  exact ⟨eq_lat (le_lat_iff.2 ⟨le_rfl, l⟩) (by simp [e]), e ▸ T 1 one_pos⟩
end Fills

variable [SteinbergRankThree.Datum]

theorem lenIn_mem (s t) (a : Bop L) : lenIn s t a ∈ Set.Icc 0 |t - s| :=
  ⟨len_nonneg .., (FilledFibreForms.len_inf_ball_le ..).trans (mul_le_of_le_one_right (abs_nonneg _) (by simpa using! a.rank_le_one))⟩
end Limit

variable [SteinbergRankThree.Datum] {a c : ∀ i, Bop (K i)} {b d : Bop V.K}

theorem exists_goes [Countable I] (v : Scaled V) (h : ∀ᶠ i in 𝒰, Deep (t * M i) (a i)) : ∃ b, Goes V a b :=
  let ⟨b, t⟩ := (Limit.tame (h.mono fun _ => Bop.deep_iff.1)).exists_tends v; ⟨.mk b (t.exists_le v), t⟩

theorem exists_goes_to [Countable I] (v : Scaled V) (b : Bop V.K) : ∃ t a, (∀ i, Deep (t * M i) (a i)) ∧ Goes V a b := by
  classical
  obtain ⟨a, -, h⟩ := Limit.exists_lift v (Bop.val b) b.lattice_within
  obtain ⟨t, l⟩ := h.le
  let c i : Bop (K i) := if l : (a i).act (ball 0) ≤ ball (t * M i) then .mk (a i) ⟨_, l⟩ else 0
  have k (i) : Deep (t * M i) (c i) := by unfold c; split; exacts [Bop.deep_iff.2 ‹_›, .zero]
  obtain ⟨d, g⟩ := exists_goes v (.of_forall k)
  exact ⟨t, c, k, Bop.ext (Tends.unique g h (l.mono fun i l => by simp only [c, dite_eq_left l]; rfl)) ▸ g⟩

namespace Goes
protected theorem zero : Goes V (fun _ => 0) 0 := Tends.zero
protected theorem one : Goes V (fun _ => 1) 1 := Tends.one
protected theorem add (h : Goes V a b) (k : Goes V c d) : Goes V (fun i => a i + c i) (b + d) := Tends.add h k
protected theorem mul (h : Goes V a b) (k : Goes V c d) : Goes V (fun i => a i * c i) (b * d) := Tends.comp h k
protected theorem neg (h : Goes V a b) : Goes V (fun i => -a i) (-b) := Tends.neg h
protected theorem sub (h : Goes V a b) (k : Goes V c d) : Goes V (fun i => a i - c i) (b - d) := by simpa only [sub_eq_add_neg] using h.add k.neg
protected theorem perm (h : Goes V a b) (g : Equiv.Perm Site) : Goes V (fun i => g • a i) (g • b) := Tends.perm h g
protected theorem unique (h : Goes V a b) (k : Goes V c d) (e : ∀ᶠ i in 𝒰, a i = c i := by simp) : b = d :=
  Bop.ext (Tends.unique h k (e.mono fun _ => congrArg _))
theorem lies (h : Goes V a b) (o : ∀ i, (a i).On S) : b.On S := Tends.on h (.of_forall o)

variable (v : Scaled V)
include v

theorem deep (h : Goes V a b) (l : ∀ᶠ i in 𝒰, Deep (t * M i) (a i)) : Deep t b := Bop.deep_iff.2 (Tends.act_le v h (l.mono fun _ => Bop.deep_iff.1))

protected theorem power (t) : Goes V (fun i => (Bop.power (K i) (t * M i)).1) (Bop.power _ t).1 := Tends.scalarMap v t

theorem tendsto (h : Goes V a b) (s t) : Tendsto (fun i => lenIn (s * M i) (t * M i) (a i) / M i) 𝒰 (𝓝 (lenIn s t b)) := by
  simp only [lenIn_eq_max, ← max_div_div_right (v.pos _).le, zero_div, sub_div]
  exact ((Tends.tendsto_len v h t).sub (Tends.tendsto_len v h s)).max tendsto_const_nhds
end Goes

end SteinbergForms.Canonical
