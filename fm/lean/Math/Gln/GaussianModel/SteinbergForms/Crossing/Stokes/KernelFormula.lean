import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.FreeGauge
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology FilledFibreForms Finset
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open scoped NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {S : Set Site} {D E F D' E' : Divisor n} {a b c r : Y.Pt → Bop K}
  {A B : Y.Pt → K.Sub Unit}

theorem rk_diag_proj {ι : Type} [Finite ι] {q : Bop K} {X : K.Sub ι} (o : q.On Sᶜ) (l : ‖q‖ ≤ 1) (e : q * q = q) (h : On S X) : rk ((diag ι (Bop.val q)).image X) = q.rank * rk X := by
  have t {M : K.Mod ι} (l : M ≤ ball 0) := Lifting.tendsto_len_twist l .rfl
  simpa using tendsto_nhds_unique (t ((diag_le_self o l (lies_lat.2 h)).trans (lat_le_ball X)))
    (((t (lat_le_ball X)).const_mul q.rank).congr fun _ => by rw [twist_ball, len_diag_proj o l e (lies_lat.2 h) (lat_within_ball ..), mul_div_assoc])

omit [SteinbergRankThree.Datum] in
theorem excess_image_eq₃ {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ] (f : L.Map ι κ) (X V) : exc (f.image X) V = exc X (f.preimage V) := by
  have := Lifting.rk_image_add f (X ⊓ f.preimage V)
  rw [inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le), Lin.Map.image_inf_preimage] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [Lifting.rk_image_add f X]

omit [SteinbergRankThree.Datum] in
theorem excess_inf_of_le_ranked {L : Lin} [Ranked L] {ι : Type} [Finite ι] {X V Z : L.Sub ι} (l : X ≤ Z) : exc X (V ⊓ Z) = exc X V := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm V, ← inf_assoc, inf_eq_left.2 l]

namespace Fibre

variable (Y) in
def Valued (D : Divisor n) (A : Y.Pt → K.Sub Unit) (X : K.Sub (Fin (Y.dim D))) : Prop :=
  X ≤ Y.frame D ∧ ∀ E, ∃ M, Y.gauss.Reads E (fun y => sub (A y)) (sub M) ∧ (Y.gauss.jet D E).image X ≤ M

namespace Valued
variable {X X' : K.Sub (Fin (Y.dim D))}

theorem top : Y.Valued D ⊤ (Y.frame D) := ⟨le_rfl, fun E => ⟨Y.gauss.jets E, by simpa only [Pi.top_apply, Lax.map_top] using .top, (Lin.Map.image_mono _ le_top).trans (Y.gauss.range_le D E)⟩⟩
theorem bot : Y.Valued D ⊥ ⊥ := ⟨bot_le, fun E => ⟨⊥, by simpa using .bot, by simp⟩⟩

theorem sup (h : Y.Valued D A X) (k : Y.Valued D B X') : Y.Valued D (A ⊔ B) (X ⊔ X') := ⟨sup_le h.1 k.1, fun E =>
  let ⟨M, p, l⟩ := h.2 E; let ⟨N, q, m⟩ := k.2 E; ⟨M ⊔ N, by simpa using p.sup q, (Lin.Map.image_sup ..).trans_le (sup_le_sup l m)⟩⟩

theorem jet_image (p : Y.Acts D E a) (F X) : (Y.gauss.jet E F).image ((Y.act D E a).image X) = (Y.gauss.onJets F a).image ((Y.gauss.jet D F).image X) := by
  rw [← Lin.Map.image_comp, Y.gauss.jet_act F p.mem p.off, Lin.Map.image_comp]

theorem image (h : Y.Valued D A X) (p : Y.Acts D E a) : Y.Valued E (fun y => (Bop.val (a y)).image (A y)) ((Y.act D E a).image X) := ⟨p.image_le _, fun F =>
  let ⟨_, q, l⟩ := h.2 F; ⟨_, by simpa only [act_sub] using q.act p.mem p.off, (jet_image p ..).trans_le (Lin.Map.image_mono _ l)⟩⟩

theorem preimage (h : Y.Valued D A X) (p : Y.Acts E D a) : Y.Valued E (fun y => (Bop.val (a y)).preimage (A y)) (Y.frame E ⊓ (Y.act E D a).preimage X) :=
  ⟨inf_le_left, fun F => let ⟨M, q, l⟩ := h.2 F; ⟨Y.gauss.jets F ⊓ (Y.gauss.onJets F a).preimage M,
    by simpa only [preact_sub, GaussianFoundations.Hom.map_inf] using q.preact p.mem p.off, le_inf ((Lin.Map.image_mono _ le_top).trans (Y.gauss.range_le ..))
      (Lin.Map.image_le_iff.1 ((jet_image p ..).ge.trans ((Lin.Map.image_mono _ (Lin.Map.image_le_iff.2 inf_le_right)).trans l)))⟩⟩

theorem rk_le (h : Y.Valued D A X) : rk X ≤ rk (Y.frame D) * Y.gauss.mean fun y => rk (A y) := by
  obtain ⟨M, p, l⟩ := h.2 D
  have z : X ⊓ (Y.gauss.jet D D).ker = ⊥ := (sub_le_ball_iff (t := 0)).1 <| sub_within_iff.1 <| LE.le.trans_within (by
    rw [← Y.gauss.into le_rfl, GaussianFoundations.Hom.map_inf]
    exact inf_le_inf (sub.mono h.1) ((preact_sub ..).ge.trans (preact_mono _ (by simp)))) (Y.gauss.bounded D)
  have := Lifting.rk_image_add (Y.gauss.jet D D) X
  rw [z, rk_bot, add_zero] at this
  exact this.ge.trans ((rk_mono l).trans (by simpa using p.rk_eq.le))

end Valued

theorem excess_ker_le (p : Y.Acts D E a) (q : Y.Acts D F b) :
    exc (Y.frame D ⊓ (Y.act D E a).ker) (Y.frame D ⊓ (Y.act D F b).ker) ≤ rk (Y.frame F) * Y.gauss.mean fun y => exc (Bop.val (a y)).ker (Bop.val (b y)).ker := by
  rw [inf_comm _ (Y.act D F b).ker, excess_inf_of_le_ranked inf_le_left]
  simpa only [Lin.Map.rk_image] using! ((Valued.bot.preimage p).image q).rk_le

theorem dist_ker_le {ε} (pb : Y.Acts E E' b) (pa : Y.Acts E F a) (pc : Y.Acts D F c) (wide : rk (Y.frame D) ≤ rk (Y.frame F))
    (near : (Y.gauss.mean fun y => dist ((Bop.val (a y)).preimage (Bop.val (c y)).range) (Bop.val (b y)).ker) ≤ ε) :
    dist (Y.frame E ⊓ (Y.act E F a).preimage (Y.act D F c).range) (Y.frame E ⊓ (Y.act E E' b).ker) ≤
      rk (Y.frame E') * ε + (rk (Y.frame F) * ε + (rk (Y.frame F) - rk (Y.frame D))) := by
  have := rk_nonneg (Y.frame E'); have := rk_nonneg (Y.frame F)
  rw [dist_eq_excess_add_excess]
  refine add_le_add ?_ ?_ <;> conv_lhs => arg 2; rw [inf_comm]
  all_goals rw [excess_inf_of_le_ranked inf_le_left]
  · have v := (((Valued.top.image pc).preimage pa).image pb).rk_le
    rw [pc.image_frame, Lin.Map.rk_image] at v
    refine v.trans (mul_le_mul_of_nonneg_left (le_trans ?_ near) (rk_nonneg _))
    gcongr with y
    rw [Lin.Map.rk_image]; exact excess_le_dist₂ ((Bop.val (a y)).preimage (Bop.val (c y)).range) _
  · have v : rk ((Y.act E F a).image (Y.frame E ⊓ (Y.act E E' b).ker) ⊔ (Y.act D F c).range) ≤ rk (Y.frame F) * (ε + Y.gauss.rank c) := by
      refine pc.image_frame ▸ (((Valued.bot.preimage pb).image pa).sup (Valued.top.image pc)).rk_le.trans ?_
      grw [← near, Frames.List.rank, ← Y.gauss.mean.map_add]
      refine mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)
      gcongr with y
      exact sub_le_iff_le_add.1 ((excess_image_eq₃ ..).trans_le ((excess_le_dist₂ ..).trans (dist_comm ..).le))
    rw [← excess_image_eq₃, exc]
    nlinarith [Y.gauss.le_rk_act pc, Y.gauss.rank_le_one c]

theorem preimage_sup_eq_bot [n.AtLeastTwo] {ι : Type} {e : ι → Fin 2 → Fin n → ℝ≥0} {u : ι → Y.Pt → Bop K} {s : Finset ι} {i v}
    (far : ∀ j ∈ s, ¬(E - .mono Wall.coord (e j ⊔ e i)).Ample) (pu : ∀ i, Y.Acts D (E - .mono Wall.coord (e i)) (u i))
    (pv : Y.Acts (E - .mono Wall.coord (e i)) D v) (inv : v * u i =ᶠ[Y.large] 1) :
    Y.frame D ⊓ (Y.act D E (u i)).preimage (s.sup fun j => (Y.act D E (u j)).image (Y.frame D)) = ⊥ := by
  classical
  have one (e) : Y.Acts (E - .mono Wall.coord e) E 1 := .one (sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by simp))
  have eq (j) := (congrArg _ (one_mul _).symm).trans ((one (e j)).act_mul (pu j))
  have le (j X) : (Y.act D E (u j)).image X ≤ Y.part E (.mono Wall.coord (e j)) := by rw [eq, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
  have z := (Y.graded.distrib E (s.image e) (e i)).le.trans (Finset.sup_le (a := ⊥) <| forall_mem_image.2 fun j m => by
    rw [Frames.part, ← (one _).image_frame, Y.frame_eq_bot (far j m), Lin.Map.image_bot])
  refine bot_unique fun x m => ?_
  obtain ⟨m, k⟩ := Lin.Sub.mem_inf.1 m
  replace z := z (Lin.Sub.mem_inf.2 ⟨by rw [sup_image]; exact sup_mono_fun (fun j _ => le j _) (Lin.Map.mem_preimage.1 k), le i _ (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)⟩)
  rw [eq] at z
  replace z : Y.act D _ (u i) x ∈ (⊥ : K.Sub _) := (rk_eq_zero.1 (((Valued.bot.preimage (one (e i))).rk_le.trans (by simp)).antisymm (rk_nonneg _))).le
    (Lin.Sub.mem_inf.2 ⟨(pu i).image_le _ (Lin.Map.mem_image.2 ⟨x, m, rfl⟩), Lin.Map.mem_preimage.2 z⟩)
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
  rw [← (Frames.Acts.one (Y := Y.toFrames) (le_refl D)).one_comp, Lin.Map.comp_apply]
  generalize Y.act D D 1 y = x at z
  simp [← Y.gauss.act_congr (pv.mul (pu i)) (.one le_rfl) inv, pv.act_mul (pu i), Lin.Sub.mem_bot.1 z]

theorem preimage_sup_sum {ι κ : Type} [Fintype κ] {u : ι × κ → Y.Pt → Bop K} (P : Packing K κ S) (le : Y.sites ⊆ S) (pu : ∀ i, Y.Acts D E (u i))
    (h : ∀ s : Finset _, ∀ i ∉ s, Y.frame D ⊓ (Y.act D E (u i)).preimage (s.sup fun j => (Y.act D E (u j)).image (Y.frame D)) = ⊥) (s : Finset ι) (i) (out : i ∉ s) :
    letI r (i) := Y.act D E (∑ k, u (i, k) * fun _ => P.w k); Y.frame D ⊓ (r i).preimage (s.sup fun j => (r j).image (Y.frame D)) = ⊥ := by
  classical
  have pc {c : Bop K} (o : c.On Sᶜ) : Y.Acts D D fun _ => c := .const (On.mono o (Set.compl_subset_compl.2 le))
  have e (i x) : Y.act D E (∑ k, u (i, k) * fun _ => P.w k) x = ∑ k, Y.act D E (u (i, k)) (Y.act D D (fun _ => P.w k) x) := by
    simp [Frames.Acts.act_sum fun k _ => (pu (i, k)).mul (pc (P.on_w k)), fun k => (pu (i, k)).act_mul (pc (P.on_w k))]
  refine bot_unique fun x m => ?_
  obtain ⟨m, l⟩ := Lin.Sub.mem_inf.1 m
  have fr (k x) := (pc (P.on_w k)).image_le ⊤ (Lin.Map.mem_image.2 ⟨x, Lin.Sub.mem_top, rfl⟩)
  have each (k) : Y.act D D (fun _ => P.w k) x = 0 := by
    let t := (insert i s ×ˢ univ).erase (i, k)
    have mem {j} (m : j ∈ t) (x) := le_sup (f := fun j => (Y.act D E (u j)).image (Y.frame D)) m (Lin.Map.mem_image.2 ⟨_, fr j.2 x, rfl⟩)
    replace l := Finset.sup_le (a := t.sup fun j => (Y.act D E (u j)).image (Y.frame D)) (fun j m => Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2
      (by rw [e]; exact sum_mem fun c _ => mem (j := (j, c)) (by simp [t, m, ne_of_mem_of_not_mem m out]) x)) (Lin.Map.mem_preimage.1 l)
    rw [e, Fintype.sum_eq_add_sum_compl k, add_mem_cancel_right (sum_mem fun c m => mem (j := (i, c)) (by simpa [t] using m) x)] at l
    exact Lin.Sub.mem_bot.1 ((h t (i, k) (notMem_erase _ _)).le (Lin.Sub.mem_inf.2 ⟨fr k x, Lin.Map.mem_preimage.2 l⟩))
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
  rw [← (Frames.Acts.one (Y := Y.toFrames) (le_refl D)).one_comp, Lin.Map.comp_apply]
  generalize Y.act D D 1 y = x at each
  rw [← show (∑ k, (fun _ => P.u k) * fun _ => P.w k : Y.Pt → Bop K) = 1 by ext1; simpa using P.sum]
  simp [Frames.Acts.act_sum fun k _ => (pc (P.on_u k)).mul (pc (P.on_w k)), fun k => (pc (P.on_u k)).act_mul (pc (P.on_w k)), each]

end Fibre
end SteinbergForms.Filling
