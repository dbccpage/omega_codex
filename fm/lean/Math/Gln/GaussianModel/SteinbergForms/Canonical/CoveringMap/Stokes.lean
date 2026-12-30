import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.StokesRanks
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SpannedFamilies
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.Main

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lifting Finset
open SteinbergRankThree (Bop)
open Divisor (deg std primitive_standard)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem)

section
variable {K : Lin} [Tensor K] {ι κ α : Type} [Finite ι] [Finite κ]

theorem rk_sup_free {f : α → K.Map ι κ} {X Z} (l : X ≤ Z) (free : ∀ s : Finset α, ∀ e ∉ s, Z ⊓ (f e).preimage (s.sup fun e => (f e).image Z) = ⊥) (s : Finset α) :
    rk (s.sup fun e => (f e).image X) = #s * rk X := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons e s m ih =>
    have := excess_image_eq₃ (f e) X (s.sup fun e => (f e).image X)
    rw [excess_eq_rank_sub_rank_inf₂ X, eq_bot_mono (inf_le_inf l (Lin.Map.preimage_mono _ (sup_mono_fun fun _ _ => Lin.Map.image_mono _ l))) (free s e m), exc] at this
    simp only [sup_cons, card_cons, rk_bot] at this ⊢; push_cast; linarith
end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {δ ε : ℝ}

namespace Fibre
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {C D D' E : Divisor n} {α : Type} [Fintype α] {S : Set Site} {s : Set ℝ}

theorem excess_frame_image_act_le_of_narrow {u} (h : Y.Narrow ε u) (p : Y.Acts D C u) : exc (Y.frame C) ((Y.act D C u).image (Y.frame D)) ≤ Y.unit * (C.volume - (1 - ε) * D.volume) := by
  have := rk_nonneg (Y.frame D)
  grw [exc, sup_eq_left.2 (p.image_le _), p.image_frame, ← Y.gauss.le_rk_act p, ← h.rank, Y.rk_frame, Y.rk_frame]
  linarith

theorem abs_copies_le {u r b} {w : α → _} {X A B} (pu : Y.Acts D C u) (pb : Y.Acts D D' b) (pr : r ∈ Y.forms 0 ∧ Off Y.sites r)
    (pw : ∀ e, w e ∈ Y.forms E ∧ Off Y.sites (w e)) (comm : ∀ e, Commute (w e) u ∧ Commute (w e) b) (into : (Y.act D C u).image A ≤ B)
    (free : ∀ s : Finset α, ∀ e ∉ s, Y.frame D' ⊓ (Y.act _ (D' + E) (w e)).preimage (s.sup fun e => (Y.act _ _ (w e)).image (Y.frame D')) = ⊥) :
    |exc (univ.sup fun e => (Y.act C (C + E) (r * w e)).image B) X - Fintype.card α * rk ((Y.act D D' b).image A)| ≤
      dist (Y.frame (D + E) ⊓ (Y.act _ _ (r * u)).preimage X) (Y.frame _ ⊓ (Y.act _ (D' + E) b).ker) + Fintype.card α * exc B ((Y.act D C u).image A) := by
  have acts (D e) : Y.Acts D (D + E) (w e) := .of_mem (pw e).1 (pw e).2
  let P := univ.sup fun e => (Y.act D (D + E) (w e)).image A
  have le : P ≤ Y.frame _ := Finset.sup_le fun e _ => (acts D e).image_le _
  have first : (Y.act _ (C + E) (r * u)).image P = univ.sup fun e => (Y.act _ _ (r * w e)).image ((Y.act _ C u).image A) :=
    (image_sups ..).trans <| sup_congr rfl fun e _ => by
      rw [← Lin.Map.image_comp, ← Lin.Map.image_comp (Y.act D C u), ← Frames.Acts.act_mul (.of_mem (Y.mul_mem pr.1 pu.mem) (pr.2.mul pu.off)) (acts D e),
        ← Frames.Acts.act_mul (.of_mem (Y.mul_mem pr.1 (pw e).1) (pr.2.mul (pw e).2)) pu, (comm e).1.right_comm]
  have second : (Y.act _ (D' + E) b).image P = univ.sup fun e => (Y.act _ _ (w e)).image ((Y.act _ D' b).image A) :=
    (image_sups ..).trans <| sup_congr rfl fun e _ => by
      rw [← Lin.Map.image_comp, ← Lin.Map.image_comp (Y.act D D' b), ← Frames.Acts.act_mul (.of_mem pb.mem pb.off) (acts D e), ← (acts D' e).act_mul pb, (comm e).2.eq]
  replace second := congr(rk $second)
  rw [rk_sup_free (pb.image_le _) free, Lin.Map.rk_image, ← excess_inf_of_le_ranked le, inf_comm, card_univ] at second
  have small : exc (univ.sup fun e => (Y.act C (C + E) (r * w e)).image B) ((Y.act _ (C + E) (r * u)).image P) ≤ ∑ _e : α, exc B ((Y.act D C u).image A) :=
    (exc_sup_le_sum₂ ..).trans (sum_le_sum fun e l => by rw [excess_image_eq₃, first]; exact excess_mono₃ le_rfl (Lin.Map.image_le_iff.1 (le_sup_of_le l le_rfl)))
  have sub : (Y.act _ (C + E) (r * u)).image P ≤ univ.sup fun e => (Y.act C (C + E) (r * w e)).image B := first.trans_le (sup_mono_fun fun _ _ => Lin.Map.image_mono _ into)
  generalize (univ.sup fun e => (Y.act C (C + E) (r * w e)).image B) = Z at *
  have a := excess_triangle₄ Z ((Y.act _ (C + E) (r * u)).image P) X
  have c := excess_mono₃ sub (le_refl X)
  rw [excess_image_eq₃ _ P X, ← excess_inf_of_le_ranked le, inf_comm] at a c
  generalize Y.frame (D + E) ⊓ (Y.act _ _ (r * u)).preimage X = U, Y.frame (D + E) ⊓ (Y.act _ (D' + E) b).ker = V at *
  rw [sum_const, nsmul_eq_mul, card_univ] at small
  rw [abs_le, dist_eq_excess_add_excess]
  constructor <;> linarith [excess_triangle₄ P U V, excess_triangle₄ P V U, exc_nonneg U V, exc_nonneg V U, exc_nonneg Z ((Y.act _ (C + E) (r * u)).image P)]

theorem abs_share_le {κ : Type} [Fintype κ] (B : FilledFibreForms.Packing K κ S) (j : κ) (le : Y.sites ⊆ S) {u r b} {w : α → _} {X} (narrow : Y.Narrow ε u) (pu : Y.Acts D C u)
    (pb : Y.Acts D D' b) (ou : ∀ y, (u y).On S) (ob : ∀ y, (b y).On S) (pr : r ∈ Y.forms 0 ∧ Off Y.sites r) (pw : ∀ e, w e ∈ Y.forms E ∧ Off Y.sites (w e))
    (comm : ∀ e, Commute (w e) u ∧ Commute (w e) ((fun _ => B.q) * b))
    (free : ∀ s : Finset α, ∀ e ∉ s, Y.frame D' ⊓ (Y.act _ (D' + E) (w e)).preimage (s.sup fun e => (Y.act _ _ (w e)).image (Y.frame D')) = ⊥) :
    |exc (univ.sup fun e => (Y.act C (C + E) (r * w e * fun _ => B.w j)).image (Y.frame C)) X - Fintype.card α * (B.q.rank * rk (Y.act D D' b).range)| ≤
      dist (Y.frame (D + E) ⊓ (Y.act _ _ (r * u)).preimage X) (Y.frame _ ⊓ (Y.act _ (D' + E) ((fun _ => B.q) * b)).ker) +
        Fintype.card α * (B.q.rank * (Y.unit * (C.volume - (1 - ε) * D.volume))) := by
  have : Nonempty κ := ⟨j⟩
  have off {c : Bop K} (o : c.On Sᶜ) : c.On Y.sitesᶜ := On.mono o (Set.compl_subset_compl.2 le)
  have frame (D) := On.mono (Y.on_frame D) le
  have on {C a} (p : Y.Acts D C a) (o : ∀ y, (a y).On S) : On S (Y.act D C a).graph := On.mono (p.on o) (by simpa)
  have swap {C a} (p : Y.Acts D C a) (o : ∀ y, (a y).On S) (X) : (Y.act D C a).image ((diag _ (Bop.val B.q)).image X) = (diag _ (Bop.val B.q)).image ((Y.act D C a).image X) := by
    rw [← Lin.Map.image_comp, diag_comm (On.indep_compl (on p o) B.on_q), Lin.Map.image_comp]
  have mul {D} (c d : Bop K) (X) : (diag (Fin (Y.dim D)) (Bop.val (c * d))).image X = (diag _ (Bop.val c)).image ((diag _ (Bop.val d)).image X) := by
    rw [map_mul, map_mul]; exact Lin.Map.image_comp ..
  have sub {c d e : Bop K} (o : d.On Sᶜ) (h : c * d = e) : (diag _ (Bop.val e)).image (Y.frame C) ≤ (diag _ (Bop.val c)).image (Y.frame C) :=
    h ▸ (mul ..).trans_le (Lin.Map.image_mono _ (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (diag_mem (On.indep_compl (frame C) o) m)))
  have eq (e) : (Y.act C (C + E) (r * w e * fun _ => B.w j)).image (Y.frame C) = (Y.act C (C + E) (r * w e)).image ((diag _ (Bop.val B.q)).image (Y.frame C)) := by
    rw [Frames.Acts.act_mul (.of_mem (Y.mul_mem pr.1 (pw e).1) (pr.2.mul (pw e).2)) (.const (off (B.on_w j))), Lin.Map.image_comp, ← mul_one fun _ => B.w j,
      (Frames.Acts.one le_rfl).act_const_mul (off (B.on_w j)), Lin.Map.image_comp, (Frames.Acts.one le_rfl).image_frame]
    exact congrArg _ ((sub (B.on_w j) (B.q_w j)).antisymm (sub (B.on_u j) (B.w_u j)))
  have into := Lin.Map.image_mono (diag _ (Bop.val B.q)) (pu.image_le (Y.frame D))
  have := abs_copies_le (X := X) pu ((Frames.Acts.const (off B.on_q)).mul pb) pr pw comm ((swap pu ou _).trans_le into) free
  rw [show (Y.act D D' ((fun _ => B.q) * b)).image _ = (diag _ (Bop.val B.q)).image (Y.act D D' b).range by
    rw [pb.act_const_mul (off B.on_q), Lin.Map.image_comp, swap pb ob (Y.frame D), ← mul, B.q_q, pb.image_frame], swap pu ou, excess_of_ge₂ into,
    rk_diag_proj B.on_q B.norm_q B.q_q (Class.HasMap.image (on pb ob) (Class.top _)), rk_diag_proj B.on_q B.norm_q B.q_q (frame C),
    rk_diag_proj B.on_q B.norm_q B.q_q (Class.HasMap.image (on pu ou) (frame D)), ← mul_sub, ← excess_of_ge₂ (pu.image_le _)] at this
  have _ : 0 ≤ B.q.rank := rk_nonneg _
  simp only [eq]; grw [this, excess_frame_image_act_le_of_narrow narrow pu]

variable (Y D E) in
def HasRank (A : Y.Pt → K.Sub Unit) (ε : ℝ) (s : Set ℝ) : Prop := ∃ u b, Y.CutsOut A ε u b ∧ Y.Acts D E b ∧ rk (Y.act D E b).range / Y.unit ∈ s

theorem HasRank.exists_off {A} (h : Y.HasRank D E A ε s) (c : S.Countable) (d : Disjoint Y.sites S) {U : Set Site} (u : U.Countable) (o : ∀ y, On U (A y))
    (d' : Disjoint U S) : ∃ u b, Y.CutsOut A ε u b ∧ Y.Acts D E b ∧ rk (Y.act D E b).range / Y.unit ∈ s ∧ Off S u ∧ Off S b := by
  obtain ⟨a, b, out, p, m⟩ := h
  obtain ⟨g, fix, k⟩ := Y.exists_fixing (a := ![a, b]) (by simpa using ⟨⟨_, out.narrow.mem⟩, _, p.mem⟩) (Y.countable.union u) c (d.union_left d')
  have fixY (s) (m : s ∈ Y.sites) := fix s (.inl m)
  refine ⟨g • a, g • b, ⟨⟨Y.perm_mem g out.narrow.mem, by simpa using out.narrow.rank⟩, out.off.perm fixY, le_of_eq_of_le (congrArg _ (funext fun y => ?_)) out.near⟩,
    ⟨Y.perm_mem g p.mem, p.off.perm fixY⟩, ?_, k 0, k 1⟩
  · rw [← (perm g).dist_eq (Lin.Map.preimage (Bop.val (a y)) _)]; simp [-Emb.dist_eq, Bop.val_perm, On.fixed (o y) fun s m => fix s (.inr m), Lin.Map.ker]
  · rw [← (perm g).rk_eq] at m; simpa [-Emb.rk_eq, Y.act_perm p.mem p.off fixY, Lin.Map.range] using m

theorem HasRank.mix {Q : Partition K α} {A : α → _} (h : ∀ i, Y.HasRank D E (A i) ε s) (convex : Convex ℝ s) (count : S.Countable) (oA : ∀ i y, On S (A i y))
    (o : ∀ i, On (Y.sites ∪ S)ᶜ (Q i)) : Y.HasRank D E (fun y => Q.mix (A · y)) ε s := by
  classical
  obtain ⟨c, e, oc, ⟨inj, -⟩, ort, k⟩ := exists_integral_partition Q (Y.countable.union count) o
  choose oe ne im using k
  obtain ⟨T, t, oT⟩ := exists_on_family fun i : Option α => (Bop.val (i.elim c e)).graph
  choose u a out p m ou oa using fun i => (h i).exists_off (S := T ∩ (Y.sites ∪ S)ᶜ) (t.mono (by simp)) (by grind) count (oA i) (by grind)
  have le : Y.sites ∪ S ⊆ (T ∩ (Y.sites ∪ S)ᶜ)ᶜ := by grind
  replace oA (i y) := On.mono (oA i y) (Set.union_subset_iff.1 le).2
  replace le := (Set.union_subset_iff.1 le).1
  replace oc : c.On (T ∩ (Y.sites ∪ S)ᶜ)ᶜᶜ := by rw [compl_compl]; exact On.inter (oT none) oc
  replace oe (i) : (e i).On (T ∩ (Y.sites ∪ S)ᶜ)ᶜᶜ := by rw [compl_compl]; exact On.inter (oT i) (oe i)
  unfold Off at ou oa
  generalize (T ∩ (Y.sites ∪ S)ᶜ)ᶜ = U at *
  have off {c : Bop K} (o : c.On Uᶜ) : c.On Y.sitesᶜ := On.mono o (Set.compl_subset_compl.2 le)
  have r (i) : (e i).rank = rk (Q i) := im i ▸ (Lin.Map.rk_image_eq _ _ inj).symm
  let R : Partition K α := ⟨fun i => (Bop.val (e i)).range, eq_of_le_of_rk_le le_top ((rk_mono (Q.sup_eq.ge.trans (Finset.sup_le fun i m =>
    (im i).ge.trans (Lin.Map.image_mono _ (le_sup (f := fun i => (Bop.val (e i)).range) m))))).trans (Lin.Map.rk_image_eq _ _ inj).le), (sum_congr rfl fun i _ => r i).trans Q.sum_rk⟩
  have oR : R.In (On Uᶜ) := fun i => Class.HasMap.image (oe i) (On _).top
  have pre {A : α → K.Sub Unit} (o : ∀ i, On U (A i)) (y) := preimage_mix (R := R) oR (ou · y) ort (fun _ => rfl) im fun i => (eq_of_le_of_rk_le
    (fun x m => by simpa using! diag_mem (On.indep_compl (o i) oc) m) ((Lin.Map.rk_image_eq _ _ inj).ge.trans (rk_mono (Lin.Map.image_le_iff.2 le_rfl)))).symm
  have apart {a : Bop K} {A} (o : a.On U) (p : On U A) := oR.off_compl (Class.HasMap.preimage o p)
  have mean {f : α → Y.Pt → ℝ} (l : ∀ i, Y.gauss.mean (f i) ≤ ε) : (Y.gauss.mean fun y => ∑ i, rk (R i) * f i y) ≤ ε := by
    simpa [← sum_mul] using sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (l i) (rk_nonneg (R i))
  have ker {u : Y.Pt → Bop K} : 1 - ε ≤ Y.gauss.rank u ↔ (Y.gauss.mean fun y => rk (Bop.val (u y)).ker) ≤ ε := by
    simp [Frames.List.rank, Bop.rank, fun y => eq_sub_of_add_eq (Lifting.rk_image_add (Bop.val (u y)) ⊤), -tsub_le_iff_right, sub_le_sub_iff_left]
  have acts (i) := (Frames.Acts.const (off (oe i))).mul (p i)
  refine ⟨(fun _ => c) * ∑ i, (fun _ => e i) * u i, ∑ i, (fun _ => e i) * a i, ⟨⟨Y.mul_mem' (Y.const_mem c) (sum_mem fun i _ => Y.mul_mem (Y.const_mem (e i)) (out i).narrow.mem),
    ker.2 (.trans (le_of_eq (congrArg _ (funext fun y => ?_))) (mean fun i => ker.1 (out i).narrow.rank))⟩,
    .mul (fun _ => off oc) (.sum fun i _ => .mul (fun _ => off (oe i)) (out i).off), .trans (le_of_eq (congrArg _ (funext fun y => ?_))) (mean fun i => (out i).near)⟩,
    .sum fun i _ => acts i, ?_⟩
  · rw [← R.rk_mix fun i => apart (ou i y) (On U).bot, ← pre fun _ => (On U).bot]; simp
  · rw [← R.dist_mix (fun i => apart (ou i y) (oA i y)) fun i => apart (oa i y) (On U).bot, ← pre (oA · y),
      ← preimage_mix (Q := R) (c := 1) oR (oa · y) ort (fun _ => rfl) (by simp) (by simp)]; simp
  have on (i) : On U (Y.act D E (a i)).graph := On.mono ((p i).on (oa i)) (by simpa)
  have comm (i j x) : Y.act D E (a i) (diag _ (Bop.val (e j)) x) = diag _ (Bop.val (e j)) (Y.act D E (a i) x) := congr($(diag_comm (On.indep_compl (on i) (oe j))) x)
  have mul (i j x) : diag (Fin (Y.dim E)) (Bop.val (e i)) (diag _ (Bop.val (e j)) x) = if i = j then diag _ (Bop.val (e i)) x else 0 := by
    change (diag _ (Bop.val (e i)) * diag _ (Bop.val (e j)) : K.Map _ _) x = _
    rw [← map_mul, ← map_mul, ort.mul_eq]; split <;> simp
  have range : (Y.act D E (∑ i, (fun _ => e i) * a i)).range = R.mix fun i => (Y.act D E (a i)).range := by
    simp only [Frames.Acts.act_sum fun i _ => acts i, (p _).act_const_mul (off (oe _))]
    refine le_antisymm (fun _ m => ?_) (R.mix_le_iff'.2 fun i _ ⟨m, l⟩ => ?_) <;> obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
    · simpa using (R.sum_mem_mix (y := fun i => diag _ (Bop.val (e i)) (Y.act D E (a i) x)) fun i => Lin.Sub.mem_pow.2 fun k =>
        Lin.Map.mem_image.2 ⟨fun _ => Y.act D E (a i) x k, trivial, by ext; simp [diag_apply]⟩).2 fun i => Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_top, comm i i x⟩
    · refine Lin.Map.mem_image.2 ⟨diag _ (Bop.val (e i)) x, trivial, .trans (b := diag _ (Bop.val (e i)) (Y.act D E (a i) x)) (by simp [comm, mul]) (funext fun k => ?_)⟩
      obtain ⟨z, -, eq⟩ := Lin.Map.mem_image.1 (Lin.Sub.mem_pow.1 l k)
      simpa [eq, diag_apply] using congr(Bop.val $((ort.idem i).eq) z ())
  rw [range, R.rk_mix fun i => oR.off_compl (Class.HasMap.image (on i) (On _).top), sum_div]
  simpa [mul_div_assoc] using convex.sum_mem (fun i _ => rk_nonneg (R i)) R.sum_rk fun i _ => m i

end Fibre

namespace Annulus
variable {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y}

set_option maxHeartbeats 600000 in
theorem DeepStokes.exists_near (h : 𝒜.DeepStokes) (rich : 𝒜.Rich) (d D') (pos : 0 < δ) : ∃ ε > 0, ∃ η > 0, ∀ {V} {s : Fin 2 → Set ℝ}, 𝒜.Meets V η →
    (∀ i, (Y i).HasRank (std n d) D' (V i) ε (s i)) → ∃ x : Fin 2 → ℝ, (∀ i, x i ∈ s i) ∧ |x 0 - x 1| ≤ δ := by
  have wide (D : Divisor n) := eventually_all.2 fun j => (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_ge_atTop (deg D j)
  obtain ⟨M, pM, small, narrow⟩ := ((eventually_gt_atTop (0 : NNReal)).and ((wide D').and (wide (std n d + std n 1)))).exists
  let H := std n fun _ => M * n
  have pv : 0 < H.volume := Divisor.Ample.volume_pos fun _ => by simpa [H, pM] using NeZero.pos n
  have := Divisor.continuous_volume (std n 1) (std n d)
  obtain ⟨ε, pε, one, total⟩ := ((eventually_le_nhds one_pos).and (ContinuousAt.eventually_lt (x₀ := 0)
    (f := fun ε : ℝ => 22 * H.volume * ε + 2 * ((ε • std n 1 + std n d).volume - (1 - ε) * (std n d).volume)) (by fun_prop) (continuousAt_const (y := δ)) (by simpa))).exists_gt
  refine ⟨ε, pε, ε, pε, fun {V s} ⟨lim, R, pR, meets⟩ has => ?_⟩
  have := NeZero.of_pos pR
  obtain ⟨ρ, inv⟩ : ∃ ρ, (R : ℝ)⁻¹ = ρ := ⟨_, rfl⟩
  have pρ : 0 < ρ := inv ▸ by positivity
  have pδ := mul_pos pε pρ
  obtain ⟨η, pη, stokes⟩ := h.abs_row_le pδ
  choose u b out pb mem using has
  choose T₀ t₀ o₀ using fun i => (Y i).exists_sites (a := (cond · (b i) (u i))) (Bool.rec ⟨_, (out i).narrow.mem⟩ ⟨_, (pb i).mem⟩)
  choose T₁ t₁ o₁ using fun i => (lim i).exists_on
  have le₀ (i) := Set.subset_iUnion (fun i => (Y i).sites ∪ (T₀ i ∪ T₁ i)) i
  simp only [Set.union_subset_iff] at le₀
  obtain ⟨r, mr, x', V', ⟨w, nef, range, forms⟩, same⟩ := meets _ (lt_min pη pδ) _ (Set.countable_iUnion fun i => (Y i).countable.union ((t₀ i).union (t₁ i)))
  choose B pack same using same
  replace o₀ (i p y) := Bop.On.mono (o₀ i p y) (le₀ i).2.1
  choose c mc oc range using range
  refine ⟨_, mem, ?_⟩
  set C := ε • std n 1 + std n d
  have v (D) := tendsto_volume_div D H
  have gap := (v C).sub (v (C - std n w))
  obtain ⟨k, pk, k₁, k₂, k₃⟩ := ((eventually_gt_atTop 0).and (((((v D').mul_const (3 * (ε * ρ))).add (((v C).mul_const (3 * (ε * ρ))).add gap)).eventually_le_const
    (u := 7 * H.volume * (ε * ρ)) (by nlinarith)).and ((((v C).add (v (C - std n w))).eventually_le_const (u := 3 * H.volume) (by linarith)).and
      (gap.eventually_le_const (u := 4 * H.volume * η) (by nlinarith))))).exists
  clear v gap wide
  choose T t oT using fun i => (Y i).exists_sites (a := ![(fun _ => (B i).q) * b i, u i]) (Fin.forall_fin_two.2 ⟨⟨_, (Y i).mul_mem ((Y i).const_mem _) (pb i).mem⟩, _, (out i).narrow.mem⟩)
  have le (i) := Set.union_subset_iff.1 (Set.subset_iUnion (fun i => (Y i).sites ∪ T i) i)
  obtain ⟨ι, _, x, card, mx, z⟩ := rich.exists_grid (Set.countable_iUnion fun i => (Y i).countable.union (t i)) (fun i => (le i).1) M k
  choose z pz free using z
  replace card : (k : ℝ) ^ (2 * (n - 1)) = Fintype.card ι := by simp [card]
  have pι : (0 : ℝ) < Fintype.card ι := card ▸ by positivity
  simp only [card, mul_assoc _⁻¹, ← mul_sub, ← mul_add, inv_mul_le_iff₀ pι] at k₁ k₂ k₃
  let E := (k : ℝ) • H
  have pc (i) : (Y i).Acts (C - std n w + E) (C + E) (c i) := .of_mem (mc i) (oc i)
  have mC : C ∈ (std n).range := ⟨ε • 1 + d, by simp [C]⟩
  have mE : E ∈ (std n).range := Submodule.smul_mem _ _ ⟨_, rfl⟩
  have vol : C.volume ≤ H.volume := Divisor.volume_le fun j => le_trans (by simp [C]; linarith) ((narrow j).trans (by simpa [H, pM] using NeZero.one_le))
  replace stokes {g : ι → _} (m : ∀ e, g e ∈ 𝒜.sec E) := abs_le.1 (stokes (g := g) (v := 4 * H.volume * Fintype.card ι) mC (add_mem (sub_mem mC ⟨w, rfl⟩) mE) (add_mem mC mE)
    (by simpa) (fun i => ⟨pc i, (range i).trans inf_le_left⟩) (forms.mono fun θ ⟨a, m, h⟩ => ⟨a, by simpa, fun i => (h i).trans (by grw [min_le_left])⟩) (by simpa) (by positivity)
    (by linear_combination k₂ + (Fintype.card ι : ℝ) * vol) (by linear_combination k₃))
  have zero (i) : (Y i).act C (C + E) (𝒜.res i 0) = 0 := by
    simpa using (𝒜.rep i).act_add (zero_mem (𝒜.degrees.hom ⟨C, mC.elim fun _ e => e ▸ primitive_standard _⟩ ⟨C + E, (add_mem mC mE).elim fun _ e => e ▸ primitive_standard _⟩)) (zero_mem _)
  have row (e) : r * x e * x' 0 ∈ 𝒜.sec E := by simpa using 𝒜.mul_mem (𝒜.mul_mem mr (mx e)) (x' 0).2
  have key (i) : |exc (univ.sup fun e => ((Y i).act C (C + E) (𝒜.res i (r * x e * x' 0))).image ((Y i).frame C)) ((Y i).act (C - std n w + E) _ (c i)).range / (Y i).unit -
      Fintype.card ι * ρ * (rk ((Y i).act (std n d) D' (b i)).range / (Y i).unit)| ≤ Fintype.card ι * ρ * (7 * H.volume * ε + (C.volume - (1 - ε) * (std n d).volume)) := by
    have pr := (𝒜.res_mem i (by simp [Divisor.Primitive]) mr).mem
    have off (e) := (pz i e).2.1.mono (le i).1
    have pu := (Y i).unit_pos
    have eq (e) : (Y i).act C (C + E) (𝒜.res i (r * x e * x' 0)) = (Y i).act C (C + E) (𝒜.res i r * z i e * fun _ => (B i).w 0) := (Y i).gauss.act_congr
      (.of_mem (𝒜.res_mem i (D := E) (mE.elim fun _ e => e ▸ primitive_standard _) (row e)).mem (𝒜.off_res i _))
      (.mul (.of_mem ((Y i).mul_mem pr (pz i e).1.mem) (Off.mul (𝒜.off_res i r) (off e)) (by simp [E, H])) (.const (((B i).on_w 0).mono (Set.compl_subset_compl.2 (le₀ i).1))))
      ((𝒜.res_mul ..).trans (((𝒜.res_mul ..).trans (.mul .rfl (pz i e).2.2)).mul (pack i 0)))
    have rank : (B i).q.rank = ρ := inv ▸ eq_inv_of_mul_eq_one_right (by simpa using (B i).rank_q)
    have pq := (Frames.Acts.const ((B i).on_q.mono (Set.compl_subset_compl.2 (le₀ i).1))).mul (pb i)
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos pu, div_le_iff₀ pu, mul_assoc _ ρ, ← rank]
    simp only [eq]
    refine (Fibre.abs_share_le (E := E) (B i) 0 (le₀ i).1 (out i).narrow (.of_mem (out i).narrow.mem (out i).off (by simp [C])) (pb i) (o₀ i false) (o₀ i true) ⟨pr, 𝒜.off_res i r⟩
      (fun e => ⟨(pz i e).1.mem, off e⟩) (fun e => ⟨((pz i e).2.1.mono (le i).2).commute (oT i 1), ((pz i e).2.1.mono (le i).2).commute (oT i 0)⟩) (free i _ _ rfl small)).trans
      ((add_le_add (Fibre.dist_ker_le (ε := 3 * (ε * ρ)) (.of_mem pq.mem pq.off)
        (.of_mem ((Y i).mul_mem pr (out i).narrow.mem) (Off.mul (𝒜.off_res i r) (out i).off) (by simp [C])) (pc i) ?_ ?_) le_rfl).trans ?_)
    · simp only [(Y i).rk_frame]; exact mul_le_mul_of_nonneg_left (Divisor.volume_le (by simpa)) pu.le
    · refine le_trans ?_ ((add_le_add_three ((range i).trans inf_le_right) (same i) (div_le_div_of_nonneg_right (out i).near R.cast_nonneg)).trans_eq (by rw [← inv]; ring))
      rw [← Weight.div_const, ← Weight.map_add, ← Weight.map_add]; gcongr with y
      rw [Pi.mul_apply, map_mul, show ∀ (f g : (K i).Map Unit Unit) X, (f * g).preimage X = _ from fun _ _ _ => Lin.Map.preimage_comp ..]
      exact (dist_triangle ..).trans (add_le_add ((dist_preimage_le ..).trans ((dist_triangle ..).trans (add_le_add (dist_preimage_le ..) le_rfl)))
        ((B i).dist_le (o₀ i false y) (o₀ i true y) (On.mono (o₁ i y) (le₀ i).2.2)))
    · simp only [(Y i).rk_frame, rank]; linear_combination (Y i).unit * k₁
  have a := stokes row
  have b := stokes (g := fun _ => 0) fun _ => zero_mem _
  have null (i) : (univ.sup fun _ : ι => ((Y i).act C (C + E) (𝒜.res i 0)).image ((Y i).frame C)) = ⊥ := by simp [zero]
  simp only [null, sup_bot_eq] at b
  simp only [exc, sub_div, abs_le, sup_comm _ (Lin.Map.range _)] at key
  beta_reduce at a ⊢
  have := mul_le_mul_of_nonneg_left total.le (mul_pos pι pρ).le
  rw [abs_le]; constructor <;> refine le_of_mul_le_mul_left ?_ (mul_pos pι pρ) <;> linarith only [(key 0).1, (key 0).2, (key 1).1, (key 1).2, a.1, a.2, b.1, b.2, this]

end Annulus
end SteinbergForms.Filling
