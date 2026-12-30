import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Base
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Monomials
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Grand.Count Filter Topology Powers Powers.Cover FormsAsCovers.Near FormsAsCovers.Near.Diagonal
open Grand.Volume (Exact Rep Realises ofMap)
open OpHom (ofFEmb)
open scoped Pointwise Grand.Volume

section
variable {R : Type} [OpField R] {n : ℕ} {P : R} {S : Set Site}

theorem exists_filling (i : P * P = P) (l : n * ‖P‖ = 1) (c : S.Countable) (o : Lies Sᶜ P) :
    ∃ A : Cells.Copies n P, Lies Sᶜ (A.a, A.b) ∧ ∑ l, A.a l * P * A.b l = 1 :=
  (Cells.exists_copies i l.le c o).imp fun A h => ⟨h, (isUnit_iff_rank.2 ((A.rank_sum A i i).trans l)).mul_left_cancel
    ((A.sum_mul_sum A A i).trans (by rw [i, mul_one]))⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {X : Sys Ω} {z : Op Ω}
local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

theorem exists_rep_copies {p : K} (h : Realises k X z) (i : p * p = p) (t : ι p * z = z) (r : z * ι p = ι p) (l : n * ‖p‖ = 1) :
    ∃ (A : Cells.Copies n p) (S : Finset (Op Ω)), Rep k X S ∧ 1 ∈ S ∧ ∀ l, ι (A.a l) * z ∈ S := by
  classical
  obtain ⟨A, -, one⟩ := exists_filling i l Set.countable_empty (by simpa using Nominal.lies p)
  obtain ⟨T, -, c, o⟩ := (Nominal.lies (fun l => ι (A.a l) * z, z)).exists_countable
  obtain ⟨g, -, fresh⟩ := Diagonal.exists_move Set.countable_empty c (by simp) (Nominal.lies p)
  obtain ⟨B, off, full⟩ := exists_filling (n := n) (P := g • p) (by rw [← smul_mul', i]) (by simpa) c fresh
  have j : g • p * g • p = g • p := by rw [← smul_mul', i]
  have ne : g • p ≠ 0 := fun e => by simp [(smul_eq_zero_iff_eq g).1 e] at l
  generalize g • p = q at B off full j ne fresh
  simp only [lies_prod, lies_pi] at o off
  have comm {b : K} (x : Lies Tᶜ b) (y) : y * z * ι b = y * ι b * z := by rw [mul_assoc, (comm' o.2 (lies_emb x)).eq, mul_assoc]
  let w := ∑ l, ι (A.a l) * z * ι (q * B.b l)
  have col (l) : w * ι (B.a l) = ι (A.a l) * z * ι q := by
    simp only [w, Finset.sum_mul, mul_assoc _ (ι (q * _)), ← map_mul, mul_assoc q, B.mul]; simp [apply_ite, j]
  have rep : Rep k X (.image (ι <| A.a ·) .univ * {z}) := by
    refine ⟨w, q, ne, h.imp fun x => .imp fun c => .imp_right (Eq.trans (le_antisymm ?_ ?_)), ?_, le_antisymm ?_ ?_⟩
    · convert Volume.ker_le_mul (ι (∑ l, B.a l * A.b l)) w
      simp only [w, map_sum, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← map_mul ι _ (A.a _), mul_assoc (B.a _), A.mul]
      simp only [mul_ite, mul_zero, apply_ite ι, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul ι _ p, mul_assoc _ (ι p), t]
      simp only [comm (lies_mul fresh (off.2 _)), ← map_mul, ← Finset.sum_mul, ← map_sum, ← mul_assoc, full, map_one, one_mul]
    · rw [show w = _ from (Finset.sum_congr rfl fun l _ => comm (lies_mul fresh (off.2 l)) _).trans (Finset.sum_mul ..).symm]; exact Volume.ker_le_mul _ z
    · simpa [Volume.Sep, Finset.mem_mul] using fun l => (o.1 l).apart (lies_emb (F := Op Ω) fresh) disjoint_compl_right
    · refine Submodule.span_le.2 (Finset.coe_singleton w ▸ Set.singleton_subset_iff.2 (Submodule.sum_mem _ fun l _ => ?_))
      exact Set.mem_of_eq_of_mem (by simp [mul_assoc]) (Submodule.smul_mem _ (MulOpposite.op (B.b l)) (x := ι (A.a l) * z * ι q) (Submodule.subset_span (by simp)))
    · exact Submodule.span_le.2 (by
        simpa [Set.mul_singleton, Set.range_subset_iff] using fun l => (Volume.mem_finsetSpan_singleton k).2 ⟨_, col l⟩)
  refine ⟨A, insert 1 _, rep.congr ?_, Finset.mem_insert_self 1 (.image (ι <| A.a ·) .univ * {z}), by simp [Finset.mem_mul]⟩
  simp only [Volume.sp, Finset.coe_insert]
  refine (Submodule.span_insert_eq_span ?_).symm
  rw [← map_one ι, ← one, map_sum]
  exact Submodule.sum_mem _ fun l _ => Set.mem_of_eq_of_mem (by simp [mul_assoc, ← mul_assoc z, r])
    (Submodule.smul_mem _ (MulOpposite.op (p * A.b l)) (x := ι (A.a l) * z) (Submodule.subset_span (by simp)))

def HasCopies (R : Set (Op Ω)) (z : Op Ω) (p : K) : Prop := ∃ (m : ℕ) (r : Fin m → R) (b : Fin m → K) (y : K), 1 ≤ m * ‖p‖ ∧ ‖y‖ ≤ ‖p‖ ^ 2 ∧
  ∀ j l, ι (b j) * r l = if j = l then z - ι y * z else 0

theorem exists_tiny_copies {H : Count.Sizes k} {p : K} (h : Realises k X z) (i : p * p = p) (t : ι p * z = z) (r : z * ι p = ι p) (pos : 0 < ‖p‖) (x : X.Over k ⊤) :
    ∃ R, Variety.Cover.Tiny H (H.tilt X 1) R ∧ HasCopies R z p := by
  obtain ⟨m, a, b⟩ : ∃ m : ℕ, 1 ≤ m * ‖p‖ ∧ m * ‖p‖ ≤ 1 + ‖p‖ := ⟨⌈‖p‖⁻¹⌉₊, by grw [← Nat.le_ceil, inv_mul_cancel₀ pos.ne'],
    by grw [Nat.ceil_lt_add_one (by positivity), add_mul, inv_mul_cancel₀ pos.ne', one_mul]⟩
  obtain ⟨q, j, rank, ap⟩ : ∃ q : K, q * q = q ∧ ‖q‖ = (m * ‖p‖)⁻¹ ∧ z ⫫ ι q ∧ p ⫫ q := by
    obtain ⟨q, j, e⟩ := exists_idempotent K (r := (m * ‖p‖)⁻¹) (by positivity) (inv_le_one_of_one_le₀ a)
    obtain ⟨T, -, c, o⟩ := (Nominal.lies (z, p)).exists_countable
    obtain ⟨g, -, fresh⟩ := Diagonal.exists_move Set.countable_empty c (by simp) (Nominal.lies q)
    exact ⟨g • q, by rw [← smul_mul', j], by simpa using e, (lies_prod.1 o).1.apart (lies_emb fresh) disjoint_compl_right, (lies_prod.1 o).2.apart fresh disjoint_compl_right⟩
  have const : Realises k (sys (ι q).range ⊥) (ι q) := ⟨1, q, congrArg _ (rk_eq_zero.1 (by simp [Op.rk_ker])).symm, by simp⟩
  have one : m * ‖p * q‖ = 1 := by rw [ap.2.rank_mul, rank, ← mul_assoc, mul_inv_cancel₀ (by positivity)]
  have left : ι (p * q) * (z * ι q) = z * ι q := by rw [map_mul, ap.1.commute.symm.mul_mul_mul_comm, t, ← map_mul, j]
  obtain ⟨A, S, rep, o, mem⟩ := exists_rep_copies (h.mul const ap.1) (by rw [ap.2.commute.symm.mul_mul_mul_comm, i, j]) left
    (by rw [map_mul, (ap.2.commute.symm.map ι).mul_mul_mul_comm, r, ← map_mul ι q, j]) one
  refine ⟨S, ⟨X, S, ⟨_, S, Sys.over_sys.2 ⟨Volume.const_range k q, Class.bot _, by simp only [excess_bot₂, Op.rk_range, OpHom.rank_map, rank]; positivity⟩, rep, o, rfl⟩, le_rfl, x, le_rfl⟩,
    m, fun l => ⟨_, mem l⟩, A.b, p * (1 - q), a, ?_, fun j l => ?_⟩
  · rw [(Apart.one.sub ap.2.symm).symm.rank_mul, rank_one_sub j, sq]
    rw [ap.2.rank_mul] at one
    gcongr; nlinarith [norm_nonneg q, Laurent.rank_le_one q]
  · rw [← mul_assoc, ← map_mul, A.mul]
    split
    · rw [left, mul_one_sub, map_sub, sub_mul, t, map_mul, mul_assoc, ← ap.1.commute.eq, ← mul_assoc, t, sub_sub_cancel]
    · simp
end

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {Y : Set (Op F.lin)} {𝓣 : F.Two} {δ : ℝ}
local notation "K" => Op F.sqConsts.lin
local notation "ι" => emb (Op F.sqConsts.lin) (Op F.Sq)

theorem tiltHt_legs {A : F.lin.Sub Unit} {a b : ℝ} (h : HasSize (F.incl A) a b) (z : 0 ≤ a + b) :
    ∀ H ∈ F.sqSizes, tiltHt 1 (H.emb (F.leg₁ A)) ≤ a + b ∧ tiltHt 1 (H.emb (F.leg₂ A)) ≤ a + b := by
  have x : tiltHt 1 (F.sight (F.leg₁ A)) ≤ a + b := by simpa using HasSize.tiltHt_le (show HasSize (stay L (F.incl A)) a b from let ⟨B, x, y⟩ := h; ⟨stay L B, (stay L).bdl_iff.2 x, by simpa [(stay L).ht_eq x] using y⟩) zero_le_one
  have y : tiltHt 1 (F.sight (F.leg₂ A)) ≤ a + b := by simpa [tiltHt_neutral zero_le_one (F.neutral_frozen A)]
  exact (F.forall_sqSizes).2 ⟨⟨x, y⟩, by simpa [CoverField.height₂] using y, by simpa [CoverField.height₂] using x⟩

section
variable {σ : SiteDoubling} {X : Set (Op F.lin)} {P : Polys F σ X} {a : SitedFieldEmbedding F.lin F.Sq} (O : Ops F.sqConsts (P.on a) σ) {s s' ξ : ℝ}

theorem exists_light (leg : a = F.leg₁ ∨ a = F.leg₂) (e : ∀ A : F.lin.Sub Unit, F.flows s s' (a A) = a (F.flow ξ A)) (p : 0 < δ) :
    ∀ᶠ t : ℚ in 𝓝[>] 0, ∀ᶠ i in atTop, ∃ N, Realises F.sqConsts N (ofFEmb (F.flows s s') (O.e i * ι (O.V t))) ∧ N.Over F.sqConsts ⊤ ∧ F.sqSizes.tilt N 1 ≤ δ := by
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt p (F.sqSizes.card * (2 * (ξ.exp + 1)))
  obtain ⟨r, z, le⟩ := exists_rat_btwn (lt_min z one_pos)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r from mod_cast z)] with t ⟨z, l⟩
  replace le := lt_min_iff.1 ((Rat.cast_lt.2 l).trans le)
  have v := P.valid_on (a := a)
  filter_upwards [P.light t z (mod_cast le.2.le), v.thin.eventually_le_const (Rat.cast_pos.2 z)] with i light thin
  have pos := v.pos i
  have rank : (P.on a).μ i ≤ exc ((P.on a).V t) ((P.on a).K i 0) := by
    grw [← v.mono thin, ← O.range_e, ← O.ker_e, Volume.exc_range_ker_eq_norm_mul, O.idem_e, ← Op.rk_range, O.range_e, v.rk_μ]
  refine ⟨sys (F.flows s s' ((P.on a).V t)) (F.flows s s' ((P.on a).K i 0)), ⟨ofFEmb (F.flows s s') (O.e i), O.V t, ?_, by rw [map_mul, ofFEmb_const (flows_const s s')]⟩,
    Sys.over_sys.2 ⟨?_, trivial, by rw [Emb.excess_hom_eq]; linarith⟩, (Finset.sum_le_card_nsmul _ _ (2 * (ξ.exp + 1) * t) fun H m => ?_).trans ?_⟩
  · rw [← O.range_V, flows_const s s' (Volume.const_range ..), ← O.ker_e]; exact congrArg _ (Op.ker_map ..).symm
  · rw [← O.range_V, flows_const s s' (Volume.const_range ..)]; exact Volume.const_range ..
  · have z : (0 : ℝ) < t := mod_cast z
    have μ : (P.J.map (F.incl.toPartialFieldEmb ⊤)).μ i = (P.on a).μ i := by simp [Jets.μ]
    rw [μ] at light
    have := tiltHt_legs (F.hasSize_flow (X := P.J.V t ⊓ P.J.K i 0) (by rw [inf_comm, F.incl.map_inf]; exact light) ξ) (by positivity) H m
    rw [H.tilt_sys trivial trivial, ← H.emb.map_inf trivial trivial, Emb.excess_hom_eq, div_le_iff₀ (by linarith)]
    grw [← rank]
    change tiltHt 1 (H.emb (F.flows s s' (a _) ⊓ F.flows s s' (a _))) ≤ _
    rw [← Hom.map_inf, ← Hom.map_inf, e]
    obtain rfl | rfl := leg <;> linarith
  · grw [nsmul_eq_mul, le.1, ← mul_assoc, small]
end

theorem exists_tiny_pads (B : Base 𝓣 Y) (s s') (p : 0 < δ) : ∃ t ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ᶠ i in B.cells.thin,
    ∃ R, Variety.Cover.Tiny F.sqSizes δ R ∧ HasCopies R (ofFEmb (F.flows s s') (B.cells.pad i (t, t))) (B.cells.p i) := by
  have q : 0 < δ / 3 := by linarith
  obtain ⟨t, ⟨a, b⟩, z, l⟩ := (((exists_light B.O₁ (.inl rfl) (F.flows_leg₁ s s') q).and (exists_light B.O₂ (.inr rfl) (F.flows_leg₂ s s') q)).and
    (Ioo_mem_nhdsGT one_half_pos)).exists
  have z : (0 : ℝ) < t := mod_cast z
  refine ⟨t, ⟨z, by simpa using (show (t : ℝ) ≤ (1 / 2 : ℚ) from Rat.cast_le.2 l.le)⟩, ?_⟩
  filter_upwards [a.prod_mk b, B.seed.base (t := (t, t)) ((V_ne B.disjoint).2 ⟨B.first.ne_zero.2 z, B.second.ne_zero.2 z⟩)] with i ⟨⟨M, a, m, x⟩, N, b, n, y⟩ base
  have fix (c) := ofFEmb_const (flows_const (F := F) s s') c
  have h := a.mul b (OpHom.apart _ (OpHom.apart _ (apart B.disjoint (lies_mul (B.O₁.lies_e _) (lies_emb (B.O₁.lies_V _)))
    (lies_mul (B.O₂.lies_e _) (lies_emb (B.O₂.lies_V _)))).symm).symm)
  rw [← map_mul, ← swap_mid B.disjoint (lies_emb (B.O₁.lies_V _)) (B.O₂.lies_e _), ← map_mul ι] at h
  obtain ⟨R, ⟨X, S, r⟩, k⟩ := exists_tiny_copies (H := F.sqSizes) (z := ofFEmb (F.flows s s') (B.cells.e i * ι (B.cells.V (t, t)))) h (B.cells.idem_p i)
    (by rw [← fix (B.cells.p i), ← map_mul, ← mul_assoc, B.seed.target]) (by rw [← fix (B.cells.p i), ← map_mul, mul_assoc, ← map_mul ι, base, B.seed.retract]) (B.seed.pos i) (m.mul n)
  exact ⟨R, ⟨X, S, r.1, r.2.1, r.2.2.1, by linarith [r.2.2.2, Count.Sizes.tilt_mul_le_two (H := F.sqSizes) m n zero_le_one]⟩, k⟩

theorem exists_rational_power {j} {τ : ℝ} {a : ℕ → Auto F.Sq} (z : 0 < τ) (e : ∀ i, matrixClass (a i) = InvertibleMatrixClass.emb (F.sqScaling.emb τ) (𝓣.legs j i)) (p : 0 < δ) :
    ∃ (r : ℚ) (m : _), 0 < r ∧ r ≤ τ ∧ 𝓣.isUnits_sq.Agrees (r • Pi.single j 1) m ∧ ∀ᶠ i in late, Variety.Cover.Tiny F.sqSizes δ {ofMap ((a i)⁻¹ * m i).1} := by
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p F.sqSizes.card
  obtain ⟨r, l, k⟩ := exists_rat_btwn (max_lt z (sub_lt_self τ q))
  obtain ⟨r0, l⟩ := max_lt_iff.1 l
  choose m ind _ eq using fun i => (InvertibleMatrixClass.emb (F.sqScaling.emb r) (𝓣.legs j i)).exists_indep (a i)⁻¹ 1
  refine ⟨r, m, mod_cast r0, k.le, fun h mem => ?_, ?_⟩
  · choose D z ray sees using 𝓣.follows_all h mem
    have := sees_units ray sees (r • Pi.single j 1) one_pos
    rw [Fintype.prod_eq_single j (by simp +contextual [(ray _).zero])] at this
    exact Sees.agree (by simpa only [eq] using sees j r r0) (by simpa [emb_flow_one, -CoverField.sqScaling_emb] using this)
  have : ∀ h ∈ F.sqSizes, ∀ᶠ i in late, tiltHt 1 (h.emb ((a i)⁻¹ * m i).1.graph) ≤ η := fun h mem => by
    obtain ⟨D, one, w, ray, sees⟩ : ∃ D ≤ 1, Follows F.sqScaling h (𝓣.legs j) D := by
      have one (l) : (if j = l then Real.log 2 else 0) ≤ 1 := by split <;> linarith [Real.log_le_sub_one_of_pos two_pos]
      exact (F.forall_sqSizes (p := fun h => ∃ D ≤ 1, Follows _ h _ D)).2 ⟨⟨_, one _, 𝓣.follows_legs 0 j⟩, _, one _, 𝓣.follows_legs 1 j⟩ h mem
    refine ((((sees r r0).div (sees τ z)).tilt zero_le_one).eventually_le_const (u := η) ?_).mono fun i l => ?_
    · have := disc_triangle (w r * 1) (w r * w (τ - r)) (w (r + (τ - r)))
      grw [ray.add, disc_mul, show disc (w r) (w r) = 0 by simpa [ray.zero] using ray.add r 0, disc_comm 1, disc.eq_1 _ 1, div_one, ray.tilt _ zero_le_one, min_le_right, one,
        abs_of_pos (sub_pos.2 k), mul_one, add_sub_cancel] at this
      exact this.trans_lt (by linarith)
    · rwa [← Volume.tiltedCostHeight_eq zero_le_one, ← Lower.Cost.apply_graph_matrixClass, matrixClass_mul_of_indep (ind i), matrixClass_inv, e, eq, mul_comm, ← div_eq_mul_inv]
  filter_upwards [(eventually_all_finset _).2 this] with i l
  obtain ⟨X, s⟩ := Lower.exists_spans (Exact.rich F.sqConsts) fun b => (cond b ((a i)⁻¹ * m i) 1).1
  refine ⟨X, _, .of_rep (.of_spans s) (Finset.one_subset.2 (Finset.mem_image.2 ⟨false, by simp⟩)), Set.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ true)),
    (s.cost_over_top_and_sys_eq_rels (Exact.rich _) (b := false) (Units.isUnit _)).1, (Volume.tilt_le_of_spans s (o := false) (Units.isUnit _) zero_le_one).trans ?_⟩
  rw [Fintype.sum_bool, Finset.sum_eq_zero (f := fun h : Maass.Height _ _ => tiltHt 1 (h.emb (cond false ((a i)⁻¹ * m i) 1).1.graph))
    fun h _ => tiltHt_neutral zero_le_one (h.neutral (Auto.one_mem _)), add_zero]
  exact (Finset.sum_le_card_nsmul _ _ η l).trans (by simpa using small.le)

end FormsAsCovers.Summit.Prime
