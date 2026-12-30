import Gln.GaussianModel.SteinbergForms.FilledFibre.Discs.DiscCounts

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology Set Discs
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small toMap)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open Limit (Common Outline Level)
open Stage (mix)
open Matrix (diagonal)
open scoped Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G α ι κ : Type} [Group Γ] [Group G] [Fintype α] [Fintype ι] [Fintype κ]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {W : Walls m} {t θ δ ε η ρ lo hi : ℝ}

theorem mix_mul_block {T} {π z : α → Bop K} (o : Stage.Blocks T π) (h : ∀ l, (z l).On Tᶜ) {l} {x : Bop K} (e : π l * x = x) : mix π z * x = z l * x := by
  simpa only [mix, fun l => ((o.on l).commute (h l) disjoint_compl_right).eq, mul_assoc, e] using congr($(o.sum_mul l z) * x)

namespace FineListLimitData
variable {V : ℕ → Finset Rim} {d : ℕ → Leaf.Side → ℝ} (P : FineListLimitData X V d)

def above (i : ℕ × ℕ) (c : Rim) (S : L.Fun) : Bop K := open Classical in ∑ l : {l // (P.list i).rim l = c}, (P.jets i l).read S

theorem part_eq (s : ℕ → Finset Rim) (i S) : P.part (s ·) i * P.read i S = ∑ c : s i.1, P.above i c S := by
  classical
  rw [part_read, Finset.sum_coe_sort (s i.1) (P.above i · S)]
  simp only [above, ← Finset.sum_subtype {l | (P.list i).rim l = _} (fun _ => Finset.mem_filter_univ _) (P.jets i · |>.read S), Finset.sum_filter]
  rw [Finset.sum_comm]; simp [indicator]

theorem orth_part (i) (s : Finset Rim) : Bop.Orth fun c : s => P.part (fun _ => {c.1}) i := by
  classical
  have h (a b : Rim) : P.part (fun _ => {a}) i * P.part (fun _ => {b}) i = if a = b then P.part (fun _ => {a}) i else 0 := by
    rw [part, part, (P.blocks i).mix_mul_mix fun _ => on_indicator ..]
    split; · simp +contextual [indicator, *]
    exact Finset.sum_eq_zero fun l _ => by simp +contextual [indicator]; grind
  exact ⟨fun c => ⟨P.deep_part .., by simp [h]⟩, fun a b n => by simp [h, n]⟩

theorem part_diag (i c a S) : P.part (fun _ => {c}) i * (P.diag a i * P.above i c S) = P.diag a i * P.above i c S := by
  simp only [← mul_assoc, part, diag, (P.blocks i).mix_mul_mix fun _ => on_indicator .., above, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mix_mul_block (P.blocks i) (fun _ => (on_indicator ..).mul (Region.on_form ..)) (P.block_read ..),
    mix_mul_block (P.blocks i) (fun _ => Region.on_form ..) (P.block_read ..)]; simp [l.2]

theorem deep_low {i l} {p : Pt (m + 1) → Prop} {φ : L.Fun} (h : ∀ z ∈ (P.list i).piece l, p z)
    (k : Cells.Low φ (((P.list i).point l).1 • P.view.U i) {z ∈ blob ((P.list i).point l).2 (P.view.r i) | p z} t) : Deep t ((P.jets i l).read φ) := by
  obtain ⟨a, b⟩ := P.fine i l
  have := k.of_le (t := t) (subset_inter_iff.1 a).2 (show (P.list i).piece l ⊆ _ from fun z e => ⟨b e, h z e⟩) le_rfl
  exact Limit.deep_iff_nnnorm_le_power.2 ((P.jets i l).le (this.of_le .rfl (fun _ => And.left) le_rfl))

def Closes (W : Walls m) (D : κ → Divisor (m + 1)) (E : ι → Divisor (m + 1)) (q : ι → κ → X.forms) (Y : Set (Pt (m + 1))) (r : ℝ) (c : Rim) (k : ℕ) (x lo hi t δ ε η : ℝ)
    (Q : ℕ) (f : Set G × ℝ) : Prop :=
  ∀ (i : ℕ × ℕ) (S : ι ⊕ κ → L.Fun) (T R : Set Site), i.1 = k → (P.view.U i, P.view.r i) = f → T.Countable → R.Countable →
      Disjoint R T → L.sites ∪ X.sites ⊆ T → (∀ a b y, ((q a b).1 k y).On R) →
      (∀ l, (P.list i).point l ∈ X.Z.O ×ˢ Y ∧ (∀ z ∈ (P.list i).piece l, ‖z.base - ((P.list i).rim l).centre‖₊ ≤ Leaf.pw ((P.list i).rim l).depth) ∧
        ∀ a b, Small (-δ) η ((q a b).1 k ((P.list i).point l))) → (∀ j, Deep 0 (P.above i c (S j))) →
      (∀ j, let Ω := {z ∈ region X.A W Q | ‖z.base - c.centre‖ ≤ r}
        L.left P.scale (S j) = S j ∧ (S j).On T ∧ (S j).IsSection Ω Q ∧
          (S j).IsBoundedByPow univ Ω fun z => Leaf.pw (Stokes.low z (Sum.elim E D j) - x * (Leaf.Potential.lg (c.size z.base) + c.depth))) →
      Close (fun a b => P.diag (q a b) i) (P.above i c <| S ·) (Sum.elim E D · |>.volume) (P.unit * x) lo hi t δ ε

set_option maxHeartbeats 800000 in
theorem close {C : Common L} {B : Outline} {N : Level C B} {D : κ → Divisor (m + 1)} {E : ι → Divisor (m + 1)} {q : ι → κ → X.forms} {u A Y Y' O r r' c k} {x w : ℝ}
    (h : Joined X W (Sum.elim E D) N Y O r c x θ δ ε) (acts : ActsAt N D E (fun i j => (q i j).1 k) (X.Z.O ×ˢ Y') O r' θ η u A) (unit : C.unit = listUnit L)
    (sites : C.room 4 ⊆ L.sites ∪ X.sites) (sub : Y ⊆ Y') (cen : B.area.centre = c.centre) (rad : Leaf.pw c.depth ≤ r ∧ r ≤ r') (l : t + 15 * δ < θ) (pt : 0 ≤ t)
    (hε : ε ∈ Icc 0 2⁻¹) (hη : η ∈ Icc 0 δ) (px : 0 ≤ x) (vol : ∀ j, N.copies * (N.sec (1, 0) (Sum.elim E D j) (Sum.elim E D j)).top.rank ≤ (Sum.elim E D j).volume)
    (mem : c ∈ V k) (thick : c.volume m (d k) ≤ w * x) (err : ∀ j, Fintype.card ι * (4 * w + 2) * η ≤ ε * (D j).volume)
    (low : lo ≤ N.copies * Discs.count (t + δ) A) (high : N.copies * Discs.count (t + 5 * δ) A ≤ hi) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ f in Stokes.fine G, P.Closes W D E q Y r c k x lo hi t δ ε η Q f := by
  classical
  refine h.mono fun Q h => h.mono ?_
  rintro f h i S T₀ R rfl rfl cT cR dj sT oq hpt deep hS
  have near (l : {l // (P.list i).rim l = c}) := l.2 ▸ (hpt l).2.1
  obtain ⟨F, p, cF, dF, sF, fix, ou, hA⟩ := acts.exists_off (pt := fun l : {l // (P.list i).rim l = c} => (P.list i).point l)
    (fun l => ⟨(hpt l).1.imp_right (sub ·), cen ▸ le_trans (near l _ ((P.list i).point_mem l).2) (rad.1.trans rad.2)⟩) cT cR dj (sites.trans sT) fun _ _ _ => oq ..
  have blocks : Stage.Blocks T₀ fun l : {l // (P.list i).rim l = c} => P.block i l * P.total := ⟨⟨fun l => ((P.blocks i).proj l).mul P.proj_total.1 (P.commute_total ..).symm,
    fun a b n => by simp only [(P.commute_total i b).mul_mul_mul_comm, (P.blocks i).mul (Subtype.val_injective.ne n), zero_mul]⟩,
    fun l => (((P.blocks i).on l).mul P.proj_total.2.1).mono sT⟩
  obtain ⟨T, Z, g, cell, U, U', sw, l₀, dj', br, ratio, hc⟩ := h {l // (P.list i).rim l = c} (fun l => (P.list i).point l.1) _ (fun l => (P.jets i l.1).read)
    P.scale S T₀ F cT sT blocks
    (fun l => ⟨(hpt l).1, near l _ ((P.list i).point_mem l).2, (P.jets i l).mul_read, fun _ _ s => (P.jets i l).on_read (sT.trans s), fun _ _ => P.deep_low (near l)⟩) P.proj_scale.1
    ((P.on_scale.mono (subset_union_right.trans sT)).inter P.proj_scale.2.1) P.proj_scale.2.2 hS cF dF
  have room : C.room 3 ⊆ T := (C.room.mono (by simp)).trans (sites.trans (sT.trans l₀))
  have off : T₀ ∪ F ⊆ Zᶜ := union_subset (l₀.trans sw.disjoint.subset_compl_right) (dj'.mono_right subset_union_right).subset_compl_right
  have oq' (a b y) := (oq a b y).mono (sF.trans dj'.subset_compl_right)
  have top (D) : p • (N.sec (1, 0) D D).top = (N.sec (1, 0) D D).top := (N.sec (1, 0) D D).on_top.fixed fun s e => fix s (C.room.mono (by simp) e)
  have pu := P.unit_pos; have pn := N.copies_pos; have pμ := br.left.2.2; have pl := listUnit_pos L
  have H := close_of_bridge (a := fun a b l => (q a b).1 i.1 ((P.list i).point l)) (u := (p • u ·)) (A := A.map (p • ·)) (ρ := P.unit * x) (lo := lo) (hi := hi) br
    ⟨sw.left, sw.right, sw.disjoint, ⟨blocks.toOrth.perm g, fun l => sw.on_copy ((blocks.on l).mono l₀)⟩, hη.1.trans hη.2,
      fun _ => ⟨Level.Sec.proj _, (Level.Sec.on_top _).mono room⟩, fun j l => (hc l).1 j, fun j l => by rw [← op_smul_eq_mul, ← _root_.map_smul, Level.Sec.fn_top],
      fun j => ⟨(deep j).perm g, sw.on_copy ((Bop.On.sum fun l _ => (P.jets i l.1).on_read sT (hS j).2.1).mono l₀), by
        rw [← Finset.smul_sum, ← smul_mul', Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by simpa [mix] using mix_mul_block (z := 1) blocks (fun _ => .one) ((P.jets i l.1).mul_read (S j)))⟩⟩
    (fun a b l => let ⟨e, o, r, k⟩ := (hA a b).2 l; ⟨oq' .., (hpt l).2.2 a b, e, o.mono (dj'.mono_right subset_union_left).subset_compl_right, r, by
      simpa using (hc l).2.2 _ θ (k.of_le .rfl (fun _ e => ⟨e.1.trans rad.2, e.2⟩) le_rfl)⟩)
    (fun j => ⟨(ou j).mono off, by simpa [smul_sub] using (Bop.rank_perm p _).trans_le ((le_div_iff₀' pn).2 (acts.trim j).2)⟩)
    (fun a b => ⟨(hA a b).1.mono off, ((acts.deep a b).perm p).mono (neg_le_neg hη.2), by
      simpa only [smul_mul', top] using! (acts.top a b).imp (congrArg (p • ·)) (congrArg (p • ·))⟩) l pt hε pn (by positivity) hη.1 (by
      rw [show N.cut.rank = _ from N.exists_cut.choose_spec.2.2, unit] at ratio
      convert mul_le_mul_of_nonneg_right ratio (abs_nonneg (listUnit L / U.rank)) using 1
      · rw [← abs_mul, FineListLimitData.unit]; congr 1; field_simp
      · rw [abs_of_pos (by positivity), FineListLimitData.unit]; field_simp) vol (fun j => by
      have e := (P.list i).sum_share fun b => if b = c then P.unit * c.volume m (d i.1) else 0
      rw [Finset.sum_ite_eq_of_mem' _ _ _ mem] at e
      have k : (∑ l : {l // (P.list i).rim l = c}, P.block i l * P.total).rank = P.unit * c.volume m (d i.1) := by
        rw [blocks.rank_sum, ← e, ← Finset.sum_subtype {l | (P.list i).rim l = c} (fun _ => Finset.mem_filter_univ _) fun l => (P.block i l * P.total).rank, Finset.sum_filter]
        exact Finset.sum_congr rfl fun l _ => by by_cases z : (P.list i).rim l = c <;> simp only [P.rank, FineListLimitData.unit, z, ↓reduceIte] <;> ring
      have := hη.1
      grw [← Finset.smul_sum, Bop.rank_perm, k, thick, Sum.elim_inr]; linarith [mul_le_mul_of_nonneg_left (err j) (mul_nonneg pu.le px)])
    (by rwa [count_map_perm]) (by rwa [count_map_perm])
  have eq (t) : matrixLatticeCount t (fun a b => P.diag (q a b) i) ((P.above i c <| S ·) ∘ .inr) = matrixLatticeCount t (fun a b => mix (fun l : {l // (P.list i).rim l = c} => g • (P.block i l * P.total))
      fun l => (q a b).1 i.1 ((P.list i).point l)) ((fun j => g • P.above i c (S j)) ∘ .inr) := by
    refine (count_map_perm g ..).symm.trans (congrArg _ (Matrix.ext fun a b => ?_))
    have : P.diag (q a b) i * P.above i c (S (.inr b)) = (mix (fun l : {l // (P.list i).rim l = c} => P.block i l * P.total) fun l => (q a b).1 i.1 ((P.list i).point l)) *
        P.above i c (S (.inr b)) := by
      simp only [above, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => (mix_mul_block (P.blocks i) (fun _ => Region.on_form ..) (P.block_read ..)).trans
        (mix_mul_block blocks (fun l => (oq a b ((P.list i).point l)).mono dj.subset_compl_right) ((P.jets i l.1).mul_read _)).symm
    simp [this, mix, Finset.smul_sum, fun y => sw.fixed (oq' a b y)]
  exact ⟨fun j => (Bop.count_perm g ..).ge.trans (H.bound j), eq _ ▸ H.upper, by rw [eq]; simpa only [Bop.count_perm] using! H.lower⟩

end FineListLimitData
end SteinbergForms.Filling.Stokes
