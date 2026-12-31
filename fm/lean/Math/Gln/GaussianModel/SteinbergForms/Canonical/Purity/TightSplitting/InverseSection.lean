import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.Multiplier
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.TightSplitting.ApproximateGeneration

noncomputable section
namespace SteinbergForms.Canonical.Map
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Twigs Stage SteinbergForms.Sections Filling Lin.Sub Finset
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg corner ample_std)
set_option linter.unusedSectionVars false

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {v : S.Var} (X : Setup v) {U : Set Site}
  {T N : SteinbergForms.Frame Ω G P} {α : ℕ → Cell G} {w ε : ℝ} {k : ℕ}

theorem Setup.exists_rows (mT : T ∈ v.frames) (mN : N ∈ v.frames) (fine : ∀ s, (outer v).Fine s T.width (α s)) (u : U.Countable) (d : Disjoint U T.sites) (sub : N.sites ⊆ U) :
    ∃ (L : _) (k : _) (A : ∀ s, Row v (X.forms.sites L) T (α s) k), X.forms.IsLine L ∧ X.forms.width L = (T.width ·.2) ∧ Disjoint U (X.forms.sites L) ∧
      (∀ l, limFn (A · |>.y l) ∈ X.forms.Hom 1 L) ∧
        Tendsto (fun s => (A s).R * exc (N.space ⊓ (A s).Γ) (N.D T (α s))) (hyperfilter ℕ) (𝓝 (G.vol (N.width + T.width) * N.unit)) := by
  obtain ⟨t, width, eq, off⟩ : ∃ t : (outer v).Leaf, t.width = T.width ∧ (∀ i, (t.twig i).frame = T ∧ (t.twig i).cell = α i) ∧ Disjoint U t.sites := by
    obtain ⟨t, -, w, e⟩ := Stage.exists_leaf (X := outer v) () (T := fun _ => T) (fun _ => mT) fine tendsto_const_nhds
    obtain ⟨g, fix, off⟩ := exists_perm_disjoint T.countable t.countable u d
    exact ⟨t.move g, w, fun i => ⟨(congrArg (SteinbergForms.Frame.move · g) (e i).1).trans (T.move_eq_self fix), (e i).2⟩, by simpa using off⟩
  let R : (outer v).Root := { (Vars.single v).root Nat.hyperfilter_le_atTop (sheaf N 0 ⊥).toTuple fun _ => mN with
    sites := N.sites, countable := N.countable, subset _ := Set.iUnion_subset fun _ => le_rfl }
  obtain ⟨r, count⟩ := (t.star.exists_rank (R := R) (by rw [t.pad_star]; exact off.mono_left sub)).exists
  generalize (outer v).rank r = k at count
  specialize count (t.twig · |>.gen k) (fun _ => Finset.inf_le (mem_univ ())) (by rw [t.pad_star]; exact t.gen_le k)
  have sites : X.forms.sites (X.forms.of t.star) = t.sites := by rw [X.forms.sites_of, t.pad_star]
  have rows (s) : ∃ A : Row v t.sites T (α s) k, A.R = t.n s ∧ (k ≤ s + 1 → A.Γ = (t.twig s).gen k) ∧ ∀ l, (A.y l).1 ∈ sec v.const (t.ev s) (t.space s) := by
    obtain ⟨e, range, ker⟩ := (t.chart s).exists_index
    obtain ⟨y, my, spans⟩ := t.spans k s
    have me (q) : e q ∈ (t.ev s).ops := range ▸ ⟨q, rfl⟩
    have m (l) := sec_mono (t.gen_le k s) (my l).1
    have sum (l) := (mem_sec range).1 (m l)
    have size := t.le_one s; have le := t.gen_le k s; have sub := t.frame_subset s
    simp only [t.space_eq, t.ker_eq, FrameWithGenericSections.size, eq] at ker sum size le sub
    refine ⟨⟨_, fun q => ⟨e q, (t.chart s).field _ (me q)⟩, fun l => ⟨y l, let ⟨_, h, e⟩ := sum l; e ▸ op_sum fun q => op_mul ((t.chart s).field _ (me q)) (v.const_le (h q).1)⟩,
      if k ≤ s + 1 then (t.twig s).gen k else ⊥, mT, (fine s).fits T mT rfl, size, ker, sum, ?_, fun q p c l => ?_, sub, ?_,
      fun q => On.mono ((t.ev s).on (me q)) (t.subset s), fun l => On.mono (my l).2 (t.subset s)⟩, rfl, (by simp [·]), m⟩
    · split; exacts [⟨t.const_gen k s, le⟩, ⟨Class.bot _, bot_le⟩]
    · split at l
      · exact (spans ‹_›).exists_eq (AddSubgroup.subset_closure (Set.mul_mem_mul (me q) ⟨c, l⟩))
      obtain rfl : p = 0 := DFunLike.ext _ _ fun x => congrFun (mem_bot.1 (@l (fun _ => p x) (Op.mem_range.2 ⟨x, rfl⟩))) ()
      exact ⟨0, by simp⟩
    · split; exacts [t.on_gen k s, Class.bot _]
  rw [← sites] at rows
  choose A eR eΓ mem using rows
  refine ⟨_, k, A, X.forms.isLine _, by ext; simp [X.forms.width_of, Star.width, Leaf.star, width], sites ▸ off,
    fun l => X.forms.forms_le t.star (by rw [t.pad_star]; exact mem_forms.2 ⟨_, (mem · l), rfl⟩), le_of_le_of_eq (count.congr' (((outer v).eventually_le k).mono fun s l => ?_)) ?_⟩
  swap
  · simp [widthVolume, R, Star.width, Leaf.star, width, Vars.root, Tuple.unit]
  beta_reduce; rw [t.pad_star, eR, eΓ s l, inf_comm]; simp [R, Vars.root, Star.starSequenceRelations, Star.starSequenceFrame, knots, Leaf.star, eq, Tuple.space]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {D E F : Filling.Divisor n}

theorem height_corner {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) (a J) : Y.gauss.height (corner a J) = 0 := by
  simp only [corner, map_sum, Cover.Flags.height_single, Cover.Flags.ht, Y.gauss_height]; simp

theorem exists_of_rank {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {c : Fin k → _} (h : ∀ l, Y.Acts D F (c l)) (le : E ≤ F) (flat : Y.gauss.height (F - E) = 0) (ample : E.Ample)
    (big : Y.unit * (F.volume - ε * E.volume) < rk (univ.sup fun l => (Y.act D F (c l)).range)) :
    ∃ u ∈ Y.forms E, 1 - ε ≤ Y.gauss.rank u ∧ ∃ z : Fin k → _, (∀ l, z l ∈ Y.forms D) ∧ u =ᶠ[Y.large] ∑ l, c l * z l := by
  have w := Y.gauss.bounded F
  let B := univ.sup fun l => (Y.act D F (c l)).act (Y.gauss.lattice D)
  have e : span (B ⊓ Y.gauss.lattice F) = univ.sup fun l => (Y.act D F (c l)).range := by
    simpa [B, Function.comp_def, Y.gauss.span_lattice, (h _).image_frame] using (h · |>.image_le ⊤)
  obtain ⟨θ, p, long⟩ := ((eventually_gt_atTop 0).and ((Y.gauss.tendsto_len_div (.of_le inf_le_right)).eventually_const_le (e ▸ big))).exists
  obtain ⟨u, z, mu, mz, eq, short⟩ := exists_narrow h le flat p.le
  refine ⟨u, mu.mem, le_of_mul_le_mul_left ?_ (mul_pos p (Y.rk_frame_pos ample)), z, (mz · |>.mem), eq⟩
  have a := len_eq_of_le_left (inf_le_right (a := B) (b := Y.gauss.lattice F)) (twist θ (Y.gauss.lattice F))
  have b : Y.gauss.depth E θ u ≤ _ := Y.gauss.length_le (by linarith) u
  replace short := short.trans (len_mono le_rfl (sup_le_sup_right (inf_le_left (a := B) (b := Y.gauss.lattice F)) _))
  rw [len_twist_self _ p.le, Y.gauss.span_lattice] at a
  rw [le_div_iff₀ p] at long
  replace b := mul_le_mul_of_nonneg_left b (rk_nonneg (Y.frame E))
  simp only [Y.rk_frame] at a b short ⊢
  linarith

variable {I : Type} [Countable I] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {C : ∀ i, StretchedReading₂ v (Y i)} {M : I → ℝ}
  {Φ : Width →L[ℝ] Width}

variable (𝒰 C M Φ) in
structure Tame : Prop where
  three : 2 < n
  one (i) : 1 ≤ M i
  pulls (i) : (C i).Pulls Φ
  steady : StretchedReading₂.Steady C M
  bounded : StretchedReading₂.Bounded 𝒰 C M

namespace Tame
variable (h : Tame 𝒰 C M Φ)
include h

theorem pos (i) : 0 < M i := one_pos.trans_le (h.one i)

theorem width {w : Width} (p : w.Pos) : (Φ w).Pos := by
  obtain ⟨i⟩ := 𝒰.nonempty_of_mem univ_mem
  obtain ⟨σ, c, q, e⟩ := (h.pulls i).eq
  exact e w ▸ fun k => mul_pos (q k) (p _)

set_option maxHeartbeats 400000 in
theorem exists_solution {A : ∀ s, Row v U T (α s) k} (late : ∀ s, Late v.toGround w atTop T (α s) fun _ => ⊥) (mN : N ∈ v.frames) (wide : T.width ≤ N.width)
    (big : n ^ 3 • (n + 1) • (w + 4) • Φ 1 ≤ Φ N.width) (cU : U.Countable) (d : ∀ i, Disjoint (Y i).sites U ∧ Disjoint N.sites ((Y i).sites ∪ U))
    (count : Tendsto (fun s => (A s).R * exc (N.space ⊓ (A s).Γ) (N.D T (α s))) (hyperfilter ℕ) (𝓝 (G.vol (N.width + T.width) * N.unit)))
    {q : Ops fun j : ℕ × I => Y j.2} {u} {g : Fin k → _} (val : ∀ᶠ j in double 𝒰, ∃ χ, Val (Y j.2) (q j) χ) (full : (germ (double 𝒰) q).Full)
    (mu : Fresh (double 𝒰) (⋃ i, (Y i).sites) 0 u) (fu : (form (double 𝒰) u).Full) (mg : ∀ l, Fresh (double 𝒰) (⋃ i, (Y i).sites) (std n (Φ T.width)) (g l))
    (eq : ∀ l, germ _ q * pull 𝒰 C (A · |>.y l) * form _ u = form _ (g l)) (J) : ∃ (c : _) (z : Fin k → _), Poles (double 𝒰) 0 c ∧ (form (double 𝒰) c).Full ∧
      (∀ l, Poles (double 𝒰) (fun _ => corner (Φ (N.width + T.width)) J - std n (Φ T.width)) (z l)) ∧ form (double 𝒰) c = form _ (∑ l, g l * z l) := by
  have pos : (N.width + T.width).Pos := fun k => add_pos (N.width_pos k) (T.width_pos k)
  suffices _ by
    obtain ⟨c, k⟩ := exists_slow (l := double 𝒰) (p := fun δ j (c : ((Y j.2).Pt → Bop (K j.2)) × (Fin k → (Y j.2).Pt → Bop (K j.2))) =>
      c.1 ∈ (Y j.2).forms (0 + δ • std n 1) ∧ 1 - δ ≤ (Y j.2).gauss.rank c.1 ∧
        (∀ l, c.2 l ∈ (Y j.2).forms (corner (Φ (N.width + T.width)) J - std n (Φ T.width) + δ • std n 1)) ∧ c.1 =ᶠ[(Y j.2).large] ∑ l, g l j * c.2 l) this
    exact ⟨(c · |>.1), fun l j => (c j).2 l, fun ε p => (k ε p).mono fun _ => And.left, full_of_rank fun ε p => (k ε p).mono fun _ => (·.2.1),
      fun l ε p => (k ε p).mono fun _ => (·.2.2.1 l), form_congr ((k 1 one_pos).mono fun _ k => by simpa using k.2.2.2)⟩
  intro δ pδ
  obtain ⟨ε, p, lt, small⟩ := ((eventually_lt_nhds pδ).and (eventually_all.2 fun k => eventually_lt_nhds (h.width pos k))).exists_gt
  obtain ⟨D, hD⟩ : ∃ D, D = corner (Φ (N.width + T.width) · - ε) J + ε • std n 1 - std n (Φ T.width) := ⟨_, rfl⟩
  have degree : deg D = Φ N.width := by ext; simp [hD]
  obtain ⟨i⟩ := 𝒰.nonempty_of_mem univ_mem
  obtain ⟨c, vol⟩ := (h.pulls i).volume
  have e : G.vol (N.width + T.width) * N.unit / rk N.space * D.volume = (D + std n (Φ T.width)).volume := by
    have := N.unit_pos; have := G.vol_pos N.width_pos
    rw [(Filling.Divisor.volume_congr (by simpa)).trans (vol _ N.width_pos), (Filling.Divisor.volume_congr (D := D + std n (Φ T.width)) (by simpa)).trans (vol _ pos), N.rk_space]; field_simp
  have pv := mul_pos p ((ample_std (n := n)).smul p).volume_pos
  have cont := Filling.Divisor.continuous_volume (-std n 1) D
  obtain ⟨η, pη, tiny⟩ := (ContinuousAt.eventually_lt (x₀ := 0) (f := fun η : ℝ => k * (D.volume - (1 - η) * (η • -std n 1 + D).volume) +
    (k + 1) * (D + std n ((n + 1) • (w + 4) • Φ 1 + 1)).volume * η) ((((continuous_sub_left _).comp ((continuous_sub_left 1).mul cont)).const_mul _).add (continuous_const_mul _)).continuousAt
      (continuousAt_const (y := ε * (ε • std n 1).volume / 2)) (by simpa using pv)).exists_gt
  filter_upwards [tendsto_double 𝒰 |>.eventually (((count.div_const (rk N.space)).mul_const D.volume).eventually_const_le (sub_lt_self _ (half_pos pv))), val,
    full.tendsto.eventually_const_le (sub_lt_self _ pη), mu.poles η pη, mu.off, fu.tendsto.eventually_const_le (sub_lt_self _ pη),
    eventually_all.2 fun l => ((mg l).poles η pη).and <| (mg l).off.and <| (germ_eq (l := double 𝒰) (f := q * (fun j : ℕ × I => (C j.2).op ((A j.1).y l)) * vals u) (g := vals (g l)) |>.1
      (by rw [map_mul, map_mul]; exact eq l)).eventually_le_const pη] with j large ⟨χ, val⟩ full mu ou fu mg
  have acts (l) : (Y j.2).Acts (η • -std n 1 + D) (D + std n (Φ T.width)) (g l j) := .of_mem (mg l).1 ((mg l).2.1.mono (Set.subset_iUnion (Y · |>.sites) _)) (by module)
  obtain ⟨c, mc, rank, z, mz, sum⟩ := exists_of_rank (ε := ε) acts (by
    rw [hD, sub_add_cancel]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => Finsupp.single_nonneg.2 (sub_pos.2 (small k)).le))
    (by simp [hD, height_corner]) (ample_std.smul p) <| (mul_lt_mul_of_pos_left (by linarith) (Y j.2).unit_pos).trans_le <|
      (A j.1).count (h.pulls j.2) ((h.pulls j.2).split h.three (late _) ((d j.2).1.mono_right (A 0).on.1).symm) (degree ▸ big) mN
        ⟨v.subset mN, (A j.1).fits.small, (A j.1).fits.wide.trans wide⟩ cU (d _).1 (d _).2 degree ⟨by simpa using mu, fu⟩
        (.of_mem mu (ou.mono (Set.subset_iUnion (Y · |>.sites) _)) (by module)) acts val full (mg · |>.2.2)
  refine ⟨(c, z), fun e le => ⟨narrow_mono (e := ε) (by simpa) (by linarith), by linarith, fun l => narrow_mono (e := ε) ((Y j.2).forms_mono ?_ (mz l)) (by linarith), sum⟩⟩
  rw [hD, add_sub_right_comm, smul_neg]
  refine add_le_of_nonpos_of_le (neg_nonpos.2 (smul_nonneg pη.le (Filling.Divisor.std_nonneg zero_le_one))) ?_
  unfold corner; gcongr; linarith

set_option maxHeartbeats 800000 in
theorem exists_section (mT : T ∈ v.frames) (off : Disjoint ((⋃ i, (Y i).sites) ∪ X.sites) T.sites) (w : ℝ) : ∃ a : Width, a.Pos ∧ ∀ α : ℕ → Cell G,
    (∀ s, (outer v).Fine s T.width (α s)) → (∀ s, Late v.toGround w atTop T (α s) fun _ => ⊥) → ∃ (U : _) (k : _) (A : ∀ s, Row v U T (α s) k) (x : _), Germs.IsTightUnit M x ∧
      ∀ J, ∃ b : Fin k → _, (∀ l, Poles (double 𝒰) (fun _ => corner a J - std n (Φ T.width)) (b l)) ∧ ∑ l, pull 𝒰 C (A · |>.y l) * form _ (b l) = x := by
  have cY := Set.countable_iUnion (Y · |>.countable)
  have cV := cY.union X.countable
  obtain ⟨c, pc, large⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_ge_atTop (n ^ 3 * ((n + 1) * (w + 4))))).exists
  have wide : T.width ≤ T.width + c • 1 := fun _ => by simpa
  obtain ⟨N, mN, wN, dN⟩ := v.exists_frame_off (cV.union T.countable) fun k => (T.width_pos k).trans_le (wide k)
  refine ⟨Φ (N.width + T.width), h.width fun k => add_pos (N.width_pos k) (T.width_pos k), fun α fine late => ?_⟩
  rw [Set.disjoint_union_right] at dN
  obtain ⟨L, k, A, line, width, dL, my, count⟩ := X.exists_rows mT mN fine (cV.union N.countable) (off.union_left dN.2) Set.subset_union_right
  rw [Set.disjoint_union_left] at dL
  have cL := X.forms.countable L
  have cW := (cY.union cL).union X.countable
  have oy (l) : Terms (X.forms.sites L) (A · |>.y l) := ⟨(A · |>.on.2.2.2 l)⟩
  obtain ⟨Λ, dual, neg, dΛ⟩ := Twigs.exists_line X.forms.toLines (-T.width ·.2) cW
  have apart : Disjoint (X.forms.sites L) (X.forms.sites Λ) := dΛ.mono_left fun _ m => .inl (.inr m)
  have both := X.forms.isLine_mul.2 ⟨line, dual, apart⟩
  obtain ⟨γ, uγ, mγ, oγ⟩ := X.exists_unit both X.forms.isLine_one (fun s => by simp [X.forms.width_mul, width_one, width, neg]) cV (by
    rw [X.sites_one, X.forms.sites_mul, Set.union_empty]; exact dL.1.union_right (dΛ.mono_left (by gcongr; simp)))
  obtain ⟨f, uf, mf, of⟩ := X.exists_unit dual X.forms.isLine_one (fun s => by simpa [width_one, neg] using (T.width_pos _).le) cW (by rwa [X.sites_one, Set.union_empty])
  obtain ⟨e, oe, ue, -, inv⟩ := of.exists_inv cW uf
  have ratios : X.Ratios _ f Λ T.width fun l => γ * (A · |>.y l) * e := ⟨dual, neg, uf, mf, fun l =>
    ⟨by simpa [inv, mul_assoc] using X.forms.comp_mem mγ ((X.forms.twist_mem (by simpa using dual) both ((oy l).mono apart.subset_compl_right).lim).2 (my l)),
      ((oγ.mono (by simp)).mul ((oy l).mono (dL.1.mono_left Set.subset_union_right).subset_compl_left)).mul (oe.mono (by simp))⟩, cY.union cL, dΛ, of⟩
  obtain ⟨F, mF, firm, has⟩ := ratios.exists_firm_multiplier h.pulls T.width_pos h.steady h.bounded h.one
  have avoids {W} (l : W ⊆ _) := Fresh.avoids (U := W) ⟨mF.poles, mF.off.mono fun _ o => o.mono l⟩
  let q : Ops fun j : ℕ × I => Y j.2 := (fun j : ℕ × I => (C j.2).op ((γ * e) j.1)) * vals F
  have eq : germ (double 𝒰) q = pull 𝒰 C (γ * e) * form _ F := map_mul ..
  replace firm : (germ (double 𝒰) q).IsTightUnit M := eq ▸ (h.bounded.isTightUnit_pull (by simpa using uγ.mul ue)).mul firm
  have swap (l) : pull 𝒰 C (γ * (A · |>.y l) * e) * form _ F = germ _ q * pull 𝒰 C (A · |>.y l) := by
    rw [((oy l).commute oe (disjoint_compl_right.mono_left fun _ m => .inl (.inr m))).right_comm, map_mul, eq, ((avoids Set.subset_union_right).commute ((oy l).pull 𝒰 C)).right_comm]
  obtain ⟨u, mu, fu, g⟩ := exists_firm_common_denominator has (fun l => .inl (((oγ.mono (Set.compl_subset_compl.2 Set.subset_union_left)).mul ((oy l).mono (dL.1.mono_left Set.subset_union_left).subset_compl_left)).mul
    (oe.mono (Set.compl_subset_compl.2 fun _ m => .inl (.inl m))) |>.avoids.mul (avoids Set.subset_union_left))) cY h.one
  choose g mg sum using g
  simp only [swap] at sum
  obtain ⟨x, fx, -, left⟩ := firm.exists_inv h.pos
  have sub (i) : (Y i).sites ⊆ (⋃ i, (Y i).sites) ∪ X.sites := fun _ m => .inl (Set.mem_iUnion_of_mem i m)
  have val : ∀ᶠ j in double 𝒰, ∃ χ, Val (Y j.2) (q j) χ := by
    filter_upwards [mF.poles.ring, mF.off] with j ⟨_, m⟩ o
    obtain ⟨φ, k⟩ := (h.pulls j.2).val ((γ * e) j.1) (((oγ.mul (oe.mono (Set.compl_subset_compl.2 (Set.union_subset_union_left _ Set.subset_union_left)))).mono (Set.compl_subset_compl.2 (sub j.2))).on j.1)
    exact ⟨_, (k.mul (.form m (o.left.mono (Set.subset_iUnion (Y · |>.sites) _))) :)⟩
  clear_value q
  have each (J) : ∃ b : Fin k → _, (∀ l, Germs.Has (corner (Φ (N.width + T.width)) J - std n (Φ T.width)) (b l)) ∧ ∑ l, pull 𝒰 C (A · |>.y l) * b l = x := by
    obtain ⟨c, z, mc, full, mz, solve⟩ := h.exists_solution late mN (wN ▸ wide) (fun k => by
        have := h.width (w := 1) (fun _ => one_pos) k
        simp [wN]; linear_combination (h.width T.width_pos k).le + Φ 1 k * large) cL
      (fun i => ⟨dL.1.mono_left (sub i), (dN.1.mono_right (sub i)).union_right dL.2⟩) count val firm.full mu fu.full mg sum J
    obtain ⟨d, md, -, full, r, -, right, inv⟩ := Fresh.exists_firm_mul (U := ∅) ⟨mc, .of_forall fun _ _ => by rw [Set.compl_empty]; exact on_univ _⟩ full Set.countable_empty h.one
    have narrow : r.Has 0 := ⟨_, 1, by simpa [← Pi.zero_def] using mc.mul md.poles, full, .of_mem (.of_forall fun j => (Y j.2).const_mem 1), by rwa [_root_.map_one]⟩
    refine ⟨fun l => form _ u * form _ (z l) * form _ d * r, fun l =>
      ((Germs.IsForm.times mu.poles.isForm (mz l).isForm (zero_add _)).times md.poles.isForm (add_zero _)).times narrow (add_zero _), ?_⟩
    rw [← mul_one x, ← right, map_mul, solve]
    simp only [map_sum, map_mul, ← sum, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, left, one_mul]
  choose b mb solve using each
  obtain ⟨u, -, fu, a⟩ := exists_firm_common_denominator (fun p : _ × _ => mb p.1 p.2) (fun _ => .inr rfl) Set.countable_empty h.one
  choose a ma e using a
  exact ⟨_, k, A, _, fx.mul fu, fun J => ⟨(a ⟨J, ·⟩), (ma ⟨J, ·⟩ |>.poles), by simp only [← e, ← solve J, Finset.sum_mul, mul_assoc]⟩⟩

end Tame
end SteinbergForms.Canonical.Map
