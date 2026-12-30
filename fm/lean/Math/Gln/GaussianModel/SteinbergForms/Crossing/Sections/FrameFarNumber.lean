import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.VarietyAxioms
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations Maass RankTwoForms Filter Topology Asymptotics Finset Filling Lifting
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg hodge)
open Cover.Lengths (sections value Reads)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)
variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {D D' E : Filling.Divisor n} {ι Λ : Type} [Fintype ι] {l : Filter Λ} {K : Lin} [Tensor K] [ValuedField K]
  {Y : Fibre n K} {Z : Y.Pt → Bool} {S U : Set Site} {m : Fin 2 → ℝ} {x : ℝ}

omit [SteinbergRankThree.Datum] [ValuedField K] in
theorem preimage_pow {κ : Type} [Finite κ] (f : K.Map Unit Unit) (X : K.Sub Unit) : (diag κ f).preimage (X.pow κ) = (f.preimage X).pow κ := by
  ext; simp [diag_apply]

theorem reads_form {a} (m : a ∈ Y.ringOff Y.sites) {A X} (r : Reads Y A X) :
    Reads Y (fun y => (Bop.val (a y)).image (A y)) ((Bop.val (Y.gauss.value a)).image X) ∧
      Reads Y (fun y => (Bop.val (a y)).preimage (A y)) ((Bop.val (Y.gauss.value a)).preimage X) := by
  have e {P : Type} (a : P → Bop K) (y) : HodgeMetricFramesVote.ev (.of fun _ _ : Unit => a) y = Bop.val (a y) := by ext; simp [HodgeMetricFramesVote.ev, Bop.toMap]
  have e' : Cover.Lengths.gaussValueMap Y (.of fun _ _ : Unit => a) = _ := e (fun _ => Y.gauss.value a) ()
  exact ⟨by simpa only [e, e'] using r.image (g := .of fun _ _ : Unit => a) fun _ _ => m,
    by simpa only [e, e', top_inf_eq] using Reads.top.pull r (g := .of fun _ _ : Unit => a) fun _ _ => m⟩

theorem excess_image_jet_eq (le : deg D ≤ deg E) {X X'} (a : X ≤ Y.frame D) (b : X' ≤ Y.frame D) : exc ((Y.gauss.jet D E).image X) ((Y.gauss.jet D E).image X') = exc X X' := by
  rw [exc, ← Lin.Map.image_sup, rk_jet Y le b, rk_jet Y le (sup_le a b), exc]

def Bounded (A : Λ → Y.Pt → K.Sub Unit) : Prop := ∀ D, ∀ ε > 0, ∃ s : Finset (Filling.Divisor n), ∀ j,
  exc (Y.frame D ⊓ s.inf fun F => (Y.gauss.jet D F).preimage ((value Y (A j)).pow _)) (sections Y D (A j)) ≤ ε

theorem bounded_const (A : Y.Pt → K.Sub Unit) : Bounded fun _ : Λ => A := fun D _ p => (exists_finsetInf_near _ p).imp fun _ h _ =>
  (excess_inf_inf ..).trans (by rw [excess_self₃, zero_add]; exact (excess_le_dist₂ ..).trans h.le)

theorem sections_const {X : K.Sub Unit} (o : On Y.sitesᶜ X) :
    Y.frame D ⊓ X.pow _ ≤ sections Y D (fun _ => X) ∧ Y.frame D ⊓ (Y.gauss.jet D D).preimage (X.pow _) ≤ Y.frame D ⊓ X.pow _ := by
  have i (F) := On.indep_compl (Y.gauss.on_jet D F) o
  refine ⟨inf_le_inf_left _ (le_iInf fun F => (Reads.const o).value_eq.symm ▸ Lin.Map.image_le_iff.1 (Twigs.image_pow_le (i F))), excess_eq_zero₂.1 ?_⟩
  rw [← excess_image_jet_eq le_rfl inf_le_left inf_le_left, Twigs.image_inf_pow (i D) (On.indep_compl (Y.on_frame D) o), Lin.Map.image_inf_preimage, excess_self₃]

theorem bounded_of_on {X : Λ → K.Sub Unit} (o : ∀ j, On Y.sitesᶜ (X j)) : Bounded fun j (_ : Y.Pt) => X j := fun D _ p => ⟨{D}, fun j => by
  rw [inf_singleton, (Reads.const (o j)).value_eq, excess_eq_zero₂.2 ((sections_const (o j)).2.trans (sections_const (o j)).1)]; exact p.le⟩

theorem Bounded.absorbs {A : Λ → Y.Pt → K.Sub Unit} (h : Bounded A) (r : ∀ j, Reads Y (A j) (value Y (A j))) :
    Absorbs (Y := fun _ => Y) l D A fun j => (Y.gauss.jet D E).image (sections Y D (A j)) := fun F p acts under => by
  refine Below.mono (Below.image (X := fun j => (Y.act (F j) D (p j)).range) (isLittleO_iff.2 fun c pos => ?_) fun _ => Y.gauss.jet D E) (fun j => (jet_range (acts j)).ge) le_rfl
  replace pos := half_pos (mul_pos pos (norm_pos_iff.2 Y.unit_pos.ne'))
  obtain ⟨s, h⟩ := h D _ pos
  filter_upwards [(Tendsto.const_mul (∑ F ∈ s, (Y.dim F : ℝ)) under).eventually_le_const (by rwa [mul_zero])] with j small
  rw [Real.norm_of_nonneg (exc_nonneg ..), ← add_halves (c * _)]
  refine (excess_triangle₄ ..).trans (add_le_add ((excess_inf_le₂ ..).trans (le_trans ?_ small)) (h j))
  rw [excess_eq_zero₂.2 ((acts j).image_le _), zero_add, sum_mul]
  refine (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans ((exc_finsetInf_le_sum₂ s ..).trans (sum_le_sum fun F _ => ?_))
  rw [FilledFibreForms.excess_preimage₄, jet_range (acts j), ← (reads_form ⟨⟨_, (acts j).mem⟩, (acts j).off⟩ .top).1.excess_eq_gauss_mean (r j)]
  refine (excess_mono₃ (Lin.Map.image_le_iff.2 (?_ : _ ≤ Lin.Map.preimage _ ((Bop.val (Y.gauss.value (p j))).range.pow _))) le_rfl).trans (by simp [excess_pow])
  rw [preimage_pow, Lin.Map.preimage_image]; simp

theorem excess_ker_act_le_dim_mul_mean {A V u b} (r : Reads Y A V) (p : Y.Acts E D u) (k : Y.Acts E D' b) :
    exc (Y.frame E ⊓ (Y.act E D u).preimage ((Y.gauss.jet D D').preimage (V.pow _))) (Y.frame E ⊓ (Y.act E D' b).ker) ≤
      Y.dim D' * Y.gauss.mean fun y => exc ((Bop.val (u y)).preimage (A y)) (Bop.val (b y)).ker := by
  rw [inf_comm _ (Y.act E D' b).ker, excess_inf_of_le_ranked inf_le_left, ← Lin.Map.rk_image, ← Y.gauss.rk_jet (k.image_le _), Fibre.Valued.jet_image k,
    ← (reads_form ⟨⟨_, p.mem⟩, p.off⟩ r).2.excess_eq_gauss_mean (reads_form ⟨⟨_, k.mem⟩, k.off⟩ .bot).2, Lin.Map.rk_image]
  refine (excess_mono₃ (c := ((Bop.val (Y.gauss.value u)).preimage V).pow _) (d := (Bop.val (Y.gauss.value b)).ker.pow _) ?_ (by rw [← preimage_pow]; simp)).trans
    (by simp [excess_pow])
  rw [← preimage_pow, ← Lin.Map.image_le_iff, ← Fibre.Valued.jet_image p, Lin.Map.image_le_iff, Lin.Map.image_le_iff]
  exact inf_le_right

omit [NeZero q] in
theorem _root_.SteinbergForms.Filling.Fibre.CutsOut.perm {A ε u b} (h : Y.CutsOut A ε u b) {g : Equiv.Perm Site} (fix : ∀ s ∈ Y.sites ∪ U, g s = s) (o : ∀ y, On U (A y)) :
    Y.CutsOut A ε (g • u) (g • b) := by
  refine ⟨h.narrow.perm g, h.off.perm (fix · ∘ .inl), (Weight.mono _ fun y => ?_).trans h.near⟩
  rw [← (GaussianFoundations.perm g).dist_eq ((Bop.val (u y)).preimage _)]
  simp [Bop.val_perm, On.fixed (On.inr (o y)) fix]

variable [Unbounded l] {A : Λ → ι → Y.Pt → K.Sub Unit} (G : Gauge Y Z S)

omit [NeZero q] in
theorem regular_frames (pos : 0 ≤ deg D) : Piece.Regular (S := fun _ => G.sides) l (fun _ => Y.unit) fun _ : Λ => G.frames D := by
  obtain ⟨ε, t, p⟩ := exists_errors (l := l) (p := fun _ _ => True) (by simp) (by simp)
  have one {ε} (p : 0 < ε) : Y.Narrow ε 1 := ⟨Y.one_mem (smul_nonneg p.le (Divisor.std_nonneg zero_le_one)), by simp [Frames.List.rank, p.le]⟩
  have z : (1 : K.Map Unit Unit).ker = ⊥ := Lin.Map.preimage_one _
  refine (Piece.like_of_near (M := fun _ => G.of (.one le_rfl) fun _ => .one) (fun _ => (G.frames D).stable) fun a => ?_).regular
    (regular (Y := fun _ => Y) (ι := Empty) (A := fun _ => Empty.elim) (m := 0) (b := 1)
      ⟨le_rfl, fun _ => ⟨∅, by simp⟩, fun _ _ p => .of_forall fun _ => ⟨1, 0, one p, nofun, nofun, by simp [z, p.le]⟩⟩
      ⟨fun _ => .one le_rfl, ε, 1, t, fun j => ⟨(p j).1, one (p j).1, .one, by simp [total, z, (p j).1.le]⟩⟩ (by simpa) (fun _ => G) fun _ _ => .one)
  exact (isLittleO_zero ..).congr_left fun _ => (dist_eq_zero.2 (Frames.Acts.one le_rfl).image_frame.symm).symm

variable (D) in
abbrev relations (A : ι → Y.Pt → K.Sub Unit) (r : ∀ o, Reads Y (A o) (value Y (A o))) (on : ∀ o y, On S (A o y)) : Piece K G.sides :=
  .mk (V := fun a => univ.sup fun o => sections Y (D + hodge n a) (A o)) (G.adic D) <| Rep.stable_iff.2
    ⟨fun a c s h => by
      obtain ⟨f, -, off, k⟩ := G.exists_form h
      rw [(k D).2.2, image_finsetSup]
      exact sup_mono_fun fun o _ => Reads.act_sections (r o) (k D).2.1 fun y => (On.indep_compl (on o y) (off y)).symm,
    fun a => (Finset.sup_le fun _ _ => inf_le_left).trans ((Rep.stable_iff.1 (G.frames D).stable).2 a)⟩

omit [NeZero q] in
theorem near_kernels (h : Split l (fun _ => Y) A m) (big : n ^ 3 • m ≤ deg D) (r : ∀ j o, Reads Y (A j o) (value Y (A j o))) (bdd : ∀ o, Bounded (A · o)) {ε u b}
    {E : Λ → _} (den : Denominators (Y := fun _ => Y) l ε u) (c : ∀ j, Y.CutsOut (total (Y := fun _ => Y) A j) (ε j) (u j) ((b : Λ → _) j))
    (p : ∀ j, Y.Acts (E j) D (u j)) (k : ∀ j, Y.Acts (E j) D' (b j)) :
    (fun j => dist (Y.frame _ ⊓ (Y.act (E j) D (u j)).preimage (univ.sup fun o => sections Y D (A j o))) (Y.frame _ ⊓ (Y.act _ D' (b j)).ker)) =o[l] fun _ => Y.unit := by
  simp only [dist_eq_excess_add_excess]
  refine .add (Below.below_of_excess_le (X := fun j => Y.frame (E j) ⊓ _) ((isLittleO_const_iff Y.unit_pos.ne').2
    (mul_zero (Y.dim D' : ℝ) ▸ Tendsto.const_mul _ (Under.of_dist (Y := fun _ => Y) den.tendsto fun j => (c j).near).1)) fun j => ?_) ?_
  · have s : Reads Y (total (Y := fun _ => Y) A j) (univ.sup fun o => value Y (A j o)) := by
      unfold total
      induction (univ : Finset ι) using Finset.cons_induction with
      | empty => exact .bot
      | cons o _ _ ih => simpa only [sup_cons] using (r j o).sup ih
    refine (excess_mono₃ (inf_le_inf_left _ (Lin.Map.preimage_mono _ (Finset.sup_le fun o m => ?_))) le_rfl).trans (excess_ker_act_le_dim_mul_mean s (p j) (k j))
    refine inf_le_right.trans (iInf_le_of_le D' ?_); gcongr; exact le_sup (f := fun o => value Y (A j o)) m
  have wide : deg D ≤ deg (std n (deg D + n • m)) := by simpa only [Divisor.deg_std] using le_add_of_nonneg_right (nsmul_nonneg h.nonneg n)
  refine Below.below_of_excess_le (X := fun j => Y.frame (E j) ⊓ _) (generates (E := std n (deg D + n • m)) (B := fun j => (Y.gauss.jet D _).image (univ.sup fun o => sections Y D (A j o))) h
    (den.follows c fun j => ⟨⟨_, (k j).mem⟩, (k j).off⟩) (fun o F p x y => ((bdd o).absorbs (r · o) F p x y).mono le_rfl fun j =>
      Lin.Map.image_mono _ (le_sup (f := fun o => sections Y D (A j o)) (mem_univ o))) big (Divisor.deg_std _).ge) fun j => ?_
  rw [inf_comm _ (Lin.Map.preimage _ (univ.sup _)), excess_inf_of_le_ranked inf_le_left, FilledFibreForms.excess_preimage₄, ← excess_image_jet_eq (X' := univ.sup fun o => sections Y D (A j o)) wide ((p j).image_le _) (Finset.sup_le fun _ _ => inf_le_left)]
  refine excess_mono₃ (le_inf ((Fibre.Valued.jet_image (p j) ..).trans_le (Lin.Map.image_mono _ (le_inf ((Lin.Map.image_mono _ le_top).trans (Y.gauss.range_le ..)) ?_)))
    (Lin.Map.image_mono _ le_top)) le_rfl
  rw [← Lin.Map.image_le_iff, ← Fibre.Valued.jet_image (k j), Lin.Map.image_inf_preimage]; simp

theorem tendsto_relations [HasRationals K] (cut : Y.HasCut Z q) (h : Split l (fun _ => Y) A m) (big : n ^ 3 • m ≤ deg D) (r : ∀ j o, Reads Y (A j o) (value Y (A j o)))
    (bdd : ∀ o, Bounded (A · o)) (count : S.Countable) (sub : U ⊆ S) (spare : (S \ (Y.sites ∪ U)).Infinite) (on : ∀ j o y, On U (A j o y))
    (has : HasNumber l (fun _ => Y) (fun _ => Z) q (total A) D x) {F : Far G.parts q} (long : F.IsLong) :
    letI N (j) := relations D G (A j) (r j) fun o y => On.mono (on j o y) sub
    Piece.Regular (S := fun _ => G.sides) l (fun _ => Y.unit) N ∧ Tendsto (fun j => (N j).number F) l (𝓝 ((G.frames D).number F - Y.unit * x)) := by
  obtain ⟨ε, u, b, t, k⟩ := h.exists_cutsOut D (T := fun _ => ∅) (by simp) fun j o y => On.mono (on j o y) (by simp)
  replace k (j) : ∃ u b, (0 < ε j ∧ Y.CutsOut (total (Y := fun _ => Y) A j) (ε j) u b) ∧ Y.Acts D (D + std n (m + 1)) b ∧ (∀ y, (u y).On S) ∧ ∀ y, (b y).On S := by
    obtain ⟨V, c, o⟩ := Y.exists_sites (a := ![u j, b j]) (Fin.forall_fin_two.2 ⟨⟨_, (k j).1.2.narrow.mem⟩, _, (k j).2.1.mem⟩)
    obtain ⟨g, fix, le⟩ := Twigs.exists_perm_into (Y.countable.union (count.mono sub)) c spare
    replace o (i y) := ((o i y).perm g).mono (le.trans (Set.union_subset (Set.union_subset G.le sub) le_rfl))
    exact ⟨_, _, ⟨(k j).1.1, (k j).1.2.perm fix fun y => Class.finsetSup _ fun o _ => on j o y⟩, ⟨Y.perm_mem g (k j).2.1.mem, (k j).2.1.off.perm (fix · ∘ .inl)⟩, o 0, o 1⟩
  clear u b
  choose u b c acts ou ob using k
  generalize D + std n (m + 1) = D' at acts
  have den : Denominators (Y := fun _ => Y) l ε u := ⟨t, (c · |>.1.le), (c · |>.2.narrow), (c · |>.2.off)⟩
  obtain ⟨reg, lim⟩ := has.tendsto (fun _ => cut) ⟨acts, ε, u, t, c⟩ (by simpa using tendsto_const_nhds)
  let μ (j) : Y.ImageMeasurementData Z q D D' (b j) := ⟨S, count, acts j, ob j, G, F, long⟩
  have one (j) : Y.Acts (D - ε j • std n 1) D 1 := .one (by simpa using Divisor.smul_std_le (n := n) (c j).1.le)
  have pu (j) : Y.Acts (D - ε j • std n 1) D (u j) := .of_mem (c j).2.narrow.mem (c j).2.off
  let N (j) := relations D G (A j) (r j) fun o y => On.mono (on j o y) sub
  choose R π adic comm _ ker using fun j => (N j).exists_quot
  let Q (j) : Piece K G.sides := ⟨adic j, (G.frames D).stable.image ((comm j).mono le_top)⟩
  let φ (j) : (G.frames D).Hom (Q j) := ⟨π j, (comm j).mono le_top, fun _ => le_rfl⟩
  let υ (j) := G.hom ⟨_, _, _, (pu j).mem, (pu j).off, ou j⟩
  let ψ (j) : (G.frames (D - ε j • std n 1)).Hom (Q j) := ⟨fun a => (π j a).comp ((υ j).app a),
    fun _ _ _ _ s m => (congrArg (π j _) ((υ j).comm s m)).trans (comm j s (by simp)), fun a => (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ ((υ j).le a))⟩
  have a : Piece.Like (S := fun _ => G.sides) l (fun _ => Y.unit) (fun j => (ψ j).image) Q := by
    refine Piece.like_of_near (M := Q) _ fun a => .of_abs_le (frame_below (Y := fun _ => Y) t (tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t.const_sub 1)
      tendsto_const_nhds (c · |>.2.narrow.rank) fun _ => Y.gauss.rank_le_one _) pu a) fun j => ?_
    rw [abs_dist, dist_eq_excess_add_excess, excess_eq_zero₂.2 ((ψ j).le a), zero_add, Lin.Map.image_comp]
    exact Lin.Map.excess_image_le₄ ..
  have a' := Piece.like_of_kernels (l := l) (u := fun _ => Y.unit) ψ (fun j => G.hom ⟨_, _, _, ((acts j).mul (one j)).mem, ((acts j).mul (one j)).off, fun y => (ob j y).mul .one⟩)
    fun a => (near_kernels (D := D + hodge n a) (D' := D' + hodge n a) (E := fun j => D - ε j • std n 1 + hodge n a) h
      (big.trans fun k => by simp [hodge]) r bdd den (c · |>.2) (fun j => .of_mem (pu j).mem (pu j).off)
      fun j => .of_mem (mul_one (b j) ▸ ((acts j).mul (one j)).mem) (acts j).off).congr_left fun j => by
        simp only [ψ, υ, Lin.Map.preimage_comp, (ker j a).1, Fibre.Arrow.map, mul_one]; rfl
  have like := a.symm.trans (a'.trans (Gauge.like_mul (Y := fun _ => Y) (e := 1) (fun _ => G) t (by simpa [Frames.List.rank] using tendsto_const_nhds) acts one ob fun _ _ => .one))
  have rb := (Fibre.ImageMeasurementData.regular_iff (Y := fun _ => Y) μ).2 reg
  have same (j) : (φ j).kernel = N j := by
    have : (φ j).kernel.V = (N j).V := funext fun a => (congrArg _ (ker j a).1).trans (inf_eq_right.2 (Finset.sup_le fun _ _ => inf_le_left))
    simp only [Piece.Hom.kernel, N, relations]; congr 1
  have rk : Piece.Regular (S := fun _ => G.sides) l (fun _ => Y.unit) fun j => (φ j).kernel := fun W =>
    ((regular_frames G ((nsmul_nonneg h.nonneg _).trans big) W).add (like.regular rb W)).of_abs_le fun j =>
      (abs_of_nonneg (Piece.defect_nonneg ..)).trans_le ((φ j).defect_le W).1
  have sum := (isLittleO_const_iff Y.unit_pos.ne').1 ((Piece.number_add (F := fun _ => F) φ (fun _ => long) rk (like.regular rb)).add (like.number (F := fun _ => F) rb fun _ => long))
  have := ((((Fibre.ImageMeasurementData.tendsto_number (Y := fun _ => Y) μ reg).add lim).const_mul Y.unit).add sum).const_sub ((G.frames D).number F)
  simp only [same, zero_add, add_zero, sub_add_cancel, Fibre.ImageMeasurementData.number, mul_div_cancel₀ _ Y.unit_pos.ne'] at this rk
  exact ⟨rk, this.congr fun j => by change _ - (_ + (_ - _ - (Q j).number F + (_ - (μ j).piece.number F))) = (N j).number F; ring⟩

end SteinbergForms.Sections
