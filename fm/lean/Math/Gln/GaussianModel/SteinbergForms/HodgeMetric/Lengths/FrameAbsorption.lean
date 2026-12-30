import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.ConstantSections
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FreeSubspace
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.MinimalPolynomialRoot

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hall RankTwoForms Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (poles deg)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem)
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {K : Lin} [Tensor K] {ι m : Type} [Finite ι] [Finite m] {U : Set Site} {e : K.Map ι Unit} {X Z : K.Sub m} {N Q : K.Sub Unit} {ε : ℝ}
set_option linter.unusedSectionVars false

variable (e m) in
def push : K.Map (ι × m) m := (Lin.Map.ofMat (.pull ((), ·))).comp (e.left m)

@[simp] theorem push_apply (x) : push m e x = fun j => e (fun l => x (l, j)) () := by simp [push]

variable (e) in
abbrev pushed (X : K.Sub m) : K.Sub m := (push m e).image (X.right ι)

theorem right_mono (l : X ≤ Z) : X.right ι ≤ Z.right ι := fun _ h => mem_right.2 fun i => l (mem_right.1 h i)

theorem rk_pushed (h : N.pow ι ⊓ e.ker = Q.pow ι) (l : X ≤ N.pow m) : rk (pushed e X) = Nat.card ι * exc X (Q.pow m) := by
  rw [Lin.Map.rk_image, ← excess_right₃, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  congr 2; ext x
  refine and_congr_right fun a => ?_
  have k j := SetLike.ext_iff.1 h fun l => x (l, j)
  simp [mem_pow.1 (l (mem_right.1 a _)), funext_iff, Unique.forall_iff] at k
  simpa [funext_iff, k] using forall_comm

theorem le_pushed {c : K.Map Unit ι} (o : On U X) (q : On Uᶜ c.graph) (l : c.range ≤ N.pow ι) : (diag m (e.comp c)).image X ≤ pushed e (X ⊓ N.pow m) :=
  image_le_iff.2 fun x h => mem_preimage.2 (mem_image.2 ⟨fun p => c (fun _ => x p.2) p.1, mem_right.2 fun i => ⟨by
    simpa [diag_apply] using diag_mem (On.indep_compl o (Class.HasMap.comp (.ofMat (.pull fun _ : Unit => i)) q)) h,
      mem_pow.2 fun j => mem_pow.1 (l (mem_image.2 ⟨_, trivial, rfl⟩)) i⟩, by simp [diag_apply]⟩)

theorem exists_columns [Complete K] {k : SubField K} (rich : k.Rich) (u : U.Countable) (o : On U X) (c : k N) (q : On Uᶜ N) (e : K.Map ι Unit) (r : ℕ) :
    ∃ c : Fin r → K.Map Unit ι, (∀ l, k (c l).graph ∧ (c l).range ≤ N.pow ι ∧ On Uᶜ (c l).graph) ∧
      (Nat.card ι * rk N ≤ r → pushed e (X ⊓ N.pow m) ≤ Finset.univ.sup fun l => (diag m (e.comp (c l))).image X) := by
  by_cases l : Nat.card ι * rk N ≤ r
  swap; exact ⟨0, fun _ => ⟨Class.HasMap.zero, by simp, Class.HasMap.zero⟩, fun h => (l h).elim⟩
  have := Fintype.ofFinite ι
  obtain ⟨f, eq, h⟩ := Twigs.exists_mat_range (b := Fin r) (B := N.pow ι) rich u (Class.pow _ c) (Class.pow _ q) (by simpa using l)
  have a := Twigs.hasMap_mat fun p q => (h p q).1
  have b := Twigs.hasMap_mat fun p q => (h p q).2
  generalize Twigs.mat f = g at *
  refine ⟨fun l => g.comp (.ofMat (.of fun x j => if j = l then x () else 0)),
    fun l => ⟨a.comp (.ofMat _), by rw [← eq, Lin.Map.range, Lin.Map.image_comp]; exact g.image_mono le_top, b.comp (.ofMat _)⟩, fun _ => ?_⟩
  rw [pushed, show (X ⊓ N.pow m).right ι = (N.pow ι).tens X by ext; simp [forall_and, and_comm, forall_comm (α := m)], ← eq,
    ← RankTwoForms.Eigen.image_left_tens (On.indep_compl o b).symm .top_left]
  refine image_le_iff.2 (image_le_iff.2 fun x h => mem_preimage.2 (mem_preimage.2 ?_))
  have k (l) : diag m _ (fun j => x (l, j)) ∈ Finset.univ.sup fun l => (diag m (e.comp (g.comp (.ofMat (.of fun x j => if j = l then x () else 0))))).image X :=
    SetLike.le_def.1 (Finset.le_sup (Finset.mem_univ l)) (mem_image.2 ⟨_, (mem_tens.1 h).2 l, rfl⟩)
  convert sum_mem (t := .univ) fun l _ => k l
  ext j
  simp only [push_apply, Lin.Map.left_apply, Finset.sum_apply, diag_apply, Lin.Map.comp_apply]
  simp only [Lin.Map.ofMat_apply, Mat.of_app]
  rw [← Finset.sum_apply (), ← map_sum e, ← map_sum g]
  exact congrArg (fun x => e (g x) ()) (funext fun _ => by simp)

theorem rk_preimage_le_add_rk_ker (f : K.Map m m) (X) : rk (f.preimage X) ≤ rk X + rk f.ker := by
  linarith [f.rk_exact (f.preimage X), rk_mono (f.gc.l_u_le X), rk_mono (inf_le_right (a := f.preimage X) (b := f.ker))]

theorem excess_le_excess_image_preimage_add_rk_ker {c f : K.Map m m} (h : c.image Z ≤ Z) (k : f.image Z ≤ Z) : exc X Z ≤ exc (f.image (c.preimage X)) Z + (rk c.ker + rk f.ker) := by
  have a := (excess_mono₃ le_rfl h).trans (c.excess_image_le₄ (c.preimage X) Z)
  rw [c.image_preimage] at a
  rw [← Twigs.excess_preimage₃]
  linarith [excess_triangle₄ (c.preimage X) (f.preimage Z) Z, excess_of_ge₂ (image_le_iff.1 k), rk_preimage_le_add_rk_ker f Z, excess_triangle₄ X (c.range ⊓ X) Z, excess_inf_le₂ X c.range X,
    excess_self₃ X, excess_mono₃ (le_top (a := X)) (le_refl c.range), excess_of_ge₂ (le_top (a := c.range)), c.rk_ker_add_range, rk_top (L := K) (ι := m)]

theorem eventually_of_seq {α : Type*} {l : Filter α} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {p : ℝ → α → Prop} {t : ℕ → Set α} (m : ∀ i, t i ∈ l)
    (h : ∀ a : ℕ → α, (∀ i, a i ∈ t i) → ∃ η > 0, ∀ᶠ i in 𝒰, ∀ δ ≤ η, p δ (a i)) : ∃ η > 0, ∀ᶠ a in l, p η a := by
  by_contra! k
  obtain ⟨δ, pos, b, z⟩ := exists_null 𝒰
  choose a no mem using fun i => ((k _ (pos i)).and_eventually (m i)).exists
  obtain ⟨η, q, h⟩ := h a mem
  obtain ⟨i, h, l⟩ := (h.and ((tendsto_ultrafilterLimitMean 𝒰 δ b).eventually_le_const (z.trans_lt q))).exists
  exact no i (h _ l)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] [ValuedField K] {Y : Fibre n K} {D : Filling.Divisor n} {𝒰 : Ultrafilter ℕ} {Γ P : Type} [Group Γ] {G : DimGroup}
  [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {M : Frame K G P}

theorem Reads.diag_le {A a} (r : Reads Y A X) (h : a ∈ Y.ringOff Y.sites) (i : ∀ y, Indep (A y) (Bop.val (a y)).graph) :
    (diag m (Bop.val (Y.gauss.value a))).image X ≤ X := by
  classical
  let := Fintype.ofFinite m
  have e {P : Type} (a : P → Bop K) y : HodgeMetricFramesVote.ev (.diagonal fun _ : m => a) y = diag m (Bop.val (a y)) := by
    ext x j; rw [HodgeMetricFramesVote.ev_apply, Fintype.sum_eq_single j fun _ n => by simp [n.symm]]; simp [diag_apply]
  have := (r.image (g := .diagonal fun _ => a) fun j k => by rw [Matrix.diagonal_apply]; split; exacts [h, zero_mem _]).mono r fun y =>
    e a y ▸ image_le_iff.2 fun _ m => mem_preimage.2 (diag_mem (i y) m)
  rwa [gaussValueMap, Matrix.diagonal_map (by ext : 1; simp), e] at this

theorem Reads.stable {A a} (r : Reads Y A Q) (h : a ∈ Y.ringOff Y.sites) (i : ∀ y, Indep (Bop.val (a y)).graph (A y)) :
    (diag m (Bop.val (Y.gauss.value a))).image (Q.pow m) ≤ Q.pow m := r.pow.diag_le h fun y => (Apart _).pow (i y).symm

theorem Reads.preimage_val {A} (r : Reads Y A Q) (φ : Mapped T v) (dom : (v.field.toClass ⊓ On Y.sitesᶜ).HasMap e) (a : ∀ y, On U (A y)) (o : On Uᶜ e.graph)
    (n : On Uᶜ N) (n' : On Y.sitesᶜ N) : (φ.val.onMap e).ker ⊔ Q.pow ι ≤ (φ.val.onMap e).preimage Q ∧
      N.pow ι ⊓ (φ.val.onMap e).preimage Q ≤ N.pow ι ⊓ (φ.val.onMap e).ker ⊔ Q.pow ι := by
  have k {A Q} (r : Reads Y A Q) : Reads Y (fun y => ((φ.emb y).onMap e).preimage (A y)) ((φ.val.onMap e).preimage Q) := by
    simp only [Lin.Map.preimage, φ.val.graph_onMap dom, (φ.emb _).graph_onMap dom.1]
    exact ((r.comap _).inf (φ.reads_val dom)).map _
  have on y : (On Uᶜ).HasMap ((φ.emb y).onMap e) := by rw [Class.HasMap, (φ.emb y).graph_onMap dom.1]; exact (φ.emb y).on dom.1 o
  have eq y := Twigs.preimage_sup_pow (A := ⊥) (On.indep_compl (a y) (on y)).symm .bot_left
  simp only [bot_sup_eq, Twigs.pow_unit] at eq
  refine ⟨((k .bot).sup r.pow).mono (k r) (eq · |>.ge), ((Reads.const n').pow.inf (k r)).mono (((Reads.const n').pow.inf (k .bot)).sup r.pow) fun y => ?_⟩
  rw [eq, inf_sup_pow (On.indep_compl (a y) (Class.pow _ n)).symm (On.indep_compl (a y) ((on y).preimage (Class.bot _))).symm]
  exact inf_le_inf_right _ le_sup_left

theorem IsJet.val_ker {α} (h : IsJet v M α e) (φ : Mapped T v) (mem : M ∈ v.frames) (d : Disjoint M.sites Y.sites) (o : On Y.sitesᶜ e.graph) :
    M.space.pow ι ⊓ (φ.val.onMap e).ker = (φ.val (M.K v.pt α)).pow ι := by
  have a : (v.field.toClass ⊓ On Y.sitesᶜ).HasMap e := ⟨h.field, o⟩
  have b : (v.field.toClass ⊓ On Y.sitesᶜ) M.space := ⟨v.const_le (v.const_space mem), On.compl M.on_space d.symm⟩
  rw [← φ.val.map_pow ⟨v.field_K mem α, On.compl (M.on_K ..) d.symm⟩, ← h.ker, φ.val.map_inf (Class.pow _ b) (a.preimage (Class.bot _)), φ.val.map_pow b,
    φ.val.map_preimage a (Class.bot _), φ.val.map_bot, φ.val_const (v.const_space mem) b.2]

theorem exists_hall_val (φ : Mapped T v) (mem : M ∈ v.frames) (u : U.Countable) (sub : Y.sites ⊆ U) (apart : Disjoint M.sites U) (o : On Y.sites X) (α) {r}
    (lo : 0 ≤ r) (hi : r ≤ rk M.space) (e : 0 < ε) : ∃ C ≤ M.space, v.const C ∧ On Uᶜ C ∧ rk C = r ∧ ∃ Z ≤ X, On Y.sites Z ∧
      r * exc X Z + exc (Z ⊓ M.space.pow m) ((φ.val (M.K v.pt α)).pow m) ≤ exc (X ⊓ C.pow m) ((φ.val (M.K v.pt α)).pow m) + ε := by
  obtain ⟨δ, e, small⟩ := exists_pos_mul_lt e (rk X + Nat.card m)
  have s := M.countable
  obtain ⟨σ, d, fix⟩ := exists_exchange s u
  obtain ⟨A, a, off, p, near⟩ := swaps_baseConstants v.rich.swaps σ U u (fun x _ => fix x (by grind))
    ((old v.const).perm_mem σ⁻¹ (Class.prod _ (le_baseConstantPart (v.const_space mem)) (v.field_le_overfield_const (v.field_K mem α)))) δ e
  obtain ⟨τ, same⟩ := exists_emb p
  obtain ⟨T, l, c, oA⟩ := On.exists_countable off
  simp only [same, perm_perm_inv, Lax.map_prod, dist_prod] at near
  obtain ⟨Q, C, P, g, rC, -, dQ, hall, turned⟩ := exists_isHall_of_turn (T := T \ M.sites ∪ σ ⁻¹' M.sites) (N' := perm σ⁻¹ M.space) (ε := δ) v.rich s
    ((c.mono Set.sdiff_subset).union (s.preimage σ.injective)) (by venn d) u (le_baseConstantPart a) p (On.mono oA (by venn)) (v.const_space mem) M.on_space
    (On.inr (on_perm.1 (by simpa using M.on_space))) (by rw [same, dist_comm]; exact near.trans_le' (le_add_of_nonneg_right (by positivity))) lo hi
  have dom : (v.field.toClass ⊓ On Y.sitesᶜ) (M.K v.pt α) := ⟨v.field_K mem α, On.mono (M.on_K ..) (by venn sub apart)⟩
  have on : On (σ ⁻¹' M.sites) (perm σ⁻¹ (M.K v.pt α)) := on_perm.1 (by simpa using M.on_K ..)
  have dom' : (v.field.toClass ⊓ On Y.sitesᶜ) (perm σ⁻¹ (M.K v.pt α)) := ⟨v.field.perm_mem _ dom.1, On.mono on (by venn sub d)⟩
  generalize perm σ⁻¹ (M.K v.pt α) = J at *
  refine ⟨C, hall.le, g, On.mono hall.on_sites (by venn d l dQ apart), rC, _, hallSub_le (S := M.sites) (N := M.space) (r := r) (J := (φ.val (M.K v.pt α)).pow m),
    hallSub_on M.on_space o (Class.pow _ (Set.union_comm .. ▸ φ.on_val dom (M.on_K ..))), ?_⟩
  have k := hall.near (On.mono o (by venn sub d l dQ apart)) (turned (Class.pow _ (On.mono (φ.on_val dom' on) (by venn sub d dQ apart)))) ((φ.val (M.K v.pt α)).pow m)
  have close : dist (φ.val (M.K v.pt α)) (τ (φ.val J)) ≤ δ := by
    have b : (v.field.toClass ⊓ On Y.sitesᶜ) (packAlong Unit A) := Class.packAlong _ ⟨v.const_le a, On.mono off (by simpa)⟩
    have : τ (φ.val J) = φ.val (τ J) := by
      simp (disch := in_class) [← same, turn, pack, φ.val_const (Class.packAlong _ a) b.2]
    rw [this, φ.val.dist_eq dom (by rw [← same, turn, pack]; in_class)]
    exact (dist_comm ..).trans_le ((le_add_of_nonneg_left dist_nonneg).trans near.le)
  grw [same, Lax.map_pow, dist_pow, close, rC, hallRank, ← excess_of_ge₂ hallSub_le] at k
  linarith

theorem exists_testData_disjoint_sites (s) (u : U.Countable) (d : Disjoint M.sites (Y.sites ∪ U)) : ∃ p : Probe Y 𝒰, p.set = s ∧ U ⊆ Set.range p.z ∧ Disjoint M.sites (.range p.z) := by
  obtain ⟨z, l⟩ := exists_frame (Y.countable.union u)
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint (Y.countable.union u) (Set.countable_range z) M.countable d
  have k : Y.sites ∪ U ⊆ .range (g • z) := fun x m => (l m).imp fun _ e => (congrArg g e).trans (fix x m)
  exact ⟨⟨s, g • z, fun _ m => k (.inl m)⟩, rfl, fun _ m => k (.inr m), by rwa [← Set.range_comp] at d⟩

variable [Unbounded (𝒰 : Filter ℕ)] [V.Generating] {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {φ : Mapped T v} {h : v.IsForms 𝒰 𝒜} {erg : T.Ergodic}
  {Φ : Width →L[ℝ] Width} (pull : Pulls φ h erg Φ) (s : Finset (Filling.Divisor n)) (ample : D.Ample) (mem : M ∈ v.frames)
include pull ample mem

theorem Pulls.eventually_small (d : Disjoint M.sites Y.sites) (pos : 0 < ε) : ∀ᶠ α : Cell G in G.thin, ∃ Z ≤ (probe Y s D).range, On Y.sites Z ∧
    exc (probe Y s D).range Z ≤ ε ∧
      exc (Z ⊓ M.space.pow _) ((φ.val (M.K v.pt α)).pow _) ≤ (rk (probe Y s (D + poles n (Φ M.width))).range + ε) * (M.unit * α.area) := by
  obtain ⟨p, rfl, -, d⟩ := exists_testData_disjoint_sites (Y := Y) (M := M) (𝒰 := 𝒰) s Set.countable_empty (by simpa)
  obtain ⟨t, thin, jets⟩ := pull.exists_jets p ample mem d
  have size : rk (p.frame (D + poles n (Φ M.width))) = _ := rk_ultralimit_eq tendsto_const_nhds
  have nn := rk_nonneg (probe Y p.set (D + poles n (Φ M.width))).range
  generalize rk (probe Y p.set (D + poles n (Φ M.width))).range = R at *
  obtain ⟨r, large⟩ := exists_nat_ge ((R + ε) / ε)
  have r₀ : (0 : ℝ) < r := large.trans_lt' (by positivity)
  have small := ((Cell.tendsto_area_thin (G := G) |>.const_mul M.unit).const_mul (r : ℝ)).eventually_le_const (u := rk M.space) (by simpa using M.rk_pos)
  refine (fun {p : Prop} (h : ∃ η > (0 : ℝ), p) => h.choose_spec.2) ?_
  refine eventually_of_seq (𝒰 := 𝒰) (fun i => inter_mem (thin i) (small.and Cell.thin_ne_zero)) fun α k => ⟨1, one_pos, ?_⟩
  have area i := mul_pos M.unit_pos (Cell.area_pos.2 (k i).2.2)
  choose C le const off rC Z sub on hall using fun i => exists_hall_val φ mem (Set.countable_range _) p.le d (on_probed Y p.set D) (α i)
    (mul_pos r₀ (area i)).le (k i).2.1 (mul_pos (half_pos pos) (area i))
  obtain ⟨k, e, lim, jet, o, q, u, a, onto⟩ := jets α (k · |>.1)
  choose c good span using fun i => exists_columns v.rich (Set.countable_range _) (On.mono (on_probed Y p.set D) p.le) (const i) (off i) (φ.val.onMap (e i)) (r + 1)
  have t := tendsto_rk_ultralimit (𝒰 := 𝒰) (X := fun i => Finset.univ.sup fun l => (diag _ ((φ.val.onMap (e i)).comp (c i l))).image (probe Y p.set D).range)
  replace t := t.eventually_lt (lim.const_mul (R + ε / 2)) (lt_of_le_of_lt (b := R) (by
    rw [← size, ← onto, p.rk_image u _ a, ultralimit_finsetSup]
    exact rk_mono (Finset.sup_le fun l _ => le_iSup_of_le ⟨(c · l), fun i => ⟨(good i l).1, (good i l).2.1.trans (pow_mono (le i))⟩, fun i => (good i l).2.2⟩ le_rfl))
    (by linarith))
  filter_upwards [t, (lim.const_mul (r : ℝ)).eventually_le_const (u := (r : ℝ) + 1) (by simp)] with i t few _ _
  replace span := span i (by simp [rC]; linarith)
  grw [← span, rk_pushed ((jet i).val_ker φ mem (d.mono_right p.le) (On.mono (o i) (Set.compl_subset_compl.2 p.le)))
    (inf_le_of_right_le (pow_mono (le i))), Nat.card_fin, mul_left_comm] at t
  replace t := lt_of_mul_lt_mul_left t (by positivity)
  have x := exc_nonneg (Z i ⊓ M.space.pow _) ((φ.val (M.K v.pt (α i))).pow _)
  have y := mul_nonneg (mul_pos r₀ (area i)).le (exc_nonneg (probe Y p.set D).range (Z i))
  refine ⟨Z i, sub i, on i, le_of_mul_le_mul_left ?_ (mul_pos r₀ (area i)), by linarith [hall i]⟩
  linarith [hall i, mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).1 large) (area i).le]

variable (Y U) in
structure Merges (N Q : K.Sub Unit) (ε : ℝ) (Δ : K.Sub (ι × m ⊕ m)) : Prop where
  off : On Uᶜ Δ
  rk_le : ∀ {X}, X ≤ N.pow m → rk (Δ.relImage (X.right ι)) ≤ Nat.card ι * exc X (Q.pow m) + ε
  excessSub : ∀ {X Z}, X ≤ Z → Z ≤ N.pow m →
    exc (Δ.relImage (Z.right ι)) (Δ.relImage (X.right ι)) ≤ Nat.card ι * exc Z (Q.pow m) - Nat.card ι * exc X (Q.pow m)
  exc_le {A B} : Reads Y A B → (∀ y, On U (A y)) → exc (Δ.relImage (((Q ⊔ B).pow m).right ι)) (B.pow m) ≤ ε
  stable {a} : a ∈ Y.ringOff Y.sites → (∀ y, (a y).On U) → ∀ {x z}, Δ.Rel x z → Δ.Rel (diag _ (Bop.val (Y.gauss.value a)) x) (diag _ (Bop.val (Y.gauss.value a)) z)
  le_exc {A B} : Reads Y A B → (∀ y, On U (A y)) → ∀ {X}, X ≤ N.pow m → Nat.card ι * exc X ((Q ⊔ B).pow m) ≤ exc (Δ.relImage (X.right ι)) (B.pow m) + 2 * ε

theorem Pulls.eventually_merges (cU : U.Countable) (d : Disjoint M.sites (Y.sites ∪ U)) (d' : Disjoint Y.sites U) (pos : 0 < ε) : ∃ η > 0, ∀ᶠ α : Cell G in G.thin,
    ∃ (k : ℕ) (Δ : K.Sub (Fin k × _ ⊕ _)), dist (k * (M.unit * α.area)) 1 < ε ∧
      Merges U Y M.space (φ.val (M.K v.pt α)) ε Δ ∧ ∀ Z, On Y.sites Z → exc (probe Y s D).range Z ≤ η →
        exc (probe Y s (D + poles n (Φ M.width))).range (Δ.relImage ((Z ⊓ M.space.pow _).right _)) ≤ ε := by
  obtain ⟨p, rfl, sub, d⟩ := exists_testData_disjoint_sites (𝒰 := 𝒰) s cU d
  obtain ⟨t, thin, jets⟩ := pull.exists_jets p ample mem d
  refine eventually_of_seq (𝒰 := 𝒰) thin fun α k => ?_
  obtain ⟨k, e, lim, jet, o, q, uq, a, onto⟩ := jets α k
  obtain ⟨c, f, ac, af, u, eq⟩ := p.denom q a
  obtain ⟨t, near⟩ := (Metric.tendsto_nhds.1 (((p.act q).continuous_image.tendsto' _ _ onto).comp (tendsto_finsetSup _)) _ (half_pos pos)).exists
  replace near := (excess_le_dist₂ ..).trans_lt ((dist_comm ..).trans_lt near)
  have back X : (p.act q).image (ulim 𝒰 X) = ulim 𝒰 fun i => (p.op (f i)).image ((p.op (c i)).preimage (X i)) := by
    rw [← image_ultralimitMap, ← Probe.lim, ← p.act_lim eq a ac af, Lin.Map.mul_eq_comp, Lin.Map.image_comp,
      show (ulim 𝒰 fun i => (p.op (c i)).preimage (X i)) = (p.lim c).preimage (ulim 𝒰 X) by
        simp only [Lin.Map.preimage, Probe.lim, ultralimitMap, Lin.Map.graph_ofGraph, ultralimit_relPreimage],
      Lin.Map.image_preimage, (p.lim c).surjective_iff.1 (Lin.Map.isUnit_iff.1 (p.isUnit_lim u ac)).2, top_inf_eq]
  rw [Function.comp, ← ultralimit_finsetSup, back] at near
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos pos) t.card
  have null {c} (u : IsUnit (Frac.of 𝒰 c)) (a : Laurent.Apart c p.z) : ∀ᶠ i in 𝒰, rk (p.op (c i)).ker ≤ ε :=
    ((((Frac.tendsto_rank 𝒰 c).const_sub 1).const_mul (Nat.card (Index Y p.set) : ℝ)).eventually_le_const (u := ε) (by simpa [norm_unit u])).mono fun i _ => by
      linarith [(p.op (c i)).rk_ker_add_range, p.rk_op (p.mem a i)]
  refine ⟨η, q, ?_⟩
  filter_upwards [(tendsto_exc_ultralimit ..).eventually_lt_const near, Metric.tendsto_nhds.1 lim ε pos, null u ac, null (eq ▸ uq.mul u) af] with i near size ker ker' δ l
  have off := Set.compl_subset_compl.2 p.le
  have dom : (v.field.toClass ⊓ On Y.sitesᶜ).HasMap (e i) := ⟨(jet i).field, On.mono (o i) off⟩
  have img X : ((p.op (f i)).graph.relComp ((p.op (c i)).graph.relSymm.relComp (push _ (φ.val.onMap (e i))).graph)).relImage (Lin.Sub.right _ X) =
      (p.op (f i)).image ((p.op (c i)).preimage (pushed (φ.val.onMap (e i)) X)) := by simp only [relImage_relComp, relImage_relSymm]; rfl
  have stable {A B} (r : Reads Y A B) (on : ∀ y, On U (A y)) {c : ℕ → Y.ring} (a : Laurent.Apart c p.z) : (p.op (c i)).image (B.pow _) ≤ B.pow _ :=
    r.stable (p.mem a i) fun y => (On.indep_compl (On.mono (on y) sub) (p.off a i y)).symm
  have kernel := (jet i).val_ker φ mem (d.mono_right p.le) dom.2
  refine ⟨k i, _, size, ⟨?_, fun l => (congrArg rk (img _)).trans_le ?_, fun l k => ?_, fun {A B} r on => ?_, fun {b} mb on x z rel => ?_, fun {A B} r on X l => ?_⟩, fun Z on le => ?_⟩
  · have on {c : ℕ → Y.ring} (a : Laurent.Apart c p.z) : On Uᶜ (p.op (c i)).graph := Reduction.ValuationRanks.Valuations.hasMap_diag
      (On.mono ((FilledFibreForms.Rep.jets Y.gauss 0).on (a := ⟨_, p.mem a i⟩) (p.off a i)) (by venn d' sub))
    refine Class.relComp _ (on af) (Class.relComp _ (Class.relSymm _ (on ac)) (Class.HasMap.comp (.ofMat _) (.left ?_)))
    rw [Class.HasMap, φ.val.graph_onMap dom]
    exact On.mono (φ.on_val dom (o i)) (by venn d' sub)
  · grw [Lin.Map.rk_image_le, rk_preimage_le_add_rk_ker, ker, rk_pushed kernel l]
  · grw [img, img, Lin.Map.excess_image_le₄, Lin.Map.excess_preimage_le₄, excess_of_ge₂ (Lin.Map.image_mono _ (right_mono l)), rk_pushed kernel k, rk_pushed kernel (l.trans k)]
  · have le : (φ.val.onMap (e i)).image ((φ.val (M.K v.pt (α i)) ⊔ B).pow _) ≤ B := by
      have := r.preimage_val φ (N := ⊤) dom (fun y => On.mono (on y) sub) (o i) (Class.top _) (Class.top _)
      grw [image_le_iff, pow_sup, ← kernel, inf_le_right, this.1]
    replace le : pushed (φ.val.onMap (e i)) ((φ.val (M.K v.pt (α i)) ⊔ B).pow (Index Y p.set)) ≤ B.pow _ := image_le_iff.2 fun x m =>
      mem_preimage.2 (mem_pow.2 fun j => le (mem_image.2 ⟨fun l => x (l, j), mem_pow.2 fun l => mem_pow.1 (mem_right.1 m l) j, by simp⟩))
    grw [img, excess_mono₃ (Lin.Map.image_mono _ (Lin.Map.preimage_mono _ le)) (stable r on af), Lin.Map.excess_image_le₄, excess_of_ge₂ (image_le_iff.1 (stable r on ac)),
      rk_preimage_le_add_rk_ker, ker, add_sub_cancel_left]
  · have comm {c : ℕ → Y.ring} (a : Laurent.Apart c p.z) w : p.op (c i) (diag _ (Bop.val (Y.gauss.value b)) w) = diag _ (Bop.val (Y.gauss.value b)) (p.op (c i) w) := by
      simp only [← Lin.Map.mul_apply, ← map_mul, ← Y.gauss.value_mul (c i).2.choose_spec mb.1.choose_spec (p.mem a i).2 mb.2,
        ← Y.gauss.value_mul mb.1.choose_spec (c i).2.choose_spec mb.2 (p.mem a i).2]
      rw [show b * c i = c i * b from funext fun y => ((on y).mono sub).commute (p.off a i y) disjoint_compl_right]
    simp only [rel_relComp, rel_relSymm, Lin.Map.rel_graph, exists_eq_left'] at rel ⊢
    obtain ⟨w, h, rfl⟩ := rel
    refine ⟨_, (comm ac w).trans (funext fun j => ?_), comm af w⟩
    have := (φ.reads_val dom).diag_le mb fun y => (On.indep_compl (On.mono (on y) sub) ((φ.emb y).on dom.1 (o i))).symm
    rw [← φ.val.graph_onMap dom] at this
    simpa [h, diag_apply] using (congrFun (Lin.Map.mem_graph.1 (this (mem_image.2 ⟨_, (Lin.Map.rel_graph (x := fun l => x (l, j))).2 rfl, rfl⟩))) ()).symm
  · have le := (r.preimage_val φ dom (fun y => On.mono (on y) sub) (o i) (On.compl M.on_space d.symm) (On.mono (On.compl M.on_space d.symm) off)).2
    rw [kernel, ← pow_sup] at le
    replace le : exc (X.right (Fin (k i))) (((φ.val (M.K v.pt (α i)) ⊔ B).pow _).right _) ≤ exc (pushed (φ.val.onMap (e i)) X) (B.pow _) :=
      (excess_le_of_inf fun x ⟨a, b⟩ => mem_right.2 fun t => mem_pow.2 fun j => mem_pow.1 (le (x := fun t => x (t, j))
        ⟨mem_pow.2 fun t => mem_pow.1 (l (mem_right.1 a t)) j, mem_preimage.2 (by simpa using mem_pow.1 (mem_preimage.1 b) j)⟩) t).trans_eq (Twigs.excess_preimage₃ ..)
    grw [← excess_right₃, le, img, excess_le_excess_image_preimage_add_rk_ker (stable r on ac) (stable r on af), ker, ker', two_mul]
  rw [img]
  have b := exc_finsetSup_le_sum t (fun c => (diag _ ((φ.val.onMap (e i)).comp (c.1 i))).image (probe Y p.set D).range) fun c => (diag _ ((φ.val.onMap (e i)).comp (c.1 i))).image Z
  grw [Finset.sum_le_sum fun c _ => (Lin.Map.excess_image_le₄ ..).trans (le.trans l), Finset.sum_const, nsmul_eq_mul, small,
    ← excess_mono₃ le_rfl (Finset.sup_le fun c _ => le_pushed on (On.mono (c.2.2 i) off) (c.2.1 i).2), ← (p.op (c i)).excess_preimage_le₄, ← (p.op (f i)).excess_image_le₄] at b
  exact (excess_triangle₄ ..).trans ((add_le_add near.le b.le).trans (add_halves ε).le)

end SteinbergForms.Cover.Lengths
