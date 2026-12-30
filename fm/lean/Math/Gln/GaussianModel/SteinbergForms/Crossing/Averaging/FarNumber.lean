import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.ConjugateMean

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms Filter Topology Finset
open SteinbergRankThree (Bop)
open Divisor (std deg)

variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {D E F : Divisor n}

namespace Fibre
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {A : Y.Pt → K.Sub Unit} {u b : Y.Pt → Bop K} {ε δ : ℝ} {R T : Set Site}

theorem CutsOut.weaken (h : Y.CutsOut A ε u b) (l : ε ≤ δ) : Y.CutsOut A δ u b :=
  ⟨⟨Y.forms_mono (smul_le_smul_of_nonneg_right l (by rw [Divisor.std_apply]; exact sum_nonneg (by simp))) h.narrow.mem, by linarith [h.narrow.rank]⟩, h.off, h.near.trans l⟩

theorem cutsOut_one : Y.CutsOut A 1 0 0 := ⟨⟨zero_mem _, by simp [Frames.List.rank]⟩, .zero, by simp [show ∀ X : K.Sub Unit, (0 : K.Map Unit Unit).preimage X = ⊤ from fun _ => by ext; simp]⟩

theorem CutsOut.exists_on (h : Y.CutsOut A ε u b) (p : Y.Acts D E b) (r : R.Countable) (t : T.Countable) (d : Disjoint T R) (le : Y.sites ⊆ R) (o : ∀ y, On R (A y)) :
    ∃ S c, S.Countable ∧ Disjoint T S ∧ Y.Acts D E c ∧ ∀ U, R ∪ S ⊆ U → Y.CutsOn U A ε c := by
  obtain ⟨S, s, on⟩ := Y.exists_sites (a := (cond · u b)) (Bool.rec ⟨_, p.mem⟩ ⟨_, h.narrow.mem⟩)
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint r s t d
  refine ⟨_, g • b, s.image g, d, ⟨Y.perm_mem g p.mem, p.off.perm (fix · <| le ·)⟩, fun U l => ⟨g • u, ⟨⟨Y.perm_mem g h.narrow.mem, ?_⟩, h.off.perm (fix · <| le ·), ?_⟩, fun y =>
    have l := Set.union_subset_iff.1 l; ⟨(Bop.On.perm (on false y) g).mono l.2, (Bop.On.perm (on true y) g).mono l.2, On.mono (o y) l.1⟩⟩⟩
  · simpa [Frames.List.rank] using h.narrow.rank
  · refine le_of_eq_of_le (congrArg _ (funext fun y => .trans ?_ ((perm g).dist_eq ..))) h.near
    simp [(on_iff r).1 (o y) g fix, -Emb.dist_eq]

variable (Y) (Z : Y.Pt → Bool) (q D E A)

theorem exists_far : ∃ x, ∀ ε > 0, (∃ u b, Y.Acts D E b ∧ Y.CutsOut A ε u b) →
    ∃ u b, Y.Acts D E b ∧ Y.CutsOut A ε u b ∧ (|Y.number Z q D E b| ≤ D.most q → |Y.number Z q D E b - x| ≤ ε) := by
  let s (ε) := {b | ∃ u, Y.Acts D E b ∧ Y.CutsOut A ε u b}
  have : (⨅ ε : {ε // (s ε).Nonempty}, 𝓟 (s ε)).NeBot := iInf_neBot_of_directed
    (Monotone.directed_ge fun _ _ l => principal_mono.2 fun _ => .imp fun _ => .imp_right (·.weaken l)) fun ε => principal_neBot_iff.2 ε.2
  obtain ⟨𝒰, le⟩ := exists_ultrafilter_le (⨅ ε : {ε // (s ε).Nonempty}, 𝓟 (s ε))
  obtain ⟨x, h⟩ : ∃ x, ∀ ε > 0, ∀ᶠ b in 𝒰, |Y.number Z q D E b| ≤ D.most q → |Y.number Z q D E b - x| ≤ ε := by
    obtain h | h := 𝒰.em fun b => |Y.number Z q D E b| ≤ D.most q
    · obtain ⟨x, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map (Y.number Z q D E)) (h.mono fun _ => abs_le.1)
      exact ⟨x, fun ε p => (Tendsto.eventually_mem (f := Y.number Z q D E) t (Metric.closedBall_mem_nhds x p)).mono fun _ m _ => m⟩
    · exact ⟨0, fun _ _ => h.mono fun _ a b => (a b).elim⟩
  exact ⟨x, fun ε p ⟨u, b, k⟩ => let ⟨b, x, u, k⟩ := ((h ε p).and (le (mem_iInf_of_mem ⟨ε, b, u, k⟩ (mem_principal_self _)))).exists; ⟨u, b, k.1, k.2, x⟩⟩

def far : ℝ := (Y.exists_far q D E A Z).choose

end Fibre

section
variable {Λ Λ' : Type} {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} {Z : ∀ j, (Y j).Pt → Bool}
  {A B : ∀ j, (Y j).Pt → (K j).Sub Unit} {b : ∀ j, (Y j).Pt → Bop (K j)}

variable (q D E l Y Z A) in
structure Presented : Prop where
  cut (j) : (Y j).HasCut (Z j) q
  out : ∃ b, Presents l Y A D E b ∧ ∀ W, Tendsto (fun j => (Y j).defect (Z j) q D E (b j) W) l (𝓝 0)

theorem Presented.comp (h : Presented q D E l Y Z A) {f : Λ' → Λ} {l'} (t : Tendsto f l' l) : Presented q D E l' (Y <| f ·) (Z <| f ·) (A <| f ·) :=
  let ⟨_, ⟨p, _, _, e, c⟩, r⟩ := h.out; ⟨fun _ => h.cut _, _, ⟨fun _ => p _, _, _, e.comp t, fun _ => c _⟩, fun W => (r W).comp t⟩

variable [∀ j, HasRationals (K j)]

theorem Split.presented [GaussianFoundations.Unbounded l] {ι : Type} [Fintype ι] {A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit} {m} (h : Split l Y A m) (cut : ∀ j, (Y j).HasCut (Z j) q)
    (big : n ^ 3 • m ≤ deg D) : Presented q D (D + std n (m + 1)) l Y Z (Sections.total A) := ⟨cut, (h.exists_presents D).imp fun _ p => ⟨p, h.tendsto_defect cut big p⟩⟩

namespace Presented
variable (h : Presented q D E l Y Z A)
include h

theorem tendsto (p : Presents l Y B D F b) (near : Tendsto (fun j => (Y j).gauss.mean fun y => dist (B j y) (A j y)) l (𝓝 0) := by simp [tendsto_const_nhds]) :
    (∀ W, Tendsto (fun j => (Y j).defect (Z j) q D F (b j) W) l (𝓝 0)) ∧ Tendsto (fun j => (Y j).number (Z j) q D F (b j) - (Y j).far q D E (A j) (Z j)) l (𝓝 0) := by
  obtain ⟨a, k, reg⟩ := h.out
  obtain ⟨ε, u, t, out⟩ := k.cuts
  choose v c acts out' close using fun j => ((Y j).exists_far q D E (A j) (Z j)).choose_spec _ (out j).1 ⟨_, _, k.acts j, (out j).2⟩
  have best : Presents l Y A D E c := ⟨acts, ε, v, t, fun j => ⟨(out j).1, out' j⟩⟩
  replace reg := (best.tendsto_number h.cut k (by simp [tendsto_const_nhds]) reg).1
  exact (p.tendsto_number h.cut best near reg).imp_right fun x => by
    simpa [Fibre.far] using x.add (squeeze_zero_norm' ((eventually_abs_number_le h.cut acts reg).mono fun j l => (Real.norm_eq_abs _).trans_le (close j l)) t)

theorem tendsto_far {x} (k : HasNumber l Y Z q A D x) : Tendsto (fun j => (Y j).far q D E (A j) (Z j)) l (𝓝 x) := by
  obtain ⟨_, _, p, -, t⟩ := k; simpa using t.sub (h.tendsto p).2

theorem hasNumber {x} (t : Tendsto (fun j => (Y j).far q D E (A j) (Z j)) l (𝓝 x)) : HasNumber l Y Z q A D x :=
  let ⟨_, p, r⟩ := h.out; ⟨_, _, p, r, by simpa using (h.tendsto p).2.add t⟩

theorem near (k : Presented q D F l Y Z B) (t : Tendsto (fun j => (Y j).gauss.mean fun y => dist (B j y) (A j y)) l (𝓝 0)) :
    Tendsto (fun j => (Y j).far q D F (B j) (Z j) - (Y j).far q D E (A j) (Z j)) l (𝓝 0) := by
  obtain ⟨_, p, -⟩ := k.out; simpa using (h.tendsto p t).2.sub (k.tendsto p).2

theorem bounded : ∀ᶠ j in l, |(Y j).far q D E (A j) (Z j)| ≤ D.most q + 1 := by
  obtain ⟨_, p, r⟩ := h.out
  filter_upwards [eventually_abs_number_le h.cut p.acts r, (h.tendsto p).2.abs.eventually_le_const (u := 1) (by simp)] with j a b using by grind

end Presented

theorem Presented.of_near (h : Presented q D E l Y Z A) (t : Tendsto (fun j => (Y j).gauss.mean fun y => dist (B j y) (A j y)) l (𝓝 0)) : Presented q D E l Y Z B := by
  obtain ⟨b, ⟨acts, ε, u, e, out⟩, -⟩ := h.out
  suffices p : Presents l Y B D E b from ⟨h.cut, b, p, (h.tendsto p t).1⟩
  refine ⟨acts, _, u, add_zero (0 : ℝ) ▸ t.add e, fun j => ?_⟩
  have z := (Y j).gauss.mean.nonneg (f := fun y => dist (B j y) (A j y)) fun _ => dist_nonneg
  refine ⟨add_pos_of_nonneg_of_pos z (out j).1, ((out j).2.weaken (le_add_of_nonneg_left z)).narrow, (out j).2.off, ?_⟩
  grw [← (out j).2.near, ← Weight.map_add]; gcongr with y
  exact (dist_triangle ..).trans (add_le_add (Annulus.dist_preimage_le ..) le_rfl)

theorem eventually_of_choices {X : Type} [Nonempty X] {P : Λ × X → Prop} (h : ∀ x : Λ → X, ∀ᶠ j in l, P (j, x j)) : ∀ᶠ j in l.comap Prod.fst, P j := by
  have this (j) : ∃ x, P (j, x) → ∀ y, P (j, y) := (em (∀ y, P (j, y))).elim (fun h => ⟨Classical.ofNonempty, fun _ => h⟩) fun h => (not_forall.1 h).imp fun _ n k => (n k).elim
  choose x k using this
  exact eventually_comap.2 ((h x).mono fun j p ⟨_, y⟩ e => by subst e; exact k _ p y)

theorem Presented.of_choices [u : GaussianFoundations.Unbounded l] {X : Type} [Nonempty X] {K : X → Lin} [∀ x, Tensor (K x)] [∀ x, ValuedField (K x)] [∀ x, HasRationals (K x)]
    {Y : ∀ x, Fibre n (K x)} {Z : ∀ x, (Y x).Pt → Bool} {A : Λ → ∀ x, (Y x).Pt → (K x).Sub Unit}
    (h : ∀ x : Λ → X, Presented q D E l (Y <| x ·) (Z <| x ·) fun j => A j (x j)) : Presented q D E (l.comap Prod.fst) (Y ·.2) (Z ·.2) fun j : Λ × X => A j.1 j.2 := by
  obtain ⟨N, big⟩ := u
  let s (j : Λ × X) := {ε | 0 < ε ∧ ∃ u b, (Y j.2).Acts D E b ∧ (Y j.2).CutsOut (A j.1 j.2) ε u b}
  choose ε m lt using fun j => Real.lt_sInf_add_pos (s := s j) ⟨1, one_pos, 0, 0, .zero, Fibre.cutsOut_one⟩ (Nat.one_div_pos_of_nat (n := N j.1))
  choose pos u b acts out using m
  have t (x : Λ → X) : Tendsto (fun j => ε (j, x j)) l (𝓝 0) := let ⟨_, ⟨p, _, _, t, k⟩, _⟩ := (h x).out
    squeeze_zero (fun _ => (pos _).le) (fun j => (lt _).le.trans (add_le_add (csInf_le ⟨0, fun _ m => m.1.le⟩ ⟨(k j).1, _, _, p j, (k j).2⟩) le_rfl))
      (by simpa using t.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp big))
  exact ⟨fun j => (h fun _ => j.2).cut j.1, b, ⟨acts, ε, u, fun _ m => eventually_of_choices (t · m), fun j => ⟨pos j, out j⟩⟩, fun W _ m =>
    eventually_of_choices fun x => ((h x).tendsto (b := fun j => b (j, x j)) ⟨fun j => acts (j, x j), _, _, t x, fun j => ⟨pos _, out (j, x j)⟩⟩).1 W m⟩

theorem Presented.uniform {X : Type} {A : ∀ j, X → (Y j).Pt → (K j).Sub Unit} (h : Presented q D E (l.comap Prod.fst) (Y ·.1) (Z ·.1) fun j : Λ × X => A j.1 j.2) {ε} (p : 0 < ε) :
    ∃ δ > 0, ∀ᶠ j in l, ∀ x z, (∀ y, dist (A j x y) (A j z y) ≤ δ) → |(Y j).far q D E (A j x) (Z j) - (Y j).far q D E (A j z) (Z j)| ≤ ε := by
  let f (j : Λ × X × X) := (j.1, (Y j.1).gauss.mean fun y => dist (A j.1 j.2.1 y) (A j.1 j.2.2 y))
  have t : Tendsto f ((l ×ˢ 𝓝 0).comap f) _ := tendsto_comap
  have := ((h.comp (f := fun j : Λ × X × X => (j.1, j.2.2)) (tendsto_comap_iff.2 t.fst)).near
    (h.comp (f := fun j : Λ × X × X => (j.1, j.2.1)) (tendsto_comap_iff.2 t.fst)) t.snd).abs.eventually_le_const (u := ε) (by simpa)
  obtain ⟨⟨s, δ⟩, ⟨m, p⟩, k⟩ := ((l.basis_sets.prod Metric.nhds_basis_closedBall).comap f).eventually_iff.1 this
  refine ⟨δ, p, mem_of_superset m fun j m x z d => @k (j, x, z) ⟨m, ?_⟩⟩
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (Weight.nonneg _ fun _ => dist_nonneg)]
  exact (Weight.mono _ d).trans (by simp)

end

theorem Annulus.Meets.weaken {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y} {A ε δ} (h : 𝒜.Meets A ε) (l : ε ≤ δ) :
    𝒜.Meets A δ := by unfold Meets at h ⊢; grw [← l]; exact h

variable {Λ X : Type} [Nonempty X] {l : Filter Λ} {K : Λ → Fin 2 → Lin} [∀ j i, Tensor (K j i)] [∀ j i, ValuedField (K j i)] [∀ j i, HasRationals (K j i)]
  {Y : ∀ j i, Fibre n (K j i)} {𝒜 : ∀ j, Annulus (Y j)} {Z : ∀ j i, (Y j i).Pt → Bool} {A : ∀ j i, X → (Y j i).Pt → (K j i).Sub Unit} {R : Λ → Set Site}

theorem Annulus.tendsto_far {d} (stokes : ∀ j, (𝒜 j).DeepStokes) (rich : ∀ j, (𝒜 j).Rich) (cuts : ∀ j, (𝒜 j).Cuts (Z j) q)
    (tame : ∀ i, Presented q (std n d) E (l.comap Prod.fst) (Y ·.1 i) (Z ·.1 i) fun j : Λ × X => A j.1 i j.2) (r : ∀ j, (R j).Countable) (le : ∀ j i, (Y j i).sites ⊆ R j)
    (on : ∀ j i x y, On (R j) (A j i x y)) {η : Λ → ℝ} (small : Tendsto η l (𝓝 0)) (one : ∀ j, η j ≤ 1) :
    ∀ {α : Λ → Type} [∀ j, Fintype (α j)] {Q : ∀ j i, Partition (K j i) (α j)} {x : ∀ j, α j → X},
    (∀ j i k, On (R j)ᶜ (Q j i k)) → (∀ j, (𝒜 j).Meets (fun i y => (Q j i).mix fun k => A j i (x j k) y) (η j)) →
    letI f (j i) := ∑ k, rk (Q j i k) * (Y j i).far q (std n d) E (A j i (x j k)) (Z j i); Tendsto (fun j => f j 0 - f j 1) l (𝓝 0) := by
  choose b p _ using fun i => (tame i).out
  choose δ u t pos out using fun i => (p i).cuts
  replace out (i j) := (out i j).weaken (le_max_left _ (η j.1))
  replace t (i) := max_self (0 : ℝ) ▸ (t i).max (small.comp (tendsto_comap (f := Prod.fst)))
  replace pos (i j) := lt_max_of_lt_left (c := η j.1) (pos i j)
  let δ (i j) := max (δ i j) (η j.1)
  let ε (j) := ⨆ x : Fin 2 × X, min 1 (δ x.1 (j, x.2))
  have big (j i x) : min 1 (δ i (j, x)) ≤ ε j := le_ciSup (f := fun x : Fin 2 × X => min 1 (δ x.1 (j, x.2))) ⟨1, Set.forall_mem_range.2 fun _ => inf_le_left⟩ (i, x)
  have pε (j) : 0 < ε j := (lt_min one_pos (pos ..)).trans_le (big j 0 Classical.ofNonempty)
  have tε : Tendsto ε l (𝓝 0) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun e p => (eventually_comap.1 (eventually_all.2 fun i => (t i).eventually_le_const p)).mono
    fun j h => by rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (pε j).le]; exact ciSup_le fun x => inf_le_right.trans (h _ rfl _)
  intro α _ Q x off meets
  replace meets (j) := (meets j).weaken ((le_min (one j) le_sup_right).trans (big j 0 Classical.ofNonempty))
  choose T t oT using fun j i => (Q j i).exists_on
  have k (j i x) : ∃ u b, (Y j i).Acts (std n d) E b ∧ (Y j i).CutsOut (A j i x) (ε j) u b := (min_le_iff.1 (big j i x)).elim
    (fun l => ⟨0, 0, .zero, Fibre.cutsOut_one.weaken l⟩) fun l => ⟨_, _, (p i).acts (j, x), (out i (j, x)).weaken l⟩
  choose v c acts k using k
  choose S a s dis acts k using fun j i e => (k j i (x j e)).exists_on (acts ..) (r j) ((t j i).mono Set.sdiff_subset) Set.disjoint_sdiff_left (le j i) (on j i _)
  have mean {f : ∀ j, α j → ℝ} (i) (t : Tendsto (fun j : Sigma α => f j.1 j.2) (l.comap Sigma.fst) (𝓝 0)) : Tendsto (fun j => ∑ k, rk (Q j i k) * f j k) l (𝓝 0) :=
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun e p => (eventually_comap.1 (t.eventually_mem (Metric.closedBall_mem_nhds 0 p))).mono fun j h =>
      (convex_closedBall 0 e).sum_mem (fun _ _ => rk_nonneg _) (Q j i).sum_rk fun k _ => h ⟨j, k⟩ rfl
  choose reg near using fun i => ((tame i).comp (f := fun j : Sigma α => (j.1, x j.1 j.2)) (tendsto_comap_iff.2 tendsto_comap)).tendsto (b := fun j => a j.1 i j.2)
    ⟨fun _ => acts .., _, _, tε.comp tendsto_comap, fun j => ⟨pε _, (k j.1 i j.2 _ le_rfl).choose_spec.1⟩⟩
  have := Annulus.tendsto_mean q d E stokes rich (fun j => ⟨pε j, ciSup_le fun _ => inf_le_left⟩) tε
    (S := fun j i => R j ∪ ⋃ e, S j i e) (a := a) cuts (fun j i => ⟨(r j).union (Set.countable_iUnion (s j i)), (le j i).trans Set.subset_union_left, fun e =>
    ⟨On.mono (On.inter (oT j i e) (off j i e)) (Set.disjoint_sdiff_left.union_right (Set.disjoint_iUnion_right.2 (dis j i))).subset_compl_right, acts ..,
      k j i e _ (Set.union_subset_union_right _ (Set.subset_iUnion _ e))⟩⟩) meets fun i W => mean i (reg i W)
  convert (this.add (mean (f := fun j e => (Y j 1).number (Z j 1) q (std n d) E (a j 1 e) - (Y j 1).far q (std n d) E (A j 1 (x j e)) (Z j 1)) 1 (near 1))).sub
    (mean (f := fun j e => (Y j 0).number (Z j 0) q (std n d) E (a j 0 e) - (Y j 0).far q (std n d) E (A j 0 (x j e)) (Z j 0)) 0 (near 0)) using 2
  · simp only [mul_sub, sum_sub_distrib]; ring
  · simp

end SteinbergForms.Filling
