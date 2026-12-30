import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.AnnulusSubspaces
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.BlockPermutations
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.Defs

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub SteinbergRankThree SteinbergForms.Filling Divisor
open SteinbergRankThree.Bop hiding On Deep
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {ε η w : ℝ} {S U : Set Site}

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {V : Y.Pt → K.Sub ι}

theorem exists_off_forms {J : Type} [Countable J] {a : J → _} (h : ∀ j, a j ∈ Y.ring) [HasLim V] (o : ∀ y, On Y.sitesᶜ (V y)) :
    ∃ g : Equiv.Perm Site, (∀ j, Off Y.sites (g • a j)) ∧ ∀ y, perm g (V y) = V y := by
  obtain ⟨R, r, on⟩ := Y.exists_sites h
  obtain ⟨U, u, o'⟩ := HasLim.exists_on V
  obtain ⟨g, fix, d⟩ := exists_clear Y.countable (u.mono Set.sdiff_subset) r Set.disjoint_sdiff_left
  exact ⟨g, fun j y => by simpa [Bop.On] using On.mono (On.image (on j y) g) d.subset_compl_right, fun y => On.fixed (On.inter (o' y) (o y)) fix⟩

theorem Spans.of_spanned {D} (h : Y.gauss.Spanned D ε V) [HasLim V] (o : ∀ y, On Y.sitesᶜ (V y)) (l : ε < η) : ∃ w, Spans V w η := by
  obtain ⟨κ, _, a, m, d⟩ := h
  obtain ⟨u, v, i, -⟩ := Y.exists_unit (D := std n (deg D) - D) (by simp) Set.countable_empty
  obtain ⟨w, le⟩ := (eventually_all.2 fun k => eventually_ge_atTop (deg D k)).exists
  replace le : std n (deg D) ≤ std n fun _ => w := by simp only [std_apply]; gcongr; exact le _
  obtain ⟨t, int⟩ := (eventually_all.2 fun p : ι × κ => Y.gauss.eventually_integral (Y.forms_mono le (Y.mul_mem' (m p.1 p.2) i.1.1))).exists
  obtain ⟨g, off, fix⟩ := exists_off_forms (fun p => ⟨_, (int p).mem⟩) o
  refine ⟨w, κ, ‹_›, .of fun r c => g • (Filling.pw t * (a r c * u) : Y.Pt → Bop K), fun r c => by
    rw [Matrix.of_apply]; exact ⟨(Fibre.integral_iff.1 (int (r, c))).perm g, off (r, c)⟩, (Weight.congr_ae _ ?_).trans_lt (d.trans_lt l)⟩
  filter_upwards [Y.gauss.ae_le i.3] with y (e : u y * v y = 1)
  have k (b : Matrix ι κ (Bop K)) (c) : (toMap (b.map (· * c))).range ≤ (toMap b).range := by
    classical rw [show b.map (· * c) = b * Matrix.diagonal fun _ : κ => c by ext1; simp, toMap_mul, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
  rw [← (perm g).dist_eq (toMap (a.map _)).range, fix, ← (k (a.map _) (u y * (power K t).1)).antisymm (le_of_eq_of_le (by simp [Function.comp_def, mul_assoc, e])
    (k _ ((power K t)⁻¹.1 * v y)))]
  simp [perm_toMap, Matrix.map, power_comm₂, mul_assoc]

theorem dist_preimage_eq {q : Bop K} (o : q.On Sᶜ) {A B : K.Sub Unit} (a : On S A) (b : On S B) : dist (q.val.preimage A) (q.val.preimage B) = q.rank * dist A B := by
  have k {A : K.Sub Unit} (a : On S A) : rk (q.val.preimage A) = 1 - q.rank * (1 - rk A) := by
    have := FilledFibreForms.excess_preimage₄ q.val ⊤ A
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (On.indep (Class.HasMap.image (f := q.val) o (Class.top _)) a disjoint_compl_left).rk_inf] at this
    simp [Bop.rank] at this ⊢; linarith
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, ← Lin.Map.preimage_inf, k a, k b, k (Class.inf _ a b)]; ring

theorem len_cut {θ : ℝ} (p : 0 ≤ θ) (M N : K.Mod ι) : ValuedField.len (M ⊓ ball 0) (N ⊓ ball 0 ⊔ ball θ) = ValuedField.len (M ⊓ ball 0) (N ⊔ ball θ) := by
  rw [sup_comm, ← sup_inf_assoc_of_le _ (show (ball θ : K.Mod ι) ≤ ball 0 by gcongr), sup_comm, ← len_inf, ← len_inf _ (_ ⊔ _)]; congr 1; order

theorem u_mul_q (P : FilledFibreForms.Packing K μ S) (j) : P.u j * P.q = P.u j := by
  nth_rw 2 [← one_mul (P.u j)]
  rw [← P.sum, Finset.sum_mul, Finset.sum_eq_single_of_mem j (by simp) fun l _ n => by simp [mul_assoc, P.w_u_ne n], mul_assoc, P.w_u]

theorem preimage_packed (P : FilledFibreForms.Packing K μ S) (e : ι ⊕ Unit ↪ μ) {Z : K.Sub (ι ⊕ Unit)} (o : On S Z) :
    (P.u (e (.inr ()))).val.preimage ((toMap (.of fun (_ : Unit) r => P.u (e r))).image Z) = P.q.val.preimage (Z.comap .inr) := by
  classical
  have wu (j l x) : (P.w j).val ((P.u l).val x) = if j = l then P.q.val x else 0 := by
    split_ifs with h; exacts [h ▸ congr(($(P.w_u j)).val x), congr(($(P.w_u_ne h)).val x)]
  have row (z : ι ⊕ Unit → K.M) : toMap (.of fun (_ : Unit) r => P.u (e r)) z = ∑ r, (P.u (e r)).val fun _ => z r := by ext; simp [toMap_apply]
  ext x
  simp only [Lin.Map.mem_preimage, Lin.Map.mem_image, Lin.Sub.mem_comap, row]
  refine ⟨fun ⟨z, m, eq⟩ => ?_, fun m => ⟨_, m, by simpa [← Pi.zero_def] using congr(($(u_mul_q P (e (.inr ())))).val x)⟩⟩
  convert Maass.Reduction.ValuationRanks.Valuations.diag_mem (On.indep o (P.w_u (e (.inr ())) ▸ (P.on_w _).mul (P.on_u _) : P.q.On _) disjoint_compl_right) m
  ext r
  have := congr((P.w (e r)).val $eq)
  simp only [map_sum, wu, e.apply_eq_iff_eq, Fintype.sum_ite_eq] at this
  rcases r with r | r <;> simp [Reduction.ValuationRanks.Valuations.diag_apply, this]

end

variable {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y} {V : ∀ i, (Y i).Pt → (K i).Sub ι}

theorem Shares.of_deep [∀ i, HasLim (V i)] (o : ∀ i y, On (Y i).sitesᶜ (V i y)) (s : ∀ i, ∀ ε > 0, ∃ D, (Y i).gauss.Spanned D ε (V i))
    (d : ∀ η > 0, ∃ (w : _) (a : ℕ → Matrix ι κ 𝒜.B), Deep 𝒜 V w η a) : Shares 𝒜 V :=
  .of_spans (fun i _ p => (s i _ (half_pos p)).elim fun _ h => Spans.of_spanned h (o i) (half_lt_self p)) d

theorem Shares.mapInt (h : Shares 𝒜 V) (f : Mat ι μ) : Shares 𝒜 fun i y => (V i y).map f := by
  refine (h.image (b := .of fun u v => f.row u v • 1) fun u v => zsmul_mem 𝒜.one_mem _).congr fun i => (Y i).gauss.full_le ?_
  let ρ : 𝒜.B →+ Germ (Y i).large (Bop (K i)) := .mk' (𝒜.res i ·) fun a b => Germ.coe_eq.2 (𝒜.res_add i a b)
  have k (m : ℤ) : 𝒜.res i (m • 1) =ᶠ[(Y i).large] m • 1 := Germ.coe_eq.1 ((map_zsmul ρ ..).trans (congrArg (m • ·) (Germ.coe_eq.2 (𝒜.res_one i))))
  filter_upwards [eventually_countable_forall.2 k] with y e
  rw [← Lin.Map.image_ofMat]; congr 1; ext x u
  simp only [valueAt, toMap_apply, Matrix.map_apply, Matrix.of_apply, e]
  simp only [Pi.smul_apply, map_zsmul]
  simp [Mat.app, Finsupp.sum_fintype, -zsmul_eq_mul, -zsmul_one, Finsupp.linearCombination_apply]

variable (𝒜) in
def Packs : Prop := ∀ k > 0, ∀ S : Set Site, S.Countable → ∃ u w : Fin k → 𝒜.sec 0, ∀ i, ∃ P : FilledFibreForms.Packing (K i) (Fin k) S,
  ∀ᶠ y in (Y i).large, ∀ j, 𝒜.res i (u j) y = P.u j ∧ 𝒜.res i (w j) y = P.w j

set_option maxHeartbeats 400000 in
theorem Shares.meets {V : ∀ i, (Y i).Pt → (K i).Sub (ι ⊕ Unit)} (h : Shares 𝒜 V) (packs : Packs 𝒜) [∀ i, HasLim (V i)]
    {A : ∀ i, (Y i).Pt → (K i).Sub Unit} [lim : ∀ i, HasLim (A i)]
    (near : ∀ i, ((Y i).gauss.mean fun y => dist ((V i y).comap .inr) (A i y)) ≤ ε) : 𝒜.Meets A ε := by
  classical
  obtain ⟨κ, _, h⟩ := h
  obtain ⟨U, c, on⟩ : ∃ U : Set Site, U.Countable ∧ ∀ i y, On U (V i y) := by
    choose U c o using fun i => HasLim.exists_on (V i)
    exact ⟨_, Set.countable_iUnion c, fun i y => On.mono (o i y) (Set.subset_iUnion U i)⟩
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ((ι ⊕ Unit) ⊕ κ)
  have pos := (e (.inl (.inr ()))).pos
  refine ⟨lim, k, pos, fun η p S s => ?_⟩
  obtain ⟨w₀, spans, a, deep⟩ := h (η / 3) (by positivity)
  obtain ⟨w, nn, le⟩ := exists_ge_ge 0 w₀
  replace deep := deep.mono le le_rfl
  replace spans := fun i => (spans i).mono le le_rfl
  choose R r oa using fun i => (Y i).exists_sites fun p : {p : ℕ × _ × _ // a p.1 p.2.1 p.2.2 ∈ 𝒜.sec (std n fun _ => w)} => ⟨_, (𝒜.res_mem i (primitive_standard _) p.2).mem⟩
  choose R' r' oA using fun i => HasLim.exists_on (A i)
  obtain ⟨W, count, ⟨lS, lU⟩, l⟩ : ∃ W : Set Site, W.Countable ∧ (S ⊆ W ∧ U ⊆ W) ∧ ∀ i, (R i ⊆ W ∧ R' i ⊆ W) ∧ (Y i).sites ⊆ W :=
    ⟨_, (s.union c).union (Set.countable_iUnion fun i => ((r i).union (r' i)).union (Y i).countable), by simp only [← Set.union_subset_iff, ← Set.iUnion_subset_iff]; rfl⟩
  obtain ⟨u, v, P⟩ := packs k pos W count
  choose P res using P
  have oq (i) : (P i).q.On Wᶜ := (P i).w_u ⟨0, pos⟩ ▸ ((P i).on_w _).mul ((P i).on_u _)
  let b : Matrix Unit _ 𝒜.B := .of fun _ r => u (e (.inl r))
  let b' : Matrix κ Unit 𝒜.B := .of fun c _ => v (e (.inr c))
  let f (i) : Matrix Unit _ (Bop (K i)) := .of fun _ r => (P i).u (e (.inl r))
  have row (i) : ∀ᶠ y in (Y i).gauss.mean.ae, valueAt 𝒜 b i y = toMap (f i) := (Y i).gauss.full_le ((res i).mono fun y e => congrArg toMap (Matrix.ext fun _ _ => (e _).1))
  obtain ⟨spans', deep'⟩ := deep.image spans (b := b) fun _ _ => (u _).2
  refine ⟨_, (u (e (.inl (.inr ())))).2, v, fun i y => (toMap (f i)).image (V i y), ⟨fun _ => w, fun _ => nn, fun i => ?_, ?_⟩, fun i =>
    ⟨{ P i with on_u j := ((P i).on_u j).mono (by simpa), on_w j := ((P i).on_w j).mono (by simpa) }, fun j => (res i).mono fun _ e => (e j).2, ?_⟩⟩
  · obtain ⟨_, _, x, m, d⟩ := spans' i
    obtain ⟨c, k, near⟩ := Map.exists_form (A := fun y => (toMap (x.map (· y))).range) ⟨_, ‹_›, x, (m · · |>.1.mem), by simp⟩ (half_pos p)
    have : HasLim fun y => (toMap (x.map (· y))).range := let ⟨_, c, o⟩ := (Y i).exists_sites fun j => ⟨_, (m () j).1.mem⟩
      .of_on c fun y => (FilledFibreForms.on_toMap fun _ j => o j y).image (Class.top _)
    obtain ⟨g, off, fix⟩ := exists_off_forms (V := fun y => (toMap (x.map (· y))).range) (fun _ : Unit => ⟨_, k⟩) fun y => (FilledFibreForms.on_toMap (m · · |>.2 y)).image (Class.top _)
    refine ⟨_, (Y i).perm_mem g k, off (), le_trans ?_ ((add_le_add near d.le).trans (by linarith))⟩
    rw [← Weight.map_add]
    refine Weight.mono_ae _ ((row i).mono fun y e => ?_)
    rw [← (perm g).dist_eq (c y).val.range, fix]; simpa [e] using dist_triangle ..
  · filter_upwards [deep, deep', eventually_gt_atTop 0] with θ ⟨mem, _⟩ ⟨m, d⟩ z
    replace z : (0 : ℝ) < θ := Nat.cast_pos.2 z
    refine ⟨(b * a θ * b') () (), sum_mem fun j _ => by simpa [b'] using 𝒜.mul_mem (m () j) (v (e (.inr j))).2, fun i => ?_⟩
    grw [← mul_div_cancel₀ η three_ne_zero, ← d i, ← Weight.mul_const]
    have len (x : Bop (K i)) (Z) : ValuedField.len (x.lattice ⊓ ball 0) (lat Z ⊔ ball θ) + ValuedField.len (lat Z) (x.lattice ⊓ ball 0 ⊔ ball θ) =
        dist (cols θ x.val) (redMod θ Z) * θ := by
      rw [dist_eq_excess_add_excess, cols, ← fibMod_sub, excess_fibMod _ _ z, excess_fibMod _ _ z, ← add_div, div_mul_cancel₀ _ z.ne']
      exact congrArg₂ _ (len_cut z.le ..) (len_cut z.le ..)
    simp only [len]
    refine (Weight.congr_ae _ ?_).le
    filter_upwards [row i, (Y i).gauss.full_le ((res i).and ((valueAt_mul (b * a θ) b' i).and (valueAt_mul b (a θ) i)))] with y row ⟨res, one, two⟩
    rw [show (𝒜.res i ((b * a θ * b') () ()) y).val = valueAt 𝒜 (b * a θ * b') i y by ext; simp [valueAt, toMap_apply, -Matrix.map_mul], one, two, row]
    simp only [valueAt, ← toMap_mul, cols]
    have sub {α β : Type} [Fintype α] [Fintype β] (x : Matrix Unit α (Bop (K i))) {t : Matrix α β (Bop (K i))} (h : ∀ u v, ‖t u v‖ ≤ 1) :
        (toMap (x * t)).act (ball 0) ≤ (toMap x).act (ball 0) := by rw [toMap_mul, act_comp]; exact act_mono _ (act_toMap_le (by simpa))
    congr 3
    refine (sub _ (t := b'.map (𝒜.res i · y)) fun c _ => (congrArg norm (res _).2).trans_le ((P i).norm_w _)).antisymm
      (le_of_eq_of_le ?_ (sub _ (t := .of fun _ c => (P i).u (e (.inr c))) fun _ _ => (P i).norm_u _))
    rw [Matrix.mul_assoc (_ * _), show b'.map (𝒜.res i · y) * (Matrix.of fun (_ : Unit) c => (P i).u (e (.inr c))) = Matrix.diagonal fun _ => (P i).q by
      ext1 c d; by_cases h : c = d <;> simp [Matrix.mul_apply, b', res, h, (P i).w_u, (P i).w_u_ne]]
    congr 2; ext1 _ c
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by
      rw [mul_assoc, Matrix.map_apply, (((oa i ⟨(θ, r, c), mem r c⟩ y).mono (l i).1.1).commute (oq i) disjoint_compl_right).eq, ← mul_assoc]; simp [f, u_mul_q]
  grw [← near i, ← Weight.div_const]
  refine (Weight.congr_ae _ (((res i).filter_mono (Y i).gauss.full_le).mono fun y res => ?_)).le
  rw [(res _).1, div_eq_inv_mul, ← eq_inv_of_mul_eq_one_right (a := (k : ℝ)) (by simpa using (P i).rank_q),
    ← dist_preimage_eq (oq i) (Class.comap _ (On.mono (on i y) lU)) (On.mono (oA i y) (l i).1.2), ← preimage_packed (P i) (.trans .inl e.toEmbedding) (On.mono (on i y) lU)]
  rfl

end SteinbergForms.Crossing.Fibres
