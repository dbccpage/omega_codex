import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.WidthTransfer
import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ThickGraphKernels
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Operators
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.DimensionMultiplicative

noncomputable section

namespace SteinbergForms.Lam.Carry
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open MulOpposite

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

def Takes (Q : Terms σ (Fin 2 → Hs₂) (Fin 2 → LeafGroup)) (v v' w w' : Width) : Prop := v ≤ w ∧ v' ≤ w' ∧ Q.In (canonical₂ (w - v) (w' - v'))

variable (K) in
structure Ladder (Y : Set LeafGroup) (W : Set Width) where
  label : Fin 2 → SteinbergRankThree.Lam.Label K Hs₂ Γ LeafGroup
  sites : Fin 2 → Set Site
  source (a) (w : W) : (label a).Source (canonical w)
  pos (w : W) : w.1.Pos
  lower (a) : (label a).Lower
  window (a) : Y ⊆ (label a).window
  countable (a) : (sites a).Countable
  disjoint : Pairwise fun a b => Disjoint (sites a) (sites b)
  subset (a w) : (source a w).sites ⊆ sites a
  allSites_subset (a) : (label a).allSites ⊆ sites a

theorem rank_block {L : Cuts K Hs₂ LeafGroup} {k} (e : L.Block k) : (k + 1) * e.op.rank = 1 := by
  have le (a b) : (e.entry a a).rank ≤ (e.entry b b).rank := by
    simpa [e.mul] using (Bop.rank_mul_le_left (e.entry a b * e.entry b b) (e.entry b a)).trans (Bop.rank_mul_le_right ..)
  have sum (s : Finset _) : (∑ a ∈ s, e.entry a a).rank = s.card * e.op.rank := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s d h =>
      rw [Finset.sum_insert d, Bop.rank_add_of_orthogonal, h, (le a 0).antisymm (le 0 a), e.corner, Finset.card_insert_of_notMem d]
      · push_cast; ring
      all_goals simp [Finset.mul_sum, Finset.sum_mul, e.mul, d]
  simpa [e.sum] using (sum .univ).symm

theorem relativeDim_sections (L : SteinbergRankThree.Lam.Label K Hs₂ Γ LeafGroup) {w : Width} (p : w.Pos) : realModuleDim₂ (L.sections (canonical w)) = cellUnit L.toCuts * 𝔾.vol (rate • w) := by
  obtain ⟨k, e, T, -⟩ := L.exists_block_source (canonical w) Set.countable_empty
  have : rk T.space = L.unit * e.op.rank * haarRatio / _ * _ := Framing.rk_space ⟨_, w, p, T⟩
  rw [L.realDim_sections_block _ e, ← T.rk_space, this, cellUnit]; linear_combination L.unit * haarRatio / m.factorial ^ 2 * 𝔾.vol (rate • w) * rank_block e

theorem exists_ladder (L : SteinbergRankThree.Lam.Label K Hs₂ Γ LeafGroup) (h : L.Lower) {W : Set Width} (f : W.Finite) {x : ℝ} (x0 : 0 < x) (l : x ≤ cellUnit L.toCuts)
    (p : ∀ w ∈ W, w.Pos ∧ x * 𝔾.vol (rate • w) ≤ 1) {R : Fin 2 → Set Site} (r : ∀ a, (R a).Countable ∧ (R a).Infinite) (d : Disjoint (R 0) (R 1)) :
    ∃ T : Ladder K L.window W, T.sites = R ∧ ∀ a, cellUnit (T.label a).toCuts = x := by
  have := f.to_subtype
  have u := cellUnit_pos L.toCuts
  obtain ⟨e, q, -⟩ := L.exists_part (div_pos x0 u) ((div_le_one u).2 l) Set.countable_empty
  have unit : cellUnit (L.shrink e).toCuts = x := by
    rw [← (eq_div_iff u.ne').1 q, cellUnit, cellUnit, show (L.shrink e).unit = L.unit * e.op.rank from rfl]; ring
  choose T _ using fun w : W => (L.shrink e).exists_source (canonical w) ((ENNReal.toReal_le_toReal (Label.dim_sections_ne_top _ _) ENNReal.one_ne_top).1
    ((relativeDim_sections _ (p w w.2).1).trans_le (unit ▸ (p w w.2).2))) Set.countable_empty
  have k := (L.shrink e).countable_allSites.union (Set.countable_iUnion fun w => (T w).countable)
  obtain ⟨φ, i⟩ := Set.countable_iff_exists_injOn.1 k
  choose g eq using fun a => Site.exists_extend k ((Subtype.val_injective.comp ((r a).2.natEmbedding _).injective).comp_injOn i)
  have sub (a) : g a '' ((L.shrink e).allSites ∪ ⋃ w, (T w).sites) ⊆ R a := Set.image_subset_iff.2 fun s y => by simp [eq a s y]
  exact ⟨⟨fun a => (L.shrink e).copy (g a), R, fun a w => (T w).copy _, fun w => (p w w.2).1, fun _ => h, fun _ => le_rfl, fun a => (r a).1,
    by simp [Pairwise, d, d.symm], fun a w => (Set.image_mono fun _ y => .inr (Set.mem_iUnion.2 ⟨w, y⟩)).trans (sub a),
    fun a => (Label.allSites_copy ..).trans_le ((Set.image_mono Set.subset_union_left).trans (sub a))⟩, rfl, fun _ => unit⟩

namespace Ladder

open SteinbergRankThree.Lam.Label.Source

variable {Y : Set LeafGroup} {W : Set Width} (T : Ladder K Y W) {Q : Terms σ Hs₂ LeafGroup} {Λ : Terms σ (Fin 2 → Hs₂) (Fin 2 → LeafGroup)} {u v w v' w' : W}

theorem disjoint_sites : Disjoint (T.sites 0) (T.sites 1) := T.disjoint (by simp)

theorem apart : Apart T.label := fun _ _ n => (T.disjoint n).mono (T.allSites_subset _) (T.allSites_subset _)

abbrev square := Label.pi T.label T.apart

def framing (a : Fin 2) (w : W) : Framing K := ⟨T.label a, w, T.pos w, T.source a w⟩

abbrev frame (a : Fin 2) (w : W) := (T.framing a w).frame

def framings (v w : W) : DisjointFramings K (Fin 2) := ⟨fun a => T.framing a (![v, w] a), fun _ _ n => (T.disjoint n).mono (T.subset _ _) (T.subset _ _)⟩

def pair (v w : W) : T.square.Source (.pi fun a => canonical (![v, w] a).1) := .pi (fun a => T.source a (![v, w] a)) (T.framings v w).disjoint

theorem on_sec (a w z) : ((T.source a w).sec z).On (T.sites a) := ((T.source a w).on_sec z).mono (T.subset a w)

theorem on_proj (a w) : (T.source a w).proj.On (T.sites a) := (T.source a w).on_proj.mono (T.subset a w)

theorem pair_sec (z) : (T.pair v w).sec z = (T.source 0 v).sec (z 0) * (T.source 1 w).sec (z 1) :=
  (T.apart.tensor_apply (separate (fun a => T.source a (![v, w] a)) (T.framings v w).disjoint) z).trans (Bop.prod_two T.disjoint fun _ => T.on_sec _ _ _)

theorem pair_proj : (T.pair v w).proj = (T.source 0 v).proj * (T.source 1 w).proj :=
  (proj_pi (fun a => T.source a (![v, w] a)) _).trans (Bop.prod_two T.disjoint fun _ => T.on_proj _ _)

theorem pair_space : (T.pair v w).space = (T.frame 0 v).space ⊓ (T.frame 1 w).space :=
  (T.framings v w).space_eq.trans (eq_of_forall_le_iff fun _ => le_iInf_iff.trans (Fin.forall_fin_two.trans le_inf_iff.symm))

def map (Q : Terms σ Hs₂ LeafGroup) (v w : W) : Bop K := (T.source 0 w).code (Q.op _ (T.source 0 v).sec)

def form (Λ : Terms σ (Fin 2 → Hs₂) (Fin 2 → LeafGroup)) (v v' w w' : W) : Bop K := (T.pair w w').code (Λ.op _ (T.pair v v').sec)

theorem on_map (Q v w) : (T.map Q v w).On (T.sites 0) := on_code _ (T.subset 0 w) fun z => by
  rw [Q.op_apply (T.lower 0)]; exact ((Q.on_value _ z).mono (T.allSites_subset 0)).mul (T.on_sec _ _ _)

theorem iUnion_sites : ⋃ a, T.sites a = T.sites 0 ∪ T.sites 1 := by ext; simp

theorem on_value (Λ : Terms σ _ _) (z) : (Λ.value T.square.toCuts z).On (T.sites 0 ∪ T.sites 1) :=
  (Λ.on_value _ z).mono (by rw [T.apart.allSites_pi, ← iUnion_sites]; exact Set.iUnion_mono T.allSites_subset)

theorem lower_square : T.square.Lower := .pi T.lower T.apart.charts

theorem on_form (Λ v v' w w') : (T.form Λ v v' w w').On (T.sites 0 ∪ T.sites 1) :=
  have l (v w) : (T.pair v w).sites ⊆ T.sites 0 ∪ T.sites 1 := T.iUnion_sites ▸ Set.iUnion_mono fun _ => T.subset _ _
  on_code _ (l _ _) fun z => by rw [Λ.op_apply T.lower_square]; exact (T.on_value Λ z).mul (((T.pair v v').on_sec z).mono (l _ _))

theorem gives_map (h : HasWidth Q (w - v)) : (T.source 0 v).Gives (T.source 0 w) (Q.op _) (T.map Q v w) :=
  .of_mem (h.op_mem (sec_mem _) (T.pos v).le (by simp))

theorem gives_form (h : Takes Λ v v' w w') : (T.pair v v').Gives (T.pair w w') (Λ.op _) (T.form Λ v v' w w') := by
  have e {v w : W} (l : v.1 ≤ w) : (canonical (σ := σ) w).Same (canonical (w - v) * canonical v) := by
    simpa using canonical_add (σ := σ) (sub_nonneg.2 l) (T.pos v).le
  refine .of_mem (h.2.2.op_mem ?_ (sec_mem _))
  rw [canonical₂, ← Cocycle.pi_mul]; exact .pi (Fin.forall_fin_two.2 ⟨e h.1, e h.2.1⟩)

theorem gives_eval (h : HasWidth Q (w - v)) (u) : (T.pair v u).Gives (T.pair w u) ((Q.eval 0).op _) (T.map Q v w) := by
  have g := T.gives_map h
  have c {x : Bop K} (o : x.On (T.sites 1)) := ((T.on_map Q v w).commute o T.disjoint_sites).eq
  have e : (Q.eval 0).op _ (T.pair v u).sec = op (T.map Q v w) • (T.pair w u).sec := Jets.Fun.ext fun z => by
    rw [Terms.eval_op_apply T.apart Q (T.lower 0) (Label.mem_sections.1 (T.pair v u).sec_mem).1, pair_sec, ← mul_assoc, ← Q.op_apply (T.lower 0),
      g.sec_apply, ← map, Jets.smul_apply, pair_sec, mul_assoc, c (T.on_sec _ _ _), unop_op, mul_assoc]
  refine ⟨e ▸ Submodule.smul_mem _ _ (sec_mem _), ?_⟩
  rw [e, map_smul, op_smul_eq_mul, ← proj, pair_proj, pair_proj, mul_assoc, ← c (T.on_proj _ _), ← mul_assoc, ← mul_assoc, ← g.2, map, proj_mul_code _ g.1]

theorem space_le_iSup {ι : Type} {Q : ι → Terms σ Hs₂ LeafGroup} (h : ∀ b, HasWidth (Q b) (w - v))
    (l : (T.label 0).sections (canonical w) ≤ ⨆ b, ((T.label 0).sections (canonical v)).map ((Q b).op _)) :
    (T.frame 0 w).space ≤ ⨆ b, (Bop.val (T.map (Q b) v w)).image (T.frame 0 v).space := by
  have k := (T.source 0 w).sub_mono l
  rw [sub_iSup _ fun b => Submodule.map_le_iff_le_comap.2 fun _ => map_mem _ (T.gives_map (h b)).1] at k
  simp only [sub_map _ _ (T.gives_map (h _)).1 le_rfl, sub_sections] at k
  exact k

theorem form_comm (b : Λ.OnBoxes) (h : Takes Λ u v' v w') (k : Takes Λ v v' w w') {g : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s)
    (n : Disjoint (T.sites 1) (g '' T.sites 1)) : g • T.form Λ v v' w w' * T.form Λ u v' v w' = T.form Λ v v' w w' * g • T.form Λ u v' v w' := by
  have step {u v : W} (h : Takes Λ u v' v w') {g : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s) (z y) :
      (T.source 0 v).sec z * g • (T.source 1 w').sec y * g • T.form Λ u v' v w' =
        g • Λ.value T.square.toCuts ![z, y] * ((T.source 0 u).sec z * g • (T.source 1 v').sec y) := by
    have := congr(g • $((T.gives_form h).sec_apply ![z, y]))
    simp only [Λ.op_apply T.lower_square, pair_sec, smul_mul', (T.on_sec _ _ _).fixed e] at this
    exact this.symm
  have fix {u v : W} (h : Takes Λ u v' v w') :
      (T.source 0 v).proj * T.form Λ u v' v w' = T.form Λ u v' v w' ∧ (T.source 1 w').proj * T.form Λ u v' v w' = T.form Λ u v' v w' := by
    rw [form, ← proj_mul_code _ (T.gives_form h).1, pair_proj]
    refine ⟨by simp [← mul_assoc], ?_⟩
    rw [((T.on_proj 0 v).commute (T.on_proj 1 w') T.disjoint_sites).eq]; simp [← mul_assoc]
  have root {g : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s) {x y : Bop K} (a : x.On (T.sites 1)) (b : y.On (T.sites 0)) : Commute (g • x) y := by
    rw [← b.fixed e, commute_iff_eq, ← smul_mul', ← smul_mul', b.commute a T.disjoint_sites]
  have half {g g' : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s) (e' : ∀ s ∈ T.sites 0, g' s = s) (n : Disjoint (g '' T.sites 1) (g' '' T.sites 1)) :
      let X := g' • T.form Λ v v' w w' * g • T.form Λ u v' v w'
      ((T.source 0 w).proj * X = X ∧ g • (T.source 1 w').proj * X = X ∧ g' • (T.source 1 w').proj * X = X) ∧ ∀ z y y',
        g • (T.source 1 w').sec y * (g' • (T.source 1 w').sec y' * ((T.source 0 w).sec z * X)) = g' • Λ.value T.square.toCuts ![z, y'] *
          (g • Λ.value T.square.toCuts ![z, y] * ((T.source 0 u).sec z * (g' • (T.source 1 v').sec y' * g • (T.source 1 v').sec y))) := by
    have leaf {g g' : Equiv.Perm Site} (e : ∀ s ∈ T.sites 0, g s = s) (e' : ∀ s ∈ T.sites 0, g' s = s) (n : Disjoint (g '' T.sites 1) (g' '' T.sites 1))
        {x y : Bop K} (a : x.On (T.sites 1)) (b : y.On (T.sites 0 ∪ T.sites 1)) : Commute (g • x) (g' • y) := (a.perm g).commute (b.perm g') (by
      rw [Set.image_union, Set.image_congr e', ← Set.image_congr e]
      exact ((Set.disjoint_image_iff g.injective).2 T.disjoint_sites.symm).union_right n)
    dsimp only
    refine ⟨⟨?_, ?_, ?_⟩, fun z y y' => ?_⟩
    · rw [← mul_assoc, ← (T.on_proj 0 w).fixed e', ← smul_mul', (fix k).1]
    · rw [(leaf e e' n (T.on_proj _ _) (T.on_form _ _ _ _ _)).left_comm, ← smul_mul', (fix h).2]
    · rw [← mul_assoc, ← smul_mul', (fix k).2]
    rw [(root e' (T.on_sec _ _ _) (T.on_sec _ _ _)).left_comm, ← mul_assoc ((T.source 0 w).sec z), ← mul_assoc (_ * _), step k e']
    simp only [mul_assoc]
    rw [(leaf e e' n (T.on_sec _ _ _) (T.on_value _ _)).left_comm, ← (root e' (T.on_sec _ _ _) (T.on_sec _ v _)).left_comm,
      (((T.on_sec 1 w' y).perm g).commute ((T.on_sec 1 v' y').perm g') n).left_comm, (root e (T.on_sec _ _ _) (T.on_sec _ v _)).left_comm,
      ← mul_assoc ((T.source 0 v).sec z), step h e, (leaf e' e n.symm (T.on_sec _ _ _) (T.on_value _ _)).left_comm,
      (root e' (T.on_sec _ _ _) (T.on_sec _ u _)).left_comm]
  obtain ⟨a, c⟩ := half (g := 1) (fun _ _ => rfl) e (by simpa)
  obtain ⟨a', c'⟩ := half (g' := 1) e (fun _ _ => rfl) (by simpa using n.symm)
  simp only [one_smul] at a a' c c'
  generalize g • T.form Λ v v' w w' * T.form Λ u v' v w' = X at *
  generalize T.form Λ v v' w w' * g • T.form Λ u v' v w' = X' at *
  have o {x y : Bop K} (a : x.On (T.sites 1)) (b : y.On (T.sites 1)) := a.commute (b.perm g) n
  suffices (T.source 0 w).proj * (g • (T.source 1 w').proj * ((T.source 1 w').proj * (X - X'))) = 0 by simpa only [mul_sub, a, a', sub_eq_zero]
  refine proj_mul_eq_zero _ fun z => ?_
  rw [← (root e (T.on_proj _ _) (T.on_sec _ _ _)).left_comm]; nth_rw 1 [proj, ← code_copy]
  refine proj_mul_eq_zero ((T.source 1 w').copy g) fun y' => ?_
  change g • (T.source 1 w').sec y' * _ = 0
  rw [((T.on_sec 0 w z).commute (T.on_proj 1 w') T.disjoint_sites).left_comm, ← (o (T.on_proj _ _) (T.on_sec _ _ _)).left_comm]
  refine proj_mul_eq_zero _ fun y => ?_
  rw [mul_sub, mul_sub, mul_sub, c, (o (T.on_sec _ _ _) (T.on_sec _ _ _)).left_comm, c', (o (T.on_sec _ _ _) (T.on_sec _ _ _)).eq, sub_eq_zero]
  exact (Terms.commute_value T.apart b T.lower (fun s m => e s (T.allSites_subset 0 m))
    (n.mono (T.allSites_subset 1) (Set.image_mono (T.allSites_subset 1))) _ _).symm.left_comm _

end Ladder

end SteinbergForms.Lam.Carry
