import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.IntegralForm
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.AnnulusSubspaces

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set
open SteinbergForms.Filling.Stokes SteinbergForms.Filling.Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt Roots Rim)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {Q : Problem K (m + 1) G} {c : Rim}
  {α β κ θ δ ε η μ ρ w N : ℝ} {ψ : Pt (m + 1) → ℝ} {a : G × Pt (m + 1) → Bop K}

open SteinbergForms.Crossing.Fibres (cols valueAt)
open SteinbergRankThree.Bop (toMap)

variable {J : Type} [Fintype J] [DecidableEq J]

theorem act_row (a : J → Bop K) : (toMap (.of fun _ : Unit => a)).act (ball 0) = Finset.univ.sup (a · |>.lattice) := by
  refine le_antisymm (fun _ h => ?_) (Finset.sup_le fun j _ => ?_)
  · obtain ⟨x, p, rfl⟩ := (mem_act _).1 h
    rw [← directSum_ball, mem_directSum_mod] at p
    convert sum_mem (t := .univ) fun j i => Finset.le_sup (f := (a · |>.lattice)) i ((mem_act _).2 ⟨_, p j, rfl⟩) using 1
    ext; simp [Bop.onMap_toMap_apply]
  have := act_mono (toMap (.of fun _ : Unit => a)) (Bop.act_toMap_le (t := 0) (a := .of fun i (_ : Unit) => if i = j then (1 : Bop K) else 0) fun _ _ => by dsimp; split <;> simp)
  rw [← act_comp, ← Bop.toMap_mul, Bop.toMap_unit] at this; simpa [Matrix.mul_apply] using! this

theorem dist_cols_le {a : J → Bop K} (d : ∀ j, Deep 0 (a j)) (V : K.Sub Unit) (p : 0 < θ) : θ * dist (cols θ (toMap (.of fun _ : Unit => a))) (redMod θ V) ≤
    2 * ∑ j, len (a j).lattice (lat V ⊔ ball θ) + θ * rk V - len (Finset.univ.sup (a · |>.lattice)) (ball θ) := by
  have b (s : Finset J) : s.sup (a · |>.lattice) ≤ ball 0 := Finset.sup_le fun j _ => Bop.deep_iff.1 (d j)
  have w {M : K.Mod Unit} (l : M ≤ ball 0) : M ≲ lat V ⊔ ball θ := (within_ball l θ).trans (.of_le le_sup_right)
  have sub (s : Finset J) : len (s.sup (a · |>.lattice)) (lat V ⊔ ball θ) ≤ ∑ j ∈ s, len (a j).lattice (lat V ⊔ ball θ) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s n h => rw [Finset.sup_cons, Finset.sum_cons]; exact (len_sup_le _ _ _ (w (sup_le (Bop.deep_iff.1 (d j)) (b s)))).trans (add_le_add le_rfl h)
  replace sub := sub .univ; replace b := b .univ
  rw [cols, act_row]; generalize Finset.univ.sup (a · |>.lattice) = M at *
  have l : M ⊔ lat V ≤ ball 0 := sup_le b inf_le_right
  rw [dist_eq_excess_add_excess, exc, exc, sup_comm (redMod θ V), Spec.rk_eq, ← fibMod_lat, ← fibMod_sup b, rk_fibMod _ p, rk_fibMod _ p, rkMod_of_le b, rkMod_of_le l,
    len_sup_eq M (lat V) _ (within_ball l θ), len_lat_ball _ p.le]
  field_simp; linarith

theorem bdd_len {X : Type} {a : X → Bop K} {M : X → K.Mod Unit} (d : ∀ x, Deep 0 (a x)) (l : ∀ x, ball θ ≤ M x) (p : 0 ≤ θ) : RankTwoForms.Bdd fun x => len (a x).lattice (M x) :=
  ⟨θ, fun x => by
    grw [abs_of_nonneg (len_nonneg ..), len_mono_right _ (l x) ((a x).lattice_within_ball θ)]
    exact ((d x).len_le p).trans (by grw [Bop.count_le_rank, Bop.rank_le_one] <;> simp [p])⟩

theorem Problem.Spreads.le_len {v : J → Bop K} (h : Q.Spreads v) {I} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) [IsScaled V] {a : I → Bop K} (lim : Limited 𝒰 a)
    (new : ∀ i, Q.new * a i = a i) {M : V.K.Mod Unit} (l : ∀ j, (limitBoundedOperator V fun i => v j * a i).lattice ≤ M) (w : M ≲ ball 0) :
    Fintype.card J * (limitBoundedOperator V a).len θ ≤ len M (ball θ) := by
  obtain ⟨u, du, e⟩ := h.out
  have k (i j) : v i * u i * v j = if i = j then v j else 0 := by rw [mul_assoc, e]; split <;> simp [(h.mem j).2.2, *]
  have o : Bop.Orth fun j => limitBoundedOperator V fun _ => v j * u j := ⟨fun j => ⟨norm_limitBoundedOperator_le V (.of_forall fun _ => (h.mem j).1.mul (θ := 0) (du j)), by
    rw [← limitBoundedOperator_mul V]; simp [← mul_assoc _ (v j), k]⟩, fun i j n => by dsimp only; rw [← limitBoundedOperator_mul V]; simp [← mul_assoc _ (v j), k, n]⟩
  refine le_trans ?_ (o.sum_len_le (z := fun j => limitBoundedOperator V fun i => v j * a i) (fun j => by rw [← limitBoundedOperator_mul V]; simp [← mul_assoc _ (v j), k]) θ (F := .univ) (fun j _ => l j) w)
  rw [← nsmul_eq_mul]; refine Finset.card_nsmul_le_sum _ _ _ fun j _ => ?_
  have := Deep.len_mul_left (s := 0) (θ := θ) (t := θ) (norm_limitBoundedOperator_le V (.of_forall fun _ => du j)) (limitBoundedOperator V fun i => v j * a i)
  rw [← limitBoundedOperator_mul V] at this; simpa [← mul_assoc, e, new] using this

variable [m.AtLeastTwo] {X : Region L} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] {S : Shared L} {B : Fin 2 → Built X.𝒦 S} (P : Passage B X)
  {r : Fin 2 → Rim} (gen : ∀ i, (B i).IsGeneric (r i))
include P gen

theorem _root_.SteinbergForms.Filling.Stokes.Passage.exists_holds (n) : ∃ μ > 0, X.A.Holds μ (r n) := (P.holds n).inside.imp fun μ => .imp_right fun h => by
  obtain ⟨i, k, a, b⟩ := (h.and ((gen n).tendsto.eventually ((generic_mem _ X.A.centre).and (X.A.holes.eventually_all.2 fun x _ => generic_mem _ x.1)))).exists
  exact ⟨a ▸ k.1, fun x j => b x j ▸ k.2 x j⟩

theorem _root_.SteinbergForms.Filling.Stokes.Passage.exists_interior : ∃ Y, Interior X.A (coords m) Y ∧ ∀ n, ∀ᶠ i in (B n).𝒰, (B n).levels.pieces (1, 0) i ⊆ Y :=
  let ⟨k, h⟩ := (eventually_all.2 fun n => let ⟨_, p, h⟩ := P.exists_holds gen n; pieces_region (A := X.A) (Z := (B n).levels) p
    (disc_subset (gen n).tendsto (generic_holds h))).exists
  ⟨_, interior_region k, fun n => (h n).mono fun _ h z i => (h z i).1⟩

set_option maxHeartbeats 800000 in
omit gen in
theorem _root_.SteinbergForms.Filling.Stokes.Passage.exists_matrix {Q : Fin 2 → Problem K (m + 1) G} {α w : Fin 2 → ℝ} {v : Fin 2 → J → Bop K} {E : Set Site} (cE : E.Countable)
    {V : ∀ i, (B i).fibre.Pt → (B i).V.K.Sub Unit} {x : Fin 2 → X.B} {W : ℝ} {g : ∀ i, Fin 2 → (B i).fibre.Pt → (B i).I → Bop K} (pθ : 0 < θ) (big : ∀ n, w n ≤ W)
    (dj : ∀ n, Disjoint (Q n).sites (X.sites ∪ E)) (spreads : ∀ n, (Q n).Spreads (v n)) (ge : ∀ n, x n ∈ X.ge cE (low ·.2 (pole m (w n))))
    (lim : ∀ i n y, Limited (B i).𝒰 (g i n y)) (col : ∀ i n y k, Deep 0 (g i n y k) ∧ (Q n).new * g i n y k = g i n y k)
    (same : ∀ i n, ∀ᶠ y in (B i).fibre.gauss.mean.ae, ((P.res i).res (x n) y).lattice = (limitBoundedOperator (B i).V (g i n y)).lattice)
    (rank : ∀ n, (B n).fibre.gauss.mean (rk <| V n ·) ≤ Fintype.card J * (α n + ε))
    (long : ∀ n, (α n - 4 * ε) * θ ≤ (B n).fibre.gauss.mean fun y => (limitBoundedOperator (B n).V (g n n y)).len θ)
    (pins : ∀ i n j, ((B i).fibre.gauss.mean fun y => len (limitBoundedOperator (B i).V fun k => v n j * g i n y k).lattice (lat (V i y) ⊔ ball θ)) ≤ ε * θ) :
    ∃ a : Matrix Unit (Fin 2 × J) X.B, (∀ u v, a u v ∈ X.ge cE (low ·.2 (.std _ fun _ => W))) ∧
      ∀ i, ((B i).fibre.gauss.mean fun y => dist (cols θ (valueAt P.annulus a i y)) (redMod θ (V i y))) ≤ 9 * Fintype.card J * ε := by
  have sites := (S.sites_subset 4).trans (P.holds 0).sites
  have off (n j) := ((spreads n).mem j).2.1.mono (dj n).subset_compl_right
  have off' (n j) : (v n j).On (L.sites ∪ X.sites)ᶜ := (off n j).mono (compl_subset_compl.2 ((union_subset sites .rfl).trans subset_union_left))
  refine ⟨.of fun _ p => X.incl (X.const _ (off' p.1 p.2)) * x p.1, fun _ ⟨n, j⟩ => Region.ge_mono .rfl (fun _ int y i => ?_) (Region.mul_mem_ge (c := cE)
    (isFrac (X.const_above _ ((off n j).mono (by simp)) ((spreads n).mem j).1)) (ge n)), fun i => le_of_mul_le_mul_left ?_ pθ⟩
  · have := (low_pole (sub_nonneg.2 (big n)) (int.choose_spec.2.1.log_ne i.2)).2
    simp [pole, low, Divisor.std_apply] at this ⊢; linarith
  have sum := Finset.sum_le_sum (s := .univ) fun (p : Fin 2 × J) _ => pins i p.1 p.2
  have b₁ (p : Fin 2 × J) : RankTwoForms.Bdd fun y => len (limitBoundedOperator (B i).V fun k => v p.1 p.2 * g i p.1 y k).lattice (lat (V i y) ⊔ ball θ) :=
    bdd_len (fun _ => norm_limitBoundedOperator_le (B i).V (.of_forall fun _ => ((spreads p.1).mem p.2).1.mul (θ := 0) (col ..).1)) (fun _ => le_sup_right) pθ.le
  have b₂ : RankTwoForms.Bdd fun y => (limitBoundedOperator (B i).V (g i i y)).len θ := bdd_len (fun _ => norm_limitBoundedOperator_le (B i).V (.of_forall fun _ => (col ..).1)) (fun _ => le_rfl) pθ.le
  rw [← Weight.const_mul]
  refine (Weight.mono_ae _ (g := fun y => 2 * ∑ p : Fin 2 × J, len (limitBoundedOperator (B i).V fun k => v p.1 p.2 * g i p.1 y k).lattice (lat (V i y) ⊔ ball θ) + θ * rk (V i y) -
    Fintype.card J * (limitBoundedOperator (B i).V (g i i y)).len θ) ?_).trans ?_
  · filter_upwards [eventually_all.2 (same i), (B i).fibre.gauss.ae_le (eventually_all.2 fun p : Fin 2 × J =>
      ((P.res i).res_mul _ (x p.1)).trans ((P.res_const _ (off' p.1 p.2) i).mul .rfl))] with y h k
    have e (p : Fin 2 × J) : ((P.res i).res (X.incl (X.const _ (off' p.1 p.2)) * x p.1) y).lattice = (limitBoundedOperator (B i).V fun k => v p.1 p.2 * g i p.1 y k).lattice := by
      rw [k p, Pi.mul_apply, Bop.lattice_mul, h, limitBoundedOperator_mul _ (.const _) (lim i p.1 y), Bop.lattice_mul]
    have d (p) := (e p).trans_le (Bop.deep_iff.1 (norm_limitBoundedOperator_le (B i).V (.of_forall fun _ => ((spreads p.1).mem p.2).1.mul (θ := 0) (col ..).1)))
    refine (dist_cols_le (Bop.deep_iff.2 <| d ·) _ pθ).trans (sub_le_sub (by simp only [e, le_refl]) ((spreads i).le_len _ (lim i i y) (fun _ => (col ..).2)
      (fun j => Finset.le_sup_of_le (Finset.mem_univ (i, j)) (e (i, j)).ge) (.of_le (Finset.sup_le fun p _ => d p))))
  rw [Weight.map_sub, Weight.map_add, Weight.const_mul, Weight.const_mul, Weight.const_mul, Weight.map_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at sum; push_cast at sum
  have n := (Fintype.card J).cast_nonneg (α := ℝ)
  linarith [mul_le_mul_of_nonneg_left (rank i) pθ.le, mul_le_mul_of_nonneg_left (long i) n]

theorem Uniform.exists_deep {𝒟 𝒬} (u : Uniform L.toG L.toSL 𝒟 𝒬) (st : Stocks S.back X) (sur : ∀ n, Surrounds X.A (r n) 𝒟) (pε : 0 < ε) :
    ∃ (tiny : Fin 2 → Rim) (ρ : Fin 2 → ℝ), (∀ n, (tiny n).centre = (r n).centre ∧ (r n).depth < (tiny n).depth ∧ ρ n ∈ Ioc 0 ε ∧
      ∃ A : Leaf.Annulus, ∀ y, ‖y - (r n).centre‖₊ ≤ Leaf.pw (tiny n).depth → y ∈ A.set 0) ∧ ∀ β > 0,
      ∃ N : Fin 2 → ℝ, (∀ n, 0 < N n) ∧ ∀ {Q : Fin 2 → Problem K (m + 1) G} {α κ : Fin 2 → ℝ} {v : Fin 2 → J → Bop K} {E : Set Site} (cE : E.Countable)
        {V : ∀ i, (B i).fibre.Pt → (B i).V.K.Sub Unit}, (∀ n, Q n ∈ 𝒬 ∧ (Q n).Fills 𝒟 (α n) (κ n) ∧ 0 ≤ κ n ∧ Disjoint (Q n).sites (X.sites ∪ E) ∧
          (Q n).Shuts L (N n) (κ n) β (tiny n) (α n) (ρ n) ∧ (Q n).Spreads (v n) ∧
            (B n).fibre.gauss.mean (rk <| V n ·) ≤ Fintype.card J * (α n + ε) ∧ ∀ i j, (Q n).Pins (N n) (κ n) β (B i).levels (B i).V (B i).fibre.gauss.mean (v n j) (V i) ε) →
        ∃ w ≥ 0, ∀ᶠ θ : ℕ in atTop, ∃ a : Matrix Unit (Fin 2 × J) X.B, (∀ u v, a u v ∈ X.ge cE (low ·.2 (.std _ fun _ => w))) ∧
          ∀ i, ((B i).fibre.gauss.mean fun y => dist (cols θ (valueAt P.annulus a i y)) (redMod θ (V i y))) ≤ 9 * Fintype.card J * ε := by
  choose μ pμ holds using P.exists_holds gen
  choose tiny ht ρ hρ p Y' bd freq H using fun n => u.exists_serves (b := S.back) Nat.AtLeastTwo.prop (sur n) (pμ n) (generic_holds (holds n)) pε
  refine ⟨tiny, ρ, fun n => ⟨(ht n).1, (ht n).2.1, hρ n, (ht n).2.2⟩, fun β pβ => ?_⟩
  choose N pN H using (H · β pβ)
  refine ⟨N, pN, fun {Q α κ v E} cE V h => ?_⟩
  choose q fills pκ dj shuts spreads rank pins using h
  choose Φ mem using fun n => (fills n).member (q n)
  obtain ⟨Y, int, sub⟩ := P.exists_interior gen
  choose w pw H using fun n => H n (Φ n) (Q n).scale_pos (pκ n)
  obtain ⟨W, big⟩ := Finite.exists_le w
  obtain ⟨C, H, pins⟩ := ((eventually_all.2 fun n => (H n Y int).and (shuts n _ _ (bd n) (freq n))).and
    (eventually_all.2 fun p : Fin 2 × Fin 2 × J => pins p.2.1 p.1 p.2.2)).exists
  refine ⟨W, (pw 0).le.trans (big 0), ?_⟩
  filter_upwards [eventually_all.2 (H · |>.1), eventually_all.2 (H · |>.2), eventually_all.2 pins, (tendsto_natCast_atTop_atTop.const_mul_atTop pε).eventually_ge_atTop 1]
    with θ H shut pins large
  choose T F H using H
  choose p flat a mem serves using fun n => st.exists_form (Q := fun _ => Q n) cE (fun _ => dj n) (pw n).le fun _ =>
    H n (mem n) ((dj n).mono_right (((S.sites_subset 4).trans (P.holds 0).sites).trans subset_union_left)) (shut n)
  choose x ge U f cU col long H using fun n => st.exists_element P gen cE (flat n).1 (flat n).2 (mem n) (serves n) sub
  exact P.exists_matrix (g := fun i n y k => f n ((B i).index ((B i).out k)) (y k)) cE (pos_of_mul_pos_right (one_pos.trans_le large) pε.le) big dj spreads ge
    (fun _ n _ => ⟨⟨_, cU n, fun _ => (col ..).on.mono sdiff_subset⟩, _, .of_forall fun _ => (col ..).deep⟩) (fun _ _ _ _ => ⟨(col ..).deep, (col ..).new⟩)
    (fun i n => (H n i).2) rank (fun n => by linarith [long n]) fun i n j => pins (i, n, j) _ _ (cU n) (fun _ => col n _) (H n i).1

end SteinbergForms.Filling.Chow
