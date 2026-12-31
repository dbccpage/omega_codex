import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.RanksOnThinStars
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.GeneralSubspace

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Stars

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P ι J E : Type} [MulAction G P] [Fintype ι] [Fintype J] [Fintype E] {R Q : Set Site} {δ r : ℝ}

theorem Cuts.excess_le_three_mul_card {T : Factors Ω ι} {t x z z' N : Ω.Sub Unit} {Z : E → Ω.Sub Unit} (c : Cuts T t) (n : Plain T N) (p : ∀ e, Plain T (Z e)) (q : Plain T z)
    (l : x ≤ t) (spans : exc t (x ⊔ z) ≤ δ) (const : exc (t ⊓ N) (x ⊓ N ⊔ z) ≤ δ) (inj : exc (x ⊓ z) z' ≤ 2 * δ)
    (each : ∀ e, exc (x ⊓ (Z e ⊔ z)) (Z e ⊔ z') ≤ 2 * δ) :
    exc (x ⊓ (N ⊔ univ.sup Z ⊔ z)) (N ⊔ univ.sup Z ⊔ z') ≤ 3 * (1 + Fintype.card E) * δ := by
  let A := N ⊔ univ.sup Z ⊔ z'
  have edge (e) : exc (t ⊓ Z e) (x ⊓ A ⊔ z) ≤ δ + 2 * δ := by
    refine (excess_triangle₄ _ ((x ⊔ z) ⊓ (Z e ⊔ z)) _).trans (add_le_add ?_ ?_)
    · grw [excess_inf_inf, spans, excess_eq_zero₂.2 le_sup_left, add_zero]
    rw [sup_comm x, sup_inf_assoc_of_le _ le_sup_right, sup_comm z]
    grw [excess_sup_right_le, excess_inf_le₂, excess_eq_zero₂.2 inf_le_left, zero_add, ← each e]
    exact excess_mono₃ le_rfl (sup_le_sup_right (le_sup_of_le_right (le_sup (mem_univ e))) _)
  have a := (excess_mono₃ (inf_le_inf_right _ l) le_rfl).trans ((c.exc_inf_sup_le_add_sum (s := univ) n p q le_sup_right).trans <|
    add_le_add ((excess_mono₃ le_rfl (by gcongr; exact le_sup_of_le_left le_sup_left)).trans const) (sum_le_sum fun e _ => edge e))
  have b : exc (x ⊓ (x ⊓ A ⊔ z)) A ≤ 2 * δ := by
    grw [sup_comm, ← inf_sup_assoc_of_le _ inf_le_left, excess_sup_le₂, excess_eq_zero₂.2 (inf_le_right (b := A)), add_zero, ← inj]
    exact excess_mono₃ le_rfl le_sup_right
  exact (excess_le_add_inf₂ inf_le_left ..).trans ((add_le_add a b).trans_eq (by simp; ring))

variable [Complete Ω] {S : Variety Ω G P} {U V Z : Tuple Ω G P ι} {ψ : ι → Cell G}

def StarFamily.of (U : Tuple Ω G P ι) (L : J → Tuple Ω G P ι) (u : ∀ i, U.frame i ∈ S.frames) (m : ∀ j i, (L j).frame i ∈ S.frames)
    (d : ∀ j, Disjoint U.sites (L j).sites) (p : Pairwise fun j k => Disjoint (L j).sites (L k).sites) : StarFamily ι J S :=
  ⟨Option.elim' U L, Option.rec u m, by rintro (_ | j) (_ | k) n; exacts [(n rfl).elim, d k, (d j).symm, p (by simpa using n)]⟩

namespace StarFamily
variable (B : StarFamily ι J S) (s : Finset J) {Λ : Type*} {l : Filter Λ} {α : Λ → J → ι → Cell G} {j : J}

def vol : ℝ := ∏ i, G.vol (B.width s i)

set_option linter.unusedSectionVars false

theorem width_pos (i) : (B.width s i).Pos := (Frame.width_pos _).add (sum_nonneg fun _ _ => (Frame.width_pos _).le)
theorem le_width (i) : (B.root i).width ≤ B.width s i := le_add_of_nonneg_right (sum_nonneg fun _ _ => (Frame.width_pos _).le)
theorem width_eq (i) : B.width s i = ((B.T none).frame i).width + ∑ j ∈ s, ((B.T j).frame i).width := by rw [← sum_coe_sort]; rfl

theorem on_top (root : (B.T none).sites ⊆ Q) (h : ∀ k ∈ s, (B.T k).sites ⊆ Q) (α) : On Q (B.top s) ∧ On Q (B.starDiagonals s α) :=
  ⟨Class.inf _ (On.mono (Tuple.on_space _) root) (Class.finsetInf _ fun k m => On.mono (Tuple.on_space _) (h k m)),
    Class.finsetSup _ fun k m => on_hang root (h k m)⟩

section
variable [DecidableEq J]

theorem top_insert : B.top (insert j s) = (B.T j).space ⊓ B.top s := by rw [top, inf_insert, inf_left_comm, top]
theorem diagonalSum_insert (α) : B.starDiagonals (insert j s) α = hang (B.T none) (B.T j) (α j) ⊔ B.starDiagonals s α := sup_insert

theorem unit_insert (n : j ∉ s) (α) : B.unit (insert j s) α = (B.T j).unit * (∏ i, (α j i).area) * B.unit s α := by
  rw [unit_eq, prod_insert n, mul_left_comm, unit_eq]

end

variable (thin : ∀ j i, Tendsto (α · j i) l G.thin)
include thin

theorem eventually_le_exc_ties_insert [DecidableEq J] (n : j ∉ s) (root : (B.T none).sites ⊆ Q) (h : ∀ k ∈ s, (B.T k).sites ⊆ Q) (lt : r < B.vol s) :
    ∀ᶠ x in l, ∀ᶠ p in atTop, ∀ C, General (B.T j) (α x j) Q p C → r * B.unit (insert j s) (α x) ≤ exc (C ⊓ B.top s) (B.starDiagonals (insert j s) (α x)) := by
  obtain ⟨θ, one, pos, lt⟩ := ((eventually_ge_nhds one_pos).and ((Continuous.tendsto' (f := fun θ : ℝ => ∏ i, θ * G.vol (B.width s i))
    (by fun_prop) 1 _ (by simp [vol])).eventually_const_le lt)).exists_lt
  have V (i) := G.vol_pos (B.width_pos s i)
  filter_upwards [B.thin_pos (insert j s) thin, eventually_all.2 (B.thin_star s · thin),
    eventually_all.2 fun i => (thin j i).eventually (Cell.thin_ne_zero.and (S.thin_fits (B.mem j i))),
    eventually_all.2 fun i => (B.tendsto_vol s i thin (-S.bound)).eventually_const_lt (mul_lt_of_lt_one_left (V i) one)] with x u star fit big
  have a (i) := mul_pos ((B.T j).frame i).unit_pos (Cell.area_pos.2 (fit i).1)
  filter_upwards [eventually_all.2 fun i => eventually_le_excess (star i).2 (fit i).2 <| mul_lt_mul_of_pos_left
    ((mul_lt_mul_of_pos_left (big i) (star i).1).trans_eq (by simp only [neg_smul, ← sub_eq_add_neg, unitAt]; ring)) (a i)]
  rintro p le _ ⟨H, D, rfl, d, k⟩
  have sub (i) : (B.root i).sites ∪ ⋃ k, (B.leaves s i k).sites ⊆ Q ∩ B.sitesAt i := Set.union_subset
    (Set.subset_inter ((Tuple.subset_sites ..).trans root) (B.subset_sitesAt ..))
    (Set.iUnion_subset fun k => Set.subset_inter ((Tuple.subset_sites ..).trans (h _ k.2)) (B.subset_sitesAt ..))
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff] at sub
  have far (i j) := (k i).1.off.mono_left (Set.inter_subset_left (t := B.sitesAt j))
  obtain ⟨K, e, room⟩ := B.exists_rooms Set.countable_empty (by simp)
  rw [diagonalSum_insert, top_eq, ties_eq_sup_starRelationsAt, hang, ← inf_inf, ← sup_sup, excess_finsetInf (R := fun i => H i ∪ Q ∩ B.sitesAt i)
    (fun a b n => .union_left ((d n).union_right (far ..).symm) ((far ..).union_right
      ((e n).mono (Set.inter_subset_right.trans (room a).subset) (Set.inter_subset_right.trans (room b).subset))))]
  · refine le_trans ((mul_le_mul_of_nonneg_right lt u.le).trans_eq ?_) (prod_le_prod₀
      (fun i _ => mul_nonneg (a i).le (mul_nonneg (star i).1.le (mul_nonneg pos (V i).le))) fun i _ => le i _ _ (k i).1.subset
        ((far i i).symm.mono_right (sub i).1) (fun _ => (far i i).symm.mono_right ((sub i).2 _)) (k i).2.1 (k i).2.2.1 (k i).2.2.2.2)
    rw [B.unit_insert s n]; simp only [unit, Tuple.unit, prod_mul_distrib]; ring
  intro i _
  have a := (sub i).1.trans (Set.subset_union_right (s := H i)); have b (k) := ((sub i).2 k).trans (Set.subset_union_right (s := H i))
  exact ⟨Class.inf _ (On.inl (k i).2.1) (Class.inf _ (On.mono (Frame.on_space _) a) (Class.finsetInf _ fun _ _ => On.mono (Frame.on_space _) (b _))),
    Class.sup _ (on_D a ((k i).1.subset.trans Set.subset_union_left)) (Class.finsetSup _ fun _ _ => on_D a (b _))⟩

variable [IsRich Ω] [S.Smooth] [Tight S]

theorem tendsto_top : Tendsto (fun x => exc (B.top s) (B.starDiagonals s (α x)) / B.unit s (α x)) l (𝓝 (B.vol s)) := by
  obtain ⟨U, u⟩ := exists_fresh S Set.countable_empty (B.width_pos s)
  simpa [Probe.rel, U.rk_space, u.width, U.unit_pos.ne', vol] using B.tendsto_excess₂ (E := Empty) (v := nofun) (p := ⟨nofun, nofun, nofun, nofun⟩) s thin
    Set.countable_empty (by simp) u nofun (Class.top _) (Class.bot _)

theorem tendsto_hang (off : ∀ j, Disjoint Z.sites (B.T j).sites) (u : Fresh S Z.sites U (B.width s))
    (f : ∀ i, S.Fits (Z.frame i) (ψ i) ∧ S.Fits (B.root i) (ψ i)) :
    Tendsto (fun x => exc (B.top s) (hang (B.T none) Z ψ ⊔ B.starDiagonals s (α x)) / B.unit s (α x)) l (𝓝 (exc U.space (hang U Z ψ) / U.unit)) := by
  simpa [Probe.rel] using B.tendsto_excess₂ (E := Unit) (v := fun _ => none) (p := ⟨fun _ => Z, fun _ => ψ, fun _ i => ⟨1, by simpa using (f i).1⟩, fun _ => le_rfl⟩) s thin
    Z.countable off u (fun _ => ⟨(f · |>.2.wide), nofun⟩) (Class.top _) (Class.bot _)

end StarFamily

variable [IsRich Ω] [S.Smooth] [Tight S]

theorem excess_div_unit_le_of_narrow_leaf {w w'} (u : Fresh S Z.sites U w) (v : Fresh S Z.sites V (w + w')) (p : ∀ i, (w' i).Pos)
    (f : ∀ i, S.Fits (Z.frame i) (ψ i) ∧ S.Fits (U.frame i) (ψ i)) : exc U.space (hang U Z ψ) / U.unit ≤ exc V.space (hang V Z ψ) / V.unit := by
  obtain ⟨L, l⟩ := exists_fresh S (Z.countable.union U.countable) p
  obtain ⟨z, d⟩ := Set.disjoint_union_left.1 l.off
  let B := StarFamily.of U (fun _ : Unit => L) u.mem (fun _ => l.mem) (fun _ => d) Subsingleton.pairwise
  have off : ∀ j, Disjoint Z.sites (B.T j).sites := Option.rec u.off fun _ => z
  refine ge_of_tendsto (B.tendsto_hang {()} (α := fun α _ _ => α) (fun _ _ => tendsto_id) off
    { v with width i := by simp [StarFamily.width_eq, B, StarFamily.of, v.width, u.width, l.width] } f) ?_
  filter_upwards [B.thin_pos {()} (α := fun α _ _ => α) fun _ _ => tendsto_id, eventually_all.2 fun i => S.thin_fits (l.mem i)] with α pos fit
  obtain ⟨H, e, room⟩ := B.exists_rooms Z.countable off
  replace e : Pairwise fun i j => Disjoint (H i ∪ (Z.frame i).sites) (H j ∪ (Z.frame j).sites) := fun i j n => by
    sites [e n, Z.disjoint n, (room i).off, (room j).off, Z.subset_sites i, Z.subset_sites j]
  have sub (i j) := ((B.subset_sitesAt i j).trans (room i).subset).trans (Set.subset_union_left (t := (Z.frame i).sites))
  have o (i) := And.intro (On.mono (U.frame i).on_space (sub i none)) (on_D (T := U.frame i) (ψ := ψ i) (sub i none) Set.subset_union_right)
  have := prod_le_prod₀ (s := univ) (fun i _ => mul_nonneg (mul_nonneg (Frame.unit_pos _).le α.area_nonneg) (exc_nonneg ..)) fun i _ =>
    mul_excess_le_excess_inf_sup (f i).2 (f i).1 (u.off.symm.mono (U.subset_sites i) (Z.subset_sites i)) (fit i) (d.symm.mono (L.subset_sites i) (U.subset_sites i))
      (z.symm.mono (L.subset_sites i) (Z.subset_sites i))
  rw [prod_mul_distrib, prod_mul_distrib, ← excess_finsetInf e fun i _ => o i, ← excess_finsetInf e fun i _ =>
    ⟨Class.inf _ (On.mono (L.frame i).on_space (sub i (some ()))) (o i).1,
      Class.sup _ (o i).2 (on_D (T := U.frame i) (Z := L.frame i) (sub i none) (sub i (some ())))⟩] at this
  rw [le_div_iff₀ pos, StarFamily.unit_eq, prod_singleton, StarFamily.top, StarFamily.starDiagonals, inf_singleton, sup_singleton, inf_comm]
  refine le_of_eq_of_le ?_ (this.trans_eq (congrArg₂ exc inf_inf sup_sup))
  exact (mul_assoc ..).symm.trans ((congrArg (· * _) (div_mul_cancel₀ _ U.unit_pos.ne')).trans (mul_comm ..))

theorem StarFamily.thin_narrow [DecidableEq J] (B : StarFamily ι J S) (s : Finset J) {Λ : Type*} {l : Filter Λ} {α : Λ → J → ι → Cell G}
    (thin : ∀ j i, Tendsto (α · j i) l G.thin) (off : ∀ j, Disjoint R (B.T j).sites) {j : J} (n : j ∉ s) (sub : R ⊆ Q) (root : (B.T none).sites ⊆ Q)
    (h : ∀ k ∈ s, (B.T k).sites ⊆ Q) (lt : B.vol (insert j s) - B.vol s < δ) {p : Probe ι E R S} 
    (b : ∀ e i, S.Fits ((p.Z e).frame i) (p.ψ e i) ∧ S.Fits (B.root i) (p.ψ e i))
    {N : Ω.Sub Unit} (o : On R N) : ∀ᶠ x in l, ∀ᶠ q in atTop, ∀ C, General (B.T j) (α x j) Q q C →
      letI z := B.starDiagonals (insert j s) (α x); letI ε := δ * B.unit (insert j s) (α x); letI Z := p.rel N fun _ => B.T none
      exc (B.top (insert j s)) (C ⊓ B.top s ⊔ z) ≤ ε ∧ exc (C ⊓ B.top s ⊓ (Z ⊔ z)) (Z ⊔ B.starDiagonals s (α x)) ≤ 3 * (1 + Fintype.card E) * ε := by
  have w : B.width (insert j s) = B.width s + fun i => ((B.T j).frame i).width := by ext1; simp [width_eq, n]; abel
  have pos : 0 < δ := (sub_nonneg.2 <| prod_le_prod₀ (fun i _ => (G.vol_pos (B.width_pos s i)).le) fun i _ =>
    G.vol_mono (B.width_pos s i).le (w ▸ le_add_of_nonneg_right (Frame.width_pos _).le)).trans_lt lt
  obtain ⟨r, lo, hi⟩ := exists_between (sub_lt_comm.1 lt)
  have step {Z : Ω.Sub Unit} {a b} (x : Tendsto (fun x => exc (B.top s) (Z ⊔ B.starDiagonals s (α x)) / B.unit s (α x)) l (𝓝 a))
      (y : Tendsto (fun x => exc (B.top (insert j s)) (Z ⊔ B.starDiagonals (insert j s) (α x)) / B.unit (insert j s) (α x)) l (𝓝 b)) (le : a ≤ b) :=
    (x.sub y).eventually_le_const ((sub_nonpos.2 le).trans_lt pos)
  choose U u using fun e s => exists_fresh S (p.Z e).countable (B.width_pos s)
  have t (e s) := B.tendsto_hang s thin (off · |>.mono_left (p.sites e)) (u e s) (b e)
  filter_upwards [B.thin_pos s thin, B.thin_pos (insert j s) thin, B.eventually_le_exc_ties_insert s thin n root h hi,
    (B.tendsto_top (insert j s) thin).eventually_le_const (sub_lt_iff_lt_add.1 lo),
    step (Z := ⊥) (a := B.vol s) (b := B.vol (insert j s)) (by simpa using B.tendsto_top _ thin) (by simpa using B.tendsto_top _ thin)
      (prod_le_prod₀ (fun i _ => (G.vol_pos (B.width_pos s i)).le) fun i _ =>
        G.vol_mono (B.width_pos s i).le (w ▸ le_add_of_nonneg_right (Frame.width_pos _).le)),
    eventually_all.2 fun e => step (t e _) (t e _) (excess_div_unit_le_of_narrow_leaf (u e s) (w ▸ u e _) (fun _ => Frame.width_pos _) fun i =>
      ⟨(b e i).1, (b e i).2.of_width_le ((u e s).mem i) ((u e s).width i ▸ B.le_width s i)⟩)] with x u0 u1 big small zero edge
  filter_upwards [big] with q big C g
  obtain ⟨c, le, rank⟩ := g.spec
  obtain ⟨ot, oz⟩ := B.on_top s root h (α x)
  replace le : C ⊓ B.top s ≤ B.top (insert j s) := B.top_insert s ▸ inf_le_inf_right _ le
  have add (Z) := excess_add_excess₂ (B.top (insert j s)) (C ⊓ B.top s) Z
  simp only [sup_of_le_left le] at add
  have spans : exc (B.top (insert j s)) (C ⊓ B.top s ⊔ B.starDiagonals (insert j s) (α x)) ≤ δ * B.unit (insert j s) (α x) := by
    linarith [add (B.starDiagonals (insert j s) (α x)), big C g, (div_le_iff₀ u1).1 small]
  have key {Z : Ω.Sub Unit} (z : On Q Z) (h : exc (B.top s) (Z ⊔ B.starDiagonals s (α x)) / B.unit s (α x) -
      exc (B.top (insert j s)) (Z ⊔ B.starDiagonals (insert j s) (α x)) / B.unit (insert j s) (α x) ≤ δ) :
      exc (C ⊓ B.top s ⊓ (Z ⊔ B.starDiagonals (insert j s) (α x))) (Z ⊔ B.starDiagonals s (α x)) ≤ 2 * (δ * B.unit (insert j s) (α x)) := by
    have e := excess_sub_excess_sup (C ⊓ B.top s) (Z ⊔ B.starDiagonals s (α x)) (Z ⊔ B.starDiagonals (insert j s) (α x))
    have m := excess_inf_sup_eq_mul₆ c (Class.bot _) ot (Class.sup _ z oz) disjoint_compl_left
    rw [bot_sup_eq, excess_bot₂] at m
    rw [sup_of_le_right (sup_le_sup_left (show B.starDiagonals s (α x) ≤ B.starDiagonals (insert j s) (α x) from sup_mono (subset_insert ..)) Z), m] at e
    rw [sub_le_comm, le_div_iff₀ u1, sub_mul] at h
    nth_rw 1 [B.unit_insert s n, ← rank, mul_left_comm, div_mul_cancel₀ _ u0.ne'] at h
    linarith [add (Z ⊔ B.starDiagonals (insert j s) (α x)), (excess_mono₃ le_rfl (sup_le_sup_left (le_sup_right (a := Z)) _)).trans spans]
  refine ⟨spans, (B.cuts _).excess_le_three_mul_card (B.plain_off off o) (fun e => B.plain_hang off (p.sites e) ..) (B.plain_starDiagonals ..) le spans ?_
    (by simpa using key (Class.bot _) zero) fun e => key (on_hang root ((p.sites e).trans sub)) (edge e)⟩
  have far (s) := B.on_top s (off none).subset_compl_left (fun k _ => (off k).subset_compl_left) (α x)
  have a := Class.inf _ (On.mono c (Set.compl_subset_compl.2 sub)) (far s).1
  refine le_trans (excess_mono₃ le_rfl ?_) ((excess_inf_right_le _ _ N).trans spans)
  rw [(On.indep_compl o a).symm.sup_inf (On.indep_compl o (far _).2).symm]; exact sup_le_sup_left inf_le_left _

end SteinbergForms.Minors.Modules
