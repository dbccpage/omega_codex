import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.ImitationSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.DestabilisingCell
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.OddSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LengthError

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Maass
open Finset hiding box
open GaussianFoundations.TestsBoundedBy (even)
open FormsAsCovers.Tuples.Stable (box)
open Ground.Cell (limit)

variable {B : Ground} {J ι κ : Type} [Countable J] [Countable ι] [Fintype κ] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} {S : Set Site} {C α η : ℝ}

theorem Ground.Cell.exists_parts (c : B.Cell 𝒮) (count : S.Countable) (n : ℕ) : ∃ Z : ℕ → c.L.Sub Unit,
    (∀ i, c.Off B.sites (Z i) ∧ On Sᶜ (Z i) ∧ rk (Z i) = (n + 1 : ℝ)⁻¹) ∧ ∀ k ≤ n + 1, rk ((range k).sup Z) = k * (n + 1 : ℝ)⁻¹ := by
  obtain ⟨E, -, r, units⟩ := Stable.exists_units (Op c.L) Set.countable_empty n
  choose X has eq using fun i => exists_ultralimit_eq (E i i).range
  choose U cU on using (has · |>.out)
  obtain ⟨f, away, -⟩ := GaussianFoundations.Nullstellensatz.Correction.exists_embedding Set.countable_empty (B.countable.union (count.preimage even.injective)) (by simp)
  replace away := away.subset
  obtain ⟨g, into⟩ := Site.exists_extend (Set.countable_iUnion cU) (f.trans even).injective.injOn
  have lies i m : On (even '' (f '' U i)) (perm g (X i m)) := On.mono (On.image (on i m) g) (by rintro _ ⟨s, m, rfl⟩; exact ⟨_, ⟨s, m, rfl⟩, (into _ (Set.mem_iUnion_of_mem i m)).symm⟩)
  have lim i : limit (c := c) (perm g <| X i ·) = perm g (E i i).range := eq i ▸ ultralimit_perm ..
  refine ⟨fun i => perm g (E i i).range, fun i => ⟨⟨_, (cU i).image f, Set.disjoint_right.2 fun _ ⟨s, _, e⟩ m => away ⟨s, e⟩ (.inl m), _, 
    ⟨fun m => On.mono (lies i m) Set.subset_union_right, fun m _ l v => keeps_iff.1 (keeps_of_lies (lies i m) ((Lift.lies_rho (c := c) l m).mono (by
      rintro _ (⟨s, rfl⟩ | ⟨s, k, rfl⟩) ⟨t, m, e⟩; exacts [by simp at e, k (even.injective e ▸ m)]))) (v ())⟩, lim i⟩,
    On.mono (Eq.subst (motive := (On (even '' (f '' U i)) ·)) (lim i) (on_ultralimit (.of_forall (lies i))))
      (by rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩ m; exact away ⟨s, rfl⟩ (.inr m)), by simp [r]⟩, fun k l => ?_⟩
  have := norm_sum_orth (OrthogonalIdempotents.iff_mul_eq.2 fun i j : Fin k => (units i i j j (by omega) (by omega)).trans (by aesop (add simp Fin.val_inj)) :
    OrthogonalIdempotents fun i : Fin k => E i i)
  refine le_antisymm (Nat.rec (by simp) (fun k ih => by grw [range_add_one, sup_insert, rk_sup_le, ih]; simp [r, add_mul, add_comm]) k) <|
    le_trans (b := rk (perm g (∑ i ∈ range k, E i i).range)) (by simp [sum_range, this, r]) (rk_mono ?_)
  refine sum_induction _ (fun x : Op c.L => perm g x.range ≤ _) (fun x y p q => le_trans ?_ (sup_le p q)) (by simp) fun i m => le_sup (f := fun i => perm g (E i i).range) m
  rw [← Hom.map_sup]; exact (perm g).mono Op.range_add_le

theorem Matches.inf {N : Lin} [Tensor N] {a : ι → κ ⊕ κ → Op N} {X Y R} (h : Matches a η X Y R) : ∃ S : Set Site, S.Countable ∧
    ∀ Z, On Sᶜ Z → (∀ i l, Keeps (a i l) Z) → Matches a (η * rk Z) (X · ⊓ Z) (Y · ⊓ Z) (R ⊓ Z.pow _) := by
  choose R' near keeps using h.commutes
  obtain ⟨⟨S, cS, s⟩, T, cT, t⟩ := And.intro (exists_on_family (Sum.elim X Y)) (exists_on_family (Option.elim · R R'))
  refine ⟨_, cS.union cT, fun Z z k => ?_⟩
  have x l : On (S ∪ T) (X l) := On.mono (s (.inl l)) Set.subset_union_left; have y l : On (S ∪ T) (Y l) := On.mono (s (.inr l)) Set.subset_union_left
  have r : On (S ∪ T) R := On.mono (t none) Set.subset_union_right
  have on {X : κ → N.Sub Unit} (h : ∀ l, On (S ∪ T) (X l)) : On (S ∪ T) (box X) := by unfold box; in_class
  have eq {α : Type} [Fintype α] (X : α → N.Sub Unit) : box (X · ⊓ Z) = box X ⊓ Z.pow α := by ext; simp [forall_and]
  have le {α : Type} [Fintype α] {P Q P' Q' : N.Sub α} (h : exc P Q ≤ η) (p : On (S ∪ T) P) (q : On (S ∪ T) Q) (a : P' ≤ P ⊓ Z.pow α) (b : Q ⊓ Z.pow α ≤ Q') : exc P' Q' ≤ η * rk Z := by
    grw [excess_mono₃ a b, excess_inf_pow₃ ⟨_, p, z⟩ ⟨_, q, z⟩, h]; exact rk_nonneg Z
  exact ⟨eq X ▸ inf_le_inf_right _ h.low, eq Y ▸ inf_le_inf_right _ h.high, le h.total (on fun _ => y _) (by in_class) (eq _).le (map_inf_pow ⟨_, r, z⟩ _).ge,
    le h.onto (on fun _ => y _) (by in_class) (eq _).le (map_inf_pow ⟨_, r, z⟩ _).ge, le h.injective (by in_class) (on fun _ => x _) (fun _ => by simp +contextual) (eq _).ge,
    le h.single (by in_class) (on fun _ => x _) (fun _ => by simp +contextual) (eq _).ge, fun i => ⟨_, le (near i) r (On.mono (t (some i)) Set.subset_union_right) le_rfl le_rfl,
      fun v m => ⟨keeps i v m.1, Lin.Sub.mem_pow.2 fun l => keeps_iff.1 (k i l) _ (Lin.Sub.mem_pow.1 m.2 l)⟩⟩⟩

theorem Tuple.Test.on_cut {V : Tuple A} (t : V.Test C) (pos : 0 ≤ C) {c : B.Cell 𝒮} {X Y} (x : V.IsLimit c X) (y : V.IsLimit c Y) (l : X ≤ Y) : ∃ S : Set Site, S.Countable ∧
    ∀ {n : ℕ} {Z : ℕ → _}, (∀ i, c.Off B.sites (Z i) ∧ On Sᶜ (Z i) ∧ rk (Z i) = (n + 1 : ℝ)⁻¹) → (∀ k ≤ n + 1, rk ((range k).sup Z) = k * (n + 1 : ℝ)⁻¹) →
    (∀ i, rk (Y ⊓ Z i) - rk (X ⊓ Z i) = (rk Y - rk X) * (n + 1 : ℝ)⁻¹ ∧ irregularity (c.lim A V.d) (X ⊓ Z i) (Y ⊓ Z i) = irregularity (c.lim A V.d) X Y * (n + 1 : ℝ)⁻¹) ∧
      |t.on c X Y - ∑ i ∈ range (n + 1), t.on c (X ⊓ Z i) (Y ⊓ Z i)| ≤ 2 * C * irregularity (c.lim A V.d) X Y := by
  obtain ⟨⟨S, cS, s⟩, T, -, cT, d⟩ := And.intro (exists_on_family (cond · X Y)) (Nominal.lies (c.lim A V.d)).exists_countable
  refine ⟨_, cS.union cT, fun {n Z} z full => ?_⟩
  have p : On (S ∪ T) X := On.mono (s true) Set.subset_union_left; have q : On (S ∪ T) Y := On.mono (s false) Set.subset_union_left
  replace d := d.mono (Set.subset_union_right (s := S))
  have size i {W : c.L.Sub Unit} (w : On (S ∪ T) W) := (Indep.rk_inf ⟨_, w, (z i).2.1⟩).trans (congrArg _ (z i).2.2)
  have irr i : irregularity (c.lim A V.d) (X ⊓ Z i) (Y ⊓ Z i) = irregularity (c.lim A V.d) X Y * (n + 1 : ℝ)⁻¹ := by
    have e := Stable.on_img d q
    simp only [irregularity, excess_eq_rank_sub_rank_inf₂, Stable.img_inf d q (z i).2.1, ← inf_inf_distrib_right, size i p, size i q, size i e, size i (Class.inf _ e p), size i (Class.inf _ q p)]; ring
  refine ⟨fun i => ⟨by rw [size i p, size i q, sub_mul], irr i⟩, ?_⟩
  obtain ⟨u, -, h⟩ := t.on_upper c
  have far k : On (S ∪ T)ᶜ ((range k).sup Z) ∧ V.IsLimit c ((range k).sup Z) := sup_induction (p := fun P => On _ P ∧ V.IsLimit c P) ⟨Class.bot _, .bot⟩
    (fun _ a _ b => ⟨Class.sup _ a.1 b.1, a.2.sup b.2⟩) fun i _ => ⟨(z i).2.1, (z i).1.isLimit⟩
  let W k := X ⊔ Y ⊓ (range k).sup Z
  have rank k (o : k ≤ n + 1) : rk (W k) = rk X + k * (n + 1 : ℝ)⁻¹ * (rk Y - rk X) := by simpa [full k o] using rk_sup_inf_pow ⟨_, q, (far k).1⟩ ⟨_, p, (far k).1⟩ l
  have key k (o : k ≤ n + 1) : letI s := ∑ i ∈ range k, t.on c (X ⊓ Z i) (Y ⊓ Z i); letI e := 2 * C * irregularity (c.lim A V.d) X Y * (k * (n + 1 : ℝ)⁻¹)
      s - e ≤ t.on c X (W k) ∧ u X (W k) ≤ s + e := by
    induction k with
    | zero =>
      have := (h x x le_rfl).1.2; grw [irregularity_le_rk] at this
      simp [W]; constructor <;> linarith [abs_le.1 (t.abs_on x x le_rfl)]
    | succ k ih =>
      have a := y.inf (z k).1.isLimit; have b : V.IsLimit c (W k) := x.sup (y.inf (far k).2)
      have up : W (k + 1) = Y ⊓ Z k ⊔ W k := by
        simp only [W, range_add_one, sup_insert, inf_comm Y, ← sup_left_comm X]
        exact congrArg _ (by simpa using sup_inf_pow (Indep.symm ⟨_, q, (z k).2.1⟩) (Indep.symm ⟨_, q, (far k).1⟩))
      have down : X ⊓ Z k = Y ⊓ Z k ⊓ W k := eq_of_le_of_rk_le (le_inf (inf_le_inf_right _ l) (inf_le_left.trans le_sup_left)) <| by
        have := up ▸ rank _ o; push_cast at this; linarith [rk_sup_add_inf (Y ⊓ Z k) (W k), rank k (by omega), size k p, size k q]
      have flaw : irregularity (c.lim A V.d) (W k) (Y ⊓ Z k ⊔ W k) ≤ irregularity (c.lim A V.d) (X ⊓ Z k) (Y ⊓ Z k) := by
        obtain ⟨_, real, e⟩ := a
        have keeps : img (c.lim A V.d) (Y ⊓ Z k) ≤ Y ⊓ Z k := e ▸ FormsAsCovers.Summit.Prime.Tuple.IsTrue.keeps_limit V.d_mem V.d_lies real
        rw [down, irregularity, irregularity]; grw [← excess_mono₃ (img_mono (le_sup_left (a := Y ⊓ Z k))) (le_refl (W k))]
        rw [excess_eq_rank_sub_rank_inf₂ (img ..), excess_eq_rank_sub_rank_inf₂ (img ..), ← inf_assoc (img ..), inf_eq_left.2 keeps]; linarith [rk_sup_add_inf (Y ⊓ Z k) (W k)]
      have iso := t.on_iso a b; have high := (h b (a.sup b) le_sup_right).1.2
      grw [← down, flaw, irr] at iso; grw [flaw, irr] at high
      rw [up, sum_range_succ]; push_cast
      constructor <;> linarith [ih (by omega), abs_le.1 iso, (t.on_add x b (a.sup b) le_sup_left le_sup_right).1, (h x b le_sup_left).2 _ (a.sup b) le_sup_right]
  have one : ((n + 1 : ℕ) : ℝ) * (n + 1 : ℝ)⁻¹ = 1 := by push_cast; field_simp
  specialize key _ le_rfl
  rw [show W (n + 1) = Y from eq_of_le_of_rk_le (sup_le l inf_le_left) (by rw [rank _ le_rfl, one]; simp), one] at key
  exact abs_le.2 ⟨by linarith, by linarith [(h x y l).1.1]⟩

theorem decide_of_small {N : Type} {V : N → Tuple A} {t : ∀ n, (V n).Test C} (C0 : 0 ≤ C) (η0 : 0 < η) {k s r} {a : N → ι → Op A.L} (letters : ∀ l i, a l i ∈ (V l).ops ∧ Lies B.sites (a l i))
    (d : Decide A V (t · |>.t) a η α k s (r + 2 / η)) : Decide A V (t · |>.t) a η (α + 4 * C * η) k s r false := by
  intro I κ _ _ n 𝒰 c π e X Y P P' R T U m few mem ⟨within, big, _⟩ good cT dT above pos size reg cU sub rel
  have r0 := pos_of_mul_pos_left (one_pos.trans_le big) pos.le
  have x l : (V (n l)).IsLimit _ _ := ⟨_, (good l).1, rfl⟩; have y l : (V (n l)).IsLimit _ _ := ⟨_, (good l).2.1, rfl⟩
  have le l : limit (X l) ≤ limit (Y l) := ultralimit_mono₄ (.of_forall (good l).2.2)
  choose S cS cut using fun l => (t (n l)).on_cut C0 (x l) (y l) (le l)
  obtain ⟨S₀, c₀, rel⟩ := rel.inf
  obtain ⟨j, lo, hi⟩ : ∃ j : ℕ, j * η ≤ m ∧ m ≤ (j + 1) * η :=
    ⟨_, (le_div_iff₀ η0).1 (Nat.floor_le (by positivity)), (div_le_iff₀ η0).1 (Nat.lt_floor_add_one _).le⟩
  obtain ⟨S₁, c₁, on⟩ := exists_on_family (Sum.elim (limit <| P ·) (limit <| P' ·))
  obtain ⟨Z, z, full⟩ := c.exists_parts ((c₀.union c₁).union (Set.countable_iUnion cS)) j
  have far {T} (l : T ⊆ S₀ ∪ S₁ ∪ ⋃ l, S l) i := On.mono (z i).2.1 (Set.compl_subset_compl.2 l)
  choose part sum using fun l => cut l (Z := Z) (fun i => ⟨(z i).1.along (e l), far (Set.subset_union_of_subset_right (Set.subset_iUnion S l) _) i, (z i).2.2⟩) full
  have based {α : Type} [Finite α] {T U} {W : c.L.Sub α} (l : T ⊆ U) : c.based T W → c.based U W := .imp fun _ => .imp_left (·.mono l)
  have off {W} (w : c.IsSub T W) i : c.Off B.sites (limit W ⊓ Z i) := let ⟨_, u, d, b⟩ := (z i).1
    ⟨_, cT.union u, dT.union_right d, Class.inf _ (based Set.subset_union_left ⟨_, w, rfl⟩) (based Set.subset_union_right b)⟩
  have each i := Decide.limit d n c π e (m := m * (j + 1 : ℝ)⁻¹) (by simpa only [(z i).2.2, mul_assoc] using! rel (Z i) (far (fun _ m => .inl (.inl m)) i) fun o l =>
      let ⟨_, real, eq⟩ := ((z i).1.along (e l)).isLimit (V := V (n l)); eq ▸ FormsAsCovers.Summit.Prime.Tuple.IsTrue.keeps_limit (letters _ o).1 (letters _ o).2 real) few mem
    ⟨within.mono r0 (le_add_of_nonneg_right (by positivity)), by
      field_simp; obtain rfl | p := j.eq_zero_or_pos; · push_cast; nlinarith
      nlinarith [show (1 : ℝ) ≤ j from mod_cast p], show _ ≤ _ by field_simp; linarith⟩ (by positivity)
    (let ⟨_, u, _, b⟩ := (z i).1; ⟨_, cU.union u, Class.inf _ (based Set.subset_union_left ⟨_, sub, rfl⟩) (Class.pow _ (based Set.subset_union_right b))⟩)
    (fun l => ⟨(x l).inf ((z i).1.along (e l)).isLimit, (y l).inf ((z i).1.along (e l)).isLimit, inf_le_inf_right _ (le l), _, _, off (above l).1 i, off (above l).2.1 i,
      inf_le_inf_right _ (above l).2.2.1, (inf_inf_distrib_right ..).ge.trans (inf_le_inf_right _ (above l).2.2.2.1), by
        have o := far (T := S₁) (fun _ m => .inl (.inr m)) i
        grw [← (above l).2.2.2.2, ← (z i).2.2]; exact le_of_eq (by simpa using excess_inf_pow₃ ⟨_, on (.inr l), o⟩ ⟨_, on (.inl l), o⟩)⟩)
    ((sum_congr rfl fun l _ => (part l i).1).trans_le (by grw [← sum_mul, ← mul_assoc, ← size]; rfl))
    ((sum_congr rfl fun l _ => (part l i).2).trans_le (by grw [← sum_mul, ← mul_assoc, ← reg]; rfl))
  have total := sum_le_sum (s := range (j + 1)) fun i _ => each i
  rw [sum_add_distrib, sum_comm, sum_comm (s := range _), sum_const, card_range, show (j + 1) • (α * (m * (j + 1 : ℝ)⁻¹)) = α * m by simp; field_simp] at total
  have near (f : κ → κ ⊕ κ) := abs_le.1 ((abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun l _ => sum (f l)))
  simp only [Tuple.Test.on_limit _ (good _).1 (good _).2.1 (good _).2.2, sum_sub_distrib, ← mul_sum] at near
  rw [Fintype.sum_sum_type] at reg; simp only [Tuple.cellKoszulLength] at reg
  linear_combination total + (near .inl).1 + (near .inr).2 + 2 * C * reg

theorem areDeterminedTests_of_small {N : Type} {V : N → Tuple A} {t : ∀ n, (V n).Test C} (C0 : 0 ≤ C) (η0 : 0 < η)
    (h : ∀ k s r, ∃ a : N → ι → Op A.L, (∀ l i, a l i ∈ (V l).ops ∧ Lies B.sites (a l i)) ∧ Decide A V (t · |>.t) a η α k s r) : AreDeterminedTests A t ι η (α + 4 * C * η) := fun k s r =>
  (h k s (r + 2 / η)).imp fun _ d => ⟨d.1, decide_of_small C0 η0 d.1 d.2⟩

end FormsAsCovers.Summit.Prime
