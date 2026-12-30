import Gln.GaussianModel.Varieties.Pascal.Diagonal

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Nullstellensatz Filter Topology RankTwoForms.Planes Set
open Maass (Scale AllFields)
open GaussianFoundations.Sheaf (box)

variable {τ : Scale} {L : Lin} {α μ : Type} [Finite α] {T : Set (Option Site × Mark)} {ε δ : ℝ}

inductive Poly (T : Set (Option Site × Mark)) : ((Option Site × Mark → L.Sub Unit) → L.Sub Unit) → Prop
  | bot : Poly T fun _ => ⊥
  | var {g} : g ∈ T → Poly T fun X => X g
  | sup {f g} : Poly T f → Poly T g → Poly T fun X => f X ⊔ g X
  | inf {f g} : Poly T f → Poly T g → Poly T fun X => f X ⊓ g X

theorem Poly.mem {f} (h : Poly T f) (C : Class L) {X} (m : ∀ g ∈ T, C (X g)) : C (f X) := by
  induction h <;> simp only [*, C.bot, C.sup, C.inf]

def link (c : ℕ) (j : Site) (X : Option Site × Mark → L.Sub Unit) : L.Sub Unit := diagonal (grid (X ⟨none, ·⟩) (c ^ 2)) (grid (X ⟨j, ·⟩) (c ^ 2)) (c ^ 2) c

theorem poly_link (c) {j : Site} (h : ∀ m ∈ tripod, (none, m) ∈ T ∧ (some j, m) ∈ T) : Poly T (link (L := L) c j) :=
  diagonal_rel (X' := fun _ _ => ()) (Y' := fun _ _ => ()) _ _ (fun f _ => Poly T f) .bot .sup .inf fun _ _ m => (h (_, _) (by exact m)).imp .var .var

def carried (c : ℕ) (u : Finset Site) (m : Mark) (X : Option Site × Mark → L.Sub Unit) : L.Sub Unit :=
  u.sup fun j => (X (j, m) ⊓ X (none, none, (c : ℝ)⁻¹) ⊔ link c j X) ⊓ X (j, none, (c : ℝ)⁻¹)

theorem poly_carried (c m) {u : Finset Site} (h : ∀ m ∈ tripod, (none, m) ∈ T) (k : ∀ j ∈ u, ∀ m, (some j, m) ∈ T) : Poly T (carried (L := L) c u m) := by
  unfold carried
  induction u using Finset.cons_induction with
  | empty => exact .bot
  | cons j u _ ih =>
    simp only [Finset.sup_cons, Finset.forall_mem_cons] at k ⊢
    exact .sup (.inf (.sup (.inf (.var (k.1 _)) (.var (h _ (.inl rfl)))) (poly_link c fun _ m => ⟨h _ m, k.1 _⟩)) (.var (k.1 _))) (ih k.2)

variable [World L]

def assign (P X : Mark → L.Sub Unit) (g : Option Site × Mark) : L.Sub Unit := along (part g.1) (g.1.elim X (fun _ => P) g.2)

theorem rk_eq_meet {Ω : Lin} [Tensor Ω] (o : α → Option Site) (A : α → Ω.Sub Unit) {K} (k : On ∅ K) :
    rk ((box fun a => along (part (o a)) (A a)) ⊓ K) = meet (fun a => part (o a) 0) A K := by
  have e k s : cell.symm (part k s) = (k, s) := cell.symm_apply_apply _
  rw [meet_eq_along (·.elim (.refl _) fun j => part (cell.symm j).1) (fun j => {_s | ∃ o, j = part o 0}) ?_ (by simp) (by simpa)]
  · simp [e]
  exact fun i j n => disjoint_image_image (by rintro _ ⟨o, rfl⟩ _ ⟨o', rfl⟩; simp_all)

def Approaches (T : Set (Option Site × Mark)) (P : Mark → L.Sub Unit) (X : ℕ → Mark → L.Sub Unit) : Prop := ∀ ⦃α : Type⦄ [Finite α] (g : α → T) ⦃K⦄, Neutral K → On ∅ K →
  Tendsto (fun n => rk ((box fun a => assign P (X n) (g a)) ⊓ K)) atTop (𝓝 (rk ((box fun a => assign P P (g a)) ⊓ K)))

theorem linkError_le (D Q Q' X X' Y : L.Sub Unit) : linkError δ D Q Q' X Y ≤ linkError δ D Q Q' X' Y + dist X X' := by
  grw [linkError, dist_triangle _ (X' ⊓ Q' ⊔ D), dist_sup_sup, dist_inf_inf]; simp [linkError]; linarith

theorem dist_le_linkError (D Q Q' X Y : L.Sub Unit) : dist ((Y ⊓ Q ⊔ D) ⊓ Q') (X ⊓ Q') ≤ linkError δ D Q Q' X Y := by
  grw [dist_triangle_left _ _ ((X ⊓ Q' ⊔ D) ⊓ Q'), dist_inf_inf, sup_inf_assoc_of_le _ inf_le_right, dist_comm (_ ⊔ _) (X ⊓ Q'), dist_of_le le_sup_left, rk_sup_le, inf_comm D]
  simp only [linkError, dist_self]; linarith [abs_nonneg (rk Q - δ), abs_nonneg (rk Q' - δ), rk_nonneg (Q ⊓ D)]

variable {W : AllFields τ L} {M : Width τ} [M.Linear] (F : Frame W M) {c : ℕ}

local notation "𝐏" => step (Frame.toActs F)

theorem linkError_link (large : 3 ≤ c) (j m) :
    linkError (c : ℝ)⁻¹ (link c j (assign 𝐏 𝐏)) (base (𝐏 (none, (c : ℝ)⁻¹))) (leg j (𝐏 (none, (c : ℝ)⁻¹))) (base (𝐏 m)) (leg j (𝐏 m)) ≤ 24 / c * (c : ℝ)⁻¹ := by
  obtain ⟨A, a, e⟩ := exists_along_frame F (part none); obtain ⟨B, b, e'⟩ := exists_along_frame F (part j)
  have := linkError_diagonal A B ((disjoint_part (by simp)).mono a b) large m
  rwa [funext e, funext e'] at this

theorem exists_carried (m) (pos : 0 < ε) : ∃ c r, ∀ u : Finset Site, u.card = r → dist (carried c u m (assign 𝐏 𝐏)) (base (𝐏 m)) < ε := by
  obtain ⟨r, small⟩ := exists_nat_one_div_lt (half_pos pos)
  obtain ⟨c, large, thin⟩ := ((eventually_ge_atTop 3).and ((tendsto_const_div_atTop_nhds_zero_nat (r * 24 : ℝ)).eventually_lt_const (half_pos pos))).exists
  have c1 : (c : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one c
  let Q j := leg j (𝐏 (none, (c : ℝ)⁻¹))
  have indep {o} {u : Finset Site} (h : ∀ j ∈ u, o ≠ some j) (X : L.Sub Unit) : Indep (along (part o) X) (u.sup Q) :=
    On.indep_compl on_along (Class.finsetSup _ fun j m => On.compl on_along (disjoint_part (h j m)))
  have key (u : Finset Site) : dist (carried c u m (assign 𝐏 𝐏)) (base (𝐏 m) ⊓ u.sup Q) ≤ u.card * (24 / c * (c : ℝ)⁻¹) ∧ (1 - rk (u.sup Q)) * (u.card * (c : ℝ)⁻¹ + 1) ≤ 1 := by
    induction u using Finset.cons_induction with
    | empty => simp [carried]
    | cons j u n ih =>
      simp only [carried, Finset.sup_cons, Finset.card_cons, Nat.cast_succ]
      rw [Indep.inf_sup (by simpa using indep (o := none) (u := {j}) (by simp) _) (indep (by simp) _), (indep (by grind) _).rk_sup]
      refine ⟨(dist_sup_sup ..).trans ((add_le_add ((dist_le_linkError ..).trans (linkError_link F large j m)) ih.1).trans_eq (by ring)), ih.2.trans' ?_⟩
      have z := sub_nonneg.2 (rk_le_one (u.sup Q))
      simp only [Emb.rk_eq, rk_step, Option.elim, show clamp (c : ℝ)⁻¹ = (c : ℝ)⁻¹ by simp [clamp, c1]]
      linarith [show 0 ≤ (1 - rk (u.sup Q)) * (u.card + 1) * (c : ℝ)⁻¹ ^ 2 by positivity]
  refine ⟨c, r * c, fun u card => ?_⟩
  obtain ⟨a, b⟩ := key u
  have e : u.card * (c : ℝ)⁻¹ = r := by rw [card]; push_cast; field_simp
  rw [mul_left_comm, e] at a; rw [e, ← le_div_iff₀ (by positivity)] at b
  have := dist_inf_inf (base (𝐏 m)) (u.sup Q) (base (𝐏 m)) ⊤
  simp [dist_of_le le_top] at this
  linear_combination a + b + this + small + thin + dist_triangle (carried c u m (assign 𝐏 𝐏)) (base (𝐏 m) ⊓ u.sup Q) (base (𝐏 m))

namespace Approaches
variable {P : Mark → L.Sub Unit} {X : ℕ → Mark → L.Sub Unit} {F}

theorem tendsto_rk (h : Approaches T P X) {f} (p : Poly T f) : Tendsto (fun n => rk (f (assign P (X n)))) atTop (𝓝 (rk (f (assign P P)))) := by
  obtain ⟨e, eq⟩ : ∃ e : Expr (Neutral ⊓ On ∅ : Class L) (fun _ : T => Unit) Unit, ∀ X, f X = e.eval (.id _) (X ·) := by
    induction p with
    | bot => exact (Expr.exists_const _ (Class.bot _)).imp (by simp +contextual)
    | var m => exact (Expr.exists_gen _ (fun _ : T => Unit) ⟨_, m⟩).imp (by simp +contextual)
    | inf _ _ a b => obtain ⟨e, a⟩ := a; obtain ⟨e', b⟩ := b; exact (e.exists_inf e').imp (by simp +contextual [a, b])
    | sup _ _ a b =>
      obtain ⟨e, a⟩ := a; obtain ⟨e', b⟩ := b; obtain ⟨p, c⟩ := e.exists_prod e'
      exact (p.exists_map (.fst + .snd)).imp fun _ h X => by rw [h, c, ← Lin.Sub.sup_eq_map, ← a, ← b]
  have sigma (A : e.α → L.Sub Unit) : Lin.Sub.sigma A = box (A ·.1) := by ext; simp [Unique.forall_iff, Sigma.forall]
  simp only [eq, e.rk_eval, sigma]
  exact ((h _ (Neutral.map e.const.1) (Class.map _ e.const.2)).sub (h _ (Neutral.comap e.const.1) (Class.comap _ e.const.2))).add_const _

theorem tendsto_dist (h : Approaches T P X) {f g} (p : Poly T f) (q : Poly T g) :
    Tendsto (fun n => dist (f (assign P (X n))) (g (assign P (X n)))) atTop (𝓝 (dist (f (assign P P)) (g (assign P P)))) := by
  simpa only [dist_eq_rk] using (h.tendsto_rk (p.sup q)).sub (h.tendsto_rk (p.inf q))

theorem eventually_link (h : Approaches T (step F.toActs) X) (le : Prod.snd ⁻¹' tripod ⊆ T) (large : 3 ≤ c) {f m} (p : Poly T f) (mem : (some 0, m) ∈ T)
    (small : 24 / c * (c : ℝ)⁻¹ + dist (f (assign (step F.toActs) (step F.toActs))) (base (step F.toActs m)) < ε) : ∀ᶠ n in atTop, letI Y := assign (step F.toActs) (X n)
    linkError (c : ℝ)⁻¹ (link c 0 Y) (Y (none, none, (c : ℝ)⁻¹)) (Y (some 0, none, (c : ℝ)⁻¹)) (f Y) (Y (some 0, m)) < ε :=
  have d := poly_link (T := T) (L := L) (j := 0) c fun _ m => ⟨le m, le m⟩
  have q o : Poly (L := L) T _ := .var (@le (o, none, (c : ℝ)⁻¹) (.inl rfl))
  have size o := ((h.tendsto_rk (q o)).sub_const (c : ℝ)⁻¹).abs
  (((((size none).add (size (some 0))).add (h.tendsto_rk ((q none).inf d))).add (h.tendsto_rk ((q (some 0)).inf d))).add
    (h.tendsto_dist ((p.inf (q (some 0))).sup d) (((Poly.var mem).inf (q none)).sup d))).eventually_lt_const
      (small.trans_le' ((linkError_le ..).trans (add_le_add (linkError_link F large 0 m) le_rfl)))

variable (h : Approaches (Prod.snd ⁻¹' tripod) (step F.toActs) X)
include h

theorem alike (m : α → Mark) (mem : ∀ a, m a ∈ tripod) (pos : 0 < ε) : ∀ᶠ n in atTop, Alike ε (X n <| m ·) (step F.toActs <| m ·) := by
  obtain ⟨c, large, thin⟩ := ((eventually_ge_atTop 3).and ((tendsto_const_div_atTop_nhds_zero_nat (24 : ℝ)).eventually_lt_const pos)).exists
  have c0 : 0 < (c : ℝ)⁻¹ := by positivity
  filter_upwards [eventually_all.2 fun a => h.eventually_link (ε := ε * (c : ℝ)⁻¹) le_rfl large (.var (g := (none, m a)) (mem a)) (mem a)
    (by simpa [assign] using mul_lt_mul_of_pos_right thin c0)] with n h using .of_link c0 fun a => (h a).le

theorem all : Approaches {g | g.1 = none → g.2 ∈ tripod} (step F.toActs) X := fun α _ g K _ o => by
  simp only [assign, rk_eq_meet _ _ o]
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (Nat.card α)
  filter_upwards [h.alike (fun a : {a // (g a).1.1 = none} => (g a).1.2) (fun a => (g a).2 a.2) d] with n like
  refine (Alike.legs (fun k => ?_) K).trans_lt small
  obtain rfl | ne := eq_or_ne k (part none 0)
  · convert like.comp fun a : {a // part (g a).1.1 0 = part none 0} => ⟨a, (part_inj.1 a.2).1⟩ using 2 with a a <;> simp [(part_inj.1 a.2).1]
  refine .of_dist fun ⟨a, e⟩ => ?_
  cases h : (g a).1.1
  exacts [(ne (h ▸ e.symm)).elim, by simp [h, d.le]]

theorem exists_point {k : SubField L} {B : μ → L.Sub Unit} (b : ∀ m, step F.toActs m ∈ range B) (x : ∀ n m, invariants k B (X n m)) (m) (pos : 0 < ε) :
    ∃ f, Poly {g | g.1 = none → g.2 ∈ tripod} f ∧ dist (f (assign (step F.toActs) (step F.toActs))) (base (step F.toActs m)) < ε ∧
      ∀ᶠ n in atTop, ∃ A, invariants k B A ∧ dist (base A) (f (assign (step F.toActs) (X n))) ≤ 4 * ε := by
  obtain ⟨c, r, near⟩ := exists_carried F m pos
  obtain ⟨u, card⟩ := Infinite.exists_subset_card_eq Site r; obtain ⟨w, apart, card'⟩ := u.finite_toSet.infinite_compl.exists_subset_card_eq r
  have poly u : Poly (L := L) {g | g.1 = none → g.2 ∈ tripod} (carried c u m) := poly_carried c m (by simp) (by simp)
  refine ⟨_, poly u, near u card, ?_⟩
  filter_upwards [(h.all.tendsto_dist (poly u) (poly w)).eventually_le_const ((dist_triangle_right ..).trans_lt (add_lt_add (near u card) (near w card')))] with n close
  have on u : On {s | ∀ j ∈ (cell.symm s).1, j ∈ u} (carried c u m (assign (step F.toActs) (X n))) :=
    (poly_carried (T := {g | ∀ j ∈ g.1, j ∈ u}) c m (by simp) (by simp)).mem _ fun g h => On.mono on_along (range_subset_iff.2 fun s => by
      rwa [mem_ofPred, show cell.symm (part g.1 s) = _ from cell.symm_apply_apply _])
  have mem := (poly u).mem (formulas k B) (X := assign (step F.toActs) (X n)) <| by
    rintro ⟨_ | j, m⟩ -
    · exact x n m
    obtain ⟨m, e⟩ := b m; simp [assign, ← e]
  replace close := (dist_nearestOn (T := range (part none)) (on u) (on w) <| cell.surjective.forall.2 <| by
    rintro ⟨_ | j, s⟩ m
    exacts [⟨s, rfl⟩, (apart (m.1 j (by simp)) (m.2 j (by simp))).elim]).trans close
  generalize carried c u m (assign (step F.toActs) (X n)) = Y at mem close
  obtain ⟨Z, e⟩ := exists_eq_along (nearestOn_on (range (part none)) Y)
  obtain ⟨A, a, best⟩ := exists_nearest Z k B
  refine ⟨A, a, ?_⟩
  rw [← e, dist_comm] at close; grw [dist_triangle_left _ _ (base Z), base.dist_eq, best Y mem, close]; linarith

theorem exists_model {k : SubField L} {B : μ → L.Sub Unit} (b : ∀ m, step F.toActs m ∈ range B) (x : ∀ n m, invariants k B (X n m)) (m : α → Mark) (pos : 0 < ε) :
    ∃ δ ∈ Ioc 0 1, ∃ (A : α → L.Sub Unit) (D Q : _), invariants k B Q ∧
      (∀ C : Class L, (∀ X : L.Sub Unit, invariants k B X → C (base X)) → (∀ m ∈ tripod, ∀ j, C (leg j (step F.toActs m))) → C D) ∧
      ∀ a, invariants k B (A a) ∧ linkError δ D (base Q) (leg 0 (step F.toActs (none, δ))) (base (A a)) (leg 0 (step F.toActs (m a))) < ε * δ := by
  obtain ⟨c, large, thin⟩ := ((eventually_ge_atTop 3).and ((tendsto_const_div_atTop_nhds_zero_nat (24 : ℝ)).eventually_lt_const (u := ε / 6) (by positivity))).exists
  have c0 : 0 < (c : ℝ)⁻¹ := by positivity
  choose f poly near late using fun a => h.exists_point (ε := ε / 6 * (c : ℝ)⁻¹) b x (m a) (by positivity)
  obtain ⟨n, h⟩ := (eventually_all.2 fun a => (late a).and (h.all.eventually_link (m := m a) (fun _ m _ => m) large (poly a) (by simp)
    (add_lt_add (mul_lt_mul_of_pos_right thin c0) (near a)))).exists
  choose A mem close using fun a => (h a).1
  refine ⟨_, ⟨c0, Nat.cast_inv_le_one c⟩, A, link c 0 (assign (step F.toActs) (X n)), _, x n (none, (c : ℝ)⁻¹), fun C p q => ?_, fun a => ⟨mem a, ?_⟩⟩
  · refine (poly_link (T := Prod.snd ⁻¹' tripod) c (by simp)).mem C ?_
    rintro ⟨_ | j, m⟩ t; exacts [p _ (x _ _), q m t j]
  exact (linkError_le ..).trans_lt ((add_lt_add_of_lt_of_le (h a).2 (close a)).trans_eq (by ring))

end Approaches
end GaussianVarieties.Pascal
