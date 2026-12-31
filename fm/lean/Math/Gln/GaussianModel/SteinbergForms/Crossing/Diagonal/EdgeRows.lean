import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EndStructure

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling ValuedField Lin.Sub
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume hodge)
open Sections (Mapping)
open Lin.Map (image_le_iff mem_image mem_preimage)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {μ : Mapping G Y} {U : Set Site} {J : Type} [Fintype J]
  {H H' D D' Δ Δ' F Q : Filling.Divisor n} {a b : Y.Pt → Bop K} {η ζ r : ℝ} {k : ℕ} {N ξ : Deg} {P : Board K} {g : G} {α : Cell G}
set_option linter.unusedSectionVars false

namespace Board
variable {e E : ℝ × ℝ} {W : P.LeftSideLatticeData e E N} {c c' : SideOperator K} {f f' : J → SideOperator K}

theorem Moves.of {u : SideOperator K} {p q} (h : ∀ r, u.image (P.w p r) ≤ P.w q r ∧ u.image (P.z p r) ≤ P.z q r) : P.Moves u p q :=
  ⟨fun m => (h _).1 (mem_image.2 ⟨_, m, rfl⟩), fun m => (h _).2 (mem_image.2 ⟨_, m, rfl⟩)⟩

structure Slides (P : Board K) (r : ℝ) (c c' : SideOperator K) (f f' : J → SideOperator K) (a b : Deg) : Prop where
  le : P.slide c c' f f' a b ≤ (P.w (a + b, 0) 0).prod (P.w (a, 0) (b, 0))
  fn : exc ((P.slide c c' f f' a b).relImage ⊥) (P.z (a, 0) (b, 0)) ≤ r
  inj : exc ((P.slide c c' f f' a b).relPreimage ⊥) (P.z (a + b, 0) 0) ≤ r

theorem Slides.of {a b : Deg} {σ} (left : ∀ j, P.Moves (f j) (a, 1) (a + b, 0)) (right : ∀ j, P.swap.Moves (f' j) (0, 1) (b, 0)) (l : P.slide c c' f f' a b ≤ σ)
    (fn : exc (P.w (a, 0) (b, 0) ⊓ σ.relImage ⊥) (P.z (a, 0) (b, 0)) ≤ r) (inj : exc (P.w (a + b, 0) 0 ⊓ σ.relPreimage ⊥) (P.z (a + b, 0) 0) ≤ r) : P.Slides r c c' f f' a b :=
  have le : P.slide c c' f f' a b ≤ (P.w (a + b, 0) 0).prod (P.w (a, 0) (b, 0)) := sup_le (by gcongr <;> apply P.le) <|
    Finset.sup_le fun j _ => image_prod_le.2 fun _ _ h => rel_prod.2 ((rel_agree.1 h).1.imp (left j).w (right j).w)
  ⟨le, fn.trans' (excess_mono₃ (le_inf (fun _ m => (mem_relImage.1 m).elim fun _ h => (rel_prod.1 (le h.2)).2) (relImage_mono l le_rfl)) le_rfl),
    inj.trans' (excess_mono₃ (le_inf (fun _ m => (mem_relPreimage.1 m).elim fun _ h => (rel_prod.1 (le h.2)).1) (relPreimage_mono l le_rfl)) le_rfl)⟩

theorem Slides.near {a b : Deg} {σ} (h : P.Slides r c c' f f' a b) (p : 0 ≤ σ) : Near (σ, r) ((sub (P.slide c c' f f' a b)).relImage ⊥) (sub (P.z (a, 0) (b, 0))) ∧
    Near (σ, r) ((sub (P.slide c c' f f' a b)).relPreimage ⊥) (sub (P.z (a + b, 0) 0)) :=
  ⟨by simpa using Near.near_of_excess_le₂ (e := (σ, r)) p h.fn, by simpa using Near.near_of_excess_le₂ (e := (σ, r)) p h.inj⟩

theorem Slides.le_excess_edgeRow_add (s : P.Slides r c c' f f' 0 ξ) (h : W.Half ξ c f) (l : ξ ≤ N + N) (onto : Near e (sub (P.w 0 0)) (sub (c'.image (P.w 0 (0, 1)) ⊔ P.z 0 0))) :
    rk (span (W.M (ξ, 0))) ≤ exc (P.w 0 (ξ, 0)) (P.z 0 (ξ, 0)) + (Fintype.card J + 1) * e.2 + E.2 + r := by
  have a := ((h.gen (a := 0) zero_le zero_le_one).trans (.finsetSup (Y := sub ((P.slide c c' f f' 0 ξ).relPreimage (P.w 0 (ξ, 0)))) fun j =>
    (((near_agree (fun _ => (h.den 0 0).w (r := 0)) onto).left ((W.le _).trans (lat_le_sub _))).act (f j)).right (by
      rw [← Hom.map_relPreimage, act_sub, sub_le_sub_iff_le]
      refine image_le_iff.2 fun x m => ?_
      obtain ⟨y, -, r⟩ := mem_relPreimage.1 m
      have : (P.slide c c' f f' 0 ξ).Rel (f j x) (f' j y) := image_prod_le.1 (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)) x y r
      exact mem_preimage.2 (mem_relPreimage.2 ⟨_, (rel_prod.1 (s.le this)).2, this⟩)))).excess_span_le_of_near
  have inj := s.inj; have null : Lin.Sub.prod _ _ ≤ P.slide c c' f f' 0 ξ := le_sup_left
  generalize P.slide c c' f f' 0 ξ = σ at a inj null
  have b := (excess_mono₃ le_rfl (show σ.relPreimage (P.z 0 (ξ, 0)) ≤ σ.relPreimage ⊥ from fun x m => by
    obtain ⟨y, k, r⟩ := mem_relPreimage.1 m
    exact mem_relPreimage.2 ⟨y - y, by simp, sub_zero x ▸ r.sub (null (rel_prod.2 ⟨zero_mem _, k⟩))⟩)).trans (excess_relPreimage_le σ σ (P.w 0 (ξ, 0)) _)
  rw [excess_self₃] at b; rw [span_sub] at a
  have c := (excess_triangle₄ _ _ _).trans (add_le_add a ((excess_triangle₄ _ _ _).trans (add_le_add b inj))); have d := (W.free l).rk_le
  rw [zero_add ξ, excess_eq_rank_sub_rank_inf₂] at c; rw [Hom.map_inf, span_sub, span_eq_bot.2 rfl, rk_bot] at d
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at c; linarith only [c, d]

end Board

theorem Full.exc_image_sup_inf_le {u : SideOperator K} {P Q} {A B} (h : Full r u P Q) (l : A ≤ P.1) (k : u.image A ≤ B) : exc B (u.image A ⊔ B ⊓ Q.2) ≤ exc B Q.2 - exc A P.2 + r := by
  have := exc_eq_exc_sup_add_exc k (B ⊓ Q.2)
  rw [inf_comm, Twigs.excess_inf_eq_of_le₂ le_rfl, Twigs.excess_inf_eq_of_le₂ k, inf_comm] at this; linarith [h.excess_le_add_excess_image l]

namespace End
variable (μ) in
abbrev board (E : End Y H) (E' : End Y H') (X X' : Spot → Filling.Divisor n) (α : Cell G) (g : G) : Board K :=
  ⟨fun p q => E.R (X p) ⊓ E'.R (X' q), fun p q => E.R (X p) ⊓ E'.R (X' q) ⊓ E'.fib μ (X' q) α g, fun _ _ => inf_le_left⟩

namespace Faces
variable {E : End Y H} {E' : End Y H'} (h : E.Faces E') {X X' : Spot → Filling.Divisor n} {p q : Spot}
include h

theorem null_eq : E.R D ⊓ E'.R D' ⊓ E'.fib μ D' α g = E.R D ⊓ E'.fib μ D' α g := by rw [inf_assoc, inf_eq_right.2 (h.fib_le μ)]

theorem moves_left (m : a ∈ E.ring) (o : Off E'.sites a) (f : a ∈ Y.forms F) (e : X q = X p + F) : (E.board μ E' X X' α g).Moves (E.op a) p q := .of fun r =>
  have k := both (op_R m f e.ge) (Const.keeps ⟨E'.on_R (X' r), h.2⟩ m o); ⟨k, both k (h.left_fib μ m o)⟩

theorem moves_right (m : a ∈ E'.ring) (o : Off E.sites a) (f : a ∈ Y.forms F) (z : 0 ≤ F) (e : X' q = X' p + F) : (E.board μ E' X X' α g).swap.Moves (E'.op a) p q := .of fun r =>
  have k := both (Const.keeps ⟨E.on_R (X r), h.2.symm⟩ m o) (op_R m f e.ge); ⟨k, both k (h.right_fib μ m o (by simpa [e]) (Divisor.deg_le (by simpa [e])))⟩

variable (all : μ.V.frames ⊆ μ.var.frames) {Z u} {turn : Turns μ Z g u} (count : U.Countable) (le : E.home ∪ E.spare ⊆ U) (le' : E'.home ∪ E'.spare ⊆ U)
include all count le le'

set_option maxHeartbeats 400000 in
theorem thin_slide (ρ : turn.Row J U ξ Δ F η ζ) (pos : 0 < η) (small : 6 * η ≤ ζ) (δ : 0 ≤ Δ) (f : 0 ≤ F) (amp : Q.Ample) (thick : deg (Q + F + Δ + hodge n ξ) ≤ deg H') :
    ∀ᶠ α in G.thin, letI P := E.pair μ H α g E'; letI r := (3 * Fintype.card J + 3) * (ζ * (rk (E.R H) * E'.mass μ α)); ∃ σ : K.Sub _,
    ((P (Q + Δ)).2.prod (P (Q + Δ + hodge n ξ)).2 ⊔ Finset.univ.sup fun j => ((E.op (ρ.v * ρ.f j ∘ μ.T.move u)).prod (E'.op (ρ.f j))).image
      (agree (P (Q + Δ)).2 (P (Q + Δ)).1 (P Q).1 (E.op (ρ.c ∘ μ.T.move u)) (E'.op ρ.c))) ≤ σ ∧
    exc ((P (Q + Δ + hodge n ξ)).1 ⊓ σ.relImage ⊥) (P (Q + Δ + hodge n ξ)).2 ≤ r ∧ exc ((P (Q + Δ)).1 ⊓ σ.relPreimage ⊥) (P (Q + Δ)).2 ≤ r := by
  have x : 0 ≤ hodge n ξ := Divisor.std_nonneg fun _ => Nat.cast_nonneg _
  have s : E.sites ⊆ U := le.trans' (Set.union_subset_union_left _ E.auxiliary_le); have s' : E'.sites ⊆ U := le'.trans' (Set.union_subset_union_left _ E'.auxiliary_le)
  have mem {a S} (m : a ∈ Y.ringOff U) (l : S ⊆ U) : a ∈ Y.ringOff S := ⟨m.1, Off.mono m.2 l⟩
  have mc : ρ.c ∈ _ := ρ.mem ρ.o 0; have mv : ρ.v ∈ _ := ρ.mem ρ.o 1; have mf (j) : ρ.f j ∈ _ := ρ.mem j 2; have ma (j) : ρ.a j ∈ _ := ρ.mem j 3; have mb (j) : ρ.b j ∈ _ := ρ.mem j 4
  have right {a d} (D D') (m : a ∈ Y.ringOff U) (f : a ∈ Y.forms d) (r : 1 - ζ < Y.gauss.rank a) (e : d = D' - D) (l : Q ≤ D ∧ D ≤ D' ∧ D' ≤ Q + F + Δ + hodge n ξ) :=
    h.thin_full μ (D := D) (D' := D') (mem m le') (Off.mono m.2 s) (e ▸ f) (fun k => (amp k).trans_le (Divisor.deg_le l.1 k)) (Divisor.deg_le l.2.1) ((Divisor.deg_le l.2.2).trans thick) r g
  have lt : 1 - ζ < 1 - η := by linarith
  have rank {a} (h : 1 - η ≤ Y.gauss.length 0 1 a) : 1 - ζ < Y.gauss.rank a := by linarith [Y.gauss.length_le zero_le_one a]
  have one : 1 - ζ < Y.gauss.rank 1 := by simp [Frames.List.rank]; linarith
  have ord {A B C D : Filling.Divisor n} (h : ∀ i, 0 ≤ Δ i → 0 ≤ F i → 0 ≤ hodge n ξ i → A i ≤ B i ∧ B i ≤ C i ∧ C i ≤ D i) : A ≤ B ∧ B ≤ C ∧ C ≤ D := by
    simpa only [forall_and] using! fun i => h i (δ i) (f i) (x i)
  filter_upwards [right (Q + F) (Q + F + Δ) mc ρ.right.den.1.1 (rank ρ.right.den.2) (by abel) (ord (by simp +contextual)),
    right (Q + Δ) (Q + F + Δ) (one_mem _) (Y.one_mem f) one (by abel) (ord (by simp +contextual)),
    right (Q + Δ + hodge n ξ) (Q + F + Δ + hodge n ξ) (one_mem _) (Y.one_mem f) one (by abel) (ord (by simp +contextual [add_assoc, add_nonneg])),
    eventually_all.2 fun j => right (Q + F) (Q + F + Δ + hodge n ξ) (mf j) (ρ.right.num j).1.1 (lt.trans_le (ρ.right.num j).2) (by abel) (ord (by simp +contextual [add_assoc, add_nonneg])),
    eventually_all.2 fun j => right Q (Q + F) (ma j) (ρ.ore j).1 (ρ.ore j).2.2.2.2 (by abel) (ord (by simp +contextual [add_assoc, add_nonneg])),
    eventually_all.2 fun j => h.thin_agree (D := Q) (D' := Q + F + Δ) all turn (ρ.ore j).2.2.2.1 pos count le le' ⟨Y.mul_mem' ρ.right.den.1.1 (ρ.ore j).1, (mul_mem mc (ma j)).2⟩
      ⟨Y.mul_mem' ρ.right.den.1.1 (ρ.ore j).2.1, (mul_mem mc (mb j)).2⟩ amp (Divisor.deg_le (by simpa [add_assoc] using add_nonneg f δ)) (thick.trans' (Divisor.deg_le (by simpa))),
    μ.framed.thin_fits (D := Q + F + Δ) fun k => (amp k).trans_le (Divisor.deg_le (by simpa [add_assoc] using add_nonneg f δ) k)] with α den inc inc' num ore ratio fits
  have left {a} (m : a ∈ Y.ringOff U) := h.full_left μ (g := g) (η := ζ) (mem m le) (Off.mono m.2 s') fits (thick.trans' (Divisor.deg_le (by simpa)))
  have mul {a b} (p : a ∈ Y.ringOff U) (q : b ∈ Y.ringOff U) := And.intro (op_mul (mem (move_mem (μ := μ) p u) le) (mem (move_mem (μ := μ) q u) le)) (op_mul (mem p le') (mem q le'))
  have mw (j) := mul_mem mv (move_mem (μ := μ) (mf j) u)
  obtain ⟨fn, inj⟩ := excess_agree_row_entry_le (e := fun j => E.op (ρ.b j ∘ μ.T.move u)) (e' := (E'.op <| ρ.b ·)) ρ.o (left (move_mem mc u) (rank ρ.left.den.2).le) den
    (fun j => left (mw j) (lt.le.trans (ρ.left.num j).2)) num
    (fun j => ⟨left (move_mem (ma j) u) ((ρ.ore j).2.2.2.2.le.trans (μ.T.rank_move (ρ.ore j).1 u).ge),
      both (left_jets (mem (move_mem (mb j) u) le)) (Const.keeps ⟨E'.on_R _, h.2⟩ (mem (move_mem (mb j) u) le) (Off.mono (move_mem (mb j) u).2 s')), by
      rw [← op_mul (mem (mw j) le) (mem (move_mem (ma j) u) le), ← op_mul (mem (mw _) le) (mem (move_mem (mb j) u) le)]
      exact E.op_congr (mem (mul_mem (mw j) (move_mem (ma j) u)) le) (mem (mul_mem (mw _) (move_mem (mb j) u)) le)
        (Germ.coe_eq.2 (((μ.T.tendsto_move u).eventually (ρ.ore j).2.2.1).mono fun y e => by simpa [mul_assoc] using congr(ρ.v y * $e)))⟩)
    (fun j => ⟨ore j, both (Const.keeps ⟨E.on_R _, h.2.symm⟩ (mem (mb j) le') (Off.mono (mb j).2 s)) (op_R (mem (mb j) le') (ρ.ore j).2.1 le_rfl), by
      rw [← (mul (mf j) (ma j)).2, ← (mul (mf _) (mb j)).2]; exact E'.op_congr (mem (mul_mem (mf j) (ma j)) le') (mem (mul_mem (mf _) (mb j)) le') (Germ.coe_eq.2 (ρ.ore j).2.2.1)⟩)
    fun j => by
      rw [← (mul mc (ma j)).1, ← (mul mc (ma j)).2, ← (mul mc (mb j)).1, ← (mul mc (mb j)).2]
      exact (ratio j).trans (mul_le_mul_of_nonneg_right small (mul_nonneg (rk_nonneg _) (mul_nonneg (rk_nonneg _) (mul_nonneg μ.framed.degree_pos.le α.area_nonneg))))
  have back {r s P Q} {A : K.Sub Unit} (h : Full r 1 P Q) (k : exc A Q.2 ≤ s) : exc (P.1 ⊓ A) P.2 ≤ s + r := by
    grw [excess_triangle₄ _ (P.1 ⊓ Q.2), ← h.inj, Lin.Map.preimage_one, inf_comm, inf_comm P.1, excess_inf_right_le, k]
  have up {r P Q} (h : Full r (1 : SideOperator K) P Q) : P.1 ≤ Q.1 ∧ P.2 ≤ Q.2 := by simpa using And.intro h.top h.bot
  rw [op_one] at inc inc'
  replace fn := back inc' fn; replace inj := back inc inj
  rw [← add_one_mul, add_assoc _ (2 : ℝ), two_add_one_eq_three] at fn inj
  refine ⟨_, ?_, fn, inj⟩
  exact sup_le_sup (Lin.Sub.prod_mono (up inc).2 (up inc').2) (Finset.sup_mono_fun fun j _ => Lin.Map.image_mono _
    (inf_le_inf (Lin.Sub.prod_mono (up inc).1 (inf_le_inf_left _ (E'.R_mono (le_add_of_nonneg_right f)))) (Lin.Map.preimage_mono _ (up inc).2)))

theorem thin_slides (ρ : turn.Row J U (k • ξ) Δ F η ζ) (pos : 0 < η) (small : 6 * η ≤ ζ) (δ : 0 ≤ Δ) (f : 0 ≤ F) (amp : (spot D' Δ k (0, 1)).Ample) (c : Deg)
    (thick : deg (spot D' Δ k (c + ξ, 0) + F) ≤ deg H') : ∀ᶠ α in G.thin, letI P := E.board μ E' (spot D (turn.div Δ) k) (spot D' Δ k) α g
    letI f j := E.op (ρ.v * ρ.f j ∘ μ.T.move u); ∀ r ≥ (3 * Fintype.card J + 3) * (ζ * (rk (E.R H) * E'.mass μ α)),
    P.Slides r (E.op (ρ.c ∘ μ.T.move u)) (E'.op ρ.c) f (E'.op <| ρ.f ·) c ξ ∧ P.swap.Slides r (E'.op ρ.c) (E.op (ρ.c ∘ μ.T.move u)) (E'.op <| ρ.f ·) f c ξ := by
  have x (ξ) : 0 ≤ hodge n ξ := Divisor.std_nonneg fun _ => Nat.cast_nonneg _
  have one (b) (l : b ≤ c) := h.thin_slide all count le le' (Q := spot D' Δ k (b, 1)) ρ pos small δ f
    (fun i => (amp i).trans_le (Divisor.deg_le (by simpa [spot] using x _) i)) (thick.trans' (Divisor.deg_le (by
      grw [← spot_le δ (add_le_add l le_rfl) 0, spot_add, spot_succ b 0]; exact le_of_eq (by abel))))
  have eq (D Δ : Filling.Divisor n) (a) : spot D Δ k (a + ξ, 0) = spot D Δ k (a, 1) + (hodge n (k • ξ) + Δ) := by rw [spot_add, spot_succ a 0]; abel
  filter_upwards [one 0 zero_le, one c le_rfl] with α ⟨σ, a⟩ ⟨τ, b⟩ r big
  simp only [← spot_succ _ 0, ← spot_add, zero_add ξ] at a b
  have mw (j) := mul_mem (ρ.mem j 1) (move_mem (μ := μ) (ρ.mem j 2) u)
  have left (a j) := h.moves_left (μ := μ) (α := α) (g := g) (X' := spot D' Δ k) ⟨(mw j).1, Off.mono (mw j).2 le⟩
    (Off.mono (mw j).2 (le'.trans' (Set.union_subset_union_left _ E'.auxiliary_le))) (ρ.left.num j).1.1 (eq D _ a)
  have right (a j) := h.moves_right (μ := μ) (α := α) (g := g) (X := spot D (turn.div Δ) k) ⟨(ρ.mem j 2).1, Off.mono (ρ.mem j 2).2 le'⟩
    (Off.mono (ρ.mem j 2).2 (le.trans' (Set.union_subset_union_left _ E.auxiliary_le))) (ρ.right.num j).1.1 (add_nonneg (x _) δ) (eq D' _ a)
  have cut {D Q A s} (h : exc (E.R H ⊓ E'.R Q ⊓ A) (E.R H ⊓ E'.fib μ Q α g) ≤ s) : exc (E.R D ⊓ E'.R Q ⊓ A) (E.R D ⊓ E'.R Q ⊓ E'.fib μ Q α g) ≤ s := by
    rw [inf_comm _ (fib ..), Twigs.excess_inf_eq_of_le₂ inf_le_left]; exact h.trans' (excess_mono₃ (by grw [E.R_le D]) inf_le_right)
  have w (D Q) := inf_le_inf_right (E'.R Q) (E.R_le D)
  have z (D Q) := inf_le_inf_right (E'.fib μ Q α g) (inf_le_of_left_le (b := E'.R Q) (E.R_le D))
  refine ⟨.of (left c) (by simpa only [zero_add] using! right 0) (a.1.trans' (sup_le_sup (Lin.Sub.prod_mono (z _ _) (z _ _)) (Finset.sup_mono_fun fun j _ => Lin.Map.image_mono _
    (inf_le_inf (Lin.Sub.prod_mono (w _ _) (w _ _)) (Lin.Map.preimage_mono _ (z _ _)))))) (cut (a.2.1.trans big)) (cut (a.2.2.trans big)),
    .of (σ := τ.relSymm) (right c) (by simpa only [zero_add] using! left 0) (sup_le (rel_le_iff.2 fun x y m => ?_) (Finset.sup_le fun j _ => image_prod_le.2 fun x y m => ?_))
      (by rw [relImage_relSymm]; exact cut (b.2.2.trans big)) (by rw [relPreimage_relSymm]; exact cut (b.2.1.trans big))⟩ <;> rw [rel_relSymm]
  · exact le_sup_left.trans b.1 (rel_prod.2 ⟨z _ _ (rel_prod.1 m).2, z _ _ (rel_prod.1 m).1⟩)
  obtain ⟨⟨p, q⟩, r⟩ := rel_agree.1 m
  exact image_prod_le.1 (Finset.sup_le_iff.1 (le_sup_right.trans b.1) j (by simp)) y x (rel_agree.2 ⟨⟨w _ _ q, w _ _ p⟩, sub_mem_comm_iff.1 (z _ _ r)⟩)

end Faces
end End
end SteinbergForms.Crossing.Diagonal
