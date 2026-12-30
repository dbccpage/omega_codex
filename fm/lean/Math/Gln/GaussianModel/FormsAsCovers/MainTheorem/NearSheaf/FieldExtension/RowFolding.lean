import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.LiftKernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.MatrixUnits
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.HallVariants
import Gln.GaussianModel.QuaternionForms.Length.Packing.Tensor

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Copy

open CategoryTheory RamanujanBound GaussianFoundations.Laurent QuaternionForms Matrix Filter
open GaussianFoundations (Site)
open Grand (FineAxes)
open Grand.Variety (ev lies_ev)
open Grand.Lift (Carrier lies_range)
open FormsAsCovers.Near.Lift (Frame DeformedStability)
open GaussianFoundations.TestsBoundedBy (even odd halves)

variable {G B S K R A α β γ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} [FineAxes 𝔸] [OpField K] [Ring R] [Algebra ℚ R] [BigLength R] [Ring A] {𝔽 : Frame A 𝔸} {s : Scale r} {ν} {x y : K}

def halfOddEmbedding : Site ↪ Site := halves.symm.toEmbedding.trans (.trans (.sumMap (.refl _) even) halves.toEmbedding)

@[simp] theorem halfOddEmbedding_even (t) : halfOddEmbedding (even t) = even t := by simp [halfOddEmbedding, even]

@[simp] theorem halfOddEmbedding_odd (t) : halfOddEmbedding (odd t) = odd (even t) := by simp [halfOddEmbedding, odd]

theorem halfOddEmbedding_mem : ∀ t, halfOddEmbedding t ∈ used := halves.surjective.forall.2 fun t => by cases t <;> simp [halfOddEmbedding, used, even, odd]

theorem lies_halfOddEmbedding {U} (o : Lies (.range odd ∪ U) x) : Lies (.range odd ∪ U) (moveHom halfOddEmbedding x) := (lies_move _ o).mono <| Set.image_subset_iff.2 fun t m => by
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := GaussianFoundations.TestsBoundedBy.even_or_odd t
  · rwa [Set.mem_preimage, halfOddEmbedding_even]
  · exact .inl ⟨_, (halfOddEmbedding_odd t).symm⟩

theorem lies_used (o : Lies (.range odd) x) : Lies (.range odd ∩ used) (moveHom halfOddEmbedding x) :=
  (lies_move _ o).mono (Set.image_subset_iff.2 (Set.range_subset_iff.2 fun t => ⟨⟨_, (halfOddEmbedding_odd t).symm⟩, halfOddEmbedding_mem _⟩))

def deep : K →+* K := (moveHom halfOddEmbedding).comp (moveHom halfOddEmbedding)

def aside : K →+* K := (moveHom halfOddEmbedding).comp (moveHom (odd.trans odd))

theorem commute_aside (x y : K) : Commute (deep x) (aside y) := (Rows.commute_spare ((lies_range _ y).mono (compl_compl _).ge)
  ((lies_range _ x).mono (Set.range_subset_iff.2 halfOddEmbedding_mem))).symm.map (moveHom halfOddEmbedding)

theorem lies_deep (o : Lies (.range odd) x) : Lies (.range odd ∩ used) (deep x) := lies_used (by simpa using lies_halfOddEmbedding (U := ∅) (by simpa using o))

theorem lies_aside (x : K) : Lies (.range odd ∩ used) (aside x) := lies_used ((lies_range _ x).mono (Set.range_comp_subset_range odd odd))

def part (e : K) (a : Matrix α β K) : Matrix α β K := a.map (aside e * deep ·)

@[simp] theorem part_mul [Fintype β] (a : Matrix α β K) (b : Matrix β γ K) : part x a * part y b = part (x * y) (a * b) := by
  ext; simp [part, mul_apply, Finset.mul_sum, fun a b : K => (commute_aside a b).mul_mul_mul_comm]

def corner {e : K} (i : e * e = e) : K →ₙ+* K :=
  ⟨⟨(aside e * deep ·), fun _ _ => by rw [(commute_aside ..).mul_mul_mul_comm, ← map_mul, i, map_mul]⟩, by simp, by simp [mul_add]⟩

theorem rk_part [Fintype α] [Fintype β] (e : K) (a : Matrix α β K) : Mx.rk (part e a) = ‖e‖ * Mx.rk a := by
  rw [show part e a = (moveHom (odd.trans odd) e • a.map (moveHom halfOddEmbedding)).map (moveHom halfOddEmbedding) from ext fun _ _ => (map_mul (moveHom halfOddEmbedding) ..).symm,
    Mx.rk_map (by simp only [rkOf_field, norm_ringHom, implies_true])]
  rw [Mx.rk_smul (e := moveHom _ e) (a := a.map (moveHom halfOddEmbedding)) (((lies_range _ e).mono (compl_compl _).ge).apart (lies_pi.2 fun _ => lies_pi.2 fun _ => (lies_range ..).mono (Set.range_subset_iff.2 halfOddEmbedding_mem)) disjoint_compl_left),
    Mx.rk_map (by simp only [rkOf_field, norm_ringHom, implies_true]), rkOf_field, norm_ringHom]

namespace Rows

variable {E F : Rows K 𝒜}

abbrev map (E : Rows K 𝒜) (φ : K →ₙ+* K) : Rows K 𝒜 := ⟨E.ι, fun a b x => (E.act a b x).map φ, fun p q => by rw [E.add p q, Matrix.map_add _ (map_add φ)],
  fun p q => by rw [← E.mul p q]; ext; simp [mul_apply]⟩

abbrev Hom.part (f : Hom E F) (i : x * x = x) (j : y * y = y) (c : K) (p : c * x = c) (q : y * c = c) : Hom (E.map (corner i)) (F.map (corner j)) :=
  ⟨fun a => Copy.part c (f.app a), fun m => (part_mul ..).trans (.trans (by rw [p, q, f.comm m]) (part_mul ..).symm), fun a => (part_mul ..).trans (by rw [p, f.one])⟩

theorem homRank_idempotent_part {D : DeformedStability 𝔽 R s ν} (M : Carrier K R) (f : Hom E F) (i : x * x = x) (p q p' q') :
    hrk (D := D) (M := ⟨_, p'⟩) (N := ⟨_, q'⟩) (ObjectProperty.homMk ((f.part i i x i i).wild M)) =
      ‖x‖ * hrk (D := D) (M := ⟨_, p⟩) (N := ⟨_, q⟩) (ObjectProperty.homMk ((f.part (one_mul 1) (one_mul 1) 1 (one_mul 1) (one_mul 1)).wild M)) := by
  have o := one_mul (1 : K)
  have e (a) : F.one a * f.app a = f.app a := (f.comm (one_mem a)).symm.trans (f.one a)
  have val {E F : Rows K 𝒜} (f : Hom E F) (a v) : ((f.wild M).app a v).1 = mat M.φ (f.app a) v.1 := rfl
  have comp {N N' N'' : GrMod 𝒜 (ModuleCat.{0} R)} (f : N ⟶ N') (g : N' ⟶ N'') (a v) : (f ≫ g).app a v = g.app a (f.app a v) := rfl
  let w (E : Rows K 𝒜) (c) := ((Hom.id E).part o o c (mul_one c) (one_mul c)).wild M
  let u (E : Rows K 𝒜) := ((Hom.id E).part i o x i (one_mul x)).wild M
  let v (E : Rows K 𝒜) := ((Hom.id E).part o i x (mul_one x) i).wild M
  refine rank_corner_eq_norm_mul_rank _ _ (w F) (hom_ext fun _ v => mat_one v) (fun a b => hom_ext fun g v => ?_) (fun _ _ => hom_ext fun _ _ => ?_) (fun c => ⟨w E c, hom_ext fun _ _ => ?_⟩)
    (u E) (v E) (u F) (v F) (hom_ext fun _ _ => ?_) (hom_ext fun _ _ => ?_)
  · exact (congrArg (mat M.φ · v.1) (by ext; simp [part, add_mul])).trans congr($((mat M.φ).map_add (part a (F.one g)) (part b (F.one g))) v.1)
  all_goals simp only [w, u, v, ObjectProperty.homMk_hom, comp, val, mat_mat, part_mul, Hom.id_app, one_one, e, f.one, i, one_mul, mul_one]

end Rows

open Rows

variable {deform : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], DeformedStability 𝔽 R s ν} {J : Type} {E : J → Rows K 𝒜} {z : J → ℝ}

variable (deform E z) in
structure Lifted extends Copy K where
  Z (j) : Submodule Lᵐᵒᵖ ((E j).WindowRowIndex 𝔸 s → L)
  generators (j) : ∃ x : Matrix _ ((E j).WindowRowIndex 𝔸 s) L, Mx.img x = Z j ∧ ∀ a b, Lies (.range odd) (x a b)
  le (j) : Z j ≤ Mx.img (((Hom.id (E j)).win 𝔸 s).map T)
  maps {j k} (f : Hom (E j) (E k)) : ∀ v ∈ Z j, (f.win 𝔸 s).map T *ᵥ v ∈ Z k
  size (j) : Rk.real (Z j) ⊥ = Mx.rk ((Hom.id (E j)).win 𝔸 s) - share s * z j
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]
  M : Carrier K R
  pos : 0 < (moduleLength R M.V).toReal
  rank {j k} {f : Hom (E j) (E k)} : f.EntriesLieOn (.range odd) → ∀ p q, Rk.real (Mx.img ((f.win 𝔸 s).map T) ⊔ Z k) ⊥ =
    Rk.real (Z k) ⊥ + share s * (hrk (D := deform R) (M := ⟨_, p⟩) (N := ⟨_, q⟩) (ObjectProperty.homMk (f.wild M)) / (moduleLength R M.V).toReal)

attribute [instance] Lifted.ring Lifted.algebra Lifted.big

set_option maxHeartbeats 800000 in
theorem nonempty_lifted [Algebra ℚ K] (o : ∀ j, (E j).ActionLiesOn (.range odd)) (h : ∀ j {e : K} (i : e * e = e), ((E j).map (corner i)).Lifts deform (‖e‖ * z j)) :
    Nonempty (Lifted deform E z) := by
  have U (n : ℕ) : Units K (Fin (n + 1)) := Nonempty.some <|
    let ⟨e, _, a, b, _⟩ := Hall.Glue.exists_fresh_units (R := K) Set.countable_empty (Fin (n + 1)) Empty.elim; ⟨e, a, b⟩
  have i (n) : (U n).u 0 0 * (U n).u 0 0 = (U n).u 0 0 := by simp [Units.mul]
  let F (x : ℕ × J) := (E x.2).map (corner (i x.1))
  have on (x) : (F x).ActionLiesOn (.range odd ∩ used) := fun _ _ _ m _ _ => lies_mul (lies_aside _) (lies_deep (o _ m ..))
  obtain ⟨ρ, ⟨R, _, _, _, M, pos, gives⟩, grow⟩ := exists_gives (f := fun _ _ _ _ M (a : Arrow F used) => hrk ((h _ (i _)).hom (h _ (i _)) a.f M)) fun C a =>
    rank_of_corner C (fun _ _ _ m _ _ => (on _ m ..).mono inf_le_right) (fun _ _ _ m _ _ => (on _ m ..).mono inf_le_right) a.on ..
  have one := one_mul (1 : K)
  let ρ' (a : Arrow E (.range odd)) := hrk ((h _ one).hom (h _ one) (a.f.part one one 1 one one) M) / (moduleLength R M.V).toReal
  let N : Carrier K R := ⟨M.V, M.φ.comp (.mk' ⟨⟨corner one, show aside (1 : K) * deep 1 = 1 by simp⟩, map_mul _⟩ (map_add (corner one))), M.fin⟩
  have self (j) : ρ' ⟨j, j, .id _, fun a => o j (one_mem a)⟩ = z j := by
    simp only [ρ']
    rw [show (h j one).hom (h j one) ((Hom.id _).part one one 1 one one) M = 𝟙 _ from
      ObjectProperty.hom_ext _ (hom_ext fun _ v => mat_one v), hrk, CategoryTheory.Functor.map_id, rank_id, (h j one R M).2, norm_one,
      one_mul, mul_div_cancel_left₀ _ pos.ne']
  have stage (n : ℕ) : ∃ (C : Copy K) (x : ∀ j, Matrix ((E j).WindowRowIndex 𝔸 s) ((E j).WindowRowIndex 𝔸 s) C.L), (∀ j a b, Lies (.range odd) (x j a b)) ∧
      ∀ j k, Fintype.card ((E j).WindowRowIndex 𝔸 s) ≤ n → Fintype.card ((E k).WindowRowIndex 𝔸 s) ≤ n → ∀ f : Hom (E j) (E k), Mx.img ((f.win 𝔸 s).map C.T * x j) ≤ Mx.img (x k) ∧
        ∀ o, Mx.rk (fromCols ((f.win 𝔸 s).map C.T) (x k)) = Mx.rk ((Hom.id (E k)).win 𝔸 s) - share s * z k + share s * ρ' ⟨j, k, f, o⟩ := by
    classical
    let I := {j // Fintype.card ((E j).WindowRowIndex 𝔸 s) ≤ n}
    have p (j : I) : (E j).WindowRowIndex 𝔸 s ↪ Fin (n + 1) := (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact j.2.trans n.le_succ)).some
    have win {j k} (f : Hom (E j) (E k)) : (f.part (i n) (i n) _ (i n) (i n)).win 𝔸 s = part ((U n).u 0 0) (f.win 𝔸 s) :=
      (blockDiagonal'_map (fun n : Window s => f.app (n.1 • 𝔸.h)) (aside ((U n).u 0 0) * deep ·) (by simp)).symm
    let P (j : I) : (F (n, j)).Pack 𝔸 s := ⟨.of fun _ a => aside ((U n).u (p j a) 0), .of fun a _ => aside ((U n).u 0 (p j a)),
      fun _ _ => ⟨(lies_aside _).mono inf_le_left, (lies_aside _).mono inf_le_left⟩, by
        rw [show (Hom.id (F (n, j))).win 𝔸 s = _ from win (.id _), Matrix.mul_assoc]; ext a b
        simp [mul_apply, ← map_mul, Units.mul, apply_ite aside, part, fun a b : K => (commute_aside a b).right_comm]⟩
    let V := (U n).map aside
    have op (j k : I) (f : Hom (E j) (E k)) : (P j).op (P k) (f.part (i n) (i n) _ (i n) (i n)) = V.fold (p j) (p k) ((f.win 𝔸 s).map deep) := by
      rw [Pack.op, win]; simp [P, V, Units.fold, mul_apply, part, Finset.sum_mul, ← mul_assoc, fun a b : K => (commute_aside a b).right_comm, ← map_mul, Units.mul]; rfl
    obtain ⟨C, e, idem, maps, sum⟩ := Wish.exists_copy (w := wish (fun j : I => ‖(U n).u 0 0‖ * z j) P fun a => ρ ⟨(n, a.src), (n, a.tgt), a.f, fun _ _ _ => (a.on ..).mono inf_le_right⟩)
      fun W ψ => (grow W ψ).imp fun g k => nonempty_proportionalSubspaces P (fun j => h j (i n)) (fun _ => on _) _ _ _ (fun _ => k.1 ⟨(n, _), (n, _), _, _⟩) fun ⟨_, X, st, e⟩ => by
        subst e; exact ⟨g.stable st, fun _ => (k.2 X st).1 ⟨(n, _), (n, _), _, _⟩, fun _ => (k.2 X st).2 ⟨(n, _), (n, _), _, _⟩⟩
    have fold (j k : I) (f : Hom (E j) (E k)) := (congrArg C.T (op j k f)).trans (show _ = (V.map C.T).fold (p j) (p k) ((f.win 𝔸 s).map (C.T.comp deep)) by simp [Units.fold])
    have comm (x a b) : Commute (C.T.comp deep x) ((V.map C.T).u a b) := (commute_aside ..).map C.T
    have value (j k : I) (f : Hom (E j) (E k)) (o : f.EntriesLieOn (.range odd)) : ∃ v, ‖v‖ = ‖(P k).op (P k) (.id _)‖ + ‖(U n).u 0 0‖ * (share s * (ρ' ⟨j, k, f, o⟩ - z k)) ∧
        QuaternionForms.img ((V.map C.T).fold (p j) (p k) ((f.win 𝔸 s).map (C.T.comp deep))) ⊔ QuaternionForms.img (e k) = QuaternionForms.img v := by
      refine (sum ⟨j, k, f.part (i n) (i n) _ (i n) (i n), fun _ _ _ => lies_mul (lies_aside _) (lies_deep (o ..))⟩).imp fun v x => ⟨x.1.trans ?_, fold j k f ▸ x.2⟩
      dsimp only
      rw [eq_div_of_mul_eq pos.ne' ((mul_comm ..).trans (gives _).symm)]
      dsimp only
      rw [homRank_idempotent_part M f (i n) (h j one R M).1 (h k one R M).1]; simp only [ρ']; ring
    have fits (k : I) : (V.map C.T).Fits (p k) (e k) := by
      obtain ⟨v, a, b⟩ := value k k (.id _) fun a => o k (one_mem a)
      rw [self, sub_self, mul_zero, mul_zero, add_zero, ← norm_ringHom C.T] at a
      obtain ⟨c, eq⟩ := (dvd_of_dvd_of_norm_le (img_le_img.1 (le_sup_left.trans b.le)) (a.trans (congrArg _ (fold k k (.id _)))).le).trans (img_le_img.1 (le_sup_right.trans b.le))
      exact eq ▸ Units.fits_fold (fun _ _ => comm _) c
    have keep (c : K) : moveHom halfOddEmbedding (ev c) = ev c := move_eq_self _ (lies_ev c) (Set.forall_mem_range.2 halfOddEmbedding_even)
    refine ⟨⟨C.L, C.j, C.T.comp deep, fun c => .trans (congrArg C.T (by rw [deep, RingHom.comp_apply, keep, keep])) (C.const c), fun o => C.lies (lies_halfOddEmbedding (lies_halfOddEmbedding o))⟩,
      fun j => if l : _ then (V.map C.T).unfold (p ⟨j, l⟩) (e ⟨j, l⟩) else 0, fun j a b => ?_, fun j k a b f => ?_⟩
    · have l (a b) : Lies (.range odd) ((V.map C.T).u a b) := C.lies_odd ((lies_aside _).mono inf_le_left)
      dsimp only; split; swap; exact lies_zero
      rw [Units.unfold]; refine lies_mul' (lies_mul' ?_ fun _ _ => ?_) ?_ ..
      exacts [fun _ _ => l .., by rw [diagonal_apply]; split; exacts [(idem _).2, lies_zero], fun _ _ => l ..]
    simp only [dite_eq_left a, dite_eq_left b]
    refine ⟨(fits _).maps (idem _).1 (fun _ _ => comm _) (fold ⟨j, a⟩ ⟨k, b⟩ f ▸ maps ⟨_, rfl⟩), fun o => ?_⟩
    obtain ⟨v, x, y⟩ := value ⟨j, a⟩ ⟨k, b⟩ f o
    have := V.card_mul_fold (p ⟨k, b⟩) (p ⟨k, b⟩) (x := ((Hom.id (E k)).win 𝔸 s).map deep) fun _ _ _ _ => commute_aside ..
    rw [← op ⟨k, b⟩ ⟨k, b⟩, show Matrix.map _ deep = part 1 ((Hom.id (E k)).win 𝔸 s) by simp [part], rk_part, norm_one, one_mul] at this
    rw [(fits _).rank (x := (f.win 𝔸 s).map (C.T.comp deep)) (idem _).1 (fun _ _ => comm _) y, x, mul_add, ← mul_assoc, Units.card_mul_norm]
    exact (congrArg (· + _) this).trans (by ring)
  choose C x odd key using stage
  obtain ⟨D, Z, odd, lim⟩ := exists_limit C x odd
  have late (j k) := ((eventually_ge_atTop _).and (eventually_ge_atTop _)).mono fun n l => key n j k l.1 l.2
  have rank (j k) (f : Hom (E j) (E k)) (o) := (congrArg (Rk.real · ⊥) (img_fromCols ..)).symm.trans ((lim j k (f.win 𝔸 s)).2 _ ((late j k).mono fun _ l => (l f).2 o))
  have size (j) : Rk.real (Mx.img (Z j)) ⊥ = Mx.rk ((Hom.id (E j)).win 𝔸 s) - share s * z j := by
    have := rank j j (.zero ..) fun _ _ _ => lies_zero
    simp only [ρ'] at this
    rwa [sup_of_le_right (le_trans (by simp [Hom.win, ← Pi.zero_def]) (img_mul_le (Z j) (0 : Matrix _ ((E j).WindowRowIndex 𝔸 s) _))), show (h j one).hom (h j one) ((Hom.zero ..).part one one 1 one one) M = 0 from
      ObjectProperty.hom_ext _ (hom_ext fun _ v => by exact congr($((mat N.φ).map_zero) v.1)), hrk, Functor.map_zero, RamanujanBound.rank_zero, zero_div, mul_zero, add_zero] at this
  refine ⟨D, (Mx.img <| Z ·), fun j => ⟨_, rfl, odd j⟩, fun j => le_sup_right.trans (Grand.Lift.eq_of_rank (Mx.fg_img _) ((Mx.fg_img _).sup (Mx.fg_img _)) le_sup_left
    ((rank j j (.id _) fun a => o j (one_mem a)).trans (.trans (by rw [self, sub_add_cancel]) (D.rk_map _).symm)).le).ge, fun {j k} f v m =>
      (lim j k _).1 ((late j k).mono fun _ l => (l f).1) ((Mx.img_mul ..).ge ⟨v, m, rfl⟩), size, R, N, pos, fun o _ _ => (rank _ _ _ o).trans (congrArg (· + _) (size _).symm)⟩

end FormsAsCovers.Summit.Near.Copy
