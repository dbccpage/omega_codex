import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.ColumnGerm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.Ranks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.SubquotientMeans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.SpanApproximation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda Prime.Hulls
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat steady_mem)
open Prime.Strong (Shuts)
open Matrix (replicateCol blockDiagonal')
open scoped Matrix

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {P F Ω' C₀ κ α β : Type} [OpField F] [OpField Ω'] [OpField C₀] [Divisors P] [Fintype κ] [DecidableEq κ] [Fintype α] [Fintype β] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J₀ : Site ↪ Site} {a b o : Deg H} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω'}
  {Γ : Plane S φ T.reserved} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {x : Fin (k a) → Op A.L}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} (UltraPower B.E tripleUltrafilter)ᵐᵒᵖ)} (C : Prime.Strong.Chart ((Sites.inner R).acts N.splits J₀) N.splits.ring.subtype M) {𝓢 : Subring (Up Γ.E)}
  (loc : 𝓢 →+* N.splits.ring) {Φ : Up Γ.E →+* UltraPower B.E tripleUltrafilter}

local notation "Ω" => UltraPower (Prime.Ground.E B) tripleUltrafilter
local notation "𝐞" => emb (Up (Model.Over.C Y)) (Up F)

variable (Φ) in
structure IsLocalRing : Prop where
  val (z) : (loc z).1 = Φ z
  le {z} : z ∈ N.ring → Prime.Yoneda.up Γ.j z ∈ 𝓢
  proj {α : Type} [Fintype α] (z : Matrix α α (Up Γ.E)) : ∃ p : Matrix α α 𝓢, p.map 𝓢.subtype * z = z ∧ ∃ w, z * w = p.map 𝓢.subtype

structure Gives (g : Sites.Germ Γ R x) (U : Set Site) (Z : Summit.Generic.Part M) (n : ℕ) : Prop where
  boxes (count : U.Countable) {J : Site ↪ Site} (off : .range J ⊆ Uᶜ) {near} (Q : Subquotient L (J.trans T.free) near) : Q.N = g.span count → Q.K = T.generic ⊥ →
    ∀ {W : Set (Deg H)} (q : Query (Y.all.deg H) W) {b : Deg H}, (∀ c : W, IsInside (c.1 + b - a)) → ∃ w : Matrix (Σ j, Fin (k (q.b j + b))) (Σ i, Fin (k (q.a i + b))) 𝓢, Q.Boxes Γ N.toLink (b + o) q w ∧
      ∀ (c m) {K : Type} [OpField K] (ρ : Prime.Strong.Rep K N.splits.ring) {V} (D : Prime.Strong.Chart ((Sites.inner R).acts N.splits J₀) ρ.ψ V), D.IsFull → ρ.bot = ⊥ → ρ.top = ⊤ →
        (∃ θ : _ →+* K, ρ.ψ = θ.comp (N.splits.loc c m)) → q.gauge (((C.special N.splits.matrices ρ D Z).mod ⊥).twist b) = n * Mx.rk (w.map ((N.splits.loc c m).comp loc))
  flaw [HasLengths M] {y : Fin (d + 1) → Subring.center Y.Ring} {h b : Deg H} : IsInside (b - a) → IsConvex h.1 → (∀ j, (y j).1 ∈ Y.all.sec h) →
    n * genericSpanFlaw (Sites.inner R) U x y h b = submoduleKoszulLength (Y.all.cen h <| y ·) h (Summit.Strong.Defect.forth (CategoryTheory.CategoryStruct.id M) Z) b

theorem exists_hasSpanGenericRank (g : Sites.Germ Γ R x) (pencils : Γ.HasPencils) (clears : T.Clears) (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (start : IsConvex o.1) :
    ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, ∀ (count : U.Countable) (J : Site ↪ Site), .range J ⊆ Uᶜ → HasSpanGenericRank (J.trans T.free) J o T (g.span count) (Sites.inner R) U x := by
  refine (g.grows pencils clears ample).imp fun U₀ => And.imp_right fun grows U le count J off => ?_
  replace grows := @grows U le count
  have fresh {b c : Deg H} {s} (m : s ∈ Y.all.sec ↑(c - b)) : (T.room count).Fresh b c (QuaternionForms.move T.free fun _ => mover Y J s) :=
    ⟨(exists_move_eq T.free fun _ => mover Y J s).elim fun g e => e ▸ fun _ => Y.hasSwaps.copy g (mover_mem J m),
      (compl_compl (T.free '' Uᶜ)).symm ▸ lies_move T.free (((lies_mover J s).mono off).of fun _ e => funext fun _ => e), left_trans (Y := Y) s ▸ steady_mem (mover_mem _ m)⟩
  have swept : HasSpanGenericRank (J.trans T.free) J o T (g.span count) (Sites.inner R) U x := by
    refine ⟨⟨g.row, start⟩, off, fun e s m => by simpa only [sub_zero, ← left_trans] using g.preserves count (fresh (b := 0) (c := e) (s := s) (by rwa [sub_zero])), fun b c s p q m => ?_⟩
    have row : IsConvex b.1 := Lat.conv (Divisors.add_mem p.isConvex g.row) (by simp)
    have f := fresh (b := b + o) (c := c + o) (s := s) (by rwa [add_sub_add_right_eq_sub])
    rw [← Prime.Inner.spanRank_unit _ _ ⟨row, Lat.conv (Divisors.add_mem q row) (by simp), fun _ => mover_mem J m⟩]
    refine (grows (ι := Unit) (κ := Unit) (fun _ => p.above) (fun _ => sub_add_sub_cancel' b a c ▸ (p.add q).isConvex) fun _ _ => f).congr fun v => congrArg (· / _) ?_
    refine (length_map_of_injective (f := .proj ()) (fun _ _ e => funext fun _ => e) _).symm.trans (congrArg dm (SetLike.coe_injective ?_))
    simp only [Submodule.map_coe, Set.image_image, LinearMap.proj_apply, NearSectionPair.push_apply, Fintype.sum_unique, f.lim, ← left_trans]
    exact Set.ext fun _ => ⟨fun ⟨w, k, e⟩ => ⟨_, k () trivial, e⟩, fun ⟨w, k, e⟩ => ⟨fun _ => w, fun _ _ => k, e⟩⟩
  exact swept

omit [Consts Y.C F] [Serves Y.C F] in
theorem mover_same (J : Site ↪ Site) (s : Y.Ring) : mover Y J s = moveHom J s := funext fun n => (map_move (j := J) (fun s : Y.Ring => s n) (fun _ _ => rfl) s).symm

theorem exists_fresh {U : Set Site} (few : U.Countable) : ∃ J : Site ↪ Site, .range J ⊆ Uᶜ := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite U (few.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  exact ⟨e.toEmbedding.trans (.subtype _), Set.range_subset_iff.2 (e · |>.2)⟩

variable {loc} (ring : IsLocalRing (N := N) loc Φ) (pencils : Γ.HasPencils) (clears : T.Clears) (full : ∀ b : Deg H, IsConvex b.1 → T.Full L (b + o))
  (ample : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)) (fit : IsFit L T) (start : IsConvex o.1) (whole : C.IsFull) (Θ : Prime.Strong.Pole Y.all H)
  (pole : Θ.Inverts M) (eff : ∀ w : ℕ, ∃ k : ℕ, X.Effective (k • T.deg 1 - w • Θ.g).1)
include ring pencils full ample fit start whole pole eff

include clears in
set_option maxHeartbeats 1600000 in
theorem exists_gives (g : Sites.Germ Γ R x) (same : g.Φ = Φ) {G : Matrix (Fin (k a)) κ Ω} {V : Set Site} (few : V.Countable) (folds : ∀ U ⊇ V, (Sites.inner R).Folds N.splits U J₀ x G) :
    ∃ Z, Shuts Θ Z ∧ (∀ {K : Type} [OpField K] (e : K →+* Ω), (∀ r c, G r c ∈ e.range) →
      (∀ {a b s}, Prime.Joins a b s → ∀ r c, (Sites.inner R).farMat a b s r c ∈ e.range) → C.IsOver e Z) ∧
      (∀ {c : Deg H} (p : IsConvex c.1), (Sites.inner R).farHull G c ≤ (Z.row c).map (C.ι p) ∧ (IsInside (c - a) → (Z.row c).map (C.ι p) = (Sites.inner R).farHull G c)) ∧
      ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable → Gives C loc g U Z (Fintype.card κ) := by
  subst same
  obtain ⟨Z, shuts, low, rows⟩ := Prime.Inner.exists_part C whole (folds V le_rfl).off Θ pole
  have conv {c : Deg H} (i : IsInside (c - a)) : IsConvex c.1 := sub_add_cancel c a ▸ i.isConvex.add g.row
  have row {c : Deg H} (p : IsConvex c.1) (i : IsInside (c - a)) : (Z.row c).map (C.ι p) = (Sites.inner R).farHull G c := (rows p).2 fun w => by
    obtain ⟨U, count, swept⟩ := exists_hasSpanGenericRank g pencils clears ample start
    obtain ⟨J, off⟩ := exists_fresh (few.union count)
    have q := Prime.many Θ.cvx w; have F := folds (V ∪ U) Set.subset_union_left
    rw [← F.mass_eq (few.union count) off p, ← F.mass_eq (c := c + w • Θ.g) (few.union count) off (p.add q)]
    have := (swept _ Set.subset_union_right (few.union count) J off).twist_le i fit q (eff w).choose_spec
    rw [add_zero] at this; gcongr
  obtain ⟨U₀, count, boxes⟩ := exists_boxes (R := 𝓢) g pencils clears full
  refine ⟨Z, shuts, low, fun p => ⟨(rows p).1, row p⟩, _, few.union count, fun U le few => ?_⟩
  have F := folds U (Set.subset_union_left.trans le)
  refine ⟨fun count J off near Q e₁ e₂ W q b inside => ?_, fun {_ y h b} inside cv mem => ?_⟩
  · have cv (c) := conv (inside c)
    have sec (i j) : entry q i j ∈ Y.all.sec ↑((q.b j).1 - (q.a i).1) := (exists_entry q i j).choose_spec.1
    have joins (i j) : Prime.Joins ((q.a i).1 + b) ((q.b j).1 + b) fun _ => entry q i j := ⟨cv _, cv _, fun _ => by rw [add_sub_add_right_eq_sub]; exact sec i j⟩
    obtain ⟨z, -, spans⟩ := exists_img (NearSectionPair.Room.hull (R a g.row).1.1 (fun i => (R _ (cv (q.a i))).1.1) (Mx.img (replicateCol Unit fun r : Σ _ : Unit, Fin (k a) => g.z r.2)) ((T.room count).fresh_id _))
    obtain ⟨y, fix, w, eq⟩ := ring.proj z
    have idem : y * y = y := Matrix.map_injective 𝓢.subtype_injective (by beta_reduce; rw [Matrix.map_mul]; nth_rw 2 [← eq]; rw [← mul_assoc, fix, eq])
    replace spans := (le_antisymm (Mx.img_le_img.2 ⟨w, eq.symm⟩) (Mx.img_le_img.2 ⟨z, fix.symm⟩)).trans spans
    let σ : Matrix (Σ j, Fin (k (q.b j + b))) (Σ i, Fin (k (q.a i + b))) 𝓢 := .of fun r c => ⟨_, ring.le (Link.local_mat (N := N.toLink) (R _ (cv (q.a c.1))).1.1 (R _ (cv (q.b r.1))).1.1
      ((fresh_entry count off b o q r.1 c.1).free.maps E.M) r.2 c.2)⟩
    refine ⟨σ * y, (boxes U (Set.subset_union_right.trans le) count off Q e₁ e₂).2 q cv inside rfl (fun _ _ ρ proj _ => ?_) (spans ▸ ⟨by simp [xs, Rk.closure_self],
      (relLength_eq_zero_of_le (Rk.le_closure _)).le⟩), fun c m K _ ρ V D filled bot top ⟨θ, e⟩ => ?_⟩
    · obtain ⟨p, fix, ⟨w, eq⟩, rank⟩ := proj (y.map 𝓢.subtype)
      have inj := Matrix.map_injective (m := Σ i, Fin (k (q.a i + b))) (n := Σ i, Fin (k (q.a i + b))) 𝓢.subtype_injective
      exact .trans ((Prime.Hulls.rk_le ρ 1 y (inj (by simp only [one_mul, Matrix.map_mul, fix]))).antisymm
        (Prime.Hulls.rk_le ρ 1 p (inj (by beta_reduce; rw [one_mul, Matrix.map_mul, ← eq, ← mul_assoc, ← Matrix.map_mul, idem])))) rank
    obtain ⟨p, sq, kills, rank⟩ := g.exists_hull (J := J) count (cv <| q.a ·) (cv <| q.b ·) (fun _ => (inside _).isConvex) F.on joins spans (π := y.map loc) (by rw [← Matrix.map_mul, idem])
      (Matrix.ext fun _ _ => ring.val _) (σ := σ.map loc) fun r c => (ring.val _).trans ((g.comp _).trans (congrArg N.Φ
        (congrFun₂ (NearSectionPair.sec_eq (R _ (cv (q.a c.1))).1 (R _ (cv (q.b r.1))).1 (fresh_entry (T := T) count off b o q r.1 c.1).free) r.2 c.2 |>.symm.trans (by rw [mover_same]))))
    have first := (Prime.Inner.Rk_fibre C Z (cv <| q.a ·) (cv <| q.b ·) (s := q.s) fun i j => by rw [add_sub_add_right_eq_sub]; exact q.mem i j).2 ρ D filled bot top
    rw [show (Y.all.value <| q.s · ·) = entry q from funext₂ fun i j => (congrArg _ (exists_entry q i j).choose_spec.2.symm).trans (Tests.Filtration.value_of (sec i j)), e] at first
    refine (congrArg ENNReal.toReal ((Prime.gauge_eq ..).trans first)).trans ((ENNReal.toReal_ofReal (Mx.rk_nonneg _)).trans ((rk_ring θ _).trans ((F.rk_eq (N.splits.loc c m)
      (fun γ => ⟨MulSemiringAction.toRingHom 𝔖 _ _, funext fun z => (N.splits.mem_ring.1 z.2).loc_smul _⟩) off joins
        (fun i => Prime.Inner.isHull_proj C _ (row _ (inside _))) sq kills).symm.trans (congrArg _ ((rank _).symm.trans ?_)))))
    rw [← Matrix.map_mul]; rfl
  obtain ⟨J, off⟩ := exists_fresh few
  have above (V : Finset (Fin (d + 1))) : IsInside (b + V.card • h - a) := add_sub_right_comm b _ a ▸ inside.add (Prime.many cv _)
  have sec (V W : Finset (Fin (d + 1))) : (Koszul.coef y W V).1 ∈ Y.all.sec ↑(W.card • h - V.card • h) := by
    rw [Koszul.coef, AddSubmonoidClass.coe_finsetSum]; exact sum_mem (coef_term mem W V)
  have joins (V W) : Prime.Joins (b + V.card • h) (b + W.card • h) fun _ => (Koszul.coef y W V).1 := ⟨conv (above V), conv (above W), fun _ => by rw [add_sub_add_left_eq_sub]; exact sec V W⟩
  choose p hull using fun V : Finset (Fin (d + 1)) => (Sites.inner R).exists_isHull (a := a) (b + V.card • h) (replicateCol Unit (A.ι ∘ x)) N.splits
  have one := Prime.Inner.spanRank_eq (J := J) few F.on joins hull
  have two := F.rk_eq N.splits.ring.subtype (fun g => ⟨(Sites.inner R).turn g, rfl⟩) off joins (fun V => Prime.Inner.isHull_proj C _ (row (conv (above V)) (above V)))
    (p := blockDiagonal' p) (by simp only [← Matrix.blockDiagonal'_mul, (hull _).1]) fun D => by simp only [Prime.Inner.vecMul_blocks, (hull _).2]
  have three := (Prime.Inner.Rk_fibre C Z (conv <| above ·) (conv <| above ·) (s := fun V W => Y.all.of (W.card • h - V.card • h) (Koszul.coef y W V).1)
    fun _ _ => by rw [add_sub_add_left_eq_sub]; exact Tests.Filtration.of_mem ..).1
  simp only [Prime.Inner.move_central J (Subtype.prop _)] at one
  simp only [Tests.Filtration.value_of (sec ..)] at three
  rw [Prime.rank_mod _ _ _ _ fun _ _ => by rw [add_sub_add_left_eq_sub]; exact Tests.Filtration.of_mem ..] at three
  have own (c) : (Summit.Strong.Defect.forth (CategoryTheory.CategoryStruct.id M) Z).1 c = Z.row c :=
    le_antisymm (by rintro _ ⟨v, -, rfl⟩; exact v.2) fun v m => ⟨⟨v, m⟩, trivial, rfl⟩
  rw [defect_koszul_rows _ mem fun _ => rfl, genericSpanFlaw, mul_sub, Finset.mul_sum, mul_left_comm, one, two]
  simp only [own]
  refine congrArg₂ (· - 2 * ·) (Finset.sum_congr rfl fun V _ => ?_) ((ENNReal.toReal_ofReal (Mx.rk_nonneg _)).symm.trans (congrArg _ (three.symm.trans (congrArg _ Submodule.pi_univ_bot))))
  rw [F.mass_eq few off (conv (above V)), ← row (conv (above V)) (above V)]; exact length_map_of_injective (C.inj _) _

omit ring pencils full ample fit start whole pole eff in
theorem relLength_img_map_opField {K K' γ : Type} [OpField K] [OpField K'] [Fintype γ] (f : K →+* K') (x : Matrix α β K) (y : Matrix α γ K) :
    xs (Mx.img (x.map f)) (Mx.img (y.map f)) = xs (Mx.img x) (Mx.img y) := by rw [xs, xs, toReal_rank_img_eq_rank_sub, toReal_rank_img_eq_rank_sub, ← Matrix.fromCols_map, rk_ring, rk_ring]

variable (R Φ) in
def charted (p : IsConvex b.1) (z : Matrix (Σ _ : Unit, Fin (k b)) β (Up Γ.E)) : Matrix (Fin (k b)) β Ω := ((R b p).U.map 𝐞).map N.Φ * (z.submatrix (⟨(), ·⟩) id).map Φ

section
omit ring pencils full ample fit start whole pole eff

theorem step_submatrix (p : IsConvex a.1) (q : IsConvex b.1) (s) (z : Matrix _ β (Up Γ.E)) : (Sites.step Γ R p q s * z).submatrix (⟨(), ·⟩) id =
    Γ.lift (NearSectionPair.sec (R a p).1 (R b q).1 (QuaternionForms.move T.free s)) * z.submatrix (⟨(), ·⟩) id := Matrix.ext fun _ _ => by
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_unique]; rfl

theorem farMat_charted (comp : ∀ z, Φ (Prime.Yoneda.up Γ.j z) = N.Φ z) {s} (j : Prime.Joins a b s) {z : Matrix (Σ _ : Unit, Fin (k a)) β (Up Γ.E)}
    (one : Γ.lift (R a j.1).one * z.submatrix (⟨(), ·⟩) id = z.submatrix (⟨(), ·⟩) id) :
    (Sites.inner R).farMat a b s ⬝ charted R Φ j.1 z = charted R Φ j.2 (Sites.step Γ R j.1 j.2 s * z) := by
  have lift {m n} (x : Matrix (Fin m) (Fin n) (Up F)) : (Γ.lift x).map Φ = x.map N.Φ := Matrix.ext fun _ _ => comp _
  rw [Sites.farMat_eq j, charted, charted, step_submatrix]
  refine .trans ?_ (congrArg (fun y : Matrix (Fin (k a)) β _ => ((R b j.2).U.map 𝐞).map N.Φ ⬝ (Γ.lift (NearSectionPair.sec (R a j.1).1 (R b j.2).1 (QuaternionForms.move T.free s)) ⬝ y).map Φ) one)
  have e : (Γ.lift (R a j.1).one).map Φ = ((R a j.1).V.map 𝐞).map N.Φ * ((R a j.1).U.map 𝐞).map N.Φ := by rw [lift, ← Matrix.map_mul, ← Matrix.map_mul, Sites.Row.inv]
  beta_reduce; rw [Matrix.map_mul (f := Φ), Matrix.map_mul (f := Φ), e, lift]
  exact (Matrix.mul_assoc ..).trans ((Matrix.mul_assoc ..).trans (congrArg _ (congrArg _ (Matrix.mul_assoc ..).symm)))

theorem relLength_img_charted_le (p : IsConvex b.1) (x : Matrix _ α (Up Γ.E)) (y : Matrix _ β _) : xs (Mx.img (charted R Φ p x)) (Mx.img (charted R Φ p y)) ≤ xs (Mx.img x) (Mx.img y) := by
  grw [charted, charted, Mx.img_mul, Mx.img_mul, relLength_map_le₂, relLength_img_map_opField, ← relLength_map_le₂ (LinearMap.funLeft _ _ (⟨(), ·⟩)) (Mx.img x)]
  exact (congrArg₂ xs (LinearMap.range_comp (Mx.lin x) (.funLeft _ _ (⟨(), ·⟩))) (LinearMap.range_comp (Mx.lin y) (.funLeft _ _ (⟨(), ·⟩)))).le

end

variable (Φ) in
def IsOdd {j : C₀ →+* Up Γ.E} (Z : Summit.Generic.Part M) (sub : Sites.Sub Γ R j) (s : Finset (Deg H)) : Prop := ∃ γ, ∀ c ∈ s, ∀ p : IsConvex c.1,
  ∃ z : Matrix _ (Σ _ : Unit, Fin (k c)) _, Mx.img z = sub.row p ∧ Mx.img ((charted R Φ p z).map ((Sites.inner R).turn γ)) = Rk.closure ((Z.row c).map (C.ι p)) ∧
    ∀ r l, Lies (N.site '' .range J₀)ᶜ ((Sites.inner R).turn γ (charted R Φ p z r l))

open scoped Classical in
set_option maxHeartbeats 1600000 in
theorem exists_giving {j : C₀ →+* Up Γ.E} (holds : Sites.Holds Γ R j) (comp : ∀ z, Φ (Prime.Yoneda.up Γ.j z) = N.Φ z) (tame : ∀ z, Φ (j z) ∈ Set.range A.ι) (room : ¬(Set.range J₀)ᶜ.Countable)
    (Z₀ : Summit.Generic.Part M) (sub : Sites.Sub Γ R j)
    (row : IsConvex a.1) (s : Finset (Deg H)) (odd : IsOdd C Φ Z₀ sub (insert a s)) (inside : ∀ c ∈ s, IsInside (c - a)) {ε : ℝ} (pos : 0 < ε) :
    ∃ (Z : _) (x : _) (g : Sites.Germ Γ R (a := a) x), Shuts Θ Z ∧ ((∀ (γ : 𝔖) z, γ • Φ (j z) ∈ (Φ.comp j).range) → C.IsOver (Φ.comp j) Z) ∧
      Rk (Z₀.row a) (Z.row a) ≤ .ofReal ε ∧ (∀ c ∈ s, Rk (Z.row c) (Z₀.row c) ≤ .ofReal ε) ∧
      ∃ n > 0, ∃ U₀ : Set Site, U₀.Countable ∧ ∀ U ⊇ U₀, U.Countable → Gives C loc g U Z n := by
  classical
  have conv (c : s) : IsConvex c.1.1 := sub_add_cancel c.1 a ▸ (inside c c.2).isConvex.add row
  obtain ⟨_, V, few, ⟨⟨one, β, _, z, rfl⟩, U, 𝒵, count, stable, same⟩, close, trim⟩ := sub.exists_trim holds row conv .univ (fun c _ => (inside c c.2).isConvex) pos
  obtain ⟨z, e⟩ : ∃ y : Matrix _ (β ⊕ Unit) C₀, Mx.img (y.map j) = Mx.img (z.map j) := ⟨z.fromCols 0, by simp [Matrix.fromCols_map, Mx.img_fromCols]⟩
  rw [← e] at one same close trim
  choose G val using fun r l => show charted R Φ row (z.map j) r l ∈ A.ι.toRingHom.range by
    rw [charted, Matrix.mul_apply]; exact Subring.sum_mem _ fun _ _ => Subring.mul_mem _ (N.const _) (tame _)
  replace val : (Matrix.of G).map A.ι = charted R Φ row (z.map j) := Matrix.ext val
  replace one : Γ.lift (R a row).one * (z.map j).submatrix (⟨(), ·⟩) id = (z.map j).submatrix (⟨(), ·⟩) id :=
    Matrix.ext_iff_mulVec.2 fun v => (Matrix.mulVec_mulVec ..).symm.trans (one _ ⟨v, rfl⟩)
  obtain ⟨e, x, g, units, eq, fold, off⟩ := Sites.exists_column (.inr ()) comp row val one count stable same
  obtain ⟨γ, moved, odd⟩ : ∃ γ, (∀ r l, Lies (N.site '' .range J₀)ᶜ ((Sites.inner R).turn γ (A.ι (G r l)))) ∧ ∀ c ∈ insert a s, ∀ p : IsConvex c.1,
      ∃ z : Matrix _ (Σ _ : Unit, Fin (k c)) _, Mx.img z = sub.row p ∧ Mx.img ((charted R Φ p z).map ((Sites.inner R).turn γ)) = Rk.closure ((Z₀.row c).map (C.ι p)) := by
    obtain ⟨γ₀, odd⟩ := odd
    choose y spans img out using fun c : {c : (insert a s : Finset _) // IsConvex c.1.1} => odd c.1 c.1.2 c.2
    choose W cW lW fixed using fun c => (Sites.inner R).exists_sites (X := (charted R Φ _ (y c)).map ((Sites.inner R).turn γ₀)) (out c)
    obtain ⟨γ, fix, moved⟩ := (Sites.inner R).exists_turn (a := a) (((Matrix.of G).map A.ι).map ((Sites.inner R).turn γ₀)) room (Set.countable_iUnion cW) (Set.iUnion_subset lW)
    exact ⟨γ * γ₀, fun r l => (Sites.inner R).turn_turn .. ▸ moved r l, fun c m p => ⟨_, spans ⟨⟨c, m⟩, p⟩, .trans (congrArg _ (.trans (Matrix.ext fun _ _ => ((Sites.inner R).turn_turn ..).symm)
      (fixed ⟨⟨c, m⟩, p⟩ γ fun t k => fix t (Set.mem_iUnion_of_mem _ k)))) (img ⟨⟨c, m⟩, p⟩)⟩⟩
  obtain ⟨y, spans, img⟩ := odd a (by simp) row
  obtain ⟨⟨V₁, c₁, o₁⟩, ⟨V₂, c₂, o₂⟩, V₃, c₃, o₃⟩ := And.intro ((Sites.inner R).exists_off ((Matrix.of G).map A.ι))
    (And.intro ((Sites.inner R).exists_off (.of (e · · |>.1))) ((Sites.inner R).exists_off (replicateCol Unit (A.ι ∘ x))))
  obtain ⟨Z, shuts, low, rows, gives⟩ := exists_gives C ring pencils holds.clears full ample fit start whole Θ pole eff g eq (G := ((Matrix.of G).map A.ι).map ((Sites.inner R).turn γ))
    (c₁.union (c₂.union c₃)) fun U le => ⟨moved, fun r => o₃ _ (fun _ => mt (le <| .inr <| .inr ·)) r (), γ, _, e, _, units, rfl, fold, 
      o₁ _ fun _ => mt (le <| .inl ·),
      fun i l => ⟨((off i l).1.inter (o₂ Uᶜ (fun _ => mt (le <| .inr <| .inl ·)) i l)).mono fun _ => not_or.2, (off i l).2⟩⟩
  have back {c : Deg H} (p : IsConvex c.1) {X Y : Submodule _ (M.obj c)} {X' Y'} (x : X.map (C.ι p) ≤ X') (y : Y' ≤ Rk.closure (Y.map (C.ι p))) (l : xs X' Y' ≤ ε) : Rk X Y ≤ .ofReal ε := by
    grw [← Submodule.comap_map_eq_of_injective (C.inj p) Y, ← Rk.map_left, Rk.triangle _ (Rk.closure (Y.map (C.ι p))), Rk.closure_self, add_zero, Rk.mono x y, ← l]
    exact (ENNReal.ofReal_toReal (Prime.Yoneda.Rk_finite _ _)).ge
  have const (c) : N.Φ (𝐞 c) ∈ (Φ.comp j).range := (holds.bounds.const c).imp fun _ e => (congrArg Φ e).trans (comp _)
  have bounded (stable : ∀ (γ : 𝔖) z, γ • Φ (j z) ∈ (Φ.comp j).range) : C.IsOver (Φ.comp j) Z := by
    refine low _ (fun r l => ?_) fun m r l => ?_
    · obtain ⟨w, e⟩ : charted R Φ row (z.map j) r l ∈ (Φ.comp j).range := by
        rw [charted, Matrix.mul_apply]; exact Subring.sum_mem _ fun _ _ => Subring.mul_mem _ (const _) ⟨_, rfl⟩
      rw [val, Matrix.map_apply, ← e]; exact stable _ w
    rw [Sites.farMat_eq m]; simp only [Matrix.mul_apply]
    exact Subring.sum_mem _ fun c _ => Subring.mul_mem _ (Subring.sum_mem _ fun i _ => Subring.mul_mem _ (const _)
      ((holds.mem m ⟨(), i⟩ ⟨(), c⟩).imp fun _ e => (congrArg Φ e).trans (comp _))) (const _)
  refine ⟨Z, x, g, shuts, bounded, back row ((Rk.le_closure _).trans img.ge) (le_trans ?_ ((rows row).1.trans (Rk.le_closure _)))
    (Y' := Mx.img (((Matrix.of G).map A.ι).map ((Sites.inner R).turn γ))) ?_, fun c m => ?_, _, Fintype.card_pos, gives⟩
  · refine Prime.Inner.img_le_farHull row ?_
    rw [← smul_one γ, (Sites.inner R).farMat_smul (.one row), ← Matrix.map_mul, val, farMat_charted comp (.one row) one]
    rw [charted, step_submatrix, Sites.move_one, NearSectionPair.sec_one, one]; rfl
  · exact (relLength_img_map_opField ..).trans_le (val ▸ (relLength_img_charted_le ..).trans (spans ▸ close.1))
  obtain ⟨N₁, near, le⟩ := trim ⟨c, m⟩ (Finset.mem_univ _)
  have p := conv ⟨c, m⟩
  obtain ⟨⟨y, e, img⟩, ⟨w, -, ew⟩, E, hull⟩ := And.intro (odd c (by simp [m]) p) (And.intro (exists_img N₁) ((Sites.inner R).exists_isHull (a := a) c ((Matrix.of G).map A.ι) N.splits))
  refine back p (((rows p).2 (inside c m)).trans (hull.turn γ).img.symm).le img.le ?_
  refine (relLength_img_map_opField ((Sites.inner R).turn γ) (E.map N.splits.ring.subtype) _).trans_le ?_
  refine (relLength_mono₂ (le_img (E := charted R Φ p w) fun D zero => img_le_perp.2 ((hull.2 D).2 ⟨V, few, fun t joins l => ?_⟩)) le_rfl).trans ((relLength_img_charted_le ..).trans ?_)
  · obtain ⟨v, eq⟩ := Mx.img_le_img.1 (((Mx.img_mul ..).trans_le (le t joins l)).trans ((Rk.le_closure _).trans ew.ge))
    rw [val, farMat_charted comp joins one, eq, show charted R Φ p (w * v) = charted R Φ p w * v.map Φ from
      (congrArg _ (Matrix.map_mul (L := w.submatrix (⟨(), ·⟩) id))).trans (Matrix.mul_assoc ..).symm, ← Matrix.vecMul_vecMul, zero, Matrix.zero_vecMul]
  rw [ew, e]; exact (relLength_triangle₂ _ N₁ _).trans (by simpa [xs, Rk.closure_self] using near)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
