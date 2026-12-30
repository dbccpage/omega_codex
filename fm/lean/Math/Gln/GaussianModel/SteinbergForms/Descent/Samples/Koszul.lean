import Gln.GaussianModel.SteinbergForms.Descent.Samples.Ranks
import Gln.GaussianModel.SteinbergForms.Descent.Samples.SimpleModuleCube

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
open GaussianFoundations.Laurent (Op)

variable {K Ω : Lin} [Tensor K] [Tensor Ω] {J J' I : Type} [Preorder J] [Preorder J'] [DecidableEq I] {B : FreeIntComplex}

omit [Tensor Ω] in
theorem fun_sum_mem {α ι : Type} {X : Ω.Sub ι} {s : Finset α} {f : α → ι → Ω.M} (h : ∀ a ∈ s, f a ∈ X) : (fun i => ∑ a ∈ s, f a i) ∈ X :=
  sum_fn s f ▸ sum_mem h

structure Sections (G : Cx Ω (Finset I)) (x : I → Ω.Sub Unit) (V : I → Set Site) : Prop where
  pairwise : Pairwise fun k l => Disjoint (V k) (V l)
  «on» (k) : On (V k) (x k)
  off {k S} (n) : k ∉ S → On (V k)ᶜ (G.sub n S)

namespace Sections
variable {G : Cx Ω (Finset I)} {x : I → Ω.Sub Unit} {V : I → Set Site} (s : Sections G x V) {k : I} {l : List I}
include s

theorem indep (m : k ∉ l) (S : Finset I) (n) : Indep ((G.koszul x l).sub n (S.erase k)) (x k) :=
  (On.indep_compl (s.on k) (koszul_mem (fun j i => On.compl (s.on j) (s.pairwise (by grind))) (fun n _ _ => s.off n (by grind)) n)).symm

theorem size_le (d : l.Nodup) {b : ℝ} (u : ∀ S, G.size S ≤ b) (S) : (G.koszul x l).size S ≤ 2 ^ l.length * b := by
  induction l generalizing S with
  | nil => simpa using u S
  | cons k l ih =>
    rw [List.nodup_cons] at d
    grw [koszul_cons, Cx.Hom.size_cone_le, size_cut (by exact s.indep d.1 S), mul_le_of_le_one_right (Cx.size_nonneg ..) (rk_le_one _)]
    exact (add_le_add (ih d.2 _) (ih d.2 _)).trans_eq (by simp; ring)
end Sections

theorem size_source_le {A E : Cx Ω J} (f : A.Hom E) (j) : A.size j ≤ E.size j + f.cone.size j :=
  hasSum_le (f := (A.h · j) ∘ Equiv.addRight 1) (g := fun n => ((E.h · j) ∘ Equiv.addRight 1) n + f.cone.h n j) (fun n => f.h_source_le n j)
    ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 (hasSum_size A j))
    (((Equiv.addRight (1 : ℤ)).hasSum_iff.2 (hasSum_size E j)).add (hasSum_size f.cone j))

theorem h_cone_incl {A' A : Cx Ω J} (f : A'.Hom A) (inj : ∀ x : _ → Ω.M, f.mat.app x = 0 → x = 0) (n j) :
    f.cone.h n j = exc (A.sub n j) ((A'.sub n j).map f.mat) - exc ((A.sub n j).map A.d) ((A'.sub (n + 1) j).map f.mat) -
      exc ((A.sub (n - 1) j).map A.d) ((A'.sub n j).map f.mat) := by
  have r (X : Ω.Sub A'.ι) : rk (X.map f.mat) = rk X := rk_map_eq fun x _ => inj x
  have k (n) : f.rank n j = rk (A'.cycles n j) - rk (A.bounds n j ⊓ (A'.sub n j).map f.mat) := by
    have : A'.cycles n j ⊓ (A.bounds n j).comap f.mat = A'.sub n j ⊓ (A.bounds n j).comap f.mat := le_antisymm (fun _ m => ⟨m.1.1, m.2⟩)
      fun _ m => ⟨⟨m.1, inj _ (by rw [← f.comm]; exact (Cx.mem_cycles.1 (A.bounds_le n j m.2)).2)⟩, m.2⟩
    rw [f.rank_eq_inf, this, ← r (_ ⊓ _), map_inf_comap, inf_comm]
  have l : (A'.sub n j).map f.mat ≤ A.sub n j := map_le_iff.2 fun _ => f.mem
  rw [f.h_cone, k, k, A.h_eq_sub, ← A.bounds_succ, ← Cx.bounds, excess_eq_rank_sub_rank_inf₂ (A.bounds ..), excess_eq_rank_sub_rank_inf₂ (A.bounds ..), excess_of_ge₂ l, r]
  linarith [A'.h_eq n j, A'.h_eq (n + 1) j, A'.h_eq_sub n j]

variable [Fintype J] [DecidableEq J]

def formula {R : Type} [Ring R] [Fintype B.κ] (c : B.κ → J) (p : B.κ → R) (m : Mat B.κ B.κ) (n : ℤ) : Matrix J J R :=
  .of fun w' w => ∑ b with c b = w', ∑ a with c a = w, m.row b a • if B.deg a = n then p a else 0

set_option maxHeartbeats 600000 in
theorem h_act_incl [Fintype B.κ] {T : Oper Ω B J J'} {j} {p : B.κ → Op Ω} (inj : Function.Injective (T.corner · j)) (idem : ∀ a x, p a (p a x) = p a x)
    (t : ∀ y, y ∈ T.sub j ↔ ∀ a, p a (y a) = y a) {D : Dg Ω J} {d X Y dd a b c a' b' c'} (f : Cx.Hom (J := J) ⟨D.ι, d, X, dd, a, b, c⟩ ⟨D.ι, d, Y, dd, a', b', c'⟩)
    (e : f.mat = 1) (same : ∀ n ≠ 0, X n = Y n) (bot : X 0 = D.bot) (top : Y 0 = D.top) (z : ∀ w, ∀ x ∈ D.top w, d.app x = 0)
    (i : ∀ a, Indep (D.top (T.corner a j)) (p a).graph) (n) : (T.act f.cone).h n j =
      D.rank (formula (T.corner · j) p 1 n) - D.rank (formula (T.corner · j) p B.d n) - D.rank (formula (T.corner · j) p B.d (n - 1)) := by
  let A : Cx Ω J := ⟨D.ι, d, X, dd, a, b, c⟩
  let E : Cx Ω J := ⟨D.ι, d, Y, dd, a', b', c'⟩
  have key (n k) (m : Mat B.κ B.κ) (M : Mat (D.ι × B.κ) (D.ι × B.κ)) (s : ∀ {a b}, m.row b a ≠ 0 → B.deg b = B.deg a + k)
      (u : ∀ x ∈ (T.act A).sub n j, M.app x ∈ (T.act A).sub (n + k) j) (v : ∀ x ∈ (T.act E).sub n j, M.app x ∈ (T.act E).sub (n + k) j)
      (w : ∀ x : _ → Ω.M, (∀ a, d.app (fun i => x (i, a)) = 0) → M.app x = (m.right _).app x) :
      exc (((T.act E).sub n j).map M) ((T.act A).sub (n + k) j) = D.rank (formula (T.corner · j) p m n) := by
    obtain ⟨g, hg⟩ : ∃ g : Ω.Map (J × D.ι) (D.ι × B.κ), ∀ x q, g x q = if B.deg q.2 = n then p q.2 (x (T.corner q.2 j, q.1)) else 0 :=
      ⟨.comp (.ofMat (.pull .swap)) (.tuple fun a => (diag _ (if B.deg a = n then p a else 0)).comp (.ofMat (.pull (T.corner a j, ·)))),
        fun x q => by split <;> simp [*]⟩
    have part {x} (h : x ∈ Lin.Sub.pi D.top) (a) : (fun i => g x (i, a)) ∈ D.top (T.corner a j) := by
      by_cases e : B.deg a = n <;> simp [hg, e, Op.apply_mem (i a) (Lin.Sub.mem_pi.1 h _)]
    have mem {x} (h : x ∈ Lin.Sub.pi D.top) : g x ∈ (T.act E).sub n j := (mem_act ..).2 ⟨fun _ => (t _).2 fun a => by rw [hg]; split <;> simp [idem], fun a => by
      by_cases e : B.deg a = n; simpa [E, e, top] using part h a; simp [hg, e]⟩
    have sub {x n} (h : x ∈ (T.act E).sub n j) : x ∈ (T.act A).sub n j ↔ ∀ a, B.deg a = n → (fun i => x (i, a)) ∈ D.bot (T.corner a j) := by
      rw [mem_act] at h; rw [mem_act, and_iff_right h.1]; refine forall_congr' fun a => ?_
      by_cases e : B.deg a = n; exacts [by simp [A, e, bot]; rfl, by simpa [A, e, same (n - B.deg a) (by omega)] using! h.2 a]
    have iff {x} (h : x ∈ Lin.Sub.pi D.top) : M.app (g x) ∈ (T.act A).sub (n + k) j ↔ D.hom (formula (T.corner · j) p m n) x ∈ Lin.Sub.pi D.bot := by
      have val (w') : (fun i => D.hom (formula (T.corner · j) p m n) x (w', i)) = ∑ b with T.corner b j = w', fun i => m.app (fun a => g x (i, a)) b := by
        ext i; simp [formula, Mat.app_eq_sum m]; rw [sum_comm]; congr! 1 with b
        rw [← sum_fiberwise (s := univ) (T.corner · j) fun a => m.row b a • g x (i, a)]; congr! 2 with w _ a k
        simp at k; by_cases e : B.deg a = n <;> simp [hg, e, k]
      rw [sub (v _ (mem h)), w _ fun a => z _ _ (part h a)]; simp only [Lin.Sub.mem_pi, val, Mat.right_app]
      refine ⟨fun H w => sum_mem fun b k => ?_, fun H b _ => by classical simpa [inj.eq_iff, sum_filter] using H (T.corner b j)⟩
      obtain rfl : T.corner b j = w := by simpa using k
      refine by_cases (H b) fun e => ?_
      convert Lin.Sub.fun_zero_mem _; exact app_eq_zero fun a r => by have := s r; rw [hg]; exact ite_eq_right (by simp only; omega)
    rw [quotRank_map_eq_comap, Dg.rank, quotRank_image_eq_preimage]
    refine le_antisymm (excess_le_of_onto g (fun y h => ?_) fun x h k => (iff h).2 (Lin.Map.mem_preimage.1 k))
      (quotRank_le_of_injective_map g (fun _ => mem) fun x h k => Lin.Map.mem_preimage.2 ((iff h).1 k))
    have h' := (mem_act ..).1 h
    have k : (fun q : J × D.ι => ∑ a with T.corner a j = q.1, if B.deg a = n then y (q.2, a) else (0 : Ω.M)) ∈ Lin.Sub.pi D.top := Lin.Sub.mem_pi.2 fun w => by
      dsimp only; refine fun_sum_mem (s := univ.filter (T.corner · j = w)) (f := fun a i => if B.deg a = n then y (i, a) else 0) fun a k => ?_
      simp at k; by_cases e : B.deg a = n; simpa [E, e, k, top] using! h'.2 a; simp only [e, ↓reduceIte]; exact zero_mem (D.top _)
    exact ⟨_, k, u _ ((sub (sub_mem h (mem k))).2 fun a e => by classical simp [hg, e, inj.eq_iff, sum_filter, (t _).1 (h'.1 _) a]; exact zero_mem (D.bot _))⟩
  have k (n) := key n 1 B.d (B.total d) B.support (fun _ => (T.act A).d_mem) (fun _ => (T.act E).d_mem) (by simp +contextual)
  rw [(T.coneIso f).isQuasi.h_eq, ← k, ← k, ← key n 0 1 1 (fun {_ b} r => of_row_ne_zero r (fun a => B.deg b = B.deg a + 0) fun x h => by simpa using h b (by simp))
    (by simp +contextual only [Mat.one_app, add_zero, implies_true]) (by simp +contextual only [Mat.one_app, add_zero, implies_true]) (by simp),
    Lin.Sub.map_one, add_zero, sub_add_cancel]
  have o : (T.actHom f).mat = 1 := by ext; simp [Oper.actHom, e]
  rw [h_cone_incl _ (by rw [o]; simp), o, Lin.Sub.map_one, Lin.Sub.map_one]

def combine (φ : GaussianFoundations.Hom K Ω) (D : Dg Ω J) : (Matrix J J (Op K) →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun C => D.rank (C.map (·.map φ))

variable (K) in
def lying (W : J → Set Site) : Submodule ℝ (Matrix J J (Op K) →₀ ℝ) :=
  Finsupp.supported ℝ ℝ {C | ∀ w' w, (¬w ≤ w' → C w' w = 0) ∧ On (W w) (C w' w).graph}

theorem exists_meet {V : I → Set Site} {π : I → Op K} (d : Pairwise fun k l => Disjoint (V k) (V l)) (p : ∀ k, π k * π k = π k ∧ On (V k) (π k).graph)
    (R : Finset I) : ∃ q : Op K, q * q = q ∧ On (⋃ k ∈ R, V k) q.graph ∧ q.range = R.inf fun k => (π k).range := by
  induction R using Finset.induction with
  | empty => exact ⟨1, by simp, by simp, by ext; simp⟩
  | insert k R n ih =>
    obtain ⟨q, i, o, e⟩ := ih
    have c := Twigs.commute (p k).2 (On.compl o (Set.disjoint_iUnion₂_right.2 fun l m => d (by grind)))
    refine ⟨π k * q, IsIdempotentElem.mul_of_commute c (p k).1 i, by rw [set_biUnion_insert]; exact Twigs.op_mul (On.inl (p k).2) (On.inr o), ?_⟩
    rw [inf_insert, ← e]; ext x; simp
    have c (y) : π k (q y) = q (π k y) := DFunLike.congr_fun c.eq y
    have j (y) : π k (π k y) = π k y := DFunLike.congr_fun (p k).1 y
    exact ⟨fun ⟨y, e⟩ => ⟨⟨_, e⟩, _, c y ▸ e⟩, fun ⟨⟨y, a⟩, z, b⟩ => ⟨z, by rw [b, ← a, j]⟩⟩

theorem exists_combination {V : I → Set Site} {π : I → Op K} (d : Pairwise fun k l => Disjoint (V k) (V l)) (p : ∀ k, π k * π k = π k ∧ On (V k) (π k).graph)
    {l : List I} (nd : l.Nodup) (S : Finset I) (f : Finset I ↪o J) {W : J → Set Site} (w : ∀ k R, k ∉ R → V k ⊆ W (f R)) :
    ∃ L ∈ lying K W, ∀ {Ω : Lin} [Tensor Ω] (φ : GaussianFoundations.Hom K Ω) (g : Equiv.Perm Site), (∀ {A} {c : Op K}, On A c.graph → On (g '' A) (c.map φ).graph) →
      (∀ D : Diagram Ω J, D.LiesOn (fun w => (g '' W w)ᶜ) →
        ((D.comap f f.monotone).toTwoTermComplex.koszul (fun k => φ (π k).range) l).size S = combine φ D.dg L) ∧
      ∀ E : Cx Ω J, E.In (fun w => On (g '' W w)ᶜ) →
        combine φ E.dg L ≤ ((E.comap f f.monotone).koszul (fun k => φ (π k).range) l).size S + 2 * (2 ^ l.length * ∑ w, off E w) := by
  obtain ⟨B, c, inj, sub, H⟩ := exists_koszul nd
  have := Fintype.ofFinite B.κ
  choose q idem o r using fun a => exists_meet d p (l.toFinset \ c a)
  let u (a) := f (S \ l.toFinset ∪ c a)
  replace o (a) : On (W (u a)) (q a).graph := On.mono (o a) (Set.iUnion₂_subset fun k m => w _ _ (by grind))
  let F (m n) : Matrix J J (Op K) →₀ ℝ := .single (formula u q m n) 1
  have ok {m : Mat B.κ B.κ} (s : ∀ {a b}, m.row b a ≠ 0 → u a ≤ u b) (n) : F m n ∈ lying K W := Finsupp.single_mem_supported _ _ fun w' w =>
    ⟨fun n => sum_eq_zero fun b x => sum_eq_zero fun a y => by rw [show m.row b a = 0 by have := @s a b; grind, zero_smul],
      Twigs.op_sum fun b => Twigs.mem_ops.1 <| Subring.sum_mem _ fun a y => zsmul_mem (by simp at y; split; exacts [y ▸ o a, zero_mem _]) _⟩
  refine ⟨∑ n ∈ univ.image B.deg ∪ univ.image (B.deg · + 1), (F 1 n - F B.d n - F B.d (n - 1)), ?_, fun {Ω} _ φ g mv => ?_⟩
  · obtain ⟨T, e, -⟩ := H (⊤ : I → K.Sub Unit)
    have k (n) := ok (m := B.d) (fun r => f.monotone (by simpa only [e] using T.support r S)) n
    exact sum_mem fun n _ => sub_mem (sub_mem (ok (fun {_ b} r => of_row_ne_zero r (u · ≤ u b) fun x h => by simpa using h b le_rfl) n) (k _)) (k _)
  obtain ⟨T, e, m, iso⟩ := H fun k => φ (π k).range
  have key {D : Dg Ω J} {d X Y dd a b c a' b' c'} (i : Cx.Hom (J := J) ⟨D.ι, d, X, dd, a, b, c⟩ ⟨D.ι, d, Y, dd, a', b', c'⟩) (one : i.mat = 1)
      (same : ∀ n ≠ 0, X n = Y n) (bot : X 0 = D.bot) (top : Y 0 = D.top) (z : ∀ w, ∀ x ∈ D.top w, d.app x = 0) (t : ∀ w, On (g '' W w)ᶜ (D.top w)) :
      (T.act (i.cone.comap f f.monotone)).size S = combine φ D (∑ n ∈ univ.image B.deg ∪ univ.image (B.deg · + 1), (F 1 n - F B.d n - F B.d (n - 1))) := by
    have j (a x) : (q a).map φ ((q a).map φ x) = (q a).map φ x := DFunLike.congr_fun (IsIdempotentElem.map (idem a) (Op.mapHom φ)).eq x
    have k (m n) : (formula u q m n).map (·.map φ) = formula u (fun a => (q a).map φ) m n := by
      ext1; change Op.mapHom φ _ = formula u (fun a => Op.mapHom φ (q a)) ..; simp only [formula, Matrix.of_apply, map_sum, map_zsmul, apply_ite (Op.mapHom φ), map_zero]
    have h := h_act_incl (T := via f f.monotone T) (j := S) (fun a b k => inj (by
        have := sub a; have := sub b; simp only [via_corner, e, f.eq_iff_eq, Finset.ext_iff] at k; ext t; have := k t; grind)) j (fun y => ?_)
      i one same bot top z fun a => (On.indep_compl (mv (o a)) (by simpa [e] using t (u a))).symm
    · simp only [via_corner, e] at h
      refine (finsum_congr h).trans ((finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun n m => ?_)).trans (by
        simp only [combine, map_sum, map_sub, F, Finsupp.linearCombination_single, one_smul, k]; rfl))
      simp [← eq_sub_iff_add_eq] at m; simp [formula, m, Dg.rank, Lin.Map.image_le_iff, SetLike.le_def]
    refine (m S y).trans (forall_congr' fun a => ?_)
    have := congrArg ((fun _ => y a) ∈ φ ·) (r a)
    rw [← Op.range_map] at this; simp [-Op.range_map] at this
    rw [← this]; exact ⟨fun ⟨x, e⟩ => e ▸ j a x, fun e => ⟨_, e⟩⟩
  refine ⟨fun D o => (size_eq (iso _).some.isQuasi S).trans (key (D := D.dg) (X := (Cx.single D.bot D.bot_mono).sub) (Y := (Cx.single D.top D.top_mono).sub)
    (dd := (Cx.single D.top D.top_mono).dd) (a := Cx.mono _) (b := Cx.d_mem _) (c := Cx.bounded _) (a' := Cx.mono _) (b' := Cx.d_mem _) (c' := Cx.bounded _)
    ⟨1, by simp, fun {n j x} h => by dsimp only at h ⊢; split_ifs at h ⊢; exacts [by simpa using D.bot_le j h, by simpa using h]⟩
    rfl (by simp +contextual) rfl rfl (by simp) fun w => (o w).1), fun E o => ?_⟩
  let A : Cx Ω J := ⟨E.ι, E.d, fun n j => if n = 0 then E.bounds 0 j else (E.trunc 1).sub n j, E.dd, fun n => by split; exacts [E.bounds_mono 0, (E.trunc 1).mono n],
    fun {n j x} h => by
      by_cases z : n = 0
      · rw [ite_eq_left z] at h; rw [(Cx.mem_cycles.1 (E.bounds_le _ _ h)).2]; exact zero_mem _
      rw [ite_eq_right z] at h; by_cases z : n + 1 = 0
      exacts [by rw [ite_eq_left z, ← z, E.bounds_succ]; exact ⟨x, (Cx.mem_trunc.1 h).1, rfl⟩, by rw [ite_eq_right z]; exact (E.trunc 1).d_mem h],
    by filter_upwards [(E.trunc 1).bounded, Filter.eventually_cofinite_ne 0] with n a b j using (ite_eq_right b).trans (a j)⟩
  let i : A.Hom (E.trunc 1) := ⟨1, by simp [A], fun {n j x} h => by
    rw [Mat.one_app]; obtain rfl | z := eq_or_ne n 0; exacts [E.bounds_le 0 j h, by simpa only [A, ite_eq_right z] using h]⟩
  have small {X : Cx Ω J} (x : X.In fun w => On (g '' W w)ᶜ) (u : ∀ n w, X.h n w ≤ if n = 0 then 0 else E.h n w) :
      (T.act (X.comap f f.monotone)).size S ≤ 2 ^ l.length * ∑ w, off E w := by
    rw [← size_eq (iso _).some.isQuasi]
    exact Sections.size_le (V := (g '' V ·)) ⟨fun _ _ n => (Set.disjoint_image_iff g.injective).2 (d n), fun k => by simpa using Twigs.range_mem (mv (p k).2),
      fun n m => On.mono (x n _) (by gcongr; exact w _ _ m)⟩ nd
        (fun R => (hasSum_le (u · _) (hasSum_size X (f R)) (hasSum_off ..)).trans (single_le_sum (fun w _ => off_nonneg E w) (mem_univ _))) S
  have cone {X Y : Cx Ω J} (j : X.Hom Y) : (T.act (j.cone.comap f f.monotone)).size S = (T.actHom (j.comap f f.monotone)).cone.size S :=
    size_eq (T.coneIso (j.comap f f.monotone)).isQuasi S
  have x := small ((o.trunc 1).cone o (E.ofTrunc 1)) fun n w => by have := E.h_nonneg n w; rw [Cx.h_cone_ofTrunc]; split_ifs <;> first | linarith | omega
  have y := small (X := A) (fun n w => by dsimp only [A]; split; exacts [o.bounds .., o.trunc 1 n w]) fun n w => by
    split_ifs with z
    · subst z; exact (excess_eq_zero₂.2 inf_le_left).le
    obtain l | l := lt_or_gt_of_ne z
    · exact le_of_eq (by simp [A, Cx.h, Cx.cycles, Cx.bounds, z, l, show n - 1 ≠ 0 by omega, show n < 1 by omega])
    exact Cx.h_le_rk.trans (by simp [A, z, l.not_gt, show ¬n < 1 by omega, E.h_nonneg])
  rw [← key (D := E.dg) i rfl (fun n z => funext fun _ => ite_eq_right z) rfl rfl (by simp +contextual) (o.cycles 0), size_eq (iso _).some.isQuasi]
  refine (cone i).trans_le ((Cx.Hom.size_cone_le ..).trans ?_)
  linarith [size_source_le (T.actHom ((E.ofTrunc 1).comap f f.monotone)) S, cone (E.ofTrunc 1)]

end SteinbergForms.Descent.Sample
