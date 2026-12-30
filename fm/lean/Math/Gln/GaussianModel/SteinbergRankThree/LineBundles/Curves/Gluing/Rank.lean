import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.Gluing.Degree

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.Gluing
open CategoryTheory Limits NefGradedModule
universe u
variable {M : Weights} {C : Coefficients} {F : Factor M C} {R : Type u} [Ring R] [Length R] {P Q N T : NefGradedModule M R} {r : ℝ}

def InKer [Fact P.Good] (u : P ⟶ N) (A : Def F P) : Prop := ∀ a, ∀ x ∈ A.1.obj a, u.app a x = 0

open Classical in
variable (F) in
def rank (u : P ⟶ N) : ℝ := if _ : Fact P.Good then ⨅ A : {A : Def F P // InKer u A}, deg (⊤ : Def F P) - deg A.1 else 0

section
variable [p : Fact P.Good] [q : Fact Q.Good] {u : P ⟶ N} {v : Q ⟶ T}

theorem rank_le (A : Def F P) (h : InKer u A) : rank F u ≤ deg (⊤ : Def F P) - deg A := by
  rw [rank, dite_eq_left p]
  exact ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun A => sub_nonneg.2 (deg_le_top A.1)⟩ ⟨A, h⟩ le_rfl

theorem le_rank (h : ∀ A : Def F P, InKer u A → r ≤ deg (⊤ : Def F P) - deg A) : r ≤ rank F u := by
  have : Nonempty {A : Def F P // InKer u A} := ⟨⊥, by simp [InKer]⟩
  rw [rank, dite_eq_left p]; exact le_ciInf fun A => h _ A.2

theorem le_rank_add (h : ∀ (A : Def F P) (B : Def F Q), InKer u A → InKer v B → r + deg A + deg B ≤ deg (⊤ : Def F P) + deg (⊤ : Def F Q)) :
    r ≤ rank F u + rank F v :=
  sub_le_iff_le_add.1 (le_rank fun A a => sub_le_comm.1 (le_rank fun B b => by linarith [h A B a b]))

theorem rank_id : rank F (𝟙 P) = deg (⊤ : Def F P) :=
  le_antisymm (by simpa using rank_le (F := F) (u := 𝟙 P) ⊥ (by simp [InKer])) (le_rank fun A h => by simp [le_bot_iff (a := A) |>.1 h])

theorem deg_sum {b : BinaryBicone P Q} (h : IsSum b) [Fact b.pt.Good] (A : Def F b.pt) : deg A = deg (Def.comap b.inl A) + deg (Def.map b.snd A) := by
  have i (a x) : b.fst.app a (b.inl.app a x) = x := congr($(b.inl_fst).app a x)
  have z (a x) : b.snd.app a (b.inl.app a x) = 0 := congr($(b.inl_snd).app a x)
  have s (a x) : b.inl.app a (b.fst.app a x) + b.inr.app a (b.snd.app a x) = x := congr($(h).app a x)
  rw [← deg_ker_add_map b.snd A, ← deg_ker_add_map b.inl, le_bot_iff (a := _ ⊓ Def.comap b.inl ⊥) |>.1 fun a x m => ?_, deg_bot, zero_add]
  · congr 2; ext a x; simp; grind [s a x]
  · simp at m ⊢; grind [i a x]

theorem deg_top_sum {b : BinaryBicone P Q} (h : IsSum b) [Fact b.pt.Good] : deg (⊤ : Def F b.pt) = deg (⊤ : Def F P) + deg (⊤ : Def F Q) := by
  rw [deg_sum h]; congr 2
  exact top_unique fun a x _ => ⟨b.inr.app a x, trivial, congr($(b.inr_snd).app a x)⟩

end

variable (F R) in
def toRank : Rank fun P : NefGradedModule M R => P.Good where
  rk := rank F
  rk_zero {P Q} p _ := by
    have := Fact.mk p
    exact ((rank_le ⊤ (by simp [InKer])).trans (sub_self _).le).antisymm (le_rank fun A _ => sub_nonneg.2 (deg_le_top A))
  comp_le_left p _ _ u v := have := Fact.mk p; le_rank fun A h => rank_le A fun a x m => by simp [h a x m]
  comp_le_right {P _ _} p q _ u v := by
    have := Fact.mk p; have := Fact.mk q
    refine le_rank fun A h => (rank_le (u := u ≫ v) (Def.comap u A) fun a _ => h a _).trans ?_
    have a := deg_ker_add_map u (Def.comap u A)
    have b := deg_ker_add_map u (⊤ : Def F P)
    rw [inf_eq_right.2 ((Def.gc u).monotone_u bot_le), show Def.map u (Def.comap u A) = Def.map u ⊤ ⊓ A from Subtype.ext (Sub.map_comap ..)] at a
    rw [top_inf_eq] at b
    linarith [deg_sup_add_inf (Def.map u ⊤) A, deg_le_top (Def.map u ⊤ ⊔ A)]
  triangular {P P' _ _ b c} p p' _ _ s _ u z := by
    have := Fact.mk p; have := Fact.mk p'
    have : Fact b.pt.Good := ⟨(p.prod p').of_retract (b.fst ≫ P.inl P' + b.snd ≫ P.inr P') (P.fst P' ≫ b.inl + P.snd P' ≫ b.inr)
      (.trans (by ext; simp) s)⟩
    refine le_rank fun A h => ?_
    have l := rank_le (u := b.inl ≫ u ≫ c.fst) (Def.comap b.inl A) fun a x m => by simp [h a _ m]
    have e : b.snd ≫ b.inr ≫ u ≫ c.snd = u ≫ c.snd := by simpa [z] using congrArg (· ≫ u ≫ c.snd) s
    have r := rank_le (u := b.inr ≫ u ≫ c.snd) (Def.map b.snd A) (by rintro a _ ⟨x, m, rfl⟩; simpa [h a x m] using congr($(e).app a x))
    linarith [deg_sum s A, deg_top_sum (F := F) s]
  add_le p _ u v := have := Fact.mk p; le_rank_add fun A B h k => by
    linarith [rank_le (u := u + v) (A ⊓ B) fun a x m => by simp [h a x m.1, k a x m.2], deg_sup_add_inf A B, deg_le_top (A ⊔ B)]

theorem rank_kills {K : ℕ → NefGradedModule M R} {d : ∀ n, K (n + 1) ⟶ K n} {s} (h : IsResolution d s) :
    rank F (corner (d 1) ((K 1).scalar (M.pow_mem h.mem 2)) (d 0)) ≤ rank F (d 1) + rank F (d 0) := by
  have (n : ℕ) := Fact.mk (h.good n)
  have (n : ℕ) (a : M.nef) := Short.mk ((h.good n).finite a)
  have := Fact.mk ((h.good 2).prod (h.good 1))
  refine le_rank_add fun B A b a => ?_
  let B' : Def F (K 2) := B ⊔ Def.map (d 2) ⊤
  have l : deg B ≤ deg B' := by
    have a := deg_ker_add_map (d 2) (Def.comap (d 2) B)
    have b := deg_ker_add_map (F := F) (d 2) ⊤
    rw [inf_eq_right.2 ((Def.gc _).monotone_u bot_le), show Def.map _ (Def.comap (d 2) B) = Def.map (d 2) ⊤ ⊓ B from Subtype.ext (Sub.map_comap ..), inf_comm] at a
    rw [top_inf_eq] at b
    linarith [deg_sup_add_inf B (Def.map (d 2) ⊤), deg_le_top (Def.comap (d 2) B)]
  obtain ⟨D, e⟩ : ∃ D : Def F ((K 2).prod (K 1)), ∀ c x y, (x, y) ∈ D.1.obj c ↔
      y ∈ A.1.obj c ∧ ∃ z, (d 1).app c z + (K 1).act c c s y = 0 ∧ ∃ w ∈ B'.1.obj c, (K 2).act c c s z + w = x :=
    ⟨Def.map (corner ((K 2).scalar h.mem) 0 (𝟙 _)) (Def.comap (snd ..) A ⊓ Def.comap (fst .. ≫ d 1 + snd .. ≫ (K 1).scalar h.mem) ⊥) ⊔
      Def.map (inl ..) B', fun c x y => by simp [Submodule.mem_sup]; grind⟩
  have k := rank_le (u := corner (d 1) ((K 1).scalar (M.pow_mem h.mem 2)) (d 0)) D fun c ⟨x, y⟩ m => by
    obtain ⟨i, z, o, w, n, rfl⟩ := (e ..).1 m
    obtain ⟨w, j, _, ⟨v, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 n
    have t : s ∈ M.sec (c - c) := by simpa using h.mem
    have : (d 1).app c ((d 2).app c v) = 0 := congr($(h.comp 1).app c v)
    simpa [a c y i, b c w j, this, (d 1).comm t, (K 1).act_act t t, sq] using congrArg ((K 1).act c c s) o
  have x := deg_eq_of_null (A := Def.comap (inl ..) D) (B := B') (fun c x m => (e c x 0).2 ⟨zero_mem _, 0, by simpa⟩) fun c => by
    have := length_map_sup_sub_le .id (B := LinearMap.range ((d 2).app c)) (B' := B'.1.obj c) (by simp [B']) ((LinearMap.ker ((d 1).app c)).map ((K 2).act c c s))
    refine (realLength_mono fun x m => ?_).trans (sub_nonpos.1 (this.trans (sub_nonpos.2 (lenMod_eq_zero.1 (h.kills 1 c)))))
    obtain ⟨-, z, o, w, n, rfl⟩ := (e c x 0).1 m
    exact Submodule.add_mem_sup ⟨_, ⟨z, by simpa using o, rfl⟩, rfl⟩ n
  have y := deg_eq_of_null (A := A) (B := Def.map (snd ..) D) (by rintro c _ ⟨x, m, rfl⟩; exact ((e ..).1 m).1) fun c => by
    let f := (LinearMap.range ((d 1).app c)).mkQ ∘ₗ (K 1).act c c s
    have : len ((A.1.obj c).map f) = 0 := by
      rw [← nonpos_iff_eq_zero, ← h.kills 0 c, Submodule.map_comp]
      exact len_mono (Submodule.map_mono (Submodule.map_mono (a c)))
    refine (length_inf_ker_add_map f (A.1.obj c)).ge.trans (add_le_of_le_of_nonpos (realLength_mono fun y ⟨m, n⟩ => ?_) (by simp [rlen, this]))
    obtain ⟨z, o⟩ := (Submodule.Quotient.mk_eq_zero _).1 n
    exact ⟨_, (e c _ y).2 ⟨m, -z, by simp [o], 0, zero_mem _, rfl⟩, rfl⟩
  have := deg_sum (isSum (K 2) (K 1)) D
  have := deg_top_sum (F := F) (isSum (K 2) (K 1))
  linarith

variable (F R) in
theorem rank_id_le : ∃ (c : ℝ) (W : Finset M.nef), ∀ P : NefGradedModule M R, P.Good → rank F (𝟙 P) ≤ c * ∑ a ∈ W, P.hilbert a := by
  obtain e | ⟨⟨x⟩⟩ := isEmpty_or_nonempty C.X
  · exact ⟨0, ∅, fun P p => by have := Fact.mk p; simpa [rank_id] using (deg_quot (c := 0) e.elim (⊥ : Def F P)).2⟩
  obtain ⟨c, b⟩ := C.bounded
  have f := (Set.finite_range fun p : C.T × Finset (Fin 3) => F.base - ∑ i, F.curve p.1 i + 2 • ∑ i ∈ p.2, F.curve p.1 i).preimage
    (Subtype.val_injective (p := (· ∈ M.nef))).injOn
  refine ⟨|c| * Fintype.card C.T, f.toFinset, fun P p => ?_⟩
  have := Fact.mk p
  have z (a) : 0 ≤ P.hilbert a := ENNReal.toReal_nonneg
  have l (t) : vec (⊤ : Def F P) t ≤ ∑ a ∈ f.toFinset, P.hilbert a := by
    grw [vec_top (C.colour x), central, Finset.sum_le_card_nsmul .univ _ (∑ a ∈ f.toFinset, P.hilbert a) fun I _ => ?_]
    · simp
    refine (le_abs_self _).trans ?_
    split_ifs with m
    · simpa only [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (z _)] using
        Finset.single_le_sum (fun a _ => z a) (a := ⟨_, m⟩) (f.mem_toFinset.2 ⟨(t, I), rfl⟩)
    · simpa using Finset.sum_nonneg fun a _ => z a
  have := (deg_quot (fun x t => (b x t).trans (le_abs_self c)) (⊥ : Def F P)).2
  grw [Finset.sum_le_sum fun t _ => l t] at this
  simpa [rank_id, mul_assoc] using this

end SteinbergRankThree.Bundles.Curves.Gluing
