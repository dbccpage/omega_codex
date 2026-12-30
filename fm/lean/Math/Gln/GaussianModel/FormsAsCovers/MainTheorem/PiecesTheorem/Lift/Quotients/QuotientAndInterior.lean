import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Quotients.Spans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.LiftOfRounding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open GaussianFoundations GaussianFoundations.Laurent Matrix
open QuaternionForms (Rk Mx.rk Mx.img Mx.lin)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (ground)
open FormsAsCovers.Summit.Generic (kind)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P L ρ o I : Type} [Divisors P] [OpField L] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {z W h a b : Deg H}
  [Fintype ρ] [DecidableEq ρ] [Fintype o] [DecidableEq o] [Nonempty o] {deg : ρ → Deg H} {R R' S : Inner Y H A} (split : B.SplitsAt tripleUltrafilter) {c c' : B.Cell tripleUltrafilter} {m : ℕ}

def after (q : R'.Map R) (π : R.Map S) : R'.Map S :=
  ⟨fun a => π.app a * q.app a, (q.toHom.arrow.comp π.toHom split).isLocal, (q.toHom.arrow.comp π.toHom split).comm, fun p => by rw [Matrix.mul_assoc, q.one p]⟩

variable {split}

theorem rows_mul {α β γ δ : Type} [Fintype β] (x : Matrix α β L) (y : Matrix β γ L) (e : δ → α) : x.submatrix e id ⬝ y = (x ⬝ y).submatrix e id := rfl

set_option maxHeartbeats 1600000 in
theorem Term.link_ker {k : Fits X z W h} {f : _ →+* L} {size} (t : Term R split k c m f size) (s : Term S split k c m f size) (q : R'.Map R) (π : R.Map S) {x : Deg H → o → _}
    (mem : ∀ (g : Deg H) l, Subtype.val (x g l) ∈ Y.all.sec g) (Φ : Matrix o o L →+* Op (c'.Λ m).L) (l : o) (loc : ∀ x, B.IsLocal x → c'.loc m x = Φ (.diagonal fun _ => f (c.loc m x)))
    (p : Cvx a.1) (v) : letI w := (k.win fun g => c.mat m (π.app (g + a))).map f
    (Mx.img (w * t.Z a) ≤ Mx.img (s.Z a) → t.link q.toHom x Φ l a *ᵥ v = 0 → s.link (after split q π).toHom x Φ l a *ᵥ v = 0) ∧
    ∀ {b σ} {D : Matrix _ (k.TwoRowIndex R.n a) L} {U V}, Joins (Y := Y) a b (fun _ => σ) → t.act a b σ = D ⬝ U + V ⬝ (s.proj a ⬝ w) → s.link (after split q π).toHom x Φ l a *ᵥ v = 0 →
      t.link q.toHom x Φ l b *ᵥ (R'.cone split c' m).act a b σ *ᵥ v ∈ Mx.img ((D.submatrix finSumFinEquiv.symm id).map (cornerAddHom (R'.hide.comp Φ) l l)) := by
  let Ψ := R'.hide.comp Φ
  let G {n} (X : Matrix (Fin n) (k.TwoRowIndex R.n a) L) := (∑ i, (X ⬝ (stack k c m q.toHom.arrow x a i).map f).map (cornerAddHom Ψ l i)) *ᵥ v
  have mul {n r} (U : Matrix (Fin r) (Fin n) L) (X) : G (U ⬝ X) = U.map (cornerAddHom Ψ l l) *ᵥ G X := .symm ((mulVec_mulVec ..).trans (congrArg (· *ᵥ v) ((Matrix.mul_sum ..).trans
    (Finset.sum_congr rfl fun i _ => by rw [map_mul₂ (cornerAddHom Ψ l i) (by simp [corner_mul_corner]), Matrix.mul_assoc]))))
  have add {n} (U X : Matrix (Fin n) _ L) : G (U + X) = G U + G X := by simp only [G, Matrix.add_mul, Matrix.map_add _ (cornerAddHom ..).map_add, Finset.sum_add_distrib, add_mulVec]
  have eq : s.link (after split q π).toHom x Φ l a *ᵥ v = G ((s.proj a ⬝ (k.win fun g => c.mat m (π.app (g + a))).map f).submatrix finSumFinEquiv.symm id) := by
    suffices ∀ i, (stack k c m (after split q π).toHom.arrow x a i).map f = (k.win fun g => c.mat m (π.app (g + a))).map f ⬝ (stack k c m q.toHom.arrow x a i).map f by
      simp only [link, entry, this, G, rows_mul, ← Matrix.mul_assoc]; rfl
    intro i
    have key {g : Deg H} (u : Cvx g.1) : c.mat m (π.app (g + a)) ⬝ c.mat m (q.toHom.arrow.column x g a i) = c.mat m ((after split q π).toHom.arrow.column x g a i) :=
      (mat_mul split c m (fun x y => (π.isLocal x y (u.add p)).1) fun r s => (q.toHom.arrow.column_mem (split := split) x mem p u i r s).1).trans (congrArg _
        ((Matrix.mul_assoc ..).symm.trans ((congrArg (· ⬝ _) (π.comm (joins_central p u (mem g i) (add_comm ..)))).trans (Matrix.mul_assoc ..))))
    rw [← Matrix.map_mul, stack, stack, ← key k.rows.1, ← key k.rows.2.1]; simp [Fits.win, fromBlocks_mul_fromRows]
  have through {n r s} (U : Matrix (Fin n) (Fin r ⊕ Fin s) L) {X : Matrix _ _ L} (e : G (X.submatrix finSumFinEquiv.symm id) = 0) : G (U ⬝ X) = 0 :=
    (congrArg G (submatrix_mul_equiv U X id finSumFinEquiv.symm id)).symm.trans (by rw [mul, e, mulVec_zero])
  rw [eq]
  refine ⟨fun nat e => ?_, fun {b σ D U V} j act e => ⟨G (U.submatrix finSumFinEquiv.symm id) ∘ finSumFinEquiv, ?_⟩⟩
  · obtain ⟨C, nat⟩ := QuaternionForms.Mx.img_le_img.1 nat
    rw [show s.proj a ⬝ _ = s.proj a ⬝ (k.win fun g => c.mat m (π.app (g + a))).map f ⬝ t.proj a from .symm ((Matrix.mul_sub ..).trans
      (by rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (t.Z a), nat, ← Matrix.mul_assoc, s.proj_zero]; simp))]
    exact through ((s.proj a ⬝ _).submatrix finSumFinEquiv.symm id) (X := t.proj a) e
  have key : t.link q.toHom x Φ l b *ᵥ (R'.cone split c' m).act a b σ *ᵥ v = G ((t.act a b σ).submatrix finSumFinEquiv.symm id) := by
    rw [mulVec_mulVec, show (R'.cone split c' m).act a b σ = ((R'.on c m a b fun _ => σ).map f).map fun x => Ψ (.diagonal fun _ => x) from
      Matrix.ext fun _ _ => congrArg R'.hide (loc _ (R'.isLocal j _ _)), link, Matrix.sum_mul]
    have comm (i) : t.proj b ⬝ (stack k c m q.toHom.arrow x b i).map f ⬝ (R'.on c m a b fun _ => σ).map f = t.act a b σ ⬝ (stack k c m q.toHom.arrow x a i).map f := by
      rw [Matrix.mul_assoc, ← Matrix.map_mul, stack_comm (split := split) _ x mem j, Matrix.map_mul, ← Matrix.mul_assoc]; rfl
    refine congrArg (· *ᵥ v) (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_corner_mul_map_diagonal Ψ, entry]; erw [rows_mul, rows_mul, comm]; rfl
  rw [key, act]
  refine .symm ((add (D.submatrix finSumFinEquiv.symm id ⬝ U) (V.submatrix finSumFinEquiv.symm id ⬝ (s.proj a ⬝ (k.win fun g => c.mat m (π.app (g + a))).map f))).trans ?_)
  rw [through _ e, add_zero]
  exact (congrArg G (submatrix_mul_equiv D U finSumFinEquiv.symm finSumFinEquiv.symm id)).symm.trans ((mul ..).trans
    (submatrix_mulVec_equiv ((D.submatrix finSumFinEquiv.symm id).map (cornerAddHom Ψ l l)) _ id finSumFinEquiv.symm))

theorem Rk_ker_le {α β U V : Type} [Fintype α] [AddCommGroup U] [AddCommGroup V] [Module Lᵐᵒᵖ U] [Module Lᵐᵒᵖ V] {f : U →ₗ[Lᵐᵒᵖ] V} {g : V →ₗ[Lᵐᵒᵖ] α → L} {M : Matrix β α L}
    {X : Submodule Lᵐᵒᵖ U} {Z : Submodule Lᵐᵒᵖ _} (k : ∀ v ∈ X, M *ᵥ g (f v) ∈ Z) : Rk (X.map f) (Mx.lin M ∘ₗ g).ker ≤ Rk Z ⊥ := by
  rw [← bot_sup_eq (LinearMap.ker _), ← QuaternionForms.Rk.map_map]
  exact QuaternionForms.Rk.mono (by rintro _ ⟨_, ⟨v, n, rfl⟩, rfl⟩; exact k v n) bot_le

theorem rank_img_map_corner_le {K K' β : Type} [OpField K] [OpField K'] [Fintype β] {r s} (Ψ : Matrix o o L →+* K') (l : o) (f : K →+* L) (p : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) L) (w : Matrix _ β K) :
    Rk (Mx.img (((p ⬝ w.map f).submatrix finSumFinEquiv.symm id).map (cornerAddHom Ψ l l))) ⊥ ≤ .ofReal (Mx.rk w) := (Rk_img _).trans_le <| ENNReal.ofReal_le_ofReal <|
  (le_mul_of_one_le_left (QuaternionForms.Mx.rk_nonneg _) (Nat.one_le_cast.2 (Fintype.card_pos (α := o)))).trans (((rank_corner₂ Ψ l _).trans
    (QuaternionForms.Mx.rk_submatrix (p ⬝ w.map f) finSumFinEquiv.symm (.refl _))).trans_le ((QuaternionForms.Mx.rk_mul_le_right ..).trans_eq (Weak.Action.rk_map ..)))

set_option maxHeartbeats 400000 in
theorem Term.Rk_le {k : Fits X z W h} {f : _ →+* L} {size} (t : Term R split k c m f size) (s : Term S split k c m f size) (q : R'.Map R) (π : R.Map S) {x : Deg H → o → _}
    (mem : ∀ (g : Deg H) l, Subtype.val (x g l) ∈ Y.all.sec g) (Φ : Matrix o o L →+* Op (c'.Λ m).L) (l : o) (loc : ∀ x, B.IsLocal x → c'.loc m x = Φ (.diagonal fun _ => f (c.loc m x)))
    {σ} (j : Joins (Y := Y) a b fun _ => σ) {w : Matrix (k.TwoRowIndex R.n b) (k.TwoRowIndex R.n a) (Op (c.Λ m).L)} {U V} {q'} (eq : q' = after split q π)
    (act : t.act a b σ = t.proj b ⬝ w.map f ⬝ U + V ⬝ (s.proj a ⬝ (k.win fun g => c.mat m (π.app (g + a))).map f)) {M N : Generic.Part (R'.module split c' m)}
    (u : M.row a = (Mx.lin (s.link q'.toHom x Φ l a) ∘ₗ (R'.cone split c' m).val j.1).ker) (v : N.row b = (Mx.lin (t.link q.toHom x Φ l b) ∘ₗ (R'.cone split c' m).val j.2).ker) :
    Rk ((M.row a).map ((R'.cone split c' m).step (j.3 0))) (N.row b) ≤ .ofReal (Mx.rk w) := by
  subst eq
  rw [v]
  refine .trans (Rk_ker_le fun y n => ?_) (rank_img_map_corner_le (R'.hide.comp Φ) l f (t.proj b) w)
  rw [(R'.cone split c' m).val_step j.1]
  exact (t.link_ker s q π mem Φ l loc j.1 ((R'.cone split c' m).val j.1 y)).2 j act (u.le n)

variable (F : R'.Folding deg) (p : R'.Poles split) (x : Bool → o → Subring.center Y.Ring) {T : Halves (X.self.all.deg H)}

structure Image (k : Fits X z W h) (q : R'.Map R) (c c' : B.Cell tripleUltrafilter) (m : ℕ) [Algebra ℚ (Op (c.Λ m).L)] (Z : (c'.Λ m).L.Sub Unit) {κ N ν} {S : Type} [Ring S] [RamanujanBound.BigLength S]
    (Λ : Lifter (𝔸 := X.self.all.axes H) (R := (Op (c.Λ m).L)ᵐᵒᵖ) T κ h N ν S) (U : Generic.Part (R'.module split c' m)) (Ω : Set (Deg H)) (secs : Set (X.self.all.Alg H)) where
  ext : Extends F p Z U
  Γ : Weak.Cone (Op (c'.Λ m).L) Y fun a => R.n (low k.support + a) + R.n (high k.support + a)
  u : Generic.Shadow U.quot Γ.module {a | Cvx a.1}
  miss (a : Deg H) (v : Cvx a.1) : Fintype.card (Bool × o) * Generic.error (u.app ⟨a, v⟩) ≤ missed c m k q.toHom (k.scalars x) a
  size (a : Deg H) : Cvx a.1 → RamanujanBound.elen (U.quot.obj a) ≤ .ofReal (∑ s, QuaternionForms.Mx.rk (R.on c m (k.row s + a) (k.row s + a) 1))
  sketch : Sketch (groundCone R split c m) R.hide k Λ
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s : α → β → X.self.Ring} : (∀ i, Cvx (a i).1) → (∀ j, Cvx (b j).1) → (∀ i j, s i j ∈ X.self.all.sec ↑(b j - a i)) →
    Among Ω (X.self.all.value '' secs) a b s → Fintype.card (Bool × o) * Rk (Generic.matrix Γ.module a b fun i j => Y.all.of (b j - a i) (ground Y (s i j))).range ⊥ =
      Grand.ParametrisedFamilies.gauge _ (Generic.matrix sketch.V a b fun i j => X.self.all.of (b j - a i) (s i j)).range ⊥

structure CanLift {h : ℕ → Deg H} (k : ∀ m, Fits X z W (h m)) (t : Generic.Test (X.self.all.axes H)) (ε : ℝ) : Prop where
  nonneg : 0 ≤ z.1 ∧ 0 ≤ W.1
  test (m : ℕ) (R : Type) [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] : (k m).support.IsTest (R := R) (ε * t ·)
  scale {K R : Type} [OpField K] [Algebra ℚ K] [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] (V : Grand.Lift.Carrier K R) {E} : 0 < (RamanujanBound.moduleLength R V.V).toReal → Generic.IsAway X.self z E →
    RamanujanBound.Axes.Large.Nil ((X.self.all.cox H).form W) E.obj → t ((Summit.Near.Second.wildTensorOnComplex V (Root.odd X H).axes 0).obj E) = (RamanujanBound.moduleLength R V.V).toReal * t E

abbrev lengthOf (h : Deg H) (t : Generic.Test (X.self.all.axes H)) (ε : ℝ) : Generic.Test (X.self.all.axes H) := fun _ _ _ _ Q => ((Far.Lift.charge h Q).re + ε * t Q) / Far.Lift.huge d

set_option maxHeartbeats 400000 in
theorem Term.length_cornerCone_le {K L ι : Type} [OpField K] [OpField L] [Fintype ι] [DecidableEq ι] {R : Inner Y H A} {h a} {k : Fits X z W h} {c : B.Cell tripleUltrafilter} {m size} {f : Op (c.Λ m).L →+* L}
    (t : Term R split k c m f size) (Ψ : Matrix ι ι L →+* K) (l : ι) (cv : Cvx (a : Deg H).1) :
    RamanujanBound.elen ((cornerCone Ψ l t.cone).module.obj a) ≤ .ofReal (∑ s, QuaternionForms.Mx.rk (R.on c m (k.row s + a) (k.row s + a) 1)) := by
  rw [Generic.elen_eq_top_bot, Transport.Frame.gauge_eq, Rk_map _ ((cornerCone Ψ l t.cone).val_injective cv) ⊤, Submodule.map_top, Weak.Cone.range_val, Rk_img]
  apply ENNReal.ofReal_le_ofReal
  refine ((le_mul_of_one_le_left (QuaternionForms.Mx.rk_nonneg _) (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨l⟩))).trans (rank_corner₂ Ψ l (t.cone.act a a 1)).le).trans ?_
  rw [Fintype.sum_bool, add_comm (QuaternionForms.Mx.rk _)]
  exact (QuaternionForms.Mx.rk_submatrix (t.act a a 1) finSumFinEquiv.symm finSumFinEquiv.symm).trans_le ((QuaternionForms.Mx.rk_mul_le_right ..).trans ((Weak.Action.rk_map f _).trans_le (rk_blocks ..)))

set_option maxHeartbeats 1600000 in
theorem exists_pair (x : ℕ → Bool → o → Subring.center Y.Ring)
    {h : ℕ → Deg H} {k : ∀ m, Fits X z W (h m)} {t ε} (can : CanLift k t ε) [Countable I] {𝒰 : Ultrafilter I} {π₀} (e : 𝒰.map π₀ = tripleUltrafilter) (big : B.SplitsAt 𝒰)
    (roomy : IsRoomy .aleph0 B) (halves : T.IsTrue) (mem : ∀ m s l, (x m s l).1 ∈ Y.all.sec ((k m).row s)) {R : Bool → Inner Y H A} (site : (R true).site = (R false).site)
    (q : ∀ i, R'.Map (R i)) {π} (eq : q true = after split (q false) π) (full : IsFull π) (pole : ∀ i, ∃ p : (R i).Poles split, p.Mem z 1) (p' : ∀ i, (R i).Poles split) (same : ∀ i {u y}, p.Mem u y → (p' i).Mem u y)
    {Ξ : Set (Deg H)} (few : Ξ.Countable) (cv : ∀ a ∈ Ξ, Cvx a.1) (D sq scalar) (c : B.Cell 𝒰) [∀ m, Algebra ℚ (Op ((c.along π₀ e).Λ m).L)] (n : ℕ → ℕ) :
    ∃ c' : B.Cell 𝒰, c.Embeds c' ∧ ∀ {Ω secs}, Set.Countable Ω → Set.Countable secs → ∃ Z : Bool → _, (∀ i, (F.tupleAt p D sq scalar).IsLift c' e (Z i)) ∧ Z false ≤ Z true ∧
      ∀ m, ∃ (U : Bool → _) (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : RamanujanBound.BigLength S) (Λ : Lifter T (kind X.self z (n m • W)) (h m) (Far.Lift.numbers d).N (lengthOf (h m) t ε ·) S),
        (∀ i, Nonempty (Image F p (x m) (k m) (q i) (c.along π₀ e) (c'.along π₀ e) m (Z i m) Λ (U i) Ω secs)) ∧ (∀ a : Deg H, Cvx a.1 → (U false).row a ≤ (U true).row a) ∧
        ∀ a ∈ Ξ, ∀ {b σ} (j : Joins (Y := Y) a b fun _ => σ) (C : ∀ g, Matrix _ _ _), Rk (((U true).row a).map ((R'.cone split (c'.along π₀ e) m).step (j.3 0))) ((U false).row b) ≤
          .ofReal (Mx.rk ((k m).win fun g => (R false).on (c.along π₀ e) m (g + a) (g + b) (fun _ => σ) - C g ⬝ (c.along π₀ e).mat m (π.app (g + a)))) := by
  have sec (m) (g : Deg H) (l) : ((k m).scalars (x m) g l).1 ∈ Y.all.sec g := by rw [Fits.scalars]; split; exacts [‹g = _› ▸ mem .., zero_mem _]
  have opens (m i) := opens_of_poles can.1.1 (pole i).choose_spec (c.along π₀ e) m
  have := few.to_subtype
  have row (m s) (a : Ξ) : Cvx ((k m).row s + a.1).1 := s.rec ((k m).rows.1.add (cv a a.2)) ((k m).rows.2.1.add (cv a a.2))
  obtain ⟨c', embeds, each⟩ := exists_lift split e k (fun m => (k m).probe (Root.odd X H) (can.test m)) R (site := (R false).site) (Bool.rec rfl site) roomy big
    (more := ⋃ (m) (s) (a : Ξ), .range (Function.uncurry (π.app ((k m).row s + a))) ∪ .range (Function.uncurry ((R true).act ((k m).row s + a) ((k m).row s + a) fun _ => 1)))
    (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => (Set.countable_range _).union (Set.countable_range _)) (by
      simp only [Set.mem_iUnion]
      rintro _ ⟨m, s, a, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩; exact π.isLocal _ _ (row m s a)
      exact ⟨(R true).isLocal (joins_self (row m s a)) _ _, (lies_act (R true) (S := ∅) (s := 1) (joins_self (row m s a)) ⟨∅, le_rfl, Set.countable_empty, fun _ _ => smul_one _⟩ ..).mono (by simp)⟩)
    (fun m i => (q i).toHom.arrow.covers F (k m) _ (sec m) (fun n => ⟨_, same i n, rfl⟩) D sq scalar) c opens
  refine ⟨c', embeds, fun {Ω secs} small count => ?_⟩
  obtain ⟨Z, lift, each⟩ := each (small.union few) (count.image X.self.all.value)
  refine ⟨Z, lift, fun m => ?_, fun m => ?_⟩ <;> obtain ⟨L, _, f, S, _, _, _, V, t, Φ, len, known, loc, natural, turns, ⟨τ, N, copy⟩, each⟩ := each m
  · obtain ⟨⟨a, r, -, y⟩, b, s, -, w⟩ := And.intro (each false) (each true)
    rw [eq] at w; rw [r, s]
    exact range_le_iff.2 (map_dvd Φ ((q false).toHom.arrow.nested (split := split) π.toHom F _ (sec m) (natural false true) y w))
  obtain ⟨S, _, _, _, Λ, Ψ, lifts, functor⟩ := (k m).exists_lifter (can.test m) halves can.1.2 V len (n m) le_rfl can.scale
  obtain ⟨l⟩ : Nonempty (Bool × o) := inferInstance
  choose a range fixed img using each
  choose U u ext rows using fun i => (t i).exists_image F p (c' := c'.along π₀ e) (q i).toHom _ (sec m) Φ l loc (fun g n => (turns g n).imp fun _ => .imp_right (· i)) (same i) (fixed i) (img i)
  have nat {a : Deg H} (p : Cvx a.1) := natural false true p p (isShift_map (x := fun g => π.app (g + a)) split (fun _ _ p _ => π.isLocal _ _ p) fun p _ => π.comm p)
  have ker {a : Deg H} (p : Cvx a.1) := (t false).link_ker (c' := c'.along π₀ e) (t true) (q false) π (sec m) Φ l loc p
  rw [← eq] at ker
  refine ⟨U, S, inferInstance, inferInstance, inferInstance, Λ, fun i => ?_, fun a p v n => (rows true a p).1.ge ((ker p _).1 (nat p) ((rows false a p).1.le n)), fun a mem b _ j C => ?_⟩
  · have := lifts.additive
    obtain ⟨sketch, ranks⟩ := (k m).exists_sketch (f := (R i).hide) (opens m i) halves Λ Ψ functor fun has reg => (k m).isoError_le V len (can.test m) halves can.1.2 can.scale lifts has reg
    refine ⟨range i ▸ ext i, _, u i, fun a p => (rows i a p).2.1, fun a p => ?_, sketch, fun u v n k => ((t i).rank_module _ l _ lifts u v n
      ⟨fun _ => (known i).1 (.inl (k.1 _)), fun _ => (known i).1 (.inl (k.2.1 _)), fun _ _ => (known i).2.ge (k.2.2 ..)⟩).trans (ranks u v n).symm⟩
    exact le_trans (RamanujanBound.moduleLength_le_of_injective ((u i).app ⟨a, p⟩).hom (rows i a p).2.2) ((t i).length_cornerCone_le _ l p)
  obtain ⟨_, _, act⟩ := (t false).exists_factor (t true) N (Measure.isSylvester_via ..) ((copy false).1 a (.inr mem)) ((copy true).1 a (.inr mem)) site full j (nat j.1) (fun s =>
    ⟨Matrix.ext fun x y => (copy false).2 _ (Set.mem_iUnion.2 ⟨m, Set.mem_iUnion₂.2 ⟨s, ⟨a, mem⟩, .inl ⟨(x, y), rfl⟩⟩⟩),
      Matrix.ext fun x y => (copy false).2 _ (Set.mem_iUnion.2 ⟨m, Set.mem_iUnion₂.2 ⟨s, ⟨a, mem⟩, .inr ⟨(x, y), rfl⟩⟩⟩)⟩) C
  exact (t false).Rk_le (c' := c'.along π₀ e) (t true) (q false) π (sec m) Φ l loc j eq act (rows true a j.1).1 (rows false b j.2).1

end FormsAsCovers.Summit.Prime.Lift
