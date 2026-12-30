import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.UnipotentTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubmoduleClosure

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix Values
open GaussianFoundations.TestsBoundedBy (even odd spare halves)
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows)

section

variable {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (G : Gauge R) {n : ℕ} {e : ℕ → Module.End R V} {e' : ℕ → Module.End R W}

variable (e) in
abbrev piece (U : Submodule R V) (i : ℕ) := (U ⊓ (e i).ker).map (e (i + 1))

theorem IsFlag.apply (h : IsFlag n e) (i j v) : e i (e j v) = e (min i j) v := congr($(h.mul i j) v)

theorem IsFlag.sum_piece (h : IsFlag n e) (U) : ∑ i : Fin n, G (piece e U i) ⊥ = G U ⊥ := by
  have mono : Antitone fun i => U ⊓ (e i).ker := antitone_nat_of_succ_le fun i v m => ⟨m.1, by simpa [h.apply] using congrArg (e i) m.2⟩
  rw [← Finset.sum_range fun i => G (piece e U i) ⊥]
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) ((G.sum_chain mono n).trans (by simp [h.zero, h.last, Module.End.one_eq_id]))
  rw [G.map_bot, ← G.self_inf, ← G.self_inf _ (U ⊓ _), ← inf_inf_distrib_left, inf_assoc]

theorem IsFlag.le_graded (h : IsFlag n e) (U) : G U ⊥ ≤ G (⨆ i : Fin n, piece e U i) ⊥ := by
  rw [← h.sum_piece G, ← h.sum_piece G]
  exact Finset.sum_le_sum fun i _ => G.mono_left fun v m => ⟨v, ⟨Submodule.mem_iSup_of_mem i m, by obtain ⟨v, m, rfl⟩ := m; simpa [h.apply] using m.2⟩,
    by obtain ⟨v, m, rfl⟩ := m; simp [h.apply]⟩

theorem IsFlag.graded_le (h : IsFlag n e') {f g : V →ₗ[R] W} (same : ∀ i v, e i v = 0 → e' (i + 1) (f v) = g (e (i + 1) v) ∧ e' i (g (e (i + 1) v)) = 0) (U) :
    G (.map g (⨆ i : Fin n, piece e U i)) ⊥ ≤ G (.map f U) ⊥ := by
  rw [← h.sum_piece G (U.map f), Submodule.map_iSup]
  refine (G.iSup_le_sum ..).trans (Finset.sum_le_sum fun i _ => G.mono_left ?_)
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
  obtain ⟨a, b⟩ := same i v m.2
  exact ⟨_, ⟨⟨v, m.1, rfl⟩, by simpa [← a, h.apply] using b⟩, a⟩

end

variable {P K α β : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange X.self} {G : Degrees H} {n : Deg H → ℕ} {a b v : Deg H} {ω : ℝ}

variable (K α) in
abbrev scale : K →+* Module.End Kᵐᵒᵖ (α → K) := Module.toModuleEnd ..

theorem exists_graded [Fintype α] [Fintype β] [DecidableEq α] {k} {e : ℕ → K} (h : IsFlag k e) (p Ξ : Matrix α α K) (idem : p * p = p) (comm : ∀ i a b, Commute (e i) (p a b)) :
    ∃ W : Matrix α α K, Mx.rk (p * Ξ) ≤ Mx.rk (p * W) ∧ ∀ S T : Matrix β α K, (∀ i a b, Commute (od (e i)) (T a b) ∧ od (e (i + 1)) * (S a b - T a b) * (1 - od (e i)) = 0) →
      Mx.rk (T * W.map od) ≤ Mx.rk (S * (p * Ξ).map od) := by
  have past {γ : Type} {x : K} {T : Matrix γ α K} (c : ∀ a b, Commute x (T a b)) (v : α → K) : T *ᵥ (x • v) = x • T *ᵥ v := funext fun _ => by
    simp [mulVec, dotProduct, Finset.mul_sum, (c _ _).left_comm]
  have rk {γ : Type} [Fintype γ] {S T : Matrix γ α K} (l : Rk (Mx.img S) ⊥ ≤ Rk (Mx.img T) ⊥) : Mx.rk S ≤ Mx.rk T := by
    rw [← dim_img_eq_rank, ← dim_img_eq_rank]; exact ENNReal.toReal_mono (QuaternionForms.Rk.ne_top _ _) l
  obtain ⟨W, eq⟩ := Mx.exists_eq_img (Submodule.fg_iSup (fun i : Fin k => piece (scale K α <| e ·) (Mx.img (p * Ξ)) i) fun _ =>
    (saturated_iff_fg.1 ((saturated_iff_fg.2 (Mx.fg_img _)).inf ((saturated_iff_fg.2 Submodule.fg_bot).comap _))).map _)
  refine ⟨W, rk (((h.map (scale K α)).le_graded Rk _).trans (Rk.mono_left (iSup_le fun i v m => ?_))), fun S T tri => rk ?_⟩
  · obtain ⟨w, k⟩ := eq.le (Submodule.mem_iSup_of_mem i m)
    obtain ⟨_, ⟨⟨u, rfl⟩, -⟩, rfl⟩ := m
    exact ⟨w, (mulVec_mulVec ..).symm.trans ((congrArg _ k).trans ((past (comm _) _).trans (by simp [← Matrix.mul_assoc, idem])))⟩
  have flag := h.map od
  rw [Mx.img_mul, Mx.img_mul, ← grow_img, ← grow_img, ← eq, (gc_grow _).l_iSup]
  refine le_trans (Rk.mono_left (Submodule.map_mono (iSup_mono fun i => (gc_grow _).l_le ?_))) ((flag.map (scale K β)).graded_le Rk (e := (scale K α <| od <| e ·)) (fun i v (z : od (e i) • v = 0) => ?_) _)
  · rintro _ ⟨v, m, rfl⟩
    exact ⟨push od v, ⟨(gc_grow _).le_u_l _ m.1, funext fun a => (_root_.map_mul od ..).symm.trans ((congrArg od (congrFun m.2 a)).trans (map_zero _))⟩, funext fun _ => (_root_.map_mul od ..).symm⟩
  change od (e (i + 1)) • (S *ᵥ v) = T *ᵥ (od (e (i + 1)) • v) ∧ od (e i) • (T *ᵥ (od (e (i + 1)) • v)) = 0
  rw [past (tri _ · · |>.1), smul_smul, flag.mul, min_eq_left i.le_succ, ← past (tri i · · |>.1), z, mulVec_zero]
  refine ⟨funext fun a => (Finset.mul_sum ..).trans (.trans (Finset.sum_congr rfl fun b _ => ?_) (Finset.mul_sum ..).symm), rfl⟩
  have := congr($((tri i a b).2) * v b)
  rwa [mul_assoc, one_sub_mul, show od (e i) * v b = 0 from congrFun z b, sub_zero, zero_mul, mul_assoc, sub_mul, mul_sub, sub_eq_zero] at this

def reorder : 𝔖 := halves.permCongr ((halves.symm.sumCongr 1).trans ((Equiv.sumAssoc ..).trans (Equiv.sumCongr 1 halves)))

theorem reorder_apply (s) : reorder (even (even s)) = even s ∧ reorder (even (odd s)) = odd (even s) ∧ reorder (odd s) = odd (odd s) := by simp [reorder, even, odd]

theorem reorder_smul (s : K) : reorder • ev (ev s) = ev s ∧ reorder • ev (od s) = od (ev s) ∧ reorder • od s = od (od s) := by
  simp only [ev, od, moveHom_apply, move_move']; and_intros <;> exact (smul_move (h := 1) (by simp [reorder_apply]) s).trans (congrArg _ (one_smul ..))

variable (X) in
structure Mover where
  ring : X.self.Ring →+* X.self.Ring
  mem {D s} : s ∈ X.self.all.sec D → ring s ∈ X.self.all.sec D
  γ : 𝔖

abbrev Twister.mover (θ : Twister X) : Mover X := ⟨θ.ring, θ.mem, reorder⟩

theorem exists_even [Countable α] (s : α → X.self.Ring) : ∃ (g : 𝔖) (S : _), (∀ t ∈ S, g t = even t) ∧ ∀ i, Lies S (s i) ∧ S.Countable ∧ evenRing X (s i) = g • s i := by
  obtain ⟨S, -, c, l⟩ := (Nominal.lies s).exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend c even.injective.injOn
  exact ⟨g, S, e, fun i => ⟨l.apply i, c, funext fun n => move_eq _ ((l.apply i).apply n) e⟩⟩

variable (X) in
def Twister.even : Twister X where
  ring := evenRing X
  fn := ev
  comm := fn_even
  mem {_ s} m := let ⟨g, _, _, e⟩ := exists_even fun _ : Unit => s; (e ()).2.2 ▸ X.self.hasSwaps.copy g m
  const _ := funext fun _ => (Diagonal.PartialClassEmbedding.op_move (UltraPower.map late (emb X.k X.F)) ..).symm
  smul _ _ := funext fun _ => (spare_ev ..).symm
  flag := ⟨1, fun i => if i = 0 then 0 else 1, ⟨rfl, rfl, by rintro (_ | i) (_ | j) <;> simp⟩, by simp⟩

variable (𝕋) in
structure IsWeak (R : Rows 𝕋.base.C G n X.self.all.sec) : Prop where
  smul {a b : Deg H} {s} (g : 𝔖) : s ∈ X.self.all.sec ↑(b - a) → R.act a b (g • s) = spare g • R.act a b s
  const (a : Deg H) (c) : R.act a a (X.self.const c) = ev (𝕋.change.j (.mk late c)) • R.act a a 1

namespace Mover

variable (m k : Mover X)

abbrev trans : Mover X := ⟨m.ring.comp k.ring, (m.mem <| k.mem ·), k.γ * m.γ⟩

abbrev values : K →+* K := MulSemiringAction.toRingHom 𝔖 K m.γ

def rows (R : Rows K G n X.self.all.sec) : Rows K G n X.self.all.sec := Rows.map
  ⟨fun a b s => R.act a b (m.ring s), fun p q => by rw [map_add, R.add (m.mem p) (m.mem q)], fun g p q => by rw [_root_.map_mul, R.mul g (m.mem p) (m.mem q)], fun _ => R.off _, R.one⟩ m.values

theorem rows_act (R : Rows K G n X.self.all.sec) (s) : (m.rows R).act a b s = (R.act a b (m.ring s)).map m.values := rfl

theorem rows_dim (R : Rows K G n X.self.all.sec) : (m.rows R).dim a = R.dim a := by rw [Rows.dim, rows_act, map_one, Weak.Action.rk_map]; rfl

def IsSound : Prop := ∀ ⦃H 𝕋⦄ ⦃G : Degrees H⦄ ⦃n⦄ ⦃R : Rows (EvenSiteBaseChange.base 𝕋).C G n X.self.all.sec⦄, IsWeak 𝕋 R → IsWeak 𝕋 (m.rows R) ∧ ∀ ⦃a v ω⦄, Hall R a v ω → Hall (m.rows R) a v ω

variable {m k}

theorem IsSound.trans (p : m.IsSound) (q : k.IsSound) : (m.trans k).IsSound := fun _ _ _ _ R w => by
  rw [show (m.trans k).rows R = k.rows (m.rows R) by unfold rows Rows.map; congr 1; ext; exact mul_smul k.γ m.γ _]
  exact (q (p w).1).imp_right fun l _ _ _ h => l ((p w).2 h)

abbrev IsSound.bed (p : m.IsSound) (Γ : Bed H 𝕋) : Bed H 𝕋 := have p := p ⟨Γ.smul, Γ.const⟩
  ⟨m.rows Γ.R, p.1.1, p.1.2, fun _ a ω z => (Γ.hall a ω z).imp fun _ => .imp_right fun h x i θ j => p.2 (h x i θ j), Γ.good⟩

end Mover

theorem IsWeak.lies {R : Rows 𝕋.base.C G n X.self.all.sec} (w : IsWeak 𝕋 R) {s S} (m : s ∈ X.self.all.sec ↑(b - a)) (l : Lies S s) (c : S.Countable) (i j) :
    Lies (.range odd ∪ even '' S) (R.act a b s i j) := Weak.lies_of_spare c fun g e => (congr($(w.smul g m) i j)).symm.trans (by rw [← move_eq (.refl _) l e, move_eq (g := 1) _ l fun _ _ => rfl, one_smul])

set_option maxHeartbeats 800000 in
theorem Twister.isSound (θ : Twister X) : θ.mover.IsSound := by
  intro H 𝕋 G n R w
  have perm := reorder_apply
  have conj (g) : reorder * spare (spare g) = spare g * reorder := Equiv.ext fun s => by
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s
    · obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s <;> simp [perm]
    simp [perm]
  refine ⟨⟨fun g m => ?_, fun a c => ?_⟩, fun a v ω hall => ⟨fun s m u => ?_, hall.large.mono fun _ hall ι _ s fixed Ξ Z Λ ρ mem pos small => ?_⟩⟩
  · simp only [Mover.rows_act, θ.smul, w.smul _ (θ.mem m)]
    exact Matrix.ext fun i j => (smul_smul ..).trans ((congrArg (· • R.act _ _ _ i j) (conj g)).trans (mul_smul ..))
  · simp only [Mover.rows_act, θ.const, w.const, map_one, ← ev_mk]
    exact Matrix.ext fun i j => (smul_mul' ..).trans (congrArg (· * _) ((congrArg (reorder • ev ·) (Diagonal.PartialClassEmbedding.op_move 𝕋.change.j ..)).trans (reorder_smul _).1))
  · rw [Mover.rows_dim, Mover.rows_act, Weak.Action.rk_map]; exact hall.unit _ (θ.mem m) (u.map _)
  replace mem (i) := And.intro (mem i) (Summit.Model.Over.mem_step (mem i) a)
  obtain ⟨k, e, flag, tri⟩ := θ.flag
  obtain ⟨g, S, move, on⟩ := exists_even s
  have one (a i j) : ∃ x, od x = R.act a a 1 i j := by
    have := w.lies (S := ∅) (R.one a) (.of_fixed smul_one) Set.countable_empty i j
    rw [Set.image_empty, Set.union_empty] at this; exact exists_oddEmbedding_eq this
  choose p one using one
  choose T sub count lies using fun x : ι × _ × _ => (w.lies (mem x.1).2 (on x.1).1 (on x.1).2.1 x.2.1 x.2.2).exists_countable
  obtain ⟨U, -, few, off⟩ := (Nominal.lies (p a)).exists_countable
  obtain ⟨γ, ext⟩ := Site.exists_extend (((Set.countable_iUnion count).preimage odd.injective).union few) odd.injective.injOn
  obtain ⟨π, evens, odds⟩ : ∃ π : 𝔖, (∀ s, π (TestsBoundedBy.even s) = TestsBoundedBy.even s) ∧ ∀ s, π (odd s) = odd (γ s) :=
    ⟨halves.permCongr (.sumCongr (.refl _) γ), fun s => by simp [TestsBoundedBy.even], fun s => by simp [odd]⟩
  have plain (x i j) : reorder • R.act a (a + v) (evenRing X (s x)) i j = π • R.act a (a + v) (s x) i j := by
    rw [(on x).2.2, w.smul g (mem x).2]
    refine (smul_smul ..).trans ((move_eq π.toEmbedding (lies (x, i, j)) fun t m => ?_).symm.trans (move_eq _ (lies (x, i, j)) fun _ _ => rfl))
    obtain ⟨t, rfl⟩ | ⟨t, o, rfl⟩ := sub _ m
    exacts [by simp [perm, odds, ext t (.inl (Set.mem_iUnion.2 ⟨_, m⟩))], by simp [perm, evens, move t o]]
  let j : X.k →+* 𝕋.base.C := 𝕋.change.j.toRingHom.comp (mk₂.comp (Pi.constRingHom ..))
  let Q := (Matrix.of (p a)).map od
  have first : (θ.mover.rows R).act a a 1 = Q.map od := by rw [Mover.rows_act, map_one]; exact Matrix.ext fun i j => (congrArg (reorder • ·) (one a i j).symm).trans (reorder_smul _).2.2
  obtain ⟨W, long, short⟩ := exists_graded (β := Fin (n (a + v))) (flag.map (.comp ev j)) Q Ξ
    (Matrix.map_injective (f := od) ((injective_iff_map_eq_zero _).2 fun _ z => norm_eq_zero.1 (by rw [← norm_hom od, z, norm_zero])) (by simp only [Matrix.map_mul, ← first, Rows.mul_one _ (R.one a)])) fun _ _ _ => commute_evenEmbedding_oddEmbedding ..
  obtain ⟨c, m, large⟩ := hall fixed (γ⁻¹ • W) (mem · |>.1) pos small
  have back : ((γ⁻¹ • W).map od).map (MulSemiringAction.toRingHom 𝔖 _ π) = W.map od := Matrix.ext fun _ _ => (smul_move odds _).trans (congrArg od (smul_inv_smul γ (W _ _)))
  rw [← Weak.Action.rk_map (MulSemiringAction.toRingHom 𝔖 _ π), ← Weak.Action.rk_map (MulSemiringAction.toRingHom 𝔖 _ π) (_ * _ : Matrix (Fin (n (a + v))) _ _), Matrix.map_mul, Matrix.map_mul, back,
    show (R.act a a 1).map (MulSemiringAction.toRingHom 𝔖 _ π) = Q.map od from Matrix.ext fun i j => (congrArg (π • ·) (one a i j).symm).trans ((smul_move odds _).trans
      (congrArg od (move_eq odd ((off.apply i).apply j) fun t m => ext t (.inr m)).symm)), ← Matrix.map_mul, Weak.Action.rk_map] at large
  refine ⟨c, m, ?_⟩
  have ω0 : 0 ≤ ω := by simpa using (hall fixed 0 (mem · |>.1) pos small).choose_spec.2
  obtain neg | nn := le_total (excess X.self.C Λ (.range (X.self.fn <| s ·)) ∅ - ρ) 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (Mx.rk_nonneg _) neg).trans (add_nonneg (Mx.rk_nonneg _) ω0)
  grw [first, ← Matrix.map_mul, Weak.Action.rk_map, long, large, short (∑ i, op (ev (c i)) • (θ.mover.rows R).act a (a + v) (s i)), Matrix.map_mul, ← Matrix.mul_assoc]
  · refine le_of_eq (congrArg (fun x => Mx.rk (x * Ξ.map od) + ω) ((Matrix.sum_mul ..).trans (Finset.sum_congr rfl fun i _ => ?_)))
    conv_rhs => rw [← Rows.mul_one _ (mem i).2, first]
    ext; simp [mul_apply, Finset.sum_mul, (commute_evenEmbedding_oddEmbedding (c i) _).right_comm, -moveHom_apply]
  have const (a z) : R.act a a (oddConst X z) = ev (od (j z)) • R.act a a 1 := by
    rw [show oddConst X z = X.self.const fun _ => .diag late (od z) from funext fun _ => (congrArg (UltraPower.diag late) (Diagonal.PartialClassEmbedding.op_move (emb X.k X.F) ..).symm).trans (UltraPower.map_mk ..).symm, w.const]
    exact congrArg (ev · • _) ((congrArg _ (move_mk₂ odd fun _ => z).symm).trans (Diagonal.PartialClassEmbedding.op_move 𝕋.change.j ..))
  have times {t} (m : t ∈ X.self.all.sec ↑(a + v - a)) (z) : (oddConst X z * t ∈ X.self.all.sec ↑(a + v - a) ∧ t * oddConst X z ∈ X.self.all.sec ↑(a + v - a)) ∧
      R.act a (a + v) (oddConst X z * t) = ev (od (j z)) • R.act a _ t ∧ R.act a (a + v) (t * oddConst X z) = op (ev (od (j z))) • R.act a _ t := by
    refine ⟨⟨X.self.all.mul_mem_sub m (odd_mem ..), X.self.all.mul_mem_sub (odd_mem ..) m⟩, by rw [← R.mul' (fun _ h => h) m (odd_mem ..), const, Matrix.smul_mul, R.one_mul m], ?_⟩
    conv_rhs => rw [← R.mul_one m]
    rw [← R.mul' (fun h _ => h) (odd_mem ..) m, const]; ext; simp [mul_apply, Finset.sum_mul, ← one, mul_assoc, (commute_evenEmbedding_oddEmbedding (od (j z)) _).eq, -moveHom_apply]
  intro i x y
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, op_smul_eq_mul, map_sum, _root_.map_mul, MulSemiringAction.toRingHom_apply, ← plain, Mover.rows_act, RingHom.comp_apply,
    fun c : 𝕋.base.C => show π • ev c = ev c from (smul_move (h := 1) evens c).trans (congrArg ev (one_smul ..)), ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum, Finset.sum_mul]
  have even (l) : evenRing X (s l) ∈ _ := (Twister.even X).mem (mem l).2
  refine ⟨.sum_right _ _ _ fun l _ => .mul_right ?_ (commute_evenEmbedding_oddEmbedding ..).symm, Finset.sum_eq_zero fun l _ => ?_⟩
  · simpa only [(times (even l) _).2, Matrix.smul_apply, smul_eq_mul, op_smul_eq_mul, smul_mul', reorder_smul] using! congr(reorder • R.act a (a + v) $(commute_odd (e i) (s l)) x y)
  have m := sub_mem (θ.mem (mem l).2) (even l); have o := (times m (e (i + 1))).1.1
  have := congr(reorder • R.act a (a + v) $(tri i (s l)) x y * ev (c l))
  rw [mul_one_sub, R.sub o (times o _).1.2, (times o _).2.2, (times m _).2.1, R.sub (θ.mem (mem l).2) (even l), R.act_zero] at this
  rw [← mul_assoc, ((Commute.one_right _).sub_right (commute_evenEmbedding_oddEmbedding ..)).right_comm, mul_one_sub]
  simpa only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, op_smul_eq_mul, smul_mul', smul_sub reorder, reorder_smul, Matrix.zero_apply, smul_zero, zero_mul] using this

end FormsAsCovers.Summit.Robustness.Compare
