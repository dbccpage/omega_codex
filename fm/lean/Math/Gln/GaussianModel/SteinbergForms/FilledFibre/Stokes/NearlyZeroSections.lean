import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.AlmostIdentityOperators
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixImages

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory MulOpposite Filter Topology SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep toMap deep_zero_iff)
open scoped NNReal
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ J : Type} [Fintype ι] [Finite κ] [Finite μ] {θ ε δ : ℝ}

omit [Fintype ι] in
theorem act_join [Finite ι] (a : K.Map κ ι) (b : K.Map μ ι) :
    (a.comp (.ofMat .fst) + b.comp (.ofMat .snd)).act (ball 0) = a.act (ball 0) ⊔ b.act (ball 0) := by
  have l {ν : Type} [Finite ν] (f : Mat ν (κ ⊕ μ)) := act_mono (a.comp (.ofMat .fst) + b.comp (.ofMat .snd)) (map_ball_le f 0)
  simp only [← act_ofMat, ← act_comp] at l
  exact le_antisymm ((act_add_le ..).trans (by simp)) (sup_le (by convert l .inl; ext; simp) (by convert l .inr; ext; simp))

variable [SteinbergRankThree.Datum]

theorem exists_shrinks (f : K.Map Unit ι) {M : K.Mod ι} (w : f.act (ball 0) ≲ M) : ∃ x : Bop K, Shrinks x (len (f.act (ball 0)) M) ∧ f.act x.lattice ≤ M := by
  obtain ⟨x, e⟩ := Bop.exists_lattice (ball 0 ⊓ f.submodulePreimage M)
  have : ball 0 ≲ f.submodulePreimage M := let ⟨t, h⟩ := w; ⟨t, act_le_iff.1 (by rwa [act_twist])⟩
  exact ⟨x, ⟨deep_zero_iff.1 (Bop.deep_iff.2 (e ▸ inf_le_left)), by within, by rw [e, inf_comm, len_inf', len_preact _ _ _ w]⟩, act_le_iff.2 (e ▸ inf_le_right)⟩

theorem exists_shrinks_deep (a : Bop K) (θ) : ∃ x : Bop K, Shrinks x (a.len θ) ∧ Deep θ (a * x) :=
  (exists_shrinks (Bop.val a) (a.lattice_within_ball θ)).imp fun _ h => ⟨h.1, Bop.deep_iff.2 (by simpa [Bop.lattice] using h.2)⟩

theorem shrinks_sum {α : Type*} (s : Finset α) {P : α → Bop K → Prop} {ε : α → ℝ} (mul : ∀ j x y, P j x → ‖y‖ ≤ 1 → P j (x * y))
    (h : ∀ j ∈ s, ∃ x, Shrinks x (ε j) ∧ P j x) : ∃ x, Shrinks x (∑ j ∈ s, ε j) ∧ ∀ j ∈ s, P j x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, by simpa using Shrinks.one⟩
  | cons i s _ k =>
    obtain ⟨⟨y, b, q⟩, h⟩ := (Finset.forall_mem_cons ..).1 h
    obtain ⟨x, a, p⟩ := k h
    obtain ⟨u, v, c, d, e⟩ := a.exists_mul_eq b
    exact ⟨_, by simpa [add_comm] using a.mul c, (Finset.forall_mem_cons ..).2 ⟨e ▸ mul _ _ _ q d, fun j m => mul _ _ _ (p j m) c.norm_le⟩⟩

theorem shrinks_all {α : Type*} (s : Finset α) {P : α → Bop K → Prop} (mul : ∀ j x y, P j x → ‖y‖ ≤ 1 → P j (x * y))
    (h : ∀ j ∈ s, ∃ x, Shrinks x ε ∧ P j x) : ∃ x, Shrinks x (s.card * ε) ∧ ∀ j ∈ s, P j x := by simpa using shrinks_sum s mul h

variable {σ : Scale} [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G}
  {φ : L.Fun} {T : Set Site} {m m' : Bop K}

structure Stable (C : L.Fun → Prop) : Prop where
  zero : C 0
  add {φ ψ : L.Fun} : C φ → C ψ → C (φ + ψ)
  smul {φ : L.Fun} {x : Bop K} : C φ → ‖x‖ ≤ 1 → C (op x • φ)
  left {φ : L.Fun} {c : Bop K} : C φ → c.On L.sitesᶜ → ‖c‖ ≤ 1 → C (L.left c φ)
  copy {φ : L.Fun} {p} (h) : C ((L.copy p h).map φ) ↔ C φ

namespace Stable
variable {C C' : L.Fun → Prop}

protected theorem sub (h : Stable C) {ψ} (a : C φ) (b : C ψ) : C (φ - ψ) := by
  simpa [sub_eq_add_neg] using h.add a (h.smul b (x := -1) (deep_zero_iff.1 Deep.one.neg))

protected theorem and (h : Stable C) (k : Stable C') : Stable fun φ => C φ ∧ C' φ :=
  ⟨⟨h.zero, k.zero⟩, fun a b => ⟨h.add a.1 b.1, k.add a.2 b.2⟩, fun a l => ⟨h.smul a.1 l, k.smul a.2 l⟩, fun a o l => ⟨h.left a.1 o l, k.left a.2 o l⟩,
    fun p => and_congr (h.copy p) (k.copy p)⟩

protected theorem le (Z Y w) : Stable fun φ : L.Fun => φ.IsBoundedByPow Z Y w :=
  ⟨.zero, .add, fun h l => (h.smul _).mono Set.inter_subset_left le_rfl fun _ _ => mul_le_of_le_one_left zero_le l,
    fun h o l => (h.left o).mono Set.inter_subset_left le_rfl fun _ _ => mul_le_of_le_one_left zero_le l, le_copy⟩

theorem isSection [NeZero n] (Y θ) : Stable fun φ : L.Fun => φ.IsSection Y θ :=
  ⟨.zero, .add, fun h l => h.smul (by simpa using! l), fun h o l => h.left o (by simpa using! l), isSection_copy⟩

end Stable

structure Nearly (T : Set Site) (ε : ℝ) (m : Bop K) : Prop where
  off : m.On Tᶜ
  deep : Deep 0 m
  rank : (1 - m).rank ≤ ε

theorem Nearly.mono (h : Nearly T ε m) (l : ε ≤ δ) : Nearly T δ m := ⟨h.1, h.2, h.3.trans l⟩

theorem Nearly.mul (h : Nearly T ε m) (k : Nearly T δ m') : Nearly T (ε + δ) (m * m') := ⟨h.1.mul k.1, h.2.mul k.2, by
  grw [show 1 - m * m' = 1 - m + m * (1 - m') by noncomm_ring, Bop.rank_add_le, Bop.rank_mul_le_right, h.3, k.3]⟩

structure Controls (C : L.Fun → Prop) (N : J → L.Fun → Prop) (T : Set Site) (θ : ℝ) (r : ι → L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K) : Prop where
  stable : Stable C
  small (j) : Stable (N j)
  countable : T.Countable
  sites : L.sites ⊆ T
  nonneg : 0 ≤ θ
  deep {φ : L.Fun} (i) : C φ → Deep 0 (r i φ)
  left {c : Bop K} (i φ) : c.On Tᶜ → r i (L.left c φ) = c * r i φ
  control {φ : L.Fun} (j) : C φ → (∀ i, Deep θ (r i φ)) → N j φ

def RankBoundsLengthCost (C : L.Fun → Prop) (N : J → L.Fun → Prop) (T : Set Site) (ε δ : ℝ) : Prop :=
  ∀ φ, C φ → (∀ j, ∃ m, Nearly T ε m ∧ N j (L.left m φ)) → ∃ x : Bop K, Shrinks x δ ∧ ∀ j, N j (op x • φ)

variable {C : L.Fun → Prop} {N : J → L.Fun → Prop} {r : ι → L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K}

theorem RankBoundsLengthCost.mono (h : RankBoundsLengthCost C N T ε δ) {ε' δ'} (a : ε' ≤ ε) (b : δ ≤ δ') : RankBoundsLengthCost C N T ε' δ' := fun φ c k =>
  (h φ c fun j => (k j).imp fun _ => .imp_left (·.mono a)).imp fun _ => .imp_left (·.mono b)

namespace Controls
variable [Fintype J] (h : Controls C N T θ r)
include h

theorem off (o : m.On Tᶜ) : m.On L.sitesᶜ := o.mono (Set.compl_subset_compl.2 h.sites)

theorem rankBoundsLength_card_mul (ε) : RankBoundsLengthCost C N T ε (Fintype.card (J × ι) * (θ * ε)) := fun φ c k => by
  choose m a b using k
  obtain ⟨x, s, d⟩ := shrinks_all (ε := θ * ε) .univ (P := fun (p : J × ι) x => Deep θ ((1 - m p.1) * r p.2 φ * x))
    (fun _ _ _ d l => (d.mul (deep_zero_iff.2 l) (by simp)).of_eq (mul_assoc ..)) fun p _ => (exists_shrinks_deep _ θ).imp fun _ => .imp_left (·.mono <| by
      simpa using ((Bop.small_of_rank (θ := θ) (a p.1).rank).mul_right (h.deep p.2 c) (add_zero θ).ge).len_le
        ((Deep.one.sub (a p.1).deep).mul (h.deep p.2 c) (add_zero 0).ge) h.nonneg)
  refine ⟨x, s, fun j => ?_⟩
  have o : (1 - m j).On Tᶜ := .sub (by simp) (a j).off
  have := h.control j (h.stable.smul (h.stable.left c (h.off o) (deep_zero_iff.1 (Deep.one.sub (a j).deep))) s.norm_le) fun i => by
    simpa [h.left i _ o] using d (j, i) (by simp)
  simpa [left_sub (by simp : (1 : Bop K).On _) (h.off (a j).off), smul_sub] using (h.small j).add this ((h.small j).smul (b j) s.norm_le)

theorem step {k : ℕ} {η : ℝ} (e : 0 ≤ ε) (big : θ * Fintype.card ι < k * η) (H : RankBoundsLengthCost C N T (ε * (k * ε)) δ) : RankBoundsLengthCost C N T ε (η + δ) := fun φ c v => by
  choose m a low using v
  let col : L.Fun →+ K.Map Unit ι := .mk' (fun φ => toMap (.of fun i _ => r i φ)) fun _ _ => by rw [← Bop.toMap_add]; simp only [map_add]; rfl
  have mul (x : Bop K) (φ) : col (op x • φ) = (col φ).comp (Bop.val x) := by ext; simp [col, Bop.toMap_apply]
  have sites (m : J → Bop K) (o : ∀ j, (m j).On Tᶜ) : ∃ S ⊆ Tᶜ, S.Countable ∧ ∀ j, (m j).On S := by
    choose S s k using fun j => (m j).exists_on
    exact ⟨_, Set.inter_subset_right, (Set.countable_iUnion s).mono Set.inter_subset_left, fun j => ((k j).mono (Set.subset_iUnion S j)).inter (o j)⟩
  by_contra bad
  suffices ∀ i ≤ k, ∃ (κ : Type) (_ : Finite κ) (b : K.Map κ ι) (M : J → Bop K), b.act (ball 0) ∈ Set.Icc (ball θ) (ball 0) ∧
      i * η ≤ len (b.act (ball 0)) (ball θ) ∧ (∀ j, Nearly T (i * ε) (M j)) ∧ ∀ v : K.Map Unit κ, v.act (ball 0) ≤ ball 0 →
        ∃ ψ, C ψ ∧ (∀ j, N j (L.left (M j) ψ)) ∧ (b.comp v - col ψ).act (ball 0) ≤ ball θ by
    obtain ⟨_, _, b, _, x, y, _⟩ := this k le_rfl
    exact big.not_ge (y.trans ((len_mono_left x.2 _).trans (by simp [len_ball_ball h.nonneg])))
  intro i l; induction i with
  | zero => exact ⟨ι, inferInstance, scalarMap θ, 1, by simpa using ball_le_ball h.nonneg, by simp, fun _ => ⟨by simp, .one, by simp⟩,
      fun v l => ⟨0, h.stable.zero, fun j => by simpa using (h.small j).zero, by simpa using (twist θ).mono l⟩⟩
  | succ i ih =>
    obtain ⟨κ, _, b, M, ⟨lo, hi⟩, long, A, lift⟩ := ih (by omega)
    obtain ⟨S, d, s, oS⟩ := sites M fun j => (A j).off
    obtain ⟨R, d', s', oR⟩ := sites m fun j => (a j).off
    obtain ⟨g, fix, away⟩ := Limit.exists_perm_away h.countable s' s (Set.subset_compl_comm.1 d)
    let t := L.copy g fun x m => fix x (h.sites m)
    have c' : C (t.map φ) := (h.stable.copy _).2 c
    have o (j) : (g • m j).On Sᶜ := ((oR j).perm g).mono away
    have a' (j) : Nearly T ε (g • m j) := ⟨by simpa [Set.image_compl_eq g.bijective, Site.image_of_fix fix] using (a j).off.perm g, (a j).deep.perm g,
      by simpa [smul_sub] using (Bop.rank_perm g _).trans_le (a j).rank⟩
    replace low (j) : N j (L.left (g • m j) (t.map φ)) := t.left φ (h.off (a j).off) ▸ ((h.small j).copy _).2 (low j)
    have int : (col (t.map φ)).act (ball 0) ≤ ball 0 := Bop.act_toMap_le fun i _ => h.deep i c'
    obtain near | far := le_total (len ((col (t.map φ)).act (ball 0)) (b.act (ball 0))) η
    · obtain ⟨x, sx, le⟩ := exists_shrinks (col (t.map φ)) (M := b.act (ball 0)) (by within)
      obtain ⟨v, p, q⟩ := SteinbergRankThree.exists_comp_of_act_le (a := col (op x • t.map φ)) (b := b) (by rwa [mul, act_comp])
      obtain ⟨ψ, cψ, lψ, z⟩ := lift v p
      rw [q, ← map_sub] at z
      have cx := h.stable.smul c' sx.norm_le
      have diff (j) := h.control j (h.stable.sub cx cψ) fun i => Bop.deep_iff.2 (by
        convert map_le_ball (.pull fun _ : Unit => i) z; rw [← act_ofMat, ← act_comp, Bop.lattice]; congr 1; ext; simp [col, Bop.toMap_apply])
      obtain ⟨y, sy, good⟩ := H _ cx fun j => by
        have u : (1 - g • m j).On Tᶜ := .sub (by simp) (a' j).off
        have w := (Deep.one.sub (a' j).deep).mul (A j).deep (add_zero 0).ge
        refine ⟨g • m j + (1 - g • m j) * M j, ⟨(a' j).off.add (u.mul (A j).off), (a' j).deep.add w, ?_⟩, ?_⟩
        · rw [← sub_sub, ← mul_one_sub, Bop.On.rank_mul (.sub (by simp) (o j)) (.sub (by simp) (oS j)) disjoint_compl_left]
          exact mul_le_mul (a' j).rank ((A j).rank.trans (by gcongr; omega)) (Bop.rank_nonneg _) e
        rw [left_add (h.off (a' j).off) (h.off (u.mul (A j).off)), LinearMap.add_apply, map_smul]
        refine (h.small j).add ((h.small j).smul (low j) sx.norm_le) ?_
        simpa [left_mul (h.off u) (h.off (A j).off)] using (h.small j).add ((h.small j).left (diff j) (h.off (u.mul (A j).off)) (deep_zero_iff.1 w))
          ((h.small j).left (lψ j) (h.off u) (deep_zero_iff.1 (Deep.one.sub (a' j).deep)))
      exact (bad ⟨g⁻¹ • (x * y), ((sx.mono near).mul sy).perm _, fun j => ((h.small j).copy _).1 (show N j (t.map _) by
        rw [t.smul, smul_inv_smul, op_mul, mul_smul]; exact good j)⟩).elim
    refine ⟨Unit ⊕ κ, inferInstance, (col (t.map φ)).comp (.ofMat .fst) + b.comp (.ofMat .snd), fun j => M j * g • m j, ?_, ?_,
      fun j => by simpa [add_mul] using (A j).mul (a' j), fun v p => ?_⟩
    · rw [act_join]; exact ⟨le_sup_of_le_right lo, sup_le int hi⟩
    · rw [act_join, len_sup_eq _ _ _ (within_ball (sup_le int hi) θ), sup_of_le_left lo]; push_cast; linarith
    obtain ⟨ψ, cψ, lψ, z⟩ := lift (.comp (.ofMat .snd) v) (by simpa using map_le_ball _ p)
    have q : ((Lin.Map.ofMat .fst).comp v).act (ball 0) ≤ ball 0 := by simpa using map_le_ball _ p
    let x : Bop K := .mk _ ⟨0, q⟩
    have nx : ‖x‖ ≤ 1 := deep_zero_iff.1 (Bop.deep_iff.2 q)
    refine ⟨op x • t.map φ + ψ, h.stable.add (h.stable.smul c' nx) cψ, fun j => ?_, by convert z using 2; rw [map_add, mul]; ext; simp [x]⟩
    rw [map_add, map_smul]
    refine (h.small j).add ((h.small j).smul ?_ nx) ?_
    · rw [left_mul (h.off (A j).off) (h.off (a' j).off)]; exact (h.small j).left (low j) (h.off (A j).off) (deep_zero_iff.1 (A j).deep)
    · dsimp only; rw [((oS j).commute (o j) disjoint_compl_right).eq, left_mul (h.off (a' j).off) (h.off (A j).off)]
      exact (h.small j).left (lψ j) (h.off (a' j).off) (deep_zero_iff.1 (a' j).deep)

theorem rankBoundsLengthCost_inv_cube {k : ℕ} {l : ℝ} (p : 0 < k) (big : θ * Fintype.card ι < l) : RankBoundsLengthCost C N T (1 / (8 * k ^ 3)) (2 * l / k) := by
  have := h.nonneg
  have l0 : 0 < l := big.trans_le' (by positivity)
  obtain ⟨M, b⟩ := exists_nat_ge (Fintype.card (J × ι) * θ / l)
  induction e : M - k using Nat.strong_induction_on generalizing k with | _ d ih =>
  obtain le | lt := le_or_gt M k
  · refine (h.rankBoundsLength_card_mul _).mono le_rfl ?_
    have := (div_le_iff₀ l0).1 (b.trans (Nat.cast_le.2 (le.trans (Nat.le_self_pow two_ne_zero k))))
    push_cast at this; field_simp; nlinarith [show 0 ≤ l * k ^ 2 by positivity]
  exact (h.step (k := k) (η := l / k) (δ := l / k) (by positivity) (by rwa [mul_div_cancel₀ _ (by positivity)])
    ((ih _ (by omega) (k := 2 * k) (by omega) rfl).mono (by push_cast; field_simp; norm_cast; nlinarith) (le_of_eq (by push_cast; field_simp)))).mono le_rfl
    (le_of_eq (by ring))

end Controls
end SteinbergForms.Filling.Stokes
