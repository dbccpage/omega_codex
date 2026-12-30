import Gln.GaussianModel.Foundations.Galois.Roots.Specialisation
import Gln.GaussianModel.Foundations.Fibres.Point

namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Galois Equiv
variable {L F N Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {C P : Class L}

theorem exists_closure [Sited L] [Sited Ω] [Complete Ω] (x : PPoint C P Ω) (st : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → P (perm g X)) :
    ∃ y : PPoint C P.closure Ω, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, P X → y X = x X := by
  have (ι : Type) [Finite ι] (X : L.Sub ι) :
      ∃ X', ∀ Y : ℕ → L.Sub ι, (∀ n, P (Y n)) → Tendsto Y atTop (𝓝 X) → Tendsto (fun n => x (Y n)) atTop (𝓝 X') := by
    by_cases h : P.closure X
    · obtain ⟨Y, h, s⟩ := Class.closure_iff_seq.1 h
      obtain ⟨X', t⟩ := cauchySeq_tendsto_of_complete (u := fun n => x (Y n)) <| Metric.cauchySeq_iff.2 fun ε p =>
        (Metric.cauchySeq_iff.1 s.cauchySeq ε p).imp fun _ k m l n l' => (x.dist_le (h m) (h n)).trans_lt (k m l n l')
      exact ⟨X', fun Y' h' s' => t.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => x.dist_le (h n) (h' n)) (by simpa using s.dist s'))⟩
    · exact ⟨⊥, fun Y m s => (h (Class.closure_iff_seq.2 ⟨Y, m, s⟩)).elim⟩
  choose f t using this
  have e {ι : Type} [Finite ι] {X : L.Sub ι} (h : P X) : f ι X = x X :=
    tendsto_nhds_unique (t ι X (fun _ => X) (fun _ => h) tendsto_const_nhds) tendsto_const_nhds
  refine ⟨⟨f _, x.le.trans P.le_closure, fun h => ?_, fun {_ _ _ _ m X X'} h h' l => ?_, fun g X h => ?_, fun m X h => ?_⟩, e⟩
  · obtain ⟨Y, h, s⟩ := Class.closure_iff_seq.1 h
    exact tendsto_nhds_unique (((continuous_rk.tendsto _).comp (t _ _ Y h s)).congr fun n => x.rk_eq (h n)) ((continuous_rk.tendsto _).comp s)
  · obtain ⟨Y, h, s⟩ := Class.closure_iff_seq.1 h; obtain ⟨Y', h', s'⟩ := Class.closure_iff_seq.1 h'
    have k n := P.inf (h n) (P.comap (f := m) (h' n))
    exact le_of_tendsto_of_tendsto' (t _ X _ k (by simpa [l] using s.inf_nhds (tendsto_comapSub m s'))) (tendsto_comapSub m (t _ _ Y' h' s'))
      fun n => x.le_comap (k n) (h' n) inf_le_right
  · obtain ⟨Y, h, s⟩ := Class.closure_iff_seq.1 h
    exact tendsto_nhds_unique ((t _ _ _ (fun n => st g (h n)) (((perm g).continuous.tendsto _).comp s)).congr fun n => x.map_perm g (h n))
      (((perm g).continuous.tendsto _).comp (t _ _ Y h s))
  · rw [e (x.le h), e (P.map (x.le h)), x.map_map m h]

variable [Tensor L] [Tensor F] [Sited N] {y : PPoint C P N} {i : SitedFieldEmbedding F N} {A B : L.Sub ι} {S T : Set Site}

variable (y i) in
structure IsModule : Prop where
  perm_mem {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → P (perm g X)
  map_tens {ι κ : Type} [Finite ι] [Finite κ] {A : L.Sub ι} {B : L.Sub κ} : P A → P B → Indep A B → y (A.tens B) = (y A).tens (y B)
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {A : L.Sub ι} {X : F.Sub κ} {S} : P A → On S A → On Sᶜ X → rk A * rk X ≤ rk ((y A).tens (i X))

namespace IsModule
variable (h : IsModule y i)
include h

theorem map_step {Q : L.Sub κ} (a : P A) (b : P B) (q : P Q) (l : A ≤ B) (i : Indep A Q) (i' : Indep B Q) :
    (y A).left κ ⊔ (y B).tens (y Q) = y (A.left κ ⊔ B.tens Q) := by
  have r := rk_sup_add_inf (A.left κ) (B.tens Q); have r' := rk_sup_add_inf ((y A).left κ) ((y B).tens (y Q))
  nth_rw 2 [← tens_top] at r r'
  rw [← tens_inf, top_inf_eq, inf_eq_left.2 l] at r; rw [← tens_inf, top_inf_eq, inf_eq_left.2 (y.mono a b l), ← h.map_tens a q i] at r'
  rw [← h.map_tens b q i', ← y.map_left a] at r' ⊢
  refine eq_of_le_of_rk_le (y.sup_le (P.left a) (P.tens b q)) ?_
  linarith [y.rk_eq (P.sup (P.left a) (P.tens b q)), y.rk_eq (P.tens b q), y.rk_eq (P.tens a q), y.rk_eq (P.left (κ := κ) a)]

theorem sparse (a : P A) : Sparse ∅ (y A) := by
  obtain ⟨T, t, o⟩ := exists_on A
  refine .of_off (by simp) t fun {κ _ X U} u off x => ?_
  rw [Set.empty_union] at x
  cases isEmpty_or_nonempty ι
  · simp [show y A = ⊥ from bot_unique fun _ _ => Subsingleton.elim ..]
  have n := Nat.card_pos (α := ι)
  obtain ⟨p, ep⟩ : ∃ p : ℝ, rk A = Nat.card ι * p := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨c, ec⟩ : ∃ c : ℝ, rk ((y A).tens X) = Nat.card ι * c := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  rw [y.rk_eq a, ep, ec, mul_assoc]; gcongr
  suffices ∀ m, ∃ (μ : Type) (_ : Finite μ) (_ : Nonempty μ) (B : ℕ → L.Sub μ), (∀ n, P (B n)) ∧
      (∀ k, rk (sorted B m k) = Nat.card μ * binTail p m k ∧ sorted (fun n => y (B n)) m k = y (sorted B m k)) ∧
      ∀ n < m, rk ((y (B n)).tens X) = Nat.card μ * c by
    refine le_of_sorted (nonneg_of_mul_nonneg_right (ep ▸ rk_nonneg A) (by positivity))
      ((mul_le_iff_le_one_right (by positivity)).1 (ep ▸ rk_le_card A)) fun m => ?_
    obtain ⟨μ, _, _, B, o, s, q⟩ := this m
    exact ⟨μ, ‹_›, ‹_›, fun n => y (B n), fun k => by rw [(s k).2, y.rk_eq (P.sorted fun n _ => o n), (s k).1], q⟩
  intro m
  induction m with
  | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ => ⊥, fun _ => P.bot, by rintro (_ | k) <;> simp, by simp⟩
  | succ m ih =>
    obtain ⟨μ, _, _, B, b, s, q⟩ := ih
    obtain ⟨V, v, w⟩ := exists_on_family B
    obtain ⟨g, f, d⟩ := exists_copy u t v off
    have a' := h.perm_mem g a
    have b' k : P (sorted B m k) := P.sorted fun n _ => b n
    let B' n := if n = m then (perm g A).right μ else (B n).left ι
    have last : B' m = (perm g A).right μ := by simp [B']
    have old k : sorted B' m k = (sorted B m k).left ι := by rw [left_sorted]; exact sorted_congr (fun n l => by simp [B', l.ne]) k
    have old' k : sorted (fun n => y (B' n)) m k = (y (sorted B m k)).left ι := by
      rw [← (s k).2, left_sorted]; exact sorted_congr (fun n l => by simp [B', l.ne, y.map_left (b n)]) k
    have ind k := On.indep ((On V).sorted (j := m) (k := k) fun n _ => w n) (On.image o g) d
    refine ⟨μ × ι, inferInstance, inferInstance, B', fun n => by dsimp [B']; split; exacts [P.right a', P.left (b n)], ?_, fun n l => ?_⟩
    · rintro (_ | k); · simp
      have anti := sorted_antitone B m k.le_succ
      have r := rk_sup_add_inf ((sorted B m (k + 1)).left ι) ((sorted B m k).left ι ⊓ (perm g A).right μ)
      rw [← inf_assoc, ← left_inf, inf_eq_left.2 anti, ← tens, ← tens] at r
      rw [sorted_succ, sorted_succ, old, old, old', old', last, y.map_right a', ← tens, ← tens]
      refine ⟨?_, h.map_step (b' _) (b' _) a' anti (ind _) (ind _)⟩
      simp only [GaussianFoundations.rk_tens (ind _), rk_left, (s _).1, Emb.rk_eq, ep] at r
      rw [binTail_succ, Nat.card_prod]; push_cast; linear_combination r
    · dsimp [B']; split
      · rw [y.map_right a', y.map_perm g a, ← On.fixed x f, ← Lax.map_right, ← perm_tens, Emb.rk_eq, ← top_tens, ← rk_reindex (.prodAssoc ..), tens_assoc]
        simp [ec, mul_assoc]
      · rw [y.map_left (b n), Nat.card_prod, Nat.cast_mul, mul_comm _ (Nat.card ι : ℝ), mul_assoc, ← q n (by omega), ← rk_left,
          ← rk_reindex (⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩ : (μ × ι) × κ ≃ (μ × κ) × ι)]
        congr 1; ext; simpa [forall_and] using and_congr forall_comm forall_comm

theorem exists_off (a : P A) (o : On Tᶜ (y A)) (t : T.Countable) : ∃ B, P B ∧ y B = y A ∧ On Tᶜ B := by
  obtain ⟨S, l, s, o⟩ := On.exists_countable o
  obtain ⟨U, u, x⟩ := exists_on A
  obtain ⟨g, f, d⟩ := Site.exists_move_off s u t (disjoint_compl_left.mono_left l)
  exact ⟨_, h.perm_mem g a, by rw [y.map_perm g a, On.fixed o f], On.compl (On.image x g) d⟩

theorem isCommutative : IsCommutative ∅ fun {ι} _ (Z : N.Sub ι) => (∃ A, P A ∧ y A = Z) ∨ ∃ X, i X = Z := by
  have mixed {ι κ : Type} [Finite ι] [Finite κ] {A : L.Sub ι} {X : F.Sub κ} {S} (a : P A) (o : On S (y A)) (x : On Sᶜ (i X)) :
      rk ((y A).tens (i X)) = rk (y A) * rk (i X) := by
    refine (h.sparse a (On.inr o) (On.inr x)).antisymm ?_
    obtain ⟨T, l, t, x⟩ := On.exists_countable (i.on_iff.1 x)
    obtain ⟨B, b, e, o⟩ := h.exists_off a (On.mono o (Set.subset_compl_comm.1 l)) t
    rw [← e, y.rk_eq b, i.rk_eq]; exact h.rk_tens b o (by simpa)
  refine ⟨?_, ?_, ?_⟩
  · rintro ι _ _ g (⟨A, a, rfl⟩ | ⟨X, rfl⟩) -; exacts [.inl ⟨_, h.perm_mem g a, y.map_perm g a⟩, .inr ⟨_, i.map_perm ..⟩]
  · rintro ι _ _ (⟨A, a, rfl⟩ | ⟨X, rfl⟩); exacts [h.sparse a, .of_field (by simp) (i.toPartialRankEmbedding _) (A := X) (by simp) (by simp)]
  rintro ι κ _ _ _ _ S (⟨A, a, rfl⟩ | ⟨X, rfl⟩) (⟨B, b, rfl⟩ | ⟨Y, rfl⟩) <;> simp only [Set.empty_union] <;> intro o o'
  · obtain ⟨T, l, t, o'⟩ := On.exists_countable o'
    obtain ⟨A, a, e, o⟩ := h.exists_off a (On.mono o (Set.subset_compl_comm.1 l)) t
    obtain ⟨U, l, u, o⟩ := On.exists_countable o
    obtain ⟨B, b, e', o'⟩ := h.exists_off b (On.mono o' (Set.subset_compl_comm.1 l)) u
    rw [← e, ← e', ← h.map_tens a b ⟨U, o, o'⟩, y.rk_eq a, y.rk_eq b, y.rk_eq (P.tens a b), Tensor.rk_tens o o']
  · exact mixed a o o'
  · rw [← tens_comm, rk_reindex, mixed b o' (by rwa [compl_compl]), mul_comm]
  · rw [i.rk_eq, i.rk_eq, ← Tensor.rk_tens (i.on_iff.1 o) (i.on_iff.1 o'), ← i.rk_eq]; simp [tens]

theorem exists_point : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding F Ω) (x : PPoint C P.closure Ω),
    ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, P A → (∀ X, (y A = i X → x A = j X) ∧ (IsCompl (y A) (i X) → x A ⊔ j X = ⊤)) ∧
      ∀ B, P B → (y A ≤ y B → x A ≤ x B) ∧ (y (A ⊓ B) = y A ⊓ y B → x (A ⊓ B) = x A ⊓ x B) := by
  obtain ⟨Ω, _, _, φ, r⟩ := h.isCommutative.exists_realises (by simp)
  obtain ⟨j, e⟩ := r.exists_fEmb (by simp) (i.toPartialRankEmbedding _) (by simp) (by simp)
  replace e {ι : Type} [Finite ι] (X : F.Sub ι) : φ (i X) = j X := (e (by simp)).symm
  have m {ι : Type} [Finite ι] {A : L.Sub ι} (a : P A) : (∃ B, P B ∧ y B = y A) ∨ ∃ X, i X = y A := .inl ⟨A, a, rfl⟩
  have rank {ι : Type} [Finite ι] {A : L.Sub ι} (a : P A) : rk (φ (y A)) = rk A := (r.rk_eq (m a)).trans (y.rk_eq a)
  have le {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {A B} (a : P A) (b : P B) (l : A ≤ comap f B) := r.le_comap (m a) (m b) (y.le_comap a b l)
  have sup {ι : Type} [Finite ι] {A B : L.Sub ι} (a : P A) (b : P B) (q : y (A ⊓ B) = y A ⊓ y B) : φ (y (A ⊔ B)) = φ (y A) ⊔ φ (y B) := by
    have s := eq_of_le_of_rk_le (y.sup_le a b) (by
      linarith [rk_sup_add_inf A B, q ▸ rk_sup_add_inf (y A) (y B), y.rk_eq a, y.rk_eq b, y.rk_eq (P.sup a b), y.rk_eq (P.inf a b)])
    rw [← s]; exact r.map_sup (m a) (m b) (s ▸ m (P.sup a b)) (q ▸ m (P.inf a b))
  obtain ⟨ψ, const⟩ := exists_pEmb_of_sup (P := C) (fun A => φ (y A)) (fun a => rank (y.le a)) (fun a b => le (y.le a) (y.le b))
    fun a b => sup (y.le a) (y.le b) (y.map_inf a b)
  obtain ⟨x, q⟩ := exists_closure ⟨fun A => φ (y A), y.le, rank, le, fun g _ a => by rw [y.map_perm g a, r.map_perm (m a) (by simp)],
    fun f _ a => by rw [← const a, ← const (C.map a), ψ.map_map f a]⟩ h.perm_mem
  replace q {ι : Type} [Finite ι] {A : L.Sub ι} (a : P A) : x A = φ (y A) := q a
  refine ⟨Ω, _, ‹_›, j, x, fun {ι _ A} a => ⟨fun X => ⟨fun k => by rw [q a, k, e], fun k => ?_⟩, fun B b => ⟨fun l => ?_, fun k => ?_⟩⟩⟩
  · rw [q a, ← e, ← r.map_sup (m a) (.inr ⟨X, rfl⟩) (.inr ⟨⊤, by simp [k.sup_eq_top]⟩) (.inr ⟨⊥, by simp [k.inf_eq_bot]⟩), k.sup_eq_top]
    simpa using e (⊤ : F.Sub ι)
  · simpa [q a, q b] using r.le_comap (f := 1) (m a) (m b) (by simpa)
  · have s := sup a b k
    rw [← q a, ← q b, ← q (P.sup a b)] at s
    have p {A : L.Sub ι} (a : P A) := x.rk_eq (P.le_closure a)
    exact eq_of_le_of_rk_le (x.inf_le (P.le_closure a) (P.le_closure b)) (by
      linarith [rk_sup_add_inf A B, s ▸ rk_sup_add_inf (x A) (x B), p a, p b, p (P.sup a b), p (P.inf a b)])

end IsModule
end GaussianFoundations.Moduli.Once
