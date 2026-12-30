import Gln.GaussianModel.Foundations.Statement.Universes
import Gln.GaussianModel.Foundations.Laurent.Examples.PerfectScalars
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Scalars

noncomputable section
namespace GaussianFoundations.Laurent.Companion
open Set Function Filter Topology

namespace Blocks
variable {F : Type} [OpField F] {α β : Type*} [MulAction Sym α] [MulAction Sym β] {I J S T V : Set Site} {x y : F}

theorem exists_into (t : T.Countable) (v : V.Countable) (u : ¬S.Countable) : ∃ g : Sym, (∀ s ∈ T, g s = s) ∧ ∀ s ∈ V, s ∉ T → g s ∈ S := by
  classical
  obtain ⟨e, j⟩ := Set.Infinite.natEmbedding (S \ T) fun f => u ((f.countable.union t).mono (by simp))
  obtain ⟨k, i⟩ := countable_iff_exists_injOn.1 v
  refine (Site.exists_extend (t.union v) (f := fun s => if s ∈ T then s else e (k s)) fun a p b q h => ?_).imp fun g h => ?_
  · have := (e (k a)).2.2; have := (e (k b)).2.2
    dsimp only at h; split_ifs at h with m n n
    exacts [h, by grind, by grind, i (p.resolve_left m) (q.resolve_left n) (j (Subtype.ext h))]
  · exact ⟨by simp +contextual [h], by simp +contextual [h, (e _).2.1]⟩

theorem lies_moved {g : Sym} {z : α} (h : (∀ s ∈ T, g s = s) ∧ ∀ s ∈ V, s ∉ T → g s ∈ S) (v : Lies V z) (l : Lies I z) : Lies (I ∩ T ∪ S) (g • z) :=
  ((v.inter l).image g).mono (by grind)

theorem exists_move [Nominal β] {x : α} (l : Lies S x) (u : ¬S.Countable) (y : β) : ∃ g : Sym, g • x = x ∧ Lies S (g • y) := by
  obtain ⟨T, s, t, l⟩ := l
  obtain ⟨V, v, k⟩ := exists_lies y
  exact (exists_into t v u).imp fun g h => ⟨l g h.1, (lies_moved h k k).mono (by grind)⟩

theorem isFactor {A : Subring F} (cl : IsClosed (A : Set F))
    (h : ∀ x ∈ A, ∀ y ∈ A, ∀ ε > 0, ∃ (S : Set Site) (x' y' : F), ¬S.Countable ∧ lying F S ≤ A ∧ Lies S (x', y') ∧ ‖x - x'‖ < ε ∧ ‖y - y'‖ < ε) :
    IsFactor (A : Set F) := by
  have reg (x) (m : x ∈ A) : ∃ y ∈ A, x * y * x = x := by
    refine (exists_of_improvements (f := fun y => ‖x - x * y * x‖) 2 cl (by fun_prop) ⟨0, A.zero_mem⟩ fun y n ε p l => ?_).imp fun _ =>
      .imp_right fun h => (sub_eq_zero.1 (norm_le_zero_iff.1 h)).symm
    obtain ⟨S, z, _, u, s, o, d, -⟩ := h _ (sub_mem m (mul_mem (mul_mem m n) m)) x m (ε / 6) (by positivity)
    obtain ⟨w, k, r⟩ : ∃ w ∈ A, z * w * z = z := by
      obtain ⟨w, r⟩ := OpField.regular z
      obtain ⟨g, e, k⟩ := exists_move (lies_prod.1 o).1 u w
      exact ⟨_, s k, by simpa [e] using congrArg (g • ·) r⟩
    refine ⟨y + (1 - y * x) * w * z * (w * (1 - x * y)), by have := s (lies_prod.1 o).1; have : y ∈ A := n; show _ ∈ A; aesop, ?_, ?_⟩
    · generalize e : x - x * y * x = a at d
      rw [show x - x * (y + (1 - y * x) * w * z * (w * (1 - x * y))) * x = (a - z) * (1 - w * z * w * a) - z * w * (a - z) by
        subst e; linear_combination (norm := noncomm_ring) -r * w * (x - x * y * x) - r]
      grw [norm_sub_le, rank_mul_le_left, rank_mul_le_right]; linarith
    · grw [dist_self_add_right, rank_mul_le_mid]; linarith [norm_le_insert (x - x * y * x) z]
  have sub (e f) (m : e ∈ A) (n : f ∈ A) (i : e * e = e) (j : f * f = f) (l : ‖e‖ ≤ ‖f‖) :
      ∃ a ∈ A, ∃ b ∈ A, a * b = e ∧ b * a * (b * a) = b * a ∧ f * (b * a) = b * a ∧ b * a * f = b * a ∧ ‖b * a‖ = ‖e‖ := by
    obtain ⟨a, ⟨k, p, q⟩, r⟩ := exists_of_improvements (S := {z | z ∈ A ∧ e * z = z ∧ z * f = z}) (f := (‖e‖ - ‖·‖)) 1
      (cl.and ((isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_eq (by fun_prop) (by fun_prop)))) (by fun_prop) ⟨0, by simp⟩ fun z ⟨k, a, b⟩ ε p d => by
        obtain ⟨w, o, r⟩ := reg z k
        have m' : (1 - z * w) * e ∈ A := mul_mem (sub_mem A.one_mem (mul_mem k o)) m
        have n' : f * (1 - w * z) ∈ A := mul_mem n (sub_mem A.one_mem (mul_mem o k))
        obtain ⟨S, x, y, u, s, o, dx, dy⟩ := h _ m' _ n' (ε / 6) (by positivity)
        obtain ⟨θ, t, v⟩ : ∃ θ ∈ A, min ‖x‖ ‖y‖ ≤ ‖x * θ * y‖ := by
          obtain ⟨θ, v⟩ : ∃ θ, min ‖x‖ ‖y‖ ≤ ‖x * θ * y‖ := by
            obtain ⟨c, i, r⟩ := exists_idempotent F (r := min ‖x‖ ‖y‖) (by positivity) (min_le_of_left_le (rank_le_one x))
            obtain ⟨a, b, p⟩ := exists_factor (r.trans_le (min_le_left ..)); obtain ⟨a', b', q⟩ := exists_factor (r.trans_le (min_le_right ..))
            exact ⟨b * a', le_of_eq_of_le (by rw [← r, ← i]; congr 1; nth_rw 1 [← p, ← q]; noncomm_ring) (rank_mul_le_mid a _ b')⟩
          obtain ⟨g, e, k⟩ := exists_move o u θ
          exact ⟨_, s k, by rw [← rank_smul g (x * θ * y)] at v; simp_all [-rank_smul]⟩
        obtain ⟨c, q⟩ : ∃ c, c = (1 - z * w) * e * θ * (f * (1 - w * z)) := ⟨_, rfl⟩
        have add : ‖z + c‖ = ‖z‖ + ‖c‖ := rank_add_of_blocks (e := z * w) (f := w * z) r
          (by rw [q]; linear_combination (norm := noncomm_ring) -r * w * e * θ * (f * (1 - w * z))) (by rw [← mul_assoc, r])
          (by rw [q]; linear_combination (norm := noncomm_ring) -((1 - z * w) * e * θ * f * w * r))
        have a' : e * (z + c) = z + c := by simp only [q, mul_add, ← mul_assoc, a, show e * (1 - z * w) * e = (1 - z * w) * e by simp [mul_sub, sub_mul, ← mul_assoc, a, i]]
        refine ⟨z + c, ⟨add_mem k (q ▸ mul_mem (mul_mem m' t) n'), a', by simp [q, add_mul, mul_assoc, mul_sub, sub_mul, b, j]⟩, ?_, ?_⟩
        · have p1 := norm_le_insert' e ((1 - z * w) * e); have p2 := norm_le_insert' f (f * (1 - w * z))
          grw [show e - (1 - z * w) * e = z * (w * e) by noncomm_ring, rank_mul_le_left z] at p1
          grw [show f - f * (1 - w * z) = f * w * z by noncomm_ring, rank_mul_le_right _ z] at p2
          have p3 := rank_mul_sub_le ((1 - z * w) * e * θ) (f * (1 - w * z)) (x * θ) y
          grw [← q, ← sub_mul, rank_mul_le_left _ θ] at p3
          obtain v | v := min_le_iff.1 v <;> linarith [norm_le_insert c (x * θ * y), norm_le_insert' ((1 - z * w) * e) x, norm_le_insert' (f * (1 - w * z)) y]
        · rw [dist_self_add_right]; linarith [a' ▸ rank_mul_le_left e (z + c)]
    replace r : ‖a‖ = ‖e‖ := (p ▸ rank_mul_le_left e a).antisymm (by simpa using r)
    obtain ⟨w, o, v⟩ := reg a k
    have ab : a * (f * w * e) = e := by
      have := rank_one_sub_mul (e := a * w) (x := e) (y := a * w) (by rw [← mul_assoc, v]) (by rw [← mul_assoc, p])
      symm; simpa [rank_mul_quasi v, r, sub_mul, sub_eq_zero, ← mul_assoc, q] using this
    exact ⟨a, k, f * w * e, mul_mem (mul_mem n o) m, ab, by rw [mul_assoc, ← mul_assoc a, ab, p], by simp [← mul_assoc, j], by rw [mul_assoc, q],
      (rank_quasi_mul (by rw [ab, p])).trans r⟩
  refine ⟨reg, fun f n j r p l => ?_, fun e m f n i j r => ?_⟩
  · obtain ⟨S, _, _, u, s, o, -⟩ := h f n f n 1 one_pos
    obtain ⟨e, i, rfl⟩ := exists_idempotent F p (l.trans (rank_le_one f))
    obtain ⟨g, -, k⟩ := exists_move o u e
    obtain ⟨a, ma, b, mb, -, c⟩ := sub _ f (s k) n (by rw [← smul_mul', i]) j (by simpa)
    exact ⟨_, A.mul_mem mb ma, by simpa using c⟩
  · obtain ⟨a, ma, b, mb, p, k, c, d, q⟩ := sub e f m n i j r.le
    exact ⟨a, ma, b, mb, p, by symm; simpa [q, r, sub_mul, d, sub_eq_zero] using rank_one_sub_mul k c⟩

def split : Site ≃ Site × Site := (Cardinal.eq.1 (by simp)).some

def blocks (I : Set Site) : Set Site := {s | (split s).1 ∈ I}

theorem uncountable (h : I.Nonempty) : ¬(blocks I).Countable := fun c => let ⟨i, m⟩ := h
  not_countable_univ (α := Site) (by simpa [blocks, m] using c.preimage (split.symm.injective.comp (Prod.mk_right_injective i)))

def lift : Sym →* Sym := .mk' (fun g => split.symm.permCongr (g.prodCongr (.refl _))) fun _ _ => by ext; simp [Prod.map]

@[simp] theorem split_lift (g s) : split (lift g s) = (g (split s).1, (split s).2) := by simp [lift, Prod.map]

theorem lift_fixes {g : Sym} (h : ∀ i ∈ I, g i = i) : ∀ s ∈ blocks I, lift g s = s := fun _ m => split.injective (by simp [h _ m])

theorem exists_away (c : I.Countable) (v : V.Countable) : ∃ g : Sym, (∀ i ∈ I, g i = i) ∧ V ∩ lift g '' V ⊆ blocks I := by
  replace v := v.image fun s => (split s).1
  refine (exists_into c v (S := ((fun s => (split s).1) '' V)ᶜ) fun k => not_countable_univ (α := Site) (by simpa using k.union v)).imp fun g h => ⟨h.1, ?_⟩
  rintro _ ⟨m, s, n, rfl⟩
  by_cases k : s ∈ blocks I
  exacts [by rwa [lift_fixes h.1 s k], (h.2 _ ⟨s, n, rfl⟩ k ⟨_, m, by simp⟩).elim]

variable (F) in
def finite : Subring F := ⨆ J : Finset Site, lying F (blocks J)

theorem mem_finite : x ∈ finite F ↔ ∃ J : Finset Site, Lies (blocks J) x :=
  Subring.mem_iSup_of_directed (Monotone.directed_le fun (_ _ : Finset Site) h _ l => mem_lying.2 ((mem_lying.1 l).mono fun _ m => by exact Finset.mem_of_subset h m))

variable (F) in
def all : Subring F := (finite F).topologicalClosure

theorem mem_all {J : Finset Site} (l : Lies (blocks J) x) : x ∈ all F := subset_closure (mem_finite.2 ⟨J, l⟩)

theorem exists_squeeze (m : x ∈ all F) (t : T.Countable) (i : Site) : ∃ g : Sym, (∀ s ∈ T, g s = s) ∧
    (∀ {V}, Lies V x → Lies (V ∩ T ∪ blocks {i}) (g • x)) ∧ g • x ∈ closure {y : F | ∃ J : Finset Site, Lies (blocks J ∩ T ∪ blocks {i}) y} := by
  obtain ⟨y, f, l⟩ := mem_closure_iff_seq_limit.1 m
  obtain ⟨V, v, k⟩ := exists_lies (x, y); rw [lies_prod] at k
  exact (exists_into t v (uncountable (singleton_nonempty i))).imp fun g h => ⟨h.1, lies_moved h k.1,
    mem_closure_of_tendsto (l.const_smul g) (.of_forall fun n => (mem_finite.1 (f n)).imp fun _ => lies_moved h (k.2.apply n))⟩

theorem exists_near (n : I.Nonempty) : ∀ x ∈ all F ⊓ lying F (blocks I), ∀ y ∈ all F ⊓ lying F (blocks I), ∀ ε > 0, ∃ (S : Set Site) (x' y' : F),
    ¬S.Countable ∧ lying F S ≤ all F ⊓ lying F (blocks I) ∧ Lies S (x', y') ∧ ‖x - x'‖ < ε ∧ ‖y - y'‖ < ε := fun x a y b ε p => by
  obtain ⟨i, n⟩ := n
  have key {x} : x ∈ all F ⊓ lying F (blocks I) → ∃ (y : F) (J : Finset Site), Lies (blocks (J ∩ I)) y ∧ ‖x - y‖ < ε := fun ⟨m, T, s, t, l⟩ => by
    obtain ⟨g, f, -, c⟩ := exists_squeeze m t i
    obtain ⟨y, ⟨J, k⟩, d⟩ := Metric.mem_closure_iff.1 (l g f ▸ c) ε p
    exact ⟨y, insert i J, k.mono (union_subset (fun _ m => ⟨Finset.mem_insert_of_mem m.1, s m.2⟩) (by simp +contextual [blocks, n])), by rwa [← dist_eq_norm]⟩
  obtain ⟨x', J, j, c⟩ := key a; obtain ⟨y', K, k, d⟩ := key b
  exact ⟨blocks (↑(insert i (J ∪ K)) ∩ I), x', y', uncountable ⟨i, by simp, n⟩, fun _ l => ⟨mem_all (Lies.mono l fun _ m => m.1), Lies.mono l fun _ m => m.2⟩,
    lies_prod.2 ⟨j.mono (by simp +contextual [blocks]), k.mono (by simp +contextual [blocks])⟩, c, d⟩

theorem fixed_of_central (n : I.Nonempty) (m : x ∈ all F ⊓ lying F (blocks I)) (c : ∀ y ∈ all F ⊓ lying F (blocks I), x * y = y * x) (g : Sym) : g • x = x := by
  have key (y : F) : x * y = y * x := eq_of_forall_dist_le fun ε p => by
    obtain ⟨S, z, _, u, s, o, d, -⟩ := exists_near n x m x m _ (half_pos p)
    obtain ⟨V, v, l⟩ := exists_lies y
    obtain ⟨g, -, k⟩ := exists_move (S := S \ V) (x := (0 : F)) (.of_fixed smul_zero) (fun f => u ((f.union v).mono (by simp))) z
    obtain ⟨θ, w, -, e⟩ := OpField.swaps g ∅ (fun _ => z) countable_empty (by simp)
    obtain ⟨h, f, t⟩ := exists_move (lies_prod.2 ⟨(lies_prod.1 o).1, k.mono sdiff_le⟩) u θ
    rw [Prod.smul_mk, Prod.mk.injEq] at f
    replace e : h • θ * z = g • z * h • θ := by simpa [f] using congrArg (h • ·) (e 0)
    replace w : IsUnit (h • θ) := w.map (MulSemiringAction.toRingHom Sym F h)
    rw [← rank_unit_mul w, mul_sub, ← c _ (s t), e, ← sub_mul, rank_mul_unit w] at d
    grw [dist_eq_norm, show x * y - y * x = (x - g • z) * y - y * (x - g • z) by simp [sub_mul, mul_sub, (k.apart l disjoint_sdiff_self_left).commute.eq],
      norm_sub_le, rank_mul_le_left, rank_mul_le_right, d, add_halves]
  obtain ⟨θ, w, -, e⟩ := OpField.swaps g ∅ (fun _ => x) countable_empty (by simp)
  exact w.mul_right_cancel ((e 0).symm.trans (key θ).symm)

variable (F) in
def BlockUniverse : Type := all F

instance : Ring (BlockUniverse F) := inferInstanceAs (Ring (all F))
instance : MetricSpace (BlockUniverse F) := inferInstanceAs (MetricSpace (all F))

def incl : BlockUniverse F →+* F := (all F).subtype

instance : Norm (BlockUniverse F) := ⟨(‖incl ·‖)⟩

instance : SMul Sym (BlockUniverse F) := ⟨fun g x => ⟨lift g • incl x, map_mem_closure (continuous_const_smul _) x.2 fun _ m =>
  let ⟨J, l⟩ := mem_finite.1 m; mem_finite.2 ⟨J.image g, (l.image _).mono (by simp [blocks])⟩⟩⟩

variable {a b : BlockUniverse F}

theorem eq_iff : a = b ↔ incl a = incl b := Subtype.ext_iff
theorem incl_mem (a : BlockUniverse F) : incl a ∈ all F := a.2
theorem exists_incl (m : x ∈ all F) : ∃ a, incl a = x := ⟨⟨x, m⟩, rfl⟩
@[simp] theorem norm_eq : ‖a‖ = ‖incl a‖ := rfl
@[simp] theorem incl_smul (g : Sym) : incl (g • a) = lift g • incl a := rfl

instance : MulSemiringAction Sym (BlockUniverse F) where
  one_smul := by simp [eq_iff]
  mul_smul := by simp [eq_iff, mul_smul]
  smul_zero := by simp [eq_iff]
  smul_add := by simp [eq_iff]
  smul_one := by simp [eq_iff]
  smul_mul := by simp [eq_iff]

theorem lies_incl : Lies I a ↔ Lies (blocks I) (incl a) := by
  refine ⟨fun ⟨T, s, t, f⟩ => ?_, fun ⟨T, s, t, f⟩ => ⟨(fun s => (split s).1) '' T, image_subset_iff.2 s, t.image _,
    fun g h => eq_iff.2 (f _ fun s m => lift_fixes h s ⟨s, m, rfl⟩)⟩⟩
  obtain ⟨V, v, l⟩ := exists_lies (incl a)
  obtain ⟨g, h, k⟩ := exists_away t v
  exact (l.inter (by simpa only [← incl_smul, f g h] using l.image (lift g))).mono (k.trans fun _ m => s m)

theorem factor_on (n : I.Nonempty) : IsFactor {a : BlockUniverse F | Lies I a} := by
  have h := isFactor (isClosed_closure.inter (isClosed_lying _)) (exists_near (F := F) n)
  have m {a : BlockUniverse F} (l : Lies I a) : incl a ∈ all F ⊓ lying F (blocks I) := ⟨incl_mem a, lies_incl.1 l⟩
  refine ⟨fun x l => ?_, fun f l i r p q => ?_, fun e k f l i j r => ?_⟩
  · obtain ⟨y, ⟨a, b⟩, c⟩ := h.regular _ (m l)
    exact ⟨⟨y, a⟩, lies_incl.2 b, eq_iff.2 c⟩
  · obtain ⟨y, ⟨a, b⟩, c, d, e, f⟩ := h.parts _ (m l) (eq_iff.1 i) r p q
    exact ⟨⟨y, a⟩, lies_incl.2 b, eq_iff.2 c, eq_iff.2 d, eq_iff.2 e, f⟩
  · obtain ⟨x, ⟨a, b⟩, y, ⟨c, d⟩, e, f⟩ := h.alike _ (m k) _ (m l) (eq_iff.1 i) (eq_iff.1 j) r
    exact ⟨⟨x, a⟩, lies_incl.2 b, ⟨y, c⟩, lies_incl.2 d, eq_iff.2 e, eq_iff.2 f⟩

instance : IsUniverse (BlockUniverse F) where
  dist_eq a b := OpField.dist_eq (incl a) (incl b)
  rank_one := by simp
  le_left := by simp [rank_mul_le_left]
  le_right := by simp [rank_mul_le_right]
  additive := by intro e f; simpa [eq_iff] using rank_add
  complete := isClosed_closure.completeSpace_coe
  factor := by simpa [lies_incl, blocks, Nominal.lies] using factor_on (F := F) univ_nonempty
  dense := Metric.dense_iff.2 fun a ε p => by
    obtain ⟨y, m, d⟩ := Metric.mem_closure_iff.1 (incl_mem a) ε p
    obtain ⟨J, l⟩ := mem_finite.1 m
    exact ⟨⟨y, mem_all l⟩, Metric.mem_ball'.2 d, J, J.finite_toSet, lies_incl.2 l⟩
  commute := fun ⟨S, l, k⟩ => eq_iff.2 (Apart.commute ⟨blocks S, lies_incl.1 l, lies_incl.1 k⟩)
  factor_on _ := factor_on
  centre {I} a _ n := by
    have key {I : Set Site} (n : I.Nonempty) (l : Lies I a) (c : ∀ b, Lies I b → a * b = b * a) :=
      fixed_of_central n ⟨incl_mem a, lies_incl.1 l⟩ fun y m => eq_iff.1 (c ⟨y, m.1⟩ (lies_incl.2 m.2))
    exact ⟨fun h b => eq_iff.2 (Apart.of_fixed (z := incl b) (key n h.1 h.2)).commute,
      fun h => ⟨lies_incl.2 (.of_fixed (key univ_nonempty (lies_incl.2 (Nominal.lies _)) fun b _ => h b)), fun b _ => h b⟩⟩
  subspaces {I} a c n h := by
    obtain ⟨i, n⟩ := n
    have dvd {a b : BlockUniverse F} : incl a ∣ incl b → a ∣ b := fun ⟨z, e⟩ => by
      obtain ⟨y, -, r⟩ := (factor_on univ_nonempty).regular a (lies_incl.2 (Nominal.lies _))
      exact ⟨y * b, by simp_all [eq_iff, ← mul_assoc]⟩
    obtain ⟨V, v, l⟩ := exists_lies (incl a)
    obtain ⟨g, f, s⟩ := exists_away c v
    obtain ⟨k, e, o, m⟩ := exists_squeeze (incl_mem a) (v.image (lift g)) i
    obtain ⟨b, q⟩ := exists_incl (closure_mono (by exact fun _ ⟨J, l⟩ => mem_finite.2 ⟨insert i J, l.mono (by simp +contextual [blocks, subset_def, or_imp])⟩) m)
    have p : incl a ∣ lift g • incl a := map_dvd incl (h g f)
    have r : lift g • incl a ∣ incl a := by
      simpa using map_dvd (incl.comp (MulSemiringAction.toRingHom Sym _ g)) (h g⁻¹ fun s m => g.symm_apply_eq.2 (f s m).symm)
    have t {x y : F} (d : x ∣ y) : k • x ∣ k • y := map_dvd (MulSemiringAction.toRingHom Sym F k) d
    replace e := (l.image (lift g)).fixed e
    exact ⟨b, lies_incl.2 (q ▸ (o l).mono (union_subset s (by simp +contextual [blocks, n]))),
      dvd (p.trans (by simpa only [q, e] using t r)), dvd (.trans (by simpa only [q, e] using t p) r)⟩
  swap i j s ε p := by
    obtain ⟨V, v, l⟩ := exists_lies fun a : s => (incl a.1, incl (Equiv.swap i j • a.1))
    obtain ⟨θ, u, o, e⟩ := exists_swap_of_countable (lift (Equiv.swap i j)) (T := V \ blocks {i, j}) (fun a : s => incl a.1) (v.mono sdiff_le)
      fun s m => lift_fixes (I := {i, j}ᶜ) (by grind) s m.2
    obtain ⟨W, w, k⟩ := exists_lies θ
    obtain ⟨g, h⟩ := exists_into v w (uncountable (insert_nonempty i {j}))
    replace o : Lies (blocks {i, j}) (g • θ) := (lies_moved h k o).mono (by grind)
    obtain ⟨b, q⟩ := exists_incl (mem_all (J := {i, j}) (by simpa using o))
    refine ⟨b, ?_, lies_incl.2 (q ▸ o), fun a m => ?_⟩
    · replace u : IsUnit (incl b) := q ▸ u.map (MulSemiringAction.toRingHom Sym F g)
      obtain ⟨y, -, r⟩ := (factor_on univ_nonempty).regular b (lies_incl.2 (Nominal.lies _))
      exact ⟨⟨b, y, eq_iff.2 (u.mul_right_cancel (by simpa [eq_iff] using r)), eq_iff.2 (u.mul_left_cancel (by simpa [eq_iff, mul_assoc] using r))⟩, rfl⟩
    · have f := congrFun (l.fixed h.1) ⟨a, m⟩
      simp only [Pi.smul_apply, Prod.smul_mk, Prod.mk.injEq, incl_smul] at f
      have := congrArg (g • ·) (e ⟨a, m⟩)
      simp only [smul_mul', f] at this; simpa [q, this]

end Blocks

theorem nonempty_universe (K : Type) [Field K] : Nonempty (Universe K) := by
  obtain ⟨F, _, _, ⟨k⟩⟩ : ∃ (F : Type) (_ : OpField F), IsAlgClosed (Scalar F) ∧ Nonempty (K →+* Scalar F) := by
    have := perfect_of_sequences (Example.ofNumbers_surjective (K := AlgebraicClosure K))
    have := (Example.Perfect.closure (F := Example.Matrices (AlgebraicClosure K)) { char := ringChar.charP _ }).perfect
    exact ⟨AlgClosure (Example.Matrices (AlgebraicClosure K)), inferInstance, IsSepClosed.isAlgClosed_of_perfectField _,
      ⟨(AlgClosure.emb _).scalar.comp (Example.ofNumbers.comp (algebraMap K _))⟩⟩
  let _ : Algebra (Scalar F) (Blocks.BlockUniverse F) := RingHom.toAlgebra' (S := Blocks.BlockUniverse F)
    ((algebraMap (Scalar F) F).codRestrict (Blocks.all F) fun _ => Blocks.mem_all (J := ∅) (.of_fixed (by simp)))
    fun c a => Blocks.eq_iff.2 (Algebra.commutes c (Blocks.incl a))
  refine ⟨Blocks.BlockUniverse F, Scalar F, k, fun a => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨c, rfl⟩ g; exact Blocks.eq_iff.2 (smul_scalar _ c)
  · exact (exists_scalar fun g => (Blocks.lies_incl.1 (.of_fixed (S := ∅) h)).fixed (by simp [Blocks.blocks])).imp fun _ => Blocks.eq_iff.2

end GaussianFoundations.Laurent.Companion
