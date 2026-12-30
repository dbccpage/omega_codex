import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSubmodules.RegularExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSubmodules.Fractions

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit tendsto_exc_ultralimit tendsto_dist_ultralimit)

local notation "𝒰" => hyperfilter ℕ

section

variable {K : Lin} [Tensor K] [Complete K] [Products K] {ι : Type} (M : Kron K ι) (d : Op K)

structure Filtered (R : ℕ → Set (Op K)) (δ : ℝ) : Prop where
  mono : Monotone R
  sub (m) : R m ⊆ M.ring
  one : 1 ∈ R 0
  p : M.p ∈ R 0
  q : M.q ∈ R 0
  koszul : d ∈ R 0 ∧ Lies (M.sites ∪ M.spare) d
  letter (i) : M.letter i ∈ R 0
  step {m a b} : a ∈ R m → b ∈ R m → a - b ∈ R (m + 1) ∧ a * b ∈ R (m + 1)
  round {T : Set Site} : T.Countable → Disjoint (M.sites ∪ M.spare) T → ∀ X, ∃ a ∈ off (R 0) T, ∃ Z, (∀ b ∈ off M.ring T, Keeps b Z) ∧ dist Z X ≤ exc (img a X) X + δ

def IsShallow (R : Set (Op K)) (c : ℕ) (ζ : ℝ) (Y : K.Sub Unit) : Prop := ∃ X, Built R c X ∧ dist Y X ≤ ζ

structure Reduces (R : Set (Op K)) (c : ℕ) (η γ ζ δ : ℝ) (U : Set Site) (P : K.Sub Unit) : Prop where
  shadow : ∃ Y, IsShallow R c ζ Y ∧ rise M Y ≤ rise M P + ζ ∧ IsModule M Y ∧ irregularity d ⊥ P ≤ irregularity d ⊥ Y + ζ
  twin : (∀ X, IsModule M X → -γ ≤ rise M X) ∧ rise M ⊤ ≤ γ ∧ rise M P ≤ γ →
    ∃ Y, IsShallow R c ζ Y ∧ rise M Y ≤ rise M P + ζ ∧ ∃ n Z Z' D D', δ ≤ rk Z ∧ Paired M η γ U P Y n Z Z' D D'

variable {M d} {R : ℕ → Set (Op K)} {δ : ℝ}

theorem Filtered.zero (h : Filtered M d R δ) (m) : 0 ∈ R (m + 1) := h.mono (by simp) (sub_self (1 : Op K) ▸ (h.step h.one h.one).1)

end

variable {K : ℕ → Lin} [∀ n, Tensor (K n)] [∀ n, Complete (K n)] [∀ n, Products (K n)] {ι : Type} {N : KroneckerSequence K ι} {d : ∀ n, Op (K n)}
  {R : ∀ n, ℕ → Set (Op (K n))} {S T U : Set Site} {η γ : ℝ} {P : ∀ n, (K n).Sub Unit}

theorem tendsto_rise (N : KroneckerSequence K ι) (X : ∀ n, (K n).Sub Unit) : Tendsto (fun n => rise (N.term n) (X n)) 𝒰 (𝓝 (rise N.lim (ulim 𝒰 X))) := by
  simpa only [rise, KroneckerSequence.lim_p, KroneckerSequence.lim_q, KroneckerSequence.lim_l, img_ultralimitOperator] using
    (tendsto_rk_ultralimit 𝒰 fun n => img (N.term n).q (X n)).sub (N.tendsto.mul (tendsto_rk_ultralimit 𝒰 fun n => img (N.term n).p (X n)))

theorem isModuleOn_ultralimit (c : T.Countable) (d : Disjoint (N.sites ∪ N.spare) T) (h : ∀ n, ∀ a ∈ off (N.term n).ring T, Keeps a (P n)) :
    IsModuleOn N.lim T (ulim 𝒰 P) := ⟨c, d, fun _ m => by
  obtain ⟨x, o, rfl⟩ := KroneckerSequence.exists_ring_off m c (d.mono_left Set.subset_union_left); exact keeps_ultralimitOperator fun n => h n _ (o n)⟩

theorem IsModuleOn.terms {X} (h : IsModuleOn N.lim T X) : ∃ Z : ∀ n, (K n).Sub Unit, (∀ n, IsModuleOn (N.term n) T (Z n)) ∧ ulim 𝒰 Z = X :=
  (Steps.exists_invariant_terms h.countable h.keeps).imp fun _ => .imp_left fun k n =>
    ⟨h.countable, h.disjoint.mono_left (Set.union_subset_union (N.sites_le n) (N.spare_le n)), k n⟩

theorem Paired.terms [Finite ι] {Y m Z Z' D D'} (h : Paired N.lim (η / 2) γ U (ulim 𝒰 P) Y m Z Z' D D') (c : U.Countable) (pos : 0 < η) :
    ∃ X : ∀ n, (K n).Sub Unit, ulim 𝒰 X = Y ∧ ∀ᶠ n : ℕ in 𝒰, ∃ Z Z' D D', 1 / (n + 1 : ℝ) ≤ rk Z ∧ Paired (N.term n) η γ U (P n) (X n) m Z Z' D D' := by
  obtain ⟨⟨T, t, dT, a, a'⟩, o, ⟨V, y, o'⟩, z, e, short, b, b', R, rel⟩ := h
  have sub n := Set.union_subset_union (N.sites_le n) (N.spare_le n)
  have cU := (N.countable.union N.spare_countable).union c; have cV := (N.countable.union N.spare_countable).union y.countable
  obtain ⟨Y, mod, rfl⟩ := y.terms
  obtain ⟨D, f, rfl⟩ := Steps.exists_chain_terms t a
  obtain ⟨D', f', rfl⟩ := Steps.exists_chain_terms t a'
  obtain ⟨Z, Z', spec, rfl, rfl⟩ : ∃ A B : ∀ n, (K n).Sub Unit, (∀ n, On (N.sites ∪ N.spare ∪ U)ᶜ (A n) ∧ On (N.sites ∪ N.spare ∪ V)ᶜ (B n) ∧ rk (B n) = rk (A n)) ∧
      ulim 𝒰 A = Z ∧ ulim 𝒰 B = Z' := by
    obtain ⟨X, _, u, rfl, -⟩ := Steps.exists_spectator_terms cU o o rfl
    obtain ⟨Y, _, v, rfl, -⟩ := Steps.exists_spectator_terms cV o' o' rfl
    choose A la oa ra using fun n => Steps.exists_smaller cU (u n).1 (le_min (rk_nonneg (X n)) (rk_nonneg (Y n))) inf_le_left
    choose B lb ob rb using fun n => Steps.exists_smaller cV (v n).1 (le_min (rk_nonneg (X n)) (rk_nonneg (Y n))) inf_le_right
    have t := (tendsto_rk_ultralimit 𝒰 X).min (tendsto_rk_ultralimit 𝒰 Y)
    rw [e, min_self] at t
    exact ⟨A, B, fun n => ⟨oa n, ob n, (rb n).trans (ra n).symm⟩, eq_of_le_of_rk_le (Maass.ultralimit_mono₄ (.of_forall la)) (Maass.rk_ultralimit_eq (t.congr (ra · |>.symm))).ge,
      eq_of_le_of_rk_le (Maass.ultralimit_mono₄ (.of_forall lb)) (e.trans_le (Maass.rk_ultralimit_eq (t.congr (rb · |>.symm))).ge)⟩
  simp only [← Maass.ultralimit_inf] at b b' rel
  have q := mul_pos pos z
  have size := (tendsto_rk_ultralimit 𝒰 Z).const_mul η
  have small {Q : ∀ n, (K n).Sub Unit} {D : ℕ → ∀ n, (K n).Sub Unit} (f : ∀ n, (N.term n).IsChain T m (D · n))
      (b : ∀ l, (m + 1) * rise N.lim (ulim 𝒰 fun n => Q n ⊓ D l n) ≤ η / 2 * rk (ulim 𝒰 Z)) : ∀ᶠ n in 𝒰, ∀ l, (m + 1) * rise (N.term n) (Q n ⊓ D l n) ≤ η * rk (Z n) :=
    Steps.eventually_steps (m := m) (fun l => (((tendsto_rise N fun n => Q n ⊓ D l n).const_mul (m + 1 : ℝ)).eventually_lt size (by linarith [b l])).mono fun _ => le_of_lt)
      fun l n b h => by rwa [(f n).last b, ← (f n).last le_rfl]
  let Λ : Ultra 𝒰 K (FieldUltraproduct 𝒰 K) := ⟨ulim 𝒰, fun Y => (Maass.exists_ultralimit_eq Y).imp fun _ h => ⟨trivial, h.2⟩, fun _ _ => Maass.ultralimit_inf .., fun _ _ _ => Maass.ultralimit_map₂ ..,
    fun _ _ _ => Maass.ultralimit_comap .., fun _ => tendsto_rk_ultralimit ..⟩
  refine ⟨Y, rfl, ?_⟩
  filter_upwards [tendsto_one_div_add_one_ultrafilter.eventually_lt (tendsto_rk_ultralimit 𝒰 Z) z, small f b, small f' b', size.eventually_const_le (u := 3 * η / 4 * rk (ulim 𝒰 Z)) (by linarith),
    Relates.eventually Λ (b := fun n => (N.term n).letter) (X := fun n l => P n ⊓ Z n ⊓ D l n) (X' := fun n l => Y n ⊓ Z' n ⊓ D' l n)
      (η := η / 2 * rk (ulim 𝒰 Z)) (η' := 3 * η / 4 * rk (ulim 𝒰 Z)) (a := N.lim.letter) (R := R) rel (fun _ => graph_ultralimitOperator _)
      (fun n _ _ l => inf_le_inf_left _ ((f n).mono l))
      (fun n _ _ l => inf_le_inf_left _ ((f' n).mono l)) (by linarith)] with n thick x x' big ⟨R, r⟩
  exact ⟨Z n, Z' n, _, _, thick.le, ⟨T, t, dT.mono_left (sub n), f n, f' n⟩, On.mono (spec n).1 (by grw [sub n]), ⟨V, mod n, On.mono (spec n).2.1 (by grw [sub n])⟩,
    pos_of_mul_pos_right (by linarith) pos.le, (spec n).2.2, by linarith, x, x', R, r.low, r.high, r.total.trans big, r.onto.trans big, r.injective.trans big,
    r.single.trans big, fun i => (r.commutes i).imp fun _ => .imp_left big.trans'⟩

variable (h : ∀ n, Filtered (N.term n) (d n) (R n) (1 / (n + 1)))

def lowRing : Subring (Op (FieldUltraproduct 𝒰 K)) :=
  have step {a b} : (∃ m x, (∀ n, x n ∈ R n m) ∧ ultralimitOperator x = a) → (∃ m x, (∀ n, x n ∈ R n m) ∧ ultralimitOperator x = b) →
      (∃ m x, (∀ n, x n ∈ R n m) ∧ ultralimitOperator x = a - b) ∧ ∃ m x, (∀ n, x n ∈ R n m) ∧ ultralimitOperator x = a * b := by
    rintro ⟨m, x, a, rfl⟩ ⟨l, y, b, rfl⟩
    have s n := (h n).step ((h n).mono (le_max_left m l) (a n)) ((h n).mono (le_max_right m l) (b n))
    exact ⟨⟨_, x - y, (s · |>.1), map_sub ..⟩, _, x * y, (s · |>.2), map_mul ..⟩
  have zero : ∃ m x, (∀ n, x n ∈ R n m) ∧ ultralimitOperator x = 0 := ⟨1, 0, (h · |>.zero 0), map_zero _⟩
  { carrier := {a | ∃ (m : ℕ) (x : ∀ n, Op (K n)), (∀ n, x n ∈ R n m) ∧ ultralimitOperator x = a}
    one_mem' := ⟨0, 1, (h · |>.one), map_one _⟩
    zero_mem' := zero
    mul_mem' a b := (step a b).2
    neg_mem' a := by simpa using (step zero a).1
    add_mem' a b := by simpa using (step a (step zero b).1).1 }

theorem ultralimitOperator_mem_lowRing {x : ∀ n, Op (K n)} {m} (a : ∀ n, x n ∈ R n m) : ultralimitOperator x ∈ lowRing h := ⟨m, x, a, rfl⟩

theorem built_terms {c X} (b : Built (lowRing h) c X) : ∃ Y : ∀ n, (K n).Sub Unit, ulim 𝒰 Y = X ∧ ∀ᶠ n in 𝒰, Built (R n n) c (Y n) := by
  obtain ⟨a, mem, rfl⟩ := b
  choose m x mem eq using mem
  obtain rfl : (fun w i => ultralimitOperator (x w i)) = a := funext₂ eq
  refine ⟨_, (formula_ultralimitOperator c fun n w i => x w i n).symm, Eventually.filter_mono Nat.hyperfilter_le_atTop ?_⟩
  clear eq
  induction c generalizing m x with
  | zero => exact (eventually_ge_atTop 1).mono fun n l => .top ((h n).mono l ((h n).zero 0)) ((h n).mono n.zero_le (h n).one)
  | succ c ih =>
    filter_upwards [eventually_all.2 fun l => eventually_ge_atTop (m [] l), eventually_all.2 fun l => ih _ (fun w => x (l :: w)) fun w => mem (l :: w)] with n a b
    replace a l := (h n).mono (a l) (mem [] l n)
    exact .step (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)

theorem eventually_reduces (k₀ : Lin) [Ranked k₀] [RamanujanBound.IsHard k₀] (ι : Type) [Fintype ι] (pos : 0 < η) : ∃ γ > 0, ∀ ζ > 0, ∃ c,
    ∀ {K : ℕ → Lin} [∀ n, Tensor (K n)] [∀ n, Complete (K n)] [∀ n, Products (K n)] {N : KroneckerSequence K ι} {d : ∀ n, Op (K n)} {R : ∀ n, ℕ → Set (Op (K n))}
      (h : ∀ n, Filtered (N.term n) (d n) (R n) (1 / (n + 1)))
      {k : Lin} [Tensor k] [Complete k] [Products k] (_ : Emb k₀ k) {e : SitedFieldEmbedding k (FieldUltraproduct 𝒰 K)}, AlgClosedIn e.range ⊤ → (∀ a ∈ lowRing h, e.range a.graph) →
      (∀ a : Op k, Lies N.sitesᶜ a → up e a ∈ fractions (lowRing h)) → ∀ {U : ℕ → Set Site} {P : ∀ n, (K n).Sub Unit}, (∀ n, Disjoint (N.sites ∪ N.spare) (U n)) →
      (∀ n, IsModuleOn (N.term n) (U n) (P n)) → ∀ᶠ n in 𝒰, Reduces (N.term n) (d n) (R n n) c η γ ζ (1 / (n + 1)) (U n) (P n) := by
  obtain ⟨γ, γ0, H⟩ := exists_paired_shallow_submodule k₀ ι (half_pos pos)
  refine ⟨γ, γ0, fun ζ ζ0 => ?_⟩
  have p : 0 < ζ / 3 := by positivity
  obtain ⟨c, twins⟩ := H _ p
  obtain ⟨c', shadows⟩ := exists_shallow ι p
  refine ⟨max c c', fun {K} _ _ _ N d R h k _ _ _ hard e alg low frac U P far mod => ?_⟩
  have lift {x : ∀ n, Op (K n)} (m : ∀ n, x n ∈ R n 0) : ∃ a ∈ (N.lim.ring ⊓ fractions (lowRing h)).comap (up e).toRingHom, up e a = ultralimitOperator x :=
    ((range_graph_iff e).1 (low _ (ultralimitOperator_mem_lowRing h m))).imp fun a (q : up e a = ultralimitOperator x) =>
      ⟨show up e a ∈ N.lim.ring ⊓ _ from q ▸ ⟨KroneckerSequence.mem_ring.2 ⟨x, fun n => (h n).sub _ (m n), rfl⟩, isFrac_of_mem (ultralimitOperator_mem_lowRing h m)⟩, q⟩
  obtain ⟨a, ma, (ea : _ = N.lim.p)⟩ := lift (h · |>.p)
  obtain ⟨b, mb, (eb : _ = N.lim.q)⟩ := lift (h · |>.q)
  obtain ⟨δ, md, ed⟩ := lift (h · |>.koszul.1)
  choose x mx (ex : ∀ i, up e (x i) = N.lim.letter i) using fun i => lift (h · |>.letter i)
  let M : Kron k ι :=
    { sites := N.sites, countable := N.countable, ring := (N.lim.ring ⊓ fractions (lowRing h)).comap (up e).toRingHom
      mem_of_lies l := ⟨N.lim.mem_of_lies ((up e).lies_iff.2 l), frac _ l⟩
      spare := N.spare, spare_countable := N.spare_countable, disjoint := N.disjoint, letter := x, letter_mem := mx, p := a, q := b, l := N.l, l_mem := N.lim.l_mem
      letter_lies i := (up e).lies_iff.1 (ex i ▸ N.lim.letter_lies i)
      p_mem := ⟨ma, (up e).lies_iff.1 (ea ▸ N.lim.p_mem.2)⟩, q_mem := ⟨mb, (up e).lies_iff.1 (eb ▸ N.lim.q_mem.2)⟩
      p_idem := (up e).injective (by rw [map_mul, ea, N.lim.p_idem]), q_idem := (up e).injective (by rw [map_mul, eb, N.lim.q_idem]) }
  have dec : Decides M e N.lim := ⟨rfl, rfl, (ex · |>.symm), ea.symm, eb.symm, rfl, (·.1), fun {T X} t dT keeps => by
    obtain ⟨X, -, rfl⟩ := Maass.exists_ultralimit_eq X
    choose a m Z z near using fun n => (h n).round t (dT.mono_left (Set.union_subset_union (N.sites_le n) (N.spare_le n))) (X n)
    obtain ⟨b, mem, q⟩ := lift (m · |>.1)
    have zero := excess_eq_zero₂.2 (keeps b ⟨mem, (up e).lies_iff.1 (q ▸ lies_ultralimitOperator (m · |>.2))⟩)
    rw [q, img_ultralimitOperator] at zero
    exact dist_le_zero.1 ((le_of_tendsto_of_tendsto' (tendsto_dist_ultralimit 𝒰 _ _) ((tendsto_exc_ultralimit 𝒰 _ _).add tendsto_one_div_add_one_ultrafilter) near).trans
      (by rw [zero, add_zero])) ▸ (isModuleOn_ultralimit t dT z).keeps⟩
  have lim := isModuleOn_ultralimit (N := N) (P := P) (Set.countable_iUnion (mod · |>.countable)) (Set.disjoint_iUnion_right.2 far)
    fun n a m => (mod n).keeps a ⟨m.1, m.2.mono (Set.compl_subset_compl.2 (Set.subset_iUnion U n))⟩
  have late {l Y} {X : ∀ n, (K n).Sub Unit} (le : l ≤ max c c') (q : ulim 𝒰 X = e Y) (s : M.Shallow l (ζ / 3) Y) (r : rise N.lim (e Y) ≤ rise N.lim (ulim 𝒰 P) + ζ / 3) :
      ∀ᶠ n in 𝒰, IsShallow (R n n) (max c c') ζ (X n) ∧ rise (N.term n) (X n) ≤ rise (N.term n) (P n) + ζ := by
    obtain ⟨Z, z, near⟩ := s
    obtain ⟨W, w, near'⟩ := built_of_fractions (R := lowRing h) ((z.deeper (zero_mem _) (one_mem _) le).map e.toHom fun _ m => m.2) p
    obtain ⟨W, rfl, built⟩ := built_terms h w
    filter_upwards [built, (tendsto_dist_ultralimit 𝒰 X W).eventually_le_const (u := ζ) (by grw [q, dist_triangle _ (e Z), Emb.dist_eq]; linarith),
      (tendsto_rise N X).eventually_lt ((tendsto_rise N P).add_const ζ) (by rw [q]; linarith)] with n a b c using ⟨⟨_, a, b⟩, c.le⟩
  refine (Eventually.and ?_ (Ultrafilter.eventually_imp.2 fun good => ?_)).mono fun _ h => ⟨h.1, h.2⟩
  · obtain ⟨Y, y, s, r, irr⟩ := shadows (j := e) (M := M) ⟨_, lim.countable, dec.of_isModuleOn lim⟩
    obtain ⟨V, y⟩ := dec.isModule y
    obtain ⟨X, x, q⟩ := y.terms
    replace irr := irr δ md ((up e).lies_iff.1 (ed ▸ lies_ultralimitOperator fun n => (h n).koszul.2.mono (Set.union_subset_union (N.sites_le n) (N.spare_le n))))
    rw [← irregularity_map e.toEmb, Lax.map_bot, ← q, show δ.map _ = _ from ed, ed] at irr
    have t (X : ∀ n, (K n).Sub Unit) : Tendsto (fun n => irregularity (d n) ⊥ (X n)) 𝒰 (𝓝 (irregularity (ultralimitOperator d) ⊥ (ulim 𝒰 X))) := by
      simpa only [irregularity, excess_bot₂, rk_bot, sub_zero, img_ultralimitOperator] using (tendsto_rk_ultralimit 𝒰 X).sub ((tendsto_rk_ultralimit 𝒰 fun n => img (d n) (X n)).const_mul 2)
    filter_upwards [late le_sup_right q s (by rwa [← dec.tilt, ← dec.tilt, tilt_eq_rise]), (t P).eventually_lt ((t X).add_const ζ) (by linarith)] with n a b
    exact ⟨X n, a.1, a.2, ⟨V, x n⟩, b.le⟩
  obtain ⟨Y, s, r, m, _, _, _, _, pair⟩ := twins hard alg dec (fun X ⟨T, x⟩ => by
    obtain ⟨X, y, rfl⟩ := x.terms; exact ge_of_tendsto (tendsto_rise N X) (good.mono fun n g => g.1 _ ⟨T, y n⟩))
    (by simpa using le_of_tendsto (tendsto_rise N fun _ => ⊤) (good.mono fun _ g => g.2.1)) lim (le_of_tendsto (tendsto_rise N P) (good.mono fun _ g => g.2.2))
  obtain ⟨X, q, pair⟩ := pair.terms lim.countable pos
  filter_upwards [late le_sup_left q s r, pair] with n a ⟨Z, Z', D, D', thick, b⟩
  exact ⟨X n, a.1, a.2, m, Z, Z', D, D', thick, { b with left := On.mono b.left (by grw [← Set.subset_iUnion U n]) }⟩

end FormsAsCovers.Summit.Closed
