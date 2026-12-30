import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.MeanLength
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Metric
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology Finset

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ : Type} [Finite ι] [Finite κ] {w : Weight P} {Λ c c' ε : ℝ}

theorem exists_move_off {S T : Set Site} (s : S.Countable) (t : T.Countable) (d : S ⊆ Tᶜ) (Y : K.Mod ι) : ∃ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) ∧ Lies Tᶜ (move g Y) := by
  obtain ⟨U, u, y⟩ := exists_lies Y
  exact (exists_perm_disjoint s u t (Set.subset_compl_iff_disjoint_left.1 d)).imp fun g h => ⟨h.1, Lies.compl (Lies.image y g) h.2⟩

theorem len_cut_le (X Y J : K.Mod ι) (b : Y ≲ X) (c : X ≲ J) : len (Y ⊓ J) X + len Y J ≤ len Y X + len X J := by
  have h := len_inf_eq Y J X
  rw [inf_comm J, len_inf_eq Y X J] at h
  linarith [len_mono_left (inf_le_right : Y ⊓ X ≤ X) J]

theorem len_parts_le (F : K.Mod ι) {U V : K.Mod ι} (v : U ≲ V) : len (U ⊓ F) (V ⊓ F) + len (U ⊔ F) (V ⊔ F) ≤ len U V := by
  rw [len_inf_of_le inf_le_right, len_sup_of_le le_sup_right, len_eq_of_le_left (inf_le_left : U ⊓ F ≤ U) V, add_comm]
  gcongr ?_ + _; exact len_mono_right U (by order)

variable (K) in
structure LimitClosedClass extends Class (Data.lin K) where
  closed {ι : Type} [Finite ι] : IsClosed {U : K.Mod ι | Mem U}
  mem_move {ι : Type} [Finite ι] {U : K.Mod ι} (g) : Mem U → Mem (move g U)
  mem_twist {ι : Type} [Finite ι] {U : K.Mod ι} (t) : Mem U → Mem (twist t U)

namespace LimitClosedClass

def ofClass (C : Class (Data.lin K)) (m : ∀ {ι : Type} [Finite ι] {U : K.Mod ι} (g), C U → C (move g U))
    (t : ∀ {ι : Type} [Finite ι] {U : K.Mod ι} (t), C U → C (twist t U)) : LimitClosedClass K where
  Mem U := U ∈ closure {U | C U}
  top := subset_closure C.top
  inf h k := map_mem_closure₂ continuous_inf h k fun _ h _ k => C.inf h k
  map h := map_mem_closure (continuous_mod_map _) h fun _ h => C.map h
  comap h := map_mem_closure (continuous_mod_comap _) h fun _ h => C.comap h
  closed := isClosed_closure
  mem_move g h := map_mem_closure (continuous_move g) h fun _ => m g
  mem_twist s h := map_mem_closure (continuous_twist continuous_const continuous_id) h fun _ => t s

variable (𝓡 : LimitClosedClass K)

def Far (Λ c : ℝ) (V : K.Mod ι) : Prop := ∀ U, 𝓡.Mem U → U ≲ V → V ≲ U → c ≤ len U V + Λ * len V U

variable {𝓡} (l : 0 ≤ Λ)
include l

theorem Far.of_op {f : K.Mod ι → K.Mod κ} {V} (h : 𝓡.Far Λ c (f V)) (m : ∀ U, 𝓡.Mem U → 𝓡.Mem (f U))
    (k : ∀ U V, U ≲ V → f U ≲ f V ∧ len (f U) (f V) ≤ len U V) : 𝓡.Far Λ c V := fun U r a b =>
  (h _ (m U r) (k _ _ a).1 (k _ _ b).1).trans (by grw [(k _ _ a).2, (k _ _ b).2])

theorem Far.prod {V : K.Mod ι} {V' : K.Mod κ} (h : 𝓡.Far Λ c V) (h' : 𝓡.Far Λ c' V') : 𝓡.Far Λ (c + c') (V.prod V') := fun U r a b => by
  have k {U V : K.Mod (ι ⊕ κ)} (v : U ≲ V) : len (U.comap .inl) (V.comap .inl) + len (U.map .snd) (V.map .snd) ≤ len U V := by
    have : Lin.Sub.map .inl ⊤ = (ker .snd : K.Mod (ι ⊕ κ)) := by ext x; simpa [funext_iff, eq_comm] using fun _ => ⟨_, fun _ => rfl⟩
    rw [len_comap_comap _ _ _ (v.comap _), len_map_map _ _ _ (v.map _), this, inf_comm]
    have := len_parts_le (ker .snd) v
    rwa [len_inf_of_le inf_le_right, len_sup_of_le le_sup_right] at this
  have h := h _ (𝓡.comap (f := .inl) r) (by simpa using a.comap .inl) (by simpa using b.comap .inl)
  have h' := h' _ (𝓡.map (f := .snd) r) (by simpa using a.map .snd) (by simpa using b.map .snd)
  have a := k a
  have b := k b
  simp at a b
  nlinarith

theorem Far.reindex {V : K.Mod ι} (e : ι ≃ κ) (h : 𝓡.Far Λ c (V.reindex e)) : 𝓡.Far Λ c V :=
  .of_op (f := (·.reindex e)) l h (fun _ => 𝓡.reindex) fun _ _ v => ⟨v.reindex e, (len_reindex e _ _ v).le⟩

theorem Far.pow {X : K.Mod Unit} (h : 𝓡.Far Λ c X) (ι : Type) [Finite ι] : 𝓡.Far Λ (Nat.card ι * c) (X.pow ι) := by
  refine .reindex l (Finite.equivFin ι) ?_
  suffices ∀ n : ℕ, 𝓡.Far Λ (n * c) (X.pow (Fin n)) by simpa using this _
  intro n
  induction n with
  | zero => exact fun _ _ _ _ => by simpa using add_nonneg (len_nonneg ..) (mul_nonneg l (len_nonneg ..))
  | succ n ih =>
    refine .reindex l ((finSuccEquiv n).trans (Equiv.optionEquivSumPUnit.{0} _)) ?_
    convert ih.prod l h using 1
    · push_cast; ring
    · ext; simp [Lin.Sub.mem_pow, Fin.forall_fin_succ, and_comm, Unique.forall_iff (α := Unit)]

theorem Far.shift {F D : K.Sub ι} {U V : K.Mod ι} (h : 𝓡.Far Λ c (U ⊔ V)) (f : 𝓡.Mem (sub F)) (d : 𝓡.Mem (sub D)) (e : F ⊓ D = ⊥) (u : U ≤ sub F)
    (v : V ≤ sub D) (t) : 𝓡.Far Λ c (U ⊔ twist t V) := by
  refine .of_op (f := fun U => U ⊓ sub F ⊔ twist (-t) ((U ⊔ sub F) ⊓ sub D)) l ?_
    (fun U r => 𝓡.sup (𝓡.inf r f) (𝓡.mem_twist _ (𝓡.inf (𝓡.sup r f) d))) fun U V v => ?_
  · have e : sub F ⊓ sub D = ⊥ := by rw [← Hom.map_inf, e, Lax.map_bot]
    have v := (twist_le_sub (t := t)).2 v
    rwa [sup_inf_assoc_of_le _ u, show twist t V ⊓ sub F = ⊥ by order, sup_right_comm U _ (sub F), sup_of_le_right u, sup_comm (sub F),
      sup_inf_assoc_of_le _ v, e, sup_bot_eq, sup_bot_eq, twist_twist, neg_add_cancel, twist_zero]
  have a := v.inf_inf (.refl (sub F))
  have b := v.sup_sup (.refl (sub F))
  have c := b.inf_inf (.refl (sub D))
  refine ⟨a.sup_sup (by simpa only [twist_within_iff, within_twist_iff]), ?_⟩
  grw [len_sup_sup _ _ _ _ a (by simpa only [twist_within_iff, within_twist_iff]), len_twist _ _ _ c, len_inf_right _ _ _ b, len_parts_le _ v]

omit l in
theorem Far.of_tendsto {β : Type*} {F : Filter β} [F.NeBot] {U : β → K.Mod ι} {V} (t : Tendsto U F (𝓝 V)) (h : ∀ᶠ n in F, 𝓡.Far Λ c (U n)) : 𝓡.Far Λ c V :=
  fun _ r a b => ge_of_tendsto ((tendsto_const_nhds.len t a).add ((t.len tendsto_const_nhds b).const_mul Λ)) <|
    (h.and (t.eventually (eventually_within V))).mono fun _ h => h.1 _ r (a.trans h.2.2) (h.2.1.trans b)

variable (𝓡) in
structure Stairs (T : Set Site) (B : K.Mod κ) : Prop where
  lies : Lies T B
  le : B ≤ ball 0
  ge : ball 0 ≲ B
  mem {Y : K.Mod Unit} : Lies Tᶜ Y → 𝓡.Mem Y → 𝓡.Mem (Y • B)
  far {Λ c : ℝ} {X : K.Mod Unit} : 0 ≤ Λ → Lies Tᶜ X → 𝓡.Far Λ c X → 𝓡.Far Λ (Nat.card κ * c) (X • B)

theorem Stairs.len_le {T} {B J : K.Mod κ} {X Y : K.Mod Unit} (s : 𝓡.Stairs T B) (h : 𝓡.Far Λ (len Y X + Λ * len X Y - ε) X) (r : 𝓡.Mem Y) (j : 𝓡.Mem J)
    (x : Lies Tᶜ X) (y : Lies Tᶜ Y) (a : X ≲ Y) (b : Y ≲ X) (v : X • B ≲ J) : len (Y • B) J ≤ (1 + Λ) * len (X • B) J + Nat.card κ * ε := by
  have o := s.lies
  have a' : X • B ≲ Y • B := a.smul .rfl
  have b' : Y • B ≲ X • B := b.smul .rfl
  have f : frk B = Nat.card κ := by simp [fibreRank_eq₂ B s.le.within, show span B = ⊤ by simpa using s.ge.span_le]
  have h := s.far l x h _ (𝓡.inf (s.mem y r) j) (by within) (by within)
  have c := len_cut_le _ _ _ b' v
  have d := len_inf_le (X • B) (Y • B) J
  rw [len_smul_left Y X B, f] at c
  rw [len_smul_left X Y B, f] at d
  nlinarith

variable (𝓡) in
def Sees (T : Set Site) (w : Weight P) (N : K.Mod Unit) (Z : P → K.Mod Unit) : Prop :=
  ∀ η > 0, ∃ (P' κ : Type) (_ : Finite κ) (v : Weight P') (J : P' → K.Mod κ) (B : _), 𝓡.Stairs T B ∧ (∀ z, 𝓡.Mem (J z)) ∧ N • B ≲ᵤ J ∧
    ∀ Y ≤ N, Lies Tᶜ Y → |v.lenShare J (Y • B) - w.lenShare Z Y| ≤ η

theorem Sees.exists_mem_len_le {N X : K.Mod Unit} {Z T} (h : 𝓡.Sees T w N Z) (n : 𝓡.Mem N) (t : T.Countable) (o : Lies Tᶜ N) (x : Lies Tᶜ X) (i : X ≤ N) (v : N ≲ X)
    (e : 0 < ε) : ∃ Y, 𝓡.Mem Y ∧ Lies Tᶜ Y ∧ Y ≤ N ∧ N ≲ Y ∧ len Y X + Λ * len X Y ≤ len N X + ε ∧ w.lenShare Z Y ≤ (1 + Λ) * w.lenShare Z X + ε := by
  obtain ⟨ζ, z, sum⟩ : ∃ ζ > 0, ε = ζ * (Λ + 3) := ⟨ε / (Λ + 3), by positivity, by field_simp⟩
  obtain ⟨P', κ, _, m, J, B, s, j, b, h⟩ := h ζ z
  obtain ⟨δ, small, d⟩ := ((((continuous_const_mul (m.mass * Nat.card κ)).tendsto' 0 0 (by simp)).eventually_le_const z |>.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT e)).exists
  obtain ⟨Y, r, y, top, bot, best⟩ : ∃ Y, 𝓡.Mem Y ∧ Lies Tᶜ Y ∧ Y ≤ N ∧ N ≲ Y ∧ 𝓡.Far Λ (len Y X + Λ * len X Y - δ) X := by
    let f (Y : {Y // 𝓡.Mem Y ∧ Y ≲ X ∧ X ≲ Y}) := len Y.1 X + Λ * len X Y.1
    have : Nonempty {Y // 𝓡.Mem Y ∧ Y ≲ X ∧ X ≲ Y} := ⟨N, n, v, i.within⟩
    have bdd : BddBelow (Set.range f) := ⟨0, Set.forall_mem_range.2 fun Y => add_nonneg (len_nonneg ..) (mul_nonneg l (len_nonneg ..))⟩
    obtain ⟨⟨Y, r, a, b⟩, best⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ Y, f Y) d.1)
    obtain ⟨S, off, s, x⟩ := Lies.exists_countable x
    obtain ⟨g, fix, y⟩ := exists_move_off s t off Y
    have x := Lies.fixed x fix
    have a : move g Y ≲ X := x ▸ a.move g
    have b : X ≲ move g Y := x ▸ b.move g
    refine ⟨move g Y ⊓ N, 𝓡.inf (𝓡.mem_move g r) n, by sites, inf_le_right, by within, fun U r a' b' => le_trans ?_ (ciInf_le bdd ⟨U, r, a', b'⟩)⟩
    rw [sub_le_iff_le_add]; refine le_trans ?_ best.le
    simp only [f, len_inf_of_le i]
    rw [← len_move g Y X, ← len_move g X Y, x]
    gcongr ?_ + _; exact len_mono_left inf_le_left X
  have c : m.lenShare J (Y • B) ≤ m fun z => (1 + Λ) * len (X • B) (J z) + Nat.card κ * δ := by
    have o := s.lies
    have a : X • B ≲ᵤ J := b.of_within (smul_le_left i).within
    have := bdd_len _ _ a
    exact m.mono (fun z => s.len_le l best r (j z) x y (by within) (by within) (a.within z)) (bdd_len _ _ (b.of_within (smul_le_left top).within))
  rw [m.map_add, m.const_mul, m.const, ← m.lenShare_def] at c
  exact ⟨Y, r, y, top, bot, by nlinarith [best N n v i.within, len_of_le i, d.2], by nlinarith [neg_le_of_abs_le (h Y top y), le_of_abs_le (h X i x)]⟩

end LimitClosedClass
end RankTwoForms.Integers.Frames
