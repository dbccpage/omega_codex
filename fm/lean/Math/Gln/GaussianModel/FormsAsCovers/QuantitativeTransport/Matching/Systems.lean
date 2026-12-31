import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Span
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.Join

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Laurent.Converse Lin.Sub
open Grand.Transport (tuples rel_tuples)
open scoped Pointwise

variable {F K ι κ : Type} [OpField F] [OpField K] [Finite ι] [Finite κ]

theorem linear_times (f : (ι → K) →ₗ[Kᵐᵒᵖ] κ → K) {S : Set (ι → K)} {x z : ι → K} {Y : (lin K).Sub κ} (h : ∀ u ∈ S, f (u * x) ∈ Y)
    (m : z ∈ times S (line x)) : f z ∈ Y :=
  ((times_line_le (Y := ⟨_, _, fg_inf_comap (fg_mod (⊤ : (lin K).Sub ι)) (fg_mod Y) f, rfl⟩)).2 (fun u k => ⟨trivial, h u k⟩) m).2

variable (F K) in
structure Stage where
  (n z J : ℕ)
  p : Fin n → F →+* K
  (x y γ : K)
  commute : Commute x y
  off (v f) : Commute (p v f) x ∧ Commute (p v f) y ∧ Commute (p v f) γ
  κ : Type
  [fintype : Fintype κ]
  t : κ → F × K
  i : κ → ℕ
  le (a) : i a ≤ J
  coeff : κ → K

attribute [instance] Stage.fintype

namespace Stage
variable (A : Stage F K) (Λ : K) (U : Set (F × K)) (V : Set F) (d : ℕ)

abbrev Cell := Fin A.n × (Fin 1 → Fin A.z)

def val (s : F × ℕ) (v : A.Cell) : K := A.p v.1 s.1 * ((v.2 0).1 ^ s.2 : ℕ)

def op (s : (F × K) × ℕ) : K := s.1.2 * ((Λ * A.x) ^ s.2 * A.y ^ (d - s.2))

def vec (s : (F × K) × ℕ) : A.Cell ⊕ Unit → K := Sum.elim (A.val (s.1.1, s.2)) fun _ => A.op Λ d s

abbrev vals := A.val '' V ×ˢ Set.Iic d

abbrev sys := A.vec Λ d '' U ×ˢ Set.Iic d

def code := times (A.vals V d) (line fun _ => A.γ)

def rel := times (A.sys Λ U d) (line fun _ => A.γ)

def pair (t : F × K) : Fin A.n ⊕ Unit → K := Sum.elim (A.p · t.1) fun _ => t.2

def slack : (lin K).Sub Unit := (times (A.pair '' U) (line 1)).relImage ⊥

def σ : K := ∑ a, A.op 1 A.J (A.t a, A.i a) * (A.γ * A.coeff a)

def base (v : A.Cell ⊕ Unit) : K := ∑ a, A.vec Λ A.J (A.t a, A.i a) v * (A.γ * (Λ ^ (A.J - A.i a) * A.coeff a))

def words (g : K) : (lin K).Sub (Bool × A.Cell) :=
  times ((· ∘ Prod.snd) '' A.vals V d) (line fun q => A.base Λ (.inl q.2) * cond q.1 g 1)

def terms (C : Subring K) : Submonoid (F × K) := (⨅ v, C.comap (A.p v)).toSubmonoid.prod C.toSubmonoid

def plain : Submonoid (F × K) := (⊤ : Submonoid F).prod (.centralizer {A.x, A.y})

structure In (C : Subring K) : Prop where
  x : A.x ∈ C
  y : A.y ∈ C
  γ : A.γ ∈ C
  coeff (a) : A.coeff a ∈ C
  t (a) : A.t a ∈ A.terms C

variable {A Λ U V d} {C : Subring K} {t t' : F × K} {U' : Set (F × K)} {V' : Set F} {d' i i' : ℕ} {g : K}

theorem mem_terms : t ∈ A.terms C ↔ (∀ v, A.p v t.1 ∈ C) ∧ t.2 ∈ C := and_congr_left' Subring.mem_iInf

theorem mem_plain : t ∈ A.plain ↔ Commute A.x t.2 ∧ Commute A.y t.2 := by simp [plain, Submonoid.mem_prod, Submonoid.mem_centralizer_iff, commute_iff_eq]

theorem mem_centralizer_singleton_iff_commute {z : K} : z ∈ Subring.centralizer {Λ} ↔ Commute Λ z := by simp [Subring.mem_centralizer_iff, commute_iff_eq]

theorem val_mul (f f') : A.val (f, i) * A.val (f', i') = A.val (f * f', i + i') := funext fun v => by
  simp only [Pi.mul_apply, val, map_mul, pow_add, Nat.cast_mul]; exact (Nat.cast_commute ..).mul_mul_mul_comm ..

@[simp] theorem val_one : A.val (1, 0) = 1 := funext (by simp [val])

theorem vals_mul : A.vals V d * A.vals V' d' ⊆ A.vals (V * V') (d + d') := by
  rintro _ ⟨_, ⟨s, m, rfl⟩, _, ⟨s', k, rfl⟩, rfl⟩
  exact ⟨(s.1 * s'.1, s.2 + s'.2), ⟨Set.mul_mem_mul m.1 k.1, Nat.add_le_add m.2 k.2⟩, (val_mul ..).symm⟩

theorem one_mem_vals (h : 1 ∈ V) : 1 ∈ A.vals V d := ⟨(1, 0), ⟨h, d.zero_le⟩, val_one⟩

theorem code_mono (h : V ⊆ V') (l : d ≤ d') : A.code V d ≤ A.code V' d' := by unfold code vals; gcongr

theorem rel_mono (h : U ⊆ U') : A.rel Λ U d ≤ A.rel Λ U' d := by unfold rel sys; gcongr

theorem times_words : times ((· ∘ Prod.snd) '' A.vals V d) (A.words Λ V' d' g) ≤ A.words Λ (V * V') (d + d') g := times_times.trans <| by
  refine times_mono ?_ le_rfl
  rintro _ ⟨_, ⟨s, m, rfl⟩, _, ⟨s', k, rfl⟩, rfl⟩
  exact ⟨_, vals_mul (Set.mul_mem_mul m k), rfl⟩

theorem dvd_val {z : K} (h : A.γ ∣ z) (s v) : A.γ ∣ A.val s v * z := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨_, ((A.off ..).2.2.mul_left (Nat.cast_commute ..)).left_comm z⟩

theorem code_le : A.code V d ≤ (line fun _ : Unit => A.γ).pow _ :=
  times_line_le.2 (Set.forall_mem_image.2 fun _ _ => mem_pow_line.2 (dvd_val dvd_rfl _))

theorem words_le : A.words Λ V d g ≤ (line fun _ : Unit => A.γ).pow _ := times_line_le.2 <| Set.forall_mem_image.2 <| Set.forall_mem_image.2 fun _ _ =>
  mem_pow_line.2 fun _ => dvd_val ((Finset.dvd_sum fun _ _ => dvd_val (dvd_mul_right ..) ..).mul_right _) ..

theorem fst_times (w) : (times (A.sys Λ U d) (line w)).map .fst = times (A.vals (Prod.fst '' U) d) (line (w ∘ .inl)) := by
  refine (map_times Sum.inl).trans ?_
  rw [map_line]; congr 1; ext; simp [vec]; grind

theorem fst_rel : (A.rel Λ U d).map .fst = A.code (Prod.fst '' U) d := fst_times _

theorem base_mem : A.base Λ ∈ A.rel Λ (.range A.t) A.J := by
  convert sum_mem (t := Finset.univ) fun a _ => Converse.mul_mem (X := A.rel Λ (.range A.t) A.J)
    (mem_times ⟨(A.t a, A.i a), ⟨⟨a, rfl⟩, A.le a⟩, rfl⟩ self_mem_line) (Λ ^ (A.J - A.i a) * A.coeff a) using 1
  ext; simp [base, mul_assoc]

theorem base_inr (h : A.In (.centralizer {Λ})) (u) : A.base Λ (.inr u) = A.σ * Λ ^ A.J := by
  rw [σ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (A.le a)
  simp only [vec, op, Sum.elim_inr, e, Nat.add_sub_cancel_left, (mem_centralizer_singleton_iff_commute.1 h.x).mul_pow, mul_assoc, one_mul, pow_add]
  rw [((mem_centralizer_singleton_iff_commute.1 h.x).pow_pow _ _).left_comm, ((mem_centralizer_singleton_iff_commute.1 h.y).pow_pow _ _).left_comm, ((mem_centralizer_singleton_iff_commute.1 h.γ).pow_left _).left_comm,
    ((mem_centralizer_singleton_iff_commute.1 (h.coeff a)).pow_left k).eq, ((mem_centralizer_singleton_iff_commute.1 (h.coeff a)).pow_left _).left_comm]

theorem In.vec (h : A.In C) (l : Λ ∈ C) {s} (m : Prod.fst s ∈ A.terms C) : ∀ v, A.vec Λ d s v ∈ C
  | .inl _ => C.mul_mem ((mem_terms.1 m).1 _) (natCast_mem ..)
  | .inr _ => C.mul_mem (mem_terms.1 m).2 (C.mul_mem (pow_mem (C.mul_mem l h.x) _) (pow_mem h.y _))

theorem In.base (h : A.In C) (l : Λ ∈ C) (v) : A.base Λ v ∈ C :=
  sum_mem fun a _ => C.mul_mem (h.vec l (h.t a) v) (C.mul_mem h.γ (C.mul_mem (pow_mem l _) (h.coeff a)))

theorem mul_mem_slack (m : t ∈ U) {z : K} (h : (fun _ => z) ∈ A.slack U') : (fun _ => t.2 * z) ∈ A.slack (U * U') := by
  have : A.pair '' U * A.pair '' U' ⊆ A.pair '' (U * U') := by
    rintro _ ⟨_, ⟨s, m, rfl⟩, _, ⟨s', k, rfl⟩, rfl⟩
    exact ⟨_, Set.mul_mem_mul m k, by ext (_ | _) <;> simp [pair]⟩
  refine mem_slack.2 (Eq.subst (motive := (· ∈ times _ (line 1))) ?_ (times_mono this le_rfl (times_times (mem_times ⟨t, m, rfl⟩ (mem_slack.1 h)))))
  ext (_ | _) <;> simp [pair]

theorem slack_keeps (com : U ⊆ A.terms (.centralizer {g})) {z : K} (h : (fun _ => z) ∈ A.slack U) : (fun _ => g * z) ∈ A.slack U := by
  refine mem_slack.2 (Eq.subst (motive := (· ∈ times _ (line 1))) (by ext (_ | _) <;> simp) <| Lin.Map.mem_preimage.1 <|
    (times_line_le (Y := (dg fun _ => g).preimage (times (A.pair '' U) (line 1)))).2 (Set.forall_mem_image.2 fun t m => ?_) (mem_slack.1 h))
  rw [Lin.Map.mem_preimage]
  convert Converse.mul_mem (mem_times (Set.mem_image_of_mem A.pair m) (self_mem_line (v := 1))) g using 1
  have := mem_terms.1 (com m)
  simp only [mem_centralizer_singleton_iff_commute, commute_iff_eq] at this
  ext (_ | _) <;> simp [pair, this]

section
variable (h : A.In (.centralizer {Λ}))
include h

theorem In.commute (m : t ∈ A.terms (.centralizer {Λ}) ⊓ A.plain) (i k : ℕ) : t ∈ A.terms (.centralizer {(Λ * A.x) ^ i * A.y ^ k}) := by
  have _ := h
  obtain ⟨a, b⟩ := mem_terms.1 m.1
  obtain ⟨x, y⟩ := mem_plain.1 m.2
  simp only [mem_terms, mem_centralizer_singleton_iff_commute] at a b ⊢
  exact ⟨fun v => (((a v).mul_left (A.off ..).1.symm).pow_left _).mul_left ((A.off ..).2.1.symm.pow_left _), ((b.mul_left x).pow_left _).mul_left (y.pow_left _)⟩

theorem In.times_rel (sub : U' ⊆ ↑(A.terms (.centralizer {Λ}) ⊓ A.plain)) : times (A.sys Λ U d) (A.rel Λ U' d') ≤ A.rel Λ (U * U') (d + d') := by
  refine times_times.trans (times_mono ?_ le_rfl)
  rintro _ ⟨_, ⟨s, ⟨m, l : s.2 ≤ d⟩, rfl⟩, _, ⟨s', ⟨k, l' : s'.2 ≤ d'⟩, rfl⟩, rfl⟩
  refine ⟨(s.1 * s'.1, s.2 + s'.2), ⟨Set.mul_mem_mul m k, Nat.add_le_add l l'⟩, funext (Sum.forall.2 ⟨congrFun (val_mul ..).symm, fun _ => ?_⟩)⟩
  simp only [Pi.mul_apply, Stage.vec, op, Sum.elim_inr, Prod.snd_mul]
  rw [(mem_centralizer_singleton_iff_commute.1 (mem_terms.1 (h.commute (sub k) _ _)).2).mul_mul_mul_comm, (((mem_centralizer_singleton_iff_commute.1 h.y).mul_left A.commute).symm.pow_pow _ _).mul_mul_mul_comm,
    ← pow_add, ← pow_add]
  congr 3; omega

theorem In.slack_rel [Algebra ℚ K] (sub : U ⊆ ↑(A.terms (.centralizer {Λ}) ⊓ A.plain)) (l : d < A.z) : (A.rel Λ U d).relImage ⊥ ≤ A.slack U := by
  let C := Subalgebra.centralizer ℚ {z : K | ∃ t ∈ U, ∃ v, A.p v t.1 = z}
  obtain ⟨c, e⟩ := Grand.Transport.exists_interpolation (s := 1) (algebraMap ℚ C) (fun w => ⟨(Λ * A.x) ^ w 0 * A.y ^ (d - w 0), by
    rintro _ ⟨t, m, v, rfl⟩; exact (mem_centralizer_singleton_iff_commute.1 ((mem_terms.1 (h.commute (sub m) _ _)).1 v)).symm⟩) A.z
  intro x m
  let f : (A.Cell ⊕ Unit → K) →ₗ[Kᵐᵒᵖ] Fin A.n ⊕ Unit → K :=
    { toFun y := Sum.elim (fun v => ∑ t, c t * y (.inl (v, t))) (y ∘ .inr)
      map_add' _ _ := by ext (_ | _) <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' _ _ := by ext (_ | _) <;> simp [Finset.sum_mul, mul_assoc] }
  refine mem_slack.2 (Eq.subst (motive := (· ∈ times _ (line 1))) (by ext (_ | _) <;> simp [f])
    (linear_times f (Y := times (A.pair '' U) (line 1)) (Set.forall_mem_image.2 fun s k => ?_) (mem_slack.1 m)))
  convert Converse.mul_mem (mem_times (Set.mem_image_of_mem A.pair k.1) (self_mem_line (v := 1))) ((Λ * A.x) ^ s.2 * A.y ^ (d - s.2) * A.γ) using 1
  ext (v | _); swap; simp [f, Stage.vec, op, pair, mul_assoc]
  have com t (z : K) : c t * (A.p v s.1.1 * z) = A.p v s.1.1 * (c t * z) := Commute.left_comm ((c t).2 _ ⟨_, k.1, v, rfl⟩).symm z
  have := congrArg Subtype.val (e (fun _ => s.2) fun _ => lt_of_le_of_lt k.2 l)
  dsimp only at this
  rw [← this]; simp [f, Stage.vec, val, pair, mul_assoc, com, Finset.mul_sum, Finset.sum_mul]

theorem In.describes (x : Commute g A.x) (y : Commute g A.y) (s : Commute g A.σ) (l : Commute g Λ) (com : ∀ t ∈ U, Commute g t.2) :
    Describes (times (A.sys Λ U d) (line (A.base Λ))) (toOp K g) (A.words Λ (Prod.fst '' U) d g) := by
  refine ⟨fun {w z} r => ?_, fun q m => ?_⟩
  · have := mem_map_fst.2 ⟨_, r⟩
    rw [fst_times] at this
    suffices w ∈ (A.words Λ (Prod.fst '' U) d g).map (.pull (false, ·)) by simpa using this
    rw [words, map_times, map_line, Set.image_image]
    simpa [Function.comp_def] using this
  have : q ∈ (tuples fun _ : Bool => times (A.sys Λ U d) (line (A.base Λ))).relPreimage (line (cond · g 1)) := by
    refine times_line_le.2 ?_ m
    rintro _ ⟨_, ⟨⟨_, i⟩, ⟨⟨t, m, rfl⟩, le⟩, rfl⟩, rfl⟩
    have k : Commute g (A.op Λ d (t, i) * (A.σ * Λ ^ A.J)) :=
      ((com t m).mul_right (((l.mul_right x).pow_right _).mul_right (y.pow_right _))).mul_right (s.mul_right (l.pow_right _))
    refine mem_relPreimage.2 ⟨_, Converse.mul_mem self_mem_line (A.op Λ d (t, i) * (A.σ * Λ ^ A.J)), rel_tuples.2 fun b => ?_⟩
    refine Eq.subst (motive := (· ∈ times _ (line (A.base Λ)))) ?_
      (Converse.mul_mem (mem_times (S := A.sys Λ U d) ⟨(t, i), ⟨m, le⟩, rfl⟩ (self_mem_line (v := A.base Λ))) (cond b g 1))
    ext (_ | _); simp [Stage.vec, mul_assoc]; cases b <;> simp [Stage.vec, base_inr h, k.eq]
  obtain ⟨z, m, r⟩ := mem_relPreimage.1 this
  obtain ⟨a, e⟩ := mem_line.1 m
  exact ⟨a, by simpa [← e] using rel_tuples.1 r false, by simpa [← e, toOp_apply] using! rel_tuples.1 r true⟩

end

theorem mixed_const {R} {e : (Fin R → ℤ) →+* K} {z} (h : z ∈ Subring.centralizer (.range e)) : (fun _ => z, z) ∈ mixed e := fun _ =>
  ⟨h _ ⟨_, rfl⟩, h _ ⟨_, rfl⟩⟩

theorem intCast_mem_mixed {R} (e : (Fin R → ℤ) →+* K) (f : Fin R → ℤ) : (fun a => (f a : K), e f) ∈ mixed e := fun a => by
  simp only [← map_intCast e, ← map_mul]
  constructor <;> congr 1 <;> ext b <;> by_cases k : b = a <;> simp [k]

theorem In.mixed_vec {R} {e : (Fin R → ℤ) →+* K} (h : A.In (.centralizer (.range e))) (f) {s} (m : Prod.fst s ∈ A.terms (.centralizer (.range e))) :
    ∀ v, (fun a => A.vec ((f : Fin R → ℤ) a) d s v, A.vec (e f) d s v) ∈ mixed e
  | .inl v => mixed_const (h.vec (d := d) (one_mem _) m (.inl v))
  | .inr _ => (mixed e).mul_mem (mixed_const (mem_terms.1 m).2)
    ((mixed e).mul_mem (pow_mem ((mixed e).mul_mem (intCast_mem_mixed e f) (mixed_const h.x)) s.2) (pow_mem (mixed_const h.y) (d - s.2)))

theorem In.mixed_base {R} {e : (Fin R → ℤ) →+* K} (h : A.In (.centralizer (.range e))) (f : Fin R → ℤ) (v) :
    (fun a => A.base (f a) v, A.base (e f) v) ∈ mixed e := by
  convert sum_mem (t := Finset.univ) fun a _ => (mixed e).mul_mem (h.mixed_vec (d := A.J) (s := (A.t a, A.i a)) f (h.t a) v)
    ((mixed e).mul_mem (mixed_const h.γ) ((mixed e).mul_mem (pow_mem (intCast_mem_mixed e f) (A.J - A.i a)) (mixed_const (h.coeff a)))) using 1
  ext <;> simp [Stage.base, Prod.fst_sum, Prod.snd_sum]

end Stage
end FormsAsCovers.Rate.Match
