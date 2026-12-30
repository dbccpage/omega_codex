import Gln.GaussianModel.SteinbergForms.Lifting.Toric.MonomialIdeals

noncomputable section
namespace SteinbergForms.Lifting.Toric
open Finset Exp Scheme
open scoped NNRat

variable {n D : ℕ} {ι : Type} {Y : Scheme n} {p : ι → Exp n} {J : Submodule ℚ Y.B} {s : Y.B} {e : Exp n}

def multiples (p : ι → Exp n) (J : Submodule ℚ Y.B) : Submodule ℚ Y.B := ⨆ j, J.map (.mulLeft ℚ (Y.mono (p j)))

theorem mul_mem_multiples (j) (h : s ∈ J) : Y.mono (p j) * s ∈ multiples p J := Submodule.mem_iSup_of_mem j ⟨s, h, rfl⟩

theorem mem_multiples [Fintype ι] : s ∈ multiples p J ↔ ∃ t : ι → Y.B, (∀ j, t j ∈ J) ∧ s = ∑ j, Y.mono (p j) * t j := by
  refine ⟨fun h => ?_, fun ⟨t, m, e⟩ => e ▸ sum_mem fun j _ => mul_mem_multiples j (m j)⟩
  obtain ⟨f, m, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ..).1 h
  choose t m e using m
  exact ⟨t, m, by simp [Finsupp.sum_fintype, ← e]⟩

structure Words (ι : Type) (D : ℕ) where
  r : ℕ
  two : 2 ≤ r
  σ : Fin r → Fin D → ι
  onto : σ.Surjective

instance [Fintype ι] [Nonempty ι] : Nonempty (Words ι D) :=
  ⟨_, le_add_self, _, Function.invFun_surjective ((Fin.castAdd_injective _ 2).comp (Fintype.equivFin (Fin D → ι)).injective)⟩

namespace Words
variable (V : Words ι D)

def word (p : ι → Exp n) (k : Fin V.r) : Exp n := ∑ i, p (V.σ k i)

theorem deg {d} (h : ∀ j, (p j).deg = d) (k) : (V.word p k).deg = D • d :=
  (map_sum (⟨⟨Exp.deg, deg_zero⟩, deg_add⟩ : Exp n →+ Weight) ..).trans (by simp [h])

theorem generates [Fintype ι] (J : ℕ → Submodule ℚ Y.B) (h : ∀ l, J (l + 1) ≤ multiples p (J l)) : J D ≤ multiples (V.word p) (J 0) := by
  trans multiples (fun σ : Fin D → ι => ∑ i, p (σ i)) (J 0); swap; · exact (V.onto.iSup_comp _).ge
  generalize D = D
  induction D with
  | zero => exact fun s m => mem_multiples.2 ⟨fun _ => s, fun _ => m, by simp [Y.mono_zero]⟩
  | succ D k =>
    refine (h D).trans (iSup_le fun j => ?_); rintro _ ⟨s, m, rfl⟩
    obtain ⟨t, mem, rfl⟩ := mem_multiples.1 (k m)
    rw [map_sum]; refine sum_mem fun σ _ => ?_
    convert mul_mem_multiples (Fin.cons j σ : Fin (D + 1) → ι) (mem σ); simp [Fin.sum_univ_succ, Y.mono_add, mul_assoc]

end Words

theorem le_deg (e : Exp n) (k i) : e k i ≤ e.deg k := single_le_sum (f := e k) (fun _ _ => zero_le) (mem_univ i)

theorem smul_coord_le {t : ℚ≥0} {k i} : t • coord k i ≤ e ↔ t ≤ e k i :=
  ⟨fun h => by simpa [coord] using h k i, fun h l j => by by_cases l = k <;> by_cases j = i <;> simp [coord, *]⟩

theorem pure_le {w i j} : pure w i j ≤ e ↔ w 0 ≤ e 0 i ∧ w 1 ≤ e 1 j := by
  simp [Pi.le_def, pure, coord, Fin.forall_fin_two, Pi.single_apply, show ∀ (p : Prop) [Decidable p] (a b : ℚ≥0), (if p then a else 0) ≤ b ↔ p → a ≤ b from
    fun p _ _ _ => by by_cases p <;> simp [*]]

variable {I : Weight → Submodule ℚ Y.B} {b c d : Weight}

def low (I : Weight → Submodule ℚ Y.B) (b d : Weight) : Submodule ℚ Y.B :=
  .span ℚ {x | ∃ (e : Exp n) (c : _) (s : _), c ≤ b ∧ s ∈ I c ∧ e.deg + c = d ∧ x = Y.mono e * s}

theorem mul_mem_low (l : c ≤ b) (m : s ∈ I c) (h : e.deg + c = d) : Y.mono e * s ∈ low I b d := Submodule.subset_span ⟨e, c, s, l, m, h, rfl⟩

theorem mem_low (l : d ≤ b) (m : s ∈ I d) : s ∈ low I b d := by simpa [Y.mono_zero] using mul_mem_low (e := 0) l m rfl

theorem low_map (f : Y.B →ₗ[ℚ] Y.B) (m : s ∈ low I b d) (h : ∀ (e : Exp n) c t, c ≤ b → t ∈ I c → e.deg + c = d → f (Y.mono e * t) ∈ J) : f s ∈ J :=
  (Submodule.span_le (p := J.comap f)).2 (by rintro _ ⟨e, c, t, l, m, p, rfl⟩; exact h e c t l m p) m

theorem mono_mul_low (m : s ∈ low I b d) : Y.mono e * s ∈ low I b (e.deg + d) := low_map (.mulLeft ℚ _) m fun e' c t l m h => by
  simpa [Y.mono_add, mul_assoc, add_assoc, h] using mul_mem_low (e := e + e') l m rfl

def Tame (I : Weight → Submodule ℚ Y.B) (b : Weight) : Prop := ∀ d, I d ≤ low I b d

variable (Y) in
abbrev inner : Scheme n where
  __ := Y
  form w φ := Y.form w φ ⊓ ⨅ (k) (_ : w k = 0), .span ℚ (Y.mono '' {e | e.deg = w})
  form_anti w _ _ h := inf_le_inf_right _ (Y.form_anti w h)
  mul_mem := by
    simp only [Submodule.mem_inf, Submodule.mem_iInf, Pi.add_apply, add_eq_zero]
    refine fun h k => ⟨Y.mul_mem h.1 k.1, fun l z => Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul (h.2 l z.1) (k.2 l z.2)))⟩
    rintro _ ⟨_, ⟨e, rfl, rfl⟩, _, ⟨f, rfl, rfl⟩, rfl⟩; exact ⟨e + f, deg_add .., Y.mono_add ..⟩
  mono_mem e := by
    simp only [Submodule.mem_inf, Submodule.mem_iInf]; exact ⟨Y.mono_mem e, fun _ _ => Submodule.subset_span ⟨e, rfl, rfl⟩⟩
  generates P Q _ _ a b s m := (Y.generates P Q a b s m.1).imp fun t h => ⟨fun j => ⟨h.1 j, by simp [(b 0 _).ne_zero]⟩, h.2⟩

theorem mem_inner {w φ} (p : ∀ k, w k ≠ 0) (m : s ∈ Y.form w φ) : s ∈ (inner Y).form w φ := by simp [p, m]

variable [NeZero n]

theorem rees_le_multiples [Fintype ι] {g g'} (h : Gives (univ.image p) g) {u : Weight} (pos : ∀ k, 0 < u k)
    (big : g' - Fintype.card ι • g - (signed u, 0) ∈ nef n) : rees Y (g' + g) ≤ multiples p (rees Y g') := fun s m => by
  obtain ⟨_, o, -⟩ := h.eq default; obtain ⟨j, o, -⟩ := mem_image.1 o
  obtain ⟨k, c : Fintype.card ι = _⟩ := Nat.exists_eq_add_one_of_ne_zero (card_ne_zero_of_mem o)
  obtain ⟨t, mem, rfl⟩ := rees_generates (p := p ∘ (Fintype.equivFinOfCardEq c).symm) (by classical rwa [← image_image, image_univ_equiv]) pos (c ▸ big) m
  exact sum_mem fun j _ => mul_mem_multiples _ (mem j)

theorem Tame.generates (t : Tame I b) {h : Weight} (l : b + n • h ≤ d) : I (d + h) ≤ multiples (fun a : Fin n × Fin n => pure h a.1 a.2) (low I b d) :=
  fun s m => low_map .id (t _ m) fun e c s le m eq => by
    have this (k) : ∃ i ∈ univ, h k ≤ e k i := exists_le_of_sum_le univ_nonempty (by
      simpa [Exp.deg] using le_of_add_le_add_right (by grw [eq, le, add_comm, l]; simp : n • h + c ≤ e.deg + c) k)
    choose i _ big using this
    obtain ⟨e, rfl⟩ := exists_add_of_le (pure_le.2 ⟨big 0, big 1⟩)
    rw [LinearMap.id_apply, Y.mono_add, mul_assoc]
    exact mul_mem_multiples (i 0, i 1) (mul_mem_low le m (by simpa [add_assoc, add_comm d] using eq))

variable (Y) in
theorem tame_inner {η : ℚ≥0} (pos : 0 < η) : Tame (inner Y).sec fun _ => η := fun d => by
  obtain ⟨t, rfl⟩ : ∃ t, η = (n + 1) * t := ⟨η / (n + 1), by field_simp⟩
  obtain ⟨L, h⟩ := exists_lt_nsmul (pos_of_mul_pos_right pos zero_le) (∑ k, d k)
  induction L generalizing d with
  | zero => simp at h
  | succ L ih =>
  intro s m
  by_cases! small : ∀ k, d k ≤ (n + 1) * t; · exact mem_low small m
  by_cases! z : ∃ k, d k = 0
  · refine Submodule.span_le.2 ?_ (z.elim fun k z => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m.2 k) z)
    rintro _ ⟨e, rfl, rfl⟩; simpa using mul_mem_low (Y := inner Y) (I := (inner Y).sec) (e := e) zero_le (inner Y).forms.one_mem rfl
  obtain ⟨k, big⟩ := small
  let w := t • weight (Pi.single k 1)
  have lt l : ((n + 1) • w) l < d l := by by_cases e : l = k <;> simp [w, e, big, (z l).pos]
  obtain ⟨u, rfl⟩ := exists_add_of_le (Pi.le_def.2 fun l => (lt l).le)
  have sec w : rees (inner Y) (signed w, 0) = (inner Y).sec w := (rees_eq _ rfl).trans (congrArg _ (funext fun _ => Real.toNNReal_zero))
  have g : Gives (univ.image fun i : Fin n => t • coord k i) (signed w, 0) := by
    simpa [w, ← deg_coord k (0 : Fin n), signed_coord, ← image_smul, image_image, Function.comp_def] using (gives_coord (n := n) k).smul t
  obtain ⟨c, mem, rfl⟩ := mem_multiples.1 (rees_le_multiples (Y := inner Y) (g' := (signed (n • w + u), 0)) (u := u) g (by simpa using lt)
    (by convert (nef n).zero_mem; simp only [map_add, map_nsmul]; simp) (x := s) (by
      rwa [Prod.mk_add_mk, add_zero, ← map_add, sec, add_right_comm, ← succ_nsmul]))
  rw [succ_nsmul', add_assoc] at h ⊢
  refine sum_mem fun i _ => ?_
  convert mono_mul_low (e := t • coord k i) (ih (n • w + u) ?_ ((sec _).le (mem i))) using 3; · simp [deg_coord, w]
  have e : ∑ l, w l = t := by fin_cases k <;> simp [w]
  simpa only [Pi.add_apply w, sum_add_distrib, e, succ_nsmul', add_lt_add_iff_left] using h

end SteinbergForms.Lifting.Toric
