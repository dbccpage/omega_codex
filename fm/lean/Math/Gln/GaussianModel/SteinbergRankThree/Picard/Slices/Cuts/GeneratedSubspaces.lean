import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Defs
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

noncomputable section

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Lin.Map

variable {ι S : Type} [DecidableEq ι] [CommRing S] {D a a' b b' c e : ι → ℕ} {s t : S}

theorem degree_induction [Fintype ι] {P : (ι → ℕ) → Prop} (l : a ≤ b) (start : P a)
    (step : ∀ c k, a ≤ c → c + Pi.single k 1 ≤ b → P c → P (c + Pi.single k 1)) : P b := by
  induction b using WellFoundedLT.induction with | _ b ih
  obtain rfl | l := l.eq_or_lt
  · exact start
  obtain ⟨l, k, p⟩ := Pi.lt_def.1 l
  obtain ⟨c, h, rfl⟩ : ∃ c, a ≤ c ∧ c + Pi.single k 1 = b := ⟨b - Pi.single k 1,
    fun i => by have := l i; by_cases e : i = k <;> simp_all; omega, funext fun i => by by_cases e : i = k <;> simp_all; omega⟩
  exact step c k h le_rfl (ih c (by simp [pos_iff_ne_zero]) h fun c k p q => step c k p (q.trans le_self_add))

namespace Pencils

variable (R : Pencils ι S)

def Hom (a b : ι → ℕ) (s : S) : Prop := ∃ e, a + e = b ∧ s ∈ R.sec e

theorem hom_x (a k c) : R.Hom a (a + Pi.single k 1) (R.x k c) := ⟨_, rfl, R.x_mem k c⟩
theorem hom_one (a) : R.Hom a a 1 := ⟨0, rfl, R.one_mem⟩

theorem pow_mem : ∀ n, R.ϖ ^ n ∈ R.sec 0
  | 0 => by simpa using R.one_mem
  | n + 1 => pow_succ R.ϖ n ▸ R.mul_mem (pow_mem n) R.ϖ_mem

variable {R}

theorem Hom.le (h : R.Hom a b s) : a ≤ b := let ⟨_, e, _⟩ := h; e ▸ le_self_add

theorem Hom.mul : R.Hom b c s → R.Hom a b t → R.Hom a c (s * t) := by
  rintro ⟨_, rfl, h⟩ ⟨_, rfl, k⟩; exact ⟨_, by abel, R.mul_mem h k⟩

theorem Hom.shift (h : R.Hom a b s) (e : a + b' = b + a') : R.Hom a' b' s := by
  obtain ⟨_, rfl, h⟩ := h; exact ⟨_, add_left_cancel (a := a) (by rw [e]; abel), h⟩

end Pencils

variable {R : Pencils ι S} (E : Graded R.sec D) {X Y : E.L.Sub Unit} {y : Unit → E.L.M} {k : ι}

abbrev times (a b : ι → ℕ) (s : S) (X : E.L.Sub Unit) : E.L.Sub Unit := (E.act a b s).image X

def raise (a : ι → ℕ) (k : ι) (X : E.L.Sub Unit) : E.L.Sub Unit :=
  times E a (a + Pi.single k 1) (R.x k 0) X ⊔ times E a (a + Pi.single k 1) (R.x k 1) X

variable {E}

namespace Pencils.Hom

theorem act_top (h : R.Hom a b s) (l : b ≤ D) (m : y ∈ E.top a) : E.act a b s y ∈ E.top b := let ⟨_, e, h⟩ := h; E.act_top e l h m

theorem act_act (h : R.Hom b c s) (k : R.Hom a b t) (l : c ≤ D) (m : y ∈ E.top a) : E.act b c s (E.act a b t y) = E.act a c (s * t) y :=
  let ⟨_, e, h⟩ := h; let ⟨_, f, k⟩ := k; (E.act_mul f e l h k m).symm

theorem act_comm (h : R.Hom a b s) (k : R.Hom a a' t) (e : a + c = b + a') (l : c ≤ D) (m : y ∈ E.top a) :
    E.act b c t (E.act a b s y) = E.act a' c s (E.act a a' t y) := by
  rw [(h.shift e).act_act k l m, (k.shift (e.trans (add_comm ..))).act_act h l m, mul_comm]

theorem times_le (h : R.Hom a b s) (l : b ≤ D) (x : X ≤ E.top a) : times E a b s X ≤ E.top b :=
  image_le_iff.2 fun _ m => mem_preimage.2 (h.act_top l (x m))

theorem times_times (h : R.Hom b c s) (k : R.Hom a b t) (l : c ≤ D) (x : X ≤ E.top a) : times E b c s (times E a b t X) = times E a c (s * t) X := by
  ext; simp only [mem_image, exists_exists_and_eq_and]
  exact exists_congr fun _ => and_congr_right fun m => by rw [h.act_act k l (x m)]

theorem times_comm (h : R.Hom a b s) (k : R.Hom a a' t) (e : a + c = b + a') (l : c ≤ D) (x : X ≤ E.top a) :
    times E b c t (times E a b s X) = times E a' c s (times E a a' t X) := by
  rw [(h.shift e).times_times k l x, (k.shift (e.trans (add_comm ..))).times_times h l x, mul_comm]

theorem raise_times (h : R.Hom a b s) (l : b + Pi.single k 1 ≤ D) (x : X ≤ E.top a) :
    raise E b k (times E a b s X) = times E (a + Pi.single k 1) (b + Pi.single k 1) s (raise E a k X) := by
  simp only [raise, h.times_comm (R.hom_x a k _) (add_left_comm ..) l x, times, image_sup]

end Pencils.Hom

theorem times_one (l : a ≤ D) (x : X ≤ E.top a) : times E a a 1 X = X := by
  ext y; rw [mem_image]; exact ⟨by rintro ⟨y, m, rfl⟩; rwa [E.act_one l (x m)], fun m => ⟨y, m, E.act_one l (x m)⟩⟩

@[gcongr] theorem raise_mono (h : X ≤ Y) : raise E a k X ≤ raise E a k Y := by unfold raise times; gcongr

variable [Complete E.L]

variable (E) in
def gen (a b : ι → ℕ) (X : E.L.Sub Unit) : E.L.Sub Unit := ⨆ s : {s // R.Hom a b s}, times E a b s X

theorem gen_le : gen E a b X ≤ Y ↔ ∀ s, R.Hom a b s → times E a b s X ≤ Y := by simp [gen]
theorem Pencils.Hom.le_gen (h : R.Hom a b s) : times E a b s X ≤ gen E a b X := gen_le.1 le_rfl s h
@[gcongr] theorem gen_mono (h : X ≤ Y) : gen E a b X ≤ gen E a b Y := by unfold gen times; gcongr
theorem gen_le_top (l : b ≤ D) (x : X ≤ E.top a) : gen E a b X ≤ E.top b := gen_le.2 fun _ h => h.times_le l x

theorem times_iSup {α : Sort*} (X : α → E.L.Sub Unit) : times E a b s (⨆ i, X i) = ⨆ i, times E a b s (X i) := (gc _).l_iSup

theorem gen_iSup {α : Sort*} (X : α → E.L.Sub Unit) : gen E a b (⨆ i, X i) = ⨆ i, gen E a b (X i) := by
  simp only [gen, times_iSup]; exact iSup_comm

theorem gen_gen (l : c ≤ D) (x : X ≤ E.top a) : gen E b c (gen E a b X) ≤ gen E a c X := gen_le.2 fun _ h =>
  (times_iSup _).trans_le <| iSup_le fun t => (h.times_times t.2 l x).trans_le (h.mul t.2).le_gen

theorem Pencils.Hom.times_gen (h : R.Hom a a' t) (e : a + c = b + a') (l : c ≤ D) (x : X ≤ E.top a) :
    times E b c t (gen E a b X) = gen E a' c (times E a a' t X) := by
  rw [gen, times_iSup]
  exact (Equiv.subtypeEquivRight fun _ => ⟨(·.shift e), (·.shift (by rw [add_comm, ← e, add_comm]))⟩).iSup_congr fun s => (s.2.times_comm h e l x).symm

theorem raise_gen (l : b + Pi.single k 1 ≤ D) (x : X ≤ E.top a) :
    raise E b k (gen E a b X) = gen E (a + Pi.single k 1) (b + Pi.single k 1) (raise E a k X) := by
  simp only [raise, (R.hom_x a k _).times_gen (add_left_comm ..) l x]; simp only [gen, times, image_sup, iSup_sup_eq]

variable (E) in
def Spans (e : ι → ℕ) : Prop := ∀ ⦃a b k X⦄, a + e ≤ b → b + Pi.single k 1 ≤ D → X ≤ E.top a →
  gen E a (b + Pi.single k 1) X ≤ raise E b k (gen E a b X)

theorem Pencils.exists_spans (R : Pencils ι S) : ∃ e, ∀ D (E : Graded R.sec D) [Complete E.L] M, (∀ a, E.bot a = ⊥) → E.Kills 0 (R.ϖ ^ M) → Spans E e := by
  obtain ⟨e, h⟩ := Filter.eventually_atTop.1 R.generates
  refine ⟨e, fun D E _ M bot kills a b k X p l x => gen_le.2 fun s m => image_le_iff.2 fun y i => mem_preimage.2 ?_⟩
  obtain ⟨c, rfl⟩ := exists_add_of_le (le_self_add.trans p)
  have hom {s} (m : s ∈ R.sec (c + Pi.single k 1)) : R.Hom a _ s := ⟨_, (add_assoc ..).symm, m⟩
  have add {s t} := E.act_add (s := s) (t := t) (x := y) (add_assoc ..).symm l
  have pow {d s} (n) (m : s ∈ R.sec d) : R.ϖ ^ n * s ∈ R.sec d := by simpa using R.mul_mem (R.pow_mem n) m
  have px {t} (j) (m : t ∈ R.sec c) : R.x k j * t ∈ R.sec (c + Pi.single k 1) := add_comm c _ ▸ R.mul_mem (R.x_mem k j) m
  suffices ∀ n ≤ M, ∀ s ∈ R.sec (c + Pi.single k 1), E.act a (a + c + Pi.single k 1) (R.ϖ ^ n * s) y ∈ raise E (a + c) k (gen E a (a + c) X) by
    obtain ⟨d, e, m⟩ := m
    simpa using this 0 M.zero_le s (add_left_cancel (e.trans (add_assoc ..)) ▸ m)
  intro n q
  induction q using Nat.decreasingInduction with intro s m
  | self =>
    rw [← Pencils.Hom.act_act ⟨0, add_zero _, R.pow_mem M⟩ (hom m) l (x i)]
    exact (bot _).trans_le bot_le (kills _ l _ ((hom m).act_top l (x i)))
  | of_succ n _ ih =>
    obtain ⟨t, u, r, v, rfl⟩ := h c (le_of_add_le_add_left p) k s m
    have z (j) : E.act a _ (R.x k j * (R.ϖ ^ n * t j)) y ∈ times E _ _ (R.x k j) (gen E a (a + c) X) := mem_image.2
      ⟨_, Pencils.Hom.le_gen ⟨c, rfl, pow n (u j)⟩ (mem_image.2 ⟨y, i, rfl⟩), (R.hom_x ..).act_act ⟨c, rfl, pow n (u j)⟩ l (x i)⟩
    have w (j) := px j (pow n (u j))
    rw [show R.ϖ ^ n * (∑ c, R.x k c * t c + R.ϖ * r) = R.x k 0 * (R.ϖ ^ n * t 0) + R.x k 1 * (R.ϖ ^ n * t 1) + R.ϖ ^ (n + 1) * r by simp; ring,
      add (add_mem (w 0) (w 1)) (pow _ v) (x i), add (w 0) (w 1) (x i)]
    exact add_mem (add_mem (SetLike.le_def.1 le_sup_left (z 0)) (SetLike.le_def.1 le_sup_right (z 1))) (ih r v)

end SteinbergRankThree.Picard.Slices
