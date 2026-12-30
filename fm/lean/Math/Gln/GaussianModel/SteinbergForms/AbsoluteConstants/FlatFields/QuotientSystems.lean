import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.CodesAndCurves.Growth.Count

noncomputable section
namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {K : Lin} [Tensor K] {k k' : SubField K} {S T : Set Site} {A B : K.Sub Unit} {g : ℕ → Perm Site}

def power (g : ℕ → Perm Site) (A : K.Sub Unit) (j : ℕ) : K.Sub Unit := (range j).sup fun i => perm (g i) A

def reach (g : ℕ → Perm Site) (S : Set Site) (j : ℕ) : Set Site := ⋃ i ∈ range j, g i '' S

def Spread (g : ℕ → Perm Site) (S : Set Site) : Prop := Pairwise fun i j => Disjoint (g i '' S) (g j '' S)

@[simp] theorem power_zero : power g A 0 = ⊥ := rfl

theorem power_succ (j) : power g A (j + 1) = power g A j ⊔ perm (g j) A := by rw [power, range_add_one, sup_insert, sup_comm]; rfl

theorem on_power (o : On S A) (g j) : On (reach g S j) (power g A j) :=
  (On _).finsetSup fun i m => On.mono (On.image o (g i)) (Set.subset_iUnion₂ (s := fun i _ => g i '' S) i m)

theorem Spread.disjoint (d : Spread g S) (j) : Disjoint (reach g S j) (g j '' S) :=
  Set.disjoint_iUnion₂_left.2 fun _ m => d (mem_range.1 m).ne

theorem Spread.mono (d : Spread g T) (l : S ⊆ T) : Spread g S := fun _ _ n => (d n).mono (Set.image_mono l) (Set.image_mono l)

theorem Spread.rk_power (d : Spread g S) (o : On S A) (j) : 1 - rk (power g A j) = (1 - rk A) ^ j := by
  induction j with
  | zero => simp
  | succ j e => rw [power_succ, (On.indep (on_power o g j) (On.image o (g j)) (d.disjoint j)).rk_sup, e]; simp [pow_succ]

structure SlowOn (k : SubField K) (S : Set Site) (A : K.Sub Unit) : Prop where
  countable : S.Countable
  «on» : On S A
  proper : rk A < 1
  growth {r : ℝ} : 1 < r → ∃ C : ℝ, ∀ g, Spread g S → ∀ j, ∃ R, k R ∧ On (reach g S j) R ∧
    1 - rk R ≤ C * r ^ j * (1 - rk A) ^ j ∧ 2 ^ j * exc R (power g A j) ≤ C * (1 - rk A) ^ j

def Slow (k : SubField K) (A : K.Sub Unit) : Prop := ∃ S, SlowOn k S A

namespace SlowOn

theorem bot : SlowOn k ∅ (⊥ : K.Sub Unit) :=
  ⟨Set.countable_empty, by simp, by simp, fun l => ⟨1, fun _ _ j => ⟨⊥, k.bot, by simp, by simpa using one_le_pow₀ l.le, by simp [exc]⟩⟩⟩

protected theorem perm (h : SlowOn k S A) (σ : Perm Site) : SlowOn k (σ '' S) (perm σ A) := by
  refine ⟨h.countable.image σ, On.image h.on σ, by simpa using h.proper, fun l => (h.growth l).imp fun C c g d j => ?_⟩
  simpa only [power, reach, perm_mul, Emb.rk_eq, Perm.coe_mul, Set.image_comp] using
    c (g · * σ) (by simpa only [Spread, Perm.coe_mul, Set.image_comp] using d) j

protected theorem sup (a : SlowOn k S A) (b : SlowOn k T B) (d : Disjoint S T) : SlowOn k (S ∪ T) (A ⊔ B) := by
  have e : 1 - rk (A ⊔ B) = (1 - rk A) * (1 - rk B) := by rw [(On.indep a.on b.on d).rk_sup, sub_sub_cancel]
  have pa := sub_pos.2 a.proper; have pb := sub_pos.2 b.proper
  refine ⟨a.countable.union b.countable, (On _).sup (On.inl a.on) (On.inr b.on), sub_pos.1 (e ▸ mul_pos pa pb), fun {r} l => ?_⟩
  obtain ⟨r, l', rfl⟩ : ∃ s : ℝ, 1 < s ∧ s * s = r := ⟨√r, by simpa using Real.sqrt_lt_sqrt zero_le_one l, Real.mul_self_sqrt (by linarith)⟩
  obtain ⟨⟨C, x⟩, D, y⟩ := And.intro (a.growth l') (b.growth l')
  refine ⟨max (C * D) (C + D), fun g s j => ?_⟩
  obtain ⟨R, m, o, x, x'⟩ := x g (s.mono Set.subset_union_left) j
  obtain ⟨R', m', o', y, y'⟩ := y g (s.mono Set.subset_union_right) j
  have dj : Disjoint (reach g S j) (reach g T j) := Set.disjoint_iUnion₂_left.2 fun u _ => Set.disjoint_iUnion₂_right.2 fun v _ => by
    obtain rfl | n := eq_or_ne u v
    exacts [(Set.disjoint_image_iff (g u).injective).2 d, (s n).mono (Set.image_mono Set.subset_union_left) (Set.image_mono Set.subset_union_right)]
  have un : reach g (S ∪ T) j = reach g S j ∪ reach g T j := by simp only [reach, Set.image_union, Set.iUnion_union_distrib]
  have pw : power g (A ⊔ B) j = power g A j ⊔ power g B j := by simp only [power, Hom.map_sup]; exact sup_sup
  refine ⟨R ⊔ R', k.sup m m', by rw [un]; sites, ?_, ?_⟩
  · grw [(On.indep o o' dj).rk_sup, sub_sub_cancel, ← le_max_left, e]
    exact (mul_le_mul x y (sub_nonneg.2 (rk_le_one _)) ((sub_nonneg.2 (rk_le_one _)).trans x)).trans_eq (by simp only [mul_pow]; ring)
    all_goals rw [e]; positivity
  have key {X P Q : K.Sub Unit} (i : Indep X Q) (i' : Indep P Q) : exc X (P ⊔ Q) = exc X P * (1 - rk Q) := by
    rw [exc, ← sup_assoc, (i.sup_left i').rk_sup, i'.rk_sup, exc]; ring
  have u := on_power a.on g j; have v := on_power b.on g j
  rw [e]
  grw [← le_max_right, excess_sup_le₂, pw, key (X := R) (by sites) (by sites), sup_comm (power g A j), key (X := R') (by sites) (by sites),
    (s.mono Set.subset_union_left).rk_power a.on, (s.mono Set.subset_union_right).rk_power b.on, mul_add, ← mul_assoc, ← mul_assoc, x', y', mul_pow]
  linarith

theorem point {L : Lin} [Tensor L] {F : SubField K} {k' : SubField L} (h : SlowOn k S A) (x : Maass.PPoint F L) (l : k ≤ F) (a : F A)
    (c : ∀ R : K.Sub Unit, k R → k' (x R)) : SlowOn k' S (x A) := by
  refine ⟨h.countable, x.on a h.on, x.rk_eq a ▸ h.proper, fun p => (h.growth p).imp fun C b g d j => ?_⟩
  obtain ⟨R, m, o, u, v⟩ := b g d j
  have mem : F (power g A j) := F.finsetSup fun i _ => F.perm_mem _ a
  have e : power g (x A) j = x (power g A j) := eq_of_le_of_rk_le
    (Finset.sup_le fun i n => x.map_perm (g i) a ▸ x.mono (F.perm_mem _ a) mem (le_sup (f := fun i => perm (g i) A) n))
    (by have := d.rk_power (x.on a h.on) j; rw [x.rk_eq a] at this; linarith [x.rk_eq mem, d.rk_power h.on j])
  refine ⟨x R, c R m, x.on (l m) o, by rwa [x.rk_eq a, x.rk_eq (l m)], ?_⟩
  grw [e, x.exc_value_le₂ (l m) mem, x.rk_eq a, v]

end SlowOn

theorem Slow.perm (h : Slow k A) (σ : Perm Site) : Slow k (perm σ A) := h.elim fun _ h => ⟨_, h.perm σ⟩

def slowField (k : SubField K) : SubField K := sInf {F | k ≤ F ∧ ∀ A, Slow k A → F A}

theorem le_slowField : k ≤ slowField k := le_sInf fun _ h => h.1

theorem Slow.mem (h : Slow k A) : slowField k A := SubField.single_le.1 (le_sInf fun _ f => SubField.single_le.2 (f.2 A h))

theorem mem_of_inf_pow [Complete K] {ι : Type} [Finite ι] {X : K.Sub ι} (m : k (X ⊓ A.pow ι)) (i : Indep X A) (p : 0 < rk A) : k X :=
  (k.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε e => k.cancel i m (by simpa using mul_pos e p))

theorem exists_multiple (s : Finset (K.Sub Unit)) (h : ∀ A ∈ s, Slow k A) : ∃ S B, SlowOn k S B ∧
    ∀ A ∈ s, ∃ σ C, On S (perm σ A) ∧ On S C ∧ Indep (perm σ A) C ∧ B = perm σ A ⊔ C := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨_, _, .bot, by simp⟩
  | insert A s _ ih =>
    obtain ⟨⟨T, a⟩, h⟩ := (forall_mem_insert ..).1 h
    obtain ⟨S, B, b, f⟩ := ih h
    obtain ⟨σ, -, d⟩ := exists_perm_disjoint Set.countable_empty a.countable b.countable (by simp)
    have oa := On.image a.on σ; have ob := b.on
    refine ⟨_, _, b.sup (a.perm σ) d, (forall_mem_insert ..).2 ⟨⟨σ, B, On.inr oa, On.inl ob, On.indep oa ob d.symm, sup_comm ..⟩, fun X m => ?_⟩⟩
    obtain ⟨τ, C, x, c, i, rfl⟩ := f X m
    exact ⟨τ, C ⊔ perm σ A, On.inl x, (On _).sup (On.inl c) (On.inr oa), i.sup_right (On.indep x oa d), sup_assoc ..⟩

end SteinbergForms.Absolute.Flat
