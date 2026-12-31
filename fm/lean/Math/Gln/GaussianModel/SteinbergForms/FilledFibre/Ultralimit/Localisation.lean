import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.OreCondition

noncomputable section
namespace SteinbergForms.Filling.Source
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Λ : Type} (Y : Source n K Λ) {D E : Divisor n} {a b p q : Y.Pt → Bop K}

theorem value_congr (h : a ∈ Y.ring) (k : b ∈ Y.ring) (o : Off Y.sites a) (p : Off Y.sites b) (e : a =ᶠ[Y.large] b) : Y.value a = Y.value b := by
  have : Y.value (a - b) = 0 := funext fun v => norm_le_zero_iff.1 <| Bop.norm_le_of_forall le_rfl fun t _ => Bop.deep_iff.1 <|
    Y.deep_value (sub_mem h k) (o.sub p) ((e.filter_mono (Y.ae_le v)).mono fun _ e => by simpa [e] using .zero)
  simpa [this] using Y.value_add (sub_mem h k) k (o.sub p) p

theorem act_jets_le {x A} (h : Y.Carries x D D A) (v) (l : (x v).lattice = ball 0) :
    (diag _ (Bop.val (x v))).act (lat (Y.jet v D D).range) ≤ lat (Y.jet v D D).range := by
  rw [← twist_le_twist_iff (t := -Y.height v D), ← act_twist, ← Y.onto v le_rfl, ← act_comp, ← h.jet, act_comp]
  exact act_mono _ (by simpa using h.act_le (t := 0) (Bop.deep_iff.2 (by simp [l])))

theorem act_jets (h : Y.Unital p) (o : Off Y.sites p) (v D) :
    (diag _ (Bop.val (Y.value p v))).act (lat (Y.jet v D D).range) = lat (Y.jet v D D).range := by
  obtain ⟨x, l, e, -, B⟩ := Y.exists_inverse h o
  refine (Y.act_jets_le (Y.carries (by simpa using h.mem) o) v (Y.lattice_value h o v)).antisymm ?_
  refine le_trans ?_ (act_mono _ (Y.act_jets_le (B D).choose_spec v (l v)))
  rw [← act_mul, ← map_mul, ← map_mul, ← Pi.mul_apply, e]; simp

def ratio (a : Y.Pt → Bop K) : Λ → Bop K := Classical.epsilon fun x =>
  ∀ p ∈ Y.ring, ∀ q ∈ Y.ring, Off Y.sites p → Off Y.sites q → a * p =ᶠ[Y.large] q → x * Y.value p = Y.value q

variable {Y} (O : Y.Ore)
include O

theorem exists_fraction {S : Set Site} (c : S.Countable) (h : Y.IsFraction D a) (o : Off S a) :
    ∃ p, Y.Unital p ∧ Off S p ∧ ∃ q ∈ Y.forms D, Off S q ∧ a * p =ᶠ[Y.large] q := by
  simpa using O.exists_denominator (α := Unit) c (fun _ => h) fun _ => o

theorem ratio_mul_value (h : Y.IsFraction D a) (o : Off Y.sites a) (x : p ∈ Y.ring) (y : q ∈ Y.ring) (u : Off Y.sites p) (w : Off Y.sites q)
    (e : a * p =ᶠ[Y.large] q) : Y.ratio a * Y.value p = Y.value q := by
  refine Classical.epsilon_spec (p := fun x => ∀ p ∈ Y.ring, ∀ q ∈ Y.ring, Off Y.sites p → Off Y.sites q → a * p =ᶠ[Y.large] q →
    x * Y.value p = Y.value q) ?_ p x q y u w e
  obtain ⟨P, U, oP, Q, m, oQ, f⟩ := exists_fraction O Y.countable h o
  obtain ⟨z, -, -, i, -⟩ := Y.exists_inverse U oP
  refine ⟨Y.value Q * z, fun p x q y op oq e => ?_⟩
  obtain ⟨u, k, w, l, r⟩ := O.out U x.choose_spec
  obtain ⟨g, F, G⟩ := Y.exists_perm_off Y.countable (a := fun j => cond j P p) (b := fun j => cond j u w) (Bool.rec x ⟨_, U.mem⟩) (Bool.rec op oP)
    (Bool.rec ⟨_, l⟩ ⟨_, k.mem⟩)
  simp only [Bool.forall_bool, cond] at F G
  replace r : P * g • w =ᶠ[Y.large] p * g • u := by
    rw [← F.1, ← F.2]; exact r.mono fun _ r => by simpa using congr(g • $r)
  have hu : g • u ∈ Y.ring := ⟨_, (k.perm g).mem⟩
  have hw : g • w ∈ Y.ring := ⟨_, Y.perm_mem g l⟩
  have A := Y.value_congr (mul_mem ⟨_, U.mem⟩ hw) (mul_mem x hu) (oP.mul G.1) (op.mul G.2) r
  have B := Y.value_congr (mul_mem ⟨_, m⟩ hw) (mul_mem y hu) (oQ.mul G.1) (oq.mul G.2) <| by
    filter_upwards [e, f, r] with y e f r
    simp only [Pi.mul_apply, ← e, ← f, mul_assoc] at r ⊢; rw [r]
  rw [Y.value_mul ⟨_, U.mem⟩ hw oP G.1, Y.value_mul x hu op G.2] at A
  rw [Y.value_mul ⟨_, m⟩ hw oQ G.1, Y.value_mul y hu oq G.2] at B
  obtain ⟨t, -, j, -⟩ := Y.exists_inverse (k.perm g) G.2
  calc _ = Y.value Q * z * (Y.value p * Y.value (g • u)) * t := by simp [mul_assoc, j]
    _ = _ := by rw [← A, mul_assoc _ z, ← mul_assoc z, i, one_mul, B, mul_assoc, j, mul_one]

theorem ratio_eq (h : a ∈ Y.forms D) (o : Off Y.sites a) : Y.ratio a = Y.value a := by
  simpa using ratio_mul_value O (Forms.isFraction h) o (one_mem _) ⟨_, h⟩ .one o (by simp)

omit O in
theorem value_cancel {x y} (h : Y.Unital p) (o : Off Y.sites p) (e : x * Y.value p = y * Y.value p) : x = y := by
  obtain ⟨t, -, j, -⟩ := Y.exists_inverse h o
  simpa [mul_assoc, j] using congr($e * t)

abbrev localise : Source n K Λ where
  toForms := O.forms
  toJets := Y.toJets
  metric := Y.metric
  gauss_metric := Y.gauss_metric
  mean := Y.mean
  ae_le := Y.ae_le
  height_eq := Y.height_eq
  value := Y.ratio
  value_add := fun {a b} ⟨D, h⟩ ⟨E, k⟩ x y => by
    replace h := O.forms.forms_mono (le_sup_left (b := E)) h
    replace k := O.forms.forms_mono (le_sup_right (a := D)) k
    obtain ⟨p, u, o, w⟩ := O.exists_denominator (a := fun j => cond j a b) (D := fun _ => D ⊔ E) Y.countable (Bool.rec k h) (Bool.rec y x)
    obtain ⟨⟨q, m, i, e⟩, r, l, j, f⟩ := And.intro (w true) (w false)
    refine value_cancel u o ?_
    rw [add_mul, ratio_mul_value O h x ⟨_, u.mem⟩ ⟨_, m⟩ o i e, ratio_mul_value O k y ⟨_, u.mem⟩ ⟨_, l⟩ o j f, ← Y.value_add ⟨_, m⟩ ⟨_, l⟩ i j]
    exact ratio_mul_value O (add_mem h k) (x.add y) ⟨_, u.mem⟩ ⟨_, add_mem m l⟩ o (i.add j) (add_mul a b p ▸ e.add f)
  value_mul := fun {a b} ⟨D, h⟩ ⟨E, k⟩ x y => by
    have z := O.forms.mul_mem h k
    obtain ⟨p, u, o, w⟩ := O.exists_denominator (a := fun j => cond j (a * b) b) (D := fun j => cond j (D + E) E) Y.countable (Bool.rec k z)
      (Bool.rec y (x.mul y))
    obtain ⟨⟨q, m, i, e⟩, r, l, j, f⟩ := And.intro (w true) (w false)
    refine value_cancel u o ?_
    rw [mul_assoc, ratio_mul_value O z (x.mul y) ⟨_, u.mem⟩ ⟨_, m⟩ o i e, ratio_mul_value O k y ⟨_, u.mem⟩ ⟨_, l⟩ o j f,
      ratio_mul_value O h x ⟨_, l⟩ ⟨_, m⟩ j i (.trans (.mul .rfl f.symm) (mul_assoc a b p ▸ e))]
  value_const o := (ratio_eq O (Y.const_mem _) fun _ => o).trans (Y.value_const o)
  value_perm := fun {a g} ⟨D, h⟩ x f => by
    obtain ⟨p, u, o, q, m, i, e⟩ := exists_fraction O Y.countable h x
    refine value_cancel (u.perm g) (o.perm f) ?_
    rw [ratio_mul_value O (O.forms.perm_mem g h) (x.perm f) ⟨_, (u.perm g).mem⟩ ⟨_, Y.perm_mem g m⟩ (o.perm f) (i.perm f)
      (e.mono fun _ e => by simpa using congr(g • $e)), Y.value_perm ⟨_, m⟩ i f, Y.value_perm ⟨_, u.mem⟩ o f,
      ← ratio_mul_value O h x ⟨_, u.mem⟩ ⟨_, m⟩ o i e, smul_mul']
  lenIn_value := fun v s t ⟨D, h⟩ x => by
    obtain ⟨p, u, o, q, m, i, e⟩ := exists_fraction O Y.countable h x
    refine .trans ?_ ((Y.lenIn_value v s t ⟨_, m⟩ i).trans ((Y.list v).length_eq_of_lattice (u.lattice_eq e) s t).symm)
    simp [← ratio_mul_value O h x ⟨_, u.mem⟩ ⟨_, m⟩ o i e, lenIn, Bop.lattice_mul_unit (Y.lattice_value u o v)]
  rank_value := fun v ⟨D, h⟩ x => by
    obtain ⟨p, u, o, q, m, i, e⟩ := exists_fraction O Y.countable h x
    refine (Bop.rank_eq_of_lattice ?_).trans ((Y.rank_value v ⟨_, m⟩ i).trans
      ((Y.mean v).congr_ae (((u.lattice_eq e).filter_mono (Y.ae_le v)).mono fun _ e => Bop.rank_eq_of_lattice e.symm)))
    simp [← ratio_mul_value O h x ⟨_, u.mem⟩ ⟨_, m⟩ o i e, Bop.lattice_mul_unit (Y.lattice_value u o v)]
  len_jets := fun v E s t ⟨D, h⟩ x => by
    obtain ⟨p, u, o, q, m, i, e⟩ := exists_fraction O Y.countable h x
    simpa only [← ratio_mul_value O h x ⟨_, u.mem⟩ ⟨_, m⟩ o i e, Pi.mul_apply, map_mul, act_mul, Y.act_jets u o, lenIn,
      Bop.lattice_mul_unit (Y.lattice_value u o v)] using Y.len_jets v E s t ⟨_, m⟩ i
  maximum v h x l := by
    obtain ⟨p, u, o, q, m, i, e⟩ := exists_fraction O Y.countable h x
    have := l.mul (Bop.deep_iff.2 (Y.lattice_value u o v).le) (add_zero _).ge
    rw [← Pi.mul_apply, ratio_mul_value O h x ⟨_, u.mem⟩ ⟨_, m⟩ o i e] at this
    filter_upwards [Y.maximum v m i this, u.lattice_eq e] with y l e using (Bop.norm_eq_of_lattice e).trans_le l
  exists_act {D E a} h x := by
    obtain ⟨p, u, o, q, m, i, e⟩ := exists_fraction O Y.countable h x
    obtain ⟨z, -, j, -, B⟩ := Y.exists_inverse u o
    have := (Y.carries m i).comp (B D).choose_spec
    rw [← ratio_mul_value O h x ⟨_, u.mem⟩ ⟨_, m⟩ o i e, mul_assoc, j, mul_one] at this
    exact ⟨_, this⟩

theorem localise_act (h : a ∈ Y.forms (E - D)) (o : Off Y.sites a) : (localise O).act D E a = Y.act D E a :=
  (localise O).act_eq (show Y.Carries (Y.ratio a) D E _ from ratio_eq O h o ▸ Y.carries h o)

theorem localise_integral {v} (h : (Y.list v).Integral D a) : ((localise O).list v).Integral D a := ⟨Forms.isFraction h.mem, h.le⟩

theorem integral_of_fraction {v} (h : ((localise O).list v).Integral D a) (u : Y.Unital p) (m : q ∈ Y.forms D) (e : a * p =ᶠ[Y.large] q) :
    (Y.list v).Integral D q := ⟨m, (h.of_lattice (Forms.isFraction m) (u.lattice_eq e)).le⟩

theorem localise_sections {v} (H : (Y.list v).Sections) : ((localise O).list v).Sections := by
  intro J A ι _ _ _ D F E X c θ ε S e t s x i
  obtain ⟨p, u, o, w⟩ := O.exists_denominator (α := A × J) Y.countable (fun j => (i j.1 j.2).1.mem) fun j => (i j.1 j.2).2
  choose q m k f using fun a j => w (a, j)
  obtain ⟨z, l, j, -, B⟩ := Y.exists_inverse u o
  choose B b using B
  have G (a j) : (Y.act (D j) (F a) (q a j)).comp (B (D j)) = (localise O).act (D j) (F a) (c a j) :=
    ((Y.carries (m a j) (k a j)).comp (b _)).eq ((localise O).carries (i a j).1.mem (i a j).2) v <| by
      rw [← ratio_mul_value O (i a j).1.mem (i a j).2 ⟨_, u.mem⟩ ⟨_, m a j⟩ o (k a j) (f a j), mul_assoc, ‹_ * z = 1›, mul_one]
  obtain ⟨y, I, w⟩ := H (E := E) (X := fun j => (B (D j)).comp (X j)) e t s (fun j => by
    grw [act_comp, x j, lattice_eq, lattice_eq]; simpa using (b _).act_le (t := 0) (Bop.deep_iff.2 (by simp [l])))
    fun a j => ⟨integral_of_fraction O (i a j).1 u (m a j) (f a j), k a j⟩
  refine ⟨fun j => p * y j, fun j => ⟨localise_integral O ((u.integral _).mul (I j).1 (zero_add _)), o.mul (I j).2⟩, fun a => ?_⟩
  have d : (Y.list v).depth (F a) (θ a) (∑ j, q a j * y j) = ((localise O).list v).depth (F a) (θ a) (∑ j, c a j * (p * y j)) :=
    (Y.list v).length_congr ((eventually_all.2 (f a)).mono fun _ f => by simp [← f, mul_assoc])
  replace w := w a
  simp only [← Lin.Map.comp_assoc, G, d, lattice_eq, frame_eq] at w ⊢
  exact w.imp_right fun w M l r => w M l fun x i o =>
    localise_act O (D := F a) (E := F a + E a) (by simpa using i.mem) o.left ▸ r x (localise_integral O i) o

theorem localise_saturated {v} (L : (Y.list v).Limits) (U : (Y.list v).Units) : ((localise O).list v).Saturated := by
  intro J _ D E ε p q c f S 𝒰 e s hp hq t r
  choose F hf hc using r
  let Q (k) (j : Option J) := j.elim (p k) (q k)
  have i (k) : ∀ j : Option J, ((localise O).list v).Integral (j.elim 0 D + ε k • E) (Q k j) ∧ Off S (Q k j) :=
    Option.rec (by simpa [Q] using hp k) (hq k)
  obtain ⟨P, u, o, w⟩ := O.exists_denominator (α := ℕ × Option J) s (fun j => (i j.1 j.2).1.mem) fun j => (i j.1 j.2).2
  choose R m k g using fun a j => w (a, j)
  let C (a : Option ℕ) (j : Option J) := a.elim (j.elim 1 0) fun a => j.elim (-f a) (c a)
  obtain ⟨x, I, o, T⟩ := Frames.List.Limits.ultra L (c := C) 𝒰 (fun _ => .univ) e (fun k j => integral_of_fraction O (i k j).1 u (m k j) (g k j))
    (fun | none, none => ⟨0, O.forms.const_mem 1⟩ | none, some _ => ⟨0, zero_mem (O.forms.forms 0)⟩
         | some a, none => ⟨_, neg_mem (hf a)⟩ | some a, some j => ⟨_, hc a j⟩) s
  have l (a k s t) : (Y.list v).length s t (∑ j, C a j * R k j) = (Y.list v).length s t (∑ j, C a j * Q k j) :=
    ((Y.list v).length_eq_of_lattice (u.lattice_eq ((eventually_all.2 (g k)).mono fun _ g => by simp [← g, add_mul, Finset.sum_mul, mul_assoc])) s t).symm
  simp only [l] at T
  have V := U (I none) (tendsto_nhds_unique (by simpa [C, Q] using T none 0 1) (show Tendsto (fun k => (Y.list v).length 0 1 (p k)) _ _ from t))
  obtain ⟨b, h, w, z, d⟩ := (Forms.isFraction V.mem).exists_inverse V.unit
  have B : O.forms.Unital b := ⟨h, d⟩
  refine ⟨fun j => x (some j) * b, fun j => ⟨(localise_integral O (I (some j))).mul (B.integral ((localise O).list v)) (add_zero _),
    (o k _).mul (w _ (o k _))⟩, fun a s t => ?_⟩
  convert T (some a) s t using 2
  · simp only [Fintype.sum_option, C, Q, Option.elim, neg_mul, neg_add_eq_sub]; rfl
  · refine ((Y.list v).length_eq_of_lattice (B.lattice_eq (z.mono fun y (z : x none y * b y = 1) => ?_)) s t).symm
    simp [C, sub_mul, Finset.sum_mul, mul_assoc, z, neg_add_eq_sub]

end SteinbergForms.Filling.Source
