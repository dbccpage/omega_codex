import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.UnitAbsorption
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.FactorwiseInequality
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GeneralConstants

noncomputable section

namespace SteinbergForms.Tame

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub
open SteinbergRankThree (Bop)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_mem)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {𝒦 : Kernels Y} {𝒰 : Ultrafilter ℕ} {t e e' c ε : ℝ}
  {r r' : ℕ → Y.Pt → Bop K}

variable (Y) in
structure Ops (r : ℕ → Y.Pt → Bop K) : Prop where
  off (i) : Off Y.sites (r i)
  bounded (i) : ∃ L, ∀ y, (r i y).Deep L

theorem Ops.mul (h : Ops Y r) (k : Ops Y r') : Ops Y (r * r') :=
  ⟨fun i => (h.off i).mul (k.off i), fun i => have ⟨_, a⟩ := h.bounded i; have ⟨_, b⟩ := k.bounded i; ⟨_, fun y => (a y).mul (b y) le_rfl⟩⟩

theorem diag_le {a : Bop K} (o : a.On Y.sitesᶜ) (d : a.Deep c) : (diag _ (Bop.val a)).act (Λ Y t) ≤ twist c (Λ Y t) := o.act_diag_le (lies_Λ (by simp) t) d

theorem Kernels.le_preimage {a : Bop K} {y ψ} (o : a.On Y.sitesᶜ) : 𝒦.Z y ψ t ≤ (diag _ (Bop.val a)).preimage (𝒦.Z y ψ t) := fun _ m =>
  Lin.Map.mem_preimage.2 (diag_mem (On.indep (𝒦.on ..) o disjoint_compl_right) m)

namespace Kernels.Stage

variable (σ : 𝒦.Stage 𝒰 t) (v : Y.Vertex)

abbrev Fam := σ.I → Y.Pt → K.Mod (Fin (Y.dim (wt n t)))

variable {σ} {X X' A B : σ.Fam}

def tw (c : ℝ) : SupBotHom σ.Fam σ.Fam := ⟨⟨fun X p y => twist c (X p y), fun _ _ => by ext : 2; simp⟩, by ext : 2; simp⟩

def sm (r : ℕ → Y.Pt → Bop K) : SupBotHom σ.Fam σ.Fam :=
  ⟨⟨fun X p y => (diag _ (Bop.val (r (σ.i p) y))).act (X p y), fun _ _ => by ext : 2; simp [act_sup]⟩, by ext : 2; simp⟩

@[simp] theorem tw_apply (p y) : tw c X p y = twist c (X p y) := rfl

@[simp] theorem familySmul_apply (p y) : sm r X p y = (diag _ (Bop.val (r (σ.i p) y))).act (X p y) := rfl

@[simp] theorem tw_zero : tw 0 X = X := by ext : 2; simp

@[simp] theorem tw_tw : tw c (tw e X) = tw (c + e) X := by ext : 2; simp

@[simp] theorem familySmul_twist : sm r (tw c X) = tw c (sm r X) := by ext : 2; simp

@[simp] theorem familySmul_familySmul : sm r (sm r' X) = sm (r * r') X := by ext : 2; simp

def Bounded (X : σ.Fam) : Prop := ∀ᶠ p in σ.l, ∀ y, X p y ≲ Λ Y t

namespace Bounded

protected theorem tw (h : Bounded X) (c) : Bounded (tw c X) := by simpa [Bounded] using h

protected theorem sm (h : Bounded X) (o : Ops Y r) : Bounded (sm r X) := h.mono fun p h y =>
  have ⟨_, d⟩ := o.bounded (σ.i p); within_twist_iff.1 (((h y).act _).trans_le (diag_le (o.off _ y) (d y)))

theorem sup {J : Type} {X : J → σ.Fam} (h : ∀ j, Bounded (X j)) (s : Finset J) : Bounded (s.sup X) :=
  (s.eventually_all.2 fun j _ => h j).mono fun _ h y => by simpa using fun j m => h j m y

end Bounded

def IsNearlyContainedFamily (e : ℝ) (X X' : σ.Fam) : Prop := ∀ ε > 0, ∀ S : ℕ → ℝ, ∀ᶠ p in σ.l, ∃ E : Y.Pt → K.Sub _,
  (v.mean fun y => exc (E y) (𝒦.Z y (σ.ψ p) t)) ≤ (e + ε) * 𝒦.ν (σ.ψ p) ∧ ∀ y, twist ε (X p y) ≤ X' p y ⊔ twist (S (σ.i p)) (Λ Y t) ⊔ sub (E y)

variable {v}

variable (σ) in
theorem cells {P : 𝒦.Cell → Prop} (h : ∀ᶠ ψ in 𝒦.thin, P ψ) : ∀ᶠ p in σ.l, P (σ.ψ p) := σ.thin (P := fun _ _ _ _ => P) (by simp [h])

variable (σ) in
theorem indices {P : ℝ → ℕ → Prop} (h : ∀ η > 0, ∀ᶠ i in 𝒰, P η i) : ∀ᶠ p in σ.l, P (σ.η p) (σ.i p) := σ.thin (P := fun η i _ _ _ => P η i) (by simpa)

variable (σ) in
theorem exists_cells {A : ℕ → ℝ → _ → Prop} {B : ℕ → ℝ → ℝ → _ → _ → Prop}
    (h : ∀ S : ℕ → ℝ, ∀ᶠ p in σ.l, A (σ.i p) (σ.s p) (σ.a p) ∧ B (σ.i p) (S (σ.i p)) (σ.s p) (σ.a p) (σ.ψ p)) :
    ∀ᶠ i in 𝒰, ∀ S, ∃ s a, A i s a ∧ ∃ᶠ ψ in 𝒦.thin, B i S s a ψ := by
  by_contra no
  simp only [← Ultrafilter.eventually_not, not_forall, not_exists, not_and, not_frequently, ← eventually_imp_distrib_left] at no
  obtain ⟨S, no⟩ := skolem.1 no
  obtain ⟨p, a, b⟩ := ((h S).and (σ.thin (P := fun _ i s a ψ => A i s a → ¬B i (S i) s a ψ) fun _ _ => no)).exists
  exact b a.1 a.2

namespace IsNearlyContainedFamily

theorem of_le (h : ∀ ε > 0, ∀ᶠ p in σ.l, ∀ y, twist ε (X p y) ≤ X' p y) : IsNearlyContainedFamily v 0 X X' := fun ε e _ => by
  filter_upwards [h ε e, σ.cells 𝒦.pos] with p h q using ⟨⊥, by simpa [exc] using (mul_pos e q).le, fun y => (h y).trans (by simp)⟩

theorem _root_.LE.le.near (h : X ≤ X') : IsNearlyContainedFamily v 0 X X' := of_le fun _ e => .of_forall fun p y => (twist_le _ e.le).trans (h p y)

theorem pair (h : IsNearlyContainedFamily v e X X') (k : IsNearlyContainedFamily v e' A B) (p : 0 < ε) (S : ℕ → ℝ) : ∀ᶠ p in σ.l, ∃ E : Y.Pt → K.Sub _,
    (v.mean fun y => exc (E y) (𝒦.Z y (σ.ψ p) t)) ≤ (e + e' + ε) * 𝒦.ν (σ.ψ p) ∧ ∀ y,
      twist (ε / 2) (X p y) ≤ X' p y ⊔ twist (S (σ.i p)) (Λ Y t) ⊔ sub (E y) ∧ twist (ε / 2) (A p y) ≤ B p y ⊔ twist (S (σ.i p)) (Λ Y t) ⊔ sub (E y) := by
  filter_upwards [h _ (half_pos p) S, k _ (half_pos p) S] with p ⟨E, a, h⟩ ⟨F, b, k⟩
  refine ⟨fun y => E y ⊔ F y, ?_, fun y => ⟨(h y).trans (by gcongr; simp), (k y).trans (by gcongr; simp)⟩⟩
  exact (v.mean.mono fun y => excess_sup_le₂ ..).trans (by rw [Weight.map_add]; linarith)

protected theorem trans (h : IsNearlyContainedFamily v e X A) (k : IsNearlyContainedFamily v e' A B) (eq : e + e' = c := by simp) : IsNearlyContainedFamily v c X B := fun ε p S =>
  (h.pair k p S).mono fun _ ⟨E, a, h⟩ => ⟨E, eq ▸ a, fun y => by
    grw [← add_halves ε, ← twist_twist, (h y).1, Hom.map_sup, Hom.map_sup, (h y).2, twist_le _ (half_pos p).le, twist_le _ (half_pos p).le]; order⟩

theorem left (h : IsNearlyContainedFamily v 0 X A) (k : IsNearlyContainedFamily v e A B) : IsNearlyContainedFamily v e X B := h.trans k

theorem right (h : IsNearlyContainedFamily v e X A) (k : IsNearlyContainedFamily v 0 A B) : IsNearlyContainedFamily v e X B := h.trans k

theorem sup {J : Type} {X : J → σ.Fam} {s : Finset J} (h : ∀ j ∈ s, IsNearlyContainedFamily v 0 (X j) A) : IsNearlyContainedFamily v 0 (s.sup X) A :=
  Finset.sup_induction (p := (IsNearlyContainedFamily v 0 · A)) bot_le.near (fun _ h _ k ε p S => (h.pair k p S).mono fun _ ⟨E, a, h⟩ =>
    ⟨E, by simpa using a, fun y => (twist_le_twist (half_le_self p.le) le_rfl).trans (by simpa using h y)⟩) h

theorem sups {J : Type} {X A : J → σ.Fam} {s : Finset J} (h : ∀ j ∈ s, IsNearlyContainedFamily v 0 (X j) (A j)) : IsNearlyContainedFamily v 0 (s.sup X) (s.sup A) :=
  sup fun j m => (h j m).right (Finset.le_sup m).near

protected theorem sm (h : IsNearlyContainedFamily v e X A) (o : Ops Y r) : IsNearlyContainedFamily v e (sm r X) (sm r A) := fun ε p S => by
  choose L d using o.bounded
  refine (h ε p (S - L)).mono fun p ⟨E, a, h⟩ => ⟨fun y => (diag _ (Bop.val (r (σ.i p) y))).image (E y), (v.mean.mono fun y => ?_).trans a, fun y => ?_⟩
  · rw [← FilledFibreForms.excess_preimage₄]; gcongr; exact 𝒦.le_preimage (o.off _ y)
  · grw [familySmul_apply, ← act_twist, h y, act_sup, act_sup, act_twist, diag_le (o.off _ y) (d ..)]; simp

protected theorem tw (h : IsNearlyContainedFamily v e X A) (c) : IsNearlyContainedFamily v e (tw c X) (tw c A) := fun ε p S =>
  (h ε p (S · - c)).mono fun _ ⟨E, a, h⟩ => ⟨E, a, fun y => by grw [tw_apply, twist_comm, h y]; simp⟩

theorem of_forall (h : ∀ ε > 0, IsNearlyContainedFamily v e (tw ε X) A) : IsNearlyContainedFamily v e X A := fun ε p S => by
  filter_upwards [h _ (half_pos p) _ (half_pos p) S, σ.cells 𝒦.pos] with _ ⟨E, a, h⟩ q using ⟨E, a.trans (by gcongr; linarith), by simpa using h⟩

theorem nakayama (h : IsNearlyContainedFamily v e X (A ⊔ tw c X)) (b : Bounded X) (pos : 0 < c) : IsNearlyContainedFamily v e X A := fun ε p S => by
  obtain ⟨δ, d, l⟩ := exists_between (lt_min p pos)
  rw [lt_min_iff] at l
  filter_upwards [h δ d S, b, σ.cells 𝒦.pos] with p ⟨E, a, h⟩ b q
  refine ⟨E, a.trans (by grw [l.1]), fun y => ?_⟩
  set T := A p y ⊔ twist (S (σ.i p)) (Λ Y t) ⊔ sub (E y)
  replace h : twist δ (X p y) ≤ T ⊔ twist c (X p y) := (h y).trans (by simp only [T, Pi.sup_apply, tw_apply]; order)
  have k (j : ℕ) : twist δ (X p y) ≤ T ⊔ twist (j * (c - δ)) (twist δ (X p y)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine ih.trans (sup_le le_sup_left ((twist_le_twist le_rfl h).trans ?_))
      rw [Hom.map_sup, twist_twist, twist_twist]
      exact sup_le_sup (twist_le _ (mul_nonneg j.cast_nonneg (by linarith [l.2]))) (twist_le_twist (by push_cast; linarith) le_rfl)
  obtain ⟨s, w⟩ : twist δ (X p y) ≲ T := (by simpa using b y : _ ≲ twist _ _).trans_le (le_sup_of_le_left le_sup_right)
  obtain ⟨j, big⟩ := exists_lt_nsmul (sub_pos.2 l.2) s
  exact (twist_le_twist l.1.le le_rfl).trans ((k j).trans (sup_le le_rfl ((twist_le_twist (by simpa using big.le) le_rfl).trans w)))

theorem gap_le (h : IsNearlyContainedFamily v e X A) (x : Bounded X) (a : Bounded A) (p : 0 < ε) (S : ℕ → ℝ) :
    ∀ᶠ p in σ.l, (v.mean fun y => gap (𝒦.deep (σ.ψ p) y t (S (σ.i p))) ε (X p y) (A p y)) ≤ (e + ε) * 𝒦.ν (σ.ψ p) := by
  filter_upwards [h ε p S, x, a] with p ⟨E, l, h⟩ x a
  refine (v.mean.mono fun y => ?_).trans l
  grw [gap, deep, ← sup_assoc, Pure.gens_sup_sub _ _ _ (E y) (by within [x y, a y]), gens_of_le (h y), zero_add]

theorem of_gap (x : Bounded X)
    (h : ∀ ε > 0, ∀ S : ℕ → ℝ, ∀ᶠ p in σ.l, (v.mean fun y => gap (𝒦.deep (σ.ψ p) y t (S (σ.i p))) ε (X p y) (A p y)) ≤ (e + ε) * 𝒦.ν (σ.ψ p)) :
    IsNearlyContainedFamily v e X A := fun ε e S => by
  filter_upwards [h ε e S, x] with p h x
  choose E _ l r using fun y => exists_generators (twist ε (X p y)) (A p y ⊔ 𝒦.deep (σ.ψ p) y t (S (σ.i p))) (by within [x y])
  refine ⟨fun y => span (E y) ⊔ 𝒦.Z y (σ.ψ p) t, (v.mean.mono fun y => ?_).trans h, fun y => (l y).trans ?_⟩
  · grw [excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂, r, gap]
  · have := le_sub_span (E y)
    rw [deep, Hom.map_sup]; order

theorem congr (x : Bounded X) (o : Ops Y r) (o' : Ops Y r') (h : ∀ ε > 0, ∀ᶠ i in 𝒰, v.rank (r i - r' i) ≤ ε) : IsNearlyContainedFamily v 0 (sm r X) (sm r' X) := fun ε e _ => by
  filter_upwards [x, σ.indices fun _ _ => h ε e, σ.cells 𝒦.pos, σ.cells (𝒦.exc_le σ.pos)] with p x h q l
  have on := (o.off (σ.i p)).sub (o'.off (σ.i p))
  have oR := Y.on_frame (wt n t)
  refine ⟨fun y => Y.frame (wt n t) ⊓ (Bop.val ((r (σ.i p) - r' (σ.i p)) y)).range.pow _, ?_, fun y => ?_⟩
  · grw [zero_add, ← h, Frames.List.rank, ← Weight.mul_const]
    refine v.mean.mono fun y => ?_
    have := Lies.span (on y).lattice
    rw [Bop.span_lattice] at this
    grw [← Twigs.excess_inf_eq_of_le₂ inf_le_right, excess_inf_pow₃ (by sites) (by sites [𝒦.on y (σ.ψ p) t]), l y, mul_comm, Bop.rank]
    exact rk_nonneg _
  · have := span_le_iff.1 (congrArg (span ·) (diag_eq_smul (on y) (lies_Λ (Y := Y) (by simp) t) (lat_within_ball ..))).le
    replace := within_sub_iff.1 (((x y).act _).trans_le this)
    grw [twist_le _ e.le, familySmul_apply, ← add_sub_cancel (r' (σ.i p) y) (r _ y), _root_.map_add, _root_.map_add, act_add_le]
    exact sup_le_sup le_sup_left (this.trans (by rw [span_smul, span_lat, Bop.span_lattice]))

end IsNearlyContainedFamily

end Kernels.Stage

end SteinbergForms.Tame
