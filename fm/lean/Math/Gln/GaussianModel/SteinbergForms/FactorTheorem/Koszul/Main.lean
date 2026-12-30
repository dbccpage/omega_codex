import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.ColourComplexExact

namespace SteinbergForms.Factor.Koszul

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Filter Topology Finset
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal

noncomputable section

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {μ ν ρ ρ' τ : σ → H → P → ℝ≥0} {n R : ℕ} {u v : ℤ}

def polys (L : Cuts K P H) (ρ : σ → H → P → ℝ≥0) : AddSubgroup L.Fun where
  carrier := {s | ∃ τ, Poly τ ∧ L.Le s (τ * ρ)}
  zero_mem' := ⟨_, .size 0, .zero⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c, (b.trans (mul_le_mul_left le_sup_left _)).add (d.trans (mul_le_mul_left le_sup_right _))⟩
  neg_mem' := fun ⟨_, a, b⟩ => ⟨_, a, b.neg⟩

def smalls (L : Cuts K P H) (R : ℕ) (u : ℤ) (ρ : σ → H → P → ℝ≥0) : AddSubgroup L.Fun where
  carrier := {s | ∃ τ, IsWeight τ ∧ L.Le s (τ * ρ) ∧ ∀ i g, ∀ z ∈ region P R, τ i g z ≤ size u i}
  zero_mem' := ⟨_, .const 0, .zero, by simp⟩
  add_mem' := fun ⟨τ, a, b, e⟩ ⟨ν, c, d, f⟩ => ⟨τ ⊔ ν, a.sup c, (b.trans (mul_le_mul_left le_sup_left _)).add
    (d.trans (mul_le_mul_left le_sup_right _)), fun i g z m => sup_le (e i g z m) (f i g z m)⟩
  neg_mem' := fun ⟨_, a, b, c⟩ => ⟨_, a, b.neg, c⟩

theorem mem_smalls {L : Cuts K P H} {s} (h : L.Le s τ) (w : IsWeight τ) (m : IsMetric ρ)
    (l : ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, τ i g z ≤ size u i * ρ i g z) : s ∈ smalls L R u ρ := by
  refine ⟨_, isWeight_ite (isNef_sz u).1 (w.div m) (region P R), h.mono fun R' => ?_, by simp +contextual [sz]⟩
  filter_upwards [l, m.eventually_pos R' L.bounded] with i l p g a z b
  simp only [Pi.mul_apply]; split_ifs with c
  exacts [l g a z c, (div_mul_cancel₀ _ (p g (subset_closure a) z b).ne').ge]

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H} {j j' j₂ : Cocycle σ P Γ} {p p' : Polarisation P Γ} {W B : Set H} {Φ : L.End}
  {r : ℝ≥0} {X : Row L n j μ} {φ : L.Fun} {F : ℕ → L.Fun}

theorem _root_.SteinbergForms.Factor.IsForm.mul {Ψ} (a : IsForm L j μ Φ) (b : IsForm L j' 1 Ψ) : IsForm L (j' * j) μ (Φ * Ψ) :=
  ⟨⟨a.continuous.comp b.continuous, fun m => (a.commute_only m).mul_right (b.commute_only m), fun m => (a.commute_mul m).mul_right (b.commute_mul m),
    fun w l => a.le w (by simpa using b.le w l)⟩, by simp [← mul_assoc, a.act, b.act]⟩

variable (X) in
theorem exists_projection : ∃ e : L.End, IsForm L 1 1 e ∧ (∀ Φ, (∀ a, Commute Φ (X.e a)) → Commute Φ e) ∧ (∀ s ∈ X.target, e s = s) ∧
    ∀ s, e s ∈ X.target := by
  suffices ∀ S : Finset (Fin n), ∃ e : L.End, IsForm L 1 1 e ∧ (∀ Φ, (∀ a, Commute Φ (X.e a)) → Commute Φ e) ∧ (∀ s ∈ X.target, e s = s) ∧
      ∀ s, ∀ a ∈ S, X.e a (e s) = e s by simpa [Row.mem_target] using this univ
  refine Finset.induction ⟨1, isForm_one, by simp⟩ fun a S n ⟨e, l, c, f, k⟩ => ⟨X.e a * e, by simpa using (X.proj a).mul l,
    fun Φ h => (h a).mul_right (c Φ h), fun s m => by simp [f s m, Row.mem_target.1 m],
    fun s => forall_mem_insert .. |>.2 ⟨LinearMap.congr_fun (X.e_mul_e a) _, fun b m => ?_⟩⟩
  rw [Module.End.mul_apply, (X.commute (ne_of_mem_of_not_mem m n)).2.2.swap_apply, k s b m]

theorem _root_.SteinbergForms.Factor.IsForm.mem_locals [IsLamination P Γ H] (h : IsForm L j₂ ν Φ) (b : MeasurableSet B) (m : φ ∈ locals L B R j) :
    Φ φ ∈ locals L B R (j * j₂) := Koszul.mem_locals.2 fun γ e => by
  rw [h.act, ← map_sub, (h.commute_only (b.inter (L.measurable_smul b γ))).swap_apply, Koszul.mem_locals.1 m γ e, map_zero]

namespace Setting

variable [IsLamination P Γ H] {C : Colouring p W} (h : Setting X C B R r)

def reps (j' : Cocycle σ P Γ) (w : IsWeight ρ) (u : ℤ) : AddSubgroup ((ℕ → L.Fun) × L.Fun) where
  carrier := {x | ∃ s φ, (x.1, s) ∈ (h.family.global j' w).reps (copies ..) h.slots u ∧ φ ∈ X.target ∧ φ ∈ polys L.toCuts (ρ * X.weight ^ n) ∧
    x.2 - φ ∈ smalls L.toCuts R u (ρ * X.weight ^ n) ∧ ∀ a, ∀ᶠ k in atTop, Lifts C a L k (j' * j ^ n) φ (s (a.castAdd n) k)}
  zero_mem' := ⟨0, 0, zero_mem _, by simp [Lifts.zero]⟩
  add_mem' := fun ⟨s, φ, a, b, c, d, e⟩ ⟨s', φ', a', b', c', d', e'⟩ => ⟨s + s', φ + φ', (add_mem a a' :), add_mem b b', add_mem c c',
    by simpa [add_sub_add_comm] using add_mem d d', fun a => ((e a).and (e' a)).mono fun _ e => e.1.add e.2⟩
  neg_mem' := fun ⟨s, φ, a, b, c, d, e⟩ => ⟨-s, -φ, (neg_mem a :), neg_mem b, neg_mem c, by simpa [neg_add_eq_sub] using neg_mem d,
    fun a => (e a).mono fun _ e => by simpa using Lifts.zero.sub e⟩

theorem isNef_weight (h : Setting X C B R r) : IsNef (X.weight ^ n) := ((isNef_sz _).mul h.nef).pow n

theorem keeps_weight (h : Setting X C B R r) (q : j'.Keeps ρ) : (j' * j ^ n).Keeps (ρ * X.weight ^ n) :=
  q.mul ((h.keeps.mul_left (.const _)).pow n)

theorem mem_slots {c} (m : c ∈ h.slots \ copies ..) : ∃ a, C.Z a ⊆ B ∧ a.castAdd n = c := by
  simpa using (mem_union.1 (mem_sdiff.1 m).1).resolve_left (mem_sdiff.1 m).2

theorem lift_mem {a s} (w : IsWeight ρ) (q : j'.Keeps ρ) (t : Tame {z | r < rel C a z} u τ) (m : φ ∈ X.target)
    (l : L.Le (L.only (C.Z a) φ) (τ * (ρ * X.weight ^ n))) (e : ∀ᶠ k in atTop, Lifts C a L k (j' * j ^ n) φ (s k)) :
    s ∈ (h.family.global j' w).M (insert (a.castAdd n) (copies ..)) u := by
  have z := C.measurable a
  refine (h.isColour a).lift_mem (m := z) (y := fun _ => L.only (C.Z a) φ) (by simp) h.lt_one q ⟨τ, t, .of_forall fun k =>
    ⟨by simp [Cuts.only_only z z], h.mem_ball.2 ⟨mul_assoc τ .. ▸ l, Row.mem_target.2 fun b => ?_⟩⟩⟩ (e.mono fun k e => ?_)
  · rw [← ((X.proj b).commute_only z).swap_apply, Row.mem_target.1 m]
  · simpa only [cc_copies, Lifts, term, Module.End.mul_apply, Cuts.only_mul _ (isMult_peakPow ..), Cuts.only_only z z, Set.inter_self] using e

theorem exists_rep (w : IsWide p'.ω ρ) (q : j'.Keeps ρ) (l : φ ∈ locals L B R (j' * j ^ n)) (m : φ ∈ X.target)
    (v : φ ∈ L.vanish (ρ * X.weight ^ n)) (u) : ∃ F, (F, φ) ∈ h.reps j' w.1 u ∧
      ∀ᶠ k in atTop, F k ∈ L.sections (j' * j ^ n) ⊓ X.target ∧ F k ∈ L.vanish (ρ * X.weight ^ n) := by
  lamination_instances P Γ H
  obtain ⟨E, x⟩ := (h.exact w q (N := #(copies C.m n) + 1) (by simp [copies])).exists_rep subset_union_left
  have N : IsNef (ρ * X.weight ^ n) := (w.isNef p'.ample).mul h.isNef_weight
  obtain ⟨ψ, ν, τ, a, b, c, d, t⟩ := exists_poly N v R (u - E)
  obtain ⟨e, form, -, fix, mem⟩ := exists_projection X
  replace c := (form.le (ρ := ν * _) (a.1.mul N.1) c).trans (one_mul _).le
  replace d := (form.le (ρ := τ * _) (b.mul N.1) d).trans (one_mul _).le
  rw [map_sub, fix φ m] at d
  have S (b) := (lifts C b L a).mono fun k s => s N.1 (h.keeps_weight q) c
  obtain ⟨t₀, T⟩ := a.tame (R := R) subset_rfl
  have M (b) := h.lift_mem (a := b) w.1 q ⟨a, T.2.mono fun _ T g z m => T g z (h.region b m)⟩ (mem ψ) (c.only (C.measurable b) (by simp)) (S b)
  obtain ⟨t₁, F, f, k⟩ := x t₀ (u - E) (Fin.append (fun b k => lift C b L k (j' * j ^ n) (e ψ)) 0)
    (fun _ m => by obtain ⟨b, -, rfl⟩ := h.mem_slots m; simpa using M b) fun _ m _ m' ne => by
      obtain ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩ := And.intro (h.mem_slots m) (h.mem_slots m')
      have := sub_mem (Norms.map_mem _ (c := x.castAdd n) (by simpa using ne) (M y))
        (insert_comm (x.castAdd n) (y.castAdd n) _ ▸ Norms.map_mem _ (c := y.castAdd n) (by simpa using ne.symm) (M x))
      rw [Fin.append_left, Fin.append_left, Family.mem_global]
      filter_upwards [this, cocycle h.lt_one h.region h.window h.measurable hx hy N (h.keeps_weight q) l a b c d t] with k s l
      refine ⟨s.1, ?_, s.2.2⟩
      convert l using 1
      · simp [(h.isColour _).q]
      · rw [Family.wt_insert _ (by simpa using ne), Family.wt_insert _ (by simp), wt_copies, (h.isColour _).μ, (h.isColour _).μ]; ring
  refine ⟨F, ⟨_, _, sub_add_cancel u E ▸ k, mem ψ, ⟨_, a, c⟩, ⟨τ, b, d, fun i g z m => (t i g z m).trans (by simp)⟩, by simpa only [Fin.append_left]⟩,
    Eventually.mono f fun k f => ?_⟩
  rw [cc_copies, mem_ball, mul_assoc] at f
  exact ⟨⟨f.1, f.2.2⟩, _, (isNef_sz _).1, f.2.1⟩

theorem self_mem (w : IsWeight ρ) (a : IsMetric (ρ * X.weight ^ n)) (q : j'.Keeps ρ) (m : φ ∈ L.sections (j' * j ^ n) ⊓ X.target) :
    (fun _ => φ, φ) ∈ h.reps j' w u := by
  obtain ⟨t, l⟩ := Label.exists_le_of_mem m.1 a (h.keeps_weight q)
  refine ⟨_, φ, Norms.self_mem_reps (t := ⌈t⌉) (Eventually.of_forall fun k => ?_), m.2, ⟨_, .size t, l⟩, by simp, fun a => .of_forall fun k => ?_⟩
  · rw [cc_copies, mem_ball, mul_assoc]; exact ⟨m.1, l.trans fun _ _ _ => mul_le_mul_left (size_mono (Int.le_ceil t)) _, m.2⟩
  · simpa only [Family.seq_apply, (h.isColour a).q] using lifts_scalar h.window m.1

theorem map_mem {w : IsWeight ρ} (w' : IsWeight ρ') (m : (F, φ) ∈ h.reps j' w u) (f : IsForm L j₂ ν Φ)
    (c : ∀ a, Commute Φ (X.Φ a) ∧ Commute Φ (X.e a)) (l : ν * ρ ≤ ρ') : (fun k => Φ (F k), Φ φ) ∈ h.reps (j' * j₂) w' u := by
  obtain ⟨s, ψ, a, b, ⟨η, x, x'⟩, ⟨τ, y, y', t⟩, e⟩ := m
  have le {s τ η} (a : IsWeight τ) (b : IsWeight η) (h : L.Le s (τ * (ρ * η))) : L.Le (Φ s) (τ * (ρ' * η)) :=
    (f.le (ρ := τ * (ρ * η)) (a.mul (w.mul b)) h).trans (by grw [← l]; exact le_of_eq (by ring))
  refine ⟨_, Φ ψ, Norms.map_mem_reps a (.pi fun k => Φ ∘ₗ .proj k) (fun d => LinearMap.ext fun _ => funext fun k => Commute.swap_apply (Φ := Φ) ?_ _)
    le_rfl fun S u x m => Eventually.mono m fun k m => ⟨?_, ?_, fun d o => ?_⟩,
    Row.mem_target.2 fun a => by rw [← (c a).2.swap_apply, Row.mem_target.1 b], ⟨η, x, le x.1 h.isNef_weight.1 x'⟩,
    ⟨τ, y, by simpa only [map_sub] using le y h.isNef_weight.1 y', t⟩, fun a => (e a).mono fun k e => mul_right_comm j' .. ▸ e.map f⟩
  · cases d using Fin.addCases <;> simp [family, c, (f.commute_colour ..).symm]
  · rw [Family.cc, mul_right_comm]; exact f.mem m.1
  · rw [Family.wt_mul]; exact le (isNef_sz u).1 (h.family.isNef_prod k S).1 (mul_assoc (sz u) ρ _ ▸ m.2.1)
  · refine (Commute.swap_apply (Φ := Φ) ?_ _).symm.trans (congrArg Φ (m.2.2 d o))
    cases d using Fin.addCases <;> simp [family, c]

theorem rep_zero (w : IsWide p'.ω ρ) (q : j'.Keeps ρ) : ∃ E : ℕ, ∀ u, ∀ x ∈ h.reps j' w.1 u, L.only B x.2 ∈ smalls L.toCuts R u (ρ * X.weight ^ n) →
    ∀ᶠ k in atTop, ∃ y ∈ X.image (j' * j ^ (n - 1)), L.Le (x.1 k - y) (sz (u + E) * (ρ * X.weight ^ n)) := by
  lamination_instances P Γ H
  refine ((h.exact w q (N := #(copies C.m n)) (by simp [copies])).rep_zero subset_union_left).imp ?_
  rintro E k u x ⟨s, φ, a, b, ⟨ν, c, d⟩, ⟨η, e, f, g⟩, l⟩ m
  obtain ⟨τ, v, m, t⟩ := sub_mem m (y := L.only B (x.2 - φ)) ⟨η, e, f.only h.measurable (by simp), g⟩
  rw [← map_sub, sub_sub_cancel] at m
  have M := (IsMetric.size (σ := σ) 0).sup_left c.1
  have M' := (IsMetric.size (σ := σ) u).sup_left v
  replace m := ((w.isNef p'.ample).mul h.isNef_weight).isSchwarz.le_inf M M'
    (d.only h.measurable fun _ => .of_forall fun _ _ _ _ _ => mul_le_mul_left le_sup_left _) (m.trans fun _ _ _ => mul_le_mul_left le_sup_left _)
  obtain ⟨t₀, z, Z, k⟩ := k u _ a fun _ o => by
    obtain ⟨a, sub, rfl⟩ := h.mem_slots o
    refine h.lift_mem w.1 q ⟨(c.sup (.size 0)).mono (M.inf M').1 (.of_forall fun _ _ _ => inf_le_left),
      .of_forall fun i g z m => inf_le_of_right_le (sup_le (t i g z (h.region a m)) le_rfl)⟩ b ?_ (l a)
    rw [← Set.inter_eq_left.2 sub, ← Cuts.only_only (C.measurable a) h.measurable]; exact m.only (C.measurable a) (by simp)
  filter_upwards [k, (eventually_all_finset (copies C.m n)).2 fun c _ => Z _ (erase_subset c _)] with k a Z
  refine ⟨_, ?_, mul_assoc _ ρ _ ▸ (h.mem_ball.1 a.2).1⟩
  rw [Family.kos_seq]
  refine kos_mem fun c m => ?_
  obtain ⟨x, -, y⟩ := Z c m
  rw [Family.cc, prod_eq_pow_card (b := j) fun d m => by obtain ⟨d, -, rfl⟩ := Finset.mem_map.1 (mem_of_mem_erase m); simp [family],
    card_erase_of_mem m] at x
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 m
  refine Submodule.mem_iSup_of_mem c ⟨_, ⟨by simpa only [copies, card_map, card_fin, SetLike.mem_coe] using x, ?_⟩, by simp [family, copies]⟩
  simp only [SetLike.mem_coe, Submodule.mem_iInf]
  exact fun b n => by simpa [family, copies] using y (.natAdd _ b) (by simpa [copies])

variable {ι κ : Type} [Finite ι] [Fintype κ]

include h in
theorem solve (w : IsWide p'.ω ρ) (q : j'.Keeps ρ) (q₂ : j₂.Keeps ν) (nν : IsNef ν) (a : IsMetric ρ) (b : IsMetric ν) (c : IsMetric μ)
    {θ : κ → L.End} (f : ∀ c, IsForm L j₂ ν (θ c)) (o : ∀ c a, Commute (θ c) (X.Φ a) ∧ Commute (θ c) (X.e a)) {J : ι → σ → H → P → ℝ≥0}
    (hJ : ∀ i, IsWide p'.ω (ρ * ν * J i) ∧ (1 : Cocycle σ P Γ).Keeps (J i) ∧ J i ≤ 1) {G : ι → L.Fun}
    (hG : ∀ i, G i ∈ L.sections (j' * j₂ * j ^ n) ⊓ X.target)
    (s : ∀ u : ℤ, ∃ φ : κ → L.Fun, (∀ c, φ c ∈ locals L B R (j' * j ^ n) ∧ L.only .univ (φ c) = φ c) ∧
      ∀ i, ∃ ψ ∈ locals L B R (j' * j₂ * j ^ n) ⊓ L.vanish (J i), L.only B (G i - ∑ c, θ c (φ c) - ψ) ∈ smalls L.toCuts R u 1) :
    G ∈ closure {G | ∃ F : κ → L.Fun, (∀ c, F c ∈ L.sections (j' * j ^ n) ⊓ X.target) ∧
      ∀ i, G i - ∑ c, θ c (F c) ∈ X.image (j' * j₂ * j ^ (n - 1)) ⊔ L.sections (j' * j₂ * j ^ n) ⊓ L.vanish (J i)} := by
  lamination_instances P Γ H
  have w₂ : IsWide p'.ω (ρ * ν) := w.mul_right nν
  have W : IsMetric (X.weight ^ n) := ((IsMetric.size _).mul c).pow n
  have M : IsMetric (ρ * ν * X.weight ^ n) := (a.mul b).mul W
  have V {τ J : σ → H → P → ℝ≥0} (m : IsMetric τ) : L.vanish J ≤ L.vanish (τ * J) := Cuts.vanish_le m.inv.1 fun R =>
    (m.eventually_pos R L.bounded).mono fun i k g a z b => (inv_mul_cancel_left₀ (k g (subset_closure a) z b).ne' _).ge
  obtain ⟨E, zero⟩ := h.rep_zero w₂ (q.mul q₂)
  obtain ⟨t, T⟩ := ((tendsto_intCast_atBot_iff.2 tendsto_id).eventually (M.eventually_ge R L.bounded)).exists
  obtain ⟨e, form, comm, fix, mem⟩ := exists_projection X
  suffices ∀ u : ℤ, ∃ G' ∈ _, ∀ i, L.Le (G i - (G' : ι → L.Fun) i) (sz (u + E) * (ρ * ν * X.weight ^ n)) by
    choose G' m l using this
    refine mem_closure_of_tendsto (b := atBot) (f := G') (tendsto_pi_nhds.2 fun i => ?_) (.of_forall m)
    simpa using (Cuts.tendsto_zero_of_le M.1 (l · i) (tendsto_intCast_atBot_iff.2 (tendsto_atBot_add_const_right _ _ tendsto_id))).const_sub (G i)
  intro u
  choose φ l ψ m S using s (u + t)
  choose F x x' using fun c => h.exists_rep (φ := e (φ c)) w q (by simpa using form.mem_locals h.measurable (l c).1) (mem _)
    (by simpa using V (J := 1) (τ := ρ * X.weight ^ n) (a.mul W) (Cuts.mem_vanish_one.2 (by rw [(form.commute_only .univ).swap_apply, (l c).2]))) u
  choose F' y y' using fun i => h.exists_rep (φ := e (ψ i)) (hJ i).1 ((q.mul q₂).mul_right (hJ i).2.1)
    (by simpa using form.mem_locals h.measurable (m i).1) (mem _) (by
      obtain ⟨τ, v, k⟩ := mul_right_comm (ρ * ν) .. ▸ V M (m i).2
      exact ⟨τ, v, (form.le (v.mul ((hJ i).1.1.mul W.1)) k).trans (one_mul _).le⟩) u
  have Z (i) := zero u _ (sub_mem (sub_mem (h.self_mem w₂.1 M (q.mul q₂) (hG i))
    (sum_mem (t := univ) fun c _ => h.map_mem w₂.1 (x c) (f c) (o c) (mul_comm ..).le))
    (mul_one (j' * j₂) ▸ h.map_mem w₂.1 (y i) isForm_one (by simp) (by grw [(hJ i).2.2]; simp))) <| by
      obtain ⟨τ, v, k, b⟩ := S i
      refine mem_smalls (τ := τ) ?_ v M (T.mono fun i T g m z r => by grw [b i g z r, ← T g (subset_closure m) z r]; simp [size_add])
      convert form.le v (mul_one τ ▸ k) using 1
      · simp [Prod.snd_sum, ← (form.commute_only h.measurable).swap_apply, fix _ (hG i).2, fun c => (comm _ fun a => (o c a).2).swap_apply]
      · simp
  obtain ⟨k, x', y', Z⟩ := ((eventually_all.2 x').and ((eventually_all.2 y').and (eventually_all.2 Z))).exists
  choose z Z Z' using Z
  refine ⟨fun i => ∑ c, θ c (F c k) + (z i + F' i k), ⟨(F · k), fun c => (x' c).1, fun i => ?_⟩, fun i => ?_⟩
  · rw [add_sub_cancel_left]
    exact Submodule.add_mem_sup (Z i) ⟨(y' i).1.1, Cuts.vanish_le M.1 (fun _ => .of_forall fun _ _ _ _ _ => (mul_right_comm ..).le) (y' i).2⟩
  · simpa [Prod.fst_sum, sub_sub, add_comm (z i), add_assoc] using Z' i

end Setting

end

end SteinbergForms.Factor.Koszul
