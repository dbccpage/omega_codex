import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Sections

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open FilledFibreForms

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {J A : Type} [Fintype J] {S T : Set Site}

omit [SteinbergRankThree.Datum] in
theorem FilledFibreForms.exists_sum_eq {L : Lin} {ι : Type} [Finite ι] {M : J → L.Sub ι} {x} (h : x ∈ Finset.univ.sup M) : ∃ y : J → _, (∀ j, y j ∈ M j) ∧ ∑ j, y j = x := by
  classical
  refine Finset.sup_induction (p := fun N : L.Sub ι => ∀ x ∈ N, ∃ y : J → _, (∀ j, y j ∈ M j) ∧ ∑ j, y j = x)
    (fun x m => ⟨0, by simp, by simp [mem_bot.1 m]⟩) (fun _ a _ b x m => ?_) (fun j _ x m => ⟨Pi.single j x, fun i => by by_cases e : i = j <;> simp [e, m], by simp⟩) x h
  obtain ⟨x, p, z, q, rfl⟩ := Lin.Sub.mem_sup.1 m
  obtain ⟨⟨x, p', rfl⟩, z, q', rfl⟩ := And.intro (a x p) (b z q)
  exact ⟨x + z, fun j => add_mem (p' j) (q' j), Finset.sum_add_distrib⟩

theorem Forms.exists_off_of (Y : Forms n K) {a} (P : (Y.Pt → Bop K) → (J → Y.Pt → Bop K) → Prop) (cS : S.Countable) (cT : T.Countable) (m : a ∈ Y.ring) (o : Off S a)
    (inv : ∀ (g : Equiv.Perm Site) a b, P a b → P (g • a) fun j => g • b j) (ring : ∀ b, P a b → ∀ j, b j ∈ Y.ring)
    (h : ∀ g : Equiv.Perm Site, Off T (g • a) → ∃ b, P (g • a) b) : ∃ b, P a b ∧ ∀ j, Off S (b j) := by
  obtain ⟨g, p⟩ := Y.exists_off cT m.choose_spec
  obtain ⟨b, h⟩ := h g p
  have h := inv g⁻¹ _ _ h
  rw [inv_smul_smul] at h
  obtain ⟨k, e, p⟩ := Y.exists_perm_off cS (fun _ : Unit => m) (fun _ => o) (ring _ h)
  exact ⟨_, e () ▸ inv k _ _ h, p⟩

namespace Frames.Vertex
variable {Y : Frames n K} (v : Y.Vertex) [v.Good] {D : J → Divisor n} {F : A → Divisor n} {c : A → J → Y.Pt → Bop K} {f : A → Y.Pt → Bop K} {t : A → ℝ}

theorem exists_solution [Finite A] (hc : ∀ i j, Y.Acts (D j) (F i) (c i j)) (k : J) {Z : K.Mod (Fin (Y.dim (D k)))}
    (h : ∀ z ∈ Z, ∃ x : ∀ j, Fin (Y.dim (D j)) → _, x k = z ∧ (∀ j, x j ∈ v.lattice (D j)) ∧ ∀ i, ∑ j, Y.app (D j) (F i) (c i j) (x j) ∈ twist (t i) (v.lattice (F i))) :
    ∃ s : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (s j) ∧ Off Y.sites (s j)) ∧ (∀ i, v.Vanishes (F i) (t i) (∑ j, c i j * s j)) ∧
      ∀ θ, len Z (twist θ (v.lattice (D k))) ≤ rk (Y.frame (D k)) * v.depth (D k) θ (s k) := by
  classical
  let π (j) : K.Map (Σ j, Fin (Y.dim (D j))) (Fin (Y.dim (D j))) := .ofMat (.pull fun i => ⟨j, i⟩)
  obtain ⟨X, e⟩ := exists_act_ball (M := (inter fun j => (π j).submodulePreimage (v.lattice (D j))) ⊓
      inter fun i => (∑ j, (Y.act (D j) (F i) (c i j)).comp (π j)).submodulePreimage (twist (t i) (v.lattice (F i)))) <| inf_le_left.trans_within <| by
    rw [← sigma_ball]; exact Within.inter fun j => by simpa [π, Lin.Map.submodulePreimage] using (v.bounded (D j)).comap _
  have l := e.le
  simp only [le_inf_iff, le_inter_iff, ← act_le_iff, ← act_comp] at l
  obtain ⟨s, hs, r⟩ := v.exists_forms (A := Option A) (F := (·.elim (D k) F)) (c := (·.elim (Pi.single k 1) c)) _ l.1 <|
    Option.rec (fun j => by obtain rfl | e := eq_or_ne j k; exacts [by simpa using .one le_rfl, by simpa [e] using .zero]) hc
  refine ⟨s, hs, fun i => (r (some i)).1 _ (le_trans (le_of_eq (congrArg (Lin.Map.act · _) (Lin.Map.ext fun x => ?_))) (l.2 i)), fun θ => ?_⟩
  · exact (Lin.Map.sum_apply ..).trans (Lin.Map.sum_apply (X x) _ fun j => (Y.act (D j) (F i) (c i j)).comp (π j)).symm
  have r : let B := rowImage (D k) (Pi.single k 1) fun j => (π j).comp X; B ≤ v.lattice (D k) →
      len B (twist θ (v.lattice (D k))) ≤ rk (Y.frame (D k)) * v.depth (D k) θ (∑ j, (Pi.single k 1 : J → Y.Pt → Bop K) j * s j) := (r none).2.2 θ
  rw [rowImage, Fintype.sum_eq_single k fun _ h => by simp [h], Fintype.sum_eq_single k fun _ h => by simp [h], Pi.single_eq_same, one_mul, act_comp,
    Y.act_self ((l.1 k).trans inf_le_left)] at r
  refine (len_mono_left (fun z m => ?_) _ (by within [l.1 k])).trans (r (l.1 k))
  obtain ⟨x, rfl, a, b⟩ := h z m
  rw [act_comp, e, mem_act]
  exact ⟨fun p => x p.1 p.2, by simpa [mem_preact, π, a, -preact_twist] using b, by simp [π]⟩

variable [Countable A] (hc : ∀ i j, Y.Acts (D j) (F i) (c i j)) (hf : ∀ i, Y.Acts 0 (F i) (f i))
section
include hc hf

theorem solve_near {H : Divisor n} (p : Ample H) (h : ∀ u : Finset A, ∀ δ > 0, ∃ ε ∈ Set.Ioc 0 δ, let E := ε • H; ∃ Z,
      (1 - δ) * rk (Y.frame E) ≤ len Z (twist 1 (v.lattice E)) ∧ ∀ z ∈ Z, z ∈ v.lattice E ∧ ∃ x : ∀ j, _, (∀ j, x j ∈ v.lattice (D j + E)) ∧
        ∀ i ∈ u, ∑ j, Y.app (D j + E) (F i + E) (c i j) (x j) - Y.app E (F i + E) (f i) z ∈ twist (t i) (v.lattice (F i + E))) :
    ∃ x : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (x j) ∧ Off Y.sites (x j)) ∧ ∀ i, v.Vanishes (F i) (t i) (∑ j, c i j * x j - f i) := by
  refine v.exists_of_fractions H Y.countable (fun i j => (hc i j).1) (fun i => by simpa using (hf i).1) fun u δ d => ?_
  obtain ⟨ε, e, Z, l, h⟩ := h u δ d
  obtain ⟨s, a, b, k⟩ := v.exists_solution (J := Option J) (A := u) (D := (·.elim (ε • H) (D · + ε • H))) (F := (F · + ε • H))
    (c := fun i o => o.elim (-f i) (c i)) (t := (t ·)) (Z := Z) (fun i => Option.rec (.of_mem (hf i).neg.1 (hf i).neg.2 (by simp))
      fun j => .of_mem (hc i j).1 (hc i j).2 (by simp)) none fun (z : Fin (Y.dim (ε • H)) → _) m => by
      obtain ⟨m, x, a, b⟩ := h z m
      refine ⟨Option.rec z x, rfl, Option.rec m a, fun i => ?_⟩
      rw [Fintype.sum_option]
      change Y.app (ε • H) (F i + ε • H) (-f i) z + ∑ j, Y.app (D j + ε • H) (F i + ε • H) (c i j) (x j) ∈ _
      rw [app, Acts.act_neg (.of_mem (hf i).1 (hf i).2), Hom.onMap_neg, Lin.Map.neg_apply, neg_add_eq_sub]
      exact b i i.2
  refine ⟨ε, s none, (s ·), (abs_of_pos e.1).trans_le e.2, a none, (a ·), le_of_mul_le_mul_left ((mul_comm ..).trans_le (l.trans (k 1)))
    (Y.rk_frame_pos (p.smul e.1)), fun i m => ?_⟩
  simpa [neg_add_eq_sub] using b ⟨i, m⟩

theorem solve (h : ∀ E, Ample E → ∀ z ∈ v.lattice E, ∃ x : ∀ j, _, (∀ j, x j ∈ v.lattice (D j + E)) ∧
      ∀ i, ∑ j, Y.app (D j + E) (F i + E) (c i j) (x j) - Y.app E (F i + E) (f i) z ∈ twist (t i) (v.lattice (F i + E))) :
    ∃ x : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (x j) ∧ Off Y.sites (x j)) ∧ ∀ i, v.Vanishes (F i) (t i) (∑ j, c i j * x j - f i) :=
  have := v.neZero
  v.solve_near hc hf Divisor.ample_std fun _ δ d => ⟨δ, ⟨d, le_rfl⟩, v.lattice _, by
    rw [len_twist_self _ zero_le_one (v.bounded _), v.span_lattice]; exact mul_le_mul_of_nonneg_right (by linarith) (rk_nonneg _),
    fun z m => ⟨m, (h _ (Divisor.ample_std.smul d) z m).imp fun _ h => ⟨h.1, fun i _ => h.2 i⟩⟩⟩

theorem solve_eq (h : ∀ E, Ample E → ∀ z ∈ v.lattice E, ∃ x : ∀ j, _, (∀ j, x j ∈ v.lattice (D j + E)) ∧
      ∀ i, ∑ j, Y.app (D j + E) (F i + E) (c i j) (x j) = Y.app E (F i + E) (f i) z) :
    ∃ x : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (x j) ∧ Off Y.sites (x j)) ∧ ∀ i, ∑ j, c i j * x j =ᶠ[Y.large] f i :=
  (v.solve (A := A × ℕ) (t := (·.2)) (fun i => hc i.1) (fun i => hf i.1) fun E p z m => (h E p z m).imp fun _ h => ⟨h.1, by simp [h.2]⟩).imp
    fun _ h => ⟨h.1, fun i => eventuallyEq_iff_sub.2 (List.Vanishes.eq_zero fun t => h.2 (i, t))⟩
end

theorem exists_sum_mul {F} {c : J → Y.Pt → Bop K} {f} (hc : ∀ j, Y.Acts (D j) F (c j)) (hf : Y.Acts 0 F f)
    (h : ∀ E, Ample E → (Y.act E (F + E) f).act (v.lattice E) ≤ Finset.univ.sup fun j => (Y.act (D j + E) (F + E) (c j)).act (v.lattice (D j + E))) :
    ∃ x : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (x j) ∧ Off Y.sites (x j)) ∧ ∑ j, c j * x j =ᶠ[Y.large] f := by
  refine (v.solve_eq (A := Unit) (fun _ => hc) (fun _ => hf) fun E p z m => ?_).imp fun _ h => ⟨h.1, h.2 ()⟩
  obtain ⟨y, a, e⟩ := exists_sum_eq (h E p ((mem_act _).2 ⟨z, m, rfl⟩))
  choose x a b using fun j => (mem_act _).1 (a j)
  exact ⟨x, a, by simpa only [b] using fun _ => e⟩

theorem exists_sum_of_parts {F a} (p : ∀ j, 0 ≤ D j) (cS : S.Countable) (m : v.Integral F a) (o : Off S a)
    (h : ∀ g : Equiv.Perm Site, Off Y.sites (g • a) → ∀ E, Ample E → (Y.act E (F + E) (g • a)).act (v.lattice E) ≤
      Finset.univ.sup fun j => v.lattice (F + E) ⊓ sub (Y.part (F + E) (D j))) :
    ∃ b : J → Y.Pt → Bop K, (∀ j, v.Vanishes (F - D j) (-v.height (D j)) (b j) ∧ Off S (b j)) ∧ a =ᶠ[Y.large] ∑ j, b j := by
  refine (Y.exists_off_of (fun a b => (∀ j, v.Vanishes (F - D j) (-v.height (D j)) (b j)) ∧ a =ᶠ[Y.large] ∑ j, b j) cS Y.countable ⟨F, m.1⟩ o
    (fun g a b h => ⟨fun j => (h.1 j).perm g, h.2.mono fun _ e => by simp [e, Finset.smul_sum]⟩) (fun b h j => ⟨_, (h.1 j).1⟩) fun g o => ?_).imp
      fun b h => ⟨fun j => ⟨h.1.1 j, h.2 j⟩, h.1.2⟩
  obtain ⟨x, i, e⟩ := v.exists_sum_mul (fun j => (Acts.one (sub_le_self F (p j))).acts_power_mul (-v.height (D j))) (.of_mem (m.perm g).1 o) fun E e =>
    (h g o E e).trans <| Finset.sup_mono_fun fun j _ => by
      rw [v.lattice_inf_part (D' := F - D j + E) (p j) (by abel), (Acts.one (by simp [p])).act_power_mul, act_comp, act_scalarMap]
  exact ⟨_, fun j => by simpa using (i j).1.vanishes.vanishes_power_mul (-v.height (D j)), e.symm⟩

variable {v} in
theorem Graded.exists_sum {l k D a} {e : Fin n → ℝ} (g : v.Graded l) (h : ∀ i, (l k i).side = k) (p : ∀ i, 0 ≤ e i) (le : ∑ i, e i ≤ Divisor.deg D k)
    (cS : S.Countable) (m : v.Integral D a) (o : Off S a) : ∃ b : Fin n → Y.Pt → Bop K,
      (∀ i, v.Vanishes (D - .single (l k i) (e i)) (-v.height (.single (l k i) (e i))) (b i) ∧ Off S (b i)) ∧ a =ᶠ[Y.large] ∑ i, b i :=
  v.exists_sum_of_parts (fun i => Finsupp.single_nonneg.2 (p i)) cS m o fun π o E a =>
    (v.act_le_lattice (by simpa using m.perm π) o).trans (g.lattice_eq h p (le.trans (by simpa using (a k).le))).le
end Frames.Vertex

end SteinbergForms.Filling
