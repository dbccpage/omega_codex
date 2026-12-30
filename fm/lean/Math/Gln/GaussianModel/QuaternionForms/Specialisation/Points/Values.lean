import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations GaussianFoundations.Laurent Function Lin.Sub

variable {Λ Ω : Lin} [Ranked Λ] [Ranked Ω] {x : Spec Λ Ω} {a a' : Op Λ} {b b' : Op Ω}

theorem SpecialPoints.isUnit_iff : IsUnit a ↔ ‖a‖ = 1 := by
  rw [Op.isUnit_iff_bijective, Bijective, ← Op.ker_eq_bot, ← Op.range_eq_top, ← rk_eq_zero, Op.rk_ker]
  exact ⟨fun h => by linarith [h.1], fun h => ⟨by simp [h], eq_of_le_of_rk_le le_top (by simp [h])⟩⟩

namespace HasValue

theorem unique (h : HasValue x a b) (k : HasValue x a b') : b = b' := Op.graph_inj.1 (h.symm.trans k)
theorem of_le (l : b.graph ≤ x a.graph) : HasValue x a b := (eq_of_le_of_rk_le l (by simp)).symm

theorem of_forall (l : ∀ u : Unit → Ω.M, (x a.graph).Rel u fun _ => b (u ())) : HasValue x a b :=
  of_le <| rel_le_iff.2 fun u w r => by simpa only [Op.rel_graph.1 r] using l u

theorem family {ι α : Type} [Finite ι] [Finite α] {A : α → Op Λ} {B : α → Op Ω} (h : ∀ j, HasValue x (A j) (B j)) (e : α → ι) {X : Λ.Sub ι} {Y : Λ.Sub α}
    (l : ∀ u ∈ X, (fun j => A j (u (e j))) ∈ Y) : ∀ u ∈ x X, (fun j => B j (u (e j))) ∈ x Y := by
  let f (j : α) : Mat (ι ⊕ α) (Unit ⊕ Unit) := .prod (.pull fun _ => e j) (.pull fun _ => j)
  obtain ⟨Z, r⟩ : ∃ Z : Λ.Sub (ι ⊕ α), ∀ u w, Z.Rel u w ↔ u ∈ X ∧ (fun j => A j (u (e j))) = w := by
    have r (X : α → Λ.Sub (ι ⊕ α)) u w : (inter X).Rel u w ↔ ∀ i, (X i).Rel u w := mem_inter
    exact ⟨X.comap .fst ⊓ inter fun j => (A j).graph.comap (f j), by simp [r, f, funext_iff]⟩
  have g {u w} (m : (x Z).Rel u w) : (fun j => B j (u (e j))) = w := funext fun j => by
    have := rel_le_iff.1 (x.le_comap (f := f j) (X := Z) (Y := (A j).graph) (rel_le_iff.2 (by simp [r, f]))) u w m
    simpa [show x (A j).graph = _ from h j, f] using this
  have s : (x Z).map .fst = x X := by
    refine eq_of_le_of_rk_le (map_le_iff.2 (x.le_comap (rel_le_iff.2 (by simp [r])))) ?_
    have z : (x Z).comap .inr = ⊥ := bot_unique fun w m => by
      simp only [← relImage_bot, mem_relImage, mem_bot, exists_eq_left] at m; simp [← g m, funext_iff]
    have t : X ≤ Z.map .fst := fun u m => mem_map_fst.2 ⟨_, (r ..).2 ⟨m, rfl⟩⟩
    have := rk_map_fst_add (x Z)
    simp only [z, rk_bot, x.rk_eq] at this ⊢; linarith [rk_mono t, rk_map_le .fst Z]
  intro u m
  obtain ⟨w, m⟩ := mem_map_fst.1 (s.ge m)
  simpa [g m] using rel_le_iff.1 (x.le_comap (f := .snd) (X := Z) (Y := Y) (rel_le_iff.2 (by simpa [r] using l))) u w m

theorem matrix {ι κ : Type} [Fintype ι] [Fintype κ] {A : κ → ι → Op Λ} {B : κ → ι → Op Ω} (h : ∀ k i, HasValue x (A k i) (B k i)) {X : Λ.Sub ι} {Y : Λ.Sub κ}
    (l : ∀ u ∈ X, (fun k => ∑ i, A k i (u i)) ∈ Y) : ∀ u ∈ x X, (fun k => ∑ i, B k i (u i)) ∈ x Y := fun u m => by
  let f : Mat (κ × ι) κ := .of fun w k => ∑ i, w (k, i)
  simpa [f] using x.comap_le Y f (family (fun p : κ × ι => h p.1 p.2) Prod.snd (by simpa [f] using l) u m)

protected theorem one : HasValue x 1 1 := of_forall fun u => by
  simpa [Lin.Sub.Rel] using x.le_comap (f := .pair 1 1) (X := ⊤) (Y := (1 : Op Λ).graph) (fun _ _ => by simp [mem_iff_rel]) (x.map_top.ge (mem_top (x := u)))

theorem rel {c c' : Op Λ} {d d' : Op Ω} (h : HasValue x a b) (h' : HasValue x a' b') (k : HasValue x c d) (k' : HasValue x c' d') {X Y : Λ.Sub (Unit ⊕ Unit)}
    (l : ∀ u w, X.Rel u w → Y.Rel (fun _ => a (u ()) + a' (w ())) fun _ => c (u ()) + c' (w ())) {u w} (m : (x X).Rel u w) :
    (x Y).Rel (fun _ => b (u ()) + b' (w ())) fun _ => d (u ()) + d' (w ()) := by
  let p {T : Type} (s t : T) : Unit ⊕ Unit → T := Sum.elim (fun _ => s) fun _ => t
  have := matrix (x := x) (A := p (p a a') (p c c')) (B := p (p b b') (p d d')) (by simp [p, *]) (X := X) (Y := Y)
    (fun v m => by simpa [mem_iff_rel, p] using l _ _ (mem_iff_rel.1 m)) _ m
  simpa [mem_iff_rel, p] using this

protected theorem zero : HasValue x 0 0 := of_forall fun u => by
  simpa [Lin.Sub.Rel, Pi.zero_def] using
    x.le_comap (f := .inl) (X := ⊤) (Y := (0 : Op Λ).graph) (fun _ _ => by simp [mem_iff_rel]) (x.map_top.ge (mem_top (x := u)))

theorem rel_iff (h : HasValue x a b) {u w} : (x a.graph).Rel u w ↔ b (u ()) = w () := by rw [show x a.graph = _ from h, Op.rel_graph]

theorem add_mul {c : Op Λ} {d : Op Ω} (h : HasValue x c d) (k : HasValue x a b) (k' : HasValue x a' b') : HasValue x (c + a * a') (d + b * b') :=
  of_forall fun u => by
    simpa using rel .one .zero h k (X := a'.graph) (Y := (c + a * a').graph) (by simp +contextual) (k'.rel_iff (u := u) (w := fun _ => b' (u ())) |>.2 rfl)

protected theorem add (h : HasValue x a b) (k : HasValue x a' b') : HasValue x (a + a') (b + b') := by simpa using h.add_mul k .one
protected theorem mul (h : HasValue x a b) (k : HasValue x a' b') : HasValue x (a * a') (b * b') := by simpa using add_mul .zero h k

protected theorem neg (h : HasValue x a b) : HasValue x (-a) (-b) := of_forall fun u => by
  simpa [Pi.neg_def] using rel_le_iff.1 (x.le_comap (f := .prod 1 (-1)) (X := a.graph) (Y := (-a).graph) (rel_le_iff.2 (by simp))) u (fun _ => b (u ()))
    (h.rel_iff.2 rfl)

protected theorem sub (h : HasValue x a b) (k : HasValue x a' b') : HasValue x (a - a') (b - b') := by simpa [sub_eq_add_neg] using h.add k.neg

theorem exists_iff_top : (∃ b, HasValue x a b) ↔ (x a.graph).map .fst = ⊤ := by
  simp only [HasValue, eq_comm (a := x a.graph), Op.exists_graph, and_iff_left_iff_imp]
  exact fun e => by simpa [e] using rk_map_fst_add (x a.graph)

theorem exists_iff : (∃ b, HasValue x a b) ↔ (x a.graph).comap .inr = ⊥ := by
  simp only [HasValue, eq_comm (a := x a.graph), Op.exists_graph, and_iff_right_iff_imp]
  exact fun e => eq_of_le_of_rk_le le_top (by simpa [e] using (rk_map_fst_add (x a.graph)).ge)

theorem rel_resolvent (h : HasValue x a b) {ρ : Op Λ} (r : (a' - a) * ρ = 1) (l : ρ * (a' - a) = 1) (u w) :
    (x a'.graph).Rel u w ↔ (x ρ.graph).Rel (fun _ => w () - b (u ())) u := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · simpa [neg_add_eq_sub] using rel h.neg .one .one .zero (Y := ρ.graph)
      (fun u w m => by simpa [← Op.rel_graph.1 m, neg_add_eq_sub] using DFunLike.congr_fun l (u ())) m
  · simpa using rel .zero .one .one h (Y := a'.graph)
      (fun u w m => by simpa [← Op.rel_graph.1 m, sub_eq_iff_eq_add] using DFunLike.congr_fun r (u ())) m

theorem range_le (h : HasValue x a b) : b.range ≤ x a.range := (congrArg (map .snd) h).ge.trans (x.map_le ..)
theorem rank_le (h : HasValue x a b) : ‖b‖ ≤ ‖a‖ := by simpa using rk_mono h.range_le

protected theorem inverse (h : HasValue x a b) (u : IsUnit b) : IsUnit a ∧ HasValue x (Ring.inverse a) (Ring.inverse b) := by
  have k : IsUnit a := SpecialPoints.isUnit_iff.2 ((rk_le_one a.range).antisymm ((SpecialPoints.isUnit_iff.1 u).ge.trans h.rank_le))
  refine ⟨k, of_forall fun w => ?_⟩
  simpa using (rel_resolvent (x := x) (a' := a) (ρ := Ring.inverse a) .zero (by simp [Ring.mul_inverse_cancel _ k]) (by simp [Ring.inverse_mul_cancel _ k])
    (fun _ => Ring.inverse b (w ())) w).1 (h.rel_iff.2 (DFunLike.congr_fun (Ring.mul_inverse_cancel _ u) _))

theorem range_eq (h : HasValue x a b) (i : a * a = a) : b.range = x a.range := by
  have j : b * b = b := (i ▸ h.mul h :).unique h
  have := rk_mono (HasValue.one.sub h).range_le
  simp only [x.rk_eq, Op.range_one_sub, i, j, Op.rk_ker] at this
  exact eq_of_le_of_rk_le h.range_le (by simp; linarith)

theorem of_idem (_i : a * a = a) (d : x a.range ⊓ x (1 - a).range = ⊥) : ∃ b, HasValue x a b := by
  refine exists_iff.2 (bot_unique fun w m => d.le ⟨?_, ?_⟩)
  · simpa using x.le_comap (f := .snd) (X := a.graph) (Y := a.range) (map_le_iff.1 le_rfl) (mem_comap.1 m)
  · simpa [Pi.sub_def] using x.le_comap (f := .snd - .fst) (X := a.graph) (Y := (1 - a).range)
      (fun v m => mem_comap.2 (Op.mem_range.2 ⟨-v (.inl ()), by simpa [mem_iff_rel, neg_add_eq_sub] using m⟩)) (mem_comap.1 m)

theorem rank_eq (h : HasValue x a b) (k : HasValue x a' b') (e : a * a' * a = a) : ‖b‖ = ‖a‖ := by
  have l : a.range ≤ (a * a').range := by simpa [e] using Op.range_mul_le (x := a * a') (y := a)
  exact h.rank_le.antisymm (by simpa using rk_mono ((x.mono l).trans (((h.mul k).range_eq (by rw [← mul_assoc, e])).ge.trans Op.range_mul_le)))

end HasValue
end QuaternionForms
