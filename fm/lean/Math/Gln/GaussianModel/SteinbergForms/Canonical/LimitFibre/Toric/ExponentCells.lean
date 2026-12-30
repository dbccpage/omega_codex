import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GradedGenerators
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Lin.Sub Finset
open Divisor (mono)
open scoped NNReal
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G) {D : Divisor n}
  {f g : Fin 2 → Fin n → ℝ≥0} {r r' : Fin 2 → Fin n → ℝ} {μ B t c : ℝ}

def pair (f : Fin 2 → Fin n → ℝ≥0) (r : Fin 2 → Fin n → ℝ) : ℝ := ∑ j, ∑ i, f j i * r j i

def Cell (D : Divisor n) (μ : ℝ) (f : Fin 2 → Fin n → ℝ≥0) : Prop := ∀ j, Divisor.deg D j - ∑ i, (f j i : ℝ) ∈ Set.Icc 0 μ

variable (Y D) in
abbrev parts (s : Finset (Fin 2 → Fin n → ℝ≥0)) := s.sup fun f => Y.part D (mono .coord f)

theorem mono_nonneg (f) : 0 ≤ mono (n := n) .coord f := sum_nonneg fun _ _ => sum_nonneg (by simp)

@[simp] theorem deg_mono (f j) : Divisor.deg (mono (n := n) .coord f) j = ∑ i, (f j i : ℝ) := by
  fin_cases j <;> simp [Divisor.mono, map_sum]

theorem height_mono (f r) : (T.vertex 1 r).height (mono .coord f) = pair f r := by
  simp only [Divisor.mono, map_sum, pair]; congr! 2 with j _ i
  rw [← Finsupp.smul_single_one, map_smul, ← T.height_eq 1 r, one_smul]; rfl

@[simp] theorem pair_zero : pair f 0 = 0 := by simp [pair]

theorem Cell.pair_le (h : Cell D μ f) (k : Cell D μ g) (l : f ≤ g) (b : ∀ j i, |r j i| ≤ B) (p : 0 ≤ B) : pair f r ≤ pair g r + 2 * μ * B := by
  have this (j) : ∑ i, f j i * r j i - ∑ i, g j i * r j i ≤ μ * B := calc
    _ ≤ (∑ i, (g j i : ℝ) - ∑ i, (f j i : ℝ)) * B := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, sum_mul]
      exact sum_le_sum fun i _ => by nlinarith [NNReal.coe_le_coe.2 (l j i), neg_le_of_abs_le (b j i)]
    _ ≤ _ := by gcongr; linarith [(h j).2, (k j).1]
  simp only [pair, Fin.sum_univ_two]; linarith [this 0, this 1]

theorem lattice_le (p : 0 ≤ Divisor.deg D) (b : ∀ j i, r j i - r' j i ≤ B) (l : t ≤ -((Divisor.deg D 0 + Divisor.deg D 1) * B)) :
    (T.vertex 1 r).lattice D ≤ twist t ((T.vertex 1 r').lattice D) := by
  have := Y.gauss.neZero
  refine (T.lattice_le_twist 1 r 1 r' D).trans (twist_le_twist (l.trans (neg_le_neg ?_)) le_rfl)
  simp only [T.height_eq, Fin.sum_univ_two, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (ciSup_le (b 0)) (p 0)) (mul_le_mul_of_nonneg_left (ciSup_le (b 1)) (p 1))

theorem Cell.lattice_le (h : Cell D μ f) (b : ∀ j i, r j i - r' j i ≤ B) (p : 0 ≤ B) (l : t ≤ pair f r' - pair f r - 2 * μ * B) :
    (T.vertex 1 r).lattice D ⊓ sub (Y.part D (mono .coord f)) ≤ twist t ((T.vertex 1 r').lattice D) := by
  have e (r) := (T.vertex 1 r).lattice_inf_part (mono_nonneg f) (sub_add_cancel D _)
  refine le_trans ?_ (twist_le_twist l ((e r').ge.trans inf_le_left))
  rw [e]; refine ((twist _).mono (act_mono _ (Limit.lattice_le T (t := -(2 * μ * B)) (fun j => by simpa using (h j).1) b ?_))).trans (le_of_eq ?_)
  · simp only [map_sub, Pi.sub_apply, deg_mono]; nlinarith [(h 0).2, (h 1).2]
  · simp only [act_twist, height_mono, twist_twist]; ring_nf

theorem exists_cells (p : 0 < μ) (d : 0 ≤ Divisor.deg D) : ∃ s, (∀ f ∈ s, Cell D μ f) ∧ Y.frame D ≤ parts Y D s := by
  classical
  have := Y.gauss.neZero; have pn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  obtain ⟨δ, e⟩ : ∃ δ : ℝ≥0, n * δ = μ := ⟨⟨μ / n, by positivity⟩, mul_div_cancel₀ _ pn.ne'⟩
  have q : (0 : ℝ) < δ := pos_of_mul_pos_right (e ▸ p) pn.le
  obtain ⟨m, l⟩ := exists_lt_nsmul q (∑ j, Divisor.deg D j)
  suffices ∀ (m : ℕ) f, 0 ≤ Divisor.deg (D - mono .coord f) → ∑ j, Divisor.deg (D - mono .coord f) j < m * δ →
      ∃ s, (∀ f ∈ s, Cell D μ f) ∧ Y.part D (mono .coord f) ≤ parts Y D s by
    have z : mono (n := n) .coord 0 = 0 := by simp [Divisor.mono]
    simpa only [z, Frames.part_eq (add_zero D)] using this m 0 (by simpa [z]) (by simpa [z] using l)
  intro m
  induction m with
  | zero => exact fun f p l => absurd (sum_nonneg (s := univ) fun j _ => p j) (by simpa using l)
  | succ m ih =>
    intro f d l
    by_cases! h : ∀ j, Divisor.deg (D - mono .coord f) j ≤ μ
    · exact ⟨{f}, fun g m j => mem_singleton.1 m ▸ ⟨by simpa using d j, by simpa using h j⟩, by simp⟩
    obtain ⟨j, h⟩ := h
    have one : (δ : ℝ) ≤ μ := e ▸ le_mul_of_one_le_left q.le (Nat.one_le_cast.2 NeZero.one_le)
    have E (i) : Divisor.deg (D - mono .coord (Pi.single j (Pi.single i δ) + f)) = Divisor.deg (D - mono .coord f) - Pi.single j (δ : ℝ) := by
      simp [Divisor.mono_add]; abel
    choose s c u using fun i => ih (Pi.single j (Pi.single i δ) + f) (fun k => by
      rw [E, Pi.sub_apply, Pi.single_apply]; split_ifs with z; exacts [z ▸ sub_nonneg.2 (one.trans h.le), by simpa using d k])
      (by simp only [E, Pi.sub_apply, sum_sub_distrib, Fintype.sum_pi_single'] at l ⊢; push_cast at l; linarith)
    refine ⟨univ.biUnion s, by simpa using fun f i => c i f, ?_⟩
    rw [Frames.part, ← (Frames.Acts.one (sub_le_self D (mono_nonneg f))).image_frame, Lin.Map.image_le_iff,
      Y.graded.frame_eq (k := j) (e := fun _ => δ) (fun _ => rfl) (fun _ => q.le) (by rw [sum_const, card_fin, nsmul_eq_mul, e]; exact h.le)]
    refine Finset.sup_le fun i _ => Lin.Map.image_le_iff.1 (le_trans ?_ ((u i).trans (sup_mono (subset_biUnion_of_mem s (mem_univ i)))))
    rw [Frames.image_part (mono_nonneg f) (by simp), Divisor.mono_add, Divisor.mono_single]

theorem lat_parts (s) : lat (parts Y D s) = s.sup fun f => Y.gauss.lattice D ⊓ sub (Y.part D (mono .coord f)) := by
  rw [← Y.graded.saturated, Y.gauss_lattice]; unfold lat
  rw [inf_right_comm, inf_eq_right.2 (sub.mono (Finset.sup_le fun f _ => Y.part_le D (mono_nonneg f)))]

theorem inf_parts [DecidableEq (Fin 2 → Fin n → ℝ≥0)] (s u) :
    (sub (parts Y D s) ⊔ ball t) ⊓ (sub (parts Y D u) ⊔ ball t) ≤ sub (parts Y D (image₂ (· ⊔ ·) s u)) ⊔ ball t := by
  have dis (u) : ∀ s, parts Y D s ⊓ parts Y D u ≤ parts Y D (image₂ (· ⊔ ·) s u) := by
    induction u using Finset.induction with
    | empty => simp
    | insert e u _ ih =>
      intro s
      have anti {f g} (l : f ≤ g) := Frames.part_anti (Y := Y.toFrames) (D := D) (mono_nonneg f) (F := mono .coord g)
        (sum_le_sum fun j _ => sum_le_sum fun i _ => by simpa using l j i)
      have a := Y.graded.distrib D (s ∪ u) e
      simp only [sup_union] at a
      have b : (s.sup fun f => Y.part D (mono .coord (f ⊔ e))) ≤ parts Y D s := sup_mono_fun fun _ _ => anti le_sup_left
      have c : (u.sup fun f => Y.part D (mono .coord (f ⊔ e))) ≤ parts Y D u := sup_mono_fun fun _ _ => anti le_sup_left
      calc _ ≤ ((parts Y D s ⊔ parts Y D u) ⊓ Y.part D (mono .coord e) ⊔ parts Y D u) ⊓ parts Y D s := by
            rw [inf_sup_assoc_of_le _ le_sup_right]; exact le_inf (inf_le_inf le_sup_left sup_insert.le) inf_le_left
        _ ≤ _ := by
          grw [a, c, sup_assoc, sup_idem, sup_inf_assoc_of_le _ b, inf_comm, ih]; simp [image₂_insert_right, sup_union, Function.comp_def, -sup_le_iff]
  have sat : twist t (lat (parts Y D s ⊔ parts Y D u)) = twist t (lat (parts Y D s) ⊔ lat (parts Y D u)) := by
    rw [← sup_union, lat_parts, lat_parts, lat_parts, sup_union]
  refine le_trans ?_ (sup_le_sup_right (sub.mono (dis u s)) _)
  generalize parts Y D s = X, parts Y D u = Z at sat
  simp only [lat, Hom.map_inf, Hom.map_sup, twist_sub, twist_ball, add_zero] at sat ⊢
  intro z m
  obtain ⟨⟨x, hx, b, hb, rfl⟩, x', hx', b', hb', e⟩ := (Lin.Sub.mem_inf.1 m).imp Lin.Sub.mem_sup.1 Lin.Sub.mem_sup.1
  obtain ⟨y, hy, y', hy', d⟩ := Lin.Sub.mem_sup.1 (sat.le (Lin.Sub.mem_inf.2 ⟨Lin.Sub.mem_sup.2 ⟨x, hx, _, neg_mem hx', show _ = b' - b by grind⟩, sub_mem hb' hb⟩))
  rw [Lin.Sub.mem_inf] at hy hy'
  exact Lin.Sub.mem_sup.2 ⟨x - y, Lin.Sub.mem_inf.2 ⟨sub_mem hx hy.1, (show x' + y' = x - y by grind) ▸ add_mem hx' hy'.1⟩, _, add_mem hy.2 hb, by abel⟩

variable [n.AtLeastTwo] {M : K.Mod (Fin (Y.dim D))}

theorem exists_support {A : Type} [Fintype A] {r : A → Fin 2 → Fin n → ℝ} {c : A → ℝ} (p : 0 < μ) (d : 0 ≤ Divisor.deg D) (q : 0 ≤ B) (pt : 0 ≤ t)
    (b : ∀ a j i, |r a j i| ≤ B) (l : M ≤ Y.gauss.lattice D) (h : ∀ a, M ≤ twist (c a) ((T.vertex 1 (r a)).lattice D)) {N} (deep : twist t (Y.gauss.lattice D) ≤ N)
    (cell : ∀ f, Cell D μ f → (∀ a, c a - t - 4 * μ * B ≤ pair f (r a)) → Y.gauss.lattice D ⊓ sub (Y.part D (mono .coord f)) ≤ N) : M ≤ N := by
  classical
  obtain ⟨all, cells, full⟩ := exists_cells (Y := Y) p d
  have H (u : Finset A) : ∃ s, (∀ g ∈ s, (∃ f ≤ g, Cell D μ f) ∧ ∀ a ∈ u, ∃ f ≤ g, Cell D μ f ∧ c a - t - 2 * μ * B ≤ pair f (r a)) ∧ M ≤ sub (parts Y D s) ⊔ ball t := by
    induction u using Finset.induction with
    | empty => exact ⟨all, fun g m => ⟨⟨g, le_rfl, cells g m⟩, by simp⟩, le_sup_of_le_left (l.trans (inf_le_of_left_le (sub.mono full)))⟩
    | insert a u _ ih =>
      obtain ⟨s, good, le⟩ := ih
      refine ⟨_, ?_, (le_inf le ((h a).trans (twist_le_iff.2 ?_))).trans (inf_parts s {f ∈ all | c a - t - 2 * μ * B ≤ pair f (r a)})⟩
      · simp only [forall_mem_image₂, mem_filter, forall_mem_insert]
        exact fun f m g k => ⟨⟨g, le_sup_right, cells g k.1⟩, ⟨g, le_sup_right, cells g k.1, k.2⟩, fun a i => ((good f m).2 a i).imp fun _ => And.imp_left le_sup_of_le_left⟩
      rw [← inf_eq_left.2 (((T.vertex 1 (r a)).lattice_le_sub D).trans (sub.mono full))]
      refine (by simpa only [one_smul] using (T.graded 1 (r a)).saturated D all : _ = all.sup fun f => _ ⊓ sub (Y.part D (mono .coord f))).trans_le
        (Finset.sup_le fun f m => ?_)
      obtain z | z := le_total (c a - t - 2 * μ * B) (pair f (r a))
      · rw [Hom.map_sup, twist_sub]; exact inf_le_of_right_le (le_sup_of_le_left (sub.mono (le_sup_of_le (mem_filter.2 ⟨m, z⟩) le_rfl)))
      refine ((cells f m).lattice_le T (r' := 0) (t := -c a + t) (fun j i => by simpa using le_of_abs_le (b a j i)) q (by rw [pair_zero]; linarith)).trans ?_
      grw [T.vertex_zero, Y.gauss_lattice, lat_le_ball]; simp
  obtain ⟨s, good, le⟩ := H univ
  have X : sub (parts Y D s) ≤ sub (Y.frame D) := sub.mono (Finset.sup_le fun f _ => Y.part_le D (mono_nonneg f))
  calc M ≤ (sub (parts Y D s) ⊔ ball t) ⊓ sub (Y.frame D) ⊓ ball 0 := by rw [inf_assoc]; exact le_inf le (l.trans (Y.gauss_lattice D).le)
    _ = lat (parts Y D s) ⊔ twist t (Y.gauss.lattice D) := by
      rw [sup_inf_assoc_of_le _ X, sup_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (ball_le_ball pt)), sup_comm, Y.gauss_lattice]; simp [lat, inf_comm]
    _ ≤ N := sup_le ((lat_parts s).trans_le (Finset.sup_le fun g m => ?_)) deep
  by_cases z : Divisor.Ample (D - mono .coord g)
  · obtain ⟨⟨f, l, k⟩, good⟩ := good g m
    have k : Cell D μ g := fun j => ⟨by simpa using (z j).le, le_trans (by gcongr with i; exact l j i) (k j).2⟩
    exact cell g k fun a => let ⟨f, l, h, e⟩ := good a (mem_univ a); by linarith [h.pair_le k l (b a) q]
  · rw [Frames.part, ← (Frames.Acts.one (sub_le_self D (mono_nonneg g))).image_frame, Y.frame_eq_bot z]; simp

end SteinbergForms.Canonical.Limit
