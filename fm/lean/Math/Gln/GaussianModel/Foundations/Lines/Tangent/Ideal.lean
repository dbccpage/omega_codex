import Gln.GaussianModel.Foundations.Lines.Graph.Main
import Gln.GaussianModel.Foundations.Lines.Points.Main

noncomputable section
namespace GaussianFoundations.Lines.Tangent
open Filter Topology ENNReal Function
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {B : Line L r'} {k l : Fin 8} {Y : L}
  {a : ℕ → A.Point} {b : ℕ → B.Point} {w ε c n : ℝ}

def ideal (a : ℕ → A.Point) (b : ℕ → B.Point) (k l : Fin 8) (ε : ℝ) : L := ⨅ j, (a j).step k ε ⊔ (b j).step l ε

theorem lies_ideal : Lies {(r, k), (r', l)} (ideal a b k l ε) := by unfold ideal; legs
macro_rules | `(tactic| lies_atom) => `(tactic| apply lies_ideal)

theorem ideal_comm : ideal a b k l ε = ideal b a l k ε := by simp only [ideal, sup_comm]

theorem shift_ideal (ha : ∀ j, a j ≠ 0) {g : Corr L (r, k) (r, k) {(r', l)}} (hg : (0 : A.Point).Shifts g c) :
    g (ideal a b k l ε) ((A.tripod k).x c ⊓ ideal a b k l ε) := by
  have := g.inf_iInf hg.top fun j => g.sup_passive hg.top (X := (a j).step k ε) (X' := (a j).step k ε)
    (by simpa using hg.other (ha j) ε) ((b j).step l ε)
  rwa [top_inf_eq] at this

theorem eq_top_of_stable (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (hn : 0 ≤ n)
    (fin : excess {(r, 2), (r', 3)} ⊤ (ideal a b 2 3 ε ⊔ (A.tripod 2).x n) ≠ ∞)
    (h : (A.tripod 2).x n ⊔ (B.tripod 3).x n ≤ ideal a b 2 3 ε ⊔ ((A.tripod 2).x (n + 1) ⊔ (B.tripod 3).x (n + 1))) :
    ideal a b 2 3 ε ⊔ ((A.tripod 2).x 1 ⊔ (B.tripod 3).x 1) = ⊤ := by
  obtain ⟨g, hg⟩ := (0 : A.Point).exists_shift hn 2 {(r', 3)}
  obtain ⟨θ, hθ⟩ := (0 : B.Point).exists_shift zero_le_one 3 {(r, 2)}
  have e := θ.excess_self hθ.ratio (hθ.self n) (θ.sup (shift_ideal (b := a) (ε := ε) hb hθ) (θ.inf_passive hθ.top ((A.tripod 2).x n)))
    {(r, 2), (r', 3)}
  have back := (g.le_iff hg.top (g.sup (shift_ideal (b := b) (ε := ε) ha hg) (g.sup (hg.self 1)
    (g.inf_passive hg.top ((B.tripod 3).x 1))))).1
  have lx := (A.tripod 2).flag_x.anti (show n ≤ n + 1 by simp)
  have ly := (B.tripod 3).flag_x.anti (show 1 ≤ n + 1 by simpa)
  simp only [Line.Point.zero_step, top_inf_eq, ideal_comm (a := b), inf_eq_right.2 ly, add_comm 1 n, inf_eq_right.2 lx] at e back
  have hI : Lies {(r, 2), (r', 3)} (ideal a b 2 3 ε) := lies_ideal
  have hx := (A.tripod 2).lies_x
  have hy := (B.tripod 3).lies_x
  generalize ideal a b 2 3 ε = I, (A.tripod 2).x = x, (B.tripod 3).x = y at fin h e back lx hI hx hy ⊢
  suffices x n ≤ I ⊔ (x (n + 1) ⊔ x n ⊓ y 1) from
    top_unique (back (by rw [inf_sup_assoc_of_le _ (sup_le lx inf_le_left)]; exact le_inf le_rfl this))
  obtain ⟨D, hD⟩ : ∃ D, D = I ⊔ (x (n + 1) ⊔ x n ⊓ y 1) := ⟨_, rfl⟩
  have lD : Lies {(r, 2), (r', 3)} D := by rw [hD]; legs
  have h₁ := excess_mono {(r, 2), (r', 3)} (show y n ⊔ (I ⊔ x n) ≤ y (n + 1) ⊔ D by clear e back fin; order) (le_refl D)
  have h₂ := excess_mono {(r, 2), (r', 3)} (le_refl (y (n + 1))) (show y 1 ⊓ I ⊔ y 1 ⊓ x n ≤ D by clear e back fin h₁; order)
  rw [excess_add {(r, 2), (r', 3)} le_sup_right (show D ≤ I ⊔ x n by clear e back fin h₁ h₂; order), excess_sup_self _,
    excess_sup_self _] at h₁
  have h₃ := ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top fin (excess_mono _ le_top le_rfl))
    ((h₁.trans h₂).trans (e.trans (add_zero _).symm).le)
  exact hD ▸ le_sup_right.trans ((excess_eq_zero {(r, 2), (r', 3)}).1 (le_zero_iff.1 h₃))

variable (A B) in
structure Curve where
  Y : L
  (w ε₀ : ℝ)
  a : ℕ → A.Point
  b : ℕ → B.Point
  lies : Lies {(r, 0), (r', 1)} Y
  ne_bot : Y ≠ ⊥
  le_deg : Y ≤ (A.tripod 0).deg w ⊓ (B.tripod 1).deg w
  pos : 0 < ε₀
  zero : Y ≤ (A.tripod 0).x ε₀ ⊔ (B.tripod 1).x ε₀
  injective_a : Injective a
  injective_b : Injective b
  a_ne (j) : a j ≠ 0
  b_ne (j) : b j ≠ 0
  general {u v} : Y ≤ (A.tripod 0).x u ⊔ (B.tripod 1).x v → ∀ j, Y ≤ (a j).step 0 u ⊔ (b j).step 1 v
  limit (n : ℕ) : ideal a b 0 1 (1 / (n + 1)) ≤ (A.tripod 0).x (1 / (n + 1)) ⊔ (B.tripod 1).x (1 / (n + 1))

variable (A B) in
def copy : L ≃o L := (A.swap 0 2).map.trans (B.swap 1 3).map

theorem copy_fst (p : A.Point) : copy A B (p.step 0 c) = p.step 2 c := by simp [copy, B.swap_fixed 1 3 (p.step 2 c)]
theorem copy_snd (q : B.Point) : copy A B (q.step 1 c) = q.step 3 c := by simp [copy, A.swap_fixed 0 2 (q.step 1 c)]

theorem Curve.ne_top (C : Curve A B) (hε : 0 < ε) : ideal C.a C.b 2 3 ε ⊔ ((A.tripod 2).x 1 ⊔ (B.tripod 3).x 1) ≠ ⊤ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h := C.limit n
  have h₀ : 0 < 1 / (n + 1 : ℝ) := by positivity
  have h₁ : 1 / (n + 1 : ℝ) ≤ 1 := by bound
  generalize 1 / (n + 1 : ℝ) = δ at *
  replace h : ideal C.a C.b 2 3 δ ≤ (A.tripod 2).x δ ⊔ (B.tripod 3).x δ := by
    simpa only [ideal, OrderIso.map_iInf, OrderIso.map_sup, copy_fst, copy_snd, ← Line.Point.zero_step] using (copy A B).monotone h
  refine ne_top_of_le_ne_top (b := (A.tripod 2).x δ ⊔ (B.tripod 3).x δ) ?_ (sup_le (le_trans ?_ h) ?_)
  · rw [Ne, Exact.sup_eq_top {(r, 2)}, not_or]
    exact ⟨(0 : A.Point).step_ne_top 2 h₀, (0 : B.Point).step_ne_top 3 h₀⟩
  · exact iInf_mono fun j => sup_le_sup (((C.a j).flag _).anti hn.le) (((C.b j).flag _).anti hn.le)
  · exact sup_le_sup ((A.tripod 2).flag_x.anti h₁) ((B.tripod 3).flag_x.anti h₁)

def IsLimit (Y : L) (a : ℕ → A.Point) (b : ℕ → B.Point) (P : A.Point × B.Point) : Prop := ∀ u v,
  Tendsto (fun n => excess {(r, 0), (r', 1)} Y ((a n).step 0 u ⊔ (b n).step 1 v)) (hyperfilter ℕ)
    (𝓝 (excess {(r, 0), (r', 1)} Y (P.1.step 0 u ⊔ P.2.step 1 v)))

theorem IsLimit.eq {P u v x} (h : IsLimit Y a b P) (e : ∀ᶠ n in atTop, excess {(r, 0), (r', 1)} Y ((a n).step 0 u ⊔ (b n).step 1 v) = x) :
    excess {(r, 0), (r', 1)} Y (P.1.step 0 u ⊔ P.2.step 1 v) = x :=
  tendsto_nhds_unique (h u v) ((tendsto_nhds_of_eventually_eq e).mono_left Nat.hyperfilter_le_atTop)

theorem eventually_ne {α : Type} {a : ℕ → α} (h : Injective a) (z : α) : ∀ᶠ n in atTop, a n ≠ z :=
  Nat.cofinite_eq_atTop ▸ h.tendsto_cofinite.eventually (eventually_cofinite_ne z)

theorem exists_new (sat : A.Saturated B) (hY : Lies {(r, 0), (r', 1)} Y) (l : Y ≤ (A.tripod 0).deg w ⊓ (B.tripod 1).deg w)
    (ha : Injective a) (hb : Injective b) (s : Finset (A.Point × B.Point)) : ∃ P, IsLimit Y a b P ∧ ∀ Q ∈ s, Q.1 ≠ P.1 ∧ Q.2 ≠ P.2 := by
  let U (Q : A.Point × B.Point) := (A.tripod 0).deg 2 ⊓ Q.1.step 0 1 ⊓ ((B.tripod 1).deg 2 ⊓ Q.2.step 1 1)
  obtain ⟨p, q, H⟩ := sat (k := 0) (l := 1) (by decide) a b (insert Y (U '' s)) ((s.countable_toSet.image _).insert _)
  refine ⟨(p, q), fun u v => H Y (.inl rfl) w u v hY l, fun Q hQ => ?_⟩
  have hU : Lies {(r, 0), (r', 1)} (U Q) := by unfold U; legs
  have lim : IsLimit (U Q) a b (p, q) := fun u v => H _ (.inr ⟨Q, hQ, rfl⟩) 2 u v hU (inf_le_inf inf_le_left inf_le_left)
  have key {r} {A : Line L r} (k) {z p : A.Point} (h : p ≠ z) :
      excess {(r, k)} ((A.tripod k).deg 2 ⊓ z.step k 1) (p.step k 1) = .ofReal A.unit := by
    have d : Disjoint ((A.tripod k).deg 2 ⊓ z.step k 1) (p.step k 1) := ((A.about z p h.symm).tripod k).disjoint_piece (by norm_num)
    rw [excess_of_disjoint _ d]
    exact ((z.graded k).rank_piece 2 zero_le_one).trans (by norm_num)
  have e := lim.eq (u := 1) (v := 1) (x := .ofReal A.unit * .ofReal B.unit) <| by
    filter_upwards [eventually_ne ha Q.1, eventually_ne hb Q.2] with n h h'
    rw [← key 0 h, ← key 1 h']; exact excess_mul _ _
  by_contra h
  rw [excess_of_le {(r, 0), (r', 1)}] at e
  · simp [A.unit_pos.not_ge, B.unit_pos.not_ge] at e
  obtain rfl | rfl : Q.1 = p ∨ Q.2 = q := by tauto
  exacts [le_sup_of_le_left (inf_le_of_left_le inf_le_right), le_sup_of_le_right (inf_le_of_right_le inf_le_right)]

theorem exists_curve (sat : A.Saturated B) (hY : Lies {(r, 0), (r', 1)} Y) (ne : Y ≠ ⊥) (l : Y ≤ (A.tripod 0).deg w ⊓ (B.tripod 1).deg w)
    (ha : Injective a) (hb : Injective b) (hε : 0 < ε) (zero : ∀ n, Y ≤ (a n).step 0 ε ⊔ (b n).step 1 ε) :
    ∃ p p' h q q' h', Nonempty (Curve (A.about p p' h) (B.about q q' h')) := by
  obtain ⟨P, lim, new⟩ := exists_seq_of_forall_finset_exists _ _ fun s _ => exists_new sat hY l ha hb s
  have i₁ : Injective fun j => (P j).1 := .of_lt_imp_ne fun m n h => (new m n h).1
  have i₂ : Injective fun j => (P j).2 := .of_lt_imp_ne fun m n h => (new m n h).2
  let U (x : ℕ × ℕ × ℕ) := ideal (fun j => (P (j + x.1)).1) (fun j => (P (j + x.1)).2) 0 1 (1 / (x.2.1 + 1)) ⊓
    ((A.tripod 0).deg x.2.2 ⊓ (B.tripod 1).deg x.2.2)
  have hU (x) : Lies {(r, 0), (r', 1)} (U x) := by unfold U; legs
  obtain ⟨p, q, H⟩ := sat (k := 0) (l := 1) (by decide) (fun j => (P j).1) (fun j => (P j).2) _ ((Set.countable_range U).insert Y)
  have same (u v j) := IsLimit.eq (P := (p, q)) (fun u v => H Y (.inl rfl) w u v hY l)
    (.of_forall fun n => tendsto_nhds_unique (lim n u v) (lim j u v))
  replace same (u v j) : Y ≤ p.step 0 u ⊔ q.step 1 v ↔ Y ≤ (P j).1.step 0 u ⊔ (P j).2.step 1 v := by
    rw [← excess_eq_zero {(r, 0), (r', 1)}, ← excess_eq_zero {(r, 0), (r', 1)}, ← same]
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((eventually_ne i₁ p).and (eventually_ne i₂ q))
  obtain ⟨p', hp⟩ := exists_ne p
  obtain ⟨q', hq⟩ := exists_ne q
  refine ⟨p, p', hp.symm, q, q', hq.symm, ⟨Y, w, ε, fun j => A.aboutEquiv _ _ _ (P (j + m)).1, fun j => B.aboutEquiv _ _ _ (P (j + m)).2,
    hY, ne, l, hε, (same ε ε 0).2 ?_, (Equiv.injective _).comp (i₁.comp (add_left_injective m)),
    (Equiv.injective _).comp (i₂.comp (add_left_injective m)), fun j => (Equiv.injective _).ne (hm (j + m) le_add_self).1,
    fun j => (Equiv.injective _).ne (hm (j + m) le_add_self).2, fun h j => (same _ _ _).1 h, fun n => ?_⟩⟩
  · exact (excess_eq_zero {(r, 0), (r', 1)}).1 ((lim 0).eq (.of_forall fun n => excess_of_le _ (zero n)))
  refine (A.tripod 0).le_of_inf_total (B.tripod 1).1 fun t => le_trans (b := U (m, n, ⌈t⌉₊)) (inf_le_inf_left _
    ((monotone_total _ (B.tripod 1).mono (Nat.le_ceil t)).trans (Graded.total_deg_le ..))) ?_
  refine (excess_eq_zero {(r, 0), (r', 1)}).1 (IsLimit.eq (P := (p, q)) (fun u v => H _ (.inr ⟨_, rfl⟩) _ u v (hU _) inf_le_right) ?_)
  filter_upwards [eventually_ge_atTop m] with j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact excess_of_le _ (inf_le_of_left_le (iInf_le _ j))

end GaussianFoundations.Lines.Tangent
