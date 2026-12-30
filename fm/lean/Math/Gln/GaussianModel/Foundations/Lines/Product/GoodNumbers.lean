import Gln.GaussianModel.Foundations.Lines.Product.Plane

noncomputable section
namespace GaussianFoundations.Lines
open ENNReal

namespace Tripod
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j : Λ} {T : Tripod L i} {T' : Tripod L j} {c : ℝ}

def Good (T : Tripod L i) (T' : Tripod L j) (c : ℝ) : Prop :=
  ∀ η > 0, total T.m T'.m (c - η) ⊓ T.strip T'.toGraded (c - η) (c + η) ≠ ⊥

theorem Good.symm (g : T.Good T' c) : T'.Good T c := by
  simpa only [Good, Graded.strip, total_comm T'.m, total_comm T'.x, total_comm T'.deg] using g

theorem good_of_near (h : ∀ η > 0, ∃ d, T.Good T' d ∧ |d - c| ≤ η) : T.Good T' c := fun η p => by
  obtain ⟨d, g, l⟩ := h _ (half_pos p)
  obtain ⟨_, _⟩ := abs_le.1 l
  exact ne_bot_of_le_ne_bot (g _ (half_pos p)) (inf_le_inf ((T.flag_m.total T'.flag_m).anti (by linarith))
    (inf_le_inf (monotone_total _ T'.mono (by linarith)) ((T.flag_x.total T'.flag_x).anti (by linarith))))

end Tripod

variable {N L ι : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' r₁ r₁' : N} {A : Line L r} {A' : Line L r'}
  {B : Line L r₁} {B' : Line L r₁'} {k l k' l' : Fin 8} {c c' c'' s s' s'' t t' t'' q : ℝ}

namespace Product
variable (k l) (a : ι → A.Point) (b : ι → A'.Point) (hq : 0 < q)

abbrev near (c s t : ℝ) : L :=
  (⨅ n, total ((a n).step k) ((b n).step l) c) ⊓ (A.tripod k).strip ((A'.tripod l).rescale q hq).toGraded s t

theorem lies_near (c s t) : Lies {(r, k), (r', l)} (near k l a b hq c s t) := by legs

theorem near_mono (hc : c' ≤ c) (hs : s' ≤ s) (ht : t ≤ t') : near k l a b hq c s t ≤ near k l a b hq c' s' t' :=
  inf_le_inf (iInf_mono fun n => (((a n).flag k).total ((b n).flag l)).anti hc)
    (inf_le_inf (monotone_total _ (Graded.mono _) ht) (((Graded.flag_x _).total (Graded.flag_x _)).anti hs))

variable {k l} [Infinite A.Point] [Infinite A'.Point]

theorem rank_near_le (h : k ≠ l) (ne : near k l a b hq c s t ≠ ⊥) (hc : c'' < c + c') (hs : s'' < s + s') (ht : t + t' ≤ t'') :
    rank {(r, k), (r', l)} (near k l a b hq c' s' t') ≤ rank {(r, k), (r', l)} (near k l a b hq c'' s'' t'') := by
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 hc) (sub_pos.2 hs)) (4 + 2 * q)
  obtain ⟨_, _⟩ := lt_min_iff.1 lt
  obtain ⟨P⟩ := exists_mesh A A' h hε
  have := mul_pos hq hε
  have n := lies_near k l a b hq
  have bd c s t : near k l a b hq c s t ≤ (A.tripod k).deg t ⊓ (A'.tripod l).deg (t / q) :=
    inf_le_of_right_le (inf_le_of_left_le (Graded.total_deg_le _ _ _))
  refine (P.rank_le_mul ne (bd ..) (bd ..) (n _ _ _) (n _ _ _)).trans (rank_mono _ ?_ (P.lies_mul (n _ _ _) (n _ _ _)) (n _ _ _))
  refine le_trans ?_ (near_mono k l a b hq (s := s + s' - 2 * ε - 2 * ε * q) le_rfl (by linarith) ht)
  exact le_inf (le_iInf fun n => P.mul_order _ _ (inf_le_of_left_le (iInf_le _ n)) (inf_le_of_left_le (iInf_le _ n)) (by linarith))
    (le_inf (P.mul_degree (inf_le_of_right_le inf_le_left) (inf_le_of_right_le inf_le_left))
      (P.mul_weighted hq 0 0 (inf_le_of_right_le inf_le_right) (inf_le_of_right_le inf_le_right)))

theorem rk_strip_le (h : k ≠ l) (a : ι → A.Point) (b : ι → A'.Point) (hq : 0 < q)
    (meets : ∀ η > 0, (⨅ n, total ((a n).step k) ((b n).step l) (c - η)) ⊓
      (A.tripod k).strip ((A'.tripod l).rescale q hq).toGraded (c - η) (c + η) ≠ ⊥) (s t : ℝ) :
    rk {(r, k), (r', l)} ((A.tripod k).strip ((A'.tripod l).rescale q hq).toGraded s t) ≤ rk {(r, k), (r', l)}
      ((⨅ n, total ((a n).step k) ((b n).step l) c) ⊓ (A.tripod k).strip ((A'.tripod l).rescale q hq).toGraded (c + s) (c + t)) := by
  have ne : (r, k) ≠ (r', l) := by legs
  have n := lies_near k l a b hq
  have f c s t : FinRank {(r, k), (r', l)} (near k l a b hq c s t) :=
    (Graded.finRank_total _ _ _ ne).mono' (inf_le_of_right_le inf_le_left) (n _ _ _)
  let W (η : Set.Ioi (0 : ℝ)) := near k l a b hq (c - η) (c + s - η) (c + t + η)
  have mono : Monotone W := fun x y (le : x.1 ≤ y.1) => near_mono k l a b hq (by linarith) (by linarith) (by linarith)
  have lim : ⨅ η, W η ≤ near k l a b hq c (c + s) (c + t) :=
    le_inf (le_iInf fun n => ((a n).graded k).le_total_x ((b n).graded l) ne fun η p => iInf_le_of_le ⟨η, p⟩ (inf_le_of_left_le (iInf_le _ n)))
      (le_inf (Graded.le_total_deg _ _ ne fun η p => iInf_le_of_le ⟨η, p⟩ (inf_le_of_right_le inf_le_left))
        (Graded.le_total_x _ _ ne fun η p => iInf_le_of_le ⟨η, p⟩ (inf_le_of_right_le inf_le_right)))
  refine toReal_mono (f ..).2 (le_trans ?_ (rank_mono _ lim (lies_iInf fun _ => n _ _ _) (n _ _ _)))
  refine (le_iInf fun ⟨η, (p : 0 < η)⟩ => ?_).trans
    (excess_iInf_left _ mono.directed_ge ⟨1, by simp⟩ (f ..) (fun _ => n _ _ _) lies_bot).ge
  refine le_of_eq_of_le ?_ (rank_near_le a b hq h (meets _ (half_pos p)) (c' := 0) (s' := s) (t' := t) (by linarith) (by linarith) (by linarith))
  simp only [near, fun n => (((a n).flag k).total ((b n).flag l)).top le_rfl, iInf_top, top_inf_eq]

omit [Infinite A.Point] [Infinite A'.Point] in
theorem near_one : near k l (fun _ : Unit => (1 : A.Point)) (fun _ => (1 : A'.Point)) one_pos c s t =
    total (A.tripod k).m (A'.tripod l).m c ⊓ (A.tripod k).strip (A'.tripod l).toGraded s t := by
  simp [near, Graded.strip, Tripod.rescale]

end Product

namespace Line

def Good (A : Line L r) (A' : Line L r') (c : ℝ) : Prop := ∀ ⦃k l⦄, k ≠ l → (A.tripod k).Good (A'.tripod l) c

theorem good_left (e : A.HasGraph B) (h : k ≠ l) (h' : k' ≠ l) (ne : k ≠ k') (g : (A.tripod k).Good (A'.tripod l) c) :
    (B.tripod k').Good (A'.tripod l) c := fun η p => by
  obtain ⟨f, a⟩ := HasGraph.exists_acts e k k' {(r', l)}
  have x : f.Carries (A.tripod k).x (B.tripod k').x := by simpa using a.step 0
  have m : f.Carries (A.tripod k).m (B.tripod k').m := by simpa using a.step 1
  exact (f.eq_bot_iff (f.inf (m.total (A'.tripod l).m (by legs) _)
    (f.inf (a.deg.total (A'.tripod l).deg (by legs) _) (x.total (A'.tripod l).x (by legs) _)))).not.2 (g η p)

theorem good_congr (e : A.HasGraph B) (e' : A'.HasGraph B') (h : k ≠ l) (g : (A.tripod k).Good (A'.tripod l) c) : B.Good B' c := by
  intro k' l' h'
  have new (s : List (Fin 8)) (h : s.length < 8) : ∃ m, m ∉ s := by
    simpa using Finset.exists_mem_notMem_of_card_lt_card (t := .univ) (s.toFinset_card_le.trans_lt h)
  obtain ⟨m, hm⟩ := new [k, l, k'] (by simp)
  obtain ⟨n, hn⟩ := new [m, l, k', l'] (by simp)
  replace g := good_left (k' := m) e h (by grind) (by grind) g
  replace g := good_left (k' := n) e' (by grind) (by grind) (by grind) g.symm
  replace g := good_left (k' := k') (HasGraph.refl B) (by grind) (by grind) (by grind) g.symm
  exact (good_left (k' := l') (HasGraph.refl B') (by grind) (by grind) (by grind) g.symm).symm

theorem good_of (h : k ≠ l) (g : (A.tripod k).Good (A'.tripod l) c) : A.Good A' c := good_congr (HasGraph.refl A) (HasGraph.refl A') h g

theorem Good.congr (g : A.Good A' c) (h : A.HasGraph B) (h' : A'.HasGraph B') : B.Good B' c :=
  good_congr h h' Fin.zero_ne_one (g Fin.zero_ne_one)

theorem Good.rescale (g : A.Good A' c) (hq : 0 < q) : (A.rescale q hq).Good (A'.rescale q hq) (c * q) := fun k l h η p => by
  simpa [Graded.strip, Tripod.rescale, total_div _ _ hq, sub_div, add_div, hq.ne'] using g h (η / q) (by positivity)

theorem Good.of_rescale {hq : 0 < q} (g : (A.rescale q hq).Good (A'.rescale q hq) c) : A.Good A' (c / q) := fun k l h η p => by
  simpa [Graded.strip, Tripod.rescale, total_div _ _ hq, sub_div, add_div, hq.ne'] using g h (η * q) (by positivity)

variable [Infinite A.Point] [Infinite A'.Point]

theorem Good.add (g : A.Good A' c) (g' : A.Good A' c') : A.Good A' (c + c') := fun k l h η p z => by
  have a := g h (η / 3) (by positivity)
  have b := g' h (η / 3) (by positivity)
  rw [← Product.near_one] at a b z
  refine b ((rank_eq_zero {(r, k), (r', l)} (by apply Product.lies_near)).1 (nonpos_iff_eq_zero.1 ?_))
  rw [← rank_bot (L := L) {(r, k), (r', l)}]
  exact (Product.rank_near_le _ _ _ h a (by linarith) (by linarith) (by linarith)).trans (congrArg (rank _) z).le

theorem hasGraph_of_good (h : ∀ c > 0, A.Good A' c) : A.HasGraph A' := fun {k l} ne => by
  refine ⟨_, Tripod.isGraph_of_strips _ _ (by legs) fun c s t hc _ _ => ?_⟩
  rw [← Product.near_one]
  refine le_of_eq_of_le ?_ (Product.rk_strip_le ne _ _ one_pos (fun η p => Product.near_one.trans_ne (h c hc ne η p)) s t)
  simp [Graded.strip, Tripod.rescale]

theorem Good.hasGraph (g : A.Good A' c) (hc : 0 < c) {hq : 0 < q} (one : 1 < q) (h : A.HasGraph (A.rescale q hq))
    (h' : A'.HasGraph (A'.rescale q hq)) : A.HasGraph A' := by
  have small (j : ℕ) : A.Good A' (c / q ^ j) := by
    induction j with
    | zero => simpa
    | succ j ih => rw [pow_succ, ← div_div]; exact (ih.congr h h').of_rescale
  suffices ∀ x > 0, A.Good A' x from fun {_ _} => hasGraph_of_good this
  refine fun x hx k l ne => Tripod.good_of_near fun η p => ?_
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (c / η) one
  obtain ⟨d, pos, lt, g⟩ : ∃ d, 0 < d ∧ d < η ∧ A.Good A' d := ⟨_, by positivity, (div_lt_comm₀ p (by positivity)).1 hj, small j⟩
  have all (n : ℕ) : A.Good A' ((n + 1) * d) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [Nat.cast_succ, add_one_mul]; exact ih.add g
  have a := (le_div_iff₀ pos).1 (Nat.floor_le (div_pos hx pos).le)
  have b := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (x / d))
  exact ⟨_, all ⌊x / d⌋₊ ne, abs_le.2 ⟨by linarith, by linarith⟩⟩

end Line
end GaussianFoundations.Lines
