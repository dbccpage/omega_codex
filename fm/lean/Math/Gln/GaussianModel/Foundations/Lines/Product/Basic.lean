import Gln.GaussianModel.Foundations.Lines.Graph.Main
import Gln.GaussianModel.Foundations.Lines.Points.Main

noncomputable section
namespace GaussianFoundations.Lines.Product
open ENNReal

section
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {i j : Λ} {X Y W C K V : L} {a b c s t ε : ℝ}
include Λ

theorem le_of_disjoint (S : Set Λ) (d : Disjoint C K) (l : Y ≤ C) (m : Y ≤ K ⊔ V) (hC : Lies S C := by legs)
    (hK : Lies S K := by legs) (hV : Lies Sᶜ V := by legs) : Y ≤ V :=
  (le_inf (m.trans (sup_comm ..).le) l).trans (Exact.proj_le S d le_rfl)

theorem le_inf_sup (l : X ≤ Y) (k : K ≤ Y) (m : X ≤ W ⊔ K) : X ≤ W ⊓ Y ⊔ K := by
  rw [inf_comm, inf_sup_assoc_of_le _ k]; exact le_inf l m

theorem excess_le_of_le_sup (S : Set Λ) (l : X ≤ W ⊔ K) (hX : Lies S X := by legs) (hW : Lies S W := by legs)
    (hK : Lies S K := by legs) : excess S X K ≤ excess S W K := (excess_mono S l le_rfl).trans (excess_sup_self S).le

theorem excess_le_of_layers (S : Set Λ) {u : ℝ → L} (f : IsFlag u) (hε : 0 ≤ ε) (n : ℕ)
    (h : ∀ v, 0 ≤ v → v + ε ≤ n * ε → excess S (X ⊓ u v) (u (v + ε)) ≤ excess S (W ⊓ u v) (u (v + ε)))
    (hX : Lies S X := by legs) (hW : Lies S W := by legs) (hu : ∀ v, Lies S (u v) := by legs) :
    excess S X (u (n * ε)) ≤ excess S W (u (n * ε)) := by
  induction n with
  | zero => simp [f.top, excess_of_le S (le_top (a := X))]
  | succ n ih =>
    rw [Nat.cast_succ, add_one_mul] at h ⊢
    have l : u (n * ε + ε) ≤ u (n * ε) := f.anti (by linarith)
    rw [excess_split S X l, excess_split S W l]
    exact add_le_add (ih fun v a b => h v a (by linarith)) (h _ (by positivity) le_rfl)

theorem excess_le_of_le_layers (S : Set Λ) {u : ℝ → L} (f : IsFlag u) (hε : 0 ≤ ε) (n : ℕ)
    (h : ∀ v, 0 ≤ v → v + ε ≤ n * ε → X ⊓ u v ≤ W ⊔ u (v + ε))
    (hX : Lies S X := by legs) (hW : Lies S W := by legs) (hu : ∀ v, Lies S (u v) := by legs) :
    excess S X (u (n * ε)) ≤ excess S W (u (n * ε)) :=
  excess_le_of_layers S f hε n fun v a b => excess_le_of_le_sup S (le_inf_sup inf_le_right (f.anti (by linarith)) (h v a b))

variable (A : Graded L i) (B : Graded L j)

theorem le_of_deg_le (p : 0 < t) (l : A.deg t ≤ A.deg s) : t ≤ s := by
  have u := A.unit_pos
  have := rank_mono {i} l
  rw [A.rank_deg, A.rank_deg, ofReal_le_ofReal_iff'] at this
  obtain h | h := this <;> nlinarith

theorem pos_of_le_deg (l : Y ≤ A.deg t) (ne : Y ≠ ⊥) : 0 < t := not_le.1 fun h => ne (bot_unique (A.deg_eq_bot h ▸ l))

theorem total_deg_le_sup (h : i ≠ j) (l : c ≤ a + b) : total A.deg B.deg c ≤ A.deg a ⊔ B.deg b :=
  (A.total_deg_eq_iInf B h c).trans_le (iInf_le_of_le a (sup_le_sup_left (B.mono (by linarith)) _))

theorem le_x_of_total (h : i ≠ j) (p : Y ≤ A.deg a) (q : Y ≤ total A.x B.x c) (l : a + b ≤ c) : Y ≤ B.x b :=
  le_of_disjoint {i} (A.isCompl a).disjoint p (q.trans (total_le_sup A.flag_x.anti B.flag_x.anti l))

theorem le_deg_of_total (h : i ≠ j) (p : Y ≤ A.x a) (q : Y ≤ total A.deg B.deg c) (l : c ≤ a + b) : Y ≤ B.deg b :=
  le_of_disjoint {i} (A.isCompl a).disjoint.symm p (q.trans (total_deg_le_sup A B h l))
end

variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {A' : Line L r'} {k l : Fin 8}
  {Y Z V : L} {c d w ε : ℝ}

theorem exists_third (j k : Fin 8) : ∃ m, m ≠ j ∧ m ≠ k := by revert j k; decide

theorem swap_deg (A : Line L r) (j k t) : (A.swap j k).map ((A.tripod k).deg t) = (A.tripod j).deg t := by
  rw [A.swap_deg, Equiv.swap_apply_right]

theorem lies_swap (A : Line L r) (j k) (S : Set (N × Fin 8)) (Z : L) (m : (r, j) ∉ S := by legs)
    (hZ : Lies (insert (r, k) S) Z := by legs) : Lies (insert (r, j) S) ((A.swap j k).map Z) := by
  refine (A.swap j k).lies hZ (Set.image_subset_iff.2 fun i hi => ?_)
  obtain rfl | ne := eq_or_ne i (r, k)
  · simp
  · have := hi.resolve_left ne
    simp [A.swap_leg_of_ne j k (ne_of_mem_of_not_mem this m) ne, this]

theorem lies_swap_one (A : Line L r) (j) (hZ : Lies {(r, k)} Z) : Lies {(r, j)} ((A.swap j k).map Z) := by
  simpa using lies_swap A j k ∅ Z

theorem finite_zeros (hε : 0 < ε) (hw : Y ≤ (A.tripod k).deg w) (ne : ¬Y ≤ V) (hV : Lies {(r, k)}ᶜ V := by legs) :
    {a : A.Point | Y ≤ a.step k ε ⊔ V}.Finite := by
  by_contra inf
  obtain ⟨s, sub, card⟩ := Set.Infinite.exists_subset_card_eq inf ⌈w / ε⌉₊
  refine ne (le_of_disjoint {(r, k)} (Line.isCompl_steps k s id (fun _ => ε) (Set.injOn_id _) fun _ _ => hε.le).disjoint
    (hw.trans ((A.tripod k).mono ?_)) ?_)
  · simpa [card, div_le_iff₀ hε] using Nat.le_ceil (w / ε)
  · rw [iInf_subtype', Exact.iInf_sup {(r, k)}]; exact le_iInf fun a => sub a.2

theorem exists_value [Infinite A.Point] (hε : 0 < ε) (hw : Y ≤ (A.tripod k).deg w) (ne : Y ≠ ⊥) : ∃ a : A.Point, ¬Y ≤ a.step k ε := by
  simpa using (finite_zeros (V := ⊥) hε hw (by simpa)).exists_notMem

theorem eq_bot_of_orders (h : k ≠ l) (hd : Y ≤ (A.tripod k).deg d) (hc : d < c)
    (inf : {b : A'.Point | ∃ a : A.Point, Y ≤ total (a.step k) (b.step l) c}.Infinite) : Y = ⊥ := by
  refine bot_unique (le_of_inf_le (A'.tripod l).mono.directed_le (by simp [(A'.tripod l).union]) fun w => by_contra fun ne => ?_)
  refine inf ((finite_zeros (sub_pos.2 hc) inf_le_right ne).subset fun b ⟨a, m⟩ => inf_le_of_left_le (le_sup_of_le_left ?_))
  exact le_x_of_total (a.graded k) (b.graded l) (by legs) hd m (by simp)

theorem eq_bot_of_orders' (h : k ≠ l) (hd : Y ≤ (A'.tripod l).deg d) (hc : d < c)
    (inf : {a : A.Point | ∃ b : A'.Point, Y ≤ total (a.step k) (b.step l) c}.Infinite) : Y = ⊥ :=
  eq_bot_of_orders (A' := A) h.symm hd hc (inf.mono (by rintro a ⟨b, m⟩; exact ⟨b, by rwa [total_comm]⟩))

end GaussianFoundations.Lines.Product
