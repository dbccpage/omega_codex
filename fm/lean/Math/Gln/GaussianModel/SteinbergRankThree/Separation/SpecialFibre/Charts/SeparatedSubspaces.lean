import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Norms
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.TestProducts
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField Finset Filter Topology

variable {L : Lin} [Tensor L] [ValuedField L] {N B : Type} [Fintype N] [Fintype B] {S : Set Site} {G : N → N → Prop} {a b θ e : ℝ}
  {O Z : N → L.Sub Unit}

def ExactlySeparatedOn (S : Set Site) (G : N → N → Prop) (a θ : ℝ) (Z : N → L.Sub Unit) : Prop := ∃ Λ, IsNorm Λ ∧ Lies S Λ ∧ (∀ i, On S (Z i)) ∧
  ∀ i, ∃ M ≥ Λ, Lies S M ∧ sub (Z i) ⊓ twist a M ≤ Λ ∧ ∀ j, G i j → sub (Z j) ⊓ Λ ≤ twist θ M

theorem excess_univ_inf_le_card_mul {L : Lin} [Ranked L] {κ : Type} [Finite κ] {X : L.Sub κ} {Y : N → L.Sub κ} (h : ∀ i, exc X (Y i) ≤ e) : exc X (univ.inf Y) ≤ Fintype.card N * e :=
  (excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans <| (GaussianFoundations.exc_finsetInf_le_sum₂ univ (fun _ => X) Y).trans <| by
    simpa using sum_le_sum (s := univ) fun i _ => h i

theorem SeparationWitness.severed (h : SeparationWitness S G a θ e O) : ∃ Z, ExactlySeparatedOn S G a θ Z ∧ ∀ i, exc (O i) (Z i) ≤ (Fintype.card N + 1) * e := by
  refine ⟨fun j => h.Z j ⊓ univ.inf (h.Z' · j), ⟨h.Λ, h.norm, h.lies, fun j => (On S).inf (h.on j).2.2.1 ((On S).finsetInf fun i _ => (h.on i).2.2.2 j),
    fun i => ⟨h.M i, h.le i, (h.on i).1, le_trans ?_ (h.low i), fun j g => le_trans ?_ (h.up g)⟩⟩, fun j => ?_⟩
  · gcongr; exact inf_le_left
  · gcongr; exact inf_le_of_right_le (inf_le (mem_univ i))
  · linarith [excess_inf_le₂ (O j) (h.Z j) (univ.inf (h.Z' · j)), h.excessLeLower j, excess_univ_inf_le_card_mul (h.excessLeUpper · j)]

omit [Fintype N] in
theorem ExactlySeparatedOn.prod {S : B → Set Site} {G : B → N → N → Prop} {a : B → ℝ} {Z : B → N → L.Sub Unit} (h : ∀ p, ExactlySeparatedOn (S p) (G p) (a p) θ (Z p))
    (d : Pairwise fun p q => Disjoint (S p) (S q)) (z : ∀ p, 0 ≤ a p) (t : 0 ≤ θ) :
    ExactlySeparatedOn .univ (fun i j => ∃ p, G p i j) (∑ p, a p) θ fun i => univ.inf (Z · i) := by
  classical
  choose Λ n l o M le m low up using h
  obtain ⟨Λ', n', -, h⟩ := exists_threshold univ d fun p => ⟨n p, l p⟩
  refine ⟨Λ', n', by simp, by simp, fun i => ?_⟩
  obtain ⟨M', le', -, h⟩ := h (M · i) (fun p => ⟨le p i, m p i⟩) #(univ : Finset B)
  refine ⟨M', le', by simp, ?_, fun j ⟨p, g⟩ => ?_⟩
  · simpa only [atLeast_card] using (h (Z · i) (o · i)).1 a fun p => ⟨z p, low p i⟩
  have := (h (fun q => if q = p then Z p j else ⊥) fun q => by split_ifs with e; exacts [e ▸ o p j, Class.bot _]).2 θ t
    (fun q => by split_ifs with e; exacts [e ▸ up p i j g, by simp]) 1 1 (add_comm _ _).le
  rw [Nat.cast_one, one_mul, atLeast_one] at this
  refine le_trans ?_ this
  gcongr
  exact (inf_le (mem_univ p)).trans (le_sup_of_le (mem_univ p) (by simp))

theorem ExactlySeparatedOn.independent [LinearOrder N] (h : ExactlySeparatedOn S G a θ Z) (l : a < θ) (g : ∀ i j, i ≠ j → G i j ∨ i < j ∧ a ≤ 0) :
    Lin.Sub.pi Z ⊓ .ker (.sumFst N) = ⊥ := by
  obtain ⟨Λ, n, -, -, h⟩ := h
  set R := Lin.Sub.pi Z ⊓ .ker (.sumFst N) with hR
  let Y := sub R ⊓ .pi fun _ => Λ
  have key : Y ≤ twist (θ - a) Y := by
    simp only [Y, Hom.map_inf, twist_sub, Lax.map_pi]
    refine le_inf inf_le_left fun x m => Lin.Sub.mem_pi.2 fun i => ?_
    simp only [hR, Hom.map_inf, Lax.map_pi, Hom.map_comap, Lax.map_bot, Lin.Sub.mem_inf, Lin.Sub.mem_pi, Lin.Sub.mem_comap, Lin.Sub.mem_bot,
      Mat.sumFst_app] at m
    obtain ⟨⟨z, s⟩, m⟩ := m
    induction i using WellFoundedGT.induction with | _ i ih
    obtain ⟨M, le, -, low, up⟩ := h i
    apply (twist (θ - a)).mono low
    simp only [Hom.map_inf, twist_sub, twist_twist, sub_add_cancel]
    have s : ∑ j, (fun k => x (j, k)) = 0 := by rw [← s]; ext; simp
    rw [← add_sum_erase _ _ (mem_univ i), add_eq_zero_iff_eq_neg] at s
    refine Lin.Sub.mem_inf.2 ⟨z i, s ▸ neg_mem (sum_mem fun j e => ?_)⟩
    obtain g | ⟨g, k⟩ := g i j (ne_of_mem_erase e).symm
    · exact up j g ⟨z j, m j⟩
    · exact twist_le_twist (by linarith) le (ih j g)
  have w : Y ≲ ball 0 := inf_le_right.trans_within (by simpa only [pi_ball] using Within.pi fun _ : N => n.bounded)
  have k (m : ℕ) : Y ≤ twist (m * (θ - a)) Y := by
    induction m with
    | zero => simp
    | succ m ih => simpa [add_mul, twist_twist] using ih.trans ((twist _).mono key)
  have : Y ≤ ⊥ := le_of_forall_le_sup_ball (fun s => by
    obtain ⟨t, b⟩ := within_ball_iff.1 w
    obtain ⟨m, e⟩ := exists_nat_ge ((s - t) / (θ - a))
    rw [div_le_iff₀ (sub_pos.2 l)] at e
    exact (k m).trans (((twist _).mono b).trans (by rw [twist_ball, bot_sup_eq]; exact ball_le_ball (by linarith)))) w
  have t : (Lin.Sub.pi fun _ : N => (⊤ : L.Sub Unit)) = ⊤ := by ext; simp
  simpa only [Y, Hom.map_inf, span_sub, Lax.map_pi, n.spans, t, inf_top_eq] using span_eq_bot.2 (le_bot_iff.1 this)

end SteinbergRankThree.Separation
