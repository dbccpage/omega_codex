import Gln.GaussianModel.SteinbergForms.Legs.Models.Defs
import Gln.GaussianModel.SteinbergForms.Theta.SolutionJets
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville
import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section
namespace SteinbergForms.Legs.Model
open GaussianFoundations GaussianFoundations.Motives Maass Theta Lin.Sub Finset

variable {L : Lin} [World L] {α : Type} {S : Set Site} {H : ℝ}

@[simps] def move (I : Model L α) (g : Equiv.Perm Site) : Model L α := ⟨g '' I.sites, I.countable.image _, fun a => perm g (I.graph a), fun a => On.image (I.on a) g⟩

@[simps] def comap {β : Type} (I : Model L α) (p : β → α) : Model L β := ⟨I.sites, I.countable, fun a => I.graph (p a), fun _ => I.on _⟩

@[simp] theorem config_move (I : Model L α) (g) : (I.move g).config = I.config.move g := Config.ext rfl (funext fun _ => ((perm g).map_comap ..).symm)

theorem HeightLe.move {I : Model L α} (h : I.HeightLe H) (g) : (I.move g).HeightLe H := fun a =>
  ⟨Invariant.bdl_perm g (h a).1, (Invariant.ht_perm g (h a).1).trans_le (h a).2⟩

theorem HeightLe.mono {I : Model L α} (h : I.HeightLe H) {K} (l : H ≤ K) : I.HeightLe K := fun a => (h a).imp_right (·.trans l)

variable [Sheaves L] [Places L] [Locals L]

def Agrees (J I : Model L α) (v : L.Place) (a : ℝ) : Prop := ∀ j, redAt v a (J.graph j) = redAt v a (I.graph j)

theorem Agrees.exists_move {I J : Model L α} {v a g} (h : J.Agrees I v a) (s : S.Countable) (d : Disjoint (I.move g).sites S) :
    ∃ k, (J.move k).Agrees (I.move g) v a ∧ Disjoint (J.move k).sites S := by
  obtain ⟨k, fix, e⟩ := exists_perm_disjoint (I.move g).countable (J.move g).countable s d.symm
  refine ⟨k * g, fun j => ?_, by simpa [Set.image_image] using e.symm⟩
  obtain ⟨T, sub, -, e⟩ := (I.move g).on j
  rw [← e k fun s m => fix s (sub m), move_graph, move_graph, ← perm_mul, ← perm_redAt, h, perm_redAt]

variable [Fintype α]

def reduced (I : Model L α) (Y : α → L.Sub Unit) (v : L.Place) (a : ℝ) : (Loc v a).Sub Unit :=
  univ.inf fun j => (redAt v a (I.graph j)).comap .inl ⊔ redAt v a (Y j)

theorem tracks {I : Model L α} {Y : α → L.Sub Unit} (h : I.HeightLe H) (y : ∀ j, Bdl (Y j) ∧ ht (Y j) ≤ H) :
    Motives.Tracks (Fintype.card α * (H + H)) (I.config.sol Y) (I.reduced Y) := by
  convert Motives.Tracks.finsetInf (s := univ) fun j _ => (((Motives.Tracks.leaf (h j).1).le (h j).2).comap .inl).sup ((Motives.Tracks.leaf (y j).1).le (y j).2) using 1
  · simp [mul_add]
  · ext; simp
  · rfl

omit [Fintype α] in
theorem Agrees.redAt_le {I J : Model L α} {v a} (h : J.Agrees I v a) (j) {Z} (o : On J.sitesᶜ Z) :
    redAt v a (J.config.ker j ⊔ Z) ≤ (redAt v a (I.graph j)).comap .inl ⊔ redAt v a Z := by
  rw [redAt_sup_indep (Config.Off.indep (c := J.config) (fun _ : Unit => o) j ()), ← h j]
  exact sup_le_sup_right ((redAt v a).comap_le ..) _

theorem exists_loss {I : Model L α} {Y : α → L.Sub Unit} (h : I.HeightLe H) (y : ∀ j, Bdl (Y j) ∧ ht (Y j) ≤ H) (s : S.Countable) :
    ∃ f, HasTotalLengthLeCost (Fintype.card α * (H + H)) f ∧ ∀ {v a} {J : Model L α} {Y' : α → L.Sub Unit}, J.Agrees I v a → (∀ j, On S (Y' j)) →
      J.config.count Y' ≤ I.config.count Y + ∑ j, dist (redAt v a (Y' j)) (redAt v a (Y j)) + f v a := by
  obtain ⟨T, t, o⟩ := HasLim.exists_on Y
  obtain ⟨g, d⟩ := I.config.exists_disjoint (s.union t)
  rw [Set.disjoint_union_right] at d
  refine ⟨_, (tracks (h.move g) y).hasTotalLengthLeCost_dist_of_tracks, fun {v a J Y'} c o' => ?_⟩
  obtain ⟨k, c, e⟩ := c.exists_move s d.1
  have l : redAt v a ((J.move k).config.sol Y') ≤ (I.move g).reduced Y' v a :=
    Finset.le_inf fun j _ => ((redAt v a).mono (Config.sol_le _ _ j)).trans (c.redAt_le j (On.mono (o' j) e.subset_compl_left))
  have m : exc ((I.move g).reduced Y' v a) ((I.move g).reduced Y v a) ≤ ∑ j, dist (redAt v a (Y' j)) (redAt v a (Y j)) := by
    unfold reduced
    induction (univ : Finset α) using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih => grw [inf_cons, inf_cons, sum_cons, excess_inf_inf, ih, excess_sup_sup, excess_self₃, zero_add, excess_le_dist₂]
  rw [J.config.count_eq_move (g := k) (Config.off_of_disjoint e o'), I.config.count_eq_move (Config.off_of_disjoint d.2 o), ← config_move, ← config_move,
    ← (redAt v a).rk_eq, ← (redAt v a).rk_eq]
  linarith [rk_mono l, rk_le_rk_add_excess ((I.move g).reduced Y' v a) ((I.move g).reduced Y v a),
    le_of_abs_le (abs_rk_sub_le ((I.move g).reduced Y v a) (redAt v a ((I.move g).config.sol Y)))]

theorem exists_error_term_countIn_le {I : Model L (Option α)} {Y : α → L.Sub Unit} (h : I.HeightLe H) (y : ∀ j, Neutral (Y j)) (s : S.Countable) (o : ∀ j, On S (Y j)) :
    ∃ f, HasTotalLengthLeCost ((4 * Fintype.card α + 2) * H) f ∧ ∀ {v a} {J : Model L (Option α)} {A B}, J.Agrees I v a → On S A → On S B →
      I.config.mass * exc (redAt v a A) (redAt v a B) ≤
        I.config.countIn Y ⊥ + I.config.mass * rk A - I.config.countIn Y A + (I.config.countIn Y ⊤ - J.config.countIn Y B) + f v a := by
  obtain ⟨g, d⟩ := I.config.exists_disjoint s
  have t₁ := tracks (I := (I.move g).comap some) (fun _ => h.move g _) fun j => ⟨(y j).1, (y j).2.trans_le ((Degrees.ht_nonneg (h none).1).trans (h none).2)⟩
  have t₂ := ((Motives.Tracks.leaf (h.move g none).1).le (h.move g none).2).comap .inl
  refine ⟨_, ((t₁.hasTotalLengthLeCost_dist_of_tracks.add t₂.hasTotalLengthLeCost_dist_of_tracks).add (t₁.sup t₂).hasTotalLengthLeCost_dist_of_tracks).le (by linarith), fun {v a J A B} c oA oB => ?_⟩
  obtain ⟨k, c, e⟩ := c.exists_move s d
  rw [← I.config.mass_move g, ← I.config.countIn_move Y g, ← J.config.countIn_move Y k, ← config_move, ← config_move]
  replace d : Disjoint (I.move g).sites S := d
  generalize I.move g = I at c d; generalize J.move k = J at c e
  have i {Z : L.Sub Unit} (o : On S Z) : On I.sitesᶜ Z := On.mono o d.subset_compl_left
  have j {Z : L.Sub Unit} (o : On S Z) : On J.sitesᶜ Z := On.mono o e.subset_compl_left
  change _ ≤ _ + (dist _ (redAt v a ((I.config.comap some).sol Y)) + dist _ (redAt v a (I.config.ker none)) + dist _ (redAt v a (I.config.jets Y)))
  have l : redAt v a ((J.config.comap some).sol Y ⊓ (J.config.ker none ⊔ B)) ≤ (I.comap some).reduced Y v a ⊓ ((redAt v a (I.graph none)).comap .inl ⊔ redAt v a B) :=
    ((redAt v a).inf_le ..).trans (inf_le_inf (Finset.le_inf fun n _ => ((redAt v a).mono (Config.sol_le _ _ n)).trans (c.redAt_le _ (j (o n)))) (c.redAt_le _ (j oB)))
  replace l := rk_mono l
  rw [Spec.rk_eq, ← Config.Off.countIn_eq (c := J.config) (fun n => j (o n)) (j oB)] at l
  generalize (I.comap some).reduced Y v a = Z at l; generalize (redAt v a (I.graph none)).comap .inl = K at l
  have indep {Z : (Loc v a).Sub Unit} (o : On S Z) : rk (Z ⊔ redAt v a (I.config.ker none)) = 1 - I.config.mass * (1 - rk Z) := by
    have := rk_sup_add_inf Z (redAt v a (I.config.ker none))
    rw [rk_inf_redAt o (On.mono (I.config.on none) d.subset_compl_right), Spec.rk_eq] at this
    rw [Config.mass]; linarith
  have m : I.config.mass * exc (redAt v a A) (redAt v a B) = exc (redAt v a A) (redAt v a (I.config.ker none) ⊔ redAt v a B) := by
    rw [sup_comm, exc, exc, ← sup_assoc, indep (on_redAt oB), indep (Class.sup _ (on_redAt oA) (on_redAt oB))]; ring
  have h₁ := (redAt v a).excess_spec_le A (I.config.jets Y)
  have h₂ := Config.Off.countIn_add (c := I.config) (fun n => i (o n)) (i oA)
  have h₃ := le_of_abs_le (abs_rk_sub_le Z (redAt v a ((I.config.comap some).sol Y)))
  rw [Spec.rk_eq, ← Config.count_eq (c := I.config.comap some) fun n => i (o n), ← Config.countIn_top] at h₃
  have h₄ : exc (Z ⊔ K) (K ⊔ redAt v a B) ≤ _ := excess_sup_le₂ ..
  rw [excess_eq_zero₂.2 (le_sup_left (a := K)), excess_eq_rank_sub_rank_inf₂ Z] at h₄
  grw [m, excess_triangle₄ _ (redAt v a (I.config.jets Y)), excess_triangle₄ (redAt v a (I.config.jets Y)) (Z ⊔ K), excess_triangle₄ (Z ⊔ K) (K ⊔ redAt v a B),
    excess_sup_right_le K, excess_le_dist₂ K, excess_le_dist₂ _ (Z ⊔ K), dist_comm _ (Z ⊔ K)]
  linarith

end SteinbergForms.Legs.Model
