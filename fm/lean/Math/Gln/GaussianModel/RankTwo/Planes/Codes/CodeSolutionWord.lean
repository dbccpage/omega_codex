import Gln.GaussianModel.RankTwo.Planes.Codes.CellCompression
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.Defs
import Gln.GaussianModel.RankTwo.Planes.Shadows.HeightAndReductions

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Reduction Lin.Sub Shadow
open Letters (Word sols diag)
open Fintype (card)
variable {τ : Scale} {Q : Width τ} {T κ μ : Type} [Fintype T] [Finite κ] [Finite μ] {ι : T → τ → Type} [∀ t i, Fintype (ι t i)] {L K : Lin} [World L] [Ranked K]
  {W : AllFields τ L} {S R J : Set Site} {φ : Spec L K} {V : L.Div} {F F' : Frame W Q}

theorem rk_image_inf {f : K.Map κ μ} {g : K.Map μ κ} {N X : K.Sub κ} {X' : K.Sub μ} (e : ∀ x ∈ N, g (f x) = x) (a : ∀ x ∈ X, f x ∈ X') (b : ∀ x ∈ X', g x ∈ X) :
    rk (f.image N ⊓ X') = rk (N ⊓ X) := by
  refine le_antisymm ((rk_mono fun y h => ?_).trans (f.rk_image_le _)) ((rk_mono fun x h => ?_).trans (g.rk_image_le _))
  · obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 h.1
    exact Lin.Map.mem_image.2 ⟨x, ⟨m, e x m ▸ b _ h.2⟩, rfl⟩
  · exact Lin.Map.mem_image.2 ⟨_, ⟨Lin.Map.mem_image.2 ⟨x, h.1, rfl⟩, a x h.2⟩, e x h.1⟩

theorem rk_inf_pow_neutral_eq_mul (h : IsLiouvilleReduction φ) (c : R.Countable) {I X : L.Sub κ} {Z : L.Sub Unit} (i : On R I) (x : On R X) (n : Neutral Z) (o : On Rᶜ Z) :
    rk (φ I ⊓ φ X ⊓ (φ Z).pow κ) = rk (φ I ⊓ φ X) * rk Z := by
  have l {I : L.Sub κ} (i : On R I) : rk (φ I) * rk Z ≤ rk (φ I ⊓ (φ Z).pow κ) := by
    simpa [rk_inf_pow (On.indep_compl i o)] using rk_inf_le_spec φ I (Z.pow κ)
  have a := h.rk_inf_pow_le c (Class.inf _ (span_of_on i) (span_of_on x)) n o
  have b := (rk_mono (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le inf_le_right inf_le_right))).trans
    (h.rk_inf_pow_le c (Class.sup _ (span_of_on i) (span_of_on x)) n o)
  have e := rk_sup_add_inf (φ I ⊓ (φ Z).pow κ) (φ X ⊓ (φ Z).pow κ)
  rw [← inf_inf_distrib_right] at e
  linarith [l i, l x, congr(rk Z * $(rk_sup_add_inf (φ I) (φ X)))]

theorem exists_scaled (c : S.Countable) (d : Disjoint S F.sites) (d' : Disjoint (S ∪ F.sites) F'.sites) (A : ∀ t, Space Q (ι t) κ) {z : ℝ} (p : 0 < z)
    (h : ∀ t, Q.Ratio (fun i => card (ι t i)) z) {I : L.Sub (T × κ)} {M : ∀ V : L.Div, (Red V).Sub (T × κ)} (i : On (S ∪ F.sites) I) (b : Bdl I)
    (l : I ≤ F.sub (.pi A)) (j : ∀ V, RedOn V (S ∪ F.sites) (M V)) (k : ∀ V, M V ≤ red V (F.sub (.pi A))) :
    ∃ I' : L.Sub T, On (S ∪ (F.sites ∪ F'.sites)) I' ∧ Bdl I' ∧ ht I' ≤ (4 * z)⁻¹ * ht I ∧ rk I' = (4 * z)⁻¹ * rk I ∧
      (∀ {K : Lin} [Ranked K] {φ : Spec L K} (E : T → L.Sub Unit), IsLiouvilleReduction φ → (∀ t, On S (E t)) →
        rk (φ I' ⊓ diag (φ <| E ·)) = (4 * z)⁻¹ * rk (φ I ⊓ marked κ (φ <| E ·))) ∧
      ∀ V, ∃ M', RedOn V (S ∪ (F.sites ∪ F'.sites)) M' ∧ dist M' (red V I') ≤ (4 * z)⁻¹ * dist (M V) (red V I) ∧
        ∀ X, (∀ t, RedOn V (F.sites ∪ F'.sites)ᶜ (X t)) → rk (M' ⊓ diag X) = (4 * z)⁻¹ * rk (M V ⊓ marked κ X) := by
  obtain ⟨m, Z, f, g, n, o, e, tf, tg, inv⟩ := exists_squeeze (Set.disjoint_union_left.1 d').2 A p h
  have off : On (S ∪ F.sites)ᶜ Z := On.compl o d'
  have ind := On.indep_compl i off
  have s : S ∪ F.sites ⊆ S ∪ (F.sites ∪ F'.sites) := by grind
  have o : On (S ∪ (F.sites ∪ F'.sites)) Z := On.inr (On.inr o)
  have mono {K : Lin} {X Y : K.Sub (T × κ)} (l : X ≤ Y) : X.right (Fin m) ≤ Y.right _ := pi_mono fun _ => l
  have col {K : Lin} (X : T → K.Sub Unit) : coloured (·.2.1) X = (marked κ X).right (Fin m) := by ext; simp [marked]
  have key {K : Lin} [Ranked K] {φ : Spec L K} {f' : K.Map _ _} {g' : K.Map _ _} (r : Reduces φ f f') (r' : Reduces φ g g')
      (le : ∀ X : L.Sub (T × κ), On (S ∪ F.sites) X → rk (φ X ⊓ (φ Z).pow _) ≤ rk (φ X) * rk Z) :
      φ (f.image ((I ⊓ Z.pow _).right _)) = f'.image ((φ I ⊓ (φ Z).pow _).right _) ∧ ∀ M ≤ φ (F.sub (.pi A)), ∀ X,
        (∀ x ∈ coloured (·.2.1) X, f' x ∈ diag X) → (∀ x ∈ diag X, g' x ∈ coloured (·.2.1) X) →
        rk (f'.image ((M ⊓ (φ Z).pow _).right _) ⊓ diag X) = m * rk (M ⊓ marked κ X ⊓ (φ Z).pow _) := by
    have E {X : L.Sub (T × κ)} (x : On (S ∪ F.sites) X) : (φ X ⊓ (φ Z).pow _).right (Fin m) = φ ((X ⊓ Z.pow _).right _) := by
      rw [Lax.map_right, eq_of_le_of_rk_le (φ.inf_le X (Z.pow _)) (by simpa [rk_inf_pow (On.indep_compl x off)] using le X x), Lax.map_pow]
    have inv' {M} (l : M ≤ φ (F.sub (.pi A))) x (h : x ∈ (M ⊓ (φ Z).pow _).right (Fin m)) : g' (f' x) = x := sub_eq_zero.1 <| mem_bot.1 <|
      (show φ (⊥ : L.Sub (Fin m × T × κ)) = ⊥ by simp) ▸ ((r'.comp r).sub .id).mapsTo (fun x h => mem_bot.2 (sub_eq_zero.2 (inv x h))) x (E (On.inr (F.on_sub (.pi A))) ▸ mono (inf_le_inf_right _ l) h)
    refine ⟨.symm (eq_of_le_of_rk_le ?_ ?_), fun M l X a b => ?_⟩
    · rw [E i]; exact Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 (r.mapsTo (fun x h => Lin.Map.mem_image.2 ⟨x, h, rfl⟩) x h)
    · rw [← inf_top_eq (f'.image _), rk_image_inf (X := ⊤) (inv' (φ.mono l)) (by simp) (by simp), inf_top_eq, E i, Spec.rk_eq, Spec.rk_eq]
      exact f.rk_image_le _
    · rw [rk_image_inf (inv' l) a b, col, ← right_inf, rk_right, inf_right_comm, Nat.card_fin]
  have B : Bdl (I ⊓ Z.pow (T × κ)) := Bdl.inf b (Bdl.pow n.1)
  refine ⟨f.image ((I ⊓ Z.pow _).right _), Class.HasMap.image (On.inr tf.on) (Class.right _ (Class.inf _ (On.mono i s) (Class.pow _ o))),
    Class.HasMap.image tf.neutral.1 (Bdl.right B), ?_, ?_, fun {K} _ φ E h x => ?_, fun V => ?_⟩ <;> rw [← e]
  · have := (Lin.Map.mor_zero_iff.2 tf.neutral).ht_ker_add_image (D := 0) (Bdl.right B)
    rw [ht_right B, ht_inf_pow b n.1 ind, n.2, map_zero, Nat.card_fin] at this
    linarith [ht_nonneg (Bdl.inf (Bdl.right B) (Class.HasMap.preimage tf.neutral.1 Bdl.bot))]
  · rw [← inf_top_eq (f.image _), rk_image_inf (X := ⊤) (fun x h => inv x (mono (inf_le_inf_right _ l) h)) (by simp) (by simp), inf_top_eq, rk_right,
      rk_inf_pow ind, Nat.card_fin]; ring
  · have ex {κ μ : Type} [Finite κ] [Finite μ] {c : κ → T} {c' : μ → T} {f} (t : IsColourPreserving (L := L) (F.sites ∪ F'.sites) c c' f) :
        ∃ f' : K.Map κ μ, Reduces φ f f' ∧ ∀ x ∈ φ (coloured c E), f' x ∈ φ (coloured c' E) := by
      obtain ⟨u, r⟩ := Keeps.reduces (φ := φ) (R := f.graph) (u := f) (by rw [Keeps, ← h.map_eq _ t.neutral, Spec.rk_eq]) (by simp)
      exact ⟨⟨u, r.elim fun _ h => ⟨_, h.2⟩⟩, r, r.mapsTo (t.mapsTo fun t => On.compl (x t) (by simp_all [disjoint_comm]))⟩
    obtain ⟨f', r, a⟩ := ex tf; obtain ⟨g', r', a'⟩ := ex tg
    obtain ⟨u, v⟩ := key r r' fun X x => (h.rk_inf_pow_le (c.union F.finite.countable) (span_of_on x) n off).trans_eq (mul_comm ..)
    have dg {K : Lin} (X : T → K.Sub Unit) : diag X = (pi X).reindex (.prodPUnit T) := by ext; simp [diag]
    have mk : φ (marked κ E) = marked κ (φ <| E ·) := by simp [marked]
    rw [show φ (coloured id E) = diag (φ <| E ·) by rw [show coloured id E = _ from dg E, dg]; simp, col, Lax.map_right, mk, ← col] at a a'
    rw [u, v _ (φ.mono l) _ a a', ← mk, rk_inf_pow_neutral_eq_mul (X := marked κ E) h (c.union F.finite.countable) i (On.inl (Class.pi _ fun t => Class.pow _ (x t))) n off]; ring
  obtain ⟨f', r, a⟩ := tf.mod V; obtain ⟨g', r', a'⟩ := tg.mod V
  obtain ⟨u, v⟩ := key r r' fun X x => (rk_inf_pow_red (On.redOn x) off).le
  refine ⟨f'.image ((M V ⊓ (red V Z).pow _).right _), Class.HasMap.image (P := RedOn V _) (show RedOn V _ f'.graph from (redMap_eq r).1 ▸ On.redOn (On.inr tf.on))
    (Class.right _ (Class.inf _ (span_mono (j V) s) (Class.pow _ (On.redOn o)))), ?_, fun X x => ?_⟩
  · have := rk_inf_pow_red (Class.inf _ (j V) (On.redOn i)) off
    rw [inf_inf_distrib_right, rk_inf_eq_dist, rk_inf_pow_red (j V) off, rk_inf_pow_red (On.redOn i) off, rk_inf_eq_dist] at this
    grw [u, Lin.Map.dist_image_le, dist_right, Nat.card_fin, mul_assoc]; gcongr; linarith
  · rw [v _ (k V) X (a X x) (a' X x), marked, rk_inf_pow_red (S := F'.sitesᶜ) (Class.inf _ (span_mono (j V) d'.subset_compl_right)
      (Class.pi _ fun t => Class.pow _ (span_mono (x t) (by simp)))) (by simpa)]; ring

variable {Y : T → L.Sub Unit} (c : Shadow.Code L T R)

theorem test_bot : c.test V (fun _ => ⊥) = rk (c.low V) / c.unit := by
  rw [Code.test, show marked c.κ (fun _ : T => (⊥ : (Red V).Sub Unit)) = ⊥ by ext; simp [marked, funext_iff], excess_bot₂]

variable {c} in
theorem abs_test_sub {c' h} (k : c.Close c' V h) {X} (x : ∀ t, RedOn V Rᶜ (X t)) : |c.test V X - c'.test V X| ≤ h := by
  obtain ⟨u, v, -, -, e⟩ := k
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, e⟩ := e ⟨X, x⟩
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable (W Y) in
structure Spells (x : Word L T S J) : Prop where
  bounded : x.Bounded 2
  size {l l'} : ht c.sub / c.unit ≤ l → Sums W c.loss l → 3 * l ≤ l' → x.Size W l'
  total (V : L.Div) : x.count + x.defect V = -(c.test V (red V <| Y ·) + c.test V fun _ => ⊥)
  low {V X} : (∀ t, RedOn V Jᶜ (X t)) → sols (x.low V) X = (c.test V (fun _ => ⊥) - c.test V fun t => red V (Y t) ⊓ X t) / 4
  rk_eq : rk x.sub / card T = rk (c.sub ⊓ marked _ Y) / c.unit / 4
  specialisationCompat {K : Lin} [Ranked K] {φ : Spec L K} (E : T → L.Sub Unit) : IsLiouvilleReduction φ → (∀ t, On S (E t)) →
    sols (φ x.sub) (φ <| E ·) = rk (φ (c.sub ⊓ marked _ Y) ⊓ marked _ (φ <| E ·)) / c.unit / 4

variable {c} in
theorem Spells.close {c' h h'} {x y : Word L T S J} (a : Spells W Y c x) (b : Spells W Y c' y) (k : c.Close c' V h) (o : ∀ t, On Rᶜ (Y t)) (l : R ⊆ J)
    (le : 2 * h ≤ h') : x.Close y V h' := by
  have u := abs_le.1 (abs_test_sub k fun _ => Class.bot _)
  refine ⟨?_, fun X e => ?_⟩
  · have := abs_le.1 (abs_test_sub k (On.redOn <| o ·))
    rw [a.total, b.total, abs_le]; constructor <;> linarith
  · have := abs_le.1 (abs_test_sub k fun t => Class.inf _ (On.redOn (o t)) (span_mono (e t) (Set.compl_subset_compl.2 l)))
    rw [a.low e, b.low e, abs_le]; constructor <;> linarith

theorem exists_spells [Nonempty T] (s : S.Countable) (d : Disjoint S F.sites) (d' : Disjoint (S ∪ F.sites) F'.sites) (y : ∀ t, On S (Y t) ∧ Neutral (Y t))
    (c : Shadow.Code L T F.sites) (A : ∀ t, Space Q (ι t) c.κ) (h : ∀ t, Q.Ratio (fun i => card (ι t i)) (c.unit / card T)) (l : c.sub ≤ F.sub (.pi A))
    (o : ∀ V, RedOn V F.sites (c.low V)) : ∃ x : Word L T S (F.sites ∪ F'.sites), Spells W Y c x := by
  have u := c.unit_pos
  have N : Neutral (marked c.κ Y) := Class.pi _ fun t => Class.pow _ (y t).2
  have O : On (S ∪ F.sites) (marked c.κ Y) := On.inl (Class.pi _ fun t => Class.pow _ (y t).1)
  have mk V : marked c.κ (red V <| Y ·) = red V (marked c.κ Y) := by simp [marked]
  obtain ⟨I, i, b, H, r, fair, low⟩ := exists_scaled (I := c.sub ⊓ marked _ Y) (M := fun V => c.low V ⊓ red V (marked _ Y)) s d d' A (by positivity) h
    (Class.inf _ (On.inr c.on) O) (Bdl.inf c.bdl N.1) (inf_le_left.trans l) (fun V => Class.inf _ (span_mono (o V) (by simp)) (On.redOn O))
    fun V => inf_le_left.trans ((c.low_le V).trans ((red V).mono l))
  have e x : (4 * (c.unit / card T))⁻¹ * x = card T * (x / c.unit / 4) := by field
  have z : (card T : ℝ) ≠ 0 := by positivity
  simp only [e] at H r fair low
  choose M m near low using low
  let E := exc c.sub (marked _ Y) + rk c.sub
  let D V := E - exc (c.low V) (red V (marked _ Y)) - rk (c.low V)
  have E2 : E ≤ 2 * c.unit := by
    have := (rk_mono l).trans_eq (show _ = c.unit by simp [fun t => F.rk_sub _ (h t)]; field)
    linarith [excess_le_rk₂ c.sub (marked _ Y)]
  have facts V : let j := rk (red V c.sub ⊓ red V (marked _ Y)) - rk (c.sub ⊓ marked _ Y)
      dist (c.low V ⊓ red V (marked _ Y)) (red V (c.sub ⊓ marked _ Y)) ≤ D V ∧ D V ≤ j + 2 * (rk c.sub - rk (c.low V)) := by
    have a := inf_le_inf_right (red V (marked _ Y)) (c.low_le V)
    have t := dist_triangle_right (c.low V ⊓ red V (marked _ Y)) (red V (c.sub ⊓ marked _ Y)) (red V c.sub ⊓ red V (marked _ Y))
    have x := excess_inf_right_le (red V c.sub) (c.low V) (red V (marked _ Y))
    rw [dist_of_le a, dist_of_le ((red V).inf_le c.sub (marked _ Y)), Spec.rk_eq] at t; rw [excess_of_ge₂ a, excess_of_ge₂ (c.low_le V), Spec.rk_eq] at x
    simp only [D, E, excess_eq_rank_sub_rank_inf₂]; constructor <;> linarith [rk_mono a]
  have quarter {x y : ℝ} (p : 0 ≤ x) (l : x / c.unit ≤ y) : card T * (x / c.unit / 4) ≤ card T * y := by gcongr _ * ?_; linarith [div_nonneg p u.le]
  refine ⟨⟨I, M, -(E / c.unit), (D · / c.unit), i, b, m, fun V => (near V).trans (quarter dist_nonneg (by grw [(facts V).1]))⟩,
    ⟨?_, fun V => (div_le_iff₀ u).2 ?_⟩, fun {l l'} a k le => ?_, fun V => ?_, fun {V X} x => ?_, by simp [r], fun E f x => by simp [sols, fair E f x]⟩
  · rwa [abs_neg, abs_of_nonneg (div_nonneg (add_nonneg (exc_nonneg ..) (rk_nonneg _)) u.le), div_le_iff₀ u]
  · linarith [exc_nonneg (c.low V) (red V (marked _ Y)), rk_nonneg (c.low V)]
  · have p := (div_nonneg (ht_nonneg c.bdl) u.le).trans a
    have q := ht_nonneg (Bdl.inf c.bdl N.1)
    refine ⟨H.trans (quarter q (by grw [ht_inf_le c.bdl N.1, N.2, add_zero]; linarith)), fun G V m d => ?_⟩
    have j := (sum_inf_le (liouville_red (fun j k => (m j k).toPosDiv) d) c.bdl N.1).trans
      (show _ ≤ ht c.sub by linarith [N.2, ht_nonneg (Bdl.sup c.bdl N.1)])
    refine le_trans ?_ ((add_le_add ((div_le_div_of_nonneg_right j u.le).trans a) (mul_le_mul_of_nonneg_left (k G V m d) zero_le_two)).trans (by linarith))
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j k => ?_
    have := (m j k).pos
    dsimp only; grw [(facts _).2, Code.loss]; exact le_of_eq (by ring)
  · rw [test_bot, Code.test, mk]; ring
  · rw [sols, low V X x, test_bot, Code.test, excess_eq_rank_sub_rank_inf₂, inf_assoc, show red V (marked _ Y) ⊓ marked c.κ X = marked _ fun t => red V (Y t) ⊓ X t by
      ext; simp [marked, forall_and]]; field

end RankTwoForms.Planes.Codes
