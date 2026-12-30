import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests
import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.Foundations.Limit.StrictConstants

namespace SteinbergRankThree.Descent.Matrices.Pieces

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Lin.Sub Equiv

variable {K F : Lin} [Tensor K] [Tensor F] {α ι κ μ : Type} [Finite α] [Finite ι] [Finite κ] [Finite μ] {S H P : Set Site} {a δ t : ℝ}
  {e : SitedFieldEmbedding K F} {M E E' : F.Sub Unit} {V : K.Sub Unit} {X : F.Sub κ}

theorem rk_tens_le_add (X : F.Sub κ) (B : F.Sub ι) (f : Mat ι μ) : rk (X.tens B) ≤ rk (X.tens (B ⊓ ker f)) + rk (X.tens (B.map f)) := by
  rw [← rk_exact (f.right κ), tens_inf_ker_right]; gcongr
  rw [map_le_iff]
  exact (inf_le_inf_left _ (by gcongr; exact (gc f).le_u_l B) : X.tens B ≤ X.tens ((B.map f).comap f)).trans ((tens_comap ..).le.trans inf_le_right)

theorem rk_tens_le (e : SitedFieldEmbedding K F) {C : Class K} (h : ∀ B : K.Sub Unit, C B → rk (X ⊓ (e B).pow κ) ≤ a * rk B + δ) {B : K.Sub ι} (b : C B) :
    rk (X.tens (e B)) ≤ a * rk B + δ * Nat.card ι := by
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, (∀ x ∈ B, ∀ i ∉ s, x i = 0) → rk (X.tens (e B)) ≤ a * rk B + δ * s.card by simpa using this .univ
  intro s z
  induction s using Finset.cons_induction generalizing B with
  | empty =>
    obtain rfl : B = ⊥ := bot_unique fun x m => funext fun i => z x m i (by simp)
    simp [rk_bot]
  | cons i s _ ih =>
    let f : Mat ι Unit := .pull fun _ => i
    have p := ih (B := B ⊓ ker f) (by in_class) fun x m j n => by
      obtain rfl | d := eq_or_ne j i
      · simpa [f, funext_iff] using (mem_inf.1 m).2
      · exact z x m.1 j (by simp [d, n])
    have q := h (B.map f) (C.map b)
    have r := rk_tens_le_add X (e B) f
    rw [← tens_unit, rk_reindex, Hom.map_map] at q
    rw [Hom.map_inf, Hom.map_comap, Lax.map_bot] at p
    rw [← rk_exact f B, Finset.card_cons]; push_cast; linarith

def Peak (e : SitedFieldEmbedding K F) (M : F.Sub Unit) (t : ℝ) (V : K.Sub Unit) : Prop := ∀ Z, rk (M ⊓ e Z) - t * rk Z ≤ rk (M ⊓ e V) - t * rk V

theorem exists_peaks [Complete K] [Complete F] (e : SitedFieldEmbedding K F) (o : On S M) :
    ∃ V : ℝ → K.Sub Unit, Antitone V ∧ (∀ t, On S (V t)) ∧ ∀ t, Peak e M t (V t) :=
  ⟨shadowOver e (.ind M), Flag.antitone _, shadowOver_on e (Shadow.lawSupportedIn_ind M) (fun t => by rw [Flag.ind_apply]; split_ifs <;> in_class),
    fun t Z => by simpa [Flag.meanOn_ind] using (isShadow_shadowOver e (Shadow.lawSupportedIn_ind M)).max t (e.range_self Z)⟩

theorem Peak.eq_bot (p : Peak e M t V) (l : 1 < t) : V = ⊥ := by
  have h := p ⊥; have k := rk_mono (inf_le_right (a := M) (b := e V))
  simp only [Lax.map_bot, inf_bot_eq, rk_bot, Emb.rk_eq] at h k
  exact rk_eq_zero.1 (le_antisymm (by nlinarith) (rk_nonneg _))

theorem Peak.tail (p : Peak e M t V) (z : 0 ≤ t) (Y : F.Sub ι) : rk (Y ⊓ M.pow ι) ≤ rk (Y ⊓ (M ⊓ e V).pow ι) + Nat.card ι * t := by
  have h := p ⊤
  grw [rk_le_rk_add_excess _ (Y ⊓ (M ⊓ e V).pow ι), excess_inf_inf, excess_self₃, zero_add, excess_of_ge₂ (pow_mono inf_le_left), rk_pow, rk_pow, ← mul_sub]
  gcongr
  simp at h; linarith [mul_nonneg z (rk_nonneg V)]

theorem Peak.exc_le_mul_of_peak (p : Peak e M t V) {W : F.Sub ι} {R : K.Sub ι} (m : W ≤ M.pow ι) (l : W ≤ e (R ⊔ V.pow ι)) :
    exc W ((M ⊓ e V).pow ι) ≤ t * exc R (V.pow ι) := by
  have h := rk_tens_le e (X := M) (a := t) (δ := rk (M ⊓ e V) - t * rk V) (C := ⊤) (fun Z _ => by rw [pow_unit]; linarith [p Z])
    (B := R ⊔ V.pow ι) trivial
  have k (Y : F.Sub ι) : (M.tens Y).reindex (.punitProd ι) = M.pow ι ⊓ Y := by ext; simp
  have : W ⊔ (M ⊓ e V).pow ι ≤ M.pow ι ⊓ e (R ⊔ V.pow ι) := sup_le (le_inf m l) (by rw [pow_inf]; gcongr; simp)
  rw [← rk_reindex (.punitProd ι), k] at h
  simp only [exc, rk_pow]; linarith [rk_mono this]

theorem exists_perm_into {T : Set Site} (s : S.Countable) (t : T.Countable) (i : (H \ S).Infinite) (d : Disjoint S T) :
    ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ g '' T ⊆ H \ S := by
  simpa [d.symm.inter_eq] using Limit.exists_into (F := H \ S) s t (by simpa)

theorem exists_cancel_in [Complete F] [IsRich F] (l : E' < E) (s : S.Countable) (o' : On S E') (o : On S E) (i : (H \ S).Infinite) :
    ∃ c : Cancel S E' E, c.new ⊆ H \ S := by
  obtain ⟨c, -⟩ := exists_cancel l s o' o s
  obtain ⟨g, f, l⟩ := exists_perm_into s c.countable i c.disjoint
  exact ⟨c.copy g (Site.image_of_fix f) (On.fixed o' f) (On.fixed o f), by simpa using l⟩

theorem copies_down (c : Cancel S E' E) {g : α → Perm Site} (f : ∀ a, ∀ s ∈ S ∪ c.new, g a s = s) (X : F.Sub κ) :
    copies g (c.down X) = c.down (copies g X) := by
  ext y
  rw [c.mem_down, ← pow_right, right, copies, copies, ← pi_sup]
  simp only [mem_pi, c.perm_down (f _), c.mem_down]; exact forall_comm

theorem excess_inf_pow_pow (X : F.Sub κ) (l : E' ≤ E) : exc (X ⊓ E.pow κ) (E'.pow κ) = rk (X ⊓ E.pow κ) - rk (X ⊓ E'.pow κ) := by
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, ← pow_inf, inf_eq_right.2 l]

theorem slope_nonneg (h : Stable P a 0 X) : 0 ≤ a := (rk_nonneg _).trans (by simpa using h (On _).top)

theorem excess_along_image_eq_rank (c : Cancel S E' E) (X : F.Sub κ) : exc ((c.along κ).image X) (E'.pow _) = rk X := by
  have z : (c.along κ).preimage (E'.pow _) = ⊥ := by simpa only [Cancel.down, bot_sup_eq, pow_left] using c.down_bot (κ := κ)
  generalize c.along κ = f at *
  have k : f.ker = ⊥ := bot_unique (le_trans (by unfold Lin.Map.ker; gcongr; simp) z.le)
  rw [excess_eq_rank_sub_rank_inf₂, ← Lin.Map.image_inf_preimage, z, Lin.Map.rk_image, k]; simp [rk_bot]

theorem sup_inf_sup_pow {N C : F.Sub κ} (i : Indep X E) (j : Indep N E) (l : N ≤ C) : (X ⊔ N) ⊓ (E.pow κ ⊔ N) ⊓ C = N ⊔ X ⊓ E.pow κ ⊓ C := by
  rw [← inf_sup_assoc_of_le (E.pow κ) (le_sup_right (a := X) (b := N)), sup_inf_pow i j, sup_assoc, sup_eq_right.2 (inf_le_left (a := N)), sup_comm,
    sup_inf_assoc_of_le _ l]

theorem stable_down (h : Stable P a 0 X) (c : Cancel S E' E) (d : Disjoint P (S ∪ c.new)) (x : On c.newᶜ X) :
    Stable P a ((a * rk E' - rk (X ⊓ E'.pow κ)) / (rk E - rk E')) (c.down X) := fun B b => by
  have i : Indep X c.Q := (On.indep_compl c.on_Q x).symm
  have j : Indep E' c.Q := On.indep c.on_bot c.on_Q c.disjoint
  have o : On Pᶜ (c.ψ.image B) := Class.HasMap.image (On.compl c.on_ψ d) b
  have o' := On.compl c.in_on.2 d; have o'' := On.compl (On.inl c.on_bot) d
  obtain ⟨C, eq⟩ : ∃ C, C = c.ψ.image B ⊔ E'.pow _ := ⟨_, rfl⟩
  have lo : E'.pow _ ≤ C := eq ▸ le_sup_right
  have lo' : E'.pow _ ≤ C.right κ := by rw [← pow_right]; gcongr
  have bound := rk_tens_le (.id F) (C := On Pᶜ) (fun _ b => h b) (B := C ⊓ c.Q.pow _) (by rw [eq]; in_class)
  have size : rk (C ⊓ c.Q.pow _) ≤ c.n * rk E' * rk c.Q + rk B := by
    grw [rk_le_rk_add_excess _ (E'.pow _ ⊓ c.Q.pow _), excess_inf_right_le, rk_inf_pow (by indep), rk_pow, eq, excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂,
      Lin.Map.rk_image_le, Nat.card_fin]
  have into : (c.along κ).image (c.down X ⊓ B.pow κ) ≤ (X.left _ ⊔ E'.pow _) ⊓ (c.Q.pow _ ⊔ E'.pow _) ⊓ C.right κ := by
    refine le_inf (le_inf ?_ ?_) ?_
    · rw [Lin.Map.image_le_iff, ← pow_left, ← left_sup]; exact inf_le_left
    · grw [le_top (a := c.down X ⊓ _), ← pow_sup]
      exact (le_sup_left.trans c.range_along.le).trans (pow_mono (sup_le le_sup_right (inf_le_right.trans le_sup_left)))
    · refine Lin.Map.image_le_iff.2 fun y m => Lin.Map.mem_preimage.2 (mem_right.2 fun k => ?_)
      rw [c.along_apply, eq]; exact le_sup_left (a := c.ψ.image B) (Lin.Map.mem_image.2 ⟨_, mem_pow.1 m.2 k, rfl⟩)
  have tens : X.tens (C ⊓ c.Q.pow _) = X.left _ ⊓ c.Q.pow _ ⊓ C.right κ := by rw [Lin.Sub.tens, right_inf, pow_right]; ac_rfl
  rw [sup_inf_sup_pow (by indep) (by indep) lo', ← tens] at into
  have low : ((X ⊓ E'.pow κ) ⊓ c.Q.pow κ).left (Fin c.n) ≤ X.tens (C ⊓ c.Q.pow _) ⊓ E'.pow _ := by
    rw [tens, left_inf, left_inf, pow_left, pow_left]; exact le_inf (le_inf (inf_le_inf_right _ inf_le_left) (inf_le_of_left_le (inf_le_right.trans lo')))
      (inf_le_of_left_le inf_le_right)
  rw [SitedFieldEmbedding.id_apply] at bound
  have := slope_nonneg h
  grw [← excess_along_image_eq_rank c (c.down X ⊓ _), into, excess_sup_le₂, excess_self₃, excess_eq_rank_sub_rank_inf₂, bound, size, ← low, rk_left, rk_inf_pow (by indep), div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left c.scale]
  rw [Nat.card_fin]; linarith

end SteinbergRankThree.Descent.Matrices.Pieces
