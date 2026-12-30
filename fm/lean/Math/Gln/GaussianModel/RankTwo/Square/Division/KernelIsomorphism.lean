import Gln.GaussianModel.RankTwo.Square.Division.Multiplication

namespace RankTwoForms.Multiply
open GaussianFoundations GaussianFoundations.Rules Filter Topology GaussianFoundations.Flow Lin.Sub
variable {L : Lin} [World L] {Z : Flow} {C : Rules.Square L Z} {F G : Factor C} {ι β : Type} [Finite ι] {S : Set Site} {a b : Z → ℝ} {v v' ε : ℝ}

theorem pow_inf_mark {X K : L.Sub Unit} {A : L.Sub ι} (x : On S X) (k : On S K) (o : On Sᶜ A) :
    X.pow ι ⊓ (A ⊔ K.pow ι) = (K ⊓ X).pow ι ⊔ A ⊓ X.pow ι := by
  have i {Y : L.Sub Unit} (y : On S Y) := (On.indep_compl y o).symm
  refine (eq_of_le_of_rk_le (by rw [Lin.Sub.pow_inf]; order) ?_).symm
  have := rk_sup_add_inf (X.pow ι) (A ⊔ K.pow ι)
  rw [sup_comm, sup_assoc, ← Lin.Sub.pow_sup, rk_sup_pow (i (by in_class)), rk_sup_pow (i k), rk_pow] at this
  rw [rk_layer_pow (i x) (i (by in_class)) inf_le_right]
  linear_combination this - (Nat.card ι - rk A) * rk_sup_add_inf K X

theorem rk_marks_le {X Y D : L.Sub Unit} {K K' : β → L.Sub Unit} {A : β → L.Sub ι} {s : Finset β} (x : On S X) (y : On S Y) (o : On S D)
    (k : ∀ i, On S (K i)) (k' : ∀ i, On S (K' i)) (ex : X ⊓ D = ⊥) (ey : Y ⊓ D = ⊥) (e : exc X (Y ⊔ D) ≤ ε)
    (h : ∀ i ∈ s, On Sᶜ (A i) ∧ exc (K i ⊓ X) (K' i ⊓ Y ⊔ D) ≤ ε) :
    rk (X.pow ι ⊓ s.inf fun i => A i ⊔ (K i).pow ι) ≤ rk (Y.pow ι ⊓ s.inf fun i => A i ⊔ (K' i).pow ι) + (2 * s.card + 1) * (Nat.card ι * ε) := by
  have pw {X Y : L.Sub Unit} (e : exc X (Y ⊔ D) ≤ ε) : exc (X.pow ι) (Y.pow ι ⊔ D.pow ι) ≤ Nat.card ι * ε := by
    rw [← Lin.Sub.pow_sup, excess_pow]; gcongr
  have emb {Y : L.Sub Unit} {U : L.Sub ι} (e : Y ⊓ D = ⊥) (l : U ≤ Y.pow ι) : rk (U ⊔ D.pow ι) = rk U + rk (D.pow ι) := by
    rw [← rk_sup_add_inf, show U ⊓ D.pow ι = ⊥ by simpa [← Lin.Sub.pow_inf, e] using inf_le_inf_right (D.pow ι) l, rk_bot, add_zero]
  suffices exc (X.pow ι ⊓ s.inf fun i => A i ⊔ (K i).pow ι) ((Y.pow ι ⊓ s.inf fun i => A i ⊔ (K' i).pow ι) ⊔ D.pow ι) ≤
      (2 * s.card + 1) * (Nat.card ι * ε) by
    have := (sub_le_iff_le_add'.2 (rk_le_rk_add_excess _ _)).trans ((excess_sup_right_le _ _ (D.pow ι)).trans this)
    rw [sup_right_idem, emb ex inf_le_left, emb ey inf_le_left] at this
    linarith
  induction s using Finset.cons_induction with
  | empty => simpa using pw e
  | cons i s _ ih =>
    obtain ⟨⟨a, f⟩, h⟩ := (Finset.forall_mem_cons ..).1 h
    have one : exc (X.pow ι ⊓ (A i ⊔ (K i).pow ι)) (Y.pow ι ⊓ (A i ⊔ (K' i).pow ι) ⊔ D.pow ι) ≤ Nat.card ι * ε + Nat.card ι * ε := by
      rw [pow_inf_mark x (k i) a, pow_inf_mark y (k' i) a, sup_sup_distrib_right]
      refine (excess_sup_sup ..).trans (add_le_add (pw f) ((excess_mono₃ le_rfl (sup_le_sup_left (inf_le_right (a := A i)) _)).trans ?_))
      have j {Y : L.Sub Unit} (y : On S Y) := (On.indep_compl y a).symm
      rw [← inf_pow_sup (j y) (j o), exc_inf_pow_eq_rk_mul (j x) (j (by in_class))]
      exact mul_le_mul (by simpa using rk_mono (le_top (a := A i))) e (by simp) (by simp)
    have meet {U V : L.Sub ι} (u : U ≤ Y.pow ι) (v : V ≤ Y.pow ι) : U ⊓ V ⊔ D.pow ι = (U ⊔ D.pow ι) ⊓ (V ⊔ D.pow ι) := by
      refine eq_of_le_of_rk_le (by clear * -; order) ?_
      have := rk_sup_add_inf (U ⊔ D.pow ι) (V ⊔ D.pow ι)
      rw [← sup_sup_distrib_right] at this
      linarith [emb ey u, emb ey v, emb ey (sup_le u v), emb ey (inf_le_of_left_le (b := V) u), rk_sup_add_inf U V]
    rw [Finset.inf_cons, Finset.inf_cons, inf_inf_distrib_left, inf_inf_distrib_left (Y.pow ι), meet inf_le_left inf_le_left]
    exact (excess_inf_inf ..).trans ((add_le_add one (ih h)).trans_eq (by simp; ring))

variable [C.Wide] (l : v ≤ F.width) (l' : v' ≤ G.width) (p : IsProfile a) (q : IsProfile b) (e : v - mass a = v' - mass b)
include l l' p q e

theorem exists_iso (d : Disjoint F.sites G.sites) (x : mass a < v) {s : Set (Z → ℝ)} (fin : s.Finite) (r : ∀ φ ∈ s, IsProfile φ) (hε : 0 < ε) :
    ∃ P P' D : L.Sub Unit, On F.sites P ∧ On G.sites P' ∧ On (F.sites ∪ G.sites) D ∧ 0 < rk P ∧ G.width * rk P' = F.width * rk P ∧
      F.K a ⊓ F.T v ⊓ P' ⊓ D = ⊥ ∧ G.K b ⊓ G.T v' ⊓ P ⊓ D = ⊥ ∧
      ∀ φ ∈ s, exc (F.K (a + φ) ⊓ F.T v ⊓ P') (G.K (b + φ) ⊓ G.T v' ⊓ P ⊔ D) ≤ ε * rk P := by
  have n := mul_pos F.width_pos G.width_pos
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (lt_min (mul_pos hε G.width_pos) (sub_pos.2 x)) 3
  rw [lt_min_iff] at small
  obtain ⟨ω, pω, mω⟩ : ∃ ω : Z → ℝ, IsProfile ω ∧ mass ω = v - mass a - η := by
    obtain ⟨α, t⟩ := (C.eventually_diagonal one_pos).exists
    exact ⟨((v - mass a - η) / mass α) • α, t.fin.profile.smul (div_nonneg (by linarith) t.mass_pos.le), by simp [t.mass_pos.ne']⟩
  have ma := mass_add p pω; have mb := mass_add q pω
  have mul (φ) (m : φ ∈ s) := eventually_imp_distrib_left.2 fun y =>
    multiply d l l' (p.add (r φ m)) (q.add pω) (p.add pω) (q.add (r φ m)) (by abel) (by linarith) y η hη
  have gap (φ) (_ : φ ∈ s) := eventually_imp_distrib_left.2 fun y : mass (b + φ) < v' => C.eventually_mass_le (sub_pos.2 y)
  obtain ⟨α, t, m, mul, gap⟩ := ((C.eventually_diagonal hη).and <| (C.eventually_mass_le hη).and <| (fin.eventually_all.2 mul).and
    (fin.eventually_all.2 gap)).exists
  have pos := t.mass_pos
  have k : v - η + mass α ≤ v := by linarith
  have k' : v' - η + mass α ≤ v' := by linarith
  have rP := F.rk_K_T (p.add pω) (k.trans l); have rP' := G.rk_K_T (q.add pω) (k'.trans l')
  rw [max_eq_left (by linarith)] at rP rP'
  replace rP : _ = mass α := rP.trans (by linarith)
  refine ⟨F.K (a + ω) ⊓ F.T (v - η + mass α), G.K (b + ω) ⊓ G.T (v' - η + mass α), G.Γ (F.K α), by clear * -; member, by clear * -; member,
    by clear * -; member, pos_of_mul_pos_right (rP.symm ▸ pos) F.width_pos.le, by linarith, ?_, ?_, fun φ i => ?_⟩
  · exact rk_eq_zero.1 ((mul_eq_zero_iff_left n.ne').1 ((rk_box_inf d l (k'.trans l') p (q.add pω) t.fin.1).trans
      (C.V_of_le_comass t.fin.1 _ (by linarith [t.comass]))))
  · rw [inf_comm (G.K b ⊓ _)]
    exact rk_eq_zero.1 ((mul_eq_zero_iff_left n.ne').1 ((rk_box_inf d (k.trans l) l' (p.add pω) q t.fin.1).trans
      (C.V_of_le_mass t.fin.1 (by linarith) _)))
  have := mass_add p (r φ i); have := mass_add q (r φ i)
  obtain y | y := le_or_gt v' (mass (b + φ))
  · rw [F.K_inf_T_eq_bot (p.add (r φ i)) l (by linarith), bot_inf_eq, excess_eq_zero₂.2 bot_le]; exact mul_nonneg hε.le (rk_nonneg _)
  have := gap φ i y
  have := excess_trans₂ (mul φ i y) (excess_box_box_le d l l' (p.add pω) (q.add (r φ i)) (p.add pω) (q.add (r φ i)) t (k.trans l)
    (inf_le_inf_right _ (inf_le_inf_left _ (F.T_mono k))) (by and_intros <;> linarith)) le_rfl
  rw [inf_comm (G.K (b + φ) ⊓ _)]
  refine (excess_mono₃ (inf_le_inf_left _ (inf_le_inf_left _ (G.T_mono k'))) le_rfl).trans (le_of_mul_le_mul_left (this.trans ?_) n)
  linear_combination mul_lt_mul_of_pos_right small.1 pos + mul_pos pos pos - ε * G.width * rP

variable {s : Finset β} {φ ψ ρ : β → Z → ℝ} {A : β → L.Sub ι}
  (h : ∀ i ∈ s, IsProfile (φ i) ∧ IsProfile (ψ i) ∧ IsProfile (ρ i) ∧ φ i ⊔ a = a + ρ i ∧ ψ i ⊔ b = b + ρ i ∧ On F.sitesᶜ (A i) ∧ On G.sitesᶜ (A i))
include h

theorem rk_marked_le (d : Disjoint F.sites G.sites) : F.width * rk ((F.K a ⊓ F.T v).pow ι ⊓ s.inf fun i => A i ⊔ (F.K (φ i)).pow ι) ≤
    G.width * rk ((G.K b ⊓ G.T v').pow ι ⊓ s.inf fun i => A i ⊔ (G.K (ψ i)).pow ι) := by
  obtain x | x := le_or_gt v (mass a)
  · simpa [F.K_inf_T_eq_bot p l x] using mul_nonneg G.width_pos.le (rk_nonneg _)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hδ (G.width * (2 * s.card + 1) * Nat.card ι)
  choose pφ pψ pρ ea eb oF oG using h
  obtain ⟨P, P', D, o, o', oD, pos, r, ex, ey, near⟩ := exists_iso l l' p q e d x ((s.finite_toSet.image ρ).insert 0)
    (Set.forall_mem_insert.2 ⟨.zero, Set.forall_mem_image.2 pρ⟩) hε
  have oP : On (F.sites ∪ G.sites) P := On.inl o
  have oP' : On (F.sites ∪ G.sites) P' := On.inr o'
  have key := rk_marks_le (K := fun i => F.K (φ i)) (K' := fun i => G.K (ψ i)) (A := A) (s := s) (by member) (by member) oD (fun _ => by member)
    (fun _ => by member) ex ey (by simpa using near 0 (.inl rfl)) fun i m => ⟨Set.compl_union .. ▸ On.inter (oF i m) (oG i m), by
      simpa only [← ea i m, ← eb i m, F.K_sup (pφ i m) p, G.K_sup (pψ i m) q, inf_assoc] using near _ (.inr ⟨i, m, rfl⟩)⟩
  have ind {F G : Factor C} (d : Disjoint F.sites G.sites) {P : L.Sub Unit} (o : On G.sites P) (oG : ∀ i ∈ s, On G.sitesᶜ (A i)) (a v) (φ : β → Z → ℝ) :
      Indep ((F.K a ⊓ F.T v).pow ι ⊓ s.inf fun i => A i ⊔ (F.K (φ i)).pow ι) P := by
    have k (φ) := On.compl (F.on_K φ) d.symm; have := On.compl (F.on_T v) d.symm
    exact (On.indep_compl o (Class.inf _ (by in_class) (Class.finsetInf _ fun i m => by have := oG i m; in_class))).symm
  rw [Lin.Sub.pow_inf _ P, Lin.Sub.pow_inf _ P', inf_right_comm _ (P.pow ι), inf_right_comm _ (P'.pow ι), rk_inf_pow (ind d o' oG ..),
    rk_inf_pow (ind d.symm o oF ..)] at key
  refine le_of_mul_le_mul_left ?_ pos
  linear_combination mul_le_mul_of_nonneg_left key G.width_pos.le + mul_le_mul_of_nonneg_left small.le pos.le -
    rk ((F.K a ⊓ F.T v).pow ι ⊓ s.inf fun i => A i ⊔ (F.K (φ i)).pow ι) * r

end RankTwoForms.Multiply
