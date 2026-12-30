import Gln.GaussianModel.Foundations.CurveSquare.Factor
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Defs

noncomputable section
namespace GaussianFoundations.Rules.Flatness
open Sheaf
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {S S' : Set Site} {A A' B B' D N N' P U U' X : L.Sub Unit}
  {I I' J : L.Sheaf Unit} {g : Equiv.Perm Site}

def lat (N A : L.Sub Unit) : L.Sheaf Unit := sheaf A ⊔ sheaf N

theorem sat_lat (n : Neutral N) (b : Bdl A) : sat (lat N A) = A ⊔ N := by rw [lat, Hom.map_sup, sat_sheaf b, sat_sheaf n.1]
theorem lies_lat (n : On S N) (a : On S A) : Lies S (lat N A) := Class.sup _ (lies_sheaf a) (lies_sheaf n)
theorem move_lat : move g (lat N A) = lat (perm g N) (perm g A) := by rw [lat, lat, Hom.map_sup, move_sheaf, move_sheaf]
theorem height_lat (n : Neutral N) (b : Bdl A) : height (lat N A) = ht A - ht (A ⊓ N) := by rw [lat, height_sheaf_sup b n.1, n.2, add_zero]

theorem H1_lat (n : Neutral N) (b : Bdl A) (w : ℝ) : H1 (sheaf N) (lat N A) w = h1 (A ⊓ N) A w := by
  rw [lat, H1_sup, ← sheaf_inf b n.1, H1_sheaf ⟨Bdl.inf b n.1, b, inf_le_left⟩]

theorem height_sup_const (n : Neutral N) (h : Sheaf.Apart I (sheaf N)) : height (I ⊔ sheaf N) = (1 - rk N) * height I := by
  have := height_sup_add_inf I (sheaf N)
  rw [← mul_sheaf h, height_mul h, height_neutral n, sat_sheaf n.1] at this
  linarith

theorem len_le_gaps (n : Neutral N) (n' : Neutral N') (l : sheaf N ≤ I) (l' : sheaf N' ≤ I') (k : sheaf N' ≤ J) (s : sat I = ⊤) (s' : sat I' = ⊤)
    (o : On S N) (o' : On Sᶜ N') (i : Lies S I) (i' : Lies Sᶜ I') (j : Lies Sᶜ J) :
    (1 - rk N) * len J I' ≤ ((1 - rk N') * height I - height (I ⊔ J)) + ((1 - rk N) * height I' - height (I ⊔ I')) := by
  have t := len_triangle (F := J ⊔ sheaf N) (G := I ⊔ sheaf N') (H := I' ⊔ sheaf N) (by simp [s]) (by simp [s'])
  have e {J} (k : sheaf N' ≤ J) : I ⊔ sheaf N' ⊔ (J ⊔ sheaf N) = I ⊔ J := by order
  have h {J : L.Sheaf Unit} (j : Lies Sᶜ J) := height_sup_const n (Lies.apart_compl (lies_sheaf o) j).symm
  rw [len, len, len, ← sup_sup_distrib_right, sup_comm (J ⊔ _) (I ⊔ _), e k, e l', h i', h (Class.sup _ j i'),
    height_sup_const n' (Lies.apart_compl i (lies_sheaf o'))] at t
  rw [len]; linarith

theorem sheaf_sup_of_disjoint (b : Bdl B) (b' : Bdl B') (n : Neutral U) (n' : Neutral U') (l : B ≤ U) (l' : B' ≤ U') (d : U ⊓ U' = ⊥) :
    sheaf (B ⊔ B') = sheaf B ⊔ sheaf B' := by
  have h := ht_sup_add_inf (Bdl.sup b b') n.1
  have h' := ht_inf_neutral (Bdl.sup b' n.1) n'
  rw [sup_inf_assoc_of_le _ l, show B' ⊓ U = ⊥ by order, show B ⊔ B' ⊔ U = B' ⊔ U by order, sup_bot_eq, n.2] at h
  rw [sup_inf_assoc_of_le _ l', d, sup_bot_eq] at h'
  have e : sat (sheaf B ⊔ sheaf B') = B ⊔ B' := by rw [Hom.map_sup, sat_sheaf b, sat_sheaf b']
  rw [← e, sheaf_sat_eq_iff, e, height_sheaf_sup b b']
  linarith [ht_nonneg (Bdl.inf b b')]

theorem H0_pairs (h : I ⊓ I' = ⊥) (w : ℝ) : H0 ⊥ ((I ⊔ I') ⊓ J) w ≤ H0 ⊥ (I ⊓ J) w + H0 ⊥ (I' ⊓ J) w + H0 J ((I ⊔ J) ⊓ (I' ⊔ J)) w := by
  have h₁ := H0_subadd bot_le (inf_le_left (a := (I ⊔ I') ⊓ J) (b := I)) w
  have h₂ := H0_subadd bot_le (inf_le_left (a := (I ⊔ J) ⊓ I') (b := J)) w
  have e : (I ⊔ I') ⊓ J ⊔ I = (I ⊔ J) ⊓ I' ⊔ I := by rw [inf_sup_assoc_of_le _ le_sup_left, inf_sup_assoc_of_le _ le_sup_left]; order
  rw [← H0_sup, e, H0_sup, show (I ⊔ J) ⊓ I' ⊓ I = ⊥ by order, show (I ⊔ I') ⊓ J ⊓ I = I ⊓ J by order] at h₁
  rw [← H0_sup, inf_sup_assoc_of_le _ le_sup_right, show (I ⊔ J) ⊓ I' ⊓ J = I' ⊓ J by order] at h₂
  linarith

theorem common_le_H0 (G : Factor C) (b : Bdl B) (b' : Bdl B') (c : C.Const D) (d : B ⊓ B' = ⊥) (s : sheaf (B ⊔ B') = sheaf B ⊔ sheaf B')
    (o : G.Off B) (o' : G.Off B') (k : On G.sitesᶜ D) :
    G.width * (rk ((G.Γ B ⊔ D) ⊓ (G.Γ B' ⊔ D)) - rk D) ≤ H0 (sheaf D) (lat D B ⊓ lat D B') G.width := by
  have e {B : L.Sub Unit} (b : Bdl B) (o : G.Off B) : H0 ⊥ (sheaf B ⊓ sheaf D) G.width = G.width * rk (G.Γ B ⊓ D) := by
    rw [← sheaf_inf b (C.subbundle_of_const c), H0_bot_sheaf (Bdl.inf b (C.subbundle_of_const c)), ← G.rk_Γ (B ⊓ D), G.Γ_inf, G.Γ_eq D]
  have h := H0_pairs (I := sheaf B) (I' := sheaf B') (J := sheaf D) (by rw [← sheaf_inf b b', d, sheaf_bot]) G.width
  rw [← s, e b o, e b' o', e (Bdl.sup b b') (by member)] at h
  have m : rk ((G.Γ B ⊔ G.Γ B') ⊓ D) ≤ rk (G.Γ (B ⊔ B') ⊓ D) := by gcongr; exact sup_le (G.Γ_mono le_sup_left) (G.Γ_mono le_sup_right)
  have r := rk_sup_add_inf (G.Γ B) (G.Γ B')
  have r' := rk_sup_add_inf (G.Γ B ⊔ D) (G.Γ B' ⊔ D)
  rw [← G.Γ_inf, d, G.Γ_bot, rk_bot] at r
  rw [← sup_sup_distrib_right] at r'
  have := G.width_pos
  unfold lat
  linear_combination h + G.width * (m + r' + rk_sup_add_inf (G.Γ B) D + rk_sup_add_inf (G.Γ B') D - rk_sup_add_inf (G.Γ B ⊔ G.Γ B') D - r)

theorem gap_le (n : Neutral N) (n' : Neutral N') (l : sheaf N ≤ I) (l' : sheaf N' ≤ I') (s : sat I = ⊤) (s' : sat I' = ⊤)
    (o : On S N) (o' : On Sᶜ N') (i : Lies S I) (i' : Lies Sᶜ I') (w : ℝ) :
    (1 - rk N') * (height I - H1 (sheaf N) I (w / 2)) + (1 - rk N) * (height I' - H1 (sheaf N') I' (w / 2)) - height (I ⊔ I') ≤
      w * (1 - rk N) * (1 - rk N') - H0 (sheaf N ⊔ sheaf N') ((I ⊔ sheaf N') ⊓ (I' ⊔ sheaf N)) w := by
  have a := Lies.apart_compl i i'
  have h := H1_quotProduct_le (lies_sheaf o) i (lies_sheaf o') i' l l' (w / 2) (w / 2)
  rw [← H1_quotSmul a l l', add_halves] at h
  have m (I J : L.Sheaf Unit) : I • J ≤ I ⊓ J := mul_le_inf I J
  have k := H1_le_of_map (F' := sheaf N • I' ⊔ I • sheaf N') (F := I • I') (G' := sheaf N ⊔ sheaf N') (G := (I ⊔ sheaf N') ⊓ (I' ⊔ sheaf N)) 1
    (sup_le (Sheaf.smul_le_smul_left a l) (Sheaf.smul_le_smul_right a l')) (by order)
    (by rw [Lin.Sub.map_one]; exact sup_le_sup ((m ..).trans inf_le_left) ((m ..).trans inf_le_right))
    (by rw [Lin.Sub.map_one]; exact (m ..).trans (by order)) (by simp [← mul_def, sat_mul a, s, s']) w
  have e := H0_sub_H1 (sheaf N ⊔ sheaf N') ((I ⊔ sheaf N') ⊓ (I' ⊔ sheaf N)) w
  have t := height_sup_add_inf (I ⊔ sheaf N') (I' ⊔ sheaf N)
  rw [show I ⊔ sheaf N' ⊔ (I' ⊔ sheaf N) = I ⊔ I' by order, height_sup_const n' (Lies.apart_compl i (lies_sheaf o')),
    height_sup_const n (Lies.apart_compl (lies_sheaf o) i').symm] at t
  have z := sheaf_sup n n' ▸ height_neutral (Neutral.sup n n')
  simp only [Hom.map_sup, Hom.map_inf, s, s', z, sat_sheaf n.1, sat_sheaf n'.1, top_sup_eq, inf_idem, rk_top, Nat.card_unique, Nat.cast_one,
    (On.indep_compl o o').rk_sup] at e h
  linarith

omit [Sheaves L] in
theorem exc_sup_sup_of_indep (i : Indep A N) (j : Indep B N) : exc (A ⊔ N) (B ⊔ N) = exc A B * (1 - rk N) := by simpa using excess_sup_pow₂ i j

structure Ample (G : Factor C) (S : Set Site) (P N A : L.Sub Unit) (η : ℝ) : Prop where
  const : C.Const N
  on_const : On S N
  reg : C.Reg A
  bdl : Bdl A
  on_bundle : On S A
  span : A ⊔ N = ⊤
  error : G.width * exc P (G.Γ A ⊔ N) + h1 (A ⊓ N) A (G.width / 2) ≤ η

variable {G : Factor C} {η : ℝ}

theorem Ample.sat (h : Ample G S P N A η) : sat (lat N A) = ⊤ := (sat_lat (C.const_neutral h.const) h.bdl).trans h.span

theorem Ample.copy (h : Ample G S P N A η) (p : On G.sites P) (f : ∀ s ∈ G.sites, g s = s) : Ample G (g '' S) P (perm g N) (perm g A) η where
  const := C.ample.perm g h.const
  on_const := On.image h.on_const g
  reg := C.copious_reg.perm g h.reg
  bdl := (subbundle_perm_iff g).2 h.bdl
  on_bundle := On.image h.on_bundle g
  span := by rw [← Hom.map_sup, h.span]; simp
  error := by
    rw [← G.perm_Γ f, ← Hom.map_sup, ← Hom.map_inf, ← On.fixed p f, Emb.excess_hom_eq, h1_perm g ⟨Bdl.inf h.bdl (C.subbundle_of_const h.const), h.bdl, inf_le_left⟩]
    exact h.error

theorem Ample.colength (h : Ample G S P N A η) (h' : Ample G S' P N' A' η) (p : On G.sites P) (d : Disjoint S S') (d₁ : Disjoint G.sites S)
    (d₂ : Disjoint G.sites S') (x : Neutral X) (l : A ≤ X) (u : C.Const U) (ou : On S U) (z : X ⊓ U = ⊥) (t : U ⊔ N = ⊤) :
    (1 - rk N') * (height (lat N A) - η) + (1 - rk N) * (height (lat N' A') - η) - height (lat N A ⊔ lat N' A') ≤
      G.width * (1 - rk P) * (1 - rk N) * (1 - rk N') := by
  have ⟨c, o, r, b, a, _, e⟩ := h
  have ⟨c', o', r', b', a', _, e'⟩ := h'
  have n := C.const_neutral c
  have n' := C.const_neutral c'
  have nu := C.const_neutral u
  have k := gap_le (I := lat N A) (I' := lat N' A') n n' le_sup_right le_sup_right h.sat h'.sat o (On.compl o' d) (lies_lat o a)
    (Lies.compl (lies_lat o' a') d) G.width
  have s := common_le_H0 G b (Bdl.inf nu.1 b') (Class.sup _ c c') (by order) (sheaf_sup_of_disjoint b (Bdl.inf nu.1 b') x nu l inf_le_left z)
    ⟨r, On.compl a d₁⟩ ⟨by member, Class.inf _ (On.compl ou d₁) (On.compl a' d₂)⟩ (Class.sup _ (On.compl o d₁) (On.compl o' d₂))
  have γ {S S' A N} (a : On S A) (o : On S' (N : L.Sub Unit)) (d : Disjoint S S') (d' : Disjoint G.sites S') : Indep (G.Γ A) N :=
    On.indep (G.on_Γ Set.subset_union_left (On.inr a)) o (d'.union_left d)
  have i₁ {U : L.Sub Unit} (o : On S U) := apart_sheaf (On.indep o a' d)
  have e₁ := (i₁ ou).sup_mul (i₁ o)
  have e₂ := (γ a' ou d.symm d₁).symm.sup_inf (γ a' o d.symm d₁).symm
  rw [← sheaf_sup nu n, t, sheaf_top, Sheaf.top_mul, sheaf_mul (i₁ ou), sheaf_mul (i₁ o), ← sheaf_inf nu.1 b'] at e₁
  rw [t, top_inf_eq, ← G.Γ_eq U u (On.compl ou d₁), ← G.Γ_inf] at e₂
  rw [show lat (N ⊔ N') A = lat N A ⊔ sheaf N' by rw [lat, lat, sheaf_sup n n', sup_assoc],
    show lat (N ⊔ N') (U ⊓ A') = lat N' A' ⊔ sheaf N by rw [lat, lat, sheaf_sup n n']; order,
    show G.Γ (U ⊓ A') ⊔ (N ⊔ N') = G.Γ A' ⊔ (N ⊔ N') by order, sheaf_sup n n'] at s
  have q {S S' A N N'} (a : On S A) (o : On S N) (o' : On S' N') (d : Disjoint S S') (d' : Disjoint G.sites S') :
      exc (P ⊔ (N ⊔ N')) (G.Γ A ⊔ (N ⊔ N')) = exc P (G.Γ A ⊔ N) * (1 - rk N') := by
    rw [← sup_assoc, ← sup_assoc, exc_sup_sup_of_indep ((On.indep p o' d').sup_left (On.indep o o' d)) ((γ a o' d d').sup_left (On.indep o o' d)), exc, exc,
      sup_assoc, sup_of_le_right (le_sup_right (b := N))]
  have m := (rk_le_rk_add_excess (P ⊔ (N ⊔ N')) _).trans (add_le_add le_rfl (excess_inf_le₂ _ (G.Γ A ⊔ (N ⊔ N')) (G.Γ A' ⊔ (N ⊔ N'))))
  have q' := q a' o' o d.symm d₁
  rw [sup_comm N'] at q'
  rw [q a o o' d d₂, q', ((On.indep p o d₁).sup_right (On.indep p o' d₂)).rk_sup] at m
  rw [(On.indep o o' d).rk_sup] at m s
  rw [H1_lat n b, H1_lat n' b'] at k
  have := G.width_pos
  linear_combination k + s + G.width * m + mul_le_mul_of_nonneg_left e (sub_nonneg.2 (rk_le_one N')) +
    mul_le_mul_of_nonneg_left e' (sub_nonneg.2 (rk_le_one N))

end GaussianFoundations.Rules.Flatness
