import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Commensurability

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] {β : Type*} {A : K.Sub ι} {W X Y Z : K.Mod ι} {Y' Z' : K.Mod κ}
  {s t : ℝ}

protected theorem Within.self (w : Y ≲ Z) : Y ≲ Z := w

macro_rules | `(tactic| gcongr_discharger) => `(tactic| ((with_reducible apply Within.self); within))

attribute [simp] len_nonneg len_sup len_inf

@[simp] theorem len_self (Y : K.Mod ι) : len Y Y = 0 := by simpa using len_add le_rfl le_rfl (.refl Y)
theorem len_of_le (h : Y ≤ Z) : len Y Z = 0 := by rw [← len_sup, sup_eq_right.2 h, len_self]
theorem len_eq_zero (w : Y ≲ Z := by within) : len Y Z = 0 ↔ Y ≤ Z := ⟨fun h => le_of_len w h.le, len_of_le⟩
@[simp] theorem len_bot (Y : K.Mod ι) : len ⊥ Y = 0 := len_of_le bot_le
@[simp] theorem len_top (Y : K.Mod ι) : len Y ⊤ = 0 := len_of_le le_top
@[simp] theorem len_sup' (Y Z : K.Mod ι) : len (Z ⊔ Y) Z = len Y Z := by rw [sup_comm, len_sup]
@[simp] theorem len_inf' (Y Z : K.Mod ι) : len Y (Z ⊓ Y) = len Y Z := by rw [inf_comm, len_inf]
theorem len_congr_left (h : X ⊔ Z = Y ⊔ Z) : len X Z = len Y Z := by rw [← len_sup, h, len_sup]
theorem len_congr_right (h : X ⊓ Y = X ⊓ Z) : len X Y = len X Z := by rw [← len_inf, h, len_inf]
theorem len_sup_of_le (h : W ≤ Z) : len (Y ⊔ W) Z = len Y Z := len_congr_left (by order)
theorem len_inf_of_le (h : Y ≤ W) : len Y (Z ⊓ W) = len Y Z := len_congr_right (by order)

theorem len_sup_eq (X Y Z : K.Mod ι) (w : X ⊔ Y ≲ Z := by within) : len (X ⊔ Y) Z = len X (Y ⊔ Z) + len Y Z := by
  rw [← len_sup X, ← len_sup Y, len_add le_sup_right le_sup_right (by simpa using w), ← sup_assoc, len_sup]

theorem len_inf_eq (X Y Z : K.Mod ι) (w : X ≲ Y ⊓ Z := by within) : len X (Y ⊓ Z) = len X Y + len (X ⊓ Y) Z := by
  rw [← len_inf X Y, ← len_inf _ Z, len_add inf_le_left inf_le_left (by simpa using w), inf_assoc, len_inf]

theorem len_eq_of_le_left (h : Y ≤ X) (Z : K.Mod ι) (w : X ≲ Z := by within) : len X Z = len X (Y ⊔ Z) + len Y Z := by
  rw [← len_sup_eq X Y Z, sup_eq_left.2 h]

theorem len_eq_of_le_right (X : K.Mod ι) (h : Z ≤ Y) (w : X ≲ Z := by within) : len X Z = len X Y + len (X ⊓ Y) Z := by
  rw [← len_inf_eq X Y Z, inf_eq_right.2 h]

theorem len_mono_left (h : X ≤ Y) (Z : K.Mod ι) (w : Y ≲ Z := by within) : len X Z ≤ len Y Z := by simp [len_eq_of_le_left h Z]
theorem len_mono_right (X : K.Mod ι) (h : Z ≤ Y) (w : X ≲ Z := by within) : len X Y ≤ len X Z := by simp [len_eq_of_le_right X h]

@[gcongr] theorem len_mono (h : W ≤ Y) (h' : Z ≤ X) (w : Y ≲ Z := by within) : len W X ≤ len Y Z :=
  (len_mono_left h X).trans (len_mono_right Y h')

theorem len_sup_le (X Y Z : K.Mod ι) (w : X ⊔ Y ≲ Z := by within) : len (X ⊔ Y) Z ≤ len X Z + len Y Z := by
  rw [len_sup_eq X Y Z]; linarith [len_mono_right X (le_sup_right (a := Y) (b := Z))]

theorem len_inf_le (X Y Z : K.Mod ι) (w : X ≲ Y ⊓ Z := by within) : len X (Y ⊓ Z) ≤ len X Y + len X Z := by
  rw [len_inf_eq X Y Z]; linarith [len_mono_left (inf_le_left (a := X) (b := Y)) Z]

theorem len_triangle (X Y Z : K.Mod ι) (w : X ≲ Y := by within) (w' : Y ≲ Z := by within) : len X Z ≤ len X Y + len Y Z := by
  refine (len_mono_left (le_sup_left (b := Y)) Z).trans ?_
  rw [len_sup_eq X Y Z]; gcongr; exact le_sup_left

theorem len_sup_right (X Y Z : K.Mod ι) (w : X ≲ Y := by within) : len (X ⊔ Z) (Y ⊔ Z) ≤ len X Y :=
  (len_sup_of_le (le_sup_right (a := Y))).trans_le (len_mono_right X le_sup_left w)

theorem len_inf_right (X Y Z : K.Mod ι) (w : X ≲ Y := by within) : len (X ⊓ Z) (Y ⊓ Z) ≤ len X Y :=
  (len_inf_of_le (inf_le_right (a := X))).trans_le (len_mono_left inf_le_left Y w)

theorem len_sup_sup (W X Y Z : K.Mod ι) (w : W ≲ Y := by within) (w' : X ≲ Z := by within) : len (W ⊔ X) (Y ⊔ Z) ≤ len W Y + len X Z :=
  (len_sup_le W X (Y ⊔ Z)).trans (add_le_add (len_mono_right W le_sup_left w) (len_mono_right X le_sup_right w'))

theorem len_inf_inf (W X Y Z : K.Mod ι) (w : W ≲ Y := by within) (w' : X ≲ Z := by within) : len (W ⊓ X) (Y ⊓ Z) ≤ len W Y + len X Z :=
  (len_inf_le (W ⊓ X) Y Z).trans (add_le_add (len_mono_left inf_le_left _) (len_mono_left inf_le_right _))

theorem len_finsetSup_le (F : Finset β) (Y : β → K.Mod ι) (Z : K.Mod ι) (w : ∀ a ∈ F, Y a ≲ Z := by within) :
    len (F.sup Y) Z ≤ ∑ a ∈ F, len (Y a) Z := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a F _ ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (len_sup_le _ _ _ (by simpa using w)).trans (by gcongr; exact ih (by simp_all))

theorem len_finsetInf_le (F : Finset β) (Y : K.Mod ι) (Z : β → K.Mod ι) (w : ∀ a ∈ F, Y ≲ Z a := by within) :
    len Y (F.inf Z) ≤ ∑ a ∈ F, len Y (Z a) := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a F _ ih => rw [Finset.inf_cons, Finset.sum_cons]; exact (len_inf_le _ _ _ (by simpa using w)).trans (by gcongr; exact ih (by simp_all))

theorem len_split (W : K.Mod ι) (h : Z ≤ Y) (w : Y ≲ Z := by within) : len (Y ⊓ W) Z + len Y (Z ⊔ W) = len Y Z := by
  rw [len_eq_of_le_right Y (le_sup_left (a := Z) (b := W)), inf_comm Y (_ ⊔ _), sup_inf_assoc_of_le W h, len_sup', inf_comm, add_comm]

theorem len_submodular_left (X Y Z : K.Mod ι) (w : X ⊔ Y ≲ Z := by within) : len (X ⊔ Y) Z + len (X ⊓ Y) Z ≤ len X Z + len Y Z := by
  linarith [len_sup_eq X Y Z, len_eq_of_le_left (inf_le_left (a := X) (b := Y)) Z, len_mono_right X (show X ⊓ Y ⊔ Z ≤ Y ⊔ Z by order)]

theorem len_modular_left (h : Z ≤ X) (Y : K.Mod ι) (w : X ⊔ Y ≲ Z := by within) : len (X ⊔ Y) Z + len (X ⊓ Y) Z = len X Z + len Y Z := by
  rw [len_sup_eq X Y Z, len_eq_of_le_left (inf_le_left (a := X) (b := Y)) Z, inf_sup_assoc_of_le Y h, len_inf]; ring

theorem len_submodular_right (X Y Z : K.Mod ι) (w : X ≲ Y ⊓ Z := by within) : len X (Y ⊔ Z) + len X (Y ⊓ Z) ≤ len X Y + len X Z := by
  linarith [len_inf_eq X Y Z, len_eq_of_le_right X (le_sup_right (a := Y) (b := Z)), len_mono_left (show X ⊓ Y ≤ X ⊓ (Y ⊔ Z) by order) Z]

theorem len_modular_right (h : Y ≤ X) (Z : K.Mod ι) (w : X ≲ Y ⊓ Z := by within) : len X (Y ⊔ Z) + len X (Y ⊓ Z) = len X Y + len X Z := by
  rw [inf_comm, len_inf_eq X Z Y, ← len_split Z h]; ring

theorem len_sub_len_of_le (h : W ≤ X) (h' : W ≤ Y) (w : X ⊔ Y ≲ W := by within) : len X Y - len Y X = len X W - len Y W := by
  rw [← len_add (le_inf h h') inf_le_left (by within), ← len_add (le_inf h h') inf_le_right (by within)]; simp

theorem len_sub_len_of_ge (h : X ≤ W) (h' : Y ≤ W) (w : W ≲ X ⊓ Y := by within) : len X Y - len Y X = len W Y - len W X := by
  rw [← len_add le_sup_left (sup_le h h') (by within), ← len_add le_sup_right (sup_le h h') (by within)]; simp

theorem len_cocycle (X Y Z : K.Mod ι) (w : X ≲ Y := by within) (w' : Y ≲ Z := by within) (w'' : Z ≲ X := by within) :
    len X Y - len Y X + (len Y Z - len Z Y) = len X Z - len Z X := by
  have e {U V : K.Mod ι} (h : U ≤ X ⊔ Y ⊔ Z) (h' : V ≤ _) w := len_sub_len_of_ge h h' w
  rw [e (U := X), e (U := Y), e (U := X)] <;> first | ring1 | order | within

theorem map_within_iff {f : Mat ι κ} : Y.map f ≲ Z' ↔ Y ≲ Z'.comap f := by simp [Within, map_le_iff]

theorem len_map (f : Mat ι κ) (Y : K.Mod ι) (Z : K.Mod κ) (w : Y.map f ≲ Z := by within) : len (Y.map f) Z = len Y (Z.comap f) := by
  have l : Lin.Sub.ker f ≤ Z.comap f := Lin.Sub.comap_mono f bot_le
  rw [← len_inf Y, ← len_exact f inf_le_left (by simpa using map_within_iff.1 w), len_of_le (Y := Y ⊓ _) (by order), Lin.Sub.map_inf_comap]; simp

theorem len_map_map (f : Mat ι κ) (Y Z : K.Mod ι) (w : Y.map f ≲ Z.map f := by within) : len (Y.map f) (Z.map f) = len Y (Z ⊔ Lin.Sub.ker f) := by
  rw [len_map f Y _, Lin.Sub.comap_map]

theorem len_map_le (f : Mat ι κ) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (Y.map f) (Z.map f) ≤ len Y Z :=
  (len_map_map f Y Z).trans_le (len_mono_right _ le_sup_left)

theorem len_map_eq {f : Mat ι κ} (h : ∀ x ∈ Y ⊔ Z, f.app x = 0 → x = 0) (w : Y ≲ Z := by within) : len (Y.map f) (Z.map f) = len Y Z := by
  have e : (Y ⊔ Z) ⊓ Lin.Sub.ker f = ⊥ := le_bot_iff.1 fun x m => h x m.1 m.2
  simpa [e, Lin.Sub.map_sup] using len_exact f (le_sup_right (a := Y) (b := Z)) (by simpa)

theorem len_comap_comap (f : Mat κ ι) (Y Z : K.Mod ι) (w : Y.comap f ≲ Z.comap f := by within) :
    len (Y.comap f) (Z.comap f) = len (Lin.Sub.map f ⊤ ⊓ Y) Z := by
  rw [← len_map f _ Z (map_within_iff.2 w), ← Lin.Sub.map_inf_comap, top_inf_eq]

theorem len_comap_le (f : Mat κ ι) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (Y.comap f) (Z.comap f) ≤ len Y Z :=
  (len_comap_comap f Y Z).trans_le (len_mono_left inf_le_right _)

theorem len_reindex (e : ι ≃ κ) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (Y.reindex e) (Z.reindex e) = len Y Z := by
  simp only [reindex_eq_map]; exact len_map_eq fun x _ h => funext fun i => by simpa using congrFun h (e i)

theorem len_relImage (R S : K.Mod (ι ⊕ κ)) (Y Z : K.Mod ι) (r : R ≲ S := by within) (w : Y ≲ Z := by within) :
    len (R.relImage Y) (S.relImage Z) ≤ len R S + len Y Z :=
  (len_map_le ..).trans <| (len_inf_inf ..).trans <| by linarith [len_comap_le (.fst : Mat (ι ⊕ κ) ι) Y Z]

theorem len_relImage_le (R : K.Mod (ι ⊕ κ)) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (R.relImage Y) (R.relImage Z) ≤ len Y Z := by
  simpa using len_relImage R R Y Z

theorem len_relPreimage_le (R : K.Mod (κ ⊕ ι)) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (R.relPreimage Y) (R.relPreimage Z) ≤ len Y Z := by
  simpa using len_relImage_le R.relSymm Y Z

theorem len_twist (t : ℝ) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (twist t Y) (twist t Z) = len Y Z := by
  have h t {Y Z : K.Mod ι} (w : Y ≲ Z) : len (twist t Y) (twist t Z) ≤ len Y Z := by simp only [twist_eq_relImage]; exact len_relImage_le _ Y Z
  exact (h t w).antisymm (by simpa using h (-t) (Y := twist t Y) (Z := twist t Z) (by simpa))

theorem len_twist_left (t : ℝ) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (twist t Y) Z = len Y (twist (-t) Z) := by
  simpa using len_twist t Y (twist (-t) Z)

theorem len_twist_right (t : ℝ) (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len Y (twist t Z) = len (twist (-t) Y) Z := by
  simp [len_twist_left (-t) Y Z]

theorem len_prod (Y Z : K.Mod ι) (Y' Z' : K.Mod κ) (w : Y ≲ Z := by within) (w' : Y' ≲ Z' := by within) :
    len (Y.prod Y') (Z.prod Z') = len Y Z + len Y' Z' := by
  have e : (Y.prod Y').map .fst = Y := by ext; rw [mem_map_fst]; simpa using fun _ => ⟨0, zero_mem _⟩
  have e' : (Y.prod Y' ⊓ Z.comap .fst).map .snd = Y' := by ext; rw [mem_map_snd]; exact ⟨by simp +contextual, fun h => ⟨0, by simpa [zero_mem]⟩⟩
  refine (len_inf_eq _ _ _ (w.prod w')).trans ?_
  rw [← len_map _ _ _ (by rwa [e]), ← len_map _ _ _ (by rwa [e']), e, e']

theorem len_sum [Fintype α] {κ : α → Type} [∀ a, Finite (κ a)] {p : ∀ a, Mat ι (κ a)} (hp : Mat.IsSum p) {Y Z : ∀ a, K.Mod (κ a)} (w : ∀ a, Y a ≲ Z a) :
    len (inter fun a => (Y a).comap (p a)) (inter fun a => (Z a).comap (p a)) = ∑ a, len (Y a) (Z a) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨h1, h0, -⟩ := hu (Data.lin K).M
  rw [show (inter fun a => (Z a).comap (p a)) = Finset.univ.inf fun a => (Z a).comap (p a) by ext; simp]
  have l a : (inter fun a => (Y a).comap (p a)) ≲ (Z a).comap (p a) := LE.le.trans_within (fun _ m => mem_inter.1 m a) ((w a).comap _)
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => simp
  | cons a F n ih =>
    have e : ((inter fun a => (Y a).comap (p a)) ⊓ F.inf fun a => (Z a).comap (p a)).map (p a) = Y a := by
      refine le_antisymm (map_le_iff.2 fun _ m => mem_inter.1 m.1 a) fun x m => ⟨(u a).app x, ⟨mem_inter.2 fun b => ?_, mem_finsetInf.2 fun b h => ?_⟩, h1 ..⟩
      · obtain rfl | n := eq_or_ne b a <;> simp [*, zero_mem]
      · simp [h0 a b x (ne_of_mem_of_not_mem h n), zero_mem]
    rw [Finset.inf_cons, Finset.sum_cons, inf_comm, len_inf_eq _ _ _ (by simp [l]), ih, ← len_map _ _ _ (e ▸ w a), e, add_comm]

theorem len_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (Y Z : ∀ a, K.Mod (ι a)) (w : ∀ a, Y a ≲ Z a := by within) :
    len (.sigma Y) (.sigma Z) = ∑ a, len (Y a) (Z a) := len_sum (Mat.isSum_pull _ Function.bijective_id) w

theorem len_pi [Fintype α] (Y Z : α → K.Mod ι) (w : ∀ a, Y a ≲ Z a := by within) : len (.pi Y) (.pi Z) = ∑ a, len (Y a) (Z a) :=
  len_sum (Mat.isSum_pull _ (Equiv.sigmaEquivProd α ι).bijective) w

theorem len_right (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (Y.right κ) (Z.right κ) = Nat.card κ * len Y Z := by
  have := Fintype.ofFinite κ
  simpa [Lin.Sub.right] using len_pi (fun _ : κ => Y) (fun _ => Z)

theorem len_left (Y Z : K.Mod ι) (w : Y ≲ Z := by within) : len (Y.left κ) (Z.left κ) = Nat.card κ * len Y Z := by
  have e (Y : K.Mod ι) : Y.left κ = (Y.right κ).reindex (.prodComm ..) := by ext; simp
  rw [e, e, len_reindex .., len_right Y Z]

theorem len_pow (P Q : K.Mod Unit) (w : P ≲ Q := by within) : len (P.pow ι) (Q.pow ι) = Nat.card ι * len P Q := by
  have e (P : K.Mod Unit) : P.pow ι = (P.right ι).reindex (.prodPUnit _) := by ext; simp
  rw [e, e, len_reindex .., len_right P Q]

theorem fib_inf_ball_of_nonpos (Y : K.Mod ι) (h : t ≤ 0) : fib (Y ⊓ ball t) = fib Y := by
  rw [← fib_inf_ball, inf_assoc, ball_inf_ball, max_eq_right h, fib_inf_ball]

theorem lead_lat (A : K.Sub ι) (h : 0 ≤ t) : lead t (lat A) = red A := by rw [lead, twist_lat, fib_inf_ball_of_nonpos _ (by simpa), fib_sub]

theorem len_lat_ball (A : K.Sub ι) (h : 0 ≤ t) : len (lat A) (ball t) = t * rk A := by
  rw [len_ball (lat_le_ball A) h, intervalIntegral.integral_congr (g := fun _ => rk A) fun s m => by simp [lead_lat A (Set.uIcc_of_le h ▸ m).1]]; simp

@[simp] theorem sub_le_ball_iff : sub A ≤ ball t ↔ A = ⊥ := by
  refine ⟨fun h => ?_, by simp +contextual⟩
  have := fib.mono ((twist (1 - t)).mono h)
  rw [← rk_eq_zero, ← red.rk_eq A, rk_eq_zero]; simpa [fib_ball] using this

theorem exists_len_twist (Y : K.Mod ι) : ∃ C, sub C ≤ Y ∧ ∀ t, 0 ≤ t → len Y (twist t Y) = t * (rk (span Y) - rk C) := by
  obtain ⟨R, rfl⟩ := exists_image Y
  refine ⟨R.comap .inr, by rw [Hom.map_comap, ← relImage_bot]; gcongr; exact bot_le, fun t h => ?_⟩
  set G : K.Mod (ι ⊕ ι) := (ball 0).comap .fst ⊓ sub R
  have ex (f : Mat (ι ⊕ ι) ι) : len (G ⊓ .ker f) (twist t (G ⊓ .ker f)) + len (G.map f) (twist t (G.map f)) = len G (twist t G) := by
    simpa using len_exact f (twist_le G h) (within_twist ..)
  have n {κ : Type} [Finite κ] (A : K.Sub κ) : len (lat A) (twist t (lat A)) = t * rk A := by rw [← lat_inf_ball A h, len_inf, len_lat_ball A h]
  have a : G ⊓ .ker .fst = sub (R ⊓ .ker .fst) := by ext; simp +contextual [G, zero_mem]
  have b : G.map .fst = lat (R.map .fst) := by simp [G, lat, inf_comm _ (sub R), Lin.Sub.map_inf_comap]
  have c : G ⊓ .ker .snd = lat (R ⊓ .ker .snd) := by rw [lat, ← ball_prod]; ext; simp [G, -ball_prod]; aesop
  have e := (ex .snd).trans (ex .fst).symm
  rw [a, b, c, n, n, twist_sub, len_self] at e
  rw [Hom.map_relImage span, span_sub, span_ball, relImage_top]
  refine Eq.trans (b := len (G.map .snd) (twist t (G.map .snd))) rfl ?_
  linear_combination e + t * rk_map_fst_add R - t * rk_exact .snd R

theorem len_twist_self (Y : K.Mod ι) (h : 0 ≤ t) (w : Y ≲ ball 0 := by within) : len Y (twist t Y) = t * rk (span Y) := by
  obtain ⟨C, l, e⟩ := exists_len_twist Y
  obtain rfl : C = ⊥ := by simpa using l.trans_within w
  simp [e t h]

theorem len_le_mul_rk (h : 0 ≤ t) (l : twist t Y ≤ Z) : len Y Z ≤ t * rk (span Y) := by
  obtain ⟨C, -, e⟩ := exists_len_twist Y
  exact (len_mono_right Y l).trans (by rw [e t h]; gcongr; simp)

theorem len_le_mul_card (h : 0 ≤ t) (l : twist t Y ≤ Z) : len Y Z ≤ t * Nat.card ι := (len_le_mul_rk h l).trans (by gcongr; exact rk_le_card _)
theorem len_ball_le (l : Y ≤ ball 0) (h : 0 ≤ t) : len Y (ball t) ≤ t * rk (span Y) := len_le_mul_rk h (by simpa using (twist t).mono l)

theorem len_ball_ball (h : s ≤ t) : len (ball s : K.Mod ι) (ball t) = (t - s) * Nat.card ι := by
  simpa using len_twist_self (ball s : K.Mod ι) (sub_nonneg.2 h)

end RankTwoForms.ValuedField
