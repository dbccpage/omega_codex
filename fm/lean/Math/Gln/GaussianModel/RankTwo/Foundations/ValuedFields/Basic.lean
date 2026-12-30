import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {X X' : K.Sub ι} {Y Z : K.Mod ι} {s t : ℝ}
  {g : Equiv.Perm Site}

attribute [simp] span_sub span_integers twist_zero twist_twist move_sub move_integers perm_scalarGraph fib_sub len_move

theorem span_le_iff : span Y ≤ X ↔ Y ≤ sub X :=
  ⟨fun h => (le_sub_span Y).trans (by gcongr), fun h => by simpa using span.mono h⟩

theorem gc_span : GaloisConnection (fun Y : K.Mod ι => span Y) fun X => sub X := fun _ _ => span_le_iff
@[simp] theorem sub_le_sub_iff_le : sub X ≤ sub X' ↔ X ≤ X' := by rw [← span_le_iff, span_sub]
@[simp] theorem sub_eq_sub_iff_eq : sub X = sub X' ↔ X = X' := by simp [le_antisymm_iff]
@[simp] theorem sub_eq_bot : sub X = ⊥ ↔ X = ⊥ := by rw [← sub_eq_sub_iff_eq (X := X), Lax.map_bot]
@[simp] theorem sub_eq_top : sub X = ⊤ ↔ X = ⊤ := by rw [← sub_eq_sub_iff_eq (X := X), Lax.map_top]
@[simp] theorem span_eq_bot : span Y = ⊥ ↔ Y = ⊥ := by rw [← le_bot_iff, span_le_iff]; simp

theorem twist_comm (s t : ℝ) (Y : K.Mod ι) : twist s (twist t Y) = twist t (twist s Y) := by simp [add_comm]
theorem twist_le_iff : twist t Y ≤ Z ↔ Y ≤ twist (-t) Z := ⟨fun h => by simpa using (twist (-t)).mono h, fun h => by simpa using (twist t).mono h⟩
theorem le_twist_iff : Y ≤ twist t Z ↔ twist (-t) Y ≤ Z := by simp [twist_le_iff]
@[simp] theorem twist_le_twist_iff : twist t Y ≤ twist t Z ↔ Y ≤ Z := by simp [twist_le_iff]
@[simp] theorem twist_inj : twist t Y = twist t Z ↔ Y = Z := by simp [le_antisymm_iff]
theorem le_twist (Y : K.Mod ι) (h : t ≤ 0) : Y ≤ twist t Y := le_twist_iff.2 (twist_le Y (by simpa))

theorem twist_le_twist (h : t ≤ s) (l : Y ≤ Z) : twist s Y ≤ twist t Z := by
  simpa using (twist t).mono ((twist_le Y (sub_nonneg.2 h)).trans l)

theorem antitone_twist (Y : K.Mod ι) : Antitone fun t => twist t Y := fun _ _ h => twist_le_twist h le_rfl

scoped instance {L L' : Lin} : Preorder (Lax L L') where
  le φ ψ := ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), φ X ≤ ψ X
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h h' _ _ X := (h X).trans (h' X)

scoped instance {L L' : Lin} : Preorder (Hom L L') := .lift Hom.toLax

@[gcongr] theorem lax_le_lax {L L' : Lin} {φ ψ : Lax L L'} {X Y : L.Sub ι} (h : φ ≤ ψ) (l : X ≤ Y) : φ X ≤ ψ Y := (h X).trans (ψ.mono l)
@[gcongr] theorem toLax_le_toLax {L L' : Lin} {φ ψ : Hom L L'} (h : φ ≤ ψ) : φ.toLax ≤ ψ.toLax := h
@[gcongr] theorem twist_hom_le (h : t ≤ s) : twist (K := K) s ≤ twist t := fun _ _ _ => twist_le_twist h le_rfl

def scalarRel (t : ℝ) : K.Sub (ι ⊕ ι) := inter fun i : ι => (scalarGraph t).comap (.pull (Sum.map (fun _ => i) fun _ => i))

@[simp] theorem rel_scalarRel {x y} : (sub (scalarRel t : K.Sub (ι ⊕ ι))).Rel x y ↔ (fun i => scalar t (x i)) = y := by
  simp [scalarRel, Lin.Sub.Rel, mem_scalarGraph, funext_iff, eq_comm]

@[simp] theorem perm_scalarRel (g t) : perm g (scalarRel t : K.Sub (ι ⊕ ι)) = scalarRel t := by simp [scalarRel]
@[simp] theorem on_scalarRel (S t) : On S (scalarRel t : K.Sub (ι ⊕ ι)) := ⟨∅, by simp⟩

theorem mem_twist_iff {x} : x ∈ twist t Y ↔ (fun i => (scalar t).symm (x i)) ∈ Y := by rw [← mem_twist (t := t) (Y := Y)]; simp

theorem twist_eq_relImage (t : ℝ) (Y : K.Mod ι) : twist t Y = (sub (scalarRel t)).relImage Y := by
  ext x; simp only [mem_relImage, rel_scalarRel]
  exact ⟨fun h => ⟨_, mem_twist_iff.1 h, by simp⟩, fun ⟨y, h, e⟩ => e ▸ mem_twist.2 h⟩

def scalarMap (t : ℝ) : K.Map ι ι := .ofGraph (scalarRel t) (sub_eq_top.1 <| by ext; rw [Hom.map_map, mem_map_fst]; simp)
  (sub_eq_bot.1 <| by ext; rw [Hom.map_comap, ← relImage_bot]; simp [eq_comm, Pi.zero_def])

@[simp] theorem graph_scalarMap (t : ℝ) : (scalarMap t : K.Map ι ι).graph = scalarRel t := Lin.Map.graph_ofGraph ..

theorem scalarMap_bijective (t : ℝ) : Function.Bijective (scalarMap t : K.Map ι ι) := by
  rw [Function.Bijective, Lin.Map.injective_iff_surjective _ rfl, and_self, Lin.Map.surjective_iff, ← sub_eq_top, Lin.Map.range, Lin.Map.image,
    Hom.map_relImage, graph_scalarMap, ← twist_eq_relImage]
  simp

@[simp] theorem image_scalarMap (t : ℝ) (X : K.Sub ι) : (scalarMap t).image X = X := by
  have e : sub ((scalarMap t).image X) = twist t (sub X) := by simp [Lin.Map.image, twist_eq_relImage]
  have r := (scalarMap t).rk_image_eq X (scalarMap_bijective t).1
  obtain h | h := le_total 0 t
  · exact eq_of_le_of_rk_le (sub_le_sub_iff_le.1 (e ▸ twist_le _ h)) r.ge
  · exact (eq_of_le_of_rk_le (sub_le_sub_iff_le.1 (e ▸ le_twist _ h)) r.le).symm

@[simp] theorem twist_sub (t : ℝ) (X : K.Sub ι) : twist t (sub X) = sub X := by
  conv_rhs => rw [← image_scalarMap t X]
  simp [Lin.Map.image, twist_eq_relImage]

@[simp] theorem twist_le_sub : twist t Y ≤ sub X ↔ Y ≤ sub X := by simp [twist_le_iff]
@[simp] theorem sub_le_twist : sub X ≤ twist t Y ↔ sub X ≤ Y := by simp [le_twist_iff]
@[simp] theorem span_twist (t : ℝ) (Y : K.Mod ι) : span (twist t Y) = span Y := eq_of_forall_ge_iff fun X => by simp [span_le_iff]

theorem ball_zero : (ball 0 : K.Mod ι) = integers.pow ι := twist_zero _
@[simp] theorem twist_ball (s t : ℝ) : twist s (ball t : K.Mod ι) = ball (s + t) := twist_twist ..
@[gcongr] theorem ball_le_ball (h : t ≤ s) : (ball s : K.Mod ι) ≤ ball t := twist_le_twist h le_rfl
@[simp] theorem span_ball (t : ℝ) : span (ball t : K.Mod ι) = ⊤ := by ext; simp [ball]
theorem integers_eq : (integers : K.Mod Unit) = ball 0 := by ext; simp [ball]
@[simp] theorem ball_pow (t : ℝ) : (ball t : K.Mod Unit).pow ι = ball t := by ext; simp [ball]
theorem mem_ball_iff {x} : x ∈ (ball t : K.Mod ι) ↔ ∀ i, (fun _ => x i) ∈ (ball t : K.Mod Unit) := by rw [← ball_pow (ι := ι), mem_pow]
@[simp] theorem ball_prod (t : ℝ) : (ball t : K.Mod ι).prod (ball t : K.Mod κ) = ball t := by ext; simp [ball]
@[simp] theorem pi_ball (t : ℝ) : Lin.Sub.pi (fun _ : α => (ball t : K.Mod ι)) = ball t := by ext; simp [ball]
@[simp] theorem sigma_ball {ι : α → Type} [∀ a, Finite (ι a)] (t : ℝ) : Lin.Sub.sigma (fun a => (ball t : K.Mod (ι a))) = ball t := by
  ext; simp [ball, Sigma.forall]
@[simp] theorem ball_right (t : ℝ) : (ball t : K.Mod ι).right κ = ball t := pi_ball t
@[simp] theorem ball_left (t : ℝ) : (ball t : K.Mod ι).left κ = ball t := by ext; simpa [ball] using forall_comm
@[simp] theorem ball_reindex (e : ι ≃ κ) (t : ℝ) : (ball t : K.Mod ι).reindex e = ball t := by ext; simp [ball, e.surjective.forall]

@[simp] theorem ball_inf_ball (s t : ℝ) : (ball s ⊓ ball t : K.Mod ι) = ball (max s t) := ((antitone_twist _).map_sup s t).symm
@[simp] theorem ball_sup_ball (s t : ℝ) : (ball s ⊔ ball t : K.Mod ι) = ball (min s t) := ((antitone_twist _).map_inf s t).symm

@[simp] theorem ball_le_comap (f : Mat ι κ) (t : ℝ) : (ball t : K.Mod ι) ≤ (ball t).comap f := fun x h => by
  rw [mem_ball_iff] at h; rw [Lin.Sub.mem_comap, mem_ball_iff]; intro k
  let A := (ball t : K.Mod Unit).group.comap (Pi.constAddMonoidHom Unit _)
  have e : f.app x k = _ := f.app_natural A.subtype (fun i => ⟨x i, h i⟩) k
  rw [e]; exact (f.app (fun i => (⟨x i, h i⟩ : A)) k).2

@[simp] theorem map_ball_le (f : Mat ι κ) (t : ℝ) : (ball t : K.Mod ι).map f ≤ ball t := map_le_iff.2 (ball_le_comap f t)
theorem map_le_ball (f : Mat ι κ) (h : Y ≤ ball t) : Y.map f ≤ ball t := map_le_iff.2 (h.trans (ball_le_comap f t))

theorem map_ball_of_section {f : Mat ι κ} (u : Mat κ ι) (h : ∀ x : κ → (Data.lin K).M, f.app (u.app x) = x) : (ball t : K.Mod ι).map f = ball t :=
  (map_ball_le f t).antisymm fun x m => ⟨_, ball_le_comap u t m, h x⟩

theorem comap_ball_of_section {u : Mat κ ι} (f : Mat ι κ) (h : ∀ x : κ → (Data.lin K).M, f.app (u.app x) = x) : (ball t : K.Mod ι).comap u = ball t :=
  (ball_le_comap u t).antisymm' fun x m => h x ▸ ball_le_comap f t m

@[simp] theorem ball_map_fst (t : ℝ) : (ball t : K.Mod (ι ⊕ κ)).map .fst = ball t := map_ball_of_section .inl (by simp)
@[simp] theorem ball_map_snd (t : ℝ) : (ball t : K.Mod (ι ⊕ κ)).map .snd = ball t := map_ball_of_section .inr (by simp)
@[simp] theorem ball_comap_inl (t : ℝ) : (ball t : K.Mod (ι ⊕ κ)).comap .inl = ball t := comap_ball_of_section .fst (by simp)
@[simp] theorem ball_comap_inr (t : ℝ) : (ball t : K.Mod (ι ⊕ κ)).comap .inr = ball t := comap_ball_of_section .snd (by simp)

@[simp] theorem lat_le_sub (X : K.Sub ι) : lat X ≤ sub X := inf_le_left
@[simp] theorem lat_le_ball (X : K.Sub ι) : lat X ≤ ball 0 := inf_le_right
theorem le_lat_iff : Y ≤ lat X ↔ span Y ≤ X ∧ Y ≤ ball 0 := by rw [lat, le_inf_iff, span_le_iff]
theorem le_lat_span (h : Y ≤ ball 0) : Y ≤ lat (span Y) := le_lat_iff.2 ⟨le_rfl, h⟩
@[simp] theorem span_lat (X : K.Sub ι) : span (lat X) = X := by simp [lat]
@[simp] theorem lat_le_lat_iff : lat X ≤ lat X' ↔ X ≤ X' := by simp [le_lat_iff]
@[simp] theorem lat_le_sub_iff : lat X ≤ sub X' ↔ X ≤ X' := by simp [← span_le_iff]
@[simp] theorem lat_inj : lat X = lat X' ↔ X = X' := by simp [le_antisymm_iff]
@[gcongr] theorem lat_mono (h : X ≤ X') : lat X ≤ lat X' := by simpa
@[simp] theorem lat_top : lat (⊤ : K.Sub ι) = ball 0 := by simp [lat]
@[simp] theorem lat_bot : lat (⊥ : K.Sub ι) = ⊥ := by simp [lat]
theorem lat_inf (X X' : K.Sub ι) : lat (X ⊓ X') = lat X ⊓ lat X' := by rw [lat, Hom.map_inf, inf_inf_distrib_right]; rfl
theorem lat_inf_sub (X X' : K.Sub ι) : lat X ⊓ sub X' = lat (X ⊓ X') := by simp only [lat, Hom.map_inf, inf_right_comm]
theorem lat_sup_le (X X' : K.Sub ι) : lat X ⊔ lat X' ≤ lat (X ⊔ X') := by simp
theorem twist_lat (t : ℝ) (X : K.Sub ι) : twist t (lat X) = sub X ⊓ ball t := by simp [lat]
theorem lat_inf_ball (X : K.Sub ι) (h : 0 ≤ t) : lat X ⊓ ball t = twist t (lat X) := by simp [lat, inf_assoc, h]

theorem lat_map_le (f : Mat ι κ) (X : K.Sub ι) : (lat X).map f ≤ lat (X.map f) := le_lat_iff.2 ⟨by simp, map_le_ball f (by simp)⟩
theorem lat_comap (f : Mat κ ι) (X : K.Sub ι) : lat (X.comap f) = (lat X).comap f ⊓ ball 0 := by simp [lat, Lin.Sub.comap_inf, inf_assoc]
theorem lat_inf_ker (f : Mat ι κ) (X : K.Sub ι) : lat X ⊓ Lin.Sub.ker f = lat (X ⊓ Lin.Sub.ker f) := by simp [← lat_inf_sub]
@[simp] theorem lat_prod (X : K.Sub ι) (X' : K.Sub κ) : lat (X.prod X') = (lat X).prod (lat X') := by ext; simp [lat, ball]; tauto
@[simp] theorem lat_pi (X : α → K.Sub ι) : lat (.pi X) = .pi fun a => lat (X a) := by ext; simp [lat, ball, forall_and]
@[simp] theorem lat_right (X : K.Sub ι) : lat (X.right κ) = (lat X).right κ := lat_pi _
@[simp] theorem lat_left (X : K.Sub ι) : lat (X.left κ) = (lat X).left κ := by rw [lat, ← ball_left]; ext; simp [lat, forall_and, -ball_left]
@[simp] theorem lat_pow (Q : K.Sub Unit) : lat (Q.pow κ) = (lat Q).pow κ := by ext; simp [lat, ball, forall_and]
@[simp] theorem lat_reindex (e : ι ≃ κ) (X : K.Sub ι) : lat (X.reindex e) = (lat X).reindex e := by
  rw [lat, ← ball_reindex e]; ext; simp [lat, -ball_reindex]

@[simp] theorem move_twist (g t) (Y : K.Mod ι) : move g (twist t Y) = twist t (move g Y) := by simp [twist_eq_relImage]
@[simp] theorem move_ball (g t) : move g (ball t : K.Mod ι) = ball t := by simp [ball]
@[simp] theorem move_lat (g) (X : K.Sub ι) : move g (lat X) = lat (perm g X) := by simp [lat]
@[simp] theorem move_one (Y : K.Mod ι) : move 1 Y = Y := by obtain ⟨R, rfl⟩ := exists_image Y; simp
theorem move_mul (g h) (Y : K.Mod ι) : move (g * h) Y = move g (move h Y) := by obtain ⟨R, rfl⟩ := exists_image Y; simp [perm_mul]
@[simp] theorem span_move (g) (Y : K.Mod ι) : span (move g Y) = perm g (span Y) := by obtain ⟨R, rfl⟩ := exists_image Y; simp
@[simp] theorem move_inv_move (g) (Y : K.Mod ι) : move g⁻¹ (move g Y) = Y := by simp [← move_mul]
@[simp] theorem move_move_inv (g) (Y : K.Mod ι) : move g (move g⁻¹ Y) = Y := by simp [← move_mul]
@[simp] theorem move_le_move_iff : move g Y ≤ move g Z ↔ Y ≤ Z := ⟨fun h => by simpa using (move g⁻¹).mono h, (move g).mono⟩
@[simp] theorem move_inj : move g Y = move g Z ↔ Y = Z := by simp [le_antisymm_iff]
@[simp] theorem move_le_ball : move g Y ≤ ball t ↔ Y ≤ ball t := by rw [← move_le_move_iff (g := g) (Y := Y), move_ball]
@[simp] theorem ball_le_move : ball t ≤ move g Y ↔ ball t ≤ Y := by rw [← move_le_move_iff (g := g) (Z := Y), move_ball]

end RankTwoForms.ValuedField
