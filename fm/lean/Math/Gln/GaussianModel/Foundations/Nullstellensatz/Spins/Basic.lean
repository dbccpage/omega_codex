import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spins
open Galois Equiv Set

variable (P : Spins) {A B : Set ℕ} {S : Set Site} {π π' : Perm ℕ} {m n d : ℕ}

@[simp] theorem site_mem {q} : P.site (n, q) ∈ P.sites A ↔ n ∈ A := P.site.injective.mem_set_image

theorem mem_sites {s} : s ∈ P.sites A ↔ ∃ n ∈ A, ∃ q, P.site (n, q) = s := by simp [sites]

@[simp] theorem countable_sites (A) : (P.sites A).Countable := (Set.to_countable _).image _

@[gcongr] theorem sites_mono (h : A ⊆ B) : P.sites A ⊆ P.sites B := image_mono (preimage_mono h)

@[simp] theorem sites_empty : P.sites ∅ = ∅ := by simp [sites]

theorem sites_union (A B) : P.sites (A ∪ B) = P.sites A ∪ P.sites B := by simp [sites, image_union]

theorem sites_inter (A B) : P.sites (A ∩ B) = P.sites A ∩ P.sites B := by simp [sites, image_inter P.site.injective]

theorem sites_diff (A B) : P.sites (A \ B) = P.sites A \ P.sites B := by simp [sites, image_sdiff P.site.injective]

theorem disjoint_sites (h : Disjoint A B) : Disjoint (P.sites A) (P.sites B) := (disjoint_image_iff P.site.injective).2 (h.preimage _)

theorem sites_subset_compl (h : Disjoint A B) : P.sites A ⊆ (P.sites B)ᶜ := (P.disjoint_sites h).subset_compl_right

@[simp] theorem move_site (π n q) : P.move π (P.site (n, q)) = P.site (π n, q) := Perm.viaEmbedding_apply ..

theorem move_of_notMem (π) {s} (h : s ∉ range P.site) : P.move π s = s := Perm.viaEmbedding_apply_of_notMem _ _ _ h

@[elab_as_elim] theorem site_cases {p : Site → Prop} (spin : ∀ n q, p (P.site (n, q))) (other : ∀ s ∉ range P.site, p s) (s) : p s :=
  (em _).elim (fun ⟨x, e⟩ => e ▸ spin x.1 x.2) (other s)

@[simp] theorem move_one : P.move 1 = 1 := Equiv.ext (P.site_cases (by simp) fun _ => P.move_of_notMem _)

theorem move_mul (π π') : P.move (π * π') = P.move π * P.move π' :=
  Equiv.ext (P.site_cases (by simp) fun _ h => by simp [P.move_of_notMem _ h])

theorem move_inv (π) : P.move π⁻¹ = (P.move π)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← move_mul])

@[simp] theorem move_mem {s} : P.move π s ∈ P.sites A ↔ s ∈ P.sites (π ⁻¹' A) := by
  refine P.site_cases (by simp) (fun s h => ?_) s
  rw [P.move_of_notMem _ h]; exact iff_of_false (fun k => h (image_subset_range _ _ k)) fun k => h (image_subset_range _ _ k)

@[simp] theorem preimage_move (π A) : P.move π ⁻¹' P.sites A = P.sites (π ⁻¹' A) := by ext; simp

@[simp] theorem image_move (π A) : P.move π '' P.sites A = P.sites (π '' A) := by
  rw [eq_comm, ← Equiv.preimage_eq_iff_eq_image]; simp

theorem move_congr (h : ∀ n ∉ A, π n = π' n) : ∀ s ∈ (P.sites A)ᶜ, P.move π s = P.move π' s :=
  P.site_cases (by simp +contextual [h]) fun _ k _ => by simp [P.move_of_notMem _ k]

theorem move_fix_compl (h : ∀ n ∉ A, π n = n) : ∀ s ∈ (P.sites A)ᶜ, P.move π s = s := by simpa using P.move_congr (π' := 1) h

theorem move_fix (h : ∀ n ∈ A, π n = n) : ∀ s ∈ P.sites A, P.move π s = s :=
  fun s m => P.move_fix_compl (A := Aᶜ) (by simpa) s (P.sites_subset_compl disjoint_compl_right m)

theorem _root_.GaussianFoundations.Nullstellensatz.exists_spins {R : Set Site} (c : S.Countable) (r : R.Countable) :
    ∃ P : Spins, P.sites {0} = S ∧ Disjoint R (P.sites (Ici 1)) := by
  have := c.to_subtype
  obtain ⟨u, i, h⟩ := Site.exists_new (ℕ × S) (c.union r)
  refine ⟨⟨S, fun x => if x.1 = 0 then x.2 else u x, fun x y => ?_⟩, ?_, disjoint_right.2 ?_⟩
  · have := h x; have := h y; have := @i x y; obtain ⟨_, _, _⟩ := x; obtain ⟨_, _, _⟩ := y; grind
  · ext s; simp only [mem_sites, mem_singleton_iff, exists_eq_left]; exact ⟨fun ⟨q, e⟩ => e ▸ q.2, fun m => ⟨⟨s, m⟩, rfl⟩⟩
  · rintro _ ⟨⟨_ | n, q⟩, m, rfl⟩; exacts [by simp at m, fun k => h _ (.inr k)]

theorem copies : Copies (P.sites univ)ᶜ (P.sites {0}) fun n => P.move (swap 0 n) :=
  ⟨fun _ => P.move_fix_compl (by simp), disjoint_compl_left.mono_right (P.sites_mono (by simp)), fun a b h => by
    simpa using P.disjoint_sites (disjoint_singleton.2 h)⟩

abbrev ofFin (π : Perm (Fin m)) : Perm ℕ := π.viaEmbedding Fin.valEmbedding

@[simp] theorem ofFin_val (π : Perm (Fin m)) (k : Fin m) : ofFin π k = π k := Perm.viaEmbedding_apply π Fin.valEmbedding k

theorem ofFin_of_lt (π : Perm (Fin m)) (h : n < m) : ofFin π n = π ⟨n, h⟩ := ofFin_val π ⟨n, h⟩

theorem ofFin_of_le (π : Perm (Fin m)) (h : m ≤ n) : ofFin π n = n :=
  Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨k, e⟩ => h.not_gt (e ▸ k.2)

theorem ofFin_mul (π π' : Perm (Fin m)) : ofFin (π * π') = ofFin π * ofFin π' := (Perm.viaEmbeddingHom Fin.valEmbedding).map_mul π π'

@[simp] theorem ofFin_one : ofFin (1 : Perm (Fin m)) = 1 := (Perm.viaEmbeddingHom Fin.valEmbedding).map_one

@[simp] theorem ofFin_lt (π : Perm (Fin m)) : ofFin π n < m ↔ n < m := by
  obtain h | h := lt_or_ge n m
  · simp [ofFin_of_lt π h, h]
  · rw [ofFin_of_le π h]

theorem exists_ofFin (h : ∀ n ≥ m, π n = n) : ∃ k : Perm (Fin m), ofFin k = π := by
  have l (k : Fin m) : π k < m := not_le.1 fun l => k.2.not_ge (π.injective (h _ l) ▸ l)
  refine ⟨.ofBijective (fun k => ⟨π k, l k⟩) (Finite.injective_iff_bijective.1 fun a b => by simp [Fin.ext_iff]), Equiv.ext fun n => ?_⟩
  obtain k | k := lt_or_ge n m
  · simp [ofFin_of_lt _ k]
  · rw [ofFin_of_le _ k, h n k]

variable {K L : Lin} [Sited K] [Sited L] {ι : Type} [Finite ι] {X : L.Sub ι}

theorem on_mono (o : On (P.sites A) X) (h : A ⊆ B := by grind) : On (P.sites B) X := On.mono o (P.sites_mono h)

theorem on_compl (o : On (P.sites A) X) (h : ∀ n ∈ A, n ∉ B := by grind) : On (P.sites B)ᶜ X :=
  On.mono o (P.sites_subset_compl (disjoint_left.2 h))

theorem off_mono (o : On (P.sites A)ᶜ X) (h : B ⊆ A := by grind) : On (P.sites B)ᶜ X := On.mono o (compl_subset_compl.2 (P.sites_mono h))

theorem indep {κ : Type} [Finite κ] {Y : L.Sub κ} (o : On (P.sites A) X) (o' : On (P.sites B) Y) (h : ∀ n ∈ A, n ∉ B := by grind) : Indep X Y :=
  On.indep o o' (P.disjoint_sites (disjoint_left.2 h))

theorem on_move (o : On (P.sites A) X) (h : ∀ n ∈ A, π n ∈ B) : On (P.sites B) (perm (P.move π) X) :=
  on_perm.2 (by simpa using P.on_mono (B := π ⁻¹' B) o h)

theorem off_move (o : On (P.sites A)ᶜ X) (h : ∀ n, π n ∈ B → n ∈ A) : On (P.sites B)ᶜ (perm (P.move π) X) :=
  on_perm.2 (by simpa using P.off_mono (B := π ⁻¹' B) o h)

theorem move_move (π π') (X : L.Sub ι) : perm (P.move π) (perm (P.move π') X) = perm (P.move (π * π')) X := by rw [move_mul, perm_mul]

theorem off_congr (o : On (P.sites A)ᶜ X) (h : ∀ n ∉ A, π n = π' n) : perm (P.move π) X = perm (P.move π') X := On.congr o (P.move_congr h)

theorem on_congr (o : On (P.sites A) X) (h : ∀ n ∈ A, π n = π' n) : perm (P.move π) X = perm (P.move π') X :=
  P.off_congr (A := Aᶜ) (P.on_compl o) (by simpa)

theorem off_fixed (o : On (P.sites A)ᶜ X) (h : ∀ n ∉ A, π n = n) : perm (P.move π) X = X := On.fixed o (P.move_fix_compl h)

theorem on_fixed (o : On (P.sites A) X) (h : ∀ n ∈ A, π n = n) : perm (P.move π) X = X := On.fixed o (P.move_fix h)

@[simp] theorem copy_zero (X : L.Sub ι) : P.copy 0 X = X := by simp [copy, ← Perm.one_def]

theorem on_copy (o : On (P.sites {0}) X) (n) : On (P.sites {n}) (P.copy n X) := P.on_move o (by simp)

theorem move_copy (o : On (P.sites {0}) X) (π n) : perm (P.move π) (P.copy n X) = P.copy (π n) X :=
  (P.move_move ..).trans (P.on_congr o (by simp))

theorem move_copy_off (o : On (P.sites (Ici 1))ᶜ X) (π n) : perm (P.move π) (P.copy n X) = P.copy (π n) X :=
  (P.move_move ..).trans (P.off_congr o (by simp))

theorem shuffle_shuffle (π π' : Perm (Fin m)) (X : L.Sub ι) : P.shuffle π (P.shuffle π' X) = P.shuffle (π * π') X :=
  (P.move_move ..).trans (by rw [← ofFin_mul])

theorem on_shuffle (o : On (P.sites (Iio m)) X) (π : Perm (Fin m)) : On (P.sites (Iio m)) (P.shuffle π X) := P.on_move o (by simp)

variable {X : L.Sub Unit}

@[simp] theorem power_zero (X : L.Sub Unit) : P.power X 0 = ⊤ := rfl

theorem power_succ (X : L.Sub Unit) (d) : P.power X (d + 1) = P.power X d ⊓ P.copy d X := by simp [power, Finset.range_add_one, inf_comm]

theorem power_le (X : L.Sub Unit) (h : n < d) : P.power X d ≤ P.copy n X := Finset.inf_le (f := fun n => P.copy n X) (by simpa)

theorem le_power {Y} : Y ≤ P.power X d ↔ ∀ n < d, Y ≤ P.copy n X := by simp [power]

theorem power_anti (X : L.Sub Unit) : Antitone (P.power X) := fun _ _ h => Finset.inf_mono (by simpa)

@[simp] theorem map_power (j : SitedFieldEmbedding L K) (X : L.Sub Unit) (d) : j (P.power X d) = P.power (j X) d := by simp [power]

theorem on_power (o : On (P.sites {0}) X) (d) : On (P.sites (Iio d)) (P.power X d) :=
  Class.finsetInf _ fun n m => P.on_mono (P.on_copy o n) (by simpa using m)

theorem rk_power {L : Lin} [Tensor L] {X : L.Sub Unit} (o : On (P.sites {0}) X) (d) : rk (P.power X d) = rk X ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [power_succ, (P.indep (P.on_power o d) (P.on_copy o d)).rk_inf, ih, Emb.rk_eq, pow_succ]

end GaussianFoundations.Nullstellensatz.Spins
