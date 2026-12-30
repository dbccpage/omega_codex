import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Defs
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Maass.Hall Finset

variable {K L : Lin} [Tensor K] [Tensor L] [Complete K] [Complete L] {κ I : Type} [Finite κ] {n : ℕ}

theorem crowd_mono {S : Set Site} {c : ℝ} {N N' : K.Sub κ} (l : N ≤ N') : crowd S c N ≤ crowd S c N' :=
  shadow_mono (Shadow.lawSupportedIn_ind N) (Shadow.lawSupportedIn_ind N') (fun t => by simp only [Flag.ind_apply]; split_ifs <;> simp [l]) Sᶜ c

theorem exists_crowded {B : Type} (F : Finset B) {S : B → Set Site} {w : B → ℝ} (p : ∀ b, 0 ≤ w b) {N : K.Sub κ} (Y : B → K.Sub κ)
    (h : ∀ b, On (S b)ᶜ (Y b) ∧ N ≤ Y b) (lt : ∑ b ∈ F, w b * rk (Y b) < rk N) : ∃ M ≤ N, M ≠ ⊥ ∧ ∀ b ∈ F, M ≤ crowd (S b) (w b) M := by
  let H b (M : K.Sub κ) := ⨅ Y : {Y : K.Sub κ // On (S b)ᶜ Y ∧ M ≤ Y}, Y.1
  have on b M : On (S b)ᶜ (H b M) := on_iInf fun Y => Y.2.1
  have le b M : M ≤ H b M := le_iInf fun Y => Y.2.2
  have least {b M Y} (o : On (S b)ᶜ Y) (l : M ≤ Y) : w b * rk (H b M) ≤ w b * rk Y :=
    mul_le_mul_of_nonneg_left (rk_mono (iInf_le_of_le ⟨Y, o, l⟩ le_rfl)) (p b)
  have mono b {M M'} (l : M ≤ M') := least (on b M') (l.trans (le b M'))
  let f M := rk M - ∑ b ∈ F, w b * rk (H b M)
  obtain ⟨M, l, m, min⟩ : ∃ M ≤ N, Minimal (f N ≤ f ·) M := zorn_le_nonempty₀ (α := (K.Sub κ)ᵒᵈ) {M | f N ≤ f M} (fun (c : Set (K.Sub κ)) s ch M m => by
    have : Nonempty c := ⟨⟨M, m⟩⟩
    have l (X : c) : ⨅ X : c, X.1 ≤ X.1 := iInf_le _ X
    refine ⟨(⨅ X : c, X.1 : K.Sub κ), le_sub_iff_add_le.2 (le_rk_iInf (X := fun X : c => X.1) ch.directedOn.directed_val fun X => ?_), fun X m => l ⟨X, m⟩⟩
    exact le_trans (add_le_add le_rfl (sum_le_sum fun b _ => mono b (l X))) (le_sub_iff_add_le.1 (s X.2))) N (le_refl (f N))
  refine ⟨M, l, ?_, fun b i => (min (y := M ⊓ crowd (S b) (w b) M) (m.trans ?_) inf_le_left).trans inf_le_right⟩
  · rintro rfl
    have a := sum_le_sum (s := F) fun b _ => least (h b).1 (h b).2
    have b := sum_nonneg (s := F) fun b _ => mul_nonneg (p b) (rk_nonneg (H b ⊥))
    simp only [f, rk_bot] at m; linarith
  · have a := le_surplus (on b M) (w b) M
    rw [inf_eq_left.2 (le b M), surplus] at a
    have c := single_le_sum (fun a _ => sub_nonneg.2 (mono a (inf_le_left (a := M) (b := crowd (S b) (w b) M)))) i
    have d := least (b := b) (crowd_off (c := w b) (K := M)) (inf_le_right (a := M))
    rw [sum_sub_distrib] at c; simp only [f]; linarith

theorem rk_relations (O : Fin n → K.Sub Unit) : rk (Lin.Sub.pi O ⊓ ker (.sumFst (Fin n))) = ∑ m, rk (O m) - rk (univ.sup O) := by
  rw [← rk_pi, ← rk_exact (.sumFst (Fin n)) (.pi O), map_sumFst_pi]; simp

variable {S : I → Set Site} {α : I → ℝ} {r : ℝ} {O T : Fin n → K.Sub Unit}

omit [Complete K] in
theorem Dependent.mono (h : Dependent S α r T) (l : ∀ m, T m ≤ O m) : Dependent S α r O := fun B ε p b =>
  (h B ε p b).imp fun _ k => ⟨k.1.trans (inf_le_inf_right _ fun _ x => Lin.Sub.mem_pi.2 fun m => l m (Lin.Sub.mem_pi.1 x m)), k.2⟩

theorem Dependent.of_images [Fintype I] (p : ∀ i, 0 < α i) (l : ∀ m, T m ≤ O m) (h : (∏ i, α i) * r ≤ ∑ m, rk (T m) - rk (univ.sup T))
    (k : ∀ m (J : Finset I), ∃ Y, On (⋃ i ∈ J, S i)ᶜ Y ∧ T m ≤ Y ∧ (∏ i ∈ J, α i) * rk Y ≤ ∏ i, α i) : Dependent S α r O := by
  choose Y on le small using k
  have pos J := prod_pos (s := J) fun i _ => p i
  refine .mono (fun B ε e b => exists_crowded B (fun J => (mul_pos e (pos J)).le) (fun J => .pi (Y · J))
    (fun J => ⟨Class.pi _ (on · J), fun _ x => Lin.Sub.mem_pi.2 fun m => le m J (Lin.Sub.mem_pi.1 x.1 m)⟩) ?_) l
  have := sum_le_sum (s := B) fun J _ => sum_le_sum (s := univ) fun m _ => mul_le_mul_of_nonneg_left (small m J) e.le
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  simp only [rk_relations, rk_pi, mul_sum, mul_assoc]; nlinarith [pos univ]

theorem dependent_map (j : SitedFieldEmbedding K L) : Dependent S α r (fun m => j (O m)) ↔ Dependent S α r O := by
  refine forall₄_congr fun B ε _ _ => ⟨fun ⟨N, l, z, h⟩ => ?_, fun ⟨N, l, z, h⟩ => ⟨j N, by simpa using j.mono l, ?_, ?_⟩⟩
  · let M := ⨅ X : {X // N ≤ j X}, X.1
    have a : N ≤ j M := (le_iInf fun X => X.2).trans (j.map_iInf _).ge
    have b {X} (l : N ≤ j X) : M ≤ X := iInf_le_of_le ⟨X, l⟩ le_rfl
    exact ⟨M, b (by simpa using l), fun e => z (by simpa [e] using a), fun J m => b (((h J m).trans (crowd_mono a)).trans (crowd_map j).le)⟩
  · rwa [Ne, ← rk_eq_zero, j.rk_eq, rk_eq_zero]
  · simpa [crowd_map] using h

end SteinbergRankThree.Separation
