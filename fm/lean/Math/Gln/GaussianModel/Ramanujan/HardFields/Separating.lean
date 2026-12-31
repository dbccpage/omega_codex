import Gln.GaussianModel.Ramanujan.HardFields.AllSizes
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.Separating

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations Maass.HardSubspace₂.Scales Maass.HardSubspace₂.SeparatingFlags₂.Flags Filter Set
open Maass.HardSubspace₂ (Bits Unimodular displacement unimodular_swap)

variable {L : Lin} [Ranked L] {ι A B P J : Type} {p : ℕ} {w : ℝ}

theorem exists_inverse {g : Mat ι ι} (h : Unimodular g) : ∃ f : Mat ι ι, ∀ (M : Type) [AddCommGroup M] (x : ι → M), g.app (f.app x) = x := by
  obtain ⟨r, e⟩ := (h (ι →₀ ℤ)).2 fun i => .single i 1
  exact ⟨⟨r⟩, fun M _ x => funext fun k => (g.app_natural (Finsupp.linearCombination ℤ x).toAddMonoidHom r k).trans (by simp [e])⟩

theorem hardFields_lemma1 [Finite A] [Finite B] [Finite P] {s : A ↪ P} {e : B ⊕ A ↪ P} (es : ∀ a, e (.inr a) = s a) {y : SubspaceFlag₂ L (P → Bool)} {f g : Mat _ _}
    (h : Injects L g) (inv : ∀ x : _ → L.M, g.app (f.app x) = x) (a : Lowers y (onBits e g) w) (b : Lowers y (onBits e f) w) :
    moves (front s y) h ≤ 2 * exchangeDisplacement y (range fun b => e (.inl b)) + w := by
  have c : Close ((y.map (push (out e))).map (rename triple)) (((y.map (push (out e))).map (rename triple)).map (h.left (P → Bool)).map) w := fun t =>
    ⟨fun x m => ⟨(f.left _).app x, map_rename_le (b t) ⟨x, m, rfl⟩, by ext; simp [inv]⟩, map_rename_le (a t)⟩
  refine (moved_le (h.left _).isEmb _ _).trans (add_le_add ?_ c.rms_gap_le)
  rw [map_copies_front_eq, gap_rename, Apart.gap_eq]
  have k p (u : p ∉ range e) : out s p = .inr p := out_off fun ⟨a, h⟩ => u ⟨_, (es a).trans h⟩
  have j b : out s (e (.inl b)) = .inr (e (.inl b)) := out_off (by simp [← es])
  have i a : out s (e (.inr a)) = .inl a := by simp [es]
  intro p q; clear es a b c h inv
  obtain ⟨p | p, rfl⟩ | u := em (p ∈ range e) <;> obtain ⟨q | q, rfl⟩ | v := em (q ∈ range e) <;>
    simp only [Function.Embedding.trans_apply, i, j, out_at] <;> simp (disch := assumption) [k, out_off] <;> grind

theorem exists_full [Finite J] (few : Nat.card J ≤ 34) (g : ℕ → J → Gate) : ∃ s, Full s ∧ ∀ (i : ℕ) f, ∃ j : ℕ, (j + 1 : ℝ) ≤ (i + 1) * 40 ∧ s j = g i f := by
  obtain ⟨u, onto⟩ := exists_surjective_nat (Σ n, Bits n × Bits n)
  obtain ⟨s, h⟩ := exists_interleave (X := Gate) fun i => Sum.elim (g i) <| Sum.elim (fun a : Bool × Bool => ⟨1, unit a.1 a.2⟩) fun b =>
    cond b ⟨_, Maass.HardSubspace₂.SeparatingFlags₂.Lists.single (u i).2⟩ ⟨2 ^ (i + 1), .pull (· ∘ blockSwap (2 ^ i) (2 ^ i))⟩
  replace h (i : ℕ) f := (h i f).imp fun j => And.imp_left fun o => o.trans (c := (i + 1 : ℝ) * 40) (by gcongr; norm_cast; simpa using few)
  exact ⟨s, ⟨fun n q => let ⟨i, e⟩ := onto ⟨n, q⟩; (h i (.inr (.inr true))).imp fun _ h =>
    h.2.trans (congrArg (fun u : Σ n, Bits n × Bits n => (⟨_, Maass.HardSubspace₂.SeparatingFlags₂.Lists.single u.2⟩ : Gate)) e),
    fun a b => by simpa using h 0 (.inr (.inl (a, b))), fun i => h i (.inr (.inr false))⟩, fun i f => h i (.inl f)⟩

theorem exists_separating (H : Witnesses p) [Finite J] (few : Nat.card J ≤ 17) (B : ℕ → J → Type) [∀ N j, Finite (B N j)]
    {g : ∀ N j, Mat ((B N j → Bool) × Bits (2 ^ N)) ((B N j → Bool) × Bits (2 ^ N))} (u : ∀ N j, Unimodular (g N j)) :
    ∃ F : Fld p, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∃ y : SubspaceFlag₂ F.L (Bits (2 ^ N)), y.LawSupportedIn (Icc (-1) 1) ∧ c ≤ displacement y unimodular_swap ∧
      ∀ j, Nat.card (B N j) ≤ 2 ^ N → displacement y (u N j) ≤ C * (√(Nat.card (B N j)) + (N + 1)) / √2 ^ N := by
  choose f inv using fun N j => exists_inverse (u N j)
  let place {N j} (l : Nat.card (B N j) ≤ 2 ^ N) := ((Finite.equivFin (B N j)).toEmbedding.sumMap (.refl _)).trans (places l)
  obtain ⟨s, full, gates⟩ := exists_full (J := J × Bool) (by simp; omega) fun N j =>
    ⟨2 ^ (N + 1), if l : Nat.card (B N j.1) ≤ 2 ^ N then onBits (place l) (cond j.2 (f N j.1) (g N j.1)) else 1⟩
  obtain ⟨F, c, pos, h⟩ := full.exists_field H
  obtain ⟨A, q, hA⟩ : ∃ A > (0 : ℝ), A * c = 16 * 44000 ^ 2 := ⟨_, by positivity, div_mul_cancel₀ _ pos.ne'⟩
  refine ⟨F, c / 4 / A, by positivity, 10000 / A, by positivity, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h, eventually_le_root 160 (half_pos pos)] with N ⟨z, b, st, far, low⟩ large
  have r := full.regular low
  have K : 0 < A * √2 ^ N := by positivity
  obtain ⟨y, -, sc, e⟩ := exists_pack (Maass.IsRich.out (k := F.L)).packings (Y := front (lastBitsEmbedding N) ((A * √2 ^ N)⁻¹ • cut (A * √2 ^ N) z))
    (fun _ => trivial) (((lawSupportedIn_inv_smul_cut K z).map _).map _)
  replace e {κ : Type} [Finite κ] {g : Mat (κ × _) _} (h : Unimodular g) :
      displacement y h = moves (front (lastBitsEmbedding N) (cut (A * √2 ^ N) z)) (g := g) (h _).1 / (A * √2 ^ N) := by
    have i : Injects F.L g := (h _).1
    refine ((rootMeanSquare_gap ..).symm.trans (e i)).trans (show _ = moves _ i / _ from ?_)
    simp only [moves, front, GaussianFoundations.Flag.map_smul, rootMeanSquare_gap, GaussianFoundations.Flag.d2_smul _ _ (inv_pos.2 K).le]; ring
  refine ⟨y, sc, ?_, fun j o => ?_⟩
  · have := r.fourth b le_rfl
    rw [show block 0 (2 ^ (N + 1)) = (univ : Set (Fin (2 ^ (N + 1)))) by ext; simp, ex_univ] at this
    have near : measureRootMeanSquare (gap z (cut (A * √2 ^ N) z)) ≤ c / 8 * √2 ^ N :=
      (rms_gap_cut_le_of_fourth_moment b ((fourth_le_gap st b).trans (mul_le_mul_of_nonneg_left this (by positivity))) K).trans_eq <| by
        rw [div_eq_iff K.ne', pow_succ _ N]; linear_combination (√2 ^ N) ^ 2 * (44000 ^ 2 * Real.sq_sqrt zero_le_two - hA / 8)
    rw [e, le_div_iff₀ K, show c / 4 / A * (A * √2 ^ N) = c / 4 * √2 ^ N by field_simp]
    exact le_of_le_of_eq (by linarith [r.le_disp_range_add_of_regular far, disp_le_add_rms_gap z (cut (A * √2 ^ N) z) (range (lastBitsEmbedding N))]) (moves_swap ..).symm
  have i : Injects F.L (g N j) := (u N j _).1
  replace low b : Lowers z (onBits (place o) (cond b (f N j) (g N j))) ((N + 1) * 40) := by
    obtain ⟨t, l, e⟩ := gates N (j, b)
    simpa only [e, Gate.on_self, o, dite_true] using (low t).mono ((mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])).trans l)
  have a := hardFields_lemma1 (s := lastBitsEmbedding N) (e := place o) (fun _ => rfl) i (inv N j _) (low false) (low true)
  rw [show (range fun b => place o (.inl b)) = block 0 (Nat.card (B N j)) from
    ((Finite.equivFin _).surjective.range_comp (Fin.castLE (by omega))).trans ((Fin.range_castLE _).trans (by ext; simp))] at a
  have : moves (front (lastBitsEmbedding N) (cut (A * √2 ^ N) z)) i ≤ moves (front (lastBitsEmbedding N) z) i := by
    simp only [moves, front, cut, GaussianFoundations.Flag.map_comp]; exact rms_gap_cut_cut_le ..
  rw [e, ← div_div, div_mul_eq_mul_div]; gcongr ?_ / _ / _
  exact this.trans (by linarith [r.disp_block_le_sqrt o, N.cast_nonneg (α := ℝ)])

end RamanujanBound.HardFields
