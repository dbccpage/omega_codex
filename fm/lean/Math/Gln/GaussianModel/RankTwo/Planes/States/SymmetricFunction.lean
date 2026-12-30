import Gln.GaussianModel.RankTwo.Planes.Lines.Basic
import Gln.GaussianModel.RankTwo.Planes.Sheets.WordsAtStages

noncomputable section
namespace RankTwoForms.Planes.States
open GaussianFoundations Maass Lattices Letters Sheets Codes
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V : L.Div} {d : ℕ} {A h c : ℝ} {P Q : Problem}

abbrev State (d : ℕ) := (down (d := d)).ker
instance : Fintype (State d) := .ofFinite _

def state (σ : State d) (B : G) : Stage d := σ.1 * Function.surjInv (down_surjective (d := d)) (level B)

@[simp] theorem down_state (σ : State d) (B) : down (state σ B) = level B := by rw [state, map_mul, σ.2, one_mul, Function.surjInv_eq down_surjective]

theorem exists_state {k B} (e : down (d := d) k = level B) : ∃ σ, state σ B = k :=
  ⟨⟨k * (state 1 B)⁻¹, by simp [e]⟩, by simp [state]⟩

def lists (X : Script W d A) (P : Problem) (σ : State d) (a : Stage d) : Word L X.T X.S X.J := X.word P (a * state σ P.B)

variable {X : Script W d A} {ρ : Reader W X.T X.S X.J}

theorem close_lists (c : Joined W V h X.lip d P Q) (m : Modulus W V) (l : h < 1) : ∃ π : Equiv.Perm _, ∀ σ a, (lists X P σ a).Close (lists X Q (π σ) a) V (A * h) := by
  obtain ⟨u, c, e⟩ := c
  obtain ⟨t, e⟩ := exists_state (k := state 1 P.B * u⁻¹) (B := Q.B) (by simp [e l])
  refine ⟨.mulRight t, fun σ a => ?_⟩
  have : state σ P.B = state (σ * t) Q.B * u := by simpa [state, mul_assoc] using congr(σ.1 * $e * u).symm
  rw [lists, this, ← mul_assoc]; exact X.close _ m c

theorem exists_count (f : ρ.Symmetric (State d) (Stage d) A c) : ∃ Y : Count W, Y.val = fun P => f.val (lists X P) := by
  have b (P) := f.bounded (x := lists X P) fun _ _ => X.bounded ..
  have s {P : Problem} {l} (h : Tame P l) := f.size (x := lists X P) fun _ _ => X.size _ h
  have p := (abs_nonneg _).trans (b ⟨1, 1, 1, 0⟩).1
  obtain ⟨M, m₁, m₂, m₃, m₄⟩ : ∃ M, f.C ≤ M ∧ f.C * A ≤ M ∧ f.C * A * X.lip ≤ M ∧ (3 * f.C + 1) * X.lip ≤ M := ⟨_, by simp only [← max_le_iff]; exact le_rfl⟩
  have up {l : ℝ} (p : 0 < l) : f.C * (A * l) ≤ M * l := by nlinarith
  have k {V h P Q} (m : Modulus W V) (c : Congruent W V h P Q) :
      |f.count (lists X P) + f.defect (lists X P) V - (f.count (lists X Q) + f.defect (lists X Q) V)| ≤ M * h ∧
        distAt V (f.val (lists X P)) (f.val (lists X Q)) ^ 2 ≤ M * h + f.defect (lists X P) V + f.defect (lists X Q) V := by
    have o := c.nonneg
    obtain l | l := lt_or_ge (X.lip * h) 1
    · obtain ⟨x, y⟩ := f.close _ m (close_lists (.congruent X.one_le c) m l).choose_spec
      constructor <;> nlinarith
    have : 3 * f.C + 1 ≤ M * h := by nlinarith
    obtain ⟨⟨_, _⟩, _, _⟩ := And.intro ((b P).2 V m) ((b Q).2 V m)
    refine ⟨abs_le.2 (by constructor <;> linarith [abs_le.1 (b P).1, abs_le.1 (b Q).1]), le_trans (b := 1) ?_ (by linarith)⟩
    refine pow_le_one₀ (by rw [distAt_eq m.1]; exact dist_nonneg) ((distAt_le_dist m.1 ..).trans ?_)
    linarith [rk_inf_eq_dist (f.val (lists X P)) (f.val (lists X Q)), rk_nonneg (f.val (lists X P) ⊓ f.val (lists X Q)), f.rk_val (lists X P), f.rk_val (lists X Q)]
  exact ⟨{
    val P := f.val (lists X P), count P := f.count (lists X P), defect V P := f.defect (lists X P) V, C := M
    sites := f.sites, countable := f.countable, on _ := f.on _, rk_val _ := f.rk_val _, bdl _ := f.bdl _
    abs_le P := (b P).1.trans m₁
    defect_mem P m := Set.Icc_subset_Icc_right m₁ ((b P).2 _ m)
    ht_le h := (s h).1.trans (up h.pos)
    sums h _ S V m d := ((s h).2 S V m d).trans (up h.pos)
    congruent m c := (k m c).1
    flat {V B e s w α} m l := by
      simpa [sub_eq_zero] using (f.close _ m (close_lists (Iso.flat (B := B) (e := e) (α := α) (α' := 0) l).joined m one_pos).choose_spec).1
    dist_le m c := (k m c).2 }, rfl⟩

end RankTwoForms.Planes.States
