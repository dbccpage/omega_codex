import Gln.GaussianModel.MaassForms.HardSubspace.Scales.FlagDifferenceLaw
import Gln.GaussianModel.MaassForms.HardSubspace.Conditioning.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.WordCount

noncomputable section
namespace Maass.HardSubspace₂.Scales
open GaussianFoundations Set Lin.Sub Filter Letters
variable {L : Lin} [Ranked L] {β ρ : Type} [Finite β] [Finite ρ] {l m : ℝ}

def Lowers (y : SubspaceFlag₂ L β) (g : Mat β β) (l : ℝ) : Prop := ∀ t, ∀ v ∈ y t, g.app v ∈ y (t - l)

theorem Lowers.mono {y : SubspaceFlag₂ L β} {g} (h : Lowers y g l) (o : l ≤ m) : Lowers y g m := fun t v k => y.antitone (by linarith) (h t v k)

def whole (y : SubspaceFlag₂ L β) : ℝ := measureRootMeanSquare (gap (y.map (spread (.prodComm β β))) (y.map (spread (.refl (β × β)))))

theorem displacement_eq (y : SubspaceFlag₂ L β) : displacement y unimodular_swap = whole y := by
  rw [whole, rootMeanSquare_gap, displacement]; congr 2 <;> ext t v <;> simp only [GaussianFoundations.Flag.map_apply, mem_spread]
  · exact mem_right
  refine ⟨?_, fun h => ⟨v ∘ Prod.swap, mem_right.2 h, Mat.pull_app ..⟩⟩
  rintro ⟨v, h, rfl⟩; simpa using mem_right.1 h

theorem whole_spread [Nonempty ρ] (y : SubspaceFlag₂ L β) : whole (y.map (spread (.refl (β × ρ)))) = whole y := by
  rw [whole, whole, ← gap_spread (Equiv.prodProdProdComm β β ρ ρ)]
  congr 2 <;> ext t v <;> simp only [GaussianFoundations.Flag.map_apply, mem_spread]
  exacts [⟨fun h r b => h (b, r.1) r.2, fun h b r => h (b.2, r) b.1⟩, ⟨fun h r b => h (b, r.2) r.1, fun h b r => h (r, b.2) b.1⟩]

variable [DecidableEq ρ]

def fibre (r : ρ) : GaussianFoundations.Flag.Map (L.Sub (β × ρ)) (L.Sub β) where
  toFun := comap (.of fun v p => if p.2 = r then v p.1 else 0)
  mono' _ _ := comap_mono _
  bot' := by ext; simp [funext_iff]
  top' := by simp
  bound' := ⟨1, fun X Y h => by rw [one_mul, ← excess_of_ge₂ h, ← excess_of_ge₂ (Lin.Sub.comap_mono _ h)]; exact excess_comap_le₄ ..⟩

theorem mem_fibre {r : ρ} {X : L.Sub (β × ρ)} {v} : v ∈ fibre r X ↔ (fun p => if p.2 = r then v p.1 else 0) ∈ X := Lin.Sub.mem_comap.trans (by simp)

theorem close_fibre {y : SubspaceFlag₂ L (β × ρ)} (h : ∀ r s t, ∀ v ∈ y t, (fun p => if p.2 = r then v (p.1, s) else 0) ∈ y (t - l)) (r : ρ) :
    Close y ((y.map (fibre r)).map (spread (.refl _))) l := fun t => by
  refine ⟨fun v m => mem_spread.2 fun s => mem_fibre.2 (h r s t v m), fun v m => ?_⟩
  have := Fintype.ofFinite ρ
  convert sum_mem (t := .univ) fun s _ => h s r t _ (mem_fibre.1 (mem_spread.1 m s))
  ext; simp

theorem _root_.Maass.HardSubspace₂.ExistsAdmissibleModel.imp' {K : Type} [Field K] [NumberField K] {p q : ∀ (L : Lin) [World L], Prop} (h : ExistsAdmissibleModel K p)
    (k : ∀ (L : Lin) [World L], (Neutral : Class L).HasSwaps → p L → q L) : ExistsAdmissibleModel K q :=
  let ⟨L, w, W, u, s, h⟩ := h; ⟨L, w, W, u, s, k L s h⟩

theorem sq_root (n : ℕ) : (√2 ^ n) ^ 2 = 2 ^ n := by rw [pow_right_comm, Real.sq_sqrt zero_le_two]

theorem eventually_le_root (a : ℝ) {c : ℝ} (p : 0 < c) : ∀ᶠ i : ℕ in atTop, (i + 1) * a ≤ c * √2 ^ i := by
  have t k := tendsto_pow_const_div_const_pow_of_one_lt k Real.one_lt_sqrt_two
  filter_upwards [(((t 1).add (t 0)).mul_const a).eventually_le_const (u := c) (by simpa)] with i h
  rw [← div_le_iff₀ (by positivity)]; exact le_trans (le_of_eq (by ring)) h

theorem exists_far [H : HasFlags] : ∃ c > (0 : ℝ), ∀ (ρ : Type) [Finite ρ] [Nonempty ρ], ∀ᶠ J : ℕ in atTop,
    ∀ (K : Type) [Field K] [NumberField K] (g : ρ → ℕ → Mat (Bits (2 ^ J)) (Bits (2 ^ J))), ExistsAdmissibleModel K fun L _ =>
      ∀ r, ∃ y : SubspaceFlag₂ L _, (∀ t, Neutral (y t)) ∧ Bounded y ∧ c * √2 ^ J ≤ whole y ∧ ∀ j, Lowers y (g r j) (j + 3) := by
  classical
  obtain ⟨c, p, H⟩ := H.out
  refine ⟨√c / 2, by positivity, fun ρ _ _ => ?_⟩
  have := Fintype.ofFinite ρ
  filter_upwards [H 4, eventually_le_root (Fintype.card (ρ × ρ) + 2 : ℕ) (c := √c / 4) (by positivity)] with J H big K _ _ g
  obtain ⟨T, sub, span, mass⟩ := exists_spans (Z := 2) <| mass_le_two <| (weight_union ..).trans <|
    (add_le_add (weight_seq (fun j => Matrix.blockDiagonal fun r => .of fun a b => (g r j).row a b) 2)
      (weight_finite (fun r : ρ × ρ => .of fun a b => if b = (a.1, r.2) then if a.2 = r.1 then 1 else 0 else 0) 2)).trans_eq <| by
        rw [sq, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  refine (H K ρ T mass span).imp' fun L _ _ ⟨y, n, f⟩ r => ⟨y.map (fibre r), fun t => Neutral.comap (n t), Bounded.map f.bounded _, ?_, fun j t v m => ?_⟩
  · have k := close_fibre (y := y) (l := (Fintype.card (ρ × ρ) + 2 : ℕ)) (fun r s t v m => by simpa using f.obeys _ (sub (.inr ⟨(r, s), rfl⟩)) t v m) r
    have : whole y ≤ whole _ + _ := (k.map _).measureRootMeanSquare_le_add (k.map _)
    have far : √c * √2 ^ J ≤ whole y := le_of_sq_le_sq (by rw [mul_pow, sq_root, Real.sq_sqrt p.le, ← displacement_eq]; exact f.far) (measureRootMeanSquare_nonneg _)
    rw [whole_spread] at this; linarith [show (0 : ℝ) ≤ J * (Fintype.card (ρ × ρ) + 2 : ℕ) by positivity]
  have := f.obeys _ (sub (.inl ⟨j, rfl⟩)) t _ (mem_fibre.1 m)
  push_cast at this; refine mem_fibre.2 ?_; convert this using 2 with a
  obtain ⟨a, s⟩ := a
  by_cases e : s = r <;> simp [Fintype.sum_prod_type, Matrix.blockDiagonal_apply, e, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

end Maass.HardSubspace₂.Scales
