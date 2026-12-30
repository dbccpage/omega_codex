import Gln.GaussianModel.RankTwo.Points.Grid.OrdinaryModules

noncomputable section
namespace RankTwoForms.Points.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Component Filter Topology Finset
open Module (End)

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} {s : Finset α} {Y : K.Mod Unit} {A E : α → K.Sub Unit} {Θ δ : ℝ} {S : Set Site}

def lenAt (s : Finset α) (Θ : ℝ) (Y : K.Mod Unit) (E : α → K.Sub Unit) : ℝ := len Y (s.inf fun k => ball Θ ⊔ sub (E k))

theorem ball_le_inf (s : Finset α) (Θ : ℝ) (E : α → K.Sub Unit) : ball Θ ≤ s.inf fun k => ball Θ ⊔ sub (E k) := Finset.le_inf fun _ _ => le_sup_left

theorem within_inf (l : Y ≤ ball 0) : Y ≲ s.inf fun k => ball Θ ⊔ sub (E k) := ⟨Θ, le_trans (by grw [l]; simp) (ball_le_inf ..)⟩

theorem lenAt_nonneg : 0 ≤ lenAt s Θ Y E := len_nonneg ..

theorem lenAt_le (l : Y ≤ ball 0) (p : 0 ≤ Θ) : lenAt s Θ Y E ≤ Θ := (len_mono l (ball_le_inf ..)).trans (by simp [len_ball_ball p])

theorem lenAt_mono {Y'} (h : Y' ≤ Y) (l : Y ≤ ball 0) : lenAt s Θ Y' E ≤ lenAt s Θ Y E := len_mono_left h _ (within_inf l)

theorem lenAt_le_twist (l : Y ≤ ball 0) (p : 0 ≤ δ) : lenAt s Θ Y E ≤ lenAt s Θ (twist δ Y) E + δ * ∑ k ∈ s, exc ⊤ (E k) := by
  have : sub (s.inf E) ≤ s.inf fun k => ball Θ ⊔ sub (E k) := Finset.le_inf fun k m => le_sup_of_le_right (sub_le_sub_iff_le.2 (inf_le m))
  rw [lenAt, len_eq_of_le_left (twist_le Y p) _ (within_inf l), add_comm]
  refine add_le_add le_rfl ((len_mono (Y := Y ⊔ sub (s.inf E)) (Z := twist δ (Y ⊔ sub (s.inf E))) le_sup_left ?_ ⟨δ, le_rfl⟩).trans ?_)
  · rw [Hom.map_sup, twist_sub]; exact sup_le_sup_left this _
  rw [len_twist_eq_fibreRank _ p, fibreRank_sup_sub _ _]; gcongr
  exact le_trans (by gcongr; simp) (exc_finsetInf_le_sum₂ s (fun _ => ⊤) E)

theorem lenAt_spectator {H : K.Sub Unit} (l : Y ≤ ball 0) (h : On S H) (y : Lies Sᶜ Y) (e : ∀ k, On Sᶜ (E k)) :
    lenAt s Θ Y (H ⊔ E ·) = exc ⊤ H * lenAt s Θ Y E := by
  have a {D : K.Mod Unit} (d : Lies Sᶜ D) : (lat ⊤ ⊔ sub H) • D = D ⊔ sub (span D ⊓ H) := by rw [sup_smul_eq]; simp [inf_comm]
  have b (k) := @a (ball Θ ⊔ sub (E k)) (by sites)
  rw [← lat_sup_sub, lenAt, lenAt, ← len_smul_right _ _ _ (within_inf l), smul_finsetInf, a y]
  simp only [b]; rw [len_sup_of_le]
  · simp [sup_assoc, sup_comm (sub H)]
  · simpa using fun _ _ => le_sup_of_le_right inf_le_right

variable {B : Base} {V : B.J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module (LocalRingAtPrime (B.p j)) (V j)] [∀ j, Module.Free (LocalRingAtPrime (B.p j)) (V j)]
  [∀ j, Module.Finite (LocalRingAtPrime (B.p j)) (V j)] (ψ : Rep K B V S) {U U' : ∀ j, Submodule (LocalRingAtPrime (B.p j)) (V j)} {Z Z' : α → ∀ j, Submodule (LocalRingAtPrime (B.p j)) (V j)}
  {m d : B.J → ℕ}

theorem Rep.len_le (h : ∀ᶠ j in B.𝒱, Dominated s (((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ m j) (U j) (Z · j) (U' j) (Z' · j)) (r : B.Ratio m Θ) (l : Y ≤ ball 0)
    (y : Lies Sᶜ Y) (o : ∀ k, On Sᶜ (A k)) :
    lenAt s Θ (ψ.mod U * Y) (fun k => ψ.space (Z k) ⊔ A k) ≤ lenAt s Θ (ψ.mod U' * Y) fun k => ψ.space (Z' k) ⊔ A k := by
  obtain ⟨G, h⟩ := Filter.skolem.1 h
  obtain ⟨a, rfl⟩ : ∃ a : ∀ j, End (LocalRingAtPrime (B.p j)) (V j), (fun j => (a j).range) = U := ⟨_, funext fun _ => range_onto _⟩
  have : ∀ᶠ j in B.𝒱, ∃ b : End _ (V j), b.range ≤ U' j ∧
      ∀ k ∈ s, (G j k * b - a j).range ≤ (((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ m j • 1 : End _ (V j)).range ⊔ Z k j := h.mono fun j h => by
    let e := Module.Free.chooseBasis (LocalRingAtPrime (B.p j)) (V j)
    choose b u w using fun i => h.2 _ ⟨e i, rfl⟩
    have (f : End (LocalRingAtPrime (B.p j)) (V j)) (X) (h : ∀ i, f (e i) ∈ X) : f.range ≤ X :=
      LinearMap.range_le_iff_comap.2 (top_unique (e.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 h)))
    exact ⟨e.constr ℕ b, this _ _ (by simpa), fun k m => this _ _ fun i => by simpa using w i k m⟩
  obtain ⟨b, e⟩ := Filter.skolem.1 this
  have w (a : ∀ j, End (LocalRingAtPrime (B.p j)) (V j)) (E : α → _) : Y ≲ (sub (ψ.hom a).graph).relPreimage (s.inf fun k => ball Θ ⊔ sub (E k)) :=
    ⟨Θ, fun x m => mem_relPreimage.2 ⟨_, ball_le_inf _ _ _ (opImage_le_iff.1 (ψ.stable a (lies_ball _ Θ)) x
      ((by grw [l]; simp : twist Θ Y ≤ ball Θ) m)), rel_sub_graph.2 rfl⟩⟩
  have := ψ.lies_mod U'; have := ψ.lies_mod fun j => (b j).range
  refine le_trans ?_ (lenAt_mono (smul_le_left (ψ.mod_mono (e.mono fun _ h => h.1))) ((smul_le_self ψ.mod_le_ball).trans l))
  rw [← mul_eq_smul, ψ.mod_range_mul a y, ψ.mod_range_mul b y, lenAt, lenAt, len_opImage (within_inf ((ψ.stable a y).trans l)),
    len_opImage (within_inf ((ψ.stable b y).trans l)), ← len_inf Y ((sub (ψ.hom b).graph).relPreimage _)]
  refine len_mono_right _ (fun x n => ?_) (by have := w b fun k => ψ.space (Z' k) ⊔ A k; within)
  simp only [Lin.Sub.mem_inf, mem_relPreimage, rel_sub_graph, exists_eq_right', mem_finsetInf] at n ⊢
  intro k i; have := o k
  have u := opImage_le_iff.1 (show opImage (ψ.hom (G · k)) (ball Θ ⊔ sub (ψ.space (Z' k) ⊔ A k)) ≤ ball Θ ⊔ sub (ψ.space (Z k) ⊔ A k) by
    simp only [Hom.map_sup, opImage_sup]
    exact sup_le_sup (ψ.stable _ (by sites)) (sup_le_sup (ψ.image_space (h.mono fun _ h => h.1 k i)) (ψ.stable _ (by sites)))) _ (n.2 k i)
  have v := ψ.mod_mono (e.mono fun _ h => h.2 k i)
  rw [ψ.mod_sup, ψ.mod_scalar r, ψ.mod_range] at v; change opImage (ψ.hom ((G · k) * b - a)) _ ≤ _ at v
  have v := opImage_le_iff.1 (v.trans (sup_le_sup_left (span_le_iff.1 (le_sup_left (b := A k))) _)) x (l n.1)
  simpa only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, sub_sub_cancel] using sub_mem u v

theorem Rep.len_le_add {μ} (h : ∀ᶠ j in B.𝒱, Dominated s (((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ m j) (((B.p j : ℕ) : LocalRingAtPrime (B.p j)) ^ d j • 1 : End _ (V j)).range
    (Z · j) (U' j) (Z' · j)) (r : B.Ratio m Θ) (r' : B.Ratio d δ) (l : Y ≤ ball 0) (y : Lies Sᶜ Y) (o : ∀ k, On Sᶜ (A k))
    (e : ∀ k, exc ⊤ (ψ.space (Z k)) = μ) :
    lenAt s Θ Y (fun k => ψ.space (Z k) ⊔ A k) ≤ lenAt s Θ (ψ.mod U' * Y) (fun k => ψ.space (Z' k) ⊔ A k) + δ * (#s * μ) := by
  have p : 0 ≤ δ := ge_of_tendsto' r' fun _ => by positivity
  have := ψ.len_le h r l y o
  rw [ψ.mod_scalar r', ball_mul_eq] at this
  refine (lenAt_le_twist l p).trans (add_le_add this ?_); gcongr
  rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun k _ => by rw [← e k]; gcongr; exact le_sup_left

end RankTwoForms.Points.Grid
