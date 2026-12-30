import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.LimitLaw

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations.Galois Maass Filter Topology 𝔸 FormsAsCovers.Blur.Gauss Lines GaussianFoundations.Lin.Sub
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Laurent (lin)
open FormsAsCovers.Blur.Contact (red)

variable {L : Lin} [World L] {ι I : Type} [Finite ι] {𝒰 : Ultrafilter I}

def cost {K K' : Lin} [Ranked K] [Ranked K'] (φ : Spec K K') (ε : ℝ) (A C : K.Sub ι) (P B : K.Sub Unit) : ℝ := exc (φ C) (φ (A ⊔ B.pow ι)) + exc ⊤ (φ P ⊔ φ B) - ε * exc ⊤ B

theorem excess_top_map_sup {K K' : Lin} [Ranked K] [Ranked K'] (φ : Spec K K') (P B : K.Sub ι) : exc ⊤ (φ P ⊔ φ B) = exc ⊤ B - exc (φ P) (φ B) := by simp [exc]

namespace Tends
variable {X Y : I → L.Sub ι} {X' Y' : (FieldUltrapower 𝒰 L).Sub ι}

theorem sup : Tends 𝒰 X X' → Tends 𝒰 Y Y' → Tends 𝒰 (fun i => X i ⊔ Y i) (X' ⊔ Y') := by
  rintro ⟨A, _, rfl, a⟩ ⟨B, _, rfl, b⟩
  exact ⟨fun i => A i ⊔ B i, inferInstance, by simp, squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_sup_sup ..) (by simpa using a.add b)⟩

theorem inf : Tends 𝒰 X X' → Tends 𝒰 Y Y' → Tends 𝒰 (fun i => X i ⊓ Y i) (X' ⊓ Y') := by
  rintro ⟨A, _, rfl, a⟩ ⟨B, _, rfl, b⟩
  exact ⟨fun i => A i ⊓ B i, inferInstance, by simp, squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_inf_inf ..) (by simpa using a.add b)⟩

theorem pow {X : I → L.Sub Unit} {X'} : Tends 𝒰 X X' → Tends 𝒰 (fun i => (X i).pow ι) (X'.pow ι) := by
  rintro ⟨A, _, rfl, a⟩
  exact ⟨fun i => (A i).pow ι, inferInstance, by simp, by simpa [dist_pow] using a.const_mul (Nat.card ι : ℝ)⟩

theorem top : Tends 𝒰 (fun _ => (⊤ : L.Sub ι)) ⊤ := by simpa using tends_ultralimit (𝒰 := 𝒰) fun _ => (⊤ : L.Sub ι)

theorem tendsto {K : I → Lin} [∀ i, Ranked (K i)] (φ : ∀ i, Spec L (K i)) {c : ℝ}
    (h : ∀ (A B : I → L.Sub ι) [HasLim A] [HasLim B], ulim 𝒰 A = X' → ulim 𝒰 B = Y' → Tendsto (fun i => exc (φ i (A i)) (φ i (B i))) 𝒰 (𝓝 c)) :
    Tends 𝒰 X X' → Tends 𝒰 Y Y' → Tendsto (fun i => exc (φ i (X i)) (φ i (Y i))) 𝒰 (𝓝 c) := by
  rintro ⟨A, _, u, a⟩ ⟨B, _, v, b⟩
  have le (i) (A B X Y : L.Sub ι) : exc (φ i A) (φ i B) - exc (φ i X) (φ i Y) ≤ dist A X + dist B Y := by
    grw [excess_triangle₄ _ (φ i X), excess_triangle₄ (φ i X) (φ i Y) (φ i B), Spec.excess_spec_le _ A, Spec.excess_spec_le _ Y, excess_le_dist₂ A, excess_le_dist₂ Y, dist_comm Y]; linarith
  exact (h A B u v).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => abs_sub_le_iff.2 ⟨le .., by simpa only [dist_comm] using le i (X i) (Y i) (A i) (B i)⟩) (by simpa using a.add b))

protected theorem exc : Tends 𝒰 X X' → Tends 𝒰 Y Y' → Tendsto (fun i => exc (X i) (Y i)) 𝒰 (𝓝 (exc X' Y')) :=
  tendsto (fun _ => (SitedFieldEmbedding.id L).toSpec) (by rintro A B _ _ rfl rfl; exact tendsto_exc_ultralimit 𝒰 A B)

variable {τ : Scale} {W : AllFields τ L} {E : Type} [QuaternionForms.VField E] {p : I → Nat.Primes} {s : ∀ i, Spot W (p i)} {π : Point (FieldUltrapower 𝒰 L) (lin E)} (Λ : IsLimit s π) (θ : Pos)
include Λ

theorem tendsto_excess_reduction : Tends 𝒰 X X' → Tends 𝒰 Y Y' → Tendsto (fun i => exc (((s i).depth θ).red (X i)) (((s i).depth θ).red (Y i))) 𝒰 (𝓝 (exc (red θ (π X')) (red θ (π Y')))) :=
  tendsto (fun i => ((s i).depth θ).red) (by rintro A B _ _ rfl rfl; exact Λ.tendsto ..)

theorem miss (x : Tends 𝒰 X X') (y : Tends 𝒰 Y Y') :
    Tendsto (fun i => exc ⊤ (((s i).depth θ).red (X i) ⊔ ((s i).depth θ).red (Y i))) 𝒰 (𝓝 (exc ⊤ (red θ (π X') ⊔ red θ (π Y')))) := by
  simpa only [excess_top_map_sup, show exc ⊤ (π Y') = exc ⊤ Y' by simp [exc]] using (top.exc y).sub (tendsto_excess_reduction Λ θ x y)

protected theorem cost (ε) {P B : I → L.Sub Unit} {P' B'} (x : Tends 𝒰 X X') (y : Tends 𝒰 Y Y') (u : Tends 𝒰 P P') (b : Tends 𝒰 B B') (i : Indep X' B') :
    Tendsto (fun i => cost ((s i).depth θ).red ε (X i) (Y i) (P i) (B i)) 𝒰 (𝓝 (cost (red θ) ε (π X') (π Y') (π P') (π B'))) := by
  rw [cost, show π X' ⊔ (π B').pow ι = π _ from ((π.toPPoint ⊤).map_sup_pow trivial trivial i).symm, show exc ⊤ (π B') = exc ⊤ B' by simp [exc]]
  exact ((tendsto_excess_reduction Λ θ y (x.sup b.pow)).add (miss Λ θ u b)).sub ((top.exc b).const_mul ε)

end Tends

variable [Arith L] {n : ℕ} [HasField n] [NeZero n] {σ : Type} [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C R : ℝ}
  {X : (Sht (matrices L) n).Sub ι} {f : FarPoint n → L.Sub ι}

theorem tends_read {z : I → Datum L n} (t : Tendsto (z · |>.y) 𝒰 (generic (matrices L) n)) (v : Sht.HasValues X f) :
    Tends 𝒰 (z · |>.read f) ((gen_of_tendsto t (z · |>.ξ)).emb X) := tends_values t _ v

theorem eventually_pair (card : Fintype.card σ + 1 = frank n) {P : Datum L n → Prop} (h : ∀ 𝒰 : Ultrafilter (Datum L n), Tendsto (·.y) 𝒰.toFilter (generic (matrices L) n) → ∀ᶠ z in 𝒰, P z) :
    ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω, P (pair b ω) :=
  (eventually_left card (eventually_comap.1 (mem_iff_ultrafilter.2 fun 𝒰 l => h 𝒰 (tendsto_iff_comap.2 l)))).mono fun _ k ω => k ω.1 _ rfl

omit [NeZero n] in
theorem hasValues_perm (v : Sht.HasValues X f) (g) : Sht.HasValues (perm g X) (perm g <| f ·) := by
  have move {K : Lin} [Tensor K] (e : FarFormula L n ι) (j : SitedFieldEmbedding _ K) (T Y) : e.gap j T (perm g Y) = (e.move g⁻¹).gap j T Y := by rw [← e.gap_move j T _ g⁻¹]; simp
  refine ⟨fun x => SubField.perm_mem _ g (v.mem x), fun x e ξ => ?_, fun e => ?_⟩
  · rw [(frob L ξ).map_perm g (v.mem x), move, move, v.gap_frob]
  · simpa only [Sht.gap, SitedFieldEmbedding.map_perm, move] using v.tendsto (e.move g⁻¹)

variable (σ β γ C R) in
theorem exists_reading_disjoint_sites {S : Set Site} (c : S.Countable) (o : On Sᶜ X) :
    ∃ f T, Sht.HasValues X f ∧ T.Countable ∧ Disjoint S T ∧ ∀ᶠ b in batchFilter L σ β γ C R, ∀ ω, On T (b.value f ω) := by
  obtain ⟨T, t, on⟩ := Site.exists_large (eventually_countable_forall.2 fun x : ℕ × (Fin n → Motives.Qbar) => eventually_on (val X ⟨γ * shrink n x.1, x.2⟩))
  obtain ⟨U, sub, u, x⟩ := On.exists_countable o
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint u t c (Set.subset_compl_iff_disjoint_left.1 sub)
  have v := hasValues_perm (hasValues_val X) g
  rw [On.fixed x fix] at v
  refine ⟨_, _, v, t.image g, off, eventually_bind.2 (mem_of_superset (mem_inf_of_left (mem_inf_of_left (preimage_mem_comap range_mem_map))) fun S ⟨k, e⟩ => ?_)⟩
  suffices ∀ x, On T (val X (S.Y.point x)) by
    have k (ξ x) : On (g '' T) (frob L ξ (perm g (val X (S.Y.point x)))) := (frob L ξ).toPPoint.on (v.mem _) (On.image (this x) g)
    simp only [Set.mem_setOf, eventually_bind, eventually_map]
    exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ => k ..
  intro x
  simpa only [Cycle.point, S.lattice, ← e] using on (k, _)

end FormsAsCovers.Blur.Thick.Slides
