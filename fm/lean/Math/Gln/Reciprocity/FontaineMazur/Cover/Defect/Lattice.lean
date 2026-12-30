import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E W T : Bundle Λ} {δ : Λ}

namespace Cover.Defect

theorem mapLength_le_add_top (U F : E.Sub) (O Z Z' : E.Lat) :
    mapLength U O F Z' ≤ mapLength U O F Z + mapLength ⊤ Z F Z' := by
  obtain ⟨Δ, hO, hZ, hZ', -⟩ := Lat.exists_boundedBy₄ O Z Z' O
  rw [mapLength_eq_window hO hZ', mapLength_eq_window hO hZ, mapLength_eq_window hZ hZ']
  refine (relVal_triangle _ (F.window Δ ⊔ Z) _).trans (add_le_add le_rfl ?_)
  rw [sup_comm (F.window Δ) Z, relVal_sup_eq_of_le le_sup_left]
  exact relVal_mono (le_inf (by rw [Sub.window, Sub.top_cut]; exact le_sup_of_le_left hZ.le) le_rfl) le_rfl

theorem mapLength_chain (R N : E.Sub) {Z Z' O : E.Lat} (h : Z ≤ Z') (h' : Z' ≤ O) :
    mapLength R O N Z' + mapLength R Z' N Z ≤ mapLength R O N Z := by
  obtain ⟨Δ, hO, hZ, hZ', -⟩ := Lat.exists_boundedBy₄ O Z Z' O
  rw [mapLength_eq_window hO hZ', mapLength_eq_window hO hZ, mapLength_eq_window hZ' hZ]
  have := relVal_mono (le_refl (R.window Δ ⊓ O)) (show R.window Δ ⊓ Z' ⊔ (N.window Δ ⊔ Z) ≤ N.window Δ ⊔ Z' from
    sup_le (inf_le_right.trans le_sup_right) (sup_le_sup_left h _))
  simp only [relVal_eq_val_sup_sub] at this ⊢
  rw [← sup_assoc _ (R.window Δ ⊓ Z'), sup_of_le_left (inf_le_inf_left _ h')] at this
  linarith

theorem mapLength_exchange {R A N F : E.Sub} (hR : R ≤ A) (hN : N ≤ A) (hF : N ≤ F) (O Y Z : E.Lat) :
    mapLength R O N Z + mapLength A O F Y ≤ mapLength R O F Y + mapLength A O N Z + mapLength A Z F Y := by
  obtain ⟨Δ, hO, hY, hZ, -⟩ := Lat.exists_boundedBy₄ O Y Z O
  simp only [mapLength_eq_window hO hZ, mapLength_eq_window hO hY, mapLength_eq_window hZ hY]
  set a := A.window Δ ⊓ O
  set H := F.window Δ ⊔ Y
  set H' := N.window Δ ⊔ Z
  have h₁ := relVal_triangle (R.window Δ ⊓ O) (H ⊓ a) H'
  rw [relVal_inf_eq_of_le (inf_le_inf_right _ (Sub.window_mono hR Δ))] at h₁
  have h₂ : relVal (a ⊓ H') H ≤ relVal (A.window Δ ⊓ Z) H := by
    rw [← relVal_sup_eq_of_le ((Sub.window_mono hF Δ).trans le_sup_left) (A.window Δ ⊓ Z),
      inf_sup_assoc_of_le _ (Sub.window_mono hN Δ), sup_comm Z]
    exact relVal_mono (inf_le_inf_right _ inf_le_left) le_rfl
  simp only [relVal] at h₁ h₂ ⊢
  rw [inf_comm H a, inf_right_comm a H H'] at h₁
  linarith

variable (t : Tensor E W T)

theorem mapLength_le_add_relVal (U : T.Sub) (O : T.Lat) (F : E.Sub) (Y Y' : W.Lat) :
    mapLength U O (t.left F) (t.lat E.o Y') ≤
      mapLength U O (t.left F) (t.lat E.o Y) + (E.dim - val F) * relVal Y Y' := by
  have := t.mapLength_subquotientTensor (le_top (a := F)) E.o Y Y'
  rw [TopHomClass.map_top, Bundle.val_top] at this
  exact this ▸ mapLength_le_add_top ..

theorem mapLength_eq_relVal {Y : W.Lat} (hY : Y ∈ Icc (-δ +ᵥ W.o) W.o) (U F : T.Sub) :
    mapLength U T.o F (t.lat E.o Y) = relVal (U.red δ) (F.cut T.o (t.lat E.o Y)) :=
  mapLength_eq (t.o_lat_mem hY).1 le_rfl (t.o_lat_mem hY).2 _ _

theorem mapLength_sup_add_inf_le {U U' : T.Sub} (h : (U ⊔ U').red δ = U.red δ ⊔ U'.red δ) (F : E.Sub) {Y Y' : W.Lat}
    (hY : Y ∈ Icc (-δ +ᵥ W.o) W.o) (hY' : Y' ∈ Icc (-δ +ᵥ W.o) W.o) :
    mapLength (U ⊓ U') T.o (t.left F) (t.lat E.o (Y ⊓ Y')) + mapLength (U ⊔ U') T.o (t.left F) (t.lat E.o (Y ⊔ Y')) ≤
      mapLength U T.o (t.left F) (t.lat E.o Y) + mapLength U' T.o (t.left F) (t.lat E.o Y') := by
  rw [mapLength_eq_relVal t hY, mapLength_eq_relVal t hY',
    mapLength_eq_relVal t (Y := Y ⊓ Y') ⟨le_inf hY.1 hY'.1, inf_le_of_left_le hY.2⟩,
    mapLength_eq_relVal t (Y := Y ⊔ Y') ⟨le_sup_of_le_left hY.1, sup_le hY.2 hY'.2⟩, h,
    t.cut_lat_inf _ (t.o_lat_mem hY).2 (t.o_lat_mem hY').2, t.lat_sup]
  exact (add_le_add (relVal_mono (Sub.le_red_inf_red ..) le_rfl) (relVal_mono le_rfl
    (sup_le (Sub.cut_mono le_rfl le_rfl le_sup_left) (Sub.cut_mono le_rfl le_rfl le_sup_right)))).trans
    (relVal_inf_add_relVal_sup_le ..)

theorem mapLength_red (hδ : 0 ≤ δ) (U : T.Sub) (F : E.Sub) (Z : W.Sub) :
    mapLength U T.o (t.left F) (t.lat E.o (Z.red δ)) = lengthMod δ U (t.left F ⊔ t.right Z) := by
  rw [mapLength_eq_relVal t ⟨Z.le_red δ, Z.red_le_o hδ⟩, lengthMod, t.red_sup hδ, ← t.red_right]
  congr 1
  rw [Sub.red.eq_1 δ (t.left F), Sub.cut_sup, sup_of_le_right (Sub.le_red ..)]

theorem le_mapLength_of_contact (hδ : 0 ≤ δ) {R N' : E.Sub} (zero : contact δ R N' = 0) (N : E.Sub) {Z Z' : W.Lat}
    (le : Z ≤ Z') (ge : -δ +ᵥ Z' ≤ Z) :
    relVal R N' * relVal Z' Z ≤
      mapLength (t.left R) (t.lat E.o Z') (t.left N) (t.lat E.o Z) + W.dim * lengthMod δ N N' := by
  have low : t.lat (-δ +ᵥ E.o) Z' ≤ t.lat E.o Z := by rw [t.vadd_lat, ← t.lat_vadd]; gcongr
  have e (A B : E.Sub) : mapLength (t.left A) (t.lat E.o Z') (t.left B) (t.lat E.o Z) =
      relVal (t.lat (A.red δ) Z') (t.lat (B.red δ) Z' ⊔ t.lat E.o Z) := by
    rw [mapLength_eq low le_rfl (by gcongr), Sub.red, Sub.red, ← t.cut_left, ← t.cut_left, Sub.cut_sup,
      sup_of_le_right low]
  rw [relVal_eq_val_sup_sub R, ← t.mapLength_subquotientTensor le_sup_right E.o, e, e, (contact_eq_zero_iff_sup hδ).1 zero, t.sup_lat,
    relVal_sup_eq_of_le le_sup_left, lengthMod, ← t.relVal_lat_left _ _ Z']
  exact (relVal_triangle _ _ _).trans (add_le_add le_rfl (relVal_sup_sup_le ..))

variable {A : Type} [MeasurableSpace A] [TopologicalSpace A] [SecondCountableTopology A] {μ : Measure A} (C : Chart Λ μ)

def Locally (p : Λ → Prop) : Prop :=
  ∀ x, ∃ g, Integrable g μ ∧ 0 ≤ g ∧ (∃ θ > 0, ∀ᶠ y in 𝓝 x, θ ≤ g y) ∧ ∀ δ, 0 ≤ δ → δ ≤ C g → p δ

theorem Locally.induction {p : Λ → Prop} (h : Locally C p) (closed : IsClosed {δ | p δ}) (zero : p 0)
    (add : ∀ δ η, 0 ≤ δ → 0 ≤ η → p δ → p η → p (δ + η)) {f : A → ℝ} (hf : Integrable f μ) (f0 : 0 ≤ f) : p (C f) := by
  have ideal : Depth.IsClosedIdeal {δ : Λ | ∀ η, 0 ≤ η → η ≤ δ ⊔ 0 → p η} := by
    refine ⟨?_, fun η a b => by rwa [le_antisymm (by simpa using b) a], fun δ hδ δ' hδ' η a b => ?_,
      fun δ δ' le h η a b => h η a (b.trans (sup_le_sup_right le _))⟩
    · convert isClosed_biInter (s := Ici (0 : Λ)) fun η _ =>
        closed.preimage (f := fun δ : Λ => η ⊓ (δ ⊔ 0)) (by fun_prop) using 1
      ext δ
      simp only [mem_setOf_eq, mem_iInter, mem_Ici, mem_preimage]
      exact ⟨fun h η a => h _ (le_inf a le_sup_right) inf_le_right, fun h η a b => inf_of_le_left b ▸ h η a⟩
    · have n : 0 ≤ η ⊓ (δ ⊔ 0) := le_inf a le_sup_right
      have n' : 0 ≤ η - η ⊓ (δ ⊔ 0) := sub_nonneg.2 inf_le_left
      refine add_sub_cancel (η ⊓ (δ ⊔ 0)) η ▸ add _ _ n n' (hδ _ n inf_le_right) (hδ' _ n' ?_)
      rw [sub_le_iff_le_add, add_inf]
      rw [sup_sup_distrib_right] at b
      exact le_inf (le_add_of_nonneg_left le_sup_right)
        (b.trans (sup_le (le_add_of_nonneg_left le_sup_right) (le_add_of_nonneg_right le_sup_right)))
  refine C.mem_of_local ideal hf (fun x a pos _ => ?_) _ (C.nonneg hf f0) le_sup_left
  obtain ⟨g, hg, g0, ⟨θ, hθ, near⟩, small⟩ := h x
  obtain ⟨n, hn⟩ := exists_nat_gt (a / θ)
  have n0 : (0 : ℝ) < n := (div_pos pos hθ).trans hn
  refine ⟨(n : ℝ) • g, hg.smul _, fun η a b => ?_, near.mono fun y hy =>
    ((div_lt_iff₀ hθ).1 hn).le.trans (mul_le_mul_of_nonneg_left hy n0.le)⟩
  rw [C.map_smul _ hg, sup_of_le_left (smul_nonneg n0.le (C.nonneg hg g0))] at b
  have a' : 0 ≤ (n : ℝ)⁻¹ • η := smul_nonneg (by positivity) a
  have all (m : ℕ) : p (m • (n : ℝ)⁻¹ • η) := by
    induction m with
    | zero => simpa using zero
    | succ m ih =>
      rw [succ_nsmul]
      exact add _ _ (nsmul_nonneg a' _) a' ih (small _ a' ((inv_smul_le_iff_of_pos n0).2 b))
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n0.ne'] using all n

theorem le_mapLength_of_locally {R N : E.Sub} {k ε : ℝ}
    (h : Locally C fun δ => ∃ N', contact δ R N' = 0 ∧ k ≤ relVal R N' ∧ W.dim * lengthMod δ N N' ≤ ε * size δ)
    {f : A → ℝ} (hf : Integrable f μ) (f0 : 0 ≤ f) {Z : W.Lat} (hZ : Z ∈ Icc (-C f +ᵥ W.o) W.o) :
    k * -val Z ≤ mapLength (t.left R) T.o (t.left N) (t.lat E.o Z) + ε * size (C f) := by
  have key := Locally.induction C (p := fun δ => ∀ Z Z' : W.Lat, Z ≤ Z' → k * (val Z' - val (Z ⊔ (-δ +ᵥ Z'))) ≤
    mapLength (t.left R) (t.lat E.o Z') (t.left N) (t.lat E.o Z) + ε * size δ) ?_ ?_ ?_ ?_ hf f0 Z _ hZ.2
  · simpa [sup_of_le_left hZ.1] using key
  · refine fun x => (h x).imp fun g ⟨a, b, c, h⟩ => ⟨a, b, c, fun δ hδ le Z Z' hZ => ?_⟩
    obtain ⟨N', zero, rank, len⟩ := h δ hδ le
    have mid : Z ⊔ (-δ +ᵥ Z') ≤ Z' := sup_le hZ (Lat.neg_vadd_le hδ _)
    rw [← relVal_of_ge mid]
    refine ((mul_le_mul_of_nonneg_right rank (relVal_nonneg ..)).trans
      (le_mapLength_of_contact t hδ zero N mid le_sup_right)).trans (add_le_add ?_ len)
    exact mapLength_mono le_rfl le_rfl le_rfl (by gcongr; exact le_sup_left)
  · simp only [setOf_forall]
    exact isClosed_iInter fun Z => isClosed_iInter fun Z' => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  · exact fun Z Z' le => by simpa [sup_of_le_right le] using mapLength_nonneg ..
  · intro δ η hδ hη pδ pη Z Z' le
    have mid : Z ⊔ (-δ +ᵥ Z') ≤ Z' := sup_le le (Lat.neg_vadd_le hδ _)
    have h₁ := pδ _ _ mid
    have h₂ := pη Z (Z ⊔ (-δ +ᵥ Z')) le_sup_left
    have h₃ := mapLength_chain (t.left R) (t.left N) (Z := t.lat E.o Z) (Z' := t.lat E.o (Z ⊔ (-δ +ᵥ Z')))
      (O := t.lat E.o Z') (by gcongr; exact le_sup_left) (by gcongr)
    rw [sup_right_idem] at h₁
    rw [Lat.vadd_sup, ← sup_assoc, sup_of_le_left (Lat.neg_vadd_le hη Z), vadd_vadd, ← neg_add_rev] at h₂
    rw [size_add]
    linarith

end Cover.Defect

end FontaineMazurTheory
