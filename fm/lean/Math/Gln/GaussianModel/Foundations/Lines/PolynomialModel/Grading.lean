import Gln.GaussianModel.Foundations.Lines.PolynomialModel.Ultralimit

noncomputable section
namespace GaussianFoundations.Lines.Example
open Filter Topology Module Polynomial TensorProduct Set
open scoped Nat
variable {K : Type} [Field K]

def cut (t : ℝ) (n : ℕ) : ℕ := ⌈t * n !⌉₊

theorem lt_cut {i n : ℕ} {t : ℝ} : i / n ! < t ↔ i < cut t n := by rw [cut, Nat.lt_ceil, div_lt_iff₀ (by positivity)]
theorem cut_le {i n : ℕ} {t : ℝ} : t ≤ i / n ! ↔ cut t n ≤ i := le_iff_le_iff_lt_iff_lt.2 lt_cut
theorem cut_le_ceil (t : ℝ) (n) : cut t n ≤ ⌈t⌉₊ * n ! := Nat.ceil_le.2 (by push_cast; grw [← Nat.le_ceil t])

theorem tendsto_scale : Tendsto (fun n => (n ! : ℝ)) 𝒰 atTop :=
  (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).mono_left Nat.hyperfilter_le_atTop

theorem tendsto_cut (t : ℝ) : Tendsto (fun n => (cut t n / n ! : ℝ)) 𝒰 (𝓝 (max t 0)) := by
  obtain h | h := le_total t 0
  · have (n : ℕ) : cut t n = 0 := Nat.le_zero.1 (cut_le.1 (by simpa))
    simp [this, h]
  · rw [max_eq_left h]; exact (tendsto_nat_ceil_mul_div_atTop h).comp tendsto_scale

theorem tendsto_cut_sub (t : ℝ) {u : ℕ → ℕ} {c : ℝ} (h : Tendsto (fun n => (u n / n ! : ℝ)) 𝒰 (𝓝 c)) :
    Tendsto (fun n => ((cut t n - u n : ℕ) / n ! : ℝ)) 𝒰 (𝓝 (max (t - c) 0)) := by
  have p : 0 ≤ c := ge_of_tendsto' h fun _ => by positivity
  rw [show max (t - c) 0 = max (max t 0 - c) 0 by grind]
  refine (((tendsto_cut t).sub h).max tendsto_const_nhds).congr fun n => ?_
  obtain l | l := le_total (u n) (cut t n)
  · rw [← sub_div, ← Nat.cast_sub l, max_eq_left (by positivity)]
  · rw [Nat.sub_eq_zero_of_le l, max_eq_right (sub_nonpos.2 (by gcongr))]; simp

def site : Site := Classical.arbitrary _

variable (K) in
def line : Chart K ℕ K[X] fun n => Fin n ! where
  window _ := .one _ site
  vec n := powers 0 ∘ (Nat.divModEquiv n !).symm
  indep _ := (powers 0).linearIndependent.comp _ (Equiv.injective _)
  box := .range
  exists_box := Finset.exists_nat_subset_range

theorem cube_line (a : K) (n w) : (line K).cube n w = sp (powers a) (Iio (w * n !)) := by
  rw [sp_powers_Iio_eq_degreeLT, ← sp_powers_Iio_eq_degreeLT 0]; simp only [Chart.cube, line, image_comp, sp, Equiv.image_symm_eq_preimage]
  congr 2; ext; simp [Nat.div_lt_iff_lt_mul n.factorial_pos]

def piece (a : K) (S : Set ℝ) : Ind (field K) ℕ := (line K).up fun n => sp (powers a) {i | (i / n ! : ℝ) ∈ S}

variable (a b : K)

theorem piece_mono : Monotone (piece a) := fun _ _ h => Chart.up_mono _ fun _ => basisSpan_mono _ fun _ m => h m
@[simp] theorem piece_univ : piece a univ = ⊤ := by simp [piece]
theorem piece_inter (S T) : piece a (S ∩ T) = piece a S ⊓ piece a T := by simp only [piece, ← Chart.up_inf, ← sp_inter_eq_inf]; rfl
theorem piece_union (S T) : piece a (S ∪ T) = piece a S ⊔ piece a T := Chart.up_union _ (cube_line a) ..

theorem piece_Iio (t) : piece a (Iio t) = (line K).up fun n => degreeLT K (cut t n) := by simp only [piece, mem_Iio, lt_cut, Iio_def, sp_powers_Iio_eq_degreeLT]
theorem piece_Ici (t) : piece a (Ici t) = (line K).up fun n => sp (powers a) (Ici (cut t n)) := by simp only [piece, mem_Ici, cut_le, Ici_def]

theorem piece_of_nonpos {c : ℝ} (h : c ≤ 0) : piece a (Ici c) = ⊤ := by
  have (i n : ℕ) : c ≤ i / n ! := h.trans (by positivity)
  simp [piece, this]

theorem degreeLT_le (t n) : degreeLT K (cut t n) ≤ (line K).cube n ⌈t⌉₊ := by rw [cube_line 0, sp_powers_Iio_eq_degreeLT]; exact degreeLT_mono (cut_le_ceil ..)

theorem iSup_piece : ⨆ t, piece a (Iio t) = ⊤ := top_unique <| (line K).le_of_box fun w => by
  refine le_trans ?_ (Ind.part_mono (le_iSup (fun t => piece a (Iio t)) w) _)
  refine (eq_of_le_of_rk_le (Ind.part_mono (X := piece a _) le_top _) ?_).ge
  rw [piece_Iio, ← (line K).up_top]
  refine (tendsto_nhds_unique ((line K).tendsto_rk _ w) (((line K).tendsto_rk _ w).congr fun n => ?_)).le
  rw [cube_line a, sp_powers_Iio_eq_degreeLT, cut, ← Nat.cast_mul, Nat.ceil_natCast, inf_idem, top_inf_eq]

theorem rank_orders {a b : K} (h : a ≠ b) (z : K) (t) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (piece z (Iio t) ⊓ piece a (Ici u) ⊓ piece b (Ici v)).excess ⊥ = .ofReal (t - u - v) := by
  rw [piece_Iio, piece_Ici, piece_Ici, ← Chart.up_inf, ← Chart.up_inf,
    Chart.rank_up _ (r := max (t - (u + v)) 0) fun n => (inf_le_left.trans inf_le_left).trans (degreeLT_le t n)]
  · simp [sub_sub]
  · simp only [finrank_orders h, Nat.card_fin]
    exact tendsto_cut_sub t (by simpa [add_div, hu, hv] using (tendsto_cut u).add (tendsto_cut v))

theorem rank_piece (t) : (piece a (Iio t)).excess ⊥ = .ofReal t := by simpa [piece_of_nonpos] using rank_orders zero_ne_one a t le_rfl le_rfl

theorem corank_piece (c) : Ind.excess ⊤ (piece a (Ici c)) = .ofReal c := by
  have : piece a ∅ = ⊥ := le_bot_iff.1 <| (piece_mono a (empty_subset (Iio 0))).trans <| Ind.isExcess.eq_zero.1 (by simp [rank_piece])
  rw [← piece_univ a, ← Iio_union_Ici (a := c), piece_union, Ind.isExcess.sup_left, ← Ind.isExcess.inf_right, ← piece_inter,
    (Iio_disjoint_Ici le_rfl).inter_eq, this, rank_piece]

variable (K) in
def plane : Chart K (ℕ × ℕ) (K[X] ⊗[K] K[X]) fun n => Fin n ! × Fin n ! where
  window _ := .two _ (s := leftHalf site) (t := rightHalf site) (halves.injective.ne Sum.inl_ne_inr)
  vec n := (fun p : (ℕ × Fin n !) × ℕ × Fin n ! => (line K).vec n p.1 ⊗ₜ[K] (line K).vec n p.2) ∘ Equiv.prodProdProdComm ℕ ℕ (Fin n !) (Fin n !)
  indep n := (linearIndependent_equiv _).2 (((line K).indep n).tmul_of_isDomain ((line K).indep n) :)
  box w := .range w ×ˢ .range w
  exists_box F := ⟨F.sup (fun p => p.1 + p.2) + 1, fun p m => by have := F.le_sup (f := fun p => p.1 + p.2) m; grind⟩

theorem cube_plane (n w) : (plane K).cube n w = sp (powers₂ a b) (Iio (w * n !) ×ˢ Iio (w * n !)) := by
  rw [basisSpan_prod, ← cube_line, ← cube_line]
  simp only [Chart.cube, Submodule.map₂_span_span, image2_image_left, image2_image_right, plane, image_comp, Equiv.image_eq_preimage_symm]
  rw [← image_prod]; congr 2; ext; simp [line]

def region (R : Set (ℝ × ℝ)) : Ind (field K) (ℕ × ℕ) := (plane K).up fun n => sp (powers₂ a b) {p | ((p.1 / n !, p.2 / n !) : ℝ × ℝ) ∈ R}

theorem region_mono : Monotone (region a b) := fun _ _ h => Chart.up_mono _ fun _ => basisSpan_mono _ fun _ m => h m
theorem region_union (S T) : region a b (S ∪ T) = region a b S ⊔ region a b T := Chart.up_union _ (cube_plane a b) ..

theorem piece_tens (S T) : (piece a S).tens (piece b T) = region a b (S ×ˢ T) := by
  suffices ∀ F G : Finset ℕ, ((piece a S).tens (piece b T)).part (Prod.map Subtype.val Subtype.val : F × G → _) =
      (region a b (S ×ˢ T)).part (Prod.map Subtype.val Subtype.val) from
    le_antisymm (Ind.le_iff_prod.2 fun F G => (this F G).le) (Ind.le_iff_prod.2 fun F G => (this F G).ge)
  have shift {ι : Type} [Finite ι] (j) (U : ∀ n, Submodule K (ι × Fin n ! → K)) :
      shiftEmb _ j ((Λ K).lim fun n => ((line K).window n).sub (U n)) = (Λ K).lim fun n => (Window.one _ (j site)).sub (U n) := by
    rw [(isShift j).eq (S := {site}) (g := .swap site (j site)) ((Λ K).on_lim trivial (.of_forall fun n => ?_)) (by simp), ← (Λ K).lim_perm _ trivial]
    · simp only [line, Window.shift_one (Galois.isShift_perm _), Equiv.swap_apply_left]
    · exact Finset.coe_singleton site ▸ Local.on (X := (Window.one _ site).sub (U n)) ((Window.one _ site).isLocal (U n))
  intro F G
  simp only [Ind.part_tens _ _ Subtype.val_injective Subtype.val_injective, piece, region, Chart.part_up, Chart.stage_eq, shift]
  rw [← (Λ K).lim_tens trivial trivial]; congr 1; funext n
  have i (F : Finset ℕ) : LinearIndependent K fun p : F × Fin n ! => (line K).vec n (p.1, p.2) :=
    ((line K).indep n).comp _ (Subtype.val_injective.prodMap Function.injective_id)
  refine Window.tens_one (halves.injective.ne Sum.inl_ne_inr) fun z => 
    .trans ?_ (sum_mem_basisSpan_prod _ _ (i F) (i G) fun p q => z ((p.1, q.1), p.2, q.2))
  rw [← Fintype.sum_prod_type', ← (Equiv.prodProdProdComm ..).sum_comp]; rfl

end GaussianFoundations.Lines.Example
