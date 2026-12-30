import Gln.Reciprocity.FontaineMazur.DeRham.Loss.SectionsOfMarks

noncomputable section

open Filter Topology Polynomial NumberField IsDedekindDomain MetricLattice FontaineMazurTheory.Format FontaineMazurTheory.Bundle
open RealFiltration (const)
open Fintype (card)
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.Jet

section Coeffs

variable {α O : Type} [CommRing O] {n : ℕ} {Y : Submodule O (α → O[X])}

theorem orderSupportSubmodule_mono {s s' : Set α} {j k : ℕ} (hs : s ⊆ s') (le : k ≤ j) : orderSupportSubmodule O s j ≤ orderSupportSubmodule O s' k :=
  fun _ hf a i h => hf a i (h.imp (mt (@hs a)) (·.trans_le le))

def coeffs (n : ℕ) : (α → O[X]) →ₗ[O] α × Fin n → O := .pi fun i => (lcoeff O i.2).comp (.proj i.1)

theorem coeffs_apply (f : α → O[X]) (i : α × Fin n) : coeffs n f i = (f i.1).coeff i.2 := rfl

theorem coeff_ofCoeffs (x : α × Fin n → O) (a : α) (j : ℕ) :
    (ofCoeffs x a).coeff j = if h : j < n then x (a, ⟨j, h⟩) else 0 := by
  have : (ofCoeffs x a).coeff j = ∑ i : Fin n, if (i : ℕ) = j then x (a, i) else 0 := by simp [ofCoeffs, coeff_monomial]
  rw [this]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨j, h⟩ fun i ne => if_neg fun e => ne (Fin.ext e), if_pos rfl]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

theorem coeffs_ofCoeffs (x : α × Fin n → O) : coeffs n (ofCoeffs x) = x := by ext; simp [coeffs_apply, coeff_ofCoeffs]

theorem ofCoeffs_sub_mem (n : ℕ) (f : α → O[X]) : ofCoeffs (coeffs n f) - f ∈ orderSupportSubmodule O .univ n := fun a j h => by
  have : j < n := by simpa using h
  simp [coeff_ofCoeffs, this, coeffs_apply]

theorem comap_ofCoeffs (high : orderSupportSubmodule O .univ n ≤ Y) : Y.comap ofCoeffs = Y.map (coeffs n) :=
  le_antisymm (fun x h => ⟨_, h, coeffs_ofCoeffs x⟩)
    (Submodule.map_le_iff_le_comap.2 fun f h => (Y.sub_mem_iff_left h).1 (high (ofCoeffs_sub_mem n f)))

theorem surjective_ofCoeffs (high : orderSupportSubmodule O .univ n ≤ Y) : Function.Surjective (Y.mkQ ∘ₗ ofCoeffs (n := n)) := by
  rintro ⟨f⟩
  exact ⟨coeffs n f, (Submodule.Quotient.eq _).2 (high (ofCoeffs_sub_mem n f))⟩

variable (O n) in
def block (s : Set α) (j : ℕ) : Submodule O (α × Fin n → O) := .pi {i | i.1 ∉ s ∨ (i.2 : ℕ) < j} fun _ => ⊥

theorem mem_block {s : Set α} {j : ℕ} {x : α × Fin n → O} :
    x ∈ block O n s j ↔ ∀ i : α × Fin n, i.1 ∉ s ∨ (i.2 : ℕ) < j → x i = 0 := .rfl

theorem map_coeffs_slab_eq_block (s : Set α) (j : ℕ) : (orderSupportSubmodule O s j).map (coeffs n) = block O n s j := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f h i hi => h _ _ hi) fun x h => ⟨_, fun a k hk => ?_, coeffs_ofCoeffs x⟩
  rw [coeff_ofCoeffs]
  split_ifs
  exacts [mem_block.1 h _ hk, rfl]

theorem block_eq_span [Finite α] (s : Set α) (j : ℕ) : block O n s j = Pi.spanSubset O (s ×ˢ {i : Fin n | j ≤ i}) := by
  ext x
  simp only [mem_block, Pi.mem_spanSubset_iff, Set.mem_prod, not_and_or, Set.mem_setOf_eq, not_le]

theorem finrank_block {F : Type} [Field F] [Finite α] (s : Set α) (j : ℕ) : Module.finrank F (block F n s j) = s.ncard * (n - j) := by
  have : Fin.val '' {i : Fin n | j ≤ i} = (Finset.Ico j n : Set ℕ) := by
    ext k
    rw [Finset.mem_coe, Finset.mem_Ico]
    exact ⟨fun ⟨i, h, e⟩ => e ▸ ⟨h, i.2⟩, fun h => ⟨⟨k, h.2⟩, h.1, rfl⟩⟩
  rw [block_eq_span, Pi.dim_spanSubset, Set.ncard_prod, ← Set.ncard_image_of_injective _ Fin.val_injective, this,
    Set.ncard_coe_finset, Nat.card_Ico]

theorem length_eq_relLength_add {M : Type} [AddCommGroup M] [Module O M] (A B : Submodule O M) :
    Module.length O (M ⧸ B) = relLength A B + Module.length O (M ⧸ (A ⊔ B)) := by
  rw [sup_comm, ← (Submodule.quotientQuotientEquivQuotientSup B A).length_eq]
  exact Module.length_eq_add_of_exact _ _ (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)

theorem length_comap_ofCoeffs (high : orderSupportSubmodule O .univ n ≤ Y) :
    Module.length O ((α × Fin n → O) ⧸ Y.comap ofCoeffs) = Module.length O ((α → O[X]) ⧸ Y) := by
  rw [← (LinearMap.quotKerEquivOfSurjective _ (surjective_ofCoeffs high)).length_eq, LinearMap.ker_comp, Submodule.ker_mkQ]

end Coeffs

def Rate (j : ℝ → ℕ) (t : ℝ) : Prop := Tendsto (fun h => (j h : ℝ) / h) atTop (𝓝 t)

section Rate

variable {j k : ℝ → ℕ} {s t : ℝ}

theorem Rate.const (n : ℕ) : Rate (fun _ => n) 0 := tendsto_const_nhds.div_atTop tendsto_id

theorem Rate.add (hj : Rate j s) (hk : Rate k t) : Rate (fun h => j h + k h) (s + t) := by
  simpa only [Rate, Nat.cast_add, add_div] using Tendsto.add hj hk

theorem Rate.mul (hj : Rate j s) (c : ℕ) : Rate (fun h => c * j h) (c * s) := by
  simpa only [Rate, Nat.cast_mul, mul_div_assoc] using Tendsto.const_mul (c : ℝ) hj

theorem Rate.sub (hj : Rate j s) (hk : Rate k t) : Rate (fun h => j h - k h) (max (s - t) 0) := by
  refine ((Tendsto.sub hj hk).max tendsto_const_nhds).congr' ((eventually_gt_atTop 0).mono fun h pos => ?_)
  dsimp only
  rcases le_total (k h) (j h) with le | le
  · rw [Nat.cast_sub le, sub_div, max_eq_left (sub_nonneg.2 (by gcongr))]
  · rw [Nat.sub_eq_zero_of_le le, max_eq_right (sub_nonpos.2 (by gcongr))]; simp

theorem Rate.nonneg (hj : Rate j s) : 0 ≤ s := ge_of_tendsto hj ((eventually_gt_atTop 0).mono fun _ _ => by positivity)

theorem rate_floor (h : 0 ≤ t) : Rate (fun h => ⌊t * h⌋₊) t := tendsto_nat_floor_mul_div_atTop h

theorem rate_floor_max (t : ℝ) : Rate (fun h => ⌊t * h⌋₊) (max t 0) := by
  rcases le_total 0 t with le | le
  · rw [max_eq_left le]; exact rate_floor le
  · rw [max_eq_right le]
    exact Tendsto.congr' ((eventually_ge_atTop 0).mono fun h pos => by
      simp only [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg le pos)]) (Rate.const 0)

theorem rate_order (h : 0 ≤ t) : Rate (order t) t := by simpa only [add_zero] using (rate_floor h).add (.const 1)

theorem Rate.div (hj : Rate j s) (hk : Rate k t) (ne : t ≠ 0) : Tendsto (fun h => (j h / k h : ℝ)) atTop (𝓝 (s / t)) :=
  (Tendsto.div hj hk ne).congr' ((eventually_gt_atTop 0).mono fun _ pos => div_div_div_cancel_right₀ pos.ne' ..)

theorem order_mono (pos : 0 ≤ s) (le : s ≤ t) (h : ℝ) : order s h ≤ order t h := by
  refine Nat.succ_le_succ ?_
  rcases le_total 0 h with hh | hh
  · gcongr
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos pos hh)]; exact Nat.zero_le _

end Rate

variable {α β ι : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {Λ : DepthSpace} {G : Ground Λ} {F : Type} [Field F]
  [NumberField F] {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V) {𝔭 : HeightOneSpectrum (𝓞 F)} {R R' t d : ℝ}
  {j k : ℝ → ℕ}

variable (V 𝔭) in
theorem place_pos : 0 < V 𝔭 := (V.nonneg 𝔭).lt_of_ne' fun e => by
  have := V.size_eq 𝔭
  rw [e, size_zero] at this
  exact 𝔭.normalizedLogNorm_pos.ne this

variable (R j) in
def coordOf (s : Set α) : G.Sub := Φ.sub (α := Slots α R) (fun _ => default) fun h => block F _ s (j h)

theorem coord_def (s : Set α) : coord Φ R s t = coordOf Φ R (fun h => ⌊t * h⌋₊) s := rfl

theorem coordOf_anti (s : Set α) (le : ∀ᶠ h in atTop, k h ≤ j h) : coordOf Φ R j s ≤ coordOf Φ R k s :=
  Φ.sub_mono _ (.pi _) (.pi _) (le.mono fun _ le _ hx i hi => hx i (Or.imp_right (·.trans_le le) hi))

theorem val_coordOf (pos : 0 < R) (hj : Rate j t) (s : Set α) :
    val (coordOf Φ R j s) = s.ncard * max (R - t) 0 / (card α * R) := by
  refine Φ.val_sub_eq _ (U := fun h => block F _ s (j h)) (.pi _) ?_
  simp only [finrank_block, Slots, Fintype.card_prod, Fintype.card_fin]
  exact (((rate_order pos.le).sub hj).mul _).div ((rate_order pos.le).mul _) (by positivity)

theorem coordOf_eq (pos : 0 < R) (hj : Rate j t) (s : Set α) : coordOf Φ R j s = coord Φ R s t := by
  have hk := rate_floor hj.nonneg
  have both : Rate (fun h => j h - ⌊t * h⌋₊ + ⌊t * h⌋₊) t := by simpa using (hj.sub hk).add hk
  have key {k} (hk : Rate k t) (le : ∀ h, k h ≤ j h - ⌊t * h⌋₊ + ⌊t * h⌋₊) :=
    eq_of_le_of_val_le (coordOf_anti Φ (R := R) s (.of_forall le)) (by rw [val_coordOf Φ pos hk, val_coordOf Φ pos both])
  exact (key hj fun _ => by omega).symm.trans (key hk fun _ => by omega)

theorem isCoord (pos : 0 < R) : IsCoord R (coord (α := α) Φ R) where
  pos := pos
  antitone s _ _ le := coordOf_anti Φ s ((eventually_ge_atTop 0).mono fun _ _ => by gcongr)
  le_zero s _ := coordOf_anti Φ s (.of_forall fun _ => by simp)
  degGE s t := neg_zero (G := ℝ) ▸ (Φ.isLimit _).degGE (heightLE_pi _)
  iSup_eq s t := by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty =>
      rw [iSup_emptyset]
      exact (CompleteMetricLattice.eq_bot_of_val_nonpos (by rw [coord_def, val_coordOf Φ pos (rate_floor_max t)]; simp)).symm
    | @insert a s _ _ ih =>
      rw [iSup_insert, ih]
      refine ((Φ.isLimit _).sup (.pi _) (.pi _)).symm.trans (congrArg _ (funext fun h => ?_))
      change block F _ {a} _ ⊔ block F _ s _ = block F _ (insert a s) _
      simp only [block_eq_span, Pi.spanSubset, Set.insert_eq, Set.union_prod, Set.image_union, Submodule.span_union]
  top := eq_of_le_of_val_le le_top <| by
    rw [coord_def, val_coordOf Φ pos (rate_floor le_rfl)]; simp [pos.le, pos.ne']
  val_eq a t := by rw [coord_def, val_coordOf Φ pos (rate_floor_max t)]; simp

variable (𝔭 R) in
structure Fits (Y : ℝ → Submodule (𝓞 F) (α → (𝓞 F)[X])) : Prop where
  high : ∀ h, orderSupportSubmodule _ .univ (order R h) ≤ Y h
  exists_pow : ∃ j d, Rate j d ∧ ∀ h, 𝔭.asIdeal ^ j h • ⊤ ≤ Y h

variable {Y Z : ℝ → Submodule (𝓞 F) (α → (𝓞 F)[X])} {Y' : ℝ → Submodule (𝓞 F) (β → (𝓞 F)[X])}

theorem smul_top_le_comap {O M N : Type} [CommRing O] [AddCommGroup M] [Module O M] [AddCommGroup N] [Module O N] {I : Ideal O}
    {Y : Submodule O N} (le : I • ⊤ ≤ Y) (f : M →ₗ[O] N) : I • ⊤ ≤ Y.comap f :=
  (Submodule.smul_top_le_comap_smul_top I f).trans (Submodule.comap_mono le)

theorem fits_top : Fits 𝔭 R fun _ => (⊤ : Submodule (𝓞 F) (α → (𝓞 F)[X])) := ⟨fun _ => le_top, _, _, .const 0, fun _ => le_top⟩

theorem lat_top : lat (α := α) Φ 𝔭 R (fun _ => ⊤) = G.o := Φ.lat_top _

namespace Fits

theorem comap (hY : Fits 𝔭 R' Y') (φ : ℝ → (α → (𝓞 F)[X]) →ₗ[𝓞 F] β → (𝓞 F)[X])
    (high : ∀ h, orderSupportSubmodule _ .univ (order R h) ≤ (Y' h).comap (φ h)) : Fits 𝔭 R fun h => (Y' h).comap (φ h) :=
  have ⟨j, d, hj, le⟩ := hY.exists_pow
  ⟨high, j, d, hj, fun h => smul_top_le_comap (le h) _⟩

variable (hY : Fits 𝔭 R Y)
include hY

theorem bounded : Bounded 𝔭 (α := Slots α R) fun h => (Y h).comap ofCoeffs :=
  have ⟨_, _, hj, le⟩ := hY.exists_pow
  .of_tendsto hj (.of_forall fun h => smul_top_le_comap (le h) _)

theorem mono (le : ∀ h, Y h ≤ Z h) : Fits 𝔭 R Z :=
  have ⟨j, d, hj, above⟩ := hY.exists_pow
  ⟨fun h => (hY.high h).trans (le h), j, d, hj, fun h => (above h).trans (le h)⟩

theorem lat_mono (le : ∀ h, Y h ≤ Z h) : lat Φ 𝔭 R Y ≤ lat Φ 𝔭 R Z :=
  Φ.lat_mono _ hY.bounded (.of_forall fun h => Submodule.comap_mono (le h))

theorem lat_le_o : lat Φ 𝔭 R Y ≤ G.o := Φ.lat_le_o _ hY.bounded

theorem comap_smul (I : Ideal (𝓞 F)) (h : ℝ) :
    (I • Y h ⊔ orderSupportSubmodule _ .univ (order R h)).comap ofCoeffs = I • (Y h).comap (ofCoeffs (n := order R h)) := by
  rw [comap_ofCoeffs le_sup_right, comap_ofCoeffs (hY.high h), Submodule.map_sup, Submodule.map_smul'', map_coeffs_slab_eq_block, sup_eq_left]
  intro x hx
  rw [show x = 0 from funext fun i => mem_block.1 hx i (.inr i.2.2)]
  exact zero_mem _

theorem lat_smul (hj : Rate j d) :
    lat Φ 𝔭 R (fun h => 𝔭.asIdeal ^ j h • Y h ⊔ orderSupportSubmodule _ .univ (order R h)) = -(d • V 𝔭) +ᵥ lat Φ 𝔭 R Y := by
  simp only [lat, hY.comap_smul]
  exact Φ.lat_smul _ hY.bounded hj

theorem twist_le (hj : Rate j d) (le : ∀ h, 𝔭.asIdeal ^ j h • Y h ≤ Z h) : -(d • V 𝔭) +ᵥ lat Φ 𝔭 R Y ≤ lat Φ 𝔭 R Z :=
  (Φ.lat_smul _ hY.bounded hj).ge.trans <| Φ.lat_mono _ (hY.bounded.smul hj) <| .of_forall fun h =>
    (Submodule.smul_comap_le_comap_smul _ _ _).trans (Submodule.comap_mono (le h))

theorem exists_red : ∃ (d : ℝ) (_ : 0 < d) (h : 0 < d • V 𝔭) (Z : G.Red h), Z.lat = lat Φ 𝔭 R Y := by
  obtain ⟨j, d, hj, le⟩ := hY.exists_pow
  have pos : 0 < d + 1 := by linarith [hj.nonneg]
  have := (fits_top (R := R)).twist_le Φ (hj.add (rate_floor zero_le_one)) fun h =>
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right ..))).trans (le h)
  rw [lat_top] at this
  exact ⟨_, pos, Transfer.depth_smul_pos (place_pos V 𝔭) pos, ⟨_, this, hY.lat_le_o Φ⟩, rfl⟩

theorem lattice_slab_sup_eq_cut (pos : 0 < R) (hj : Rate j t) (s : Set α) :
    lat Φ 𝔭 R (fun h => orderSupportSubmodule _ s (j h) ⊔ Y h) = (coord Φ R s t).cut G.o (lat Φ 𝔭 R Y) := by
  obtain ⟨d, above, nonneg⟩ := (hY.bounded.eventually.and (eventually_ge_atTop 0)).exists
  have small (U : ∀ h, Submodule F (Slots α R h → F)) : Bounded 𝔭 fun h => Format.reduce 𝔭 ⌊d * h⌋₊ (U h) :=
    ⟨d, .of_forall fun _ => above_reduce⟩
  have ge : -(d • V 𝔭) +ᵥ G.o ≤ lat Φ 𝔭 R Y := by
    have := Φ.lat_mono (fun _ => default) (small ⊥) (above.mono fun _ le => (Formats.reduce_bot _).trans_le le)
    rwa [Φ.lat_reduce _ .bot nonneg, Φ.sub_bot, Sub.red_bot] at this
  rw [← sup_eq_right.2 ge, ← Sub.cut_sup, ← Sub.red, ← coordOf_eq Φ pos hj, coordOf,
    ← Φ.lat_reduce _ (U := fun h => block F _ s (j h)) (.pi _) nonneg, lat, lat, ← Φ.lat_sup _ (small _) hY.bounded]
  refine Φ.lat_congr _ (above.mono fun h le => ?_)
  have : points (block F (order R h) s (j h)) = block (𝓞 F) _ s (j h) := by ext; simp [mem_points, mem_block]
  rw [Pi.sup_apply, Format.reduce, sup_assoc, sup_eq_right.2 le, this, comap_ofCoeffs (hY.high h),
    comap_ofCoeffs (le_sup_of_le_right (hY.high h)), Submodule.map_sup, map_coeffs_slab_eq_block]

theorem lat_sup_of_relLength {C : ℕ} (small : ∀ h, relLength (Z h) (Y h) ≤ (C * order R h : ℕ)) :
    lat Φ 𝔭 R (fun h => Z h ⊔ Y h) = lat Φ 𝔭 R Y := by
  refine (Φ.lat_eq_of_colength_le _ hY.bounded (.of_forall fun _ => Submodule.comap_mono le_sup_right) (Rate.const C)
    (.of_forall fun h => ?_)).symm
  obtain ⟨j, _, _, le⟩ := hY.exists_pow
  have := (length_eq_relLength_add (Z h) (Y h)).trans_le (add_le_add (small h) le_rfl)
  rw [← length_comap_ofCoeffs (hY.high h), ← length_comap_ofCoeffs (le_sup_of_le_right (hY.high h)),
    Above.length_eq (smul_top_le_comap (le h) _), Above.length_eq (smul_top_le_comap (le_sup_of_le_right (le h)) _),
    ← Nat.cast_add, Nat.cast_le, add_comm] at this
  refine this.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.le_mul_of_pos_left _ Fintype.card_pos

end Fits

theorem coker_comap (pos : 0 < R) (pos' : 0 < R') (hY' : Fits 𝔭 R' Y') (φ : ℝ → (α → (𝓞 F)[X]) →ₗ[𝓞 F] β → (𝓞 F)[X])
    (high : ∀ h, orderSupportSubmodule _ .univ (order R h) ≤ (Y' h).comap (φ h)) (σ : α → ι) (σ' : β → ι) (hk : Rate k t)
    (flags : ∀ g (j : ℝ → ℕ), lat Φ 𝔭 R' (fun h => (orderSupportSubmodule _ (σ ⁻¹' {g}) (j h)).map (φ h) ⊔ Y' h) =
      lat Φ 𝔭 R' fun h => orderSupportSubmodule _ (σ' ⁻¹' {g}) (j h + k h) ⊔ Y' h) {y : ι → RealFiltration G.Sub} (hy : ∀ g, y g ≤ const 0) :
    coker (lat Φ 𝔭 R' Y') (marked (coord Φ R') fun b => (y (σ' b)).translate (-t)) =
      card α * R / (card β * R') * coker (lat Φ 𝔭 R fun h => (Y' h).comap (φ h)) (marked (coord Φ R) fun a => y (σ a)) +
        coker (lat Φ 𝔭 R' Y') (marked (coord (α := β) Φ R') fun _ => const (-t)) := by
  have hY := hY'.comap φ high
  have sim := Φ.similar (α := Slots α R) (β := Slots β R') (𝔭 := 𝔭) (θ := card α * R / (card β * R')) (fun _ => default) (fun _ => default)
    (fun h => ((Y' h).mkQ ∘ₗ φ h) ∘ₗ ofCoeffs) (fun h => (Y' h).mkQ ∘ₗ ofCoeffs)
    (by simpa only [LinearMap.ker_comp, Submodule.ker_mkQ] using hY.bounded)
    (by simpa only [LinearMap.ker_comp, Submodule.ker_mkQ] using hY'.bounded) (by positivity)
    (by simpa only [Slots, Fintype.card_prod, Fintype.card_fin] using
      ((rate_order pos.le).mul (card α)).div ((rate_order pos'.le).mul (card β)) (by positivity))
    (fun (j : ι × ℝ≥0) h => (orderSupportSubmodule _ (σ ⁻¹' {j.1}) ⌊j.2 * h⌋₊).map ((Y' h).mkQ ∘ₗ φ h))
    (fun j h => Submodule.map_le_iff_le_comap.2 fun f _ => ⟨coeffs _ f, (Submodule.Quotient.eq _).2 <| by
      rw [← map_sub]; exact high h (ofCoeffs_sub_mem _ f)⟩)
    fun j h x _ => surjective_ofCoeffs (hY'.high h) x
  obtain ⟨_, _, _, Z, hZ⟩ := hY.exists_red Φ
  obtain ⟨_, _, _, Z', hZ'⟩ := hY'.exists_red Φ
  rw [← hZ, ← hZ']
  refine (isCoord Φ pos).coker_of_similar (isCoord Φ pos') Z Z' σ σ' ?_ hy
  rw [hZ, hZ']
  simp only [LinearMap.ker_comp, Submodule.ker_mkQ] at sim
  refine (show ∀ {θ A A'} {U U₁ U' U₁' : ι × ℝ≥0 → G.Lat}, Format.Similar θ A U A' U' → (∀ j, U j = U₁ j) → (∀ j, U' j = U₁' j) →
    Format.Similar θ A U₁ A' U₁' from fun h e e' => funext e ▸ funext e' ▸ h) sim (fun j => ?_) fun j => ?_
  · rw [← hY.lattice_slab_sup_eq_cut Φ pos (rate_floor j.2.coe_nonneg)]
    refine Φ.lat_congr _ (.of_forall fun h => ?_)
    rw [Submodule.comap_comp, Submodule.comap_map_eq, LinearMap.ker_comp, Submodule.ker_mkQ]
  · rw [← hY'.lattice_slab_sup_eq_cut Φ pos' ((rate_floor j.2.coe_nonneg).add hk), ← flags]
    refine Φ.lat_congr _ (.of_forall fun h => ?_)
    rw [Submodule.comap_comp, Submodule.map_comp, Submodule.comap_map_eq, Submodule.ker_mkQ]

end FontaineMazurTheory.DeRham.Jet
