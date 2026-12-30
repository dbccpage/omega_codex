import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Shear
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.FinitePairs

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 Matrix RankTwoForms.Planes
open Far hiding res
open FormsAsCovers.Blur.Contact (Low mirror)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {p : Nat.Primes} {ε s : ℝ}

section
variable (𝕜 : Residue (matrices L) p) {g : GL (Fin n) 𝔸} {α β : Fin n → ℤ}

theorem farModel_basis (γ : GL (Fin n) ℤ) : 𝕜.farModel (g * ratGL (intGL γ)) (α ᵥ* γ.1) s = 𝕜.farModel g α s := by
  funext w l
  let e := (GeneralLinearGroup.toLin (intGL γ)).toLinearEquiv.toEquiv
  have a t : address (g * ratGL (intGL γ)) t = address g (e t) := address_mul_rat ..
  have b t : res p (α ᵥ* γ.1) t = res p α (e t) := congrArg Rat.cast (.trans (by congr 1; ext; simp [vecMul, dotProduct, intGL]) (dotProduct_mulVec _ (intGL γ).1 t).symm)
  rw [Residue.farModel, Residue.farModel, show density (g * ratGL (intGL γ)) = density g by simp [density]]
  exact Acts.model_eq_of_equation _ fun i => prod_equiv e (by simp [a]) fun t _ => by rw [a, b]

theorem alike_smul (z : 0 < s) {u : ZMod p} (ne : u ≠ 0) (h : ∀ i, (β i : ZMod p) = u * α i) (w) {S : Finset (Cond n)} (low : ∀ l : S, Low p g l) :
    Alike (fun l : S => 𝕜.farModel g α s w l) fun l => 𝕜.farModel g β s w l := by
  have z := mul_pos w.2 (mul_pos z (density_pos g))
  have pos := z.trans_eq (𝕜.frames.scale_width z).symm
  obtain ⟨f, i, -, e⟩ := (𝕜.frames.frame _).exists_affine pos ne 0
  convert Alike.image i _ using 2 with l
  rw [Residue.farModel, Residue.farModel, Ordinary.Frame.model_eq_residueOrderPolys _ pos (a := res p α) (s := fun t => (res p α t).val) (by simp [Residue.Has]),
    Ordinary.Frame.model_eq_residueOrderPolys _ pos (a := res p β) (by simp [Residue.Has]), e]
  exact congrArg _ (funext fun j => sum_congr (filter_congr fun x m => by simp [res_eq (low l x m), h, dotProduct, mul_assoc, ← mul_sum, ne]) fun _ _ => rfl)

variable (L) in
theorem eventually_dist_label (w : Pos) (l : Cond n) (pos : 0 < ε) : ∀ᶠ q in 𝓝 1 ×ˢ recedingFilter n, ∀ g', q.1 = q.2 * g'⁻¹ → density q.2 = density g' →
    ∀ (p) (𝕜 : Residue (matrices L) p) α s, dist (𝕜.farModel q.2 α s w l) (𝕜.farModel g' α s w l) ≤ ε := by
  classical
  refine (eventually_degree_move l.1 (mul_pos pos w.2)).mono ?_
  rintro ⟨k, g⟩ d g' (rfl : k = g * _) (same : density g = _) p 𝕜 α s
  have one : density (g * g'⁻¹) = 1 := by rw [density_mul, same, ← density_mul]; simp [density]
  have e t : |density (g * g'⁻¹) • l.1.move (g * g'⁻¹) - l.1| (address g t) = |l.1 (address g t) - l.1 (address g' t)| := by
    rw [one, one_smul, ContinuousProfile.abs_apply, CompactlySupportedContinuousMap.sub_apply, ContinuousProfile.move_apply, ← address_mul, abs_sub_comm]; simp
  dsimp only at d ⊢
  rw [degree_eq (S := vectors g l.1 ∪ vectors g' l.1) fun t => by rw [e]; contrapose; simp +contextual] at d
  simp only [e, abs_nonneg, max_eq_left] at d
  rw [𝕜.farModel_eq g α s w (subset_union_left (s₂ := vectors g' l.1)), 𝕜.farModel_eq g' α s w (subset_union_right (s₁ := vectors g l.1)), ← same]
  refine (Acts.dist_model_le _ (fun _ _ => .nat _) ..).trans ?_
  simp only [sub_self, abs_zero, zero_add, ← sub_div, abs_div, ← sum_div, abs_of_pos (mul_pos w.2 (density_pos g))]
  rwa [mul_comm, ← div_div, div_le_iff₀ w.2]

variable (n) in
structure Centre extends FarPoint n where
  linear : toFarPoint.IsLinear
  integral : finiteGL g ∈ integralGL _
  int (i) : IsIntegral ℤ (α i)
  red : Fin n → ZMod p
  has (i) : 𝕜.Has (α i) (red i)
  scale : ℝ
  pos : 0 < scale

end

variable {I : Type} {𝒰 : Ultrafilter I} {p : I → Nat.Primes} {𝕜 : ∀ i, Residue (matrices L) (p i)}

instance instHasLimUnitFarModel (g : I → GL (Fin n) 𝔸) (α : I → _) (s : I → ℝ) (w l) : HasLim fun i => (𝕜 i).farModel (g i) (α i) (s i) w l :=
  .of_on (Residue.exists_frames _).choose_spec.1 fun _ => Residue.on_farModel ..

instance instHasLimUnitPointModel (x : I → FarPoint n) (s : I → ℝ) (w l) : HasLim fun i => (𝕜 i).pointModel (x i) (s i) w l :=
  .of_on (levels (matrices L)).finite.countable fun i => ((𝕜 i).point.toPPoint ⊤).on trivial (on_ultralimit (.of_forall fun _ => (levels _).on_model))

omit [HasField n] in
theorem eventually_low (t : Tendsto p 𝒰 cofinite) {g : I → GL (Fin n) 𝔸} (int : ∀ i, finiteGL (g i) ∈ integralGL _) (l : Cond n) : ∀ᶠ i in 𝒰, Low (p i) (g i) l :=
  (t.eventually (eventually_isLow_of_compact l.1.hasCompactSupport)).mono fun i h t k => h _ t (int i) (subset_tsupport _ (mem_vectors.1 k))

variable (𝒰 𝕜) in
abbrev limFar (g : I → GL (Fin n) 𝔸) (α : I → Fin n → ℤ) (s : I → ℝ) : FarModel (FieldUltraproduct 𝒰 fun i => (𝕜 i).k) n :=
  fun w l => ulim 𝒰 fun i => (𝕜 i).farModel (g i) (α i) (s i) w l

theorem alike_of_near (t : Tendsto p 𝒰 cofinite) {g g' : I → GL (Fin n) 𝔸} (int : ∀ i, finiteGL (g i) ∈ integralGL _) (far : Tendsto g 𝒰 (recedingFilter n))
    (near : Tendsto (fun i => g i * (g' i)⁻¹) 𝒰 (𝓝 1)) (same : ∀ i, density (g i) = density (g' i)) {α β : I → Fin n → ℤ}
    (h : ∀ i, ∃ u ≠ 0, ∀ j, (β i j : ZMod (p i)) = u * α i j) {s : I → ℝ} (z : ∀ i, 0 < s i) (w) : Alike (limFar 𝒰 𝕜 g α s w) (limFar 𝒰 𝕜 g' β s w) := by
  suffices h : ∀ S : Finset (Cond n), ∀ ε > 0, ∀ᶠ i in 𝒰, Akin (0 + ε) (fun l : S => (𝕜 i).farModel (g i) (α i) (s i) w l) fun l => (𝕜 i).farModel (g' i) (β i) (s i) w l from
    ⟨.of_finset fun s ε p => Mirror.below_ultralimit ((h s ε p).mono fun _ => Akin.le), .of_finset fun s ε p => Mirror.below_ultralimit ((h s ε p).mono fun _ => Akin.ge)⟩
  intro S ε pos
  filter_upwards [eventually_all.2 fun l : S => eventually_low t int l, (near.prodMk far).eventually (eventually_all.2 fun l : S => eventually_dist_label L w l.1 pos)]
    with i low near
  obtain ⟨u, ne, e⟩ := h i
  exact (alike_smul _ (z i) ne e w low).akin.trans (.of_dist fun l => near l _ rfl (same i) ..)

variable (𝒰) in
structure Good (x : ∀ i, Centre n (𝕜 i)) : Prop where
  large : Tendsto p 𝒰 cofinite
  far : Tendsto (fun i => (x i).g) 𝒰 (recedingFilter n)
  inj {K} : IsCompact K → ∀ᶠ i in 𝒰, Set.InjOn (res (p i) (integerLift (x i).red)) (address (x i).g ⁻¹' K)
  le (t : FarTest L n) {ε} : 0 < ε → ∀ᶠ i in 𝒰, t.value (𝕜 i).neutral ((𝕜 i).farModel (x i).g (integerLift (x i).red) (x i).scale) ≤ genericCount (matrices L) t + ε

theorem eventually_le_count {x : I → FarPoint n} (far : Tendsto (fun i => (x i).g) 𝒰 (recedingFilter n)) (h : ∀ i, (x i).IsLinear) (t : FarTest L n) (z : 0 < ε) :
    ∀ᶠ i in 𝒰, genericCount (matrices L) t ≤ (x i).count (matrices L) t + ε :=
  (((tendsto_leastCount (matrices L) t).comp (tendsto_stableRecedingFilter.2 ⟨far, .of_forall fun i => (h i).stable⟩)).eventually_const_le (sub_lt_self _ z)).mono fun i l =>
    sub_le_iff_le_add.1 (l.trans ((x i).leastCount_le _ _ (h i).mem))

namespace Good
variable {x y : ∀ i, Centre n (𝕜 i)} (h : Good 𝒰 x)
include h

theorem alike (w) : Alike (limFar 𝒰 𝕜 (x · |>.g) (fun i => integerLift (x i).red) (x · |>.scale) w) fun l => ulim 𝒰 fun i => (𝕜 i).pointModel (x i).1 (x i).scale w l := by
  suffices h : ∀ S : Finset (Cond n), ∀ ε > 0, ∀ᶠ i in 𝒰,
      Akin (0 + ε) (fun l : S => (𝕜 i).farModel (x i).g (integerLift (x i).red) (x i).scale w l) fun l => (𝕜 i).pointModel (x i).1 (x i).scale w l from
    ⟨.of_finset fun s ε p => Mirror.below_ultralimit ((h s ε p).mono fun _ => Akin.le), .of_finset fun s ε p => Mirror.below_ultralimit ((h s ε p).mono fun _ => Akin.ge)⟩
  intro S ε pos
  filter_upwards [eventually_all.2 fun l : S => eventually_low h.large (x · |>.integral) l] with i low
  have z := mul_pos (x i).pos (mul_pos w.2 (density_pos (x i).g))
  have e (k : ℕ) : ((x i).model (matrices L)).scale ((p i : ℕ) ^ k * (x i).scale).log w =
      (x i).frame ((levels (matrices L)).frame ((p i : ℕ) ^ k * ((x i).scale * (w * density (x i).g)))).toActs w := by
    rw [FarPoint.model_scale, Real.exp_log (mul_pos (pow_pos (Nat.cast_pos.2 (p i).2.pos) _) (x i).pos), mul_assoc]
  simp only [Residue.pointModel, e, FarPoint.frame, Residue.farModel]
  exact ((𝕜 i).alike_lim _ _ z (by rw [mul_left_comm, Ordinary.Levels.scale_width _ z]) _ _ _ fun s t k => ⟨(𝕜 i).norm_natCast_le _,
    has_site (by simpa using (x i).has) (low s t k)⟩).akin.mono (by positivity)

theorem isGeneric : IsGeneric (matrices L) (.ulim 𝒰 fun i => (𝕜 i).neutral) fun w l => ulim 𝒰 fun i => (𝕜 i).pointModel (x i).1 (x i).scale w l := fun t => by
  refine le_antisymm (le_of_forall_pos_le_add fun ε z => ?_) (le_of_forall_pos_le_add fun ε z => ge_of_tendsto ((Contact.tendsto_value ..).add_const ε) ?_)
  · exact (SameCounts.of_alike _ h.alike t).trans_le (le_of_tendsto (Contact.tendsto_value ..) (h.le t z))
  · exact (eventually_le_count h.far (x · |>.linear) t z).mono fun i l => l.trans (by gcongr; exact (𝕜 i).count_le_pointModel ..)

theorem emb_act [NeZero n] (k : Good 𝒰 y) {label : I → _} {c : ∀ i, Crossing n (p i)} (link : ∀ i, Link (y i).g (x i).g (y i).red (x i).red (label i) (c i))
    (lifts : ∀ i, ∃ z, (𝕜 i).Lifts (c i).g (c i).α z) (apart : ∀ B, ∀ᶠ i in 𝒰, (c i).Apart B ∧ (c i).swap.Apart B)
    (scale : ∀ i, (y i).scale * density (c i).g = (x i).scale) {l} (lin : l ∈ linearGL n) (det : absDet l = 1) (t : Tendsto label 𝒰 (𝓝 l))
    {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) : k.isGeneric.emb (Sht.act _ l X) = h.isGeneric.emb (mirror L n X) := by
  let C : Crossings (matrices L) n := ⟨I, 𝒰, p, 𝕜, c, (y · |>.scale), (y · |>.pos), apart⟩
  choose γ agree u ne dir using (link · |>.first)
  have first w : Alike (limFar 𝒰 𝕜 (c · |>.g) (c · |>.α) (y · |>.scale) w) (FarModel.act l (fun w l => ulim 𝒰 fun i => (𝕜 i).pointModel (y i).1 (y i).scale w l) w) := by
    have := alike_of_near (𝕜 := 𝕜) h.large (c · |>.integral_g) C.tendsto_g (g' := fun i => l⁻¹ * (y i).g * ratGL (intGL (γ i)))
      (by simpa [mul_assoc] using (tendsto_of_agree h.large agree).mul (t.inv.mul_const l))
      (fun i => by rw [(agree i).density_eq]; simp [density, det, (link i).det]) (α := (c · |>.α)) (β := fun i => integerLift (y i).red ᵥ* (γ i).1)
      (fun i => ⟨u i, ne i, fun j => by have := dir i (Pi.single j 1); rw [dotProduct_single_one] at this; simpa [vecMul, dotProduct] using this⟩) (y · |>.pos) w
    refine Alike.trans ?_ ((k.alike _).comp (Cond.move l))
    unfold limFar at this
    simp only [farModel_basis, ← Residue.farModel_act] at this; exact this
  have second w : Alike (limFar 𝒰 𝕜 (fun i => twist n * (c i).h) (c · |>.π) (fun i => (y i).scale * density (c i).g) w)
      fun l => ulim 𝒰 fun i => (𝕜 i).pointModel (x i).1 (x i).scale w l := by
    simp only [scale]
    exact (alike_of_near h.large (link · |>.second.1) ((tendsto_mul_recedingFilter _).comp C.tendsto_h) (tendsto_of_agree h.large (link · |>.second))
      (link · |>.second.density_eq) (fun i => ⟨1, one_ne_zero, by simp [← (link i).dir]⟩) (x · |>.pos) w).trans (h.alike w)
  let m : Grand.Mirror (matrices L) n := ⟨C, fun i => ⟨lifts i, (x i).1, (x i).linear, (link i).second, by simpa [← (link i).dir] using (x i).has⟩,
    fun t => (k.isGeneric.act lin).of_alike (first · |>.symm) t ▸ Contact.tendsto_value .., fun t => h.isGeneric.of_alike (second · |>.symm) t ▸ Contact.tendsto_value ..⟩
  rw [k.isGeneric.emb_act X lin]
  refine (m.isGeneric.emb_alike X _ first).symm.trans (.trans ?_ (m.symm.isGeneric.emb_alike _ _ second))
  rw [← m.emb_apply, Contact.mirror_eq, Contact.mirror_mirror]

end Good
end FormsAsCovers.Blur.Gauss
