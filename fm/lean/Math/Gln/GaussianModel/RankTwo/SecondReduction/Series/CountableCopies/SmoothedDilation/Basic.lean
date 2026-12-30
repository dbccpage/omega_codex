import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.DiagonalBlocks
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.CommonUnit
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Staircase
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Dilation
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.FrameAction

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Gauss Function ValuedField Orbits Cells
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] Acts.op

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {κ : Type} [Finite κ] {e : τ → ℕ → ℕ} {k : ℕ} {s : ℝ}

section
variable {L : Lin} {𝒜 : Acts Q R L} {ℬ : Acts Q' R L} {𝒥 : Acts (Q.mul Q') R L} {t : τ → Qbar}

def projRel (X Y : L.Sub Unit) : L.Sub (Unit ⊕ Unit) := X.comap .snd ⊓ Y.comap (.fst - .snd)

@[simp] theorem rel_projRel {X Y : L.Sub Unit} {x y} : (projRel X Y).Rel x y ↔ y ∈ X ∧ x - y ∈ Y := by simp [projRel, Lin.Sub.Rel]

theorem rel_fraction {a b : L.Map Unit κ} {J x y} : (fraction a b J).Rel x y ↔ a x - b y ∈ J := by simp [fraction, Lin.Sub.Rel, sub_eq_add_neg]

variable (κ 𝒜 𝒥 e) in
inductive Basic (X : ∀ (κ : Type) [Finite κ], ℝ → L.Sub κ) (f : L.Map Unit Unit) : Prop
  | slide {a b} : a ∈ [e, 0] → b ∈ [e, 0] → f.graph = fraction (slide κ 𝒥 a) (slide κ 𝒥 b) (X κ 1) → Basic X f
  | cut (s : ℚ) : 0 ≤ (s : ℝ) → f.graph = projRel (𝒜.polys Unit s) (X Unit s) → Basic X f

theorem exists_unit {f : L.Map κ κ} (h : Bijective f) : ∃ u : (L.Map κ κ)ˣ, u.1 = f := ⟨⟨f, f.inv h, by ext; simp, by ext; simp⟩, rfl⟩

theorem bijective_unit (u : (L.Map κ κ)ˣ) : Bijective u.1 :=
  bijective_iff_has_inverse.2 ⟨u⁻¹.1, DFunLike.congr_fun u.inv_mul, DFunLike.congr_fun u.mul_inv⟩

variable [PolyClosed R] [Q.Linear] [Ranked L]

theorem deep_anti : Antitone (𝒜.deep Unit) := fun s u l x n => mem_ker.2 (by rw [← min_eq_left l, ← 𝒜.cut_cut, mem_ker.1 n, map_zero])

theorem deep_zero : 𝒜.deep Unit 0 = ⊤ := top_unique fun x _ => mem_ker.2 (by simpa using 𝒜.jet_mem_polys .zero 0 x)

theorem deep_one : 𝒜.deep Unit 1 = ⊥ := bot_unique fun x n => (𝒜.mem_polys.1 ((𝒜.polys_eq_top (v := 1) (by simp)).ge (x := x) trivial)).symm.trans (mem_ker.1 n)

theorem affine_jetAt (x) : 𝒜.affine Unit 1 (-1) (jetAt Unit 𝒜 x) = x := by
  simp [jetAt_unit, 𝒜.affine_affine .one Powers.one.neg .one .one]

theorem bijective_jetAt : Bijective (jetAt Unit 𝒜) :=
  have i := LeftInverse.injective (affine_jetAt (𝒜 := 𝒜)); ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩

theorem rel_kernel [Nonempty κ] {a b : L.Map Unit κ} {G : L.Map κ κ} {x y} :
    (fraction a b (G.preimage (kernelAt κ 𝒜 (fun _ => 1) 1))).Rel x y ↔ jetAt κ 𝒜 (G (a x)) = jetAt κ 𝒜 (G (b y)) := by
  rw [rel_fraction, ← ker_jetAt]; simp [sub_eq_zero]

theorem rel_cut {G : L.Map Unit Unit} (b : Injective G) (z : 0 ≤ s) (l : ∀ x ∈ 𝒜.polys Unit s, G x ∈ 𝒜.polys Unit s) {x y} :
    (projRel (𝒜.polys Unit s) (G.preimage (kernelAt Unit 𝒜 (fun _ => 1) s))).Rel x y ↔ 𝒜.cut Unit s (jetAt Unit 𝒜 (G x)) = jetAt Unit 𝒜 (G y) := by
  have p : 𝒜.polys Unit s = (jetAt Unit 𝒜 * G).preimage (𝒜.polys Unit s) := eq_of_le_of_rk_le
    (fun x m => by simpa [jetAt_unit] using 𝒜.affine_mem_polys .one .one z (l x m))
    (rk_preimage_eq (g := jetAt Unit 𝒜 * G) (bijective_jetAt.comp ⟨b, (Lin.Map.injective_iff_surjective _ rfl).1 b⟩) _).le
  rw [rel_projRel, p]
  simp only [Lin.Map.mem_preimage, mem_kernelAt z, 𝒜.jet_eq .one, ← jetAt_unit, map_sub, sub_eq_zero, Acts.mem_polys, Lin.Map.mul_apply]
  exact ⟨fun h => h.2.trans h.1, fun h => by simp [← h, Acts.cut_cut]⟩

variable [Q'.Linear] [Nonempty κ] (j : Kron 𝒜 ℬ 𝒥) (f : Fits Q Q' κ e)
include j f

omit [Nonempty κ] in
theorem Fits.exists_thin (p : 0 < k) : ∃ g, IsPolys R g ∧ times 𝒥 g * times 𝒥 (fun i l => (.X + 1) ^ e i l) = 1 ∧
    part (fun j => 𝒜.cut Unit (j / k)) k (times 𝒥 g) * thin 𝒥 e k = 1 := (f.exists_inverse R).imp fun g ⟨a, d⟩ => ⟨a, times_inverse j f a d, by
  rw [← f.part_times j, part_mul (fun _ _ => by ext1; simp [Acts.cut_cut, min_div_div_right]) (fun _ => cut_times j a _) (fun _ => cut_times j f.stretch _)
    (times_inverse j f a d)]
  ext1 x
  have z : 𝒜.cut Unit 0 x = 0 := by simpa using 𝒜.jet_mem_polys .zero 0 x
  simpa [p.ne', z] using 𝒜.mem_polys.1 ((𝒜.polys_eq_top (v := 1) (by simp)).ge (x := x) trivial)⟩

omit [PolyClosed R] [Q.Linear] [Q'.Linear] [Nonempty κ] j f in
theorem exists_unit_of_mul {a b : L.Map κ κ} (h : b * a = 1) : ∃ u : (L.Map κ κ)ˣ, u.1 = a ∧ u⁻¹.1 = b :=
  have i : Injective a := LeftInverse.injective (g := b) (DFunLike.congr_fun h)
  (exists_unit ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩).imp fun _ e => ⟨e, Units.inv_eq_of_mul_eq_one_left (e ▸ h)⟩

theorem Fits.mem_units (m : t ∈ integralFunctions₂ R) (b : ∀ (κ : Type) [Finite κ], Bijective (dilate κ 𝒜 t)) (p : 0 < k) {h δ w : (L.Map Unit Unit)ˣ}
    (eh : h.1 = jetAt Unit 𝒜 * dilate Unit 𝒜 t) (eδ : δ.1 = weight ℬ fun i l => t i ^ e i l) (ew : w.1 = thin 𝒥 e k)
    (c : ∀ s, Commute δ.1 (h⁻¹.1 * 𝒜.cut Unit s * h)) {S : Subring (L.Map Unit Unit)}
    (l : ∀ f, Basic κ e 𝒜 𝒥 (fun κ _ => kernelAt κ 𝒜 t) f → f ∈ S) : h⁻¹ * w * (h * δ) ∈ S.units := by
  have ker (κ : Type) [Finite κ] (s) : kernelAt κ 𝒜 t s = (dilate κ 𝒜 t).preimage (kernelAt κ 𝒜 (fun _ => 1) s) := by
    simpa using (preimage_dilate (b := fun _ => 1) m (one_mem _) (b κ)).symm
  have cut (n : ℕ) : h⁻¹.1 * 𝒜.cut Unit (n / k) * h ∈ S := l _ <| .cut (n / k) (by positivity) <| Lin.Sub.rel_ext fun x y => by
    have z : (0 : ℝ) ≤ n / k := by positivity
    push_cast
    rw [ker, rel_cut (b _).1 z fun _ => 𝒜.oper_mem_of_le (isOper_dilate m) (fun i p => by simpa using Acts.degree_affine_le (t i) 0 p) z,
      Lin.Map.rel_graph, ← (bijective_unit h).1.eq_iff, ← Lin.Map.mul_apply, mul_assoc, Units.mul_inv_cancel_left, eh]; rfl
  have cut' (n : ℕ) : (h * δ)⁻¹.1 * 𝒜.cut Unit (n / k) * (h * δ).1 ∈ S := by
    convert cut n using 1
    simpa [mul_assoc] using congrArg (δ⁻¹.1 * ·) (c (n / k)).symm.eq
  obtain ⟨g, -, i, i'⟩ := f.exists_thin j p
  obtain ⟨v, ev, ev'⟩ := exists_unit_of_mul i
  have one (x) : jetAt κ 𝒜 (dilate κ 𝒜 t (slide κ 𝒥 e x)) = (v * (h * δ)).1 x := by simp [f.dilate_slide j m, f.jetAt_slide j, ev, eh, eδ]
  have zero (x) : jetAt κ 𝒜 (dilate κ 𝒜 t (slide κ 𝒥 0 x)) = h.1 x := by simp [f.zero.dilate_slide j m, f.zero.jetAt_slide j, times_one j, eh]
  have frac {a b} {u v : (L.Map Unit Unit)ˣ} (x : ∀ x, jetAt κ 𝒜 (dilate κ 𝒜 t (slide κ 𝒥 a x)) = u.1 x)
      (y : ∀ x, jetAt κ 𝒜 (dilate κ 𝒜 t (slide κ 𝒥 b x)) = v.1 x) (m : a ∈ [e, 0] ∧ b ∈ [e, 0]) : v⁻¹.1 * u ∈ S :=
    l _ <| .slide m.1 m.2 <| Lin.Sub.rel_ext fun _ _ => by
      rw [ker, rel_kernel, x, y, Lin.Map.rel_graph, ← (bijective_unit v).1.eq_iff, ← Lin.Map.mul_apply, Units.mul_inv_cancel_left]
  refine Submonoid.mem_units_of_val_mem_inv_val_mem _ ?_ ?_
  · simpa [ew, ← f.part_times j, ev] using part_mem (k := k) (w := v.1) h (h * δ) (fun n => ⟨cut n, cut' n⟩) (by simpa [mul_assoc] using frac one zero (by simp))
  · simpa [Units.inv_eq_of_mul_eq_one_left (ew ▸ i'), ev', mul_assoc] using
      part_mem (k := k) (w := v⁻¹.1) (h * δ) h (fun n => ⟨cut' n, cut n⟩) (by simpa [mul_assoc] using frac zero one (by simp))

end

variable {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} {S T : Set Site}

omit [ValuedField K] in
theorem commute_of_on {f g : K.Map Unit Unit} (a : (On S).HasMap f) (b : (On T).HasMap g) (d : Disjoint S T) : Commute f g := by
  simpa using commute_each a (On.mono b d.subset_compl_left)

variable [PolyClosed R] [Q.Linear] (t : Frames.Uniformiser 𝒜)

theorem bijective_dilate (κ : Type) [Finite κ] : Bijective (dilate κ 𝒜.toActs t.val) := bijective_of_act t.ball_le_lattice

def Stairs (C : ℝ → K.Sub Unit) (M : K.Mod Unit) : Prop := ∀ t : ℚ, sub (C t) ⊓ ball t ≤ M ∧ M ≤ sub (C t) ⊔ ball t

theorem act_staircase {M} (h : Stairs (fun s => 𝒜.deep Unit (1 - s)) M) : (t.dilate Unit).act M = ball 1 := by
  have b : Bijective (t.dilate Unit) := bijective_dilate t _
  have mem {s x} : x ∈ 𝒜.deep Unit s ↔ 𝒜.cut Unit s x = 0 := mem_ker
  have m : Antitone (𝒜.deep Unit) := deep_anti
  have top : 𝒜.deep Unit 0 = ⊤ := deep_zero
  have bot : 𝒜.deep Unit 1 = ⊥ := deep_one
  have le {M N} (h : Stairs (fun s => 𝒜.deep Unit (1 - s)) M) (k : Stairs (fun s => 𝒜.deep Unit (1 - s)) N) : M ≤ N :=
    staircase_le (C := fun s => 𝒜.deep Unit (1 - s)) (fun _ _ l => m (by gcongr)) (by simpa) (by simpa) (h · |>.2) (k · |>.1)
  suffices k : IsStaircase (fun s => 𝒜.deep Unit (1 - s)) ((t.dilate Unit).submodulePreimage (ball 1)) by
    have := act_inf_preact (t.dilate Unit) (sub ⊤) (ball 1)
    rw [act_sub, show (t.dilate Unit).image ⊤ = ⊤ from t.range_dilate] at this
    simpa [(le h (k ·)).antisymm (le (k ·) h)] using this
  have upper {a : ℝ} (z : 0 ≤ a) (l : a ≤ 1) : (t.dilate Unit).submodulePreimage (ball 1) ≤ sub (𝒜.deep Unit a) ⊔ ball (1 - a) := by
    have c : t.dilate Unit * 𝒜.cut Unit a = 𝒜.cut Unit a * t.dilate Unit := Lin.Map.ext fun x => by
      rw [𝒜.cut_eq]
      refine (𝒜.oper_rem_X_pow t.isOper _ x).trans (.trans (𝒜.oper_ext fun _ _ => ?_)
        (𝒜.oper_oper (.cut _) t.isOper (fun i p => by simpa using Acts.degree_affine_le (t.val i) 0 p) x).symm)
      ext; simp [coeff_modByMonic_X_pow]
    have k : (𝒜.cut Unit a).act ((t.dilate Unit).submodulePreimage (ball 1)) ≤ ball (1 - a) := by
      rw [← act_le_act_iff b.1, act_ball _ (1 - a)]
      refine le_trans ?_ ((twist (1 - a)).mono (t.twist_polys_le z (by simpa)))
      suffices _ ≤ sub (𝒜.polys Unit a) ∧ _ ≤ ball 1 by simpa [lat] using this
      rw [← act_mul, c, act_mul]
      exact ⟨(act_mono _ (show _ ≤ sub ⊤ by simp)).trans (act_sub ..).le, Frames.act_oper_le (.jet .zero _) (act_le_iff.2 le_rfl)⟩
    have z : (1 - 𝒜.cut Unit a).act ((t.dilate Unit).submodulePreimage (ball 1)) ≤ sub (𝒜.deep Unit a) :=
      (act_mono _ (show _ ≤ sub ⊤ by simp)).trans ((act_sub ..).trans_le (sub.mono (Lin.Map.image_le_iff.2 fun x _ => by simp [mem, Acts.cut_cut])))
    simpa using (act_add_le ..).trans (sup_le_sup z k)
  refine fun s => ⟨act_le_iff.1 ?_, ?_⟩
  · obtain l | l := le_total s 1
    · simpa [lat, ← act_twist] using (twist s).mono (t.act_deep_le (κ := Unit) (sub_nonneg.2 l))
    · exact Frames.act_oper_le t.isOper (inf_le_right.trans (by gcongr))
  obtain z | z := le_total s 0
  · exact (upper zero_le_one le_rfl).trans (sup_le_sup (by simp [bot]) (by gcongr; simpa))
  obtain l | l := le_total s 1
  · simpa using upper (sub_nonneg.2 l) (by simpa)
  · simp [top_unique (top.ge.trans (m (sub_nonpos.2 l)))]

theorem act_op_le {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] {Q} (𝒜 : Ordinary Q R K) (A : Space Q ι Unit) (B : Space Q ι' Unit) {a}
    (h : Entries R a) : 𝒜.op A B a ∈ integral K Unit := image_ball_le (𝒜.red_op A B h)

variable [Q'.Linear] {ℬ : Ordinary Q' R K} {𝒥 : Ordinary (Q.mul Q') R K} (j : Kron 𝒜.toActs ℬ.toActs 𝒥.toActs)
include j

theorem Fits.exists_weight (f : Fits Q Q' κ e) : ∃ δ : (K.Map Unit Unit)ˣ, δ.1 = weight ℬ.toActs fun i l => t.val i ^ e i l :=
  have i : Injective (weight ℬ.toActs fun i l => t.val i ^ e i l) := fun x y h =>
    LeftInverse.injective (f.unslide_slide j) ((bijective_dilate t κ).1 (by simp only [f.dilate_slide j (mem_integers_iff_forall_short_pow.2 @t.powers), h]))
  exists_unit ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩

theorem Fits.exists_unitOn (f : Fits Q Q' κ e) (p : 0 < k) : ∃ w, UnitOn 𝒥.sites w ∧ w.1 = thin 𝒥.toActs e k := by
  obtain ⟨g, a, -, i⟩ := f.exists_thin j p
  obtain ⟨w, x, y⟩ := exists_unit_of_mul i
  have m := (f.entries_thin (R := R) (k := k)).submatrix (Q.split Q' ·) (Q.split Q' ·)
  refine ⟨w, ⟨x ▸ 𝒥.on_act m, x ▸ image_ball_le (𝒥.red_act m), show _ ∈ integral K Unit from ?_⟩, x⟩
  have c (s) : 𝒜.cut Unit s ∈ integral K Unit := Frames.act_oper_le (.jet .zero _) le_rfl
  simpa [y] using part_mem (S := integral K Unit) (c := fun j => 𝒜.cut Unit (j / k)) (k := k) (w := times 𝒥.toActs g) 1 1 (by simp [c])
    (by simpa [times, graded] using act_op_le 𝒥 _ _ a.graded.entries)

theorem exists_smoothing {b : (K.Map Unit Unit)ˣ} (s : Stairs (fun s => 𝒜.deep Unit (1 - s)) (b.1.act (ball 0))) (o : (On S).HasMap b.1)
    (l : 𝒜.sites ⊆ S) (d : Disjoint ℬ.sites S) : ∃ γ, UnitOn S γ ∧ ∀ {κ : Type} [Finite κ] [Nonempty κ] {e k} {δ w : (K.Map Unit Unit)ˣ}
      {A : Subring (K.Map Unit Unit)}, Fits Q Q' κ e → 0 < k → (δ.1 = weight ℬ.toActs fun i l => t.val i ^ e i l) → w.1 = thin 𝒥.toActs e k →
        (∀ f, Basic κ e 𝒜.toActs 𝒥.toActs (fun κ _ => kernelAt κ 𝒜.toActs t.val) f → f ∈ A) → b ∈ A.units → γ⁻¹ * w * γ * δ ∈ A.units := by
  obtain ⟨h, eh⟩ := exists_unit (f := jetAt Unit 𝒜.toActs * t.dilate Unit) (bijective_jetAt.comp (bijective_dilate t _))
  obtain ⟨z, ez⟩ := exists_unit (f := (scalarMap (-1) : K.Map Unit Unit)) (bijective_of_act (t := -1) (M := ball 0) (by simp))
  have oz : (On ∅).HasMap z.1 := by simp [ez, Class.HasMap]
  have oh : (On S).HasMap h.1 := eh ▸ On.mono ((𝒜.on_oper (.taylor .one)).comp t.on_dilate) l
  have cz (u : (K.Map Unit Unit)ˣ) : Commute z u := .units_of_val (commute_of_on oz (T := .univ) (on_univ _) (by simp))
  have unit : (z * (h * b)).1.act (ball 0) = ball 0 := by
    have : (jetAt Unit 𝒜.toActs).act (ball 0) = ball 0 := (act_ball_eq_iff (𝒜.red_oper (.taylor .one))).2 (bijective_jetAt (𝒜 := 𝒜.res)).2
    simp [ez, eh, act_staircase t s, act_ball _ 1, this]
  refine ⟨z * (h * b), ⟨Class.HasMap.comp (On.mono oz (by simp)) (oh.comp o), unit.le, ?_⟩, fun {κ _ _ e k δ w A} f p eδ ew a m => ?_⟩
  · conv_lhs => rw [← unit, ← act_mul, Units.inv_mul, act_one]
  have i : t.val ∈ integralFunctions₂ R := mem_integers_iff_forall_short_pow.2 @t.powers
  have c {f} (o : (On S).HasMap f) : Commute δ.1 f := commute_of_on (eδ ▸ ℬ.on_act (Fits.entries ‹_› i)) o d
  convert mul_mem (mul_mem (inv_mem m) (f.mem_units j i (bijective_dilate t) p eh eδ ew
    (fun _ => c (((hasMap_inv oh).comp (On.mono (𝒜.on_oper (.jet .zero _)) l)).comp oh)) a)) m using 1
  simp only [mul_inv_rev, mul_assoc, (cz w).symm.left_comm, inv_mul_cancel_left, (c o).units_of_val.eq]

end RankTwoForms.Integers.Series.Smooth
